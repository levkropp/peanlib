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
  peanis_table% "v n7
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
v n2
s 7
+ 8 2
v n14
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
v n21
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
+ 87 2
* 37 0
s 174
= 173 175
imp 176 13
all 177
imp 178 13
* 2 175
+ 180 86
= 55 181
imp 182 13
all 183
imp 184 13
imp 185 13
imp 179 186
imp 187 13
s 19
+ 189 2
v n12
= 190 191
imp 192 13
all 193
imp 194 13
v n10
* 189 196
s 197
= 9 198
imp 199 13
all 200
imp 201 13
v n11
* 2 198
+ 204 7
= 203 205
imp 206 13
all 207
imp 208 13
imp 209 13
imp 202 210
imp 211 13
s 189
* 213 196
s 214
= 18 215
imp 216 13
all 217
imp 218 13
* 2 215
+ 220 1
= 203 221
imp 222 13
all 223
imp 224 13
imp 225 13
imp 219 226
imp 227 13
v n5
+ 19 7
* 230 230
+ 231 19
= 229 232
= 26 5
v n19
s 235
= 9 236
imp 237 13
all 238
imp 239 13
v n9
s 241
= 39 242
imp 243 13
all 244
imp 245 13
* 1 2
s 196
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
= 262 235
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
s 60
* 277 191
= 278 10
+ 55 0
* 280 280
+ 281 55
+ 241 282
* 283 283
+ 284 241
+ 196 285
* 286 286
+ 287 196
+ 203 288
* 289 289
+ 290 203
+ 191 291
* 292 292
+ 293 191
s 294
+ 295 2
v n15
s 297
v n18
* 298 299
s 300
= 296 301
imp 302 13
all 303
imp 304 13
* 2 301
+ 306 294
= 235 307
imp 308 13
all 309
imp 310 13
imp 311 13
imp 305 312
imp 313 13
+ 7 1
* 315 315
+ 316 7
+ 19 317
* 318 318
+ 319 19
+ 26 320
* 321 321
+ 322 26
+ 229 323
* 324 324
+ 325 229
+ 86 326
* 327 327
+ 328 86
s 329
+ 330 2
v n13
s 332
* 333 299
s 334
= 331 335
imp 336 13
all 337
imp 338 13
* 2 335
+ 340 329
= 235 341
imp 342 13
all 343
imp 344 13
imp 345 13
imp 339 346
imp 347 13
* 203 26
* 196 229
+ 241 7
+ 55 19
+ 0 2
+ 86 1
+ 353 354
* 355 355
+ 356 353
+ 352 357
* 358 358
+ 359 352
+ 351 360
* 361 361
+ 362 351
+ 350 363
* 364 364
+ 365 350
+ 349 366
* 367 367
+ 368 349
= 332 369
imp 370 13
imp 348 371
imp 372 13
imp 373 13
imp 314 374
imp 375 13
imp 376 13
imp 279 377
imp 378 13
imp 379 13
all 380
imp 381 13
imp 382 13
all 383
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
imp 276 418
imp 276 13
* 8 229
s 421
= 18 422
imp 423 13
all 424
imp 425 13
* 2 422
+ 427 1
= 86 428
imp 429 13
all 430
imp 431 13
imp 432 13
imp 426 433
imp 434 13
+ 7 5
* 436 436
+ 437 7
+ 19 438
* 439 439
+ 440 19
+ 26 441
* 442 442
+ 443 26
+ 229 444
* 445 445
+ 446 229
= 86 447
imp 448 13
all 449
imp 450 13
imp 451 13
all 452
imp 453 13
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
imp 435 467
imp 468 13
imp 420 469
imp 470 13
imp 419 471
imp 472 13
imp 35 473
imp 240 474
all 475
all 476
imp 477 13
imp 234 478
imp 479 13
imp 480 13
imp 233 481
imp 482 13
imp 483 13
all 484
imp 485 13
imp 486 13
all 487
imp 488 13
imp 489 13
all 490
imp 491 13
imp 492 13
all 493
imp 494 13
imp 228 495
imp 212 496
imp 195 497
all 498
all 499
all 500
s 229
+ 502 2
* 242 0
s 504
= 503 505
imp 506 13
all 507
imp 508 13
* 2 505
+ 510 229
= 55 511
imp 512 13
all 513
imp 514 13
imp 515 13
imp 509 516
imp 517 13
= 86 5
imp 35 466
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
imp 501 536
imp 537 13
imp 538 13
imp 188 539
imp 540 13
imp 541 13
imp 172 542
imp 543 13
= 85 241
imp 545 13
all 546
imp 547 13
= 190 248
imp 549 13
all 550
imp 551 13
s 317
+ 553 2
s 0
s 555
* 556 196
s 557
= 554 558
imp 559 13
all 560
imp 561 13
* 2 558
+ 563 317
= 203 564
imp 565 13
all 566
imp 567 13
imp 568 13
imp 562 569
imp 570 13
+ 26 19
* 572 572
+ 573 26
+ 229 574
* 575 575
+ 576 229
s 577
+ 578 2
= 579 89
imp 580 13
all 581
imp 582 13
+ 94 577
= 7 584
imp 585 13
all 586
imp 587 13
imp 588 13
imp 583 589
imp 590 13
imp 591 13
imp 571 592
imp 593 13
imp 594 13
all 595
imp 596 13
imp 597 13
all 598
imp 599 13
imp 600 13
all 601
imp 602 13
= 39 84
imp 604 13
all 605
imp 606 13
= 247 502
imp 608 13
all 609
imp 610 13
= 2 84
imp 254 612
imp 611 613
all 614
imp 615 13
imp 607 616
imp 617 13
* 84 2
= 619 196
imp 620 13
all 621
imp 622 13
= 619 19
imp 624 13
all 625
imp 626 13
imp 627 13
imp 623 628
imp 629 13
imp 630 13
imp 618 631
imp 632 13
s 55
* 634 26
= 635 0
s 191
* 637 297
s 638
= 554 639
imp 640 13
all 641
imp 642 13
v n16
* 2 639
+ 645 317
= 644 646
imp 647 13
all 648
imp 649 13
imp 650 13
imp 643 651
imp 652 13
+ 86 19
* 654 654
+ 655 86
+ 0 656
* 657 657
+ 658 0
s 659
+ 660 2
s 203
* 662 1
s 663
= 661 664
imp 665 13
all 666
imp 667 13
* 2 664
+ 669 659
= 7 670
imp 671 13
all 672
imp 673 13
imp 674 13
imp 668 675
imp 676 13
imp 677 13
imp 653 678
imp 679 13
imp 680 13
all 681
imp 682 13
imp 683 13
all 684
imp 685 13
imp 686 13
all 687
imp 688 13
* 634 1
s 690
= 579 691
imp 692 13
all 693
imp 694 13
* 2 691
+ 696 577
= 7 697
imp 698 13
all 699
imp 700 13
imp 701 13
imp 695 702
imp 703 13
imp 704 13
imp 653 705
imp 706 13
imp 707 13
all 708
imp 709 13
imp 710 13
all 711
imp 712 13
imp 713 13
all 714
imp 715 13
* 19 2
= 86 717
* 7 1
= 229 719
imp 720 13
imp 718 721
imp 722 13
imp 723 13
imp 716 724
imp 725 13
imp 726 13
imp 689 727
imp 728 13
imp 729 13
imp 636 730
imp 731 13
imp 732 13
all 733
imp 734 13
imp 735 13
all 736
imp 737 13
imp 738 13
all 739
imp 740 13
imp 741 13
all 742
imp 743 13
imp 744 13
all 745
imp 746 13
imp 633 747
imp 633 13
* 555 196
s 750
= 554 751
imp 752 13
all 753
imp 754 13
* 2 751
+ 756 317
= 203 757
imp 758 13
all 759
imp 760 13
imp 761 13
imp 755 762
imp 763 13
imp 764 592
imp 765 13
imp 766 13
all 767
imp 768 13
imp 769 13
all 770
imp 771 13
imp 772 13
all 773
imp 774 13
imp 749 775
imp 776 13
imp 748 777
imp 778 13
imp 603 779
imp 552 780
imp 548 781
imp 544 782
all 783
all 784
all 785
all 786
all 787
all 788
all 789
all 790
all 791
all 792
all 793
= 39 203
imp 795 13
all 796
imp 797 13
= 85 242
imp 799 13
all 800
imp 801 13
= 115 19
imp 803 13
all 804
imp 805 13
imp 120 13
all 807
imp 808 13
imp 809 13
imp 119 810
imp 811 13
imp 775 812
imp 552 813
imp 806 814
imp 802 815
imp 798 816
imp 544 817
all 818
all 819
all 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
= 39 229
imp 830 13
all 831
imp 832 13
= 247 86
imp 834 13
all 835
imp 836 13
= 2 229
imp 254 838
imp 837 839
all 840
imp 841 13
imp 833 842
imp 843 13
= 115 26
imp 845 13
all 846
imp 847 13
+ 55 2
= 849 37
imp 850 13
all 851
imp 852 13
= 7 36
imp 853 854
= 86 36
imp 856 854
* 1 332
s 858
+ 859 2
= 860 66
imp 861 13
all 862
imp 863 13
+ 71 858
= 26 865
imp 866 13
all 867
imp 868 13
imp 869 13
imp 864 870
imp 871 13
imp 35 872
imp 59 873
all 874
all 875
= 190 89
imp 877 13
all 878
imp 879 13
+ 94 19
= 7 881
imp 882 13
all 883
imp 884 13
imp 885 13
imp 880 886
imp 887 13
imp 888 13
imp 876 889
imp 890 13
imp 891 13
imp 54 892
imp 893 13
imp 894 13
all 895
imp 896 13
imp 897 13
all 898
imp 899 13
* 2 1
= 901 0
imp 902 13
imp 900 903
imp 904 13
imp 905 13
all 906
imp 907 13
= 39 55
imp 909 13
all 910
imp 911 13
imp 856 13
* 55 2
= 914 1
imp 915 13
all 916
imp 917 13
imp 918 13
imp 913 919
imp 912 920
imp 921 13
imp 908 922
imp 923 13
imp 924 13
imp 857 925
imp 926 13
imp 927 13
imp 855 928
imp 929 13
imp 930 13
all 931
imp 932 13
= 1 36
imp 853 934
= 26 36
imp 936 934
= 9 0
imp 938 13
all 939
imp 940 13
imp 941 873
all 942
all 943
* 502 1
s 945
= 190 946
imp 947 13
all 948
imp 949 13
* 2 946
+ 951 19
= 7 952
imp 953 13
all 954
imp 955 13
imp 956 13
imp 950 957
imp 958 13
imp 959 13
imp 944 960
imp 961 13
imp 962 13
imp 54 963
imp 964 13
imp 965 13
all 966
imp 967 13
imp 968 13
all 969
imp 970 13
= 901 229
imp 972 13
imp 971 973
imp 974 13
imp 975 13
all 976
imp 977 13
imp 936 13
imp 979 919
imp 912 980
imp 981 13
imp 978 982
imp 983 13
imp 984 13
imp 937 985
imp 986 13
imp 987 13
imp 935 988
imp 989 13
imp 990 13
all 991
imp 992 13
= 1 2
imp 993 994
imp 933 995
all 996
all 997
= 229 36
imp 999 854
= 901 86
imp 1001 13
imp 900 1002
imp 1003 13
imp 1004 13
all 1005
imp 1006 13
imp 999 13
imp 1008 919
imp 912 1009
imp 1010 13
imp 1007 1011
imp 1012 13
imp 1013 13
imp 1000 1014
imp 1015 13
imp 1016 13
imp 855 1017
imp 1018 13
imp 1019 13
all 1020
imp 1021 13
= 19 36
imp 1023 934
= 901 26
imp 1025 13
imp 971 1026
imp 1027 13
imp 1028 13
all 1029
imp 1030 13
imp 1023 13
imp 1032 919
imp 912 1033
imp 1034 13
imp 1031 1035
imp 1036 13
imp 1037 13
imp 1024 1038
imp 1039 13
imp 1040 13
imp 935 1041
imp 1042 13
imp 1043 13
all 1044
imp 1045 13
imp 1046 994
imp 1022 1047
all 1048
all 1049
* 86 229
= 1051 36
imp 1052 854
* 0 86
= 901 1054
imp 1055 13
imp 900 1056
imp 1057 13
imp 1058 13
all 1059
imp 1060 13
imp 1052 13
imp 1062 919
imp 912 1063
imp 1064 13
imp 1061 1065
imp 1066 13
imp 1067 13
imp 1053 1068
imp 1069 13
imp 1070 13
imp 855 1071
imp 1072 13
imp 1073 13
all 1074
imp 1075 13
* 26 19
= 1077 36
imp 1078 934
* 229 26
= 901 1080
imp 1081 13
imp 971 1082
imp 1083 13
imp 1084 13
all 1085
imp 1086 13
imp 1078 13
imp 1088 919
imp 912 1089
imp 1090 13
imp 1087 1091
imp 1092 13
imp 1093 13
imp 1079 1094
imp 1095 13
imp 1096 13
imp 935 1097
imp 1098 13
imp 1099 13
all 1100
imp 1101 13
imp 1102 994
imp 1076 1103
all 1104
all 1105
imp 1050 1106
imp 998 1107
imp 809 1108
imp 119 1109
imp 806 1110
imp 848 1111
imp 844 1112
all 1113
all 1114
all 1115
all 1116
all 1117
= 39 26
imp 1119 13
all 1120
imp 1121 13
= 247 229
imp 1123 13
all 1124
imp 1125 13
= 2 26
imp 254 1127
imp 1126 1128
all 1129
imp 1130 13
imp 1122 1131
imp 1132 13
* 1 644
s 1134
+ 1135 2
= 1136 66
imp 1137 13
all 1138
imp 1139 13
+ 71 1134
= 26 1141
imp 1142 13
all 1143
imp 1144 13
imp 1145 13
imp 1140 1146
imp 1147 13
imp 35 1148
imp 59 1149
all 1150
all 1151
imp 1152 889
imp 1153 13
imp 1154 13
imp 54 1155
imp 1156 13
imp 1157 13
all 1158
imp 1159 13
imp 1160 13
all 1161
imp 1162 13
* 86 1
+ 7 1164
* 86 2
+ 37 1166
= 1165 1167
imp 1168 13
all 1169
imp 1170 13
imp 1171 13
all 1172
imp 1173 13
imp 1174 13
imp 1163 1175
imp 1176 13
imp 1177 13
all 1178
imp 1179 13
= 18 26
imp 1181 13
all 1182
imp 1183 13
= 9 86
imp 1185 13
all 1186
imp 1187 13
v n17
* 1 1189
s 1190
+ 1191 2
= 1192 66
imp 1193 13
all 1194
imp 1195 13
+ 71 1190
= 26 1197
imp 1198 13
all 1199
imp 1200 13
imp 1201 13
imp 1196 1202
imp 1203 13
imp 35 1204
imp 1188 1205
all 1206
all 1207
* 84 1
s 1209
= 190 1210
imp 1211 13
all 1212
imp 1213 13
* 2 1210
+ 1215 19
= 7 1216
imp 1217 13
all 1218
imp 1219 13
imp 1220 13
imp 1214 1221
imp 1222 13
imp 1223 13
imp 1208 1224
imp 1225 13
imp 1226 13
imp 54 1227
imp 1228 13
imp 1229 13
all 1230
imp 1231 13
imp 1232 13
all 1233
imp 1234 13
* 0 1
+ 7 1236
* 0 2
+ 37 1238
= 1237 1239
imp 1240 13
all 1241
imp 1242 13
imp 1243 13
all 1244
imp 1245 13
imp 1246 13
imp 1235 1247
imp 1248 13
imp 1249 13
all 1250
imp 1251 13
imp 1252 13
imp 1184 1253
imp 809 1254
all 1255
= 39 7
imp 1257 13
all 1258
imp 1259 13
= 247 19
imp 1261 13
all 1262
imp 1263 13
= 2 7
imp 254 1265
imp 1264 1266
all 1267
imp 1268 13
imp 1260 1269
imp 1270 13
* 26 2
= 1272 7
imp 1273 13
all 1274
imp 1275 13
imp 1276 13
= 173 11
imp 1278 13
all 1279
imp 1280 13
= 173 0
imp 1282 13
all 1283
imp 1284 13
= 115 229
imp 1286 13
all 1287
imp 1288 13
* 0 229
s 1290
+ 1291 2
= 1292 298
imp 1293 13
all 1294
imp 1295 13
= 3 0
imp 1297 13
all 1298
imp 1299 13
= 39 1
imp 1301 13
all 1302
imp 1303 13
= 247 7
imp 1305 13
all 1306
imp 1307 13
= 2 1
imp 254 1309
imp 1308 1310
all 1311
imp 1312 13
imp 1304 1313
imp 1314 13
= 247 644
imp 1316 13
all 1317
imp 1318 13
imp 1319 837
imp 1315 1320
imp 1300 1321
all 1322
= 914 1290
imp 1324 13
all 1325
imp 1326 13
* 55 0
* 1328 2
= 1329 1290
imp 1330 13
all 1331
imp 1332 13
imp 1327 1333
* 242 297
s 1335
= 554 1336
imp 1337 13
all 1338
imp 1339 13
* 2 1336
+ 1341 317
= 644 1342
imp 1343 13
all 1344
imp 1345 13
imp 1346 13
imp 1340 1347
imp 1348 13
= 661 691
imp 1350 13
all 1351
imp 1352 13
+ 696 659
= 7 1354
imp 1355 13
all 1356
imp 1357 13
imp 1358 13
imp 1353 1359
imp 1360 13
imp 1361 13
imp 1349 1362
imp 1363 13
imp 1364 13
all 1365
imp 1366 13
imp 1367 13
all 1368
imp 1369 13
imp 1370 13
all 1371
imp 1372 13
* 196 55
s 1374
* 1375 1
s 1376
= 579 1377
imp 1378 13
all 1379
imp 1380 13
* 2 1377
+ 1382 577
= 7 1383
imp 1384 13
all 1385
imp 1386 13
imp 1387 13
imp 1381 1388
imp 1389 13
imp 1390 13
imp 1349 1391
imp 1392 13
imp 1393 13
all 1394
imp 1395 13
imp 1396 13
all 1397
imp 1398 13
imp 1399 13
all 1400
imp 1401 13
+ 191 2
= 1403 37
imp 1404 13
all 1405
imp 1406 13
imp 1407 854
imp 936 854
imp 59 1205
all 1410
all 1411
imp 1412 889
imp 1413 13
imp 1414 13
imp 54 1415
imp 1416 13
imp 1417 13
all 1418
imp 1419 13
imp 1420 13
all 1421
imp 1422 13
imp 1423 973
imp 1424 13
imp 1425 13
all 1426
imp 1427 13
= 39 191
imp 1429 13
all 1430
imp 1431 13
* 191 2
= 1433 1
imp 1434 13
all 1435
imp 1436 13
imp 1437 13
imp 979 1438
imp 1432 1439
imp 1440 13
imp 1428 1441
imp 1442 13
imp 1443 13
imp 1409 1444
imp 1445 13
imp 1446 13
imp 1408 1447
imp 1448 13
imp 1449 13
all 1450
imp 1451 13
imp 1407 934
imp 856 934
imp 941 1205
all 1455
all 1456
imp 1457 960
imp 1458 13
imp 1459 13
imp 54 1460
imp 1461 13
imp 1462 13
all 1463
imp 1464 13
imp 1465 13
all 1466
imp 1467 13
imp 1468 903
imp 1469 13
imp 1470 13
all 1471
imp 1472 13
imp 913 1438
imp 1432 1474
imp 1475 13
imp 1473 1476
imp 1477 13
imp 1478 13
imp 1454 1479
imp 1480 13
imp 1481 13
imp 1453 1482
imp 1483 13
imp 1484 13
all 1485
imp 1486 13
imp 1487 994
imp 1452 1488
all 1489
all 1490
imp 1023 854
imp 1423 1026
imp 1493 13
imp 1494 13
all 1495
imp 1496 13
imp 1032 1438
imp 1432 1498
imp 1499 13
imp 1497 1500
imp 1501 13
imp 1502 13
imp 1492 1503
imp 1504 13
imp 1505 13
imp 1408 1506
imp 1507 13
imp 1508 13
all 1509
imp 1510 13
imp 999 934
imp 1468 1002
imp 1513 13
imp 1514 13
all 1515
imp 1516 13
imp 1008 1438
imp 1432 1518
imp 1519 13
imp 1517 1520
imp 1521 13
imp 1522 13
imp 1512 1523
imp 1524 13
imp 1525 13
imp 1453 1526
imp 1527 13
imp 1528 13
all 1529
imp 1530 13
imp 1531 994
imp 1511 1532
all 1533
all 1534
imp 1535 13
imp 1491 1536
imp 1537 13
imp 1402 1538
imp 1373 1539
imp 1334 1540
imp 1323 1541
imp 1296 1542
imp 1289 1543
imp 1285 1544
imp 1281 1545
all 1546
all 1547
all 1548
all 1549
all 1550
s 87
+ 1552 2
= 1553 11
imp 1554 13
all 1555
imp 1556 13
= 1553 0
imp 1558 13
all 1559
imp 1560 13
= 3 555
imp 1562 13
all 1563
imp 1564 13
imp 1565 1321
all 1566
s 242
* 1568 297
s 1569
= 554 1570
imp 1571 13
all 1572
imp 1573 13
* 2 1570
+ 1575 317
= 644 1576
imp 1577 13
all 1578
imp 1579 13
imp 1580 13
imp 1574 1581
imp 1582 13
imp 1583 1362
imp 1584 13
imp 1585 13
all 1586
imp 1587 13
imp 1588 13
all 1589
imp 1590 13
imp 1591 13
all 1592
imp 1593 13
imp 1583 1391
imp 1595 13
imp 1596 13
all 1597
imp 1598 13
imp 1599 13
all 1600
imp 1601 13
imp 1602 13
all 1603
imp 1604 13
imp 1605 1538
imp 1594 1606
imp 1334 1607
imp 1567 1608
imp 1296 1609
imp 1289 1610
imp 1561 1611
imp 1557 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 1551 1618
imp 1277 1619
imp 1271 1620
imp 1256 1621
imp 1180 1622
imp 806 1623
imp 1133 1624
imp 798 1625
imp 544 1626
all 1627
all 1628
all 1629
all 1630
all 1631
all 1632
all 1633
all 1634
all 1635
all 1636
all 1637
imp 1118 1638
imp 829 1639
imp 794 1640"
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
* 127 1
= 246 17
imp 247 89
all 248
imp 249 89
= 246 69
imp 251 89
all 252
imp 253 89
imp 250 254
all 255
all 256
all 257
s 51
+ 259 1
= 260 17
imp 261 89
all 262
imp 263 89
= 59 127
imp 265 89
all 266
imp 267 89
= 1 51
imp 269 89
= 1 17
imp 270 271
imp 268 272
all 273
imp 274 89
imp 264 275
imp 276 89
= 260 5
imp 278 89
all 279
imp 280 89
= 59 17
imp 282 89
all 283
imp 284 89
= 1 5
imp 270 286
imp 285 287
all 288
imp 289 89
imp 281 290
imp 291 89
= 70 5
imp 293 89
all 294
imp 295 89
imp 296 119
imp 119 296
imp 298 89
imp 297 299
imp 300 89
imp 292 301
imp 277 302
all 303
all 304
imp 231 89
all 306
imp 307 89
imp 308 206
all 309
imp 285 285
imp 102 311
all 312
imp 313 89
imp 92 314
imp 315 89
imp 316 89
imp 102 317
imp 318 89
all 319
+ 51 1
= 321 5
imp 322 89
all 323
imp 324 89
imp 325 212
all 326
= 321 6
imp 328 89
all 329
imp 330 89
all 331
s 127
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 17
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
imp 346 89
all 347
imp 348 89
all 349
all 350
= 7 127
imp 352 89
all 353
imp 354 89
+ 69 1
= 356 127
imp 357 89
imp 355 358
imp 359 89
imp 360 89
all 361
imp 362 89
imp 363 89
all 364
imp 365 89
imp 325 366
all 367
all 368
= 17 0
= 1 127
imp 370 371
= 321 127
imp 373 89
all 374
imp 375 89
+ 246 5
= 377 142
imp 378 89
all 379
imp 380 89
imp 381 89
imp 355 382
imp 383 89
imp 376 384
imp 385 89
imp 372 386
imp 387 89
imp 360 388
all 389
all 390
all 391
all 392
= 5 0
imp 394 271
= 321 17
imp 396 89
all 397
imp 398 89
= 7 17
imp 400 89
all 401
imp 402 89
+ 70 5
= 404 127
imp 405 89
all 406
imp 407 89
imp 408 89
imp 403 409
imp 410 89
imp 399 411
imp 412 89
imp 395 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
imp 188 123
all 421
all 422
= 59 142
imp 424 89
all 425
imp 426 89
imp 268 285
imp 427 428
all 429
imp 430 89
imp 285 431
imp 432 89
imp 433 89
imp 268 434
imp 435 89
imp 427 285
imp 268 437
all 438
imp 439 89
imp 268 440
imp 441 89
imp 442 89
imp 285 443
imp 444 89
imp 436 445
all 446
all 447
all 448
= 246 18
imp 450 89
all 451
imp 452 89
= 246 5
imp 454 89
all 455
imp 456 89
imp 453 457
imp 250 458
all 459
all 460
all 461
imp 453 250
imp 457 463
all 464
all 465
all 466
+ 17 163
+ 0 246
= 468 469
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
imp 476 296
all 477
all 478
v n5
* 480 5
+ 142 481
* 480 1
+ 127 483
= 482 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
+ 127 481
+ 17 483
= 492 493
imp 494 89
all 495
imp 496 89
imp 497 89
all 498
imp 499 89
= 482 493
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 500 507
imp 491 508
all 509
all 510
all 511
all 512
* 142 5
+ 127 514
* 142 1
+ 17 516
= 515 517
imp 518 89
all 519
imp 520 89
imp 521 89
all 522
imp 523 89
+ 17 514
+ 127 516
= 525 526
imp 527 89
all 528
imp 529 89
imp 530 89
all 531
imp 532 89
imp 524 533
all 534
all 535
all 536
= 516 127
imp 538 89
all 539
imp 540 89
imp 524 500
imp 541 542
all 543
all 544
all 545
all 546
imp 296 476
all 548
all 549
= 59 480
imp 551 89
all 552
imp 553 89
imp 554 285
imp 427 555
all 556
imp 557 89
imp 427 558
imp 559 89
imp 560 89
imp 268 561
imp 562 89
imp 268 555
all 564
imp 565 89
imp 427 566
imp 567 89
imp 568 89
imp 285 569
imp 570 89
imp 563 571
imp 491 572
all 573
all 574
all 575
all 576
imp 370 394
= 7 142
imp 579 89
all 580
imp 581 89
* 127 17
+ 583 1
= 584 142
imp 585 89
imp 582 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 376 591
imp 592 89
imp 578 593
imp 594 89
imp 360 595
all 596
all 597
all 598
all 599
imp 394 206
imp 399 363
imp 602 89
imp 601 603
imp 604 89
imp 605 89
all 606
imp 607 89
all 608
all 609
imp 215 403
all 611
all 612
s 142
+ 614 1
s 480
= 615 616
imp 617 89
all 618
imp 619 89
* 614 5
+ 621 127
= 622 480
* 614 1
+ 624 17
= 625 480
imp 626 219
imp 623 627
imp 620 628
all 629
all 630
all 631
all 632
all 633
all 634
+ 333 1
= 636 480
imp 637 89
all 638
imp 639 89
* 142 127
+ 641 17
= 642 480
imp 643 89
imp 640 644
imp 645 89
= 7 480
imp 647 89
all 648
imp 649 89
+ 514 1
= 651 480
imp 652 89
imp 650 653
imp 654 89
= 127 5
= 17 1
imp 657 89
imp 656 658
imp 659 89
imp 655 660
imp 646 661
all 662
all 663
all 664
all 665
all 666
all 667
imp 388 360
imp 595 669
imp 376 670
all 671
all 672
all 673
all 674
imp 388 357
imp 595 676
all 677
all 678
all 679
all 680
+ 142 246
= 468 682
imp 683 89
all 684
imp 685 89
imp 686 89
all 687
imp 688 89
imp 415 689
all 690
all 691
all 692
= 127 0
= 5 17
imp 694 695
= 321 142
imp 697 89
all 698
imp 699 89
= 184 142
imp 701 89
all 702
imp 703 89
+ 516 17
= 705 127
imp 706 89
all 707
imp 708 89
imp 709 89
imp 704 710
imp 711 89
imp 700 712
imp 713 89
imp 696 714
imp 715 89
imp 554 437
all 717
imp 718 89
imp 268 719
imp 720 89
imp 721 89
imp 427 722
imp 723 89
imp 571 724
imp 716 725
all 726
all 727
all 728
all 729
= 25 127
imp 731 89
all 732
imp 733 89
imp 436 89
all 735
imp 736 89
imp 734 737
all 738
all 739
all 740
all 737
all 742
imp 296 457
imp 250 744
all 745
all 746
all 747
* 583 1
= 749 163
imp 750 89
all 751
imp 752 89
imp 296 753
all 754
all 755
all 756
imp 370 89
imp 753 296
imp 758 759
all 760
all 761
all 762
= 246 480
imp 764 89
all 765
imp 766 89
= 246 142
imp 768 89
all 769
imp 770 89
v n6
= 59 772
imp 773 89
all 774
imp 775 89
imp 554 427
imp 776 777
all 778
imp 779 89
imp 771 780
imp 781 89
imp 782 89
imp 767 783
imp 784 89
* 17 480
= 59 786
imp 787 89
all 788
imp 789 89
* 17 142
= 59 791
imp 792 89
all 793
imp 794 89
* 17 127
= 59 796
imp 797 89
all 798
imp 799 89
imp 795 800
imp 790 801
imp 785 802
all 803
all 804
all 805
all 806
all 807
all 298
all 809
imp 285 269
imp 268 811
all 812
= 55 17
imp 814 89
all 815
imp 816 89
= 59 51
imp 818 89
all 819
imp 820 89
imp 285 821
imp 268 822
all 823
imp 824 89
imp 97 825
imp 826 89
imp 827 89
imp 817 828
imp 829 89
imp 813 830
all 831
all 832
imp 268 269
imp 285 834
all 835
= 59 583
imp 837 89
all 838
imp 839 89
imp 840 268
imp 268 840
imp 842 89
imp 841 843
imp 844 89
imp 836 845
all 846
all 847
all 848
imp 427 269
imp 285 850
all 851
imp 840 285
imp 285 840
imp 854 89
imp 853 855
imp 856 89
imp 852 857
all 858
all 859
all 860
= 321 69
imp 862 89
all 863
imp 864 89
imp 325 865
imp 399 866
all 867
all 868
v n7
* 8 8
+ 871 5
= 870 872
v n14
s 874
= 184 875
imp 876 89
all 877
imp 878 89
* 183 127
s 880
= 7 881
imp 882 89
all 883
imp 884 89
* 1 881
+ 886 5
= 142 887
imp 888 89
all 889
imp 890 89
imp 891 89
imp 885 892
imp 893 89
* 51 5
s 895
= 260 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 51
= 17 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 900 907
imp 908 89
v n8
= 184 910
imp 911 89
all 912
imp 913 89
v n21
* 5 915
s 916
+ 917 1
s 183
* 919 127
s 920
= 918 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 916
= 142 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 894 934
imp 914 935
all 936
all 937
s 772
* 939 5
s 940
= 615 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 142
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
imp 954 89
imp 938 955
imp 956 89
imp 957 89
imp 909 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 399 322
= 25 51
imp 968 89
all 969
imp 970 89
imp 971 206
imp 972 89
imp 967 973
imp 974 89
+ 51 0
* 976 976
+ 977 51
+ 0 978
* 979 979
+ 980 0
+ 127 981
* 982 982
+ 983 127
+ 51 984
* 985 985
+ 986 51
+ 1 987
* 988 988
+ 989 1
= 17 990
imp 991 89
imp 975 992
imp 993 89
imp 994 89
imp 966 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 894 1003
imp 879 1004
all 1005
all 1006
imp 1007 89
imp 873 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
+ 939 1
* 51 870
s 1018
= 1017 1019
imp 1020 89
all 1021
imp 1022 89
* 1 1019
+ 1024 772
= 910 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
v n12
= 636 1033
imp 1034 89
all 1035
imp 1036 89
v n10
* 333 1038
s 1039
= 184 1040
imp 1041 89
all 1042
imp 1043 89
v n11
* 1 1040
+ 1046 17
= 1045 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1044 1052
imp 1053 89
s 333
* 1055 1038
s 1056
= 7 1057
imp 1058 89
all 1059
imp 1060 89
* 1 1057
+ 1062 5
= 1045 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
+ 127 17
* 1071 1071
+ 1072 127
= 480 1073
= 142 872
v n19
s 1076
= 184 1077
imp 1078 89
all 1079
imp 1080 89
v n9
s 1082
= 260 1083
imp 1084 89
all 1085
imp 1086 89
s 1038
= 59 1088
imp 1089 89
all 1090
imp 1091 89
= 1 1083
imp 270 1093
imp 1092 1094
all 1095
imp 1096 89
imp 1087 1097
imp 1098 89
* 1083 1
= 1100 1076
imp 1101 89
all 1102
imp 1103 89
= 1100 17
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1104 1109
imp 1110 89
imp 1111 89
imp 1099 1112
imp 1113 89
s 915
* 1115 1033
= 1116 874
+ 910 870
* 1118 1118
+ 1119 910
+ 1082 1120
* 1121 1121
+ 1122 1082
+ 1038 1123
* 1124 1124
+ 1125 1038
+ 1045 1126
* 1127 1127
+ 1128 1045
+ 1033 1129
* 1130 1130
+ 1131 1033
s 1132
+ 1133 1
v n15
s 1135
v n18
* 1136 1137
s 1138
= 1134 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 1132
= 1076 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
* 18 18
+ 1153 17
+ 127 1154
* 1155 1155
+ 1156 127
+ 142 1157
* 1158 1158
+ 1159 142
+ 480 1160
* 1161 1161
+ 1162 480
+ 772 1163
* 1164 1164
+ 1165 772
s 1166
+ 1167 1
v n13
s 1169
* 1170 1137
s 1171
= 1168 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 1166
= 1076 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
* 1045 142
* 1038 480
+ 1082 17
+ 910 127
+ 870 1
+ 772 5
+ 1190 1191
* 1192 1192
+ 1193 1190
+ 1189 1194
* 1195 1195
+ 1196 1189
+ 1188 1197
* 1198 1198
+ 1199 1188
+ 1187 1200
* 1201 1201
+ 1202 1187
+ 1186 1203
* 1204 1204
+ 1205 1186
= 1169 1206
imp 1207 89
imp 1185 1208
imp 1209 89
imp 1210 89
imp 1152 1211
imp 1212 89
imp 1213 89
imp 1117 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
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
imp 1114 1255
imp 1114 89
* 183 480
s 1258
= 7 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 5
= 772 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
+ 17 872
* 1273 1273
+ 1274 17
+ 127 1275
* 1276 1276
+ 1277 127
+ 142 1278
* 1279 1279
+ 1280 142
+ 480 1281
* 1282 1282
+ 1283 480
= 772 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1272 1304
imp 1305 89
imp 1257 1306
imp 1307 89
imp 1256 1308
imp 1309 89
imp 894 1310
imp 1081 1311
all 1312
all 1313
imp 1314 89
imp 1075 1315
imp 1316 89
imp 1317 89
imp 1074 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1070 1332
imp 1054 1333
imp 1037 1334
all 1335
all 1336
all 1337
+ 616 1
* 1083 870
s 1340
= 1339 1341
imp 1342 89
all 1343
imp 1344 89
* 1 1341
+ 1346 480
= 910 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1345 1352
imp 1353 89
= 772 872
imp 894 1303
imp 879 1356
all 1357
all 1358
imp 1359 89
imp 1355 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1354 1369
imp 1370 89
imp 1371 89
imp 1338 1372
imp 1373 89
imp 1374 89
imp 1032 1375
imp 1376 89
imp 1377 89
imp 1016 1378
imp 1379 89
= 615 1082
imp 1381 89
all 1382
imp 1383 89
= 636 1088
imp 1385 89
all 1386
imp 1387 89
s 1154
+ 1389 1
s 870
s 1391
* 1392 1038
s 1393
= 1390 1394
imp 1395 89
all 1396
imp 1397 89
* 1 1394
+ 1399 1154
= 1045 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1398 1405
imp 1406 89
+ 142 127
* 1408 1408
+ 1409 142
+ 480 1410
* 1411 1411
+ 1412 480
s 1413
+ 1414 1
= 1415 941
imp 1416 89
all 1417
imp 1418 89
+ 946 1413
= 17 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1419 1425
imp 1426 89
imp 1427 89
imp 1407 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
= 260 614
imp 1440 89
all 1441
imp 1442 89
= 59 616
imp 1444 89
all 1445
imp 1446 89
= 1 614
imp 270 1448
imp 1447 1449
all 1450
imp 1451 89
imp 1443 1452
imp 1453 89
= 624 1038
imp 1455 89
all 1456
imp 1457 89
= 624 127
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1458 1463
imp 1464 89
imp 1465 89
imp 1454 1466
imp 1467 89
s 910
* 1469 142
= 1470 870
s 1033
* 1472 1135
s 1473
= 1390 1474
imp 1475 89
all 1476
imp 1477 89
v n16
* 1 1474
+ 1480 1154
= 1479 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1478 1486
imp 1487 89
+ 772 127
* 1489 1489
+ 1490 772
+ 870 1491
* 1492 1492
+ 1493 870
s 1494
+ 1495 1
s 1045
* 1497 5
s 1498
= 1496 1499
imp 1500 89
all 1501
imp 1502 89
* 1 1499
+ 1504 1494
= 17 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1503 1510
imp 1511 89
imp 1512 89
imp 1488 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
* 1469 5
s 1525
= 1415 1526
imp 1527 89
all 1528
imp 1529 89
* 1 1526
+ 1531 1413
= 17 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1530 1537
imp 1538 89
imp 1539 89
imp 1488 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
= 772 246
= 480 69
imp 1553 89
imp 1552 1554
imp 1555 89
imp 1556 89
imp 1551 1557
imp 1558 89
imp 1559 89
imp 1524 1560
imp 1561 89
imp 1562 89
imp 1471 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1468 1580
imp 1468 89
* 1391 1038
s 1583
= 1390 1584
imp 1585 89
all 1586
imp 1587 89
* 1 1584
+ 1589 1154
= 1045 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1588 1595
imp 1596 89
imp 1597 1428
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1582 1608
imp 1609 89
imp 1581 1610
imp 1611 89
imp 1439 1612
imp 1388 1613
imp 1384 1614
imp 1380 1615
all 1616
all 1617
all 1618
all 1619
all 1620
all 1621
all 1622
all 1623
all 1624
all 1625
all 1626
imp 1627 1616
all 1628
all 1629
all 1630
all 1631
all 1632
all 1633
all 1634
all 1635
all 1636
all 1637
all 1638
= 8 614
imp 1640 89
all 1641
imp 1642 89
imp 554 268
imp 292 1644
imp 1643 1645
all 1646
= 260 333
imp 1648 89
all 1649
imp 1650 89
= 59 614
imp 1652 89
all 1653
imp 1654 89
= 1 333
imp 270 1656
imp 1655 1657
all 1658
imp 1659 89
imp 1651 1660
imp 1661 89
= 338 142
imp 1663 89
all 1664
imp 1665 89
= 338 17
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1666 1671
imp 1672 89
imp 1673 89
imp 1662 1674
imp 1675 89
* 5 17
= 338 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1666 1682
imp 1683 89
imp 1684 89
imp 1662 1685
imp 1686 89
imp 1676 1687
imp 1687 1676
imp 1689 89
imp 1688 1690
imp 1691 89
imp 1647 1692
all 1693
all 1694
all 1695
all 1696
= 8 127
imp 1698 89
all 1699
imp 1700 89
imp 292 555
imp 1701 1702
all 1703
= 8 142
imp 1705 89
all 1706
imp 1707 89
imp 1708 1702
all 1709
imp 1704 1710
imp 132 1711
all 1712
all 1713
all 1714
all 1715
= 5 70
imp 1717 325
imp 399 1718
all 1719
all 1720
all 1721
imp 1717 219
imp 376 1723
all 1724
all 1725
all 1726
* 183 1
= 5 1728
imp 1729 1710
imp 1662 1730
imp 1647 1731
all 1732
all 1733
all 1734
all 1735
= 260 480
imp 1737 89
all 1738
imp 1739 89
= 1 480
imp 270 1741
imp 776 1742
all 1743
imp 1744 89
imp 1740 1745
imp 1746 89
= 260 142
imp 1748 89
all 1749
imp 1750 89
= 1 142
imp 270 1752
imp 554 1753
all 1754
imp 1755 89
imp 1751 1756
imp 1757 89
= 142 127
imp 1759 89
= 5 246
* 127 480
* 1762 1
= 1763 17
imp 1764 89
all 1765
imp 1766 89
imp 250 1767
= 1763 5
imp 1769 89
all 1770
imp 1771 89
imp 457 1772
imp 1768 1773
imp 1761 1774
imp 376 1775
imp 1760 1776
imp 1758 1777
imp 1747 1778
all 1779
all 1780
all 1781
all 1782
all 1783
= 260 1045
imp 1785 89
all 1786
imp 1787 89
= 615 1083
imp 1789 89
all 1790
imp 1791 89
imp 325 89
imp 399 1793
imp 1794 89
imp 1608 1795
imp 1388 1796
imp 376 1797
imp 1792 1798
imp 1788 1799
imp 1380 1800
all 1801
all 1802
all 1803
all 1804
all 1805
all 1806
all 1807
all 1808
all 1809
all 1810
all 1811
imp 1812 1801
all 1813
all 1814
all 1815
all 1816
all 1817
all 1818
all 1819
all 1820
all 1821
all 1822
all 1823
+ 910 1
= 1825 51
imp 1826 89
all 1827
imp 1828 89
imp 1829 370
= 772 0
imp 1831 370
* 5 1169
s 1833
+ 1834 1
= 1835 921
imp 1836 89
all 1837
imp 1838 89
+ 926 1833
= 142 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1839 1845
imp 1846 89
imp 894 1847
imp 914 1848
all 1849
all 1850
= 636 941
imp 1852 89
all 1853
imp 1854 89
+ 946 127
= 17 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1855 1861
imp 1862 89
imp 1863 89
imp 1851 1864
imp 1865 89
imp 1866 89
imp 909 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
= 64 870
imp 1876 89
imp 1875 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
= 260 910
imp 1883 89
all 1884
imp 1885 89
imp 1831 89
* 910 1
= 1888 5
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1886 1894
imp 1895 89
imp 1882 1896
imp 1897 89
imp 1898 89
imp 1832 1899
imp 1900 89
imp 1901 89
imp 1830 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1829 394
= 142 0
imp 1909 394
= 184 870
imp 1911 89
all 1912
imp 1913 89
imp 1914 1848
all 1915
all 1916
* 616 5
s 1918
= 636 1919
imp 1920 89
all 1921
imp 1922 89
* 1 1919
+ 1924 127
= 17 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1923 1930
imp 1931 89
imp 1932 89
imp 1917 1933
imp 1934 89
imp 1935 89
imp 909 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
= 64 480
imp 1945 89
imp 1944 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1909 89
imp 1952 1893
imp 1886 1953
imp 1954 89
imp 1951 1955
imp 1956 89
imp 1957 89
imp 1910 1958
imp 1959 89
imp 1960 89
imp 1908 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 119
imp 1907 1967
all 1968
all 1969
= 480 0
imp 1971 370
= 64 772
imp 1973 89
imp 1875 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1971 89
imp 1980 1893
imp 1886 1981
imp 1982 89
imp 1979 1983
imp 1984 89
imp 1985 89
imp 1972 1986
imp 1987 89
imp 1988 89
imp 1830 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 694 394
= 64 142
imp 1996 89
imp 1944 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 694 89
imp 2003 1893
imp 1886 2004
imp 2005 89
imp 2002 2006
imp 2007 89
imp 2008 89
imp 1995 2009
imp 2010 89
imp 2011 89
imp 1908 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 119
imp 1994 2018
all 2019
all 2020
* 772 480
= 2022 0
imp 2023 370
* 870 772
= 64 2025
imp 2026 89
imp 1875 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2023 89
imp 2033 1893
imp 1886 2034
imp 2035 89
imp 2032 2036
imp 2037 89
imp 2038 89
imp 2024 2039
imp 2040 89
imp 2041 89
imp 1830 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
= 641 0
imp 2048 394
* 480 142
= 64 2050
imp 2051 89
imp 1944 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2048 89
imp 2058 1893
imp 1886 2059
imp 2060 89
imp 2057 2061
imp 2062 89
imp 2063 89
imp 2049 2064
imp 2065 89
imp 2066 89
imp 1908 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 119
imp 2047 2073
all 2074
all 2075
imp 2021 2076
imp 1970 2077
imp 325 2078
imp 399 2079
imp 376 2080
imp 700 2081
imp 1747 2082
all 2083
all 2084
all 2085
all 2086
all 2087
imp 2088 2083
all 2089
all 2090
all 2091
all 2092
all 2093
* 5 1479
s 2095
+ 2096 1
= 2097 921
imp 2098 89
all 2099
imp 2100 89
+ 926 2095
= 142 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2101 2107
imp 2108 89
imp 894 2109
imp 914 2110
all 2111
all 2112
imp 2113 1864
imp 2114 89
imp 2115 89
imp 909 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
* 772 5
+ 17 2125
* 772 1
+ 51 2127
= 2126 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2124 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
= 184 772
imp 2142 89
all 2143
imp 2144 89
v n17
* 5 2146
s 2147
+ 2148 1
= 2149 921
imp 2150 89
all 2151
imp 2152 89
+ 926 2147
= 142 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2153 2159
imp 2160 89
imp 894 2161
imp 2145 2162
all 2163
all 2164
s 621
= 636 2166
imp 2167 89
all 2168
imp 2169 89
* 1 2166
+ 2171 127
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
imp 2179 89
imp 2165 2180
imp 2181 89
imp 2182 89
imp 909 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
* 870 5
+ 17 2192
* 870 1
+ 51 2194
= 2193 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2191 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 582 2209
imp 325 2210
all 2211
= 516 17
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
= 1017 875
imp 2218 89
all 2219
imp 2220 89
= 1017 870
imp 2222 89
all 2223
imp 2224 89
= 321 480
imp 2226 89
all 2227
imp 2228 89
* 870 480
s 2230
+ 2231 1
= 2232 1136
imp 2233 89
all 2234
imp 2235 89
= 8 870
imp 2237 89
all 2238
imp 2239 89
= 59 1479
imp 2241 89
all 2242
imp 2243 89
imp 2244 776
imp 292 2245
imp 2240 2246
all 2247
= 1888 2230
imp 2249 89
all 2250
imp 2251 89
* 910 870
* 2253 1
= 2254 2230
imp 2255 89
all 2256
imp 2257 89
imp 2252 2258
* 1083 1135
s 2260
= 1390 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 1154
= 1479 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
= 1496 1526
imp 2275 89
all 2276
imp 2277 89
+ 1531 1494
= 17 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
imp 2286 89
imp 2274 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
* 1038 910
s 2299
* 2300 5
s 2301
= 1415 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 1413
= 17 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
imp 2315 89
imp 2274 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
+ 1033 1
= 2328 51
imp 2329 89
all 2330
imp 2331 89
imp 2332 370
imp 1909 370
imp 914 2162
all 2335
all 2336
imp 2337 1864
imp 2338 89
imp 2339 89
imp 909 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 1946
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
= 260 1033
imp 2354 89
all 2355
imp 2356 89
* 1033 1
= 2358 5
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 1952 2363
imp 2357 2364
imp 2365 89
imp 2353 2366
imp 2367 89
imp 2368 89
imp 2334 2369
imp 2370 89
imp 2371 89
imp 2333 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2332 394
imp 1831 394
imp 1914 2162
all 2380
all 2381
imp 2382 1933
imp 2383 89
imp 2384 89
imp 909 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 1877
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 1887 2363
imp 2357 2399
imp 2400 89
imp 2398 2401
imp 2402 89
imp 2403 89
imp 2379 2404
imp 2405 89
imp 2406 89
imp 2378 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 119
imp 2377 2413
all 2414
all 2415
imp 694 370
imp 2348 1997
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2003 2363
imp 2357 2423
imp 2424 89
imp 2422 2425
imp 2426 89
imp 2427 89
imp 2417 2428
imp 2429 89
imp 2430 89
imp 2333 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 1971 394
imp 2393 1974
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 1980 2363
imp 2357 2443
imp 2444 89
imp 2442 2445
imp 2446 89
imp 2447 89
imp 2437 2448
imp 2449 89
imp 2450 89
imp 2378 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 119
imp 2436 2457
all 2458
all 2459
imp 2460 89
imp 2416 2461
imp 2462 89
imp 2327 2463
imp 2298 2464
imp 2259 2465
imp 2248 2466
imp 2236 2467
imp 2229 2468
imp 2225 2469
imp 2221 2470
all 2471
all 2472
all 2473
all 2474
all 2475
s 939
+ 2477 1
= 2478 875
imp 2479 89
all 2480
imp 2481 89
= 2478 870
imp 2483 89
all 2484
imp 2485 89
= 8 1391
imp 2487 89
all 2488
imp 2489 89
imp 2490 2246
all 2491
s 1083
* 2493 1135
s 2494
= 1390 2495
imp 2496 89
all 2497
imp 2498 89
* 1 2495
+ 2500 1154
= 1479 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2499 2506
imp 2507 89
imp 2508 2287
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2508 2316
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 2463
imp 2519 2531
imp 2259 2532
imp 2492 2533
imp 2236 2534
imp 2229 2535
imp 2486 2536
imp 2482 2537
all 2538
all 2539
all 2540
all 2541
all 2542
imp 2476 2543
imp 2217 2544
imp 277 2545
imp 2212 2546
imp 2141 2547
imp 376 2548
imp 1758 2549
imp 1788 2550
imp 1380 2551
imp 2088 2552
imp 1812 2553
imp 1627 2554
all 2555
all 2556
all 2557
all 2558
all 2559
all 2560
all 2561
all 2562
all 2563
all 2564
all 2565
= 910 872
= 184 1136
imp 2568 89
all 2569
imp 2570 89
v n22
* 5 2572
s 2573
+ 2574 1
= 2575 921
imp 2576 89
all 2577
imp 2578 89
+ 926 2573
= 142 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2579 2585
imp 2586 89
imp 894 2587
imp 914 2588
all 2589
all 2590
imp 2591 955
imp 2592 89
imp 2593 89
imp 909 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 995
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 894 2610
imp 2571 2611
all 2612
all 2613
imp 2614 89
imp 2567 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
+ 1391 1
* 51 910
s 2625
= 2624 2626
imp 2627 89
all 2628
imp 2629 89
* 1 2626
+ 2631 870
= 1082 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2630 2637
imp 2638 89
= 636 1169
imp 2640 89
all 2641
imp 2642 89
* 333 1045
s 2644
= 184 2645
imp 2646 89
all 2647
imp 2648 89
* 1 2645
+ 2650 17
= 1033 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2649 2656
imp 2657 89
* 1055 1045
s 2659
= 7 2660
imp 2661 89
all 2662
imp 2663 89
* 1 2660
+ 2665 5
= 1033 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2664 2671
imp 2672 89
v n20
s 2674
= 184 2675
imp 2676 89
all 2677
imp 2678 89
= 1100 2674
imp 2680 89
all 2681
imp 2682 89
imp 2683 1109
imp 2684 89
imp 2685 89
imp 1099 2686
imp 2687 89
imp 2688 1255
imp 2688 89
imp 2690 1306
imp 2691 89
imp 2689 2692
imp 2693 89
imp 894 2694
imp 2679 2695
all 2696
all 2697
imp 2698 89
imp 1075 2699
imp 2700 89
imp 2701 89
imp 1074 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2673 2716
imp 2658 2717
imp 2643 2718
all 2719
all 2720
all 2721
* 1088 910
s 2723
= 1017 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 772
= 1082 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
imp 2571 1356
all 2738
all 2739
imp 2740 89
imp 873 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2737 2750
imp 2751 89
imp 2752 89
imp 2722 2753
imp 2754 89
imp 2755 89
imp 2639 2756
imp 2757 89
imp 2758 89
imp 2623 2759
imp 2760 89
= 184 1082
imp 2762 89
all 2763
imp 2764 89
imp 2765 2162
all 2766
all 2767
* 1391 5
s 2769
= 636 2770
imp 2771 89
all 2772
imp 2773 89
* 1 2770
+ 2775 127
= 17 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2774 2781
imp 2782 89
imp 2783 89
imp 2768 2784
imp 2785 89
imp 2786 89
imp 909 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 2203
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
* 5 1137
s 2801
+ 2802 1
= 2803 921
imp 2804 89
all 2805
imp 2806 89
+ 926 2801
= 142 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2807 2813
imp 2814 89
imp 894 2815
imp 2145 2816
all 2817
all 2818
imp 2819 2180
imp 2820 89
imp 2821 89
imp 909 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
* 910 5
+ 17 2831
+ 51 1888
= 2832 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2830 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 650 2847
imp 325 2848
all 2849
= 260 127
imp 2851 89
all 2852
imp 2853 89
imp 270 371
imp 427 2855
all 2856
imp 2857 89
imp 2854 2858
imp 2859 89
= 483 127
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
= 1017 1136
imp 2866 89
all 2867
imp 2868 89
= 1017 910
imp 2870 89
all 2871
imp 2872 89
* 910 480
s 2874
+ 2875 1
s 1479
= 2876 2877
imp 2878 89
all 2879
imp 2880 89
= 59 2146
imp 2882 89
all 2883
imp 2884 89
imp 2885 776
imp 292 2886
imp 2240 2887
all 2888
* 1082 1
= 2890 2874
imp 2891 89
all 2892
imp 2893 89
* 1082 910
* 2895 1
= 2896 2874
imp 2897 89
all 2898
imp 2899 89
imp 2894 2900
* 1083 1479
s 2902
= 1390 2903
imp 2904 89
all 2905
imp 2906 89
* 1 2903
+ 2908 1154
= 2146 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2907 2914
imp 2915 89
imp 2916 2287
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
* 1045 910
s 2928
* 2929 5
s 2930
= 1415 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 1413
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2944 89
imp 2916 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
+ 1169 1
= 2957 51
imp 2958 89
all 2959
imp 2960 89
imp 2961 370
imp 914 2816
all 2963
all 2964
imp 2965 1864
imp 2966 89
imp 2967 89
imp 909 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 1946
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
= 260 1169
imp 2982 89
all 2983
imp 2984 89
* 1169 1
= 2986 5
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 1952 2991
imp 2985 2992
imp 2993 89
imp 2981 2994
imp 2995 89
imp 2996 89
imp 2334 2997
imp 2998 89
imp 2999 89
imp 2962 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 2961 394
imp 1914 2816
all 3007
all 3008
imp 3009 1933
imp 3010 89
imp 3011 89
imp 909 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 1877
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 1887 2991
imp 2985 3026
imp 3027 89
imp 3025 3028
imp 3029 89
imp 3030 89
imp 2379 3031
imp 3032 89
imp 3033 89
imp 3006 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 119
imp 3005 3040
all 3041
all 3042
imp 2976 1997
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 2003 2991
imp 2985 3049
imp 3050 89
imp 3048 3051
imp 3052 89
imp 3053 89
imp 2417 3054
imp 3055 89
imp 3056 89
imp 2962 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3020 1974
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 1980 2991
imp 2985 3068
imp 3069 89
imp 3067 3070
imp 3071 89
imp 3072 89
imp 2437 3073
imp 3074 89
imp 3075 89
imp 3006 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 119
imp 3062 3082
all 3083
all 3084
imp 3085 89
imp 3043 3086
imp 3087 89
imp 2956 3088
imp 2927 3089
imp 2901 3090
imp 2889 3091
imp 2881 3092
imp 2229 3093
imp 2873 3094
imp 2869 3095
all 3096
all 3097
all 3098
all 3099
all 3100
= 2478 1136
imp 3102 89
all 3103
imp 3104 89
= 2478 910
imp 3106 89
all 3107
imp 3108 89
imp 2490 2887
all 3110
* 2493 1479
s 3112
= 1390 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 1154
= 2146 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
imp 3126 2287
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3126 2945
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 3088
imp 3137 3149
imp 2901 3150
imp 3111 3151
imp 2881 3152
imp 2229 3153
imp 3109 3154
imp 3105 3155
all 3156
all 3157
all 3158
all 3159
all 3160
imp 3101 3161
imp 2865 3162
imp 2860 3163
imp 2850 3164
imp 2800 3165
imp 700 3166
imp 1747 3167
imp 2357 3168
imp 2761 3169
imp 2088 3170
imp 1812 3171
imp 1627 3172
= 1082 872
= 184 2877
imp 3175 89
all 3176
imp 3177 89
v n23
* 5 3179
s 3180
+ 3181 1
= 3182 921
imp 3183 89
all 3184
imp 3185 89
+ 926 3180
= 142 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
imp 894 3194
imp 914 3195
all 3196
all 3197
imp 3198 955
imp 3199 89
imp 3200 89
imp 909 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 995
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 894 3217
imp 3178 3218
all 3219
all 3220
imp 3221 89
imp 3174 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
+ 1469 1
* 51 1082
s 3232
= 3231 3233
imp 3234 89
all 3235
imp 3236 89
* 1 3233
+ 3238 910
= 1038 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
= 636 874
imp 3247 89
all 3248
imp 3249 89
* 333 1033
s 3251
= 184 3252
imp 3253 89
all 3254
imp 3255 89
* 1 3252
+ 3257 17
= 1169 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3256 3263
imp 3264 89
* 1055 1033
s 3266
= 7 3267
imp 3268 89
all 3269
imp 3270 89
* 1 3267
+ 3272 5
= 1169 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3271 3278
imp 3279 89
= 184 1115
imp 3281 89
all 3282
imp 3283 89
= 1100 915
imp 3285 89
all 3286
imp 3287 89
imp 3288 1109
imp 3289 89
imp 3290 89
imp 1099 3291
imp 3292 89
imp 3293 1255
imp 3293 89
imp 3295 1306
imp 3296 89
imp 3294 3297
imp 3298 89
imp 894 3299
imp 3284 3300
all 3301
all 3302
imp 3303 89
imp 1075 3304
imp 3305 89
imp 3306 89
imp 1074 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3280 3321
imp 3265 3322
imp 3250 3323
all 3324
all 3325
all 3326
* 1497 1082
s 3328
= 2624 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 870
= 1038 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3178 1356
all 3343
all 3344
imp 3345 89
imp 2567 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3342 3355
imp 3356 89
imp 3357 89
imp 3327 3358
imp 3359 89
imp 3360 89
imp 3246 3361
imp 3362 89
imp 3363 89
imp 3230 3364
imp 3365 89
= 260 772
imp 3367 89
all 3368
imp 3369 89
= 59 870
imp 3371 89
all 3372
imp 3373 89
= 1 772
imp 270 3375
imp 3374 3376
all 3377
imp 3378 89
imp 3370 3379
imp 3380 89
= 184 1038
imp 3382 89
all 3383
imp 3384 89
imp 3385 2816
all 3386
all 3387
= 636 1526
imp 3389 89
all 3390
imp 3391 89
+ 1531 127
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3392 3398
imp 3399 89
imp 3400 89
imp 3388 3401
imp 3402 89
imp 3403 89
imp 909 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 2841
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
= 7 772
imp 3418 89
all 3419
imp 3420 89
* 5 1076
s 3422
+ 3423 1
= 3424 921
imp 3425 89
all 3426
imp 3427 89
+ 926 3422
= 142 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 894 3436
imp 2145 3437
all 3438
all 3439
imp 3440 2180
imp 3441 89
imp 3442 89
imp 909 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
* 1082 5
+ 17 3452
+ 51 2890
= 3453 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3451 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3421 3468
imp 325 3469
all 3470
= 2127 17
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
= 1017 2877
imp 3477 89
all 3478
imp 3479 89
s 2146
= 2232 3481
imp 3482 89
all 3483
imp 3484 89
= 59 1137
imp 3486 89
all 3487
imp 3488 89
imp 3489 776
imp 292 3490
imp 2240 3491
all 3492
* 1038 1
= 3494 2230
imp 3495 89
all 3496
imp 3497 89
* 1038 870
* 3499 1
= 3500 2230
imp 3501 89
all 3502
imp 3503 89
imp 3498 3504
* 1083 2146
s 3506
= 1390 3507
imp 3508 89
all 3509
imp 3510 89
* 1 3507
+ 3512 1154
= 1137 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3511 3518
imp 3519 89
imp 3520 2287
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3520 2316
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
+ 874 1
= 3543 51
imp 3544 89
all 3545
imp 3546 89
imp 3547 370
imp 914 3437
all 3549
all 3550
imp 3551 1864
imp 3552 89
imp 3553 89
imp 909 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 1946
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
= 260 874
imp 3568 89
all 3569
imp 3570 89
* 874 1
= 3572 5
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 1952 3577
imp 3571 3578
imp 3579 89
imp 3567 3580
imp 3581 89
imp 3582 89
imp 2334 3583
imp 3584 89
imp 3585 89
imp 3548 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3547 394
imp 1914 3437
all 3593
all 3594
imp 3595 1933
imp 3596 89
imp 3597 89
imp 909 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 1877
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 1887 3577
imp 3571 3612
imp 3613 89
imp 3611 3614
imp 3615 89
imp 3616 89
imp 2379 3617
imp 3618 89
imp 3619 89
imp 3592 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 119
imp 3591 3626
all 3627
all 3628
imp 3562 1997
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 2003 3577
imp 3571 3635
imp 3636 89
imp 3634 3637
imp 3638 89
imp 3639 89
imp 2417 3640
imp 3641 89
imp 3642 89
imp 3548 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3606 1974
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 1980 3577
imp 3571 3654
imp 3655 89
imp 3653 3656
imp 3657 89
imp 3658 89
imp 2437 3659
imp 3660 89
imp 3661 89
imp 3592 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 119
imp 3648 3668
all 3669
all 3670
imp 3671 89
imp 3629 3672
imp 3673 89
imp 3542 3674
imp 3531 3675
imp 3505 3676
imp 3493 3677
imp 3485 3678
imp 2229 3679
imp 2225 3680
imp 3480 3681
all 3682
all 3683
all 3684
all 3685
all 3686
= 2478 2877
imp 3688 89
all 3689
imp 3690 89
imp 2490 3491
all 3692
* 2493 2146
s 3694
= 1390 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 1154
= 1137 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
imp 3708 2287
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3708 2316
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 3674
imp 3719 3731
imp 3505 3732
imp 3693 3733
imp 3485 3734
imp 2229 3735
imp 2486 3736
imp 3691 3737
all 3738
all 3739
all 3740
all 3741
all 3742
imp 3687 3743
imp 3476 3744
imp 277 3745
imp 3471 3746
imp 3417 3747
imp 2229 3748
imp 3381 3749
imp 2985 3750
imp 3366 3751
imp 2088 3752
imp 1812 3753
imp 1627 3754
all 3755
= 1038 872
= 184 3481
imp 3758 89
all 3759
imp 3760 89
v n24
* 5 3762
s 3763
+ 3764 1
= 3765 921
imp 3766 89
all 3767
imp 3768 89
+ 926 3763
= 142 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3769 3775
imp 3776 89
imp 894 3777
imp 914 3778
all 3779
all 3780
imp 3781 955
imp 3782 89
imp 3783 89
imp 909 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 995
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 894 3800
imp 3761 3801
all 3802
all 3803
imp 3804 89
imp 3757 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
+ 1083 1
* 51 1038
s 3815
= 3814 3816
imp 3817 89
all 3818
imp 3819 89
* 1 3816
+ 3821 1082
= 1045 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3820 3827
imp 3828 89
= 636 1135
imp 3830 89
all 3831
imp 3832 89
* 333 1169
s 3834
= 184 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 17
= 874 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
* 1055 1169
s 3849
= 7 3850
imp 3851 89
all 3852
imp 3853 89
* 1 3850
+ 3855 5
= 874 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3854 3861
imp 3862 89
s 2572
= 184 3864
imp 3865 89
all 3866
imp 3867 89
= 1100 2572
imp 3869 89
all 3870
imp 3871 89
imp 3872 1109
imp 3873 89
imp 3874 89
imp 1099 3875
imp 3876 89
imp 3877 1255
imp 3877 89
imp 3879 1306
imp 3880 89
imp 3878 3881
imp 3882 89
imp 894 3883
imp 3868 3884
all 3885
all 3886
imp 3887 89
imp 1075 3888
imp 3889 89
imp 3890 89
imp 1074 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3863 3905
imp 3848 3906
imp 3833 3907
all 3908
all 3909
all 3910
* 1472 1038
s 3912
= 3231 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 910
= 1045 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
imp 3761 1356
all 3927
all 3928
imp 3929 89
imp 3174 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3926 3939
imp 3940 89
imp 3941 89
imp 3911 3942
imp 3943 89
imp 3944 89
imp 3829 3945
imp 3946 89
imp 3947 89
imp 3813 3948
imp 3949 89
= 260 870
imp 3951 89
all 3952
imp 3953 89
= 59 910
imp 3955 89
all 3956
imp 3957 89
= 1 870
imp 270 3959
imp 3958 3960
all 3961
imp 3962 89
imp 3954 3963
imp 3964 89
imp 3562 3462
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
* 5 2674
s 3971
+ 3972 1
= 3973 921
imp 3974 89
all 3975
imp 3976 89
+ 926 3971
= 142 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3977 3983
imp 3984 89
imp 894 3985
imp 2145 3986
all 3987
all 3988
imp 3989 2180
imp 3990 89
imp 3991 89
imp 909 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
* 1038 5
+ 17 4001
+ 51 3494
= 4002 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4000 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 582 4017
imp 325 4018
all 4019
= 2194 17
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
= 1017 3481
imp 4026 89
all 4027
imp 4028 89
s 1137
= 2232 4030
imp 4031 89
all 4032
imp 4033 89
= 59 1076
imp 4035 89
all 4036
imp 4037 89
imp 4038 776
imp 292 4039
imp 2240 4040
all 4041
* 1083 1137
s 4043
= 1390 4044
imp 4045 89
all 4046
imp 4047 89
* 1 4044
+ 4049 1154
= 1076 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4048 4055
imp 4056 89
imp 4057 2287
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4057 2316
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
+ 1135 1
= 4080 51
imp 4081 89
all 4082
imp 4083 89
imp 4084 370
imp 914 3986
all 4086
all 4087
imp 4088 1864
imp 4089 89
imp 4090 89
imp 909 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 1946
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
= 260 1135
imp 4105 89
all 4106
imp 4107 89
* 1135 1
= 4109 5
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 1952 4114
imp 4108 4115
imp 4116 89
imp 4104 4117
imp 4118 89
imp 4119 89
imp 2334 4120
imp 4121 89
imp 4122 89
imp 4085 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4084 394
imp 1914 3986
all 4130
all 4131
imp 4132 1933
imp 4133 89
imp 4134 89
imp 909 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 1877
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 1887 4114
imp 4108 4149
imp 4150 89
imp 4148 4151
imp 4152 89
imp 4153 89
imp 2379 4154
imp 4155 89
imp 4156 89
imp 4129 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 119
imp 4128 4163
all 4164
all 4165
imp 4099 1997
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 2003 4114
imp 4108 4172
imp 4173 89
imp 4171 4174
imp 4175 89
imp 4176 89
imp 2417 4177
imp 4178 89
imp 4179 89
imp 4085 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4143 1974
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 1980 4114
imp 4108 4191
imp 4192 89
imp 4190 4193
imp 4194 89
imp 4195 89
imp 2437 4196
imp 4197 89
imp 4198 89
imp 4129 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 119
imp 4185 4205
all 4206
all 4207
imp 4208 89
imp 4166 4209
imp 4210 89
imp 4079 4211
imp 4068 4212
imp 2259 4213
imp 4042 4214
imp 4034 4215
imp 2229 4216
imp 2225 4217
imp 4029 4218
all 4219
all 4220
all 4221
all 4222
all 4223
= 2478 3481
imp 4225 89
all 4226
imp 4227 89
imp 2490 4040
all 4229
* 2493 1137
s 4231
= 1390 4232
imp 4233 89
all 4234
imp 4235 89
* 1 4232
+ 4237 1154
= 1076 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4236 4243
imp 4244 89
imp 4245 2287
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4245 2316
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 4211
imp 4256 4268
imp 2259 4269
imp 4230 4270
imp 4034 4271
imp 2229 4272
imp 2486 4273
imp 4228 4274
all 4275
all 4276
all 4277
all 4278
all 4279
imp 4224 4280
imp 4025 4281
imp 277 4282
imp 4020 4283
imp 3970 4284
imp 376 4285
imp 3965 4286
imp 3571 4287
imp 3950 4288
imp 2088 4289
imp 1812 4290
imp 1627 4291
all 4292
all 4293
= 1045 872
= 184 4030
imp 4296 89
all 4297
imp 4298 89
v n25
* 5 4300
s 4301
+ 4302 1
= 4303 921
imp 4304 89
all 4305
imp 4306 89
+ 926 4301
= 142 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4307 4313
imp 4314 89
imp 894 4315
imp 914 4316
all 4317
all 4318
imp 4319 955
imp 4320 89
imp 4321 89
imp 909 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 995
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 894 4338
imp 4299 4339
all 4340
all 4341
imp 4342 89
imp 4295 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
+ 1088 1
* 51 1045
s 4353
= 4352 4354
imp 4355 89
all 4356
imp 4357 89
* 1 4354
+ 4359 1038
= 1033 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4358 4365
imp 4366 89
= 636 1479
imp 4368 89
all 4369
imp 4370 89
* 333 874
s 4372
= 184 4373
imp 4374 89
all 4375
imp 4376 89
* 1 4373
+ 4378 17
= 1135 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4377 4384
imp 4385 89
* 1055 874
s 4387
= 7 4388
imp 4389 89
all 4390
imp 4391 89
* 1 4388
+ 4393 5
= 1135 4394
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
imp 4392 4399
imp 4400 89
s 3179
= 184 4402
imp 4403 89
all 4404
imp 4405 89
= 1100 3179
imp 4407 89
all 4408
imp 4409 89
imp 4410 1109
imp 4411 89
imp 4412 89
imp 1099 4413
imp 4414 89
imp 4415 1255
imp 4415 89
imp 4417 1306
imp 4418 89
imp 4416 4419
imp 4420 89
imp 894 4421
imp 4406 4422
all 4423
all 4424
imp 4425 89
imp 1075 4426
imp 4427 89
imp 4428 89
imp 1074 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4401 4443
imp 4386 4444
imp 4371 4445
all 4446
all 4447
all 4448
* 1170 1045
s 4450
= 3814 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 1082
= 1033 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
imp 4299 1356
all 4465
all 4466
imp 4467 89
imp 3757 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4464 4477
imp 4478 89
imp 4479 89
imp 4449 4480
imp 4481 89
imp 4482 89
imp 4367 4483
imp 4484 89
imp 4485 89
imp 4351 4486
imp 4487 89
imp 4099 2136
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 2145 935
all 4494
all 4495
imp 4496 2180
imp 4497 89
imp 4498 89
imp 909 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 2203
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 582 4513
imp 325 4514
all 4515
= 1017 4030
imp 4517 89
all 4518
imp 4519 89
= 2232 1077
imp 4521 89
all 4522
imp 4523 89
= 59 2674
imp 4525 89
all 4526
imp 4527 89
imp 4528 776
imp 292 4529
imp 2240 4530
all 4531
* 1083 1076
s 4533
= 1390 4534
imp 4535 89
all 4536
imp 4537 89
* 1 4534
+ 4539 1154
= 2674 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4538 4545
imp 4546 89
imp 4547 2287
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4547 2316
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 2463
imp 4558 4570
imp 2259 4571
imp 4532 4572
imp 4524 4573
imp 2229 4574
imp 2225 4575
imp 4520 4576
all 4577
all 4578
all 4579
all 4580
all 4581
= 2478 4030
imp 4583 89
all 4584
imp 4585 89
imp 2490 4530
all 4587
* 2493 1076
s 4589
= 1390 4590
imp 4591 89
all 4592
imp 4593 89
* 1 4590
+ 4595 1154
= 2674 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4594 4601
imp 4602 89
imp 4603 2287
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4603 2316
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 2463
imp 4614 4626
imp 2259 4627
imp 4588 4628
imp 4524 4629
imp 2229 4630
imp 2486 4631
imp 4586 4632
all 4633
all 4634
all 4635
all 4636
all 4637
imp 4582 4638
imp 2217 4639
imp 277 4640
imp 4516 4641
imp 4493 4642
imp 376 4643
imp 1758 4644
imp 4108 4645
imp 4488 4646
imp 2088 4647
imp 1812 4648
imp 1627 4649
all 4650
all 4651
all 4652
= 1033 872
v n26
* 5 4655
s 4656
+ 4657 1
= 4658 921
imp 4659 89
all 4660
imp 4661 89
+ 926 4656
= 142 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4662 4668
imp 4669 89
imp 894 4670
imp 914 4671
all 4672
all 4673
imp 4674 955
imp 4675 89
imp 4676 89
imp 909 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 995
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 894 4693
imp 1081 4694
all 4695
all 4696
imp 4697 89
imp 4654 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
+ 1497 1
* 51 1033
s 4708
= 4707 4709
imp 4710 89
all 4711
imp 4712 89
* 1 4709
+ 4714 1045
= 1169 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
= 636 2146
imp 4723 89
all 4724
imp 4725 89
* 333 1135
s 4727
= 184 4728
imp 4729 89
all 4730
imp 4731 89
* 1 4728
+ 4733 17
= 1479 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 4732 4739
imp 4740 89
* 1055 1135
s 4742
= 7 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 5
= 1479 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
s 3762
= 184 4757
imp 4758 89
all 4759
imp 4760 89
= 1100 3762
imp 4762 89
all 4763
imp 4764 89
imp 4765 1109
imp 4766 89
imp 4767 89
imp 1099 4768
imp 4769 89
imp 4770 1255
imp 4770 89
imp 4772 1306
imp 4773 89
imp 4771 4774
imp 4775 89
imp 894 4776
imp 4761 4777
all 4778
all 4779
imp 4780 89
imp 1075 4781
imp 4782 89
imp 4783 89
imp 1074 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4756 4798
imp 4741 4799
imp 4726 4800
all 4801
all 4802
all 4803
* 875 1033
s 4805
= 1339 4806
imp 4807 89
all 4808
imp 4809 89
* 1 4806
+ 4811 480
= 1169 4812
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 4810 4817
imp 4818 89
imp 1081 1356
all 4820
all 4821
imp 4822 89
imp 1355 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 4819 4832
imp 4833 89
imp 4834 89
imp 4804 4835
imp 4836 89
imp 4837 89
imp 4722 4838
imp 4839 89
imp 4840 89
imp 4706 4841
imp 4842 89
= 260 1479
imp 4844 89
all 4845
imp 4846 89
imp 938 1864
imp 4848 89
imp 4849 89
imp 909 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 2136
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 2145 2588
all 4864
all 4865
imp 4866 2180
imp 4867 89
imp 4868 89
imp 909 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 2203
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 582 4883
imp 325 4884
all 4885
= 1017 1077
imp 4887 89
all 4888
imp 4889 89
= 2232 2675
imp 4891 89
all 4892
imp 4893 89
= 59 915
imp 4895 89
all 4896
imp 4897 89
imp 4898 776
imp 292 4899
imp 2240 4900
all 4901
* 1083 2674
s 4903
= 1390 4904
imp 4905 89
all 4906
imp 4907 89
* 1 4904
+ 4909 1154
= 915 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4908 4915
imp 4916 89
imp 4917 2287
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
imp 4917 2316
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 2463
imp 4928 4940
imp 2259 4941
imp 4902 4942
imp 4894 4943
imp 2229 4944
imp 2225 4945
imp 4890 4946
all 4947
all 4948
all 4949
all 4950
all 4951
= 2478 1077
imp 4953 89
all 4954
imp 4955 89
imp 2490 4900
all 4957
* 2493 2674
s 4959
= 1390 4960
imp 4961 89
all 4962
imp 4963 89
* 1 4960
+ 4965 1154
= 915 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4964 4971
imp 4972 89
imp 4973 2287
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4973 2316
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 2463
imp 4984 4996
imp 2259 4997
imp 4958 4998
imp 4894 4999
imp 2229 5000
imp 2486 5001
imp 4956 5002
all 5003
all 5004
all 5005
all 5006
all 5007
imp 4952 5008
imp 2217 5009
imp 277 5010
imp 4886 5011
imp 4863 5012
imp 376 5013
imp 1758 5014
imp 4847 5015
imp 4843 5016
imp 2088 5017
imp 1812 5018
imp 1627 5019
all 5020
all 5021
all 5022
all 5023
v n27
* 5 5025
s 5026
+ 5027 1
= 5028 921
imp 5029 89
all 5030
imp 5031 89
+ 926 5026
= 142 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5032 5038
imp 5039 89
imp 894 5040
imp 914 5041
all 5042
all 5043
imp 5044 955
imp 5045 89
imp 5046 89
imp 909 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 995
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 894 5063
imp 2679 5064
all 5065
all 5066
imp 5067 89
imp 873 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
* 51 1169
s 5077
= 1017 5078
imp 5079 89
all 5080
imp 5081 89
* 1 5078
+ 5083 772
= 874 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5082 5089
imp 5090 89
= 636 1137
imp 5092 89
all 5093
imp 5094 89
* 333 1479
s 5096
= 184 5097
imp 5098 89
all 5099
imp 5100 89
* 1 5097
+ 5102 17
= 2146 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5101 5108
imp 5109 89
* 1055 1479
s 5111
= 7 5112
imp 5113 89
all 5114
imp 5115 89
* 1 5112
+ 5117 5
= 2146 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5116 5123
imp 5124 89
s 4300
= 184 5126
imp 5127 89
all 5128
imp 5129 89
= 1100 4300
imp 5131 89
all 5132
imp 5133 89
imp 5134 1109
imp 5135 89
imp 5136 89
imp 1099 5137
imp 5138 89
imp 5139 1255
imp 5139 89
imp 5141 1306
imp 5142 89
imp 5140 5143
imp 5144 89
imp 894 5145
imp 5130 5146
all 5147
all 5148
imp 5149 89
imp 1075 5150
imp 5151 89
imp 5152 89
imp 1074 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5125 5167
imp 5110 5168
imp 5095 5169
all 5170
all 5171
all 5172
* 1136 1169
s 5174
= 1339 5175
imp 5176 89
all 5177
imp 5178 89
* 1 5175
+ 5180 480
= 874 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5179 5186
imp 5187 89
imp 2679 1356
all 5189
all 5190
imp 5191 89
imp 1355 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5188 5201
imp 5202 89
imp 5203 89
imp 5173 5204
imp 5205 89
imp 5206 89
imp 5091 5207
imp 5208 89
imp 5209 89
imp 5076 5210
imp 5211 89
= 260 2146
imp 5213 89
all 5214
imp 5215 89
imp 2591 1864
imp 5217 89
imp 5218 89
imp 909 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 2136
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 2145 3195
all 5233
all 5234
imp 5235 2180
imp 5236 89
imp 5237 89
imp 909 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 2203
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 582 5252
imp 325 5253
all 5254
= 1017 2675
imp 5256 89
all 5257
imp 5258 89
= 2232 1115
imp 5260 89
all 5261
imp 5262 89
= 59 2572
imp 5264 89
all 5265
imp 5266 89
imp 5267 776
imp 292 5268
imp 2240 5269
all 5270
* 1083 915
s 5272
= 1390 5273
imp 5274 89
all 5275
imp 5276 89
* 1 5273
+ 5278 1154
= 2572 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5277 5284
imp 5285 89
imp 5286 2287
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5286 2316
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 2463
imp 5297 5309
imp 2259 5310
imp 5271 5311
imp 5263 5312
imp 2229 5313
imp 2225 5314
imp 5259 5315
all 5316
all 5317
all 5318
all 5319
all 5320
= 2478 2675
imp 5322 89
all 5323
imp 5324 89
imp 2490 5269
all 5326
* 2493 915
s 5328
= 1390 5329
imp 5330 89
all 5331
imp 5332 89
* 1 5329
+ 5334 1154
= 2572 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5333 5340
imp 5341 89
imp 5342 2287
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5342 2316
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 2463
imp 5353 5365
imp 2259 5366
imp 5327 5367
imp 5263 5368
imp 2229 5369
imp 2486 5370
imp 5325 5371
all 5372
all 5373
all 5374
all 5375
all 5376
imp 5321 5377
imp 2217 5378
imp 277 5379
imp 5255 5380
imp 5232 5381
imp 376 5382
imp 1758 5383
imp 5216 5384
imp 5212 5385
imp 2088 5386
imp 1812 5387
imp 1627 5388
all 5389
all 5390
all 5391
all 5392
all 5393
v n28
* 5 5395
s 5396
+ 5397 1
= 5398 921
imp 5399 89
all 5400
imp 5401 89
+ 926 5396
= 142 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5402 5408
imp 5409 89
imp 894 5410
imp 914 5411
all 5412
all 5413
imp 5414 955
imp 5415 89
imp 5416 89
imp 909 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 995
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 894 5433
imp 3284 5434
all 5435
all 5436
imp 5437 89
imp 873 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
= 1135 1025
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 1023 5451
imp 5452 89
= 636 1076
imp 5454 89
all 5455
imp 5456 89
= 1137 1047
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 1044 5462
imp 5463 89
= 1137 1063
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 1061 5469
imp 5470 89
s 4655
= 184 5472
imp 5473 89
all 5474
imp 5475 89
= 1100 4655
imp 5477 89
all 5478
imp 5479 89
imp 5480 1109
imp 5481 89
imp 5482 89
imp 1099 5483
imp 5484 89
imp 5485 1255
imp 5485 89
imp 5487 1306
imp 5488 89
imp 5486 5489
imp 5490 89
imp 894 5491
imp 5476 5492
all 5493
all 5494
imp 5495 89
imp 1075 5496
imp 5497 89
imp 5498 89
imp 1074 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5471 5513
imp 5464 5514
imp 5457 5515
all 5516
all 5517
all 5518
* 2877 870
s 5520
= 1339 5521
imp 5522 89
all 5523
imp 5524 89
* 1 5521
+ 5526 480
= 1135 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5525 5532
imp 5533 89
imp 3284 1356
all 5535
all 5536
imp 5537 89
imp 1355 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5534 5547
imp 5548 89
imp 5549 89
imp 5519 5550
imp 5551 89
imp 5552 89
imp 5453 5553
imp 5554 89
imp 5555 89
imp 5446 5556
imp 5557 89
= 260 1137
imp 5559 89
all 5560
imp 5561 89
imp 3198 1864
imp 5563 89
imp 5564 89
imp 909 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 2136
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 2145 3778
all 5579
all 5580
imp 5581 2180
imp 5582 89
imp 5583 89
imp 909 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 2203
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 582 5598
imp 325 5599
all 5600
= 1017 1115
imp 5602 89
all 5603
imp 5604 89
= 2232 3864
imp 5606 89
all 5607
imp 5608 89
= 59 3179
imp 5610 89
all 5611
imp 5612 89
imp 5613 776
imp 292 5614
imp 2240 5615
all 5616
= 3179 2267
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 2265 5622
imp 5623 89
imp 5624 2287
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5624 2316
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 2463
imp 5635 5647
imp 2259 5648
imp 5617 5649
imp 5609 5650
imp 2229 5651
imp 2225 5652
imp 5605 5653
all 5654
all 5655
all 5656
all 5657
all 5658
= 2478 1115
imp 5660 89
all 5661
imp 5662 89
imp 2490 5615
all 5664
= 3179 2501
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 2499 5670
imp 5671 89
imp 5672 2287
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5672 2316
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 2463
imp 5683 5695
imp 2259 5696
imp 5665 5697
imp 5609 5698
imp 2229 5699
imp 2486 5700
imp 5663 5701
all 5702
all 5703
all 5704
all 5705
all 5706
imp 5659 5707
imp 2217 5708
imp 277 5709
imp 5601 5710
imp 5578 5711
imp 376 5712
imp 1758 5713
imp 5562 5714
imp 5558 5715
imp 2088 5716
imp 1812 5717
imp 1627 5718
all 5719
all 5720
all 5721
all 5722
all 5723
all 5724
v n29
* 5 5726
s 5727
+ 5728 1
= 5729 921
imp 5730 89
all 5731
imp 5732 89
+ 926 5727
= 142 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5733 5739
imp 5740 89
imp 894 5741
imp 914 5742
all 5743
all 5744
imp 5745 955
imp 5746 89
imp 5747 89
imp 909 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 995
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 894 5764
imp 3868 5765
all 5766
all 5767
imp 5768 89
imp 873 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
= 636 2674
imp 5778 89
all 5779
imp 5780 89
s 5025
= 184 5782
imp 5783 89
all 5784
imp 5785 89
= 1100 5025
imp 5787 89
all 5788
imp 5789 89
imp 5790 1109
imp 5791 89
imp 5792 89
imp 1099 5793
imp 5794 89
imp 5795 1255
imp 5795 89
imp 5797 1306
imp 5798 89
imp 5796 5799
imp 5800 89
imp 894 5801
imp 5786 5802
all 5803
all 5804
imp 5805 89
imp 1075 5806
imp 5807 89
imp 5808 89
imp 1074 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 1070 5823
imp 1054 5824
imp 5781 5825
all 5826
all 5827
all 5828
* 3481 870
s 5830
= 1339 5831
imp 5832 89
all 5833
imp 5834 89
* 1 5831
+ 5836 480
= 910 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 5835 5842
imp 5843 89
imp 3868 1356
all 5845
all 5846
imp 5847 89
imp 1355 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5844 5857
imp 5858 89
imp 5859 89
imp 5829 5860
imp 5861 89
imp 5862 89
imp 1032 5863
imp 5864 89
imp 5865 89
imp 5777 5866
imp 5867 89
= 260 1076
imp 5869 89
all 5870
imp 5871 89
imp 3781 1864
imp 5873 89
imp 5874 89
imp 909 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 2136
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 2145 4316
all 5889
all 5890
imp 5891 2180
imp 5892 89
imp 5893 89
imp 909 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 2203
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 582 5908
imp 325 5909
all 5910
= 1017 3864
imp 5912 89
all 5913
imp 5914 89
= 2232 4402
imp 5916 89
all 5917
imp 5918 89
= 59 3762
imp 5920 89
all 5921
imp 5922 89
imp 5923 776
imp 292 5924
imp 2240 5925
all 5926
imp 5927 2466
imp 5919 5928
imp 2229 5929
imp 2225 5930
imp 5915 5931
all 5932
all 5933
all 5934
all 5935
all 5936
= 2478 3864
imp 5938 89
all 5939
imp 5940 89
imp 2490 5925
all 5942
imp 5943 2533
imp 5919 5944
imp 2229 5945
imp 2486 5946
imp 5941 5947
all 5948
all 5949
all 5950
all 5951
all 5952
imp 5937 5953
imp 2217 5954
imp 277 5955
imp 5911 5956
imp 5888 5957
imp 376 5958
imp 1758 5959
imp 5872 5960
imp 5868 5961
imp 2088 5962
imp 1812 5963
imp 1627 5964
all 5965
all 5966
all 5967
all 5968
all 5969
all 5970
all 5971
v n30
* 5 5973
s 5974
+ 5975 1
= 5976 921
imp 5977 89
all 5978
imp 5979 89
+ 926 5974
= 142 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
imp 894 5988
imp 914 5989
all 5990
all 5991
imp 5992 955
imp 5993 89
imp 5994 89
imp 909 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 995
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 894 6011
imp 4406 6012
all 6013
all 6014
imp 6015 89
imp 873 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
s 5395
= 184 6025
imp 6026 89
all 6027
imp 6028 89
= 1100 5395
imp 6030 89
all 6031
imp 6032 89
imp 6033 1109
imp 6034 89
imp 6035 89
imp 1099 6036
imp 6037 89
imp 6038 1255
imp 6038 89
imp 6040 1306
imp 6041 89
imp 6039 6042
imp 6043 89
imp 894 6044
imp 6029 6045
all 6046
all 6047
imp 6048 89
imp 1075 6049
imp 6050 89
imp 6051 89
imp 1074 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 1070 6066
imp 1054 6067
imp 1037 6068
all 6069
all 6070
all 6071
imp 4406 1356
all 6073
all 6074
imp 6075 89
imp 1355 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 1354 6085
imp 6086 89
imp 6087 89
imp 6072 6088
imp 6089 89
imp 6090 89
imp 1032 6091
imp 6092 89
imp 6093 89
imp 6024 6094
imp 6095 89
= 260 2674
imp 6097 89
all 6098
imp 6099 89
imp 4319 1864
imp 6101 89
imp 6102 89
imp 909 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 2136
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 2145 4671
all 6117
all 6118
imp 6119 2180
imp 6120 89
imp 6121 89
imp 909 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 2203
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 582 6136
imp 325 6137
all 6138
= 2232 4757
imp 6140 89
all 6141
imp 6142 89
= 59 4300
imp 6144 89
all 6145
imp 6146 89
imp 6147 776
imp 292 6148
imp 2240 6149
all 6150
imp 6151 2466
imp 6143 6152
imp 2229 6153
imp 2225 6154
imp 2221 6155
all 6156
all 6157
all 6158
all 6159
all 6160
imp 2490 6149
all 6162
imp 6163 2533
imp 6143 6164
imp 2229 6165
imp 2486 6166
imp 2482 6167
all 6168
all 6169
all 6170
all 6171
all 6172
imp 6161 6173
imp 2217 6174
imp 277 6175
imp 6139 6176
imp 6116 6177
imp 376 6178
imp 1758 6179
imp 6100 6180
imp 6096 6181
imp 2088 6182
imp 1812 6183
imp 1627 6184
all 6185
all 6186
all 6187
all 6188
all 6189
all 6190
all 6191
all 6192
v n31
* 5 6194
s 6195
+ 6196 1
= 6197 921
imp 6198 89
all 6199
imp 6200 89
+ 926 6195
= 142 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6201 6207
imp 6208 89
imp 894 6209
imp 914 6210
all 6211
all 6212
imp 6213 955
imp 6214 89
imp 6215 89
imp 909 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 995
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 894 6232
imp 879 6233
all 6234
all 6235
imp 6236 89
imp 873 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 1378
imp 6246 89
= 260 915
imp 6248 89
all 6249
imp 6250 89
imp 4674 1864
imp 6252 89
imp 6253 89
imp 909 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 2136
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 2145 5041
all 6268
all 6269
imp 6270 2180
imp 6271 89
imp 6272 89
imp 909 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 2203
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 582 6287
imp 325 6288
all 6289
imp 6290 2546
imp 6267 6291
imp 376 6292
imp 1758 6293
imp 6251 6294
imp 6247 6295
imp 2088 6296
imp 1812 6297
imp 1627 6298
all 6299
all 6300
all 6301
all 6302
all 6303
all 6304
all 6305
all 6306
all 6307
hyp
spec 2565 1038 6309
spec 6308 1082 6310
spec 6193 910 6311
spec 5972 870 6312
spec 5725 772 6313
spec 5394 480 6314
spec 5024 142 6315
spec 4653 127 6316
spec 4294 17 6317
spec 3756 5 6318
spec 3173 1 6319
mp 1627 6320 6309
mp 1812 6321 6309
mp 2088 6322 6309
gen 6323
gen 6324
gen 6325
gen 6326
gen 6327
gen 6328
gen 6329
gen 6330
gen 6331
gen 6332
gen 6333
intro 6334
intro 6335
intro 6336
intro 6337
= 260 939
imp 6339 89
all 6340
imp 6341 89
= 59 1391
imp 6343 89
all 6344
imp 6345 89
= 1 939
imp 270 6347
imp 6346 6348
all 6349
imp 6350 89
imp 6342 6351
imp 6352 89
* 939 1
= 6354 1135
imp 6355 89
all 6356
imp 6357 89
= 6354 480
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6358 6363
imp 6364 89
imp 6365 89
imp 6353 6366
imp 6367 89
* 1088 142
= 6369 1082
* 875 2674
s 6371
= 1390 6372
imp 6373 89
all 6374
imp 6375 89
* 1 6372
+ 6377 1154
= 915 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6376 6383
imp 6384 89
* 1170 5
s 6386
= 1496 6387
imp 6388 89
all 6389
imp 6390 89
* 1 6387
+ 6392 1494
= 17 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6391 6398
imp 6399 89
imp 6400 89
imp 6385 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6385 1540
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
= 910 246
= 870 69
imp 6425 89
imp 6424 6426
imp 6427 89
imp 6428 89
imp 6423 6429
imp 6430 89
imp 6431 89
imp 6412 6432
imp 6433 89
imp 6434 89
imp 6370 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6368 6452
imp 6368 89
imp 6454 2298
imp 6455 89
imp 6453 6456
imp 6457 89
= 6354 2230
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6358 6463
imp 6464 89
imp 6465 89
imp 6353 6466
imp 6467 89
* 1045 1082
= 6369 6469
* 1135 1169
s 6471
* 6472 5
s 6473
= 1496 6474
imp 6475 89
all 6476
imp 6477 89
* 1 6474
+ 6479 1494
= 17 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6478 6485
imp 6486 89
imp 6487 89
imp 6385 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6423 1557
imp 6500 89
imp 6501 89
imp 6499 6502
imp 6503 89
imp 6504 89
imp 6470 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6468 6522
imp 6468 89
imp 6524 2327
imp 6525 89
imp 6523 6526
imp 6527 89
= 2624 1136
imp 6529 89
all 6530
imp 6531 89
= 2624 910
imp 6533 89
all 6534
imp 6535 89
= 321 772
imp 6537 89
all 6538
imp 6539 89
* 910 772
s 6541
+ 6542 1
= 6543 2877
imp 6544 89
all 6545
imp 6546 89
= 8 910
imp 6548 89
all 6549
imp 6550 89
imp 2885 3374
imp 292 6552
imp 6551 6553
all 6554
= 2890 6541
imp 6556 89
all 6557
imp 6558 89
= 2896 6541
imp 6560 89
all 6561
imp 6562 89
imp 6559 6563
* 1088 1479
s 6565
= 1390 6566
imp 6567 89
all 6568
imp 6569 89
* 1 6566
+ 6571 1154
= 2146 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6570 6577
imp 6578 89
+ 870 127
* 6580 6580
+ 6581 870
+ 910 6582
* 6583 6583
+ 6584 910
s 6585
+ 6586 1
* 1083 5
s 6588
= 6587 6589
imp 6590 89
all 6591
imp 6592 89
* 1 6589
+ 6594 6585
= 17 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6593 6600
imp 6601 89
imp 6602 89
imp 6579 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
+ 772 1410
* 6615 6615
+ 6616 772
s 6617
+ 6618 1
s 6469
* 6620 5
s 6621
= 6619 6622
imp 6623 89
all 6624
imp 6625 89
* 1 6622
+ 6627 6617
= 17 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6626 6633
imp 6634 89
imp 6635 89
imp 6579 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 2976 1974
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 3070
imp 6653 89
imp 6654 89
imp 1972 6655
imp 6656 89
imp 6657 89
imp 2962 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
= 870 0
imp 6664 394
= 64 910
imp 6666 89
imp 3020 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6664 89
imp 6673 2991
imp 2985 6674
imp 6675 89
imp 6672 6676
imp 6677 89
imp 6678 89
imp 6665 6679
imp 6680 89
imp 6681 89
imp 3006 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 119
imp 6663 6688
all 6689
all 6690
imp 3062 3040
all 6692
all 6693
imp 6694 89
imp 6691 6695
imp 6696 89
imp 6647 6697
imp 6614 6698
imp 6564 6699
imp 6555 6700
imp 6547 6701
imp 6540 6702
imp 6536 6703
imp 6532 6704
= 3231 2877
imp 6706 89
all 6707
imp 6708 89
= 3231 1082
imp 6710 89
all 6711
imp 6712 89
= 321 870
imp 6714 89
all 6715
imp 6716 89
* 1082 870
s 6718
+ 6719 1
= 6720 3481
imp 6721 89
all 6722
imp 6723 89
= 8 1082
imp 6725 89
all 6726
imp 6727 89
imp 3489 3958
imp 292 6729
imp 6728 6730
all 6731
= 3494 6718
imp 6733 89
all 6734
imp 6735 89
* 1038 1082
* 6737 1
= 6738 6718
imp 6739 89
all 6740
imp 6741 89
imp 6736 6742
* 1497 2146
s 6744
= 1390 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 1154
= 1137 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
* 1189 1189
+ 6759 910
+ 1082 6760
* 6761 6761
+ 6762 1082
s 6763
+ 6764 1
* 1088 5
s 6766
= 6765 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 6763
= 17 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
imp 6780 89
imp 6758 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
* 1033 1038
s 6793
* 6794 5
s 6795
= 1415 6796
imp 6797 89
all 6798
imp 6799 89
* 1 6796
+ 6801 1413
= 17 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6800 6807
imp 6808 89
imp 6809 89
imp 6758 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
= 910 0
imp 6822 394
= 64 1082
imp 6824 89
imp 3606 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6822 89
imp 6831 3577
imp 3571 6832
imp 6833 89
imp 6830 6834
imp 6835 89
imp 6836 89
imp 6823 6837
imp 6838 89
imp 6839 89
imp 3592 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 119
imp 3591 6846
all 6847
all 6848
imp 3606 6667
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6673 3577
imp 3571 6855
imp 6856 89
imp 6854 6857
imp 6858 89
imp 6859 89
imp 6665 6860
imp 6861 89
imp 6862 89
imp 3592 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 119
imp 3648 6869
all 6870
all 6871
imp 6872 89
imp 6849 6873
imp 6874 89
imp 6821 6875
imp 6792 6876
imp 6743 6877
imp 6732 6878
imp 6724 6879
imp 6717 6880
imp 6713 6881
imp 6709 6882
all 6883
= 3814 3481
imp 6885 89
all 6886
imp 6887 89
= 3814 1038
imp 6889 89
all 6890
imp 6891 89
= 321 910
imp 6893 89
all 6894
imp 6895 89
+ 2300 1
= 6897 4030
imp 6898 89
all 6899
imp 6900 89
= 8 1038
imp 6902 89
all 6903
imp 6904 89
= 59 1082
imp 6906 89
all 6907
imp 6908 89
imp 4038 6909
imp 292 6910
imp 6905 6911
all 6912
* 1045 1
= 6914 2299
imp 6915 89
all 6916
imp 6917 89
* 1045 1038
* 6919 1
= 6920 2299
imp 6921 89
all 6922
imp 6923 89
imp 6918 6924
* 1472 1137
s 6926
= 1390 6927
imp 6928 89
all 6929
imp 6930 89
* 1 6927
+ 6932 1154
= 1076 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6931 6938
imp 6939 89
+ 1038 1491
* 6941 6941
+ 6942 1038
s 6943
+ 6944 1
= 6945 1499
imp 6946 89
all 6947
imp 6948 89
+ 1504 6943
= 17 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6949 6955
imp 6956 89
imp 6957 89
imp 6940 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
* 1169 1045
s 6970
* 6971 5
s 6972
= 1415 6973
imp 6974 89
all 6975
imp 6976 89
* 1 6973
+ 6978 1413
= 17 6979
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
imp 6977 6984
imp 6985 89
imp 6986 89
imp 6940 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
= 1082 0
imp 6999 394
= 64 1038
imp 7001 89
imp 4143 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 6999 89
imp 7008 4114
imp 4108 7009
imp 7010 89
imp 7007 7011
imp 7012 89
imp 7013 89
imp 7000 7014
imp 7015 89
imp 7016 89
imp 4129 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 119
imp 4128 7023
all 7024
all 7025
imp 7026 4209
imp 7027 89
imp 6998 7028
imp 6969 7029
imp 6925 7030
imp 6913 7031
imp 6901 7032
imp 6896 7033
imp 6892 7034
imp 6888 7035
all 7036
all 7037
= 4352 4030
imp 7039 89
all 7040
imp 7041 89
= 4352 1045
imp 7043 89
all 7044
imp 7045 89
= 321 1082
imp 7047 89
all 7048
imp 7049 89
+ 6620 1
= 7051 1077
imp 7052 89
all 7053
imp 7054 89
= 8 1045
imp 7056 89
all 7057
imp 7058 89
= 59 1038
imp 7060 89
all 7061
imp 7062 89
imp 4528 7063
imp 292 7064
imp 7059 7065
all 7066
= 2358 6469
imp 7068 89
all 7069
imp 7070 89
* 1033 1045
* 7072 1
= 7073 6469
imp 7074 89
all 7075
imp 7076 89
imp 7071 7077
* 1170 1076
s 7079
= 1390 7080
imp 7081 89
all 7082
imp 7083 89
* 1 7080
+ 7085 1154
= 2674 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7084 7091
imp 7092 89
* 1472 5
s 7094
= 1496 7095
imp 7096 89
all 7097
imp 7098 89
* 1 7095
+ 7100 1494
= 17 7101
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 7099 7106
imp 7107 89
imp 7108 89
imp 7093 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
* 874 1033
s 7121
* 7122 5
s 7123
= 1415 7124
imp 7125 89
all 7126
imp 7127 89
* 1 7124
+ 7129 1413
= 17 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7128 7135
imp 7136 89
imp 7137 89
imp 7093 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
+ 1479 1
= 7150 51
imp 7151 89
all 7152
imp 7153 89
imp 7154 370
imp 4858 1946
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
* 1479 1
= 7161 5
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
imp 1952 7166
imp 4847 7167
imp 7168 89
imp 7160 7169
imp 7170 89
imp 7171 89
imp 2334 7172
imp 7173 89
imp 7174 89
imp 7155 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7154 394
imp 1914 935
all 7182
all 7183
imp 7184 1933
imp 7185 89
imp 7186 89
imp 909 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 1877
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 1887 7166
imp 4847 7201
imp 7202 89
imp 7200 7203
imp 7204 89
imp 7205 89
imp 2379 7206
imp 7207 89
imp 7208 89
imp 7181 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 119
imp 7180 7215
all 7216
all 7217
imp 4858 1997
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 2003 7166
imp 4847 7224
imp 7225 89
imp 7223 7226
imp 7227 89
imp 7228 89
imp 2417 7229
imp 7230 89
imp 7231 89
imp 7155 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7195 1974
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 1980 7166
imp 4847 7243
imp 7244 89
imp 7242 7245
imp 7246 89
imp 7247 89
imp 2437 7248
imp 7249 89
imp 7250 89
imp 7181 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 119
imp 7237 7257
all 7258
all 7259
imp 7260 89
imp 7218 7261
imp 7262 89
imp 7149 7263
imp 7120 7264
imp 7078 7265
imp 7067 7266
imp 7055 7267
imp 7050 7268
imp 7046 7269
imp 7042 7270
all 7271
all 7272
all 7273
= 4707 1077
imp 7275 89
all 7276
imp 7277 89
= 4707 1033
imp 7279 89
all 7280
imp 7281 89
* 1033 480
s 7283
+ 7284 1
= 7285 2675
imp 7286 89
all 7287
imp 7288 89
= 8 1033
imp 7290 89
all 7291
imp 7292 89
imp 7293 4900
all 7294
= 2986 7283
imp 7296 89
all 7297
imp 7298 89
* 1169 1033
* 7300 1
= 7301 7283
imp 7302 89
all 7303
imp 7304 89
imp 7299 7305
imp 6385 2287
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
* 1135 910
s 7318
* 7319 5
s 7320
= 1415 7321
imp 7322 89
all 7323
imp 7324 89
* 1 7321
+ 7326 1413
= 17 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7325 7332
imp 7333 89
imp 7334 89
imp 6385 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
+ 2146 1
= 7347 51
imp 7348 89
all 7349
imp 7350 89
imp 7351 370
imp 5227 1946
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
* 2146 1
= 7358 5
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 1952 7363
imp 5216 7364
imp 7365 89
imp 7357 7366
imp 7367 89
imp 7368 89
imp 2334 7369
imp 7370 89
imp 7371 89
imp 7352 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7351 394
imp 1914 2588
all 7379
all 7380
imp 7381 1933
imp 7382 89
imp 7383 89
imp 909 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 1877
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 1887 7363
imp 5216 7398
imp 7399 89
imp 7397 7400
imp 7401 89
imp 7402 89
imp 2379 7403
imp 7404 89
imp 7405 89
imp 7378 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 119
imp 7377 7412
all 7413
all 7414
imp 5227 1997
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 2003 7363
imp 5216 7421
imp 7422 89
imp 7420 7423
imp 7424 89
imp 7425 89
imp 2417 7426
imp 7427 89
imp 7428 89
imp 7352 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7392 1974
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 1980 7363
imp 5216 7440
imp 7441 89
imp 7439 7442
imp 7443 89
imp 7444 89
imp 2437 7445
imp 7446 89
imp 7447 89
imp 7378 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 119
imp 7434 7454
all 7455
all 7456
imp 7457 89
imp 7415 7458
imp 7459 89
imp 7346 7460
imp 7317 7461
imp 7306 7462
imp 7295 7463
imp 7289 7464
imp 2229 7465
imp 7282 7466
imp 7278 7467
all 7468
all 7469
all 7470
all 7471
spec 7472 142 6309
spec 7274 127 7473
spec 7038 17 7474
spec 6884 5 7475
spec 6705 1 7476
= 3543 875
imp 7478 89
all 7479
imp 7480 89
= 1017 874
imp 7482 89
all 7483
imp 7484 89
= 2624 1135
imp 7486 89
all 7487
imp 7488 89
= 4080 5
imp 7490 89
all 7491
imp 7492 89
= 2624 5
imp 7494 89
all 7495
imp 7496 89
imp 7493 7497
imp 7489 7498
= 3231 17
imp 7500 89
all 7501
imp 7502 89
= 3231 5
imp 7504 89
all 7505
imp 7506 89
imp 123 7507
imp 7503 7508
all 7509
spec 140 616 6309
spec 7510 1169 7511
spec 7499 1170 7512
+ 1392 1
= 7514 6
imp 7515 89
all 7516
imp 7517 89
imp 7518 7497
spec 422 616 6309
spec 7519 1169 7520
mp 2482 7521 6309
mp 7485 7513 7522
spec 117 1169 6309
mp 7481 7523 7524
mp 2221 7477 7525
= 1017 939
imp 7527 89
all 7528
imp 7529 89
= 2624 1391
imp 7531 89
all 7532
imp 7533 89
imp 7497 7497
imp 7534 7535
spec 7510 616 7511
spec 7536 772 7537
spec 107 616 6309
mp 7530 7538 7539
= 1017 2477
imp 7541 89
all 7542
imp 7543 89
= 2624 1392
imp 7545 89
all 7546
imp 7547 89
= 7514 5
imp 7549 89
all 7550
imp 7551 89
imp 7552 7497
imp 7548 7553
s 616
spec 7510 7555 7511
spec 7554 772 7556
spec 117 616 6309
mp 7544 7557 7558
mp 2486 7559 6309
mp 2225 7540 7560
mp 2225 7526 7561
mp 2229 7562 6309
mp 2236 7563 6309
+ 772 1
= 7565 939
imp 7566 89
all 7567
imp 7568 89
= 1190 1391
imp 7570 89
all 7571
imp 7572 89
= 8 1469
imp 7574 89
all 7575
imp 7576 89
imp 2885 285
imp 292 7578
imp 7577 7579
all 7580
imp 6551 7579
all 7582
imp 7581 7583
imp 7573 7584
= 1825 17
imp 7586 89
all 7587
imp 7588 89
imp 3489 285
imp 292 7590
imp 1701 7591
all 7592
imp 6728 7591
all 7594
imp 7593 7595
imp 7589 7596
all 7597
imp 4038 285
imp 292 7599
imp 1701 7600
all 7601
imp 1708 7600
all 7603
imp 7602 7604
imp 132 7605
all 7606
all 7607
spec 1715 874 6309
spec 7608 480 7609
spec 7598 616 7610
spec 7585 142 7611
spec 117 480 6309
mp 7569 7612 7613
mp 2492 7614 6309
mp 2248 7564 7615
mp 2259 7616 6309
mp 2298 7617 6309
mp 2327 7618 6309
intro 7619
mp 6525 6309 6309
intro 7621
intro 7622
mp 6527 6309 7623
intro 7624
dne 7625
mp 6524 7626 6309
mp 2327 7620 7627
intro 7628
mp 6455 6309 6309
intro 7630
intro 7631
mp 6457 6309 7632
intro 7633
dne 7634
mp 6454 7635 6309
mp 2298 7629 7636
intro 7637
imp 6368 6468
imp 6468 6368
imp 7640 89
imp 7639 7641
imp 7577 6553
all 7643
= 260 1391
imp 7645 89
all 7646
imp 7647 89
= 59 1469
imp 7649 89
all 7650
imp 7651 89
= 1 1391
imp 270 7653
imp 7652 7654
all 7655
imp 7656 89
imp 7648 7657
imp 7658 89
* 1391 1
= 7660 1479
imp 7661 89
all 7662
imp 7663 89
= 7660 772
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 7664 7669
imp 7670 89
imp 7671 89
imp 7659 7672
imp 7673 89
* 5 772
= 7660 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 7664 7680
imp 7681 89
imp 7682 89
imp 7659 7683
imp 7684 89
imp 7674 7685
imp 7685 7674
imp 7687 89
imp 7686 7688
imp 7689 89
imp 7644 7690
= 8 1083
imp 7692 89
all 7693
imp 7694 89
imp 3489 268
imp 292 7696
imp 7695 7697
all 7698
= 260 1469
imp 7700 89
all 7701
imp 7702 89
= 59 1083
imp 7704 89
all 7705
imp 7706 89
= 1 1469
imp 270 7708
imp 7707 7709
all 7710
imp 7711 89
imp 7703 7712
imp 7713 89
* 1469 1
= 7715 2146
imp 7716 89
all 7717
imp 7718 89
= 7715 17
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7719 7724
imp 7725 89
imp 7726 89
imp 7714 7727
imp 7728 89
= 7715 1677
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7719 7734
imp 7735 89
imp 7736 89
imp 7714 7737
imp 7738 89
imp 7729 7739
imp 7739 7729
imp 7741 89
imp 7740 7742
imp 7743 89
imp 7699 7744
all 7745
imp 4038 268
imp 292 7747
imp 1643 7748
all 7749
= 338 1137
imp 7751 89
all 7752
imp 7753 89
imp 7754 1671
imp 7755 89
imp 7756 89
imp 1662 7757
imp 7758 89
imp 7754 1682
imp 7760 89
imp 7761 89
imp 1662 7762
imp 7763 89
imp 7759 7764
imp 7764 7759
imp 7766 89
imp 7765 7767
imp 7768 89
imp 7750 7769
all 7770
all 7771
spec 1696 874 6309
spec 7772 480 7773
spec 7746 142 7774
spec 7691 772 7775
mp 2492 7776 6309
mp 7640 6309 6309
intro 7778
intro 7779
mp 7642 7777 7780
intro 7781
dne 7782
mp 6468 7783 6309
mp 6368 6309 7784
intro 7785
mp 6524 7638 7786
mp 2463 6309 7787
intro 7788
mp 6453 6309 6309
intro 7790
intro 7791
mp 6457 6309 7792
intro 7793
dne 7794
mp 6368 7795 6309
imp 3043 89
imp 6691 7797
imp 7798 89
imp 3562 1877
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 3614
imp 7805 89
imp 7806 89
imp 1832 7807
imp 7808 89
imp 7809 89
imp 3548 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 6846
all 7816
all 7817
imp 3562 1974
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 3656
imp 7824 89
imp 7825 89
imp 1972 7826
imp 7827 89
imp 7828 89
imp 3548 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 6869
all 7835
all 7836
imp 7837 89
imp 7818 7838
imp 7839 89
imp 6664 370
imp 4099 6667
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 6673 4114
imp 4108 7847
imp 7848 89
imp 7846 7849
imp 7850 89
imp 7851 89
imp 7841 7852
imp 7853 89
imp 7854 89
imp 4085 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 7023
all 7861
all 7862
imp 4099 1877
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 4151
imp 7869 89
imp 7870 89
imp 1832 7871
imp 7872 89
imp 7873 89
imp 4085 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 4143 6825
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 6831 4114
imp 4108 7885
imp 7886 89
imp 7884 7887
imp 7888 89
imp 7889 89
imp 6823 7890
imp 7891 89
imp 7892 89
imp 4129 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 119
imp 7879 7899
all 7900
all 7901
imp 7902 89
imp 7863 7903
imp 7904 89
imp 6822 370
imp 4858 6825
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 6831 7166
imp 4847 7912
imp 7913 89
imp 7911 7914
imp 7915 89
imp 7916 89
imp 7906 7917
imp 7918 89
imp 7919 89
imp 7155 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
= 1038 0
imp 7926 394
= 64 1045
imp 7928 89
imp 7195 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7926 89
imp 7935 7166
imp 4847 7936
imp 7937 89
imp 7934 7938
imp 7939 89
imp 7940 89
imp 7927 7941
imp 7942 89
imp 7943 89
imp 7181 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 119
imp 7925 7950
all 7951
all 7952
imp 4858 6667
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 6673 7166
imp 4847 7959
imp 7960 89
imp 7958 7961
imp 7962 89
imp 7963 89
imp 7841 7964
imp 7965 89
imp 7966 89
imp 7155 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7195 7002
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7008 7166
imp 4847 7978
imp 7979 89
imp 7977 7980
imp 7981 89
imp 7982 89
imp 7000 7983
imp 7984 89
imp 7985 89
imp 7181 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7991 119
imp 7972 7992
all 7993
all 7994
imp 7995 89
imp 7953 7996
imp 7997 89
imp 6999 370
imp 5227 7002
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 7008 7363
imp 5216 8005
imp 8006 89
imp 8004 8007
imp 8008 89
imp 8009 89
imp 7999 8010
imp 8011 89
imp 8012 89
imp 7352 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
= 1045 0
imp 8019 394
= 64 1033
imp 8021 89
imp 7392 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8019 89
imp 8028 7363
imp 5216 8029
imp 8030 89
imp 8027 8031
imp 8032 89
imp 8033 89
imp 8020 8034
imp 8035 89
imp 8036 89
imp 7378 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 119
imp 8018 8043
all 8044
all 8045
imp 5227 6825
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 6831 7363
imp 5216 8052
imp 8053 89
imp 8051 8054
imp 8055 89
imp 8056 89
imp 7906 8057
imp 8058 89
imp 8059 89
imp 7352 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 7392 7929
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 7935 7363
imp 5216 8071
imp 8072 89
imp 8070 8073
imp 8074 89
imp 8075 89
imp 7927 8076
imp 8077 89
imp 8078 89
imp 7378 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 119
imp 8065 8085
all 8086
all 8087
imp 8088 89
imp 8046 8089
imp 8090 89
* 1136 142
* 1479 874
= 8092 8093
* 1077 4300
s 8095
= 1390 8096
imp 8097 89
all 8098
imp 8099 89
* 1 8096
+ 8101 1154
= 4655 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8100 8107
imp 8108 89
* 2674 1137
s 8110
* 8111 5
s 8112
= 1496 8113
imp 8114 89
all 8115
imp 8116 89
* 1 8113
+ 8118 1494
= 17 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8117 8124
imp 8125 89
imp 8126 89
imp 8109 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8109 1540
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
= 1045 246
= 1038 69
imp 8151 89
imp 8150 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
imp 8157 89
imp 8138 8158
imp 8159 89
imp 8160 89
imp 8094 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
= 260 1497
imp 8178 89
all 8179
imp 8180 89
= 59 1472
imp 8182 89
all 8183
imp 8184 89
= 1 1497
imp 270 8186
imp 8185 8187
all 8188
imp 8189 89
imp 8181 8190
imp 8191 89
* 1497 1
= 8193 2674
imp 8194 89
all 8195
imp 8196 89
= 8193 6793
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 8197 8202
imp 8203 89
imp 8204 89
imp 8192 8205
imp 8206 89
imp 8177 89
imp 8207 8208
imp 8207 89
+ 1082 127
* 8211 8211
+ 8212 1082
+ 1038 8213
* 8214 8214
+ 8215 1038
s 8216
+ 8217 1
= 8218 6474
imp 8219 89
all 8220
imp 8221 89
+ 6479 8216
= 17 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8222 8228
imp 8229 89
imp 8230 89
imp 6385 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8210 8242
imp 8243 89
imp 8209 8244
mp 8209 6309 6309
intro 8246
intro 8247
mp 8245 6309 8248
intro 8249
dne 8250
mp 8207 8251 6309
+ 1137 1
= 8253 51
imp 8254 89
all 8255
imp 8256 89
imp 8257 370
imp 7926 370
imp 5573 7929
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
* 1137 1
= 8265 5
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 7935 8270
imp 5562 8271
imp 8272 89
imp 8264 8273
imp 8274 89
imp 8275 89
imp 8259 8276
imp 8277 89
imp 8278 89
imp 8258 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8257 394
= 1033 0
imp 8286 394
imp 1914 3195
all 8288
all 8289
imp 8290 1933
imp 8291 89
imp 8292 89
imp 909 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
= 64 1169
imp 8302 89
imp 8301 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8286 89
imp 8309 8270
imp 5562 8310
imp 8311 89
imp 8308 8312
imp 8313 89
imp 8314 89
imp 8287 8315
imp 8316 89
imp 8317 89
imp 8285 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 119
imp 8284 8324
all 8325
all 8326
imp 5573 7002
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 7008 8270
imp 5562 8333
imp 8334 89
imp 8332 8335
imp 8336 89
imp 8337 89
imp 7999 8338
imp 8339 89
imp 8340 89
imp 8258 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8301 8022
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8028 8270
imp 5562 8352
imp 8353 89
imp 8351 8354
imp 8355 89
imp 8356 89
imp 8020 8357
imp 8358 89
imp 8359 89
imp 8285 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8365 119
imp 8346 8366
all 8367
all 8368
imp 8369 89
imp 8327 8370
imp 8371 89
+ 1076 1
= 8373 51
imp 8374 89
all 8375
imp 8376 89
imp 8377 370
imp 8019 370
imp 5883 8022
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
* 1076 1
= 8385 5
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8028 8390
imp 5872 8391
imp 8392 89
imp 8384 8393
imp 8394 89
imp 8395 89
imp 8379 8396
imp 8397 89
imp 8398 89
imp 8378 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8377 394
= 1169 0
imp 8406 394
imp 1914 3778
all 8408
all 8409
imp 8410 1933
imp 8411 89
imp 8412 89
imp 909 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
= 64 874
imp 8422 89
imp 8421 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8406 89
imp 8429 8390
imp 5872 8430
imp 8431 89
imp 8428 8432
imp 8433 89
imp 8434 89
imp 8407 8435
imp 8436 89
imp 8437 89
imp 8405 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 119
imp 8404 8444
all 8445
all 8446
imp 5883 7929
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 7935 8390
imp 5872 8453
imp 8454 89
imp 8452 8455
imp 8456 89
imp 8457 89
imp 8259 8458
imp 8459 89
imp 8460 89
imp 8378 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8421 8303
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8309 8390
imp 5872 8472
imp 8473 89
imp 8471 8474
imp 8475 89
imp 8476 89
imp 8287 8477
imp 8478 89
imp 8479 89
imp 8405 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 119
imp 8466 8486
all 8487
all 8488
imp 8489 89
imp 8447 8490
imp 8491 89
+ 2674 1
= 8493 51
imp 8494 89
all 8495
imp 8496 89
imp 8497 370
imp 8286 370
imp 6111 8303
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
* 2674 1
= 8505 5
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8309 8510
imp 6100 8511
imp 8512 89
imp 8504 8513
imp 8514 89
imp 8515 89
imp 8499 8516
imp 8517 89
imp 8518 89
imp 8498 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8497 394
= 874 0
imp 8526 394
imp 1914 4316
all 8528
all 8529
imp 8530 1933
imp 8531 89
imp 8532 89
imp 909 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
= 64 1135
imp 8542 89
imp 8541 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8526 89
imp 8549 8510
imp 6100 8550
imp 8551 89
imp 8548 8552
imp 8553 89
imp 8554 89
imp 8527 8555
imp 8556 89
imp 8557 89
imp 8525 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 119
imp 8524 8564
all 8565
all 8566
imp 6111 8022
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8028 8510
imp 6100 8573
imp 8574 89
imp 8572 8575
imp 8576 89
imp 8577 89
imp 8379 8578
imp 8579 89
imp 8580 89
imp 8498 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8541 8423
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8429 8510
imp 6100 8592
imp 8593 89
imp 8591 8594
imp 8595 89
imp 8596 89
imp 8407 8597
imp 8598 89
imp 8599 89
imp 8525 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 119
imp 8586 8606
all 8607
all 8608
imp 8609 89
imp 8567 8610
imp 8611 89
+ 915 1
= 8613 51
imp 8614 89
all 8615
imp 8616 89
imp 8617 370
imp 8406 370
imp 6262 8423
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
* 915 1
= 8625 5
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8429 8630
imp 6251 8631
imp 8632 89
imp 8624 8633
imp 8634 89
imp 8635 89
imp 8619 8636
imp 8637 89
imp 8638 89
imp 8618 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8617 394
= 1135 0
imp 8646 394
imp 1914 4671
all 8648
all 8649
imp 8650 1933
imp 8651 89
imp 8652 89
imp 909 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
= 64 1479
imp 8662 89
imp 8661 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8646 89
imp 8669 8630
imp 6251 8670
imp 8671 89
imp 8668 8672
imp 8673 89
imp 8674 89
imp 8647 8675
imp 8676 89
imp 8677 89
imp 8645 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8683 119
imp 8644 8684
all 8685
all 8686
imp 6262 8303
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8309 8630
imp 6251 8693
imp 8694 89
imp 8692 8695
imp 8696 89
imp 8697 89
imp 8499 8698
imp 8699 89
imp 8700 89
imp 8618 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8661 8543
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8549 8630
imp 6251 8712
imp 8713 89
imp 8711 8714
imp 8715 89
imp 8716 89
imp 8527 8717
imp 8718 89
imp 8719 89
imp 8645 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 119
imp 8706 8726
all 8727
all 8728
imp 8729 89
imp 8687 8730
imp 8731 89
+ 2572 1
= 8733 51
imp 8734 89
all 8735
imp 8736 89
imp 8737 370
imp 8526 370
imp 5044 1864
imp 8740 89
imp 8741 89
imp 909 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 8543
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
= 260 2572
imp 8756 89
all 8757
imp 8758 89
* 2572 1
= 8760 5
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8549 8765
imp 8759 8766
imp 8767 89
imp 8755 8768
imp 8769 89
imp 8770 89
imp 8739 8771
imp 8772 89
imp 8773 89
imp 8738 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8737 394
= 1479 0
imp 8781 394
imp 1914 5041
all 8783
all 8784
imp 8785 1933
imp 8786 89
imp 8787 89
imp 909 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
= 64 2146
imp 8797 89
imp 8796 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8781 89
imp 8804 8765
imp 8759 8805
imp 8806 89
imp 8803 8807
imp 8808 89
imp 8809 89
imp 8782 8810
imp 8811 89
imp 8812 89
imp 8780 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 119
imp 8779 8819
all 8820
all 8821
imp 8750 8423
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8429 8765
imp 8759 8828
imp 8829 89
imp 8827 8830
imp 8831 89
imp 8832 89
imp 8619 8833
imp 8834 89
imp 8835 89
imp 8738 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8796 8663
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8669 8765
imp 8759 8847
imp 8848 89
imp 8846 8849
imp 8850 89
imp 8851 89
imp 8647 8852
imp 8853 89
imp 8854 89
imp 8780 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 119
imp 8841 8861
all 8862
all 8863
imp 8864 89
imp 8822 8865
imp 8866 89
imp 8750 1877
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 1887 8765
imp 8759 8873
imp 8874 89
imp 8872 8875
imp 8876 89
imp 8877 89
imp 1832 8878
imp 8879 89
imp 8880 89
imp 8738 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8796 8022
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8028 8765
imp 8759 8892
imp 8893 89
imp 8891 8894
imp 8895 89
imp 8896 89
imp 8020 8897
imp 8898 89
imp 8899 89
imp 8780 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 119
imp 8886 8906
all 8907
all 8908
imp 8750 1974
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 1980 8765
imp 8759 8915
imp 8916 89
imp 8914 8917
imp 8918 89
imp 8919 89
imp 1972 8920
imp 8921 89
imp 8922 89
imp 8738 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8796 7929
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 7935 8765
imp 8759 8934
imp 8935 89
imp 8933 8936
imp 8937 89
imp 8938 89
imp 7927 8939
imp 8940 89
imp 8941 89
imp 8780 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 119
imp 8928 8948
all 8949
all 8950
imp 8951 89
imp 8909 8952
imp 8953 89
imp 8750 1946
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 1952 8765
imp 8759 8960
imp 8961 89
imp 8959 8962
imp 8963 89
imp 8964 89
imp 2334 8965
imp 8966 89
imp 8967 89
imp 8738 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8796 7002
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 7008 8765
imp 8759 8979
imp 8980 89
imp 8978 8981
imp 8982 89
imp 8983 89
imp 7000 8984
imp 8985 89
imp 8986 89
imp 8780 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 8992 119
imp 8973 8993
all 8994
all 8995
imp 8750 1997
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 2003 8765
imp 8759 9002
imp 9003 89
imp 9001 9004
imp 9005 89
imp 9006 89
imp 2417 9007
imp 9008 89
imp 9009 89
imp 8738 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 8796 6825
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 6831 8765
imp 8759 9021
imp 9022 89
imp 9020 9023
imp 9024 89
imp 9025 89
imp 6823 9026
imp 9027 89
imp 9028 89
imp 8780 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 119
imp 9015 9035
all 9036
all 9037
imp 9038 89
imp 8996 9039
imp 9040 89
imp 6896 89
imp 7050 9042
imp 9043 89
imp 6540 89
imp 6717 9045
imp 9046 89
imp 376 89
imp 700 9048
imp 9049 89
+ 3179 1
= 9051 51
imp 9052 89
all 9053
imp 9054 89
imp 9055 370
imp 5414 1864
imp 9057 89
imp 9058 89
imp 909 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 1997
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
= 260 3179
imp 9073 89
all 9074
imp 9075 89
* 3179 1
= 9077 5
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 2003 9082
imp 9076 9083
imp 9084 89
imp 9072 9085
imp 9086 89
imp 9087 89
imp 2417 9088
imp 9089 89
imp 9090 89
imp 9056 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9055 394
= 2146 0
imp 9098 394
imp 1914 5411
all 9100
all 9101
imp 9102 1933
imp 9103 89
imp 9104 89
imp 909 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
= 64 1137
imp 9114 89
imp 9113 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9098 89
imp 9121 9082
imp 9076 9122
imp 9123 89
imp 9120 9124
imp 9125 89
imp 9126 89
imp 9099 9127
imp 9128 89
imp 9129 89
imp 9097 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9135 119
imp 9096 9136
all 9137
all 9138
= 1 1033
refl 1045
law 9141
subst 9140 1045 246 6309 9142
* 870 142
= 9144 0
imp 9145 370
= 64 2874
imp 9147 89
imp 9067 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9145 89
imp 9154 9082
imp 9076 9155
imp 9156 89
imp 9153 9157
imp 9158 89
imp 9159 89
imp 9146 9160
imp 9161 89
imp 9162 89
imp 9056 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9113 1997
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 9085
imp 9174 89
imp 9175 89
imp 1995 9176
imp 9177 89
imp 9178 89
imp 9097 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 119
imp 9168 9185
all 9186
all 9187
= 1 874
refl 1169
law 9190
subst 9189 1169 2874 6309 9191
= 1 1076
imp 270 9193
imp 4528 9194
all 9195
imp 9196 89
imp 5872 9197
imp 9198 89
= 1 2674
imp 270 9200
imp 4898 9201
all 9202
imp 9203 89
imp 6100 9204
imp 9205 89
= 321 1038
imp 9207 89
all 9208
imp 9209 89
imp 9067 6667
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 6673 9082
imp 9076 9216
imp 9217 89
imp 9215 9218
imp 9219 89
imp 9220 89
imp 7841 9221
imp 9222 89
imp 9223 89
imp 9056 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9113 8303
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 8309 9082
imp 9076 9235
imp 9236 89
imp 9234 9237
imp 9238 89
imp 9239 89
imp 8287 9240
imp 9241 89
imp 9242 89
imp 9097 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 119
imp 9229 9249
all 9250
all 9251
imp 9067 1946
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 1952 9082
imp 9076 9258
imp 9259 89
imp 9257 9260
imp 9261 89
imp 9262 89
imp 2334 9263
imp 9264 89
imp 9265 89
imp 9056 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9271 9185
all 9272
all 9273
* 1033 127
= 9275 0
imp 9276 394
* 1169 142
= 64 9278
imp 9279 89
imp 9113 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9276 89
imp 9286 9082
imp 9076 9287
imp 9288 89
imp 9285 9289
imp 9290 89
imp 9291 89
imp 9277 9292
imp 9293 89
imp 9294 89
imp 9097 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 119
imp 9168 9301
all 9302
all 9303
imp 9274 9304
imp 9252 9305
imp 325 9306
imp 9210 9307
imp 399 9308
imp 2229 9309
imp 9206 9310
imp 2088 9311
= 1 915
imp 270 9313
imp 5267 9314
all 9315
imp 9316 89
imp 6251 9317
imp 9318 89
+ 3762 1
= 9320 51
imp 9321 89
all 9322
imp 9323 89
imp 9324 370
imp 5745 1864
imp 9326 89
imp 9327 89
imp 909 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 6825
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
= 260 3762
imp 9342 89
all 9343
imp 9344 89
* 3762 1
= 9346 5
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 6831 9351
imp 9345 9352
imp 9353 89
imp 9341 9354
imp 9355 89
imp 9356 89
imp 7906 9357
imp 9358 89
imp 9359 89
imp 9325 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9324 394
imp 1914 5742
all 9367
all 9368
imp 9369 1933
imp 9370 89
imp 9371 89
imp 909 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 1946
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 1952 9351
imp 9345 9386
imp 9387 89
imp 9385 9388
imp 9389 89
imp 9390 89
imp 1910 9391
imp 9392 89
imp 9393 89
imp 9366 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 119
imp 9365 9400
all 9401
all 9402
imp 9336 1974
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 1980 9351
imp 9345 9409
imp 9410 89
imp 9408 9411
imp 9412 89
imp 9413 89
imp 1972 9414
imp 9415 89
imp 9416 89
imp 9325 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9380 1997
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 2003 9351
imp 9345 9428
imp 9429 89
imp 9427 9430
imp 9431 89
imp 9432 89
imp 1995 9433
imp 9434 89
imp 9435 89
imp 9366 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 119
imp 9422 9442
all 9443
all 9444
= 2874 0
imp 9446 370
* 1082 772
= 64 9448
imp 9449 89
imp 9336 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9446 89
imp 9456 9351
imp 9345 9457
imp 9458 89
imp 9455 9459
imp 9460 89
imp 9461 89
imp 9447 9462
imp 9463 89
imp 9464 89
imp 9325 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9380 2052
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 2058 9351
imp 9345 9476
imp 9477 89
imp 9475 9478
imp 9479 89
imp 9480 89
imp 2049 9481
imp 9482 89
imp 9483 89
imp 9366 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 119
imp 9470 9490
all 9491
all 9492
imp 9445 9493
imp 9403 9494
imp 325 9495
imp 399 9496
imp 376 9497
imp 6540 9498
imp 9319 9499
imp 2088 9500
all 9501
= 1 2572
imp 270 9503
imp 5613 9504
all 9505
imp 9506 89
imp 8759 9507
imp 9508 89
+ 4300 1
= 9510 51
imp 9511 89
all 9512
imp 9513 89
imp 9514 370
imp 5992 1864
imp 9516 89
imp 9517 89
imp 909 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 7002
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
= 260 4300
imp 9532 89
all 9533
imp 9534 89
* 4300 1
= 9536 5
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 7008 9541
imp 9535 9542
imp 9543 89
imp 9531 9544
imp 9545 89
imp 9546 89
imp 7999 9547
imp 9548 89
imp 9549 89
imp 9515 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9514 394
imp 1914 5989
all 9557
all 9558
imp 9559 1933
imp 9560 89
imp 9561 89
imp 909 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 1946
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 1952 9541
imp 9535 9576
imp 9577 89
imp 9575 9578
imp 9579 89
imp 9580 89
imp 1910 9581
imp 9582 89
imp 9583 89
imp 9556 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 119
imp 9555 9590
all 9591
all 9592
imp 9526 1974
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 1980 9541
imp 9535 9599
imp 9600 89
imp 9598 9601
imp 9602 89
imp 9603 89
imp 1972 9604
imp 9605 89
imp 9606 89
imp 9515 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9570 1997
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 2003 9541
imp 9535 9618
imp 9619 89
imp 9617 9620
imp 9621 89
imp 9622 89
imp 1995 9623
imp 9624 89
imp 9625 89
imp 9556 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 119
imp 9612 9632
all 9633
all 9634
* 1082 480
= 9636 0
imp 9637 370
* 1038 772
= 64 9639
imp 9640 89
imp 9526 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9637 89
imp 9647 9541
imp 9535 9648
imp 9649 89
imp 9646 9650
imp 9651 89
imp 9652 89
imp 9638 9653
imp 9654 89
imp 9655 89
imp 9515 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9570 2052
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 2058 9541
imp 9535 9667
imp 9668 89
imp 9666 9669
imp 9670 89
imp 9671 89
imp 2049 9672
imp 9673 89
imp 9674 89
imp 9556 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 119
imp 9661 9681
all 9682
all 9683
imp 9635 9684
imp 9593 9685
imp 325 9686
imp 399 9687
imp 376 9688
imp 6717 9689
imp 9509 9690
imp 2088 9691
all 9692
all 9693
= 1 3179
imp 270 9695
imp 5923 9696
all 9697
imp 9698 89
imp 9076 9699
imp 9700 89
+ 4655 1
= 9702 51
imp 9703 89
all 9704
imp 9705 89
imp 9706 370
imp 6213 1864
imp 9708 89
imp 9709 89
imp 909 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9718 1877
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
= 260 4655
imp 9724 89
all 9725
imp 9726 89
* 4655 1
= 9728 5
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 1887 9733
imp 9727 9734
imp 9735 89
imp 9723 9736
imp 9737 89
imp 9738 89
imp 1832 9739
imp 9740 89
imp 9741 89
imp 9707 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9706 394
imp 1914 6210
all 9749
all 9750
imp 9751 1933
imp 9752 89
imp 9753 89
imp 909 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 1946
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 1952 9733
imp 9727 9768
imp 9769 89
imp 9767 9770
imp 9771 89
imp 9772 89
imp 1910 9773
imp 9774 89
imp 9775 89
imp 9748 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9781 119
imp 9747 9782
all 9783
all 9784
imp 9718 1974
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 1980 9733
imp 9727 9791
imp 9792 89
imp 9790 9793
imp 9794 89
imp 9795 89
imp 1972 9796
imp 9797 89
imp 9798 89
imp 9707 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9762 1997
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 2003 9733
imp 9727 9810
imp 9811 89
imp 9809 9812
imp 9813 89
imp 9814 89
imp 1995 9815
imp 9816 89
imp 9817 89
imp 9748 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9823 119
imp 9804 9824
all 9825
all 9826
imp 9718 2027
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 2033 9733
imp 9727 9833
imp 9834 89
imp 9832 9835
imp 9836 89
imp 9837 89
imp 2024 9838
imp 9839 89
imp 9840 89
imp 9707 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9762 2052
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 2058 9733
imp 9727 9852
imp 9853 89
imp 9851 9854
imp 9855 89
imp 9856 89
imp 2049 9857
imp 9858 89
imp 9859 89
imp 9748 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 119
imp 9846 9866
all 9867
all 9868
imp 9827 9869
imp 9785 9870
imp 325 9871
imp 399 9872
imp 376 9873
imp 700 9874
imp 9701 9875
imp 2088 9876
all 9877
all 9878
all 9879
spec 2093 1137 6309
spec 9880 127 9881
spec 9694 1 9882
spec 9502 910 9883
spec 9312 480 9884
mp 2088 9885 6309
mp 9199 9886 6309
mp 700 9887 6309
mp 325 9888 6309
mp 7050 9889 6309
mp 6540 9890 6309
mp 8909 9891 6309
mp 9038 9892 6309
subst 9188 2874 1169 9192 9893
subst 9139 246 1045 9143 9894
mp 8822 6309 9895
imp 9113 8798
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 8804 9082
imp 9076 9902
imp 9903 89
imp 9901 9904
imp 9905 89
imp 9906 89
imp 8782 9907
imp 9908 89
imp 9909 89
imp 9097 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 119
imp 9096 9916
all 9917
all 9918
= 1 1045
refl 1038
law 9921
subst 9920 1038 69 6309 9922
imp 9067 2027
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 2033 9082
imp 9076 9929
imp 9930 89
imp 9928 9931
imp 9932 89
imp 9933 89
imp 2024 9934
imp 9935 89
imp 9936 89
imp 9056 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 9185
all 9943
all 9944
= 1 1169
refl 1033
law 9947
subst 9946 1033 2025 6309 9948
imp 9067 1877
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 1887 9082
imp 9076 9955
imp 9956 89
imp 9954 9957
imp 9958 89
imp 9959 89
imp 1832 9960
imp 9961 89
imp 9962 89
imp 9056 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9113 8022
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 8028 9082
imp 9076 9974
imp 9975 89
imp 9973 9976
imp 9977 89
imp 9978 89
imp 8020 9979
imp 9980 89
imp 9981 89
imp 9097 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 119
imp 9968 9988
all 9989
all 9990
imp 9067 1974
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 1980 9082
imp 9076 9997
imp 9998 89
imp 9996 9999
imp 10000 89
imp 10001 89
imp 1972 10002
imp 10003 89
imp 10004 89
imp 9056 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 10010 9185
all 10011
all 10012
* 1045 127
= 10014 0
imp 10015 394
* 1033 142
= 64 10017
imp 10018 89
imp 9113 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 10015 89
imp 10025 9082
imp 9076 10026
imp 10027 89
imp 10024 10028
imp 10029 89
imp 10030 89
imp 10016 10031
imp 10032 89
imp 10033 89
imp 9097 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 119
imp 9942 10040
all 10041
all 10042
imp 10013 10043
imp 9991 10044
imp 325 10045
imp 7050 10046
imp 376 10047
imp 700 10048
imp 9206 10049
imp 2088 10050
imp 9336 6667
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 6673 9351
imp 9345 10057
imp 10058 89
imp 10056 10059
imp 10060 89
imp 10061 89
imp 7841 10062
imp 10063 89
imp 10064 89
imp 9325 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10070 9400
all 10071
all 10072
imp 9336 1877
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 1887 9351
imp 9345 10079
imp 10080 89
imp 10078 10081
imp 10082 89
imp 10083 89
imp 1832 10084
imp 10085 89
imp 10086 89
imp 9325 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 9442
all 10093
all 10094
= 2025 0
imp 10096 370
= 64 2253
imp 10098 89
imp 9336 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10096 89
imp 10105 9351
imp 9345 10106
imp 10107 89
imp 10104 10108
imp 10109 89
imp 10110 89
imp 10097 10111
imp 10112 89
imp 10113 89
imp 9325 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 9490
all 10120
all 10121
imp 10095 10122
imp 10073 10123
imp 325 10124
imp 399 10125
imp 700 10126
imp 2229 10127
imp 9319 10128
imp 2088 10129
all 10130
imp 9526 6825
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 6831 9541
imp 9535 10137
imp 10138 89
imp 10136 10139
imp 10140 89
imp 10141 89
imp 7906 10142
imp 10143 89
imp 10144 89
imp 9515 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10150 9590
all 10151
all 10152
imp 9526 9450
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 9456 9541
imp 9535 10159
imp 10160 89
imp 10158 10161
imp 10162 89
imp 10163 89
imp 9447 10164
imp 10165 89
imp 10166 89
imp 9515 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 9681
all 10173
all 10174
imp 9635 10175
imp 10153 10176
imp 325 10177
imp 399 10178
imp 376 10179
imp 6540 10180
imp 9509 10181
imp 2088 10182
all 10183
all 10184
spec 9880 17 9881
spec 10185 5 10186
spec 10131 870 10187
spec 10051 772 10188
mp 2088 10189 6309
mp 9199 10190 6309
mp 376 10191 6309
mp 399 10192 6309
mp 6896 10193 6309
mp 6717 10194 6309
mp 8951 10195 6309
mp 8996 10196 6309
subst 9945 2025 1033 9949 10197
subst 9919 69 1038 9923 10198
mp 8864 9896 10199
intro 10200
intro 10201
mp 325 6309 6309
intro 10203
intro 10204
mp 1794 6309 10205
intro 10206
dne 10207
mp 325 10202 10208
intro 10209
mp 399 6309 6309
intro 10211
intro 10212
mp 1794 6309 10213
intro 10214
dne 10215
mp 399 10210 10216
intro 10217
* 2674 1169
s 10219
* 10220 5
s 10221
= 1415 10222
imp 10223 89
all 10224
imp 10225 89
* 1 10222
+ 10227 1413
= 17 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10226 10233
imp 10234 89
imp 10235 89
imp 8109 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
* 2146 1038
s 10248
+ 10249 1
= 10250 5126
imp 10251 89
all 10252
imp 10253 89
= 321 10248
imp 10255 89
all 10256
imp 10257 89
+ 2877 1
= 10259 4757
imp 10260 89
all 10261
imp 10262 89
= 2572 872
s 5726
= 184 10265
imp 10266 89
all 10267
imp 10268 89
v n36
* 5 10270
s 10271
+ 10272 1
= 10273 921
imp 10274 89
all 10275
imp 10276 89
+ 926 10271
= 142 10278
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 10277 10283
imp 10284 89
imp 894 10285
imp 914 10286
all 10287
all 10288
imp 10289 955
imp 10290 89
imp 10291 89
imp 909 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 995
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 894 10308
imp 10269 10309
all 10310
all 10311
imp 10312 89
imp 10264 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
+ 1115 1
* 51 2572
s 10323
= 10322 10324
imp 10325 89
all 10326
imp 10327 89
* 1 10324
+ 10329 915
= 3179 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 10328 10335
imp 10336 89
= 636 5025
imp 10338 89
all 10339
imp 10340 89
* 333 4300
s 10342
= 184 10343
imp 10344 89
all 10345
imp 10346 89
* 1 10343
+ 10348 17
= 4655 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10347 10354
imp 10355 89
* 1055 4300
s 10357
= 7 10358
imp 10359 89
all 10360
imp 10361 89
* 1 10358
+ 10363 5
= 4655 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 10362 10369
imp 10370 89
v n34
s 10372
= 184 10373
imp 10374 89
all 10375
imp 10376 89
= 1100 10372
imp 10378 89
all 10379
imp 10380 89
imp 10381 1109
imp 10382 89
imp 10383 89
imp 1099 10384
imp 10385 89
imp 10386 1255
imp 10386 89
imp 10388 1306
imp 10389 89
imp 10387 10390
imp 10391 89
imp 894 10392
imp 10377 10393
all 10394
all 10395
imp 10396 89
imp 1075 10397
imp 10398 89
imp 10399 89
imp 1074 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10371 10414
imp 10356 10415
imp 10341 10416
all 10417
all 10418
all 10419
+ 2675 1
* 4757 2572
s 10422
= 10421 10423
imp 10424 89
all 10425
imp 10426 89
* 1 10423
+ 10428 2674
= 3179 10429
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 10427 10434
imp 10435 89
= 915 872
imp 10269 1356
all 10438
all 10439
imp 10440 89
imp 10437 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10436 10450
imp 10451 89
imp 10452 89
imp 10420 10453
imp 10454 89
imp 10455 89
imp 10337 10456
imp 10457 89
imp 10458 89
imp 10321 10459
imp 10460 89
= 3179 872
s 5973
= 184 10463
imp 10464 89
all 10465
imp 10466 89
v n37
* 5 10468
s 10469
+ 10470 1
= 10471 921
imp 10472 89
all 10473
imp 10474 89
+ 926 10469
= 142 10476
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 10475 10481
imp 10482 89
imp 894 10483
imp 914 10484
all 10485
all 10486
imp 10487 955
imp 10488 89
imp 10489 89
imp 909 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 995
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 894 10506
imp 10467 10507
all 10508
all 10509
imp 10510 89
imp 10462 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
+ 3864 1
* 51 3179
s 10521
= 10520 10522
imp 10523 89
all 10524
imp 10525 89
* 1 10522
+ 10527 2572
= 3762 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10526 10533
imp 10534 89
= 636 5395
imp 10536 89
all 10537
imp 10538 89
* 333 4655
s 10540
= 184 10541
imp 10542 89
all 10543
imp 10544 89
* 1 10541
+ 10546 17
= 5025 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10545 10552
imp 10553 89
* 1055 4655
s 10555
= 7 10556
imp 10557 89
all 10558
imp 10559 89
* 1 10556
+ 10561 5
= 5025 10562
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
imp 10560 10567
imp 10568 89
v n35
s 10570
= 184 10571
imp 10572 89
all 10573
imp 10574 89
= 1100 10570
imp 10576 89
all 10577
imp 10578 89
imp 10579 1109
imp 10580 89
imp 10581 89
imp 1099 10582
imp 10583 89
imp 10584 1255
imp 10584 89
imp 10586 1306
imp 10587 89
imp 10585 10588
imp 10589 89
imp 894 10590
imp 10575 10591
all 10592
all 10593
imp 10594 89
imp 1075 10595
imp 10596 89
imp 10597 89
imp 1074 10598
imp 10599 89
imp 10600 89
all 10601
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
imp 10569 10612
imp 10554 10613
imp 10539 10614
all 10615
all 10616
all 10617
* 5126 3179
s 10619
= 10322 10620
imp 10621 89
all 10622
imp 10623 89
* 1 10620
+ 10625 915
= 3762 10626
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 10624 10631
imp 10632 89
imp 10467 1356
all 10634
all 10635
imp 10636 89
imp 10264 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
imp 10633 10646
imp 10647 89
imp 10648 89
imp 10618 10649
imp 10650 89
imp 10651 89
imp 10535 10652
imp 10653 89
imp 10654 89
imp 10519 10655
imp 10656 89
= 260 5025
imp 10658 89
all 10659
imp 10660 89
+ 3481 1
= 10662 5126
imp 10663 89
all 10664
imp 10665 89
* 1137 1045
= 321 10667
imp 10668 89
all 10669
imp 10670 89
s 10667
+ 10672 1
= 10673 5472
imp 10674 89
all 10675
imp 10676 89
* 2675 4655
s 10678
= 1390 10679
imp 10680 89
all 10681
imp 10682 89
* 1 10679
+ 10684 1154
= 5025 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 10683 10690
imp 10691 89
* 915 874
s 10693
* 10694 5
s 10695
= 6619 10696
imp 10697 89
all 10698
imp 10699 89
* 1 10696
+ 10701 6617
= 17 10702
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10700 10707
imp 10708 89
imp 10709 89
imp 10692 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 376 1793
imp 10722 89
imp 10721 10723
imp 10677 10724
imp 10671 10725
imp 10666 10726
imp 10661 10727
imp 10657 10728
imp 1812 10729
= 3762 872
s 6194
= 184 10732
imp 10733 89
all 10734
imp 10735 89
v n38
* 5 10737
s 10738
+ 10739 1
= 10740 921
imp 10741 89
all 10742
imp 10743 89
+ 926 10738
= 142 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 10744 10750
imp 10751 89
imp 894 10752
imp 914 10753
all 10754
all 10755
imp 10756 955
imp 10757 89
imp 10758 89
imp 909 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10767 995
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 894 10775
imp 10736 10776
all 10777
all 10778
imp 10779 89
imp 10731 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
+ 4402 1
* 51 3762
s 10790
= 10789 10791
imp 10792 89
all 10793
imp 10794 89
* 1 10791
+ 10796 3179
= 4300 10797
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 10795 10802
imp 10803 89
= 636 5726
imp 10805 89
all 10806
imp 10807 89
* 333 5025
s 10809
= 184 10810
imp 10811 89
all 10812
imp 10813 89
* 1 10810
+ 10815 17
= 5395 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 10814 10821
imp 10822 89
* 1055 5025
s 10824
= 7 10825
imp 10826 89
all 10827
imp 10828 89
* 1 10825
+ 10830 5
= 5395 10831
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10829 10836
imp 10837 89
s 10270
= 184 10839
imp 10840 89
all 10841
imp 10842 89
= 1100 10270
imp 10844 89
all 10845
imp 10846 89
imp 10847 1109
imp 10848 89
imp 10849 89
imp 1099 10850
imp 10851 89
imp 10852 1255
imp 10852 89
imp 10854 1306
imp 10855 89
imp 10853 10856
imp 10857 89
imp 894 10858
imp 10843 10859
all 10860
all 10861
imp 10862 89
imp 1075 10863
imp 10864 89
imp 10865 89
imp 1074 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10838 10880
imp 10823 10881
imp 10808 10882
all 10883
all 10884
all 10885
* 5472 3762
s 10887
= 10520 10888
imp 10889 89
all 10890
imp 10891 89
* 1 10888
+ 10893 2572
= 4300 10894
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
imp 10892 10899
imp 10900 89
imp 10736 1356
all 10902
all 10903
imp 10904 89
imp 10462 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10901 10914
imp 10915 89
imp 10916 89
imp 10886 10917
imp 10918 89
imp 10919 89
imp 10804 10920
imp 10921 89
imp 10922 89
imp 10788 10923
imp 10924 89
= 260 5395
imp 10926 89
all 10927
imp 10928 89
+ 4030 1
= 10930 5472
imp 10931 89
all 10932
imp 10933 89
* 1076 1033
= 321 10935
imp 10936 89
all 10937
imp 10938 89
s 10935
+ 10940 1
= 10941 5782
imp 10942 89
all 10943
imp 10944 89
* 1115 5025
s 10946
= 1390 10947
imp 10948 89
all 10949
imp 10950 89
* 1 10947
+ 10952 1154
= 5395 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 10951 10958
imp 10959 89
* 2572 1135
s 10961
* 10962 5
s 10963
= 1415 10964
imp 10965 89
all 10966
imp 10967 89
* 1 10964
+ 10969 1413
= 17 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10968 10975
imp 10976 89
imp 10977 89
imp 10960 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 1795
imp 10945 10990
imp 10939 10991
imp 10934 10992
imp 10929 10993
imp 10925 10994
imp 1812 10995
all 10996
= 4300 872
v n32
s 10999
= 184 11000
imp 11001 89
all 11002
imp 11003 89
v n39
* 5 11005
s 11006
+ 11007 1
= 11008 921
imp 11009 89
all 11010
imp 11011 89
+ 926 11006
= 142 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11012 11018
imp 11019 89
imp 894 11020
imp 914 11021
all 11022
all 11023
imp 11024 955
imp 11025 89
imp 11026 89
imp 909 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 995
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 894 11043
imp 11004 11044
all 11045
all 11046
imp 11047 89
imp 10998 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
+ 4757 1
* 51 4300
s 11058
= 11057 11059
imp 11060 89
all 11061
imp 11062 89
* 1 11059
+ 11064 3762
= 4655 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
imp 11063 11070
imp 11071 89
= 636 5973
imp 11073 89
all 11074
imp 11075 89
* 333 5395
s 11077
= 184 11078
imp 11079 89
all 11080
imp 11081 89
* 1 11078
+ 11083 17
= 5726 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11082 11089
imp 11090 89
* 1055 5395
s 11092
= 7 11093
imp 11094 89
all 11095
imp 11096 89
* 1 11093
+ 11098 5
= 5726 11099
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 11097 11104
imp 11105 89
s 10468
= 184 11107
imp 11108 89
all 11109
imp 11110 89
= 1100 10468
imp 11112 89
all 11113
imp 11114 89
imp 11115 1109
imp 11116 89
imp 11117 89
imp 1099 11118
imp 11119 89
imp 11120 1255
imp 11120 89
imp 11122 1306
imp 11123 89
imp 11121 11124
imp 11125 89
imp 894 11126
imp 11111 11127
all 11128
all 11129
imp 11130 89
imp 1075 11131
imp 11132 89
imp 11133 89
imp 1074 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11106 11148
imp 11091 11149
imp 11076 11150
all 11151
all 11152
all 11153
* 5782 4300
s 11155
= 10789 11156
imp 11157 89
all 11158
imp 11159 89
* 1 11156
+ 11161 3179
= 4655 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11160 11167
imp 11168 89
imp 11004 1356
all 11170
all 11171
imp 11172 89
imp 10731 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 11169 11182
imp 11183 89
imp 11184 89
imp 11154 11185
imp 11186 89
imp 11187 89
imp 11072 11188
imp 11189 89
imp 11190 89
imp 11056 11191
imp 11192 89
= 260 5726
imp 11194 89
all 11195
imp 11196 89
+ 1077 1
= 11198 5782
imp 11199 89
all 11200
imp 11201 89
= 636 6025
imp 11203 89
all 11204
imp 11205 89
* 3864 5395
s 11207
= 1390 11208
imp 11209 89
all 11210
imp 11211 89
* 1 11208
+ 11213 1154
= 5726 11214
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
imp 11212 11219
imp 11220 89
imp 11221 1428
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11232 1795
imp 11206 11233
imp 376 11234
imp 11202 11235
imp 11197 11236
imp 11193 11237
imp 1812 11238
all 11239
all 11240
* 1479 1082
= 4655 872
v n33
s 11244
= 184 11245
imp 11246 89
all 11247
imp 11248 89
v n40
* 5 11250
s 11251
+ 11252 1
= 11253 921
imp 11254 89
all 11255
imp 11256 89
+ 926 11251
= 142 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11257 11263
imp 11264 89
imp 894 11265
imp 914 11266
all 11267
all 11268
imp 11269 955
imp 11270 89
imp 11271 89
imp 909 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11280 995
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 894 11288
imp 11249 11289
all 11290
all 11291
imp 11292 89
imp 11243 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
+ 5126 1
* 51 4655
s 11303
= 11302 11304
imp 11305 89
all 11306
imp 11307 89
* 1 11304
+ 11309 4300
= 5025 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 11308 11315
imp 11316 89
= 636 6194
imp 11318 89
all 11319
imp 11320 89
* 333 5726
s 11322
= 184 11323
imp 11324 89
all 11325
imp 11326 89
* 1 11323
+ 11328 17
= 5973 11329
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 11327 11334
imp 11335 89
* 1055 5726
s 11337
= 7 11338
imp 11339 89
all 11340
imp 11341 89
* 1 11338
+ 11343 5
= 5973 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11342 11349
imp 11350 89
s 10737
= 184 11352
imp 11353 89
all 11354
imp 11355 89
= 1100 10737
imp 11357 89
all 11358
imp 11359 89
imp 11360 1109
imp 11361 89
imp 11362 89
imp 1099 11363
imp 11364 89
imp 11365 1255
imp 11365 89
imp 11367 1306
imp 11368 89
imp 11366 11369
imp 11370 89
imp 894 11371
imp 11356 11372
all 11373
all 11374
imp 11375 89
imp 1075 11376
imp 11377 89
imp 11378 89
imp 1074 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11351 11393
imp 11336 11394
imp 11321 11395
all 11396
all 11397
all 11398
* 6025 4655
s 11400
= 11057 11401
imp 11402 89
all 11403
imp 11404 89
* 1 11401
+ 11406 3762
= 5025 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 11405 11412
imp 11413 89
imp 11249 1356
all 11415
all 11416
imp 11417 89
imp 10998 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11414 11427
imp 11428 89
imp 11429 89
imp 11399 11430
imp 11431 89
imp 11432 89
imp 11317 11433
imp 11434 89
imp 11435 89
imp 11301 11436
imp 11437 89
= 260 5973
imp 11439 89
all 11440
imp 11441 89
= 615 6025
imp 11443 89
all 11444
imp 11445 89
= 636 10265
imp 11447 89
all 11448
imp 11449 89
* 1391 5726
s 11451
= 1390 11452
imp 11453 89
all 11454
imp 11455 89
* 1 11452
+ 11457 1154
= 5973 11458
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
imp 11456 11463
imp 11464 89
imp 11465 1428
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 1795
imp 11450 11477
imp 376 11478
imp 11446 11479
imp 11442 11480
imp 11438 11481
imp 1812 11482
all 11483
all 11484
all 11485
= 5025 872
v n41
* 5 11488
s 11489
+ 11490 1
= 11491 921
imp 11492 89
all 11493
imp 11494 89
+ 926 11489
= 142 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 11495 11501
imp 11502 89
imp 894 11503
imp 914 11504
all 11505
all 11506
imp 11507 955
imp 11508 89
imp 11509 89
imp 909 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 995
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 894 11526
imp 10377 11527
all 11528
all 11529
imp 11530 89
imp 11487 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
+ 5472 1
* 51 5025
s 11541
= 11540 11542
imp 11543 89
all 11544
imp 11545 89
* 1 11542
+ 11547 4655
= 5395 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11546 11553
imp 11554 89
= 636 10999
imp 11556 89
all 11557
imp 11558 89
* 333 5973
s 11560
= 184 11561
imp 11562 89
all 11563
imp 11564 89
* 1 11561
+ 11566 17
= 6194 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11565 11572
imp 11573 89
* 1055 5973
s 11575
= 7 11576
imp 11577 89
all 11578
imp 11579 89
* 1 11576
+ 11581 5
= 6194 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11580 11587
imp 11588 89
s 11005
= 184 11590
imp 11591 89
all 11592
imp 11593 89
= 1100 11005
imp 11595 89
all 11596
imp 11597 89
imp 11598 1109
imp 11599 89
imp 11600 89
imp 1099 11601
imp 11602 89
imp 11603 1255
imp 11603 89
imp 11605 1306
imp 11606 89
imp 11604 11607
imp 11608 89
imp 894 11609
imp 11594 11610
all 11611
all 11612
imp 11613 89
imp 1075 11614
imp 11615 89
imp 11616 89
imp 1074 11617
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
imp 11589 11631
imp 11574 11632
imp 11559 11633
all 11634
all 11635
all 11636
* 10265 5025
s 11638
= 1339 11639
imp 11640 89
all 11641
imp 11642 89
* 1 11639
+ 11644 480
= 5395 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
imp 11643 11650
imp 11651 89
imp 10377 1356
all 11653
all 11654
imp 11655 89
imp 1355 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
imp 11652 11665
imp 11666 89
imp 11667 89
imp 11637 11668
imp 11669 89
imp 11670 89
imp 11555 11671
imp 11672 89
imp 11673 89
imp 11539 11674
imp 11675 89
= 260 6194
imp 11677 89
all 11678
imp 11679 89
= 615 10265
imp 11681 89
all 11682
imp 11683 89
= 636 10463
imp 11685 89
all 11686
imp 11687 89
* 1391 5973
s 11689
= 1390 11690
imp 11691 89
all 11692
imp 11693 89
* 1 11690
+ 11695 1154
= 6194 11696
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 11694 11701
imp 11702 89
imp 11703 1428
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11714 1795
imp 11688 11715
imp 376 11716
imp 11684 11717
imp 11680 11718
imp 11676 11719
imp 1812 11720
all 11721
all 11722
all 11723
all 11724
v n42
* 5 11726
s 11727
+ 11728 1
= 11729 921
imp 11730 89
all 11731
imp 11732 89
+ 926 11727
= 142 11734
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 11733 11739
imp 11740 89
imp 894 11741
imp 914 11742
all 11743
all 11744
imp 11745 955
imp 11746 89
imp 11747 89
imp 909 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 995
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 894 11764
imp 10575 11765
all 11766
all 11767
imp 11768 89
imp 873 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
* 51 5395
s 11778
= 1017 11779
imp 11780 89
all 11781
imp 11782 89
* 1 11779
+ 11784 772
= 5726 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11783 11790
imp 11791 89
= 636 11244
imp 11793 89
all 11794
imp 11795 89
* 333 6194
s 11797
= 184 11798
imp 11799 89
all 11800
imp 11801 89
* 1 11798
+ 11803 17
= 10999 11804
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
imp 11802 11809
imp 11810 89
* 1055 6194
s 11812
= 7 11813
imp 11814 89
all 11815
imp 11816 89
* 1 11813
+ 11818 5
= 10999 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11817 11824
imp 11825 89
s 11250
= 184 11827
imp 11828 89
all 11829
imp 11830 89
= 1100 11250
imp 11832 89
all 11833
imp 11834 89
imp 11835 1109
imp 11836 89
imp 11837 89
imp 1099 11838
imp 11839 89
imp 11840 1255
imp 11840 89
imp 11842 1306
imp 11843 89
imp 11841 11844
imp 11845 89
imp 894 11846
imp 11831 11847
all 11848
all 11849
imp 11850 89
imp 1075 11851
imp 11852 89
imp 11853 89
imp 1074 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11826 11868
imp 11811 11869
imp 11796 11870
all 11871
all 11872
all 11873
* 10463 5395
s 11875
= 1339 11876
imp 11877 89
all 11878
imp 11879 89
* 1 11876
+ 11881 480
= 5726 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 11880 11887
imp 11888 89
imp 10575 1356
all 11890
all 11891
imp 11892 89
imp 1355 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 11889 11902
imp 11903 89
imp 11904 89
imp 11874 11905
imp 11906 89
imp 11907 89
imp 11792 11908
imp 11909 89
imp 11910 89
imp 11777 11911
imp 11912 89
= 260 10999
imp 11914 89
all 11915
imp 11916 89
= 615 10463
imp 11918 89
all 11919
imp 11920 89
= 636 10732
imp 11922 89
all 11923
imp 11924 89
* 1391 6194
s 11926
= 1390 11927
imp 11928 89
all 11929
imp 11930 89
* 1 11927
+ 11932 1154
= 10999 11933
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
imp 11931 11938
imp 11939 89
imp 11940 1428
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11951 1795
imp 11925 11952
imp 376 11953
imp 11921 11954
imp 11917 11955
imp 11913 11956
imp 1812 11957
all 11958
all 11959
all 11960
all 11961
all 11962
v n43
* 5 11964
s 11965
+ 11966 1
= 11967 921
imp 11968 89
all 11969
imp 11970 89
+ 926 11965
= 142 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11971 11977
imp 11978 89
imp 894 11979
imp 914 11980
all 11981
all 11982
imp 11983 955
imp 11984 89
imp 11985 89
imp 909 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 995
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 894 12002
imp 10843 12003
all 12004
all 12005
imp 12006 89
imp 873 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
= 5973 1025
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
imp 1023 12020
imp 12021 89
= 636 10372
imp 12023 89
all 12024
imp 12025 89
= 11244 1047
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 1044 12031
imp 12032 89
= 11244 1063
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 1061 12038
imp 12039 89
s 11488
= 184 12041
imp 12042 89
all 12043
imp 12044 89
= 1100 11488
imp 12046 89
all 12047
imp 12048 89
imp 12049 1109
imp 12050 89
imp 12051 89
imp 1099 12052
imp 12053 89
imp 12054 1255
imp 12054 89
imp 12056 1306
imp 12057 89
imp 12055 12058
imp 12059 89
imp 894 12060
imp 12045 12061
all 12062
all 12063
imp 12064 89
imp 1075 12065
imp 12066 89
imp 12067 89
imp 1074 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12040 12082
imp 12033 12083
imp 12026 12084
all 12085
all 12086
all 12087
* 10732 870
s 12089
= 1339 12090
imp 12091 89
all 12092
imp 12093 89
* 1 12090
+ 12095 480
= 5973 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 12094 12101
imp 12102 89
imp 10843 1356
all 12104
all 12105
imp 12106 89
imp 1355 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 12103 12116
imp 12117 89
imp 12118 89
imp 12088 12119
imp 12120 89
imp 12121 89
imp 12022 12122
imp 12123 89
imp 12124 89
imp 12015 12125
imp 12126 89
= 260 11244
imp 12128 89
all 12129
imp 12130 89
= 615 10732
imp 12132 89
all 12133
imp 12134 89
= 636 11000
imp 12136 89
all 12137
imp 12138 89
= 11244 1590
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 1588 12144
imp 12145 89
imp 12146 1428
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 1795
imp 12139 12158
imp 376 12159
imp 12135 12160
imp 12131 12161
imp 12127 12162
imp 1812 12163
all 12164
all 12165
all 12166
all 12167
all 12168
all 12169
v n44
* 5 12171
s 12172
+ 12173 1
= 12174 921
imp 12175 89
all 12176
imp 12177 89
+ 926 12172
= 142 12179
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 12178 12184
imp 12185 89
imp 894 12186
imp 914 12187
all 12188
all 12189
imp 12190 955
imp 12191 89
imp 12192 89
imp 909 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 995
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 894 12209
imp 11111 12210
all 12211
all 12212
imp 12213 89
imp 873 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
= 636 10570
imp 12223 89
all 12224
imp 12225 89
s 11726
= 184 12227
imp 12228 89
all 12229
imp 12230 89
= 1100 11726
imp 12232 89
all 12233
imp 12234 89
imp 12235 1109
imp 12236 89
imp 12237 89
imp 1099 12238
imp 12239 89
imp 12240 1255
imp 12240 89
imp 12242 1306
imp 12243 89
imp 12241 12244
imp 12245 89
imp 894 12246
imp 12231 12247
all 12248
all 12249
imp 12250 89
imp 1075 12251
imp 12252 89
imp 12253 89
imp 1074 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 1070 12268
imp 1054 12269
imp 12226 12270
all 12271
all 12272
all 12273
* 11000 870
s 12275
= 1339 12276
imp 12277 89
all 12278
imp 12279 89
* 1 12276
+ 12281 480
= 910 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12280 12287
imp 12288 89
imp 11111 1356
all 12290
all 12291
imp 12292 89
imp 1355 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 12289 12302
imp 12303 89
imp 12304 89
imp 12274 12305
imp 12306 89
imp 12307 89
imp 1032 12308
imp 12309 89
imp 12310 89
imp 12222 12311
imp 12312 89
= 260 10372
imp 12314 89
all 12315
imp 12316 89
= 615 11000
imp 12318 89
all 12319
imp 12320 89
= 636 11245
imp 12322 89
all 12323
imp 12324 89
imp 12325 1796
imp 376 12326
imp 12321 12327
imp 12317 12328
imp 12313 12329
imp 1812 12330
all 12331
all 12332
all 12333
all 12334
all 12335
all 12336
all 12337
v n45
* 5 12339
s 12340
+ 12341 1
= 12342 921
imp 12343 89
all 12344
imp 12345 89
+ 926 12340
= 142 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
imp 12346 12352
imp 12353 89
imp 894 12354
imp 914 12355
all 12356
all 12357
imp 12358 955
imp 12359 89
imp 12360 89
imp 909 12361
imp 12362 89
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
all 12367
imp 12368 89
imp 12369 995
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 894 12377
imp 11356 12378
all 12379
all 12380
imp 12381 89
imp 873 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
s 11964
= 184 12391
imp 12392 89
all 12393
imp 12394 89
= 1100 11964
imp 12396 89
all 12397
imp 12398 89
imp 12399 1109
imp 12400 89
imp 12401 89
imp 1099 12402
imp 12403 89
imp 12404 1255
imp 12404 89
imp 12406 1306
imp 12407 89
imp 12405 12408
imp 12409 89
imp 894 12410
imp 12395 12411
all 12412
all 12413
imp 12414 89
imp 1075 12415
imp 12416 89
imp 12417 89
imp 1074 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
imp 1070 12432
imp 1054 12433
imp 1037 12434
all 12435
all 12436
all 12437
imp 11356 1356
all 12439
all 12440
imp 12441 89
imp 1355 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
imp 1354 12451
imp 12452 89
imp 12453 89
imp 12438 12454
imp 12455 89
imp 12456 89
imp 1032 12457
imp 12458 89
imp 12459 89
imp 12390 12460
imp 12461 89
= 260 10570
imp 12463 89
all 12464
imp 12465 89
= 636 10373
imp 12467 89
all 12468
imp 12469 89
imp 12470 1796
imp 376 12471
imp 1792 12472
imp 12466 12473
imp 12462 12474
imp 1812 12475
all 12476
all 12477
all 12478
all 12479
all 12480
all 12481
all 12482
all 12483
v n46
* 5 12485
s 12486
+ 12487 1
= 12488 921
imp 12489 89
all 12490
imp 12491 89
+ 926 12486
= 142 12493
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 12492 12498
imp 12499 89
imp 894 12500
imp 914 12501
all 12502
all 12503
imp 12504 955
imp 12505 89
imp 12506 89
imp 909 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 995
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 894 12523
imp 879 12524
all 12525
all 12526
imp 12527 89
imp 873 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 12536 1378
imp 12537 89
= 260 10270
imp 12539 89
all 12540
imp 12541 89
imp 12542 1799
imp 12538 12543
imp 1812 12544
all 12545
all 12546
all 12547
all 12548
all 12549
all 12550
all 12551
all 12552
all 12553
spec 1823 4300 6309
spec 12554 3762 12555
spec 12484 3179 12556
spec 12338 2572 12557
spec 12170 915 12558
spec 11963 2674 12559
spec 11725 1076 12560
spec 11486 1135 12561
spec 11241 11242 12562
spec 10997 5 12563
spec 10730 1 12564
mp 1812 12565 6309
mp 10461 12566 6309
mp 9727 12567 6309
= 9320 4757
imp 12569 89
all 12570
imp 12571 89
= 10259 3762
imp 12573 89
all 12574
imp 12575 89
= 10662 4300
imp 12577 89
all 12578
imp 12579 89
= 9510 5
imp 12581 89
all 12582
imp 12583 89
= 10662 5
imp 12585 89
all 12586
imp 12587 89
imp 12584 12588
imp 12580 12589
= 10930 17
imp 12591 89
all 12592
imp 12593 89
= 10930 5
imp 12595 89
all 12596
imp 12597 89
imp 123 12598
imp 12594 12599
all 12600
spec 140 1136 6309
spec 12601 3179 12602
spec 12590 4402 12603
s 2877
+ 12605 1
= 12606 4757
imp 12607 89
all 12608
imp 12609 89
s 3481
+ 12611 1
= 12612 6
imp 12613 89
all 12614
imp 12615 89
imp 12616 12588
spec 422 1136 6309
spec 12617 3179 12618
mp 12610 12619 6309
mp 12576 12604 12620
spec 117 3179 6309
mp 12572 12621 12622
mp 10263 12568 12623
= 321 2146
imp 12625 89
all 12626
imp 12627 89
= 321 1137
imp 12629 89
all 12630
imp 12631 89
* 1137 5
= 321 12633
imp 12634 89
all 12635
imp 12636 89
imp 325 12637
imp 12632 12638
spec 868 1479 6309
spec 12639 1082 12640
= 321 259
imp 12642 89
all 12643
imp 12644 89
imp 281 325
imp 12645 12646
imp 123 325
imp 399 12648
all 12649
spec 140 51 6309
spec 12650 259 12651
spec 12647 1479 12652
spec 117 51 6309
mp 12645 12653 12654
= 1 2146
imp 270 12656
imp 3489 12657
all 12658
imp 12659 89
imp 5216 12660
mp 5216 6309 6309
intro 12662
intro 12663
mp 12661 6309 12664
intro 12665
dne 12666
mp 5216 12655 12667
mp 12628 12641 12668
* 1136 1082
= 874 12670
= 321 1135
imp 12672 89
all 12673
imp 12674 89
= 321 1479
imp 12676 89
all 12677
imp 12678 89
* 2877 1
= 1135 12680
imp 12681 325
imp 12679 12682
* 3481 1
= 5 12684
imp 12685 325
imp 399 12686
all 12687
spec 1721 1136 6309
spec 12688 874 12689
spec 12683 1082 12690
mp 12675 12691 6309
* 2877 1038
= 1 12693
refl 12670
law 12695
subst 12694 12670 874 6309 12696
mp 12671 12692 12697
mp 9210 12669 12698
mp 10258 12624 12699
* 2146 1135
s 12701
+ 12702 1
= 12703 5126
imp 12704 89
all 12705
imp 12706 89
= 10250 12702
imp 12708 89
all 12709
imp 12710 89
* 1137 1479
s 12712
= 10673 12713
imp 12714 89
all 12715
imp 12716 89
+ 12713 1
= 12718 5
imp 12719 89
all 12720
imp 12721 89
= 10673 5
imp 12723 89
all 12724
imp 12725 89
imp 12722 12726
imp 12717 12727
= 10941 17
imp 12729 89
all 12730
imp 12731 89
= 10941 5
imp 12733 89
all 12734
imp 12735 89
imp 123 12736
imp 12732 12737
all 12738
s 8093
s 11242
spec 140 12741 6309
spec 12739 12740 12742
spec 12728 4757 12743
+ 10248 1
= 12745 12701
imp 12746 89
all 12747
imp 12748 89
+ 10667 1
= 12750 5
imp 12751 89
all 12752
imp 12753 89
= 10673 6
imp 12755 89
all 12756
imp 12757 89
imp 12754 12758
spec 190 11242 6309
spec 12759 8093 12760
+ 1038 1
= 12762 1135
imp 12763 89
all 12764
imp 12765 89
= 7347 2146
imp 12767 89
all 12768
imp 12769 89
= 8253 1137
imp 12771 89
all 12772
imp 12773 89
+ 1045 1
= 12775 5
imp 12776 89
all 12777
imp 12778 89
= 12750 12633
imp 12780 89
all 12781
imp 12782 89
imp 12779 12783
imp 12774 12784
= 8373 1076
imp 12786 89
all 12787
imp 12788 89
* 1076 17
+ 12790 1
* 1076 5
= 12791 12792
imp 12793 89
all 12794
imp 12795 89
imp 123 12796
imp 12789 12797
all 12798
= 8493 127
imp 12800 89
all 12801
imp 12802 89
* 2674 17
+ 12804 1
= 12805 163
imp 12806 89
all 12807
imp 12808 89
imp 123 12809
imp 12803 12810
all 12811
all 12812
spec 172 1479 6309
spec 12813 1479 12814
spec 12799 1082 12815
spec 12785 874 12816
spec 107 1479 6309
mp 12770 12817 12818
= 321 2877
imp 12820 89
all 12821
imp 12822 89
= 321 3481
imp 12824 89
all 12825
imp 12826 89
= 8 1479
imp 12828 89
all 12829
imp 12830 89
imp 12681 12831
imp 12827 12832
= 321 4030
imp 12834 89
all 12835
imp 12836 89
imp 12685 219
imp 12837 12838
all 12839
spec 1726 1136 6309
spec 12840 874 12841
spec 12833 1082 12842
spec 331 1135 6309
mp 12823 12843 12844
mp 12671 12845 12697
mp 12766 12819 12846
mp 12749 12761 12847
mp 12711 12744 12848
mp 12707 12849 6309
mp 10254 12700 12850
+ 480 127
* 12852 12852
+ 12853 480
+ 772 12854
* 12855 12855
+ 12856 772
s 12857
+ 12858 1
= 12859 2166
imp 12860 89
all 12861
imp 12862 89
+ 2171 12857
= 17 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12863 12869
imp 12870 89
imp 12871 89
imp 10692 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
= 2877 208
imp 12884 89
all 12885
= 1136 0
imp 12887 89
spec 213 1136 6309
= 0 1136
= 0 1
imp 12891 89
imp 325 12892
spec 204 0 6309
spec 12893 1136 12894
mp 12823 12895 12844
= 1 2877
refl 1136
law 12898
subst 12897 1136 0 6309 12899
mp 12890 12896 12900
intro 12901
mp 12888 12889 12902
= 480 10248
* 480 208
* 10248 208
= 12905 12906
* 772 208
* 10667 208
= 12908 12909
= 772 10667
imp 12910 12911
* 870 208
= 12913 236
= 870 5
imp 12914 12915
all 12916
spec 244 480 6309
spec 12917 10248 12918
spec 12912 1 12919
* 10667 1
= 2127 12921
* 772 3481
= 12923 1
* 2877 480
* 10248 2877
* 3481 772
= 12927 1
= 12712 1
* 2146 12693
* 3481 1045
* 1137 12931
= 12932 1
* 1479 2146
* 1038 12934
* 1038 2146
+ 12935 12936
* 10667 3481
= 1 12938
= 12938 1
+ 51 1479
* 12936 12941
* 1045 1137
+ 51 2146
* 12943 12944
= 12945 1
+ 12936 12935
+ 12943 1
+ 1 12943
= 12948 12949
spec 15 12936 6309
spec 12950 12935 12951
* 12936 51
* 12936 1479
+ 12953 12954
* 12943 51
* 12943 2146
+ 12956 12957
= 12958 1
+ 12936 12954
+ 12943 12957
= 12961 12948
= 12957 1
* 2146 1479
* 1038 12964
* 1137 2146
* 1045 12966
= 12967 6914
* 1 1137
= 8265 12969
spec 66 2146 6309
spec 12970 1479 12971
refl 12965
law 12973
subst 12968 12964 12934 12972 12974
* 12943 1
* 1045 8265
= 12976 12977
* 1033 5
* 12979 1
* 1033 59
= 12980 12981
all 12982
spec 86 1038 6309
spec 12983 2146 12984
spec 12978 1479 12985
subst 12963 12965 12935 12975 12986
refl 12960
law 12988
subst 12962 12954 12935 12987 12989
+ 1 12957
= 12958 12991
spec 53 12936 6309
refl 12955
law 12994
subst 12992 12953 12936 12993 12995
subst 12959 12960 12947 12990 12996
* 12943 321
+ 12956 12976
= 12998 12999
* 1033 1076
* 13001 8
* 13001 5
* 13001 1
+ 13003 13004
= 13002 13005
all 13006
spec 74 12936 6309
spec 13007 51 13008
spec 13000 1479 13009
subst 12946 12955 12947 12997 13010
subst 12946 12947 12937 12952 13011
* 12936 2877
* 12943 3481
= 13014 12976
= 3481 1
+ 1479 51
+ 1 2146
= 7347 13018
spec 15 1479 6309
spec 13019 51 13020
+ 2146 51
= 1 13022
= 13022 1
+ 1479 0
s 13025
+ 2146 0
s 13027
= 13028 208
add0 1479
law 13030
refl 13026
law 13032
subst 13029 13025 1479 13031 13033
addS 1479 0
law 13035
subst 13024 13026 2877 13034 13036
refl 13017
law 13038
subst 13023 13017 2877 13037 13039
subst 13016 13017 12941 13021 13040
refl 13013
law 13042
subst 13015 2877 12941 13041 13043
* 1 3481
= 12938 13045
spec 12970 1038 12971
refl 12926
law 13048
subst 13046 10248 12936 13047 13049
subst 12940 13013 12942 13044 13050
subst 12940 12942 12937 13012 13051
subst 12939 12926 12937 13052 13049
* 1038 1479
+ 1038 13054
* 2146 13055
* 1045 2146
+ 1045 13057
* 1137 13058
= 13059 1
* 2146 13054
+ 10248 13061
* 1137 13057
+ 10667 13063
= 13064 1
+ 12936 13061
+ 12943 13063
= 13067 12948
= 13063 1
* 10248 1479
* 10667 2146
* 1 2146
= 13071 13072
refl 13070
law 13074
subst 13073 10248 12936 13047 13075
= 1 13071
* 1137 6914
= 12921 13078
* 12792 1
* 1076 59
= 13080 13081
all 13082
spec 86 2146 6309
spec 13083 1038 13084
spec 13079 1479 13085
subst 13077 13070 13061 13086 13075
subst 13069 13070 12954 13076 13087
subst 13069 12954 12965 12986 13088
subst 13069 12965 12935 12975 13089
refl 13066
law 13091
subst 13068 13061 12935 13090 13092
+ 1 13063
= 13064 13094
refl 13062
law 13096
subst 13095 10248 12936 13047 13097
subst 13065 13066 12947 13093 13098
* 1137 12775
+ 10667 8265
= 13100 13101
* 1076 8
+ 12792 8385
= 13103 13104
all 13105
spec 74 2146 6309
spec 13106 1038 13107
spec 13102 13054 13108
subst 13060 13062 12947 13099 13109
subst 13060 12947 12937 12952 13110
= 12932 8265
= 12931 1
* 12941 1038
* 12944 1045
= 13115 1
* 1479 1038
+ 3815 13117
* 2146 1045
+ 4353 13119
= 13120 1
+ 1038 13117
+ 1045 13119
= 13123 12775
= 7358 13072
spec 66 1479 6309
spec 13125 1038 13126
refl 13122
law 13128
subst 13124 13117 13054 13127 13129
+ 1 13119
= 13120 13131
spec 56 1038 6309
refl 13118
law 13134
subst 13132 3815 1038 13133 13135
subst 13121 13122 13055 13130 13136
* 12944 1
+ 55 7358
= 13138 13139
+ 51 5
* 13141 1
+ 55 59
= 13142 13143
all 13144
spec 80 51 6309
spec 13145 1479 13146
spec 13140 1038 13147
subst 13116 13118 13055 13137 13148
* 1 1045
= 12931 13150
refl 12693
law 13152
subst 13151 2877 12941 13041 13153
subst 13113 13114 13055 13149 13154
refl 12930
law 13156
subst 13112 12693 13055 13155 13157
subst 12933 13056 12937 13111 13158
subst 12933 12937 12926 13053 13159
= 12712 8265
= 1 12931
subst 13162 12693 1135 6309 13153
refl 12701
law 13164
subst 13161 1135 12693 13163 13165
subst 12929 12930 12926 13160 13166
subst 12928 12701 12926 13167 6309
* 480 1479
+ 480 13169
= 1 12927
* 12941 480
* 12944 772
= 13173 1
* 51 480
* 1479 480
+ 13175 13176
* 51 772
* 2146 772
+ 13178 13179
= 13180 1
+ 480 13176
+ 772 13179
= 13183 7565
spec 13125 480 13126
refl 13182
law 13186
subst 13184 13176 13169 13185 13187
+ 1 13179
= 13180 13189
spec 56 480 6309
refl 13177
law 13192
subst 13190 13175 480 13191 13193
subst 13181 13182 13170 13188 13194
spec 13140 480 13147
subst 13174 13177 13170 13195 13196
* 1 772
= 12927 13198
refl 12925
law 13200
subst 13199 2877 12941 13041 13201
subst 12928 13172 13170 13197 13202
subst 13171 12925 13170 13203 13201
* 480 12941
* 772 12944
= 13206 1
* 480 51
+ 13208 13169
* 772 51
* 772 2146
+ 13210 13211
+ 1 13211
= 13212 13213
spec 53 480 6309
refl 13209
law 13216
subst 13214 13208 480 13215 13217
* 772 321
+ 13210 2127
= 13219 13220
* 870 8
+ 2192 2194
= 13222 13223
all 13224
spec 74 480 6309
spec 13225 51 13226
spec 13221 1479 13227
subst 13207 13209 13170 13218 13228
= 12923 2127
* 480 2877
refl 13231
law 13232
subst 13230 2877 12941 13041 13233
subst 12924 13205 13170 13229 13234
subst 12924 13170 12925 13204 13235
subst 12924 12925 12926 13168 13236
subst 12922 2877 208 6309 13237
mp 12907 12920 13238
mp 12904 6309 13239
intro 13240
gen 13241
mp 12886 12903 13242
intro 13243
dne 13244
subst 12883 142 11242 13245 6309
mp 10247 12851 13246
mp 1795 10218 13247
intro 13248
mp 376 6309 6309
intro 13250
intro 13251
mp 9049 6309 13252
intro 13253
dne 13254
mp 376 13249 13255
intro 13256
mp 700 6309 6309
intro 13258
intro 13259
mp 9049 6309 13260
intro 13261
dne 13262
mp 700 13257 13263
intro 13264
= 321 12701
imp 13266 89
all 13267
imp 13268 89
= 321 12712
imp 13270 89
all 13271
imp 13272 89
= 12718 5472
imp 13274 89
all 13275
imp 13276 89
+ 910 1410
* 13278 13278
+ 13279 910
s 13280
+ 13281 1
* 915 1076
s 13283
* 13284 5
s 13285
= 13282 13286
imp 13287 89
all 13288
imp 13289 89
* 1 13286
+ 13291 13280
= 17 13292
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
imp 13290 13297
imp 13298 89
imp 13299 89
imp 10692 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 2229 1793
imp 13312 89
imp 13311 13313
imp 13277 13314
imp 13273 13315
imp 10666 13316
imp 10661 13317
imp 10657 13318
imp 1812 13319
* 1076 2146
= 321 13321
imp 13322 89
all 13323
imp 13324 89
s 13321
+ 13326 1
= 13327 5782
imp 13328 89
all 13329
imp 13330 89
* 2572 2674
s 13332
* 13333 5
s 13334
= 1415 13335
imp 13336 89
all 13337
imp 13338 89
* 1 13335
+ 13340 1413
= 17 13341
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 13339 13346
imp 13347 89
imp 13348 89
imp 10960 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13360 1795
imp 13331 13361
imp 13325 13362
imp 10934 13363
imp 10929 13364
imp 10925 13365
imp 1812 13366
all 13367
spec 11241 8093 12562
spec 13368 127 13369
spec 13320 17 13370
mp 1812 13371 6309
mp 10461 13372 6309
mp 9727 13373 6309
mp 10263 13374 12623
spec 12639 874 12640
mp 12628 13376 12668
mp 12675 13377 6309
mp 13269 13375 13378
mp 12707 13379 6309
mp 8138 13380 6309
mp 9050 13265 13381
intro 13382
mp 6540 6309 6309
intro 13384
intro 13385
mp 9046 6309 13386
intro 13387
dne 13388
mp 6540 13383 13389
intro 13390
mp 6717 6309 6309
intro 13392
intro 13393
mp 9046 6309 13394
intro 13395
dne 13396
mp 6717 13391 13397
intro 13398
= 8218 6387
imp 13400 89
all 13401
imp 13402 89
+ 6392 8216
= 17 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13403 13409
imp 13410 89
imp 13411 89
imp 8109 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
= 4352 5126
imp 13424 89
all 13425
imp 13426 89
= 321 1045
imp 13428 89
all 13429
imp 13430 89
= 4707 5472
imp 13432 89
all 13433
imp 13434 89
+ 1045 1410
* 13436 13436
+ 13437 1045
s 13438
+ 13439 1
* 875 5
s 13441
= 13440 13442
imp 13443 89
all 13444
imp 13445 89
* 1 13442
+ 13447 13438
= 17 13448
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 13446 13453
imp 13454 89
imp 13455 89
imp 10692 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
imp 6896 1793
imp 13468 89
imp 13467 13469
imp 13435 13470
imp 13431 13471
imp 10666 13472
imp 10661 13473
imp 10657 13474
imp 1812 13475
= 321 1033
imp 13477 89
all 13478
imp 13479 89
+ 1472 1
= 13481 5782
imp 13482 89
all 13483
imp 13484 89
* 1136 5
s 13486
= 1415 13487
imp 13488 89
all 13489
imp 13490 89
* 1 13487
+ 13492 1413
= 17 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13491 13498
imp 13499 89
imp 13500 89
imp 10960 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13512 1795
imp 13485 13513
imp 13480 13514
imp 10934 13515
imp 10929 13516
imp 10925 13517
imp 1812 13518
all 13519
spec 11241 1082 12562
spec 13520 772 13521
spec 13476 480 13522
mp 1812 13523 6309
mp 10461 13524 6309
mp 9727 13525 6309
mp 10263 13526 12623
mp 9210 13527 12698
+ 1136 1
= 13529 5126
imp 13530 89
all 13531
imp 13532 89
= 4352 1136
imp 13534 89
all 13535
imp 13536 89
= 4707 2877
imp 13538 89
all 13539
imp 13540 89
= 10259 5
imp 13542 89
all 13543
imp 13544 89
= 4707 5
imp 13546 89
all 13547
imp 13548 89
imp 13545 13549
imp 13541 13550
= 13481 17
imp 13552 89
all 13553
imp 13554 89
= 13481 5
imp 13556 89
all 13557
imp 13558 89
imp 123 13559
imp 13555 13560
all 13561
spec 140 1083 6309
spec 13562 875 13563
spec 13551 4757 13564
= 4707 6
imp 13566 89
all 13567
imp 13568 89
imp 12779 13569
spec 190 1082 6309
spec 13570 874 13571
mp 12766 13572 12846
mp 13537 13565 13573
= 13529 12702
imp 13575 89
all 13576
imp 13577 89
= 10259 12713
imp 13579 89
all 13580
imp 13581 89
imp 12722 13545
imp 13582 13583
= 10662 17
imp 13585 89
all 13586
imp 13587 89
imp 123 12588
imp 13588 13589
all 13590
spec 140 875 6309
spec 13591 12740 13592
spec 13584 4757 13593
= 4080 12701
imp 13595 89
all 13596
imp 13597 89
= 7150 5
imp 13599 89
all 13600
imp 13601 89
= 10259 6
imp 13603 89
all 13604
imp 13605 89
imp 13602 13606
spec 190 874 6309
spec 13607 8093 13608
* 51 1135
+ 13610 1
= 13611 12701
imp 13612 89
all 13613
imp 13614 89
= 4080 13610
imp 13616 89
all 13617
imp 13618 89
* 51 1479
= 7150 13620
imp 13621 89
all 13622
imp 13623 89
+ 13620 1
= 13625 5
imp 13626 89
all 13627
imp 13628 89
imp 13629 13602
imp 13624 13630
= 7347 17
imp 13632 89
all 13633
imp 13634 89
= 7347 5
imp 13636 89
all 13637
imp 13638 89
imp 123 13639
imp 13635 13640
all 13641
* 51 874
spec 140 874 6309
spec 13642 13643 13644
spec 13631 8093 13645
= 874 13643
= 1135 1
imp 13648 13602
spec 125 874 6309
spec 13649 13643 13650
= 1 13610
spec 56 874 6309
refl 13643
law 13654
subst 13652 13643 874 13653 13655
mp 13647 13651 13656
mp 13619 13646 13657
+ 12701 1
= 13659 12701
imp 13660 89
all 13661
imp 13662 89
= 13625 12712
imp 13664 89
all 13665
imp 13666 89
+ 12712 1
= 13668 5
imp 13669 89
all 13670
imp 13671 89
imp 13672 13629
imp 13667 13673
* 51 2146
+ 13675 1
= 13676 17
imp 13677 89
all 13678
imp 13679 89
= 13676 5
imp 13681 89
all 13682
imp 13683 89
imp 123 13684
imp 13680 13685
all 13686
spec 140 13643 6309
spec 13687 8093 13688
spec 13674 8093 13689
= 4080 1135
imp 13691 89
all 13692
imp 13693 89
= 13625 12633
imp 13695 89
all 13696
imp 13697 89
imp 13602 13698
imp 12632 13699
= 321 1076
imp 13701 89
all 13702
imp 13703 89
* 51 17
+ 13705 1
= 13706 12792
imp 13707 89
all 13708
imp 13709 89
imp 123 13710
imp 13704 13711
all 13712
= 13706 163
imp 13714 89
all 13715
imp 13716 89
imp 123 13717
imp 376 13718
all 13719
all 13720
spec 172 51 6309
spec 13721 1479 13722
spec 13713 874 13723
spec 13700 874 13724
mp 12628 13725 12668
spec 107 874 6309
mp 13694 13726 13727
mp 13615 13690 13728
= 8093 8093
= 12701 1
imp 13731 13672
spec 125 8093 6309
spec 13732 8093 13733
refl 8093
law 13735
mp 13730 13734 13736
mp 13663 13729 13737
mp 13615 13658 13738
mp 13598 13609 13739
mp 13578 13594 13740
mp 12707 13741 6309
mp 13533 13574 13742
mp 13427 13528 13743
mp 13423 13744 6309
mp 9047 13399 13745
intro 13746
mp 6896 6309 6309
intro 13748
intro 13749
mp 9043 6309 13750
intro 13751
dne 13752
mp 6896 13747 13753
intro 13754
mp 7050 6309 6309
intro 13756
intro 13757
mp 9043 6309 13758
intro 13759
dne 13760
mp 7050 13755 13761
intro 13762
+ 1045 127
* 13764 13764
+ 13765 1045
+ 1033 13766
* 13767 13767
+ 13768 1033
s 13769
+ 13770 1
* 4030 5
s 13772
= 13771 13773
imp 13774 89
all 13775
imp 13776 89
* 1 13773
+ 13778 13769
= 17 13779
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 13777 13784
imp 13785 89
imp 13786 89
imp 8109 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
= 10259 5472
imp 13799 89
all 13800
imp 13801 89
+ 1169 1410
* 13803 13803
+ 13804 1169
s 13805
+ 13806 1
* 1077 5
s 13808
= 13807 13809
imp 13810 89
all 13811
imp 13812 89
* 1 13809
+ 13814 13805
= 17 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13813 13820
imp 13821 89
imp 13822 89
imp 10692 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
imp 9210 1793
imp 13835 89
imp 13834 13836
imp 13802 13837
imp 12679 13838
imp 10666 13839
imp 10661 13840
imp 10657 13841
imp 1812 13842
= 10662 5782
imp 13844 89
all 13845
imp 13846 89
* 2675 5
s 13848
= 1415 13849
imp 13850 89
all 13851
imp 13852 89
* 1 13849
+ 13854 1413
= 17 13855
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 13853 13860
imp 13861 89
imp 13862 89
imp 10960 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
imp 13874 1795
imp 13847 13875
imp 12628 13876
imp 10934 13877
imp 10929 13878
imp 10925 13879
imp 1812 13880
all 13881
spec 11241 874 12562
spec 13882 910 13883
spec 13843 870 13884
mp 1812 13885 6309
mp 10461 13886 6309
mp 9727 13887 6309
mp 10263 13888 12623
mp 12675 13889 6309
mp 13533 13890 13742
mp 13798 13891 6309
mp 9044 13763 13892
intro 13893
mp 9038 6309 6309
intro 13895
intro 13896
mp 9040 6309 13897
intro 13898
dne 13899
mp 9038 13894 13900
intro 13901
mp 8996 6309 6309
intro 13903
intro 13904
mp 9040 6309 13905
intro 13906
dne 13907
mp 8996 13902 13908
intro 13909
= 8265 10248
imp 13911 89
all 13912
imp 13913 89
* 12966 1
= 13915 10248
imp 13916 89
all 13917
imp 13918 89
imp 13914 13919
= 8 2146
imp 13921 89
all 13922
imp 13923 89
= 59 4655
imp 13925 89
all 13926
imp 13927 89
= 59 1045
imp 13929 89
all 13930
imp 13931 89
imp 13928 13932
imp 292 13933
imp 13924 13934
all 13935
= 10259 2146
imp 13937 89
all 13938
imp 13939 89
= 10662 1137
imp 13941 89
all 13942
imp 13943 89
= 8 1137
imp 13945 89
all 13946
imp 13947 89
= 59 5025
imp 13949 89
all 13950
imp 13951 89
= 59 1033
imp 13953 89
all 13954
imp 13955 89
imp 13952 13956
imp 292 13957
imp 13948 13958
all 13959
= 8385 10667
imp 13961 89
all 13962
imp 13963 89
* 1076 1137
* 13965 1
= 13966 10667
imp 13967 89
all 13968
imp 13969 89
imp 13964 13970
+ 1038 127
* 13972 13972
+ 13973 1038
+ 1045 13974
* 13975 13975
+ 13976 1045
s 13977
+ 13978 1
= 13979 13442
imp 13980 89
all 13981
imp 13982 89
+ 13447 13977
= 17 13984
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 13983 13989
imp 13990 89
imp 13991 89
imp 10692 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 9113 7929
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
imp 7935 9082
imp 9076 14009
imp 14010 89
imp 14008 14011
imp 14012 89
imp 14013 89
imp 7927 14014
imp 14015 89
imp 14016 89
imp 9097 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 14022 119
imp 10010 14023
all 14024
all 14025
imp 9113 7002
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 7008 9082
imp 9076 14032
imp 14033 89
imp 14031 14034
imp 14035 89
imp 14036 89
imp 7000 14037
imp 14038 89
imp 14039 89
imp 9097 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 14045 119
imp 9096 14046
all 14047
all 14048
imp 14049 89
imp 14026 14050
imp 14051 89
imp 10721 14052
imp 14003 14053
imp 13971 14054
imp 13960 14055
imp 10677 14056
imp 13431 14057
imp 13944 14058
imp 10666 14059
= 10930 1076
imp 14061 89
all 14062
imp 14063 89
= 8 1076
imp 14065 89
all 14066
imp 14067 89
= 59 5395
imp 14069 89
all 14070
imp 14071 89
= 59 1169
imp 14073 89
all 14074
imp 14075 89
imp 14072 14076
imp 292 14077
imp 14068 14078
all 14079
= 8505 10935
imp 14081 89
all 14082
imp 14083 89
* 2674 1076
* 14085 1
= 14086 10935
imp 14087 89
all 14088
imp 14089 89
imp 14084 14090
= 13771 13487
imp 14092 89
all 14093
imp 14094 89
+ 13492 13769
= 17 14096
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 14095 14101
imp 14102 89
imp 14103 89
imp 10960 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 9336 1946
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 9388
imp 14121 89
imp 14122 89
imp 2334 14123
imp 14124 89
imp 14125 89
imp 9325 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 9380 8022
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
imp 8028 9351
imp 9345 14137
imp 14138 89
imp 14136 14139
imp 14140 89
imp 14141 89
imp 8020 14142
imp 14143 89
imp 14144 89
imp 9366 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
imp 14150 119
imp 14131 14151
all 14152
all 14153
imp 9336 1997
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 9430
imp 14160 89
imp 14161 89
imp 2417 14162
imp 14163 89
imp 14164 89
imp 9325 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 9380 7929
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 7935 9351
imp 9345 14176
imp 14177 89
imp 14175 14178
imp 14179 89
imp 14180 89
imp 7927 14181
imp 14182 89
imp 14183 89
imp 9366 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14189 119
imp 14170 14190
all 14191
all 14192
imp 14193 89
imp 14154 14194
imp 14195 89
imp 10989 14196
imp 14115 14197
imp 14091 14198
imp 14080 14199
imp 10945 14200
imp 13480 14201
imp 14064 14202
imp 10934 14203
all 14204
= 11198 2674
imp 14206 89
all 14207
imp 14208 89
= 321 1169
imp 14210 89
all 14211
imp 14212 89
+ 10220 1
= 14214 6025
imp 14215 89
all 14216
imp 14217 89
= 8 2674
imp 14219 89
all 14220
imp 14221 89
= 59 5726
imp 14223 89
all 14224
imp 14225 89
= 59 874
imp 14227 89
all 14228
imp 14229 89
imp 14226 14230
imp 292 14231
imp 14222 14232
all 14233
= 8625 10219
imp 14235 89
all 14236
imp 14237 89
* 915 2674
* 14239 1
= 14240 10219
imp 14241 89
all 14242
imp 14243 89
imp 14238 14244
+ 1169 1491
* 14246 14246
+ 14247 1169
s 14248
+ 14249 1
* 2877 5
s 14251
= 14250 14252
imp 14253 89
all 14254
imp 14255 89
* 1 14252
+ 14257 14248
= 17 14258
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 14256 14263
imp 14264 89
imp 14265 89
imp 11221 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
* 3179 1479
s 14278
* 14279 5
s 14280
= 1415 14281
imp 14282 89
all 14283
imp 14284 89
* 1 14281
+ 14286 1413
= 17 14287
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
imp 14285 14292
imp 14293 89
imp 14294 89
imp 11221 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 9526 1946
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 14311 9578
imp 14312 89
imp 14313 89
imp 2334 14314
imp 14315 89
imp 14316 89
imp 9515 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 9570 8303
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
imp 8309 9541
imp 9535 14328
imp 14329 89
imp 14327 14330
imp 14331 89
imp 14332 89
imp 8287 14333
imp 14334 89
imp 14335 89
imp 9556 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 119
imp 14322 14342
all 14343
all 14344
imp 9526 1997
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 14350 9620
imp 14351 89
imp 14352 89
imp 2417 14353
imp 14354 89
imp 14355 89
imp 9515 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 9570 1974
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 9601
imp 14367 89
imp 14368 89
imp 2437 14369
imp 14370 89
imp 14371 89
imp 9556 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 14377 119
imp 14361 14378
all 14379
all 14380
imp 14381 89
imp 14345 14382
imp 14383 89
imp 14306 14384
imp 14277 14385
imp 14245 14386
imp 14234 14387
imp 14218 14388
imp 14213 14389
imp 14209 14390
imp 11202 14391
all 14392
all 14393
= 10421 6025
imp 14395 89
all 14396
imp 14397 89
= 10421 915
imp 14399 89
all 14400
imp 14401 89
= 321 874
imp 14403 89
all 14404
imp 14405 89
+ 10694 1
= 14407 10265
imp 14408 89
all 14409
imp 14410 89
= 8 915
imp 14412 89
all 14413
imp 14414 89
= 59 5973
imp 14416 89
all 14417
imp 14418 89
= 59 1135
imp 14420 89
all 14421
imp 14422 89
imp 14419 14423
imp 292 14424
imp 14415 14425
all 14426
= 8760 10693
imp 14428 89
all 14429
imp 14430 89
* 2572 915
* 14432 1
= 14433 10693
imp 14434 89
all 14435
imp 14436 89
imp 14431 14437
* 4402 5726
s 14439
= 1390 14440
imp 14441 89
all 14442
imp 14443 89
* 1 14440
+ 14445 1154
= 5973 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14444 14451
imp 14452 89
* 3481 5
s 14454
= 1496 14455
imp 14456 89
all 14457
imp 14458 89
* 1 14455
+ 14460 1494
= 17 14461
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 14459 14466
imp 14467 89
imp 14468 89
imp 14453 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
* 3762 2146
s 14481
* 14482 5
s 14483
= 1415 14484
imp 14485 89
all 14486
imp 14487 89
* 1 14484
+ 14489 1413
= 17 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14488 14495
imp 14496 89
imp 14497 89
imp 14453 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 9718 1946
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
imp 14514 9770
imp 14515 89
imp 14516 89
imp 2334 14517
imp 14518 89
imp 14519 89
imp 9707 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 9762 1877
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
imp 14530 9736
imp 14531 89
imp 14532 89
imp 2379 14533
imp 14534 89
imp 14535 89
imp 9748 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 14541 119
imp 14525 14542
all 14543
all 14544
imp 9718 1997
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
imp 14550 9812
imp 14551 89
imp 14552 89
imp 2417 14553
imp 14554 89
imp 14555 89
imp 9707 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 9762 1974
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 9793
imp 14567 89
imp 14568 89
imp 2437 14569
imp 14570 89
imp 14571 89
imp 9748 14572
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 14577 119
imp 14561 14578
all 14579
all 14580
imp 14581 89
imp 14545 14582
imp 14583 89
imp 14509 14584
imp 14480 14585
imp 14438 14586
imp 14427 14587
imp 14411 14588
imp 14406 14589
imp 14402 14590
imp 14398 14591
all 14592
all 14593
all 14594
= 10322 10265
imp 14596 89
all 14597
imp 14598 89
= 10322 2572
imp 14600 89
all 14601
imp 14602 89
* 2572 480
s 14604
+ 14605 1
= 14606 10463
imp 14607 89
all 14608
imp 14609 89
= 8 2572
imp 14611 89
all 14612
imp 14613 89
= 59 6194
imp 14615 89
all 14616
imp 14617 89
imp 14618 776
imp 292 14619
imp 14614 14620
all 14621
= 9077 14604
imp 14623 89
all 14624
imp 14625 89
* 3179 2572
* 14627 1
= 14628 14604
imp 14629 89
all 14630
imp 14631 89
imp 14626 14632
* 4757 5973
s 14634
= 1390 14635
imp 14636 89
all 14637
imp 14638 89
* 1 14635
+ 14640 1154
= 6194 14641
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 14639 14646
imp 14647 89
imp 14648 2287
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
* 4300 910
s 14660
* 14661 5
s 14662
= 1415 14663
imp 14664 89
all 14665
imp 14666 89
* 1 14663
+ 14668 1413
= 17 14669
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 14667 14674
imp 14675 89
imp 14676 89
imp 14648 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
+ 5025 1
= 14689 51
imp 14690 89
all 14691
imp 14692 89
imp 14693 370
* 5 10999
s 14695
+ 14696 1
= 14697 921
imp 14698 89
all 14699
imp 14700 89
+ 926 14695
= 142 14702
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
imp 14701 14707
imp 14708 89
imp 894 14709
imp 914 14710
all 14711
all 14712
imp 14713 1864
imp 14714 89
imp 14715 89
imp 909 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 1946
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
* 5025 1
= 14730 5
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
imp 1952 14735
imp 10661 14736
imp 14737 89
imp 14729 14738
imp 14739 89
imp 14740 89
imp 2334 14741
imp 14742 89
imp 14743 89
imp 14694 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14693 394
imp 1914 14710
all 14751
all 14752
imp 14753 1933
imp 14754 89
imp 14755 89
imp 909 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 14764 1877
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
imp 1887 14735
imp 10661 14770
imp 14771 89
imp 14769 14772
imp 14773 89
imp 14774 89
imp 2379 14775
imp 14776 89
imp 14777 89
imp 14750 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 14783 119
imp 14749 14784
all 14785
all 14786
imp 14724 1997
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
imp 2003 14735
imp 10661 14793
imp 14794 89
imp 14792 14795
imp 14796 89
imp 14797 89
imp 2417 14798
imp 14799 89
imp 14800 89
imp 14694 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 14764 1974
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 1980 14735
imp 10661 14812
imp 14813 89
imp 14811 14814
imp 14815 89
imp 14816 89
imp 2437 14817
imp 14818 89
imp 14819 89
imp 14750 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14825 119
imp 14806 14826
all 14827
all 14828
imp 14829 89
imp 14787 14830
imp 14831 89
imp 14688 14832
imp 14659 14833
imp 14633 14834
imp 14622 14835
imp 14610 14836
imp 2229 14837
imp 14603 14838
imp 14599 14839
all 14840
all 14841
all 14842
all 14843
spec 14844 1082 6309
spec 14595 772 14845
spec 14394 480 14846
spec 14205 5 14847
spec 14060 1 14848
mp 10263 14849 12623
= 10259 2877
imp 14851 89
all 14852
imp 14853 89
= 10662 3481
imp 14855 89
all 14856
imp 14857 89
imp 12588 12588
imp 14858 14859
spec 12601 1136 12602
spec 14860 1479 14861
spec 107 1136 6309
mp 14854 14862 14863
= 12606 2146
imp 14865 89
all 14866
imp 14867 89
= 10259 12605
imp 14869 89
all 14870
imp 14871 89
= 10662 12611
imp 14873 89
all 14874
imp 14875 89
= 12612 5
imp 14877 89
all 14878
imp 14879 89
imp 14880 12588
imp 14876 14881
s 1136
spec 12601 14883 12602
spec 14882 1479 14884
spec 117 1136 6309
mp 14872 14885 14886
mp 14868 14887 6309
mp 13940 14864 14888
mp 13940 14850 14889
mp 9210 14890 12698
mp 10254 14891 12850
= 260 2877
imp 14893 89
all 14894
imp 14895 89
= 59 3481
imp 14897 89
all 14898
imp 14899 89
imp 270 12897
imp 14900 14901
all 14902
imp 14903 89
imp 14896 14904
imp 14905 89
= 8 3481
imp 14907 89
all 14908
imp 14909 89
imp 13928 2244
imp 292 14911
imp 14910 14912
all 14913
= 8 4030
imp 14915 89
all 14916
imp 14917 89
imp 13952 2885
imp 292 14919
imp 14918 14920
all 14921
= 260 3481
imp 14923 89
all 14924
imp 14925 89
= 59 4030
imp 14927 89
all 14928
imp 14929 89
= 1 3481
imp 270 14931
imp 14930 14932
all 14933
imp 14934 89
imp 14926 14935
imp 14936 89
imp 13952 285
imp 292 14938
imp 13948 14939
all 14940
imp 12681 14941
imp 14937 14942
imp 14922 14943
= 8 1077
imp 14945 89
all 14946
imp 14947 89
imp 14072 268
imp 292 14949
imp 14948 14950
all 14951
= 260 4030
imp 14953 89
all 14954
imp 14955 89
= 59 1077
imp 14957 89
all 14958
imp 14959 89
= 1 4030
imp 270 14961
imp 14960 14962
all 14963
imp 14964 89
imp 14956 14965
imp 14966 89
imp 14072 285
imp 292 14968
imp 14068 14969
all 14970
imp 12685 14971
imp 14967 14972
imp 14952 14973
all 14974
imp 14226 268
imp 292 14976
imp 1643 14977
all 14978
imp 14226 285
imp 292 14980
imp 1708 14981
all 14982
imp 1729 14983
imp 1662 14984
imp 14979 14985
all 14986
all 14987
spec 1735 3762 6309
spec 14988 1135 14989
spec 14975 874 14990
spec 14944 1082 14991
mp 14914 14992 6309
mp 14906 14993 6309
mp 12671 14994 12697
mp 13936 14892 14995
= 13966 5
imp 14997 89
all 14998
imp 14999 89
imp 8389 15000
= 8265 12701
imp 15002 89
all 15003
imp 15004 89
= 13915 12701
imp 15006 89
all 15007
imp 15008 89
imp 15005 15009
= 8093 8092
= 1479 1136
imp 15012 89
imp 12661 89
= 1 1137
imp 270 15015
imp 4038 15016
all 15017
imp 15018 89
imp 5562 15019
imp 15020 89
= 2146 2877
imp 15022 89
= 12701 12680
= 8385 12712
imp 15025 89
all 15026
imp 15027 89
= 13966 12712
imp 15029 89
all 15030
imp 15031 89
imp 15028 15032
imp 15033 15001
imp 15024 15034
imp 13704 15035
imp 15023 15036
imp 14937 15037
imp 15021 15038
= 1137 3481
imp 15040 89
= 321 2674
imp 15042 89
all 15043
imp 15044 89
= 8505 17
imp 15046 89
all 15047
imp 15048 89
= 14086 17
imp 15050 89
all 15051
imp 15052 89
imp 15049 15053
= 14086 5
imp 15055 89
all 15056
imp 15057 89
imp 8509 15058
imp 15054 15059
imp 12685 15060
imp 15045 15061
imp 15041 15062
imp 14967 15063
imp 9199 15064
all 15065
= 260 1077
imp 15067 89
all 15068
imp 15069 89
= 59 2675
imp 15071 89
all 15072
imp 15073 89
= 1 1077
imp 270 15075
imp 15074 15076
all 15077
imp 15078 89
imp 15070 15079
imp 15080 89
= 1076 4030
imp 15082 89
* 4030 1
= 5 15084
* 127 2674
* 15086 1
= 15087 17
imp 15088 89
all 15089
imp 15090 89
imp 250 15091
= 15087 5
imp 15093 89
all 15094
imp 15095 89
imp 457 15096
imp 15092 15097
imp 15085 15098
imp 376 15099
imp 15083 15100
imp 15081 15101
imp 9206 15102
all 15103
all 15104
= 2674 127
imp 15106 89
* 127 915
* 15108 1
= 15109 17
imp 15110 89
all 15111
imp 15112 89
imp 250 15113
= 15109 5
imp 15115 89
all 15116
imp 15117 89
imp 457 15118
imp 15114 15119
imp 1761 15120
imp 376 15121
imp 15107 15122
imp 1758 15123
imp 9319 15124
all 15125
all 15126
all 15127
spec 1783 1479 6309
spec 15128 1136 15129
spec 15105 2146 15130
spec 15066 8093 15131
spec 15039 142 15132
mp 15014 15133 6309
mp 14906 15134 6309
= 1136 1479
= 2877 1
imp 15137 89
imp 14880 15138
spec 204 1136 6309
spec 15139 1479 15140
mp 14868 15141 6309
refl 1479
law 15143
subst 12656 1479 1136 6309 15144
mp 15136 15142 15145
intro 15146
mp 15013 15135 15147
mp 12632 15148 6309
= 1 12925
refl 8092
law 15151
subst 15150 8092 8093 6309 15152
mp 15011 15149 15153
mp 15010 15154 6309
subst 15001 142 11242 13245 15155
mp 13920 14996 15156
mp 13423 15157 6309
mp 10247 15158 13246
mp 9041 13910 15159
intro 15160
mp 8951 6309 6309
intro 15162
intro 15163
mp 8953 6309 15164
intro 15165
dne 15166
mp 8951 15161 15167
intro 15168
mp 8909 6309 6309
intro 15170
intro 15171
mp 8953 6309 15172
intro 15173
dne 15174
mp 8909 15169 15175
intro 15176
imp 13924 14912
all 15178
imp 13948 14920
all 15180
+ 1033 127
* 15182 15182
+ 15183 1033
+ 1169 15184
* 15185 15185
+ 15186 1169
s 15187
+ 15188 1
= 15189 13809
imp 15190 89
all 15191
imp 15192 89
+ 13814 15187
= 17 15194
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 15193 15199
imp 15200 89
imp 15201 89
imp 10692 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 9096 9988
all 15214
all 15215
imp 15216 89
imp 9252 15217
imp 15218 89
imp 13311 15219
imp 15213 15220
imp 15033 15221
imp 15181 15222
imp 13277 15223
imp 12679 15224
imp 13944 15225
imp 10666 15226
imp 14072 3489
imp 292 15228
imp 14068 15229
all 15230
= 8505 13321
imp 15232 89
all 15233
imp 15234 89
= 14086 13321
imp 15236 89
all 15237
imp 15238 89
imp 15235 15239
+ 1169 127
* 15241 15241
+ 15242 1169
+ 874 15243
* 15244 15244
+ 15245 874
s 15246
+ 15247 1
= 15248 13849
imp 15249 89
all 15250
imp 15251 89
+ 13854 15246
= 17 15253
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 15252 15258
imp 15259 89
imp 15260 89
imp 10960 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
imp 9380 8423
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 8429 9351
imp 9345 15278
imp 15279 89
imp 15277 15280
imp 15281 89
imp 15282 89
imp 8407 15283
imp 15284 89
imp 15285 89
imp 9366 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 15291 119
imp 14131 15292
all 15293
all 15294
imp 9380 8303
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
imp 8309 9351
imp 9345 15301
imp 15302 89
imp 15300 15303
imp 15304 89
imp 15305 89
imp 8287 15306
imp 15307 89
imp 15308 89
imp 9366 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 15314 119
imp 14170 15315
all 15316
all 15317
imp 15318 89
imp 15295 15319
imp 15320 89
imp 13360 15321
imp 15272 15322
imp 15240 15323
imp 15231 15324
imp 13331 15325
imp 12628 15326
imp 14064 15327
imp 10934 15328
all 15329
+ 8111 1
= 15331 6025
imp 15332 89
all 15333
imp 15334 89
imp 14226 4038
imp 292 15336
imp 14222 15337
all 15338
= 8625 8110
imp 15340 89
all 15341
imp 15342 89
= 14240 8110
imp 15344 89
all 15345
imp 15346 89
imp 15343 15347
+ 1135 1491
* 15349 15349
+ 15350 1135
s 15351
+ 15352 1
* 1115 5
s 15354
= 15353 15355
imp 15356 89
all 15357
imp 15358 89
* 1 15355
+ 15360 15351
= 17 15361
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
imp 15359 15366
imp 15367 89
imp 15368 89
imp 11221 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
* 3179 915
s 15381
* 15382 5
s 15383
= 1415 15384
imp 15385 89
all 15386
imp 15387 89
* 1 15384
+ 15389 1413
= 17 15390
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
imp 15388 15395
imp 15396 89
imp 15397 89
imp 11221 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 9570 8543
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 8549 9541
imp 9535 15415
imp 15416 89
imp 15414 15417
imp 15418 89
imp 15419 89
imp 8527 15420
imp 15421 89
imp 15422 89
imp 9556 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15428 119
imp 14322 15429
all 15430
all 15431
imp 15432 14382
imp 15433 89
imp 15409 15434
imp 15380 15435
imp 15348 15436
imp 15339 15437
imp 15335 15438
imp 12632 15439
imp 14209 15440
imp 11202 15441
all 15442
all 15443
+ 13284 1
= 15445 10265
imp 15446 89
all 15447
imp 15448 89
imp 14419 4528
imp 292 15450
imp 14415 15451
all 15452
= 8760 13283
imp 15454 89
all 15455
imp 15456 89
= 14433 13283
imp 15458 89
all 15459
imp 15460 89
imp 15457 15461
* 3864 5
s 15463
= 1496 15464
imp 15465 89
all 15466
imp 15467 89
* 1 15464
+ 15469 1494
= 17 15470
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
imp 15468 15475
imp 15476 89
imp 15477 89
imp 14453 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
imp 15486 89
all 15487
imp 15488 89
* 3762 2572
s 15490
* 15491 5
s 15492
= 1415 15493
imp 15494 89
all 15495
imp 15496 89
* 1 15493
+ 15498 1413
= 17 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 15497 15504
imp 15505 89
imp 15506 89
imp 14453 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 15518 14584
imp 15489 15519
imp 15462 15520
imp 15453 15521
imp 15449 15522
imp 13704 15523
imp 14402 15524
imp 14398 15525
all 15526
all 15527
all 15528
spec 14844 874 6309
spec 15529 910 15530
spec 15444 870 15531
spec 15330 127 15532
spec 15227 17 15533
mp 10263 15534 12623
mp 13940 15535 14889
mp 12675 15536 6309
mp 12707 15537 6309
= 7150 2877
imp 15539 89
all 15540
imp 15541 89
= 7347 3481
imp 15543 89
all 15544
imp 15545 89
imp 14918 14939
all 15547
imp 15548 14941
imp 15546 15549
= 8253 17
imp 15551 89
all 15552
imp 15553 89
imp 1701 14969
all 15555
imp 15556 14971
imp 15554 15557
all 15558
imp 1701 14981
all 15560
imp 15561 14983
imp 132 15562
all 15563
all 15564
spec 1715 3762 6309
spec 15565 1135 15566
spec 15559 1136 15567
spec 15550 874 15568
spec 117 1135 6309
mp 15542 15569 15570
mp 14914 15571 6309
mp 15179 15538 15572
mp 15010 15573 6309
mp 13798 15574 6309
mp 8138 15575 6309
mp 8954 15177 15576
intro 15577
mp 8151 6309 6309
intro 15579
intro 15580
mp 8153 6309 15581
intro 15582
dne 15583
mp 8151 15578 15584
intro 15585
mp 8150 6309 6309
intro 15587
intro 15588
mp 8153 6309 15589
intro 15590
dne 15591
mp 8150 15586 15592
intro 15593
mp 8154 6309 6309
intro 15595
intro 15596
mp 8156 6309 15597
intro 15598
dne 15599
mp 8154 15594 15600
intro 15601
mp 8149 6309 6309
intro 15603
intro 15604
mp 8156 6309 15605
intro 15606
dne 15607
mp 8149 15602 15608
intro 15609
mp 8157 6309 6309
intro 15611
intro 15612
mp 8159 6309 15613
intro 15614
dne 15615
mp 8157 15610 15616
intro 15617
mp 8138 6309 6309
intro 15619
intro 15620
mp 8159 6309 15621
intro 15622
dne 15623
mp 8138 15618 15624
intro 15625
mp 8160 6309 6309
intro 15627
intro 15628
mp 8162 6309 15629
intro 15630
dne 15631
mp 8160 15626 15632
intro 15633
mp 8094 6309 6309
intro 15635
intro 15636
mp 8162 6309 15637
intro 15638
dne 15639
mp 8094 15634 15640
intro 15641
mp 8163 15642 6309
mp 8867 6309 15643
intro 15644
gen 15645
mp 8165 6309 15646
intro 15647
dne 15648
mp 8732 6309 15649
intro 15650
gen 15651
mp 8168 6309 15652
intro 15653
dne 15654
mp 8612 6309 15655
intro 15656
gen 15657
mp 8171 6309 15658
intro 15659
dne 15660
mp 8492 6309 15661
intro 15662
gen 15663
mp 8174 6309 15664
intro 15665
dne 15666
mp 8372 6309 15667
intro 15668
gen 15669
mp 8177 8252 15670
intro 15671
dne 15672
intro 15673
mp 6425 6309 6309
intro 15675
intro 15676
mp 6427 6309 15677
intro 15678
dne 15679
mp 6425 15674 15680
intro 15681
mp 6424 6309 6309
intro 15683
intro 15684
mp 6427 6309 15685
intro 15686
dne 15687
mp 6424 15682 15688
intro 15689
mp 6428 6309 6309
intro 15691
intro 15692
mp 6430 6309 15693
intro 15694
dne 15695
mp 6428 15690 15696
intro 15697
mp 6423 6309 6309
intro 15699
intro 15700
mp 6430 6309 15701
intro 15702
dne 15703
mp 6423 15698 15704
intro 15705
mp 6431 6309 6309
intro 15707
intro 15708
mp 6433 6309 15709
intro 15710
dne 15711
mp 6431 15706 15712
intro 15713
mp 6412 6309 6309
intro 15715
intro 15716
mp 6433 6309 15717
intro 15718
dne 15719
mp 6412 15714 15720
intro 15721
mp 6434 6309 6309
intro 15723
intro 15724
mp 6436 6309 15725
intro 15726
dne 15727
mp 6434 15722 15728
intro 15729
mp 6370 6309 6309
intro 15731
intro 15732
mp 6436 6309 15733
intro 15734
dne 15735
mp 6370 15730 15736
intro 15737
mp 6437 15738 6309
mp 8091 6309 15739
intro 15740
gen 15741
mp 6439 6309 15742
intro 15743
dne 15744
mp 7998 6309 15745
intro 15746
gen 15747
mp 6442 6309 15748
intro 15749
dne 15750
mp 7905 6309 15751
intro 15752
gen 15753
mp 6445 6309 15754
intro 15755
dne 15756
mp 7840 6309 15757
intro 15758
gen 15759
mp 6448 6309 15760
intro 15761
dne 15762
mp 7799 6309 15763
intro 15764
gen 15765
mp 6451 7796 15766
intro 15767
dne 15768
intro 15769
mp 7639 6309 6309
intro 15771
intro 15772
mp 7642 7777 15773
intro 15774
dne 15775
mp 6368 15776 6309
mp 6468 15770 15777
intro 15778
mp 6362 6309 6309
intro 15780
intro 15781
mp 6364 6309 15782
intro 15783
dne 15784
mp 6362 15779 15785
intro 15786
mp 6358 6309 6309
intro 15788
intro 15789
mp 6364 6309 15790
intro 15791
dne 15792
mp 6358 15787 15793
intro 15794
mp 6365 6309 6309
intro 15796
intro 15797
mp 6367 6309 15798
intro 15799
dne 15800
mp 6365 15795 15801
intro 15802
mp 6353 6309 6309
intro 15804
intro 15805
mp 6367 6309 15806
intro 15807
dne 15808
mp 6353 15803 15809
intro 15810
mp 6368 15811 6309
mp 2463 6309 15812
intro 15813
mp 6454 7789 15814
intro 15815
dne 15816
intro 15817
= 4352 4806
imp 15819 89
all 15820
imp 15821 89
+ 4811 1038
= 1169 15823
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
imp 15822 15828
imp 15829 89
imp 4295 4823
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 15830 15839
imp 15840 89
imp 15841 89
imp 4804 15842
imp 15843 89
imp 15844 89
imp 4722 15845
imp 15846 89
imp 15847 89
imp 4706 15848
imp 15849 89
= 1169 872
imp 15851 5068
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
= 13481 5078
imp 15860 89
all 15861
imp 15862 89
+ 5083 1033
= 874 15864
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 15863 15869
imp 15870 89
= 4707 5175
imp 15872 89
all 15873
imp 15874 89
+ 5180 1045
= 874 15876
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 15875 15881
imp 15882 89
imp 4654 5192
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 15883 15892
imp 15893 89
imp 15894 89
imp 5173 15895
imp 15896 89
imp 15897 89
imp 15871 15898
imp 15899 89
imp 15900 89
imp 15859 15901
imp 15902 89
s 1088
* 15904 1479
s 15905
= 1390 15906
imp 15907 89
all 15908
imp 15909 89
* 1 15906
+ 15911 1154
= 2146 15912
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
imp 15910 15917
imp 15918 89
imp 15919 6636
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
= 7660 6541
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 7664 15935
imp 15936 89
imp 15937 89
imp 7659 15938
imp 15939 89
* 1497 142
= 15941 6793
* 1136 915
s 15943
= 1390 15944
imp 15945 89
all 15946
imp 15947 89
* 1 15944
+ 15949 1154
= 2572 15950
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 15948 15955
imp 15956 89
* 12740 5
s 15958
= 1496 15959
imp 15960 89
all 15961
imp 15962 89
* 1 15959
+ 15964 1494
= 17 15965
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 15963 15970
imp 15971 89
imp 15972 89
imp 15957 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
imp 15957 1540
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
= 870 246
imp 15996 1554
imp 15997 89
imp 15998 89
imp 15995 15999
imp 16000 89
imp 16001 89
imp 15984 16002
imp 16003 89
imp 16004 89
imp 15942 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 15940 16022
imp 15940 89
imp 16024 6647
imp 16025 89
imp 16023 16026
imp 16027 89
imp 15930 16028
imp 6547 16029
imp 7489 16030
imp 15903 16031
imp 1627 16032
= 874 872
imp 16034 5438
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
+ 1170 1
s 13643
= 16043 16044
imp 16045 89
all 16046
imp 16047 89
* 1 16044
+ 16049 1169
= 1135 16050
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
imp 16048 16055
imp 16056 89
* 333 2146
s 16058
= 184 16059
imp 16060 89
all 16061
imp 16062 89
* 1 16059
+ 16064 17
= 1137 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 16063 16070
imp 16071 89
* 1055 2146
s 16073
= 7 16074
imp 16075 89
all 16076
imp 16077 89
* 1 16074
+ 16079 5
= 1137 16080
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 16078 16085
imp 16086 89
imp 16087 5513
imp 16072 16088
imp 5457 16089
all 16090
all 16091
all 16092
* 2877 874
s 16094
= 13481 16095
imp 16096 89
all 16097
imp 16098 89
* 1 16095
+ 16100 1033
= 1135 16101
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 16099 16106
imp 16107 89
imp 15851 5538
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
imp 16108 16117
imp 16118 89
imp 16119 89
imp 16093 16120
imp 16121 89
imp 16122 89
imp 16057 16123
imp 16124 89
imp 16125 89
imp 16042 16126
imp 16127 89
= 3231 1479
imp 16129 89
all 16130
imp 16131 89
s 1497
* 16133 2146
s 16134
= 1390 16135
imp 16136 89
all 16137
imp 16138 89
* 1 16135
+ 16140 1154
= 1137 16141
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 16139 16146
imp 16147 89
imp 16148 6810
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
all 16157
imp 16158 89
= 7715 6718
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 7719 16164
imp 16165 89
imp 16166 89
imp 7714 16167
imp 16168 89
* 1472 142
= 16170 6970
* 2877 2572
s 16172
= 1390 16173
imp 16174 89
all 16175
imp 16176 89
* 1 16173
+ 16178 1154
= 3179 16179
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
imp 16177 16184
imp 16185 89
* 12702 5
s 16187
= 1496 16188
imp 16189 89
all 16190
imp 16191 89
* 1 16188
+ 16193 1494
= 17 16194
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
imp 16192 16199
imp 16200 89
imp 16201 89
imp 16186 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
imp 16186 1540
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16224 1557
imp 16225 89
imp 16226 89
imp 16213 16227
imp 16228 89
imp 16229 89
imp 16171 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 16169 16247
imp 16169 89
imp 16249 6821
imp 16250 89
imp 16248 16251
imp 16252 89
imp 16159 16253
imp 6724 16254
imp 16132 16255
imp 16128 16256
imp 1627 16257
all 16258
= 1135 872
imp 16260 5769
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
+ 875 1
s 13610
= 16269 16270
imp 16271 89
all 16272
imp 16273 89
* 1 16270
+ 16275 874
= 1479 16276
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
imp 16274 16281
imp 16282 89
* 333 1137
s 16284
= 184 16285
imp 16286 89
all 16287
imp 16288 89
* 1 16285
+ 16290 17
= 1076 16291
imp 16292 89
all 16293
imp 16294 89
imp 16295 89
imp 16289 16296
imp 16297 89
* 1055 1137
s 16299
= 7 16300
imp 16301 89
all 16302
imp 16303 89
* 1 16300
+ 16305 5
= 1076 16306
imp 16307 89
all 16308
imp 16309 89
imp 16310 89
imp 16304 16311
imp 16312 89
imp 16313 5823
imp 16298 16314
imp 5781 16315
all 16316
all 16317
all 16318
* 3481 1135
s 16320
= 16043 16321
imp 16322 89
all 16323
imp 16324 89
* 1 16321
+ 16326 1169
= 1479 16327
imp 16328 89
all 16329
imp 16330 89
imp 16331 89
imp 16325 16332
imp 16333 89
imp 16034 5848
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
imp 16334 16343
imp 16344 89
imp 16345 89
imp 16319 16346
imp 16347 89
imp 16348 89
imp 16283 16349
imp 16350 89
imp 16351 89
imp 16268 16352
imp 16353 89
= 3814 2146
imp 16355 89
all 16356
imp 16357 89
= 636 4030
imp 16359 89
all 16360
imp 16361 89
s 1472
* 16363 1137
s 16364
= 1390 16365
imp 16366 89
all 16367
imp 16368 89
* 1 16365
+ 16370 1154
= 1076 16371
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
imp 16369 16376
imp 16377 89
imp 16378 1428
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
all 16387
imp 16388 89
= 1100 1137
imp 16390 89
all 16391
imp 16392 89
= 1100 127
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16393 16398
imp 16399 89
imp 16400 89
imp 1099 16401
imp 16402 89
* 1170 142
= 16404 870
* 3481 3179
s 16406
= 1390 16407
imp 16408 89
all 16409
imp 16410 89
* 1 16407
+ 16412 1154
= 3762 16413
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
imp 16411 16418
imp 16419 89
imp 16420 1513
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
imp 16420 1540
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
all 16440
imp 16441 89
imp 16442 1557
imp 16443 89
imp 16444 89
imp 16431 16445
imp 16446 89
imp 16447 89
imp 16405 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 16403 16465
imp 16403 89
imp 6940 1428
imp 16468 89
imp 16469 89
all 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
imp 16467 16478
imp 16479 89
imp 16466 16480
imp 16481 89
imp 16389 16482
imp 16362 16483
imp 16358 16484
imp 16354 16485
imp 1627 16486
all 16487
all 16488
* 772 142
= 1479 872
imp 16491 6016
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
s 13620
= 13529 16500
imp 16501 89
all 16502
imp 16503 89
* 1 16500
+ 16505 1135
= 2146 16506
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 16504 16511
imp 16512 89
= 636 915
imp 16514 89
all 16515
imp 16516 89
* 333 1076
s 16518
= 184 16519
imp 16520 89
all 16521
imp 16522 89
* 1 16519
+ 16524 17
= 2674 16525
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 16523 16530
imp 16531 89
* 1055 1076
s 16533
= 7 16534
imp 16535 89
all 16536
imp 16537 89
* 1 16534
+ 16539 5
= 2674 16540
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
imp 16538 16545
imp 16546 89
imp 16547 6066
imp 16532 16548
imp 16517 16549
all 16550
all 16551
all 16552
* 4030 1479
s 16554
= 16269 16555
imp 16556 89
all 16557
imp 16558 89
* 1 16555
+ 16560 874
= 2146 16561
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 16559 16566
imp 16567 89
imp 16260 6076
imp 16569 89
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
imp 16568 16577
imp 16578 89
imp 16579 89
imp 16553 16580
imp 16581 89
imp 16582 89
imp 16513 16583
imp 16584 89
imp 16585 89
imp 16499 16586
imp 16587 89
= 615 1137
imp 16589 89
all 16590
imp 16591 89
= 636 1077
imp 16593 89
all 16594
imp 16595 89
* 1392 1076
s 16597
= 1390 16598
imp 16599 89
all 16600
imp 16601 89
* 1 16598
+ 16603 1154
= 2674 16604
imp 16605 89
all 16606
imp 16607 89
imp 16608 89
imp 16602 16609
imp 16610 89
imp 16611 1428
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
= 624 1076
imp 16623 89
all 16624
imp 16625 89
imp 16626 1463
imp 16627 89
imp 16628 89
imp 1454 16629
imp 16630 89
* 1472 3762
s 16632
= 1390 16633
imp 16634 89
all 16635
imp 16636 89
* 1 16633
+ 16638 1154
= 4300 16639
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
imp 16637 16644
imp 16645 89
imp 16646 1513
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
imp 16646 1540
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
imp 16668 1557
imp 16669 89
imp 16670 89
imp 16657 16671
imp 16672 89
imp 16673 89
imp 1471 16674
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 16631 16691
imp 16631 89
* 1391 1076
s 16694
= 1390 16695
imp 16696 89
all 16697
imp 16698 89
* 1 16695
+ 16700 1154
= 2674 16701
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
imp 16699 16706
imp 16707 89
imp 16708 1428
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
imp 16693 16719
imp 16720 89
imp 16692 16721
imp 16722 89
imp 16622 16723
imp 16596 16724
imp 16592 16725
imp 16588 16726
imp 1627 16727
all 16728
all 16729
all 16730
= 2146 872
imp 4761 6233
all 16733
all 16734
imp 16735 89
imp 16732 16736
imp 16737 89
imp 16738 89
all 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
s 13675
= 10259 16745
imp 16746 89
all 16747
imp 16748 89
* 1 16745
+ 16750 1479
= 1137 16751
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
imp 16749 16756
imp 16757 89
= 636 2572
imp 16759 89
all 16760
imp 16761 89
* 333 2674
s 16763
= 184 16764
imp 16765 89
all 16766
imp 16767 89
* 1 16764
+ 16769 17
= 915 16770
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 16768 16775
imp 16776 89
* 1055 2674
s 16778
= 7 16779
imp 16780 89
all 16781
imp 16782 89
* 1 16779
+ 16784 5
= 915 16785
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 16783 16790
imp 16791 89
= 1100 5726
imp 16793 89
all 16794
imp 16795 89
imp 16796 1109
imp 16797 89
imp 16798 89
imp 1099 16799
imp 16800 89
imp 16801 1255
imp 16801 89
imp 16803 1306
imp 16804 89
imp 16802 16805
imp 16806 89
imp 894 16807
imp 10269 16808
all 16809
all 16810
imp 16811 89
imp 1075 16812
imp 16813 89
imp 16814 89
imp 1074 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
imp 16792 16829
imp 16777 16830
imp 16762 16831
all 16832
all 16833
all 16834
* 1077 2146
s 16836
= 1339 16837
imp 16838 89
all 16839
imp 16840 89
* 1 16837
+ 16842 480
= 1137 16843
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
imp 16841 16848
imp 16849 89
imp 4761 1356
all 16851
all 16852
imp 16853 89
imp 1355 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 16850 16863
imp 16864 89
imp 16865 89
imp 16835 16866
imp 16867 89
imp 16868 89
imp 16758 16869
imp 16870 89
imp 16871 89
imp 16744 16872
imp 16873 89
= 615 1076
imp 16875 89
all 16876
imp 16877 89
= 636 2675
imp 16879 89
all 16880
imp 16881 89
* 1392 2674
s 16883
= 1390 16884
imp 16885 89
all 16886
imp 16887 89
* 1 16884
+ 16889 1154
= 915 16890
imp 16891 89
all 16892
imp 16893 89
imp 16894 89
imp 16888 16895
imp 16896 89
imp 16897 1428
imp 16898 89
imp 16899 89
all 16900
imp 16901 89
imp 16902 89
all 16903
imp 16904 89
imp 16905 89
all 16906
imp 16907 89
= 624 2674
imp 16909 89
all 16910
imp 16911 89
imp 16912 1463
imp 16913 89
imp 16914 89
imp 1454 16915
imp 16916 89
* 1472 4300
s 16918
= 1390 16919
imp 16920 89
all 16921
imp 16922 89
* 1 16919
+ 16924 1154
= 4655 16925
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
imp 16923 16930
imp 16931 89
imp 16932 1513
imp 16933 89
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
all 16941
imp 16942 89
imp 16932 1540
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 16954 1557
imp 16955 89
imp 16956 89
imp 16943 16957
imp 16958 89
imp 16959 89
imp 1471 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
all 16975
imp 16976 89
imp 16917 16977
imp 16917 89
* 1391 2674
s 16980
= 1390 16981
imp 16982 89
all 16983
imp 16984 89
* 1 16981
+ 16986 1154
= 915 16987
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 16985 16992
imp 16993 89
imp 16994 1428
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
imp 16979 17005
imp 17006 89
imp 16978 17007
imp 17008 89
imp 16908 17009
imp 16882 17010
imp 16878 17011
imp 16874 17012
imp 1627 17013
all 17014
all 17015
all 17016
all 17017
imp 14713 955
imp 17019 89
imp 17020 89
imp 909 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
all 17027
imp 17028 89
imp 17029 995
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
imp 894 17037
imp 5130 17038
all 17039
all 17040
imp 17041 89
imp 873 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
* 51 1137
s 17051
= 1017 17052
imp 17053 89
all 17054
imp 17055 89
* 1 17052
+ 17057 772
= 1076 17058
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
imp 17056 17063
imp 17064 89
= 636 3179
imp 17066 89
all 17067
imp 17068 89
* 333 915
s 17070
= 184 17071
imp 17072 89
all 17073
imp 17074 89
* 1 17071
+ 17076 17
= 2572 17077
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
imp 17075 17082
imp 17083 89
* 1055 915
s 17085
= 7 17086
imp 17087 89
all 17088
imp 17089 89
* 1 17086
+ 17091 5
= 2572 17092
imp 17093 89
all 17094
imp 17095 89
imp 17096 89
imp 17090 17097
imp 17098 89
= 1100 5973
imp 17100 89
all 17101
imp 17102 89
imp 17103 1109
imp 17104 89
imp 17105 89
imp 1099 17106
imp 17107 89
imp 17108 1255
imp 17108 89
imp 17110 1306
imp 17111 89
imp 17109 17112
imp 17113 89
imp 894 17114
imp 10467 17115
all 17116
all 17117
imp 17118 89
imp 1075 17119
imp 17120 89
imp 17121 89
imp 1074 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 17099 17136
imp 17084 17137
imp 17069 17138
all 17139
all 17140
all 17141
* 2675 1137
s 17143
= 1339 17144
imp 17145 89
all 17146
imp 17147 89
* 1 17144
+ 17149 480
= 1076 17150
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
imp 17148 17155
imp 17156 89
imp 5130 1356
all 17158
all 17159
imp 17160 89
imp 1355 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
imp 17157 17170
imp 17171 89
imp 17172 89
imp 17142 17173
imp 17174 89
imp 17175 89
imp 17065 17176
imp 17177 89
imp 17178 89
imp 17050 17179
imp 17180 89
= 615 2674
imp 17182 89
all 17183
imp 17184 89
= 636 1115
imp 17186 89
all 17187
imp 17188 89
* 1392 915
s 17190
= 1390 17191
imp 17192 89
all 17193
imp 17194 89
* 1 17191
+ 17196 1154
= 2572 17197
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
imp 17195 17202
imp 17203 89
imp 17204 1428
imp 17205 89
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
= 624 915
imp 17216 89
all 17217
imp 17218 89
imp 17219 1463
imp 17220 89
imp 17221 89
imp 1454 17222
imp 17223 89
* 1472 4655
s 17225
= 1390 17226
imp 17227 89
all 17228
imp 17229 89
* 1 17226
+ 17231 1154
= 5025 17232
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
imp 17230 17237
imp 17238 89
imp 17239 1513
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 17239 1540
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 17258 89
all 17259
imp 17260 89
imp 17261 1557
imp 17262 89
imp 17263 89
imp 17250 17264
imp 17265 89
imp 17266 89
imp 1471 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
imp 17224 17284
imp 17224 89
* 1391 915
s 17287
= 1390 17288
imp 17289 89
all 17290
imp 17291 89
* 1 17288
+ 17293 1154
= 2572 17294
imp 17295 89
all 17296
imp 17297 89
imp 17298 89
imp 17292 17299
imp 17300 89
imp 17301 1428
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 17286 17312
imp 17313 89
imp 17285 17314
imp 17315 89
imp 17215 17316
imp 17189 17317
imp 17185 17318
imp 17181 17319
imp 1627 17320
all 17321
all 17322
all 17323
all 17324
all 17325
* 5 11244
s 17327
+ 17328 1
= 17329 921
imp 17330 89
all 17331
imp 17332 89
+ 926 17327
= 142 17334
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
imp 17333 17339
imp 17340 89
imp 894 17341
imp 914 17342
all 17343
all 17344
imp 17345 955
imp 17346 89
imp 17347 89
imp 909 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 17356 995
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 894 17364
imp 5476 17365
all 17366
all 17367
imp 17368 89
imp 873 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
= 2674 1025
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
imp 1023 17382
imp 17383 89
= 636 3762
imp 17385 89
all 17386
imp 17387 89
= 3179 1047
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
imp 1044 17393
imp 17394 89
= 3179 1063
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
imp 1061 17400
imp 17401 89
= 1100 6194
imp 17403 89
all 17404
imp 17405 89
imp 17406 1109
imp 17407 89
imp 17408 89
imp 1099 17409
imp 17410 89
imp 17411 1255
imp 17411 89
imp 17413 1306
imp 17414 89
imp 17412 17415
imp 17416 89
imp 894 17417
imp 10736 17418
all 17419
all 17420
imp 17421 89
imp 1075 17422
imp 17423 89
imp 17424 89
imp 1074 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 17402 17439
imp 17395 17440
imp 17388 17441
all 17442
all 17443
all 17444
* 1115 870
s 17446
= 1339 17447
imp 17448 89
all 17449
imp 17450 89
* 1 17447
+ 17452 480
= 2674 17453
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
imp 17451 17458
imp 17459 89
imp 5476 1356
all 17461
all 17462
imp 17463 89
imp 1355 17464
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
imp 17460 17473
imp 17474 89
imp 17475 89
imp 17445 17476
imp 17477 89
imp 17478 89
imp 17384 17479
imp 17480 89
imp 17481 89
imp 17377 17482
imp 17483 89
= 615 915
imp 17485 89
all 17486
imp 17487 89
= 636 3864
imp 17489 89
all 17490
imp 17491 89
= 3179 1400
imp 17493 89
all 17494
imp 17495 89
imp 17496 89
imp 1398 17497
imp 17498 89
imp 17499 1428
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
= 624 2572
imp 17511 89
all 17512
imp 17513 89
imp 17514 1463
imp 17515 89
imp 17516 89
imp 1454 17517
imp 17518 89
= 5395 1481
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
imp 1478 17524
imp 17525 89
imp 17526 1513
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
imp 17526 1540
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
imp 17548 1557
imp 17549 89
imp 17550 89
imp 17537 17551
imp 17552 89
imp 17553 89
imp 1471 17554
imp 17555 89
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
imp 17519 17571
imp 17519 89
= 3179 1590
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
imp 1588 17578
imp 17579 89
imp 17580 1428
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 17573 17591
imp 17592 89
imp 17572 17593
imp 17594 89
imp 17510 17595
imp 17492 17596
imp 17488 17597
imp 17484 17598
imp 1627 17599
all 17600
all 17601
all 17602
all 17603
all 17604
all 17605
* 5 10372
s 17607
+ 17608 1
= 17609 921
imp 17610 89
all 17611
imp 17612 89
+ 926 17607
= 142 17614
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
imp 17613 17619
imp 17620 89
imp 894 17621
imp 914 17622
all 17623
all 17624
imp 17625 955
imp 17626 89
imp 17627 89
imp 909 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 17636 995
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
all 17642
imp 17643 89
imp 894 17644
imp 5786 17645
all 17646
all 17647
imp 17648 89
imp 873 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
= 636 4300
imp 17658 89
all 17659
imp 17660 89
= 1100 10999
imp 17662 89
all 17663
imp 17664 89
imp 17665 1109
imp 17666 89
imp 17667 89
imp 1099 17668
imp 17669 89
imp 17670 1255
imp 17670 89
imp 17672 1306
imp 17673 89
imp 17671 17674
imp 17675 89
imp 894 17676
imp 11004 17677
all 17678
all 17679
imp 17680 89
imp 1075 17681
imp 17682 89
imp 17683 89
imp 1074 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
imp 1070 17698
imp 1054 17699
imp 17661 17700
all 17701
all 17702
all 17703
* 3864 870
s 17705
= 1339 17706
imp 17707 89
all 17708
imp 17709 89
* 1 17706
+ 17711 480
= 910 17712
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
imp 17710 17717
imp 17718 89
imp 5786 1356
all 17720
all 17721
imp 17722 89
imp 1355 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
imp 17719 17732
imp 17733 89
imp 17734 89
imp 17704 17735
imp 17736 89
imp 17737 89
imp 1032 17738
imp 17739 89
imp 17740 89
imp 17657 17741
imp 17742 89
= 615 2572
imp 17744 89
all 17745
imp 17746 89
= 636 4402
imp 17748 89
all 17749
imp 17750 89
= 624 3179
imp 17752 89
all 17753
imp 17754 89
imp 17755 1463
imp 17756 89
imp 17757 89
imp 1454 17758
imp 17759 89
imp 17760 1580
imp 17760 89
imp 17762 1608
imp 17763 89
imp 17761 17764
imp 17765 89
imp 1439 17766
imp 17751 17767
imp 17747 17768
imp 17743 17769
imp 1627 17770
all 17771
all 17772
all 17773
all 17774
all 17775
all 17776
all 17777
* 5 10570
s 17779
+ 17780 1
= 17781 921
imp 17782 89
all 17783
imp 17784 89
+ 926 17779
= 142 17786
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
imp 17785 17791
imp 17792 89
imp 894 17793
imp 914 17794
all 17795
all 17796
imp 17797 955
imp 17798 89
imp 17799 89
imp 909 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
imp 17808 995
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 894 17816
imp 6029 17817
all 17818
all 17819
imp 17820 89
imp 873 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
all 17827
imp 17828 89
= 1100 11244
imp 17830 89
all 17831
imp 17832 89
imp 17833 1109
imp 17834 89
imp 17835 89
imp 1099 17836
imp 17837 89
imp 17838 1255
imp 17838 89
imp 17840 1306
imp 17841 89
imp 17839 17842
imp 17843 89
imp 894 17844
imp 11249 17845
all 17846
all 17847
imp 17848 89
imp 1075 17849
imp 17850 89
imp 17851 89
imp 1074 17852
imp 17853 89
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
all 17858
imp 17859 89
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
all 17864
imp 17865 89
imp 1070 17866
imp 1054 17867
imp 1037 17868
all 17869
all 17870
all 17871
imp 6029 1356
all 17873
all 17874
imp 17875 89
imp 1355 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
imp 1354 17885
imp 17886 89
imp 17887 89
imp 17872 17888
imp 17889 89
imp 17890 89
imp 1032 17891
imp 17892 89
imp 17893 89
imp 17829 17894
imp 17895 89
= 636 4757
imp 17897 89
all 17898
imp 17899 89
= 624 3762
imp 17901 89
all 17902
imp 17903 89
imp 17904 1463
imp 17905 89
imp 17906 89
imp 1454 17907
imp 17908 89
imp 17909 1580
imp 17909 89
imp 17911 1608
imp 17912 89
imp 17910 17913
imp 17914 89
imp 1439 17915
imp 17900 17916
imp 1384 17917
imp 17896 17918
imp 1627 17919
all 17920
all 17921
all 17922
all 17923
all 17924
all 17925
all 17926
all 17927
imp 879 10309
all 17929
all 17930
imp 17931 89
imp 873 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 17940 1378
imp 17941 89
imp 17942 1615
imp 1627 17943
all 17944
all 17945
all 17946
all 17947
all 17948
all 17949
all 17950
all 17951
all 17952
spec 1638 1135 6309
spec 17953 874 17954
spec 17928 1169 17955
spec 17778 1033 17956
spec 17606 1045 17957
spec 17326 1038 17958
spec 17018 1082 17959
spec 16731 480 17960
spec 16489 16490 17961
spec 16259 5 17962
spec 16033 1 17963
mp 1627 17964 6309
mp 15850 17965 6309
mp 7485 17966 7522
mp 2236 17967 6309
mp 2530 17968 6309
mp 6528 15818 17969
intro 17970
= 1339 1136
imp 17972 89
all 17973
imp 17974 89
= 13282 6589
imp 17976 89
all 17977
imp 17978 89
+ 6594 13280
= 17 17980
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
imp 17979 17985
imp 17986 89
imp 17987 89
imp 15919 17988
imp 17989 89
imp 17990 89
all 17991
imp 17992 89
imp 17993 89
all 17994
imp 17995 89
imp 17996 89
all 17997
imp 17998 89
= 15941 1038
= 1496 13442
imp 18001 89
all 18002
imp 18003 89
+ 13447 1494
= 17 18005
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
imp 18004 18010
imp 18011 89
imp 18012 89
imp 15957 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
= 1082 246
imp 18025 1554
imp 18026 89
imp 18027 89
imp 15995 18028
imp 18029 89
imp 18030 89
imp 18024 18031
imp 18032 89
imp 18033 89
imp 18000 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
imp 7674 18051
imp 7674 89
imp 6579 17988
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
imp 18053 18064
imp 18065 89
imp 18052 18066
imp 18067 89
imp 17999 18068
imp 3480 18069
imp 7489 18070
imp 15903 18071
imp 1627 18072
= 2624 3481
imp 18074 89
all 18075
imp 18076 89
= 1415 6767
imp 18078 89
all 18079
imp 18080 89
+ 6772 1413
= 17 18082
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
imp 18081 18087
imp 18088 89
imp 18089 89
imp 16148 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
= 7715 870
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 7719 18106
imp 18107 89
imp 18108 89
imp 7714 18109
imp 18110 89
= 16170 1045
= 1496 13487
imp 18113 89
all 18114
imp 18115 89
+ 13492 1494
= 17 18117
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 18116 18122
imp 18123 89
imp 18124 89
imp 16186 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 18136 16227
imp 18137 89
imp 18138 89
imp 18112 18139
imp 18140 89
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
all 18154
imp 18155 89
imp 18111 18156
imp 18111 89
imp 6758 18090
imp 18159 89
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
all 18167
imp 18168 89
imp 18158 18169
imp 18170 89
imp 18157 18171
imp 18172 89
imp 18101 18173
imp 18077 18174
imp 16132 18175
imp 16128 18176
imp 1627 18177
all 18178
spec 16489 142 17961
spec 18179 127 18180
spec 18073 17 18181
mp 1627 18182 6309
mp 15850 18183 6309
mp 7485 18184 7522
= 1339 2231
imp 18186 89
all 18187
imp 18188 89
= 1017 6542
imp 18190 89
all 18191
imp 18192 89
= 6543 5
imp 18194 89
all 18195
imp 18196 89
= 1017 5
imp 18198 89
all 18199
imp 18200 89
imp 18197 18201
imp 18193 18202
= 2624 17
imp 18204 89
all 18205
imp 18206 89
imp 123 7497
imp 18207 18208
all 18209
s 16490
spec 140 614 6309
spec 18210 18211 18212
spec 18203 875 18213
+ 480 1
= 18215 2230
imp 18216 89
all 18217
imp 18218 89
= 7565 5
imp 18220 89
all 18221
imp 18222 89
= 1017 6
imp 18224 89
all 18225
imp 18226 89
imp 18223 18227
spec 190 142 6309
spec 18228 16490 18229
+ 13175 1
= 18231 2230
imp 18232 89
all 18233
imp 18234 89
= 18215 13175
imp 18236 89
all 18237
imp 18238 89
= 7565 13178
imp 18240 89
all 18241
imp 18242 89
+ 13178 1
= 18244 5
imp 18245 89
all 18246
imp 18247 89
imp 18248 18223
imp 18243 18249
= 1190 17
imp 18251 89
all 18252
imp 18253 89
= 1190 5
imp 18255 89
all 18256
imp 18257 89
imp 123 18258
imp 18254 18259
all 18260
* 51 142
spec 140 142 6309
spec 18261 18262 18263
spec 18250 16490 18264
= 142 18262
= 480 1
imp 18267 18223
spec 125 142 6309
spec 18268 18262 18269
= 1 13175
spec 56 142 6309
refl 18262
law 18273
subst 18271 18262 142 18272 18274
mp 18266 18270 18275
mp 18239 18265 18276
+ 2230 1
= 18278 2230
imp 18279 89
all 18280
imp 18281 89
= 18244 6541
imp 18283 89
all 18284
imp 18285 89
+ 6541 1
= 18287 5
imp 18288 89
all 18289
imp 18290 89
imp 18291 18248
imp 18286 18292
+ 1018 1
= 18294 17
imp 18295 89
all 18296
imp 18297 89
= 18294 5
imp 18299 89
all 18300
imp 18301 89
imp 123 18302
imp 18298 18303
all 18304
spec 140 18262 6309
spec 18305 16490 18306
spec 18293 16490 18307
= 18215 480
imp 18309 89
all 18310
imp 18311 89
= 18244 2831
imp 18313 89
all 18314
imp 18315 89
imp 18223 18316
imp 6896 18317
= 13706 3452
imp 18319 89
all 18320
imp 18321 89
imp 123 18322
imp 7050 18323
all 18324
spec 13721 772 13722
spec 18325 142 18326
spec 18318 142 18327
spec 12647 772 12652
mp 12645 18329 12654
mp 3954 6309 6309
intro 18331
intro 18332
mp 3964 6309 18333
intro 18334
dne 18335
mp 3954 18330 18336
mp 6717 18328 18337
spec 107 142 6309
mp 18312 18338 18339
mp 18235 18308 18340
= 16490 16490
= 2230 1
imp 18343 18291
spec 125 16490 6309
spec 18344 16490 18345
refl 16490
law 18347
mp 18342 18346 18348
mp 18282 18341 18349
mp 18235 18277 18350
mp 18219 18230 18351
mp 18189 18214 18352
mp 2236 18353 6309
mp 17975 18185 18354
mp 2519 18355 6309
mp 6458 17971 18356
intro 18357
intro 18358
intro 18359
intro 18360
intro 18361
intro 18362
intro 18363
intro 18364
gen 18365
gen 18366
gen 18367
gen 18368
gen 18369
intro 18370
intro 18371
intro 18372
intro 18373
intro 18374
intro 18375
intro 18376
intro 18377
intro 18378
intro 18379
intro 18380
intro 18381
gen 18382
gen 18383
gen 18384
gen 18385
gen 18386
gen 18387
gen 18388
gen 18389
gen 18390
gen 18391
gen 18392
mp 2566 6338 18393
intro 18394
+ 1082 1
= 18396 51
imp 18397 89
all 18398
imp 18399 89
imp 18400 370
* 5 874
s 18402
+ 18403 1
= 18404 921
imp 18405 89
all 18406
imp 18407 89
+ 926 18402
= 142 18409
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
imp 18408 18414
imp 18415 89
imp 894 18416
imp 914 18417
all 18418
all 18419
imp 18420 1864
imp 18421 89
imp 18422 89
imp 909 18423
imp 18424 89
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
all 18429
imp 18430 89
imp 18431 6667
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
= 260 1082
imp 18437 89
all 18438
imp 18439 89
= 2890 5
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
imp 6673 18445
imp 18440 18446
imp 18447 89
imp 18436 18448
imp 18449 89
imp 18450 89
imp 7841 18451
imp 18452 89
imp 18453 89
imp 18401 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
imp 18400 394
imp 1914 18417
all 18461
all 18462
imp 18463 1933
imp 18464 89
imp 18465 89
imp 909 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 18471 89
all 18472
imp 18473 89
imp 18474 1974
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 1980 18445
imp 18440 18480
imp 18481 89
imp 18479 18482
imp 18483 89
imp 18484 89
imp 2437 18485
imp 18486 89
imp 18487 89
imp 18460 18488
imp 18489 89
imp 18490 89
all 18491
imp 18492 89
imp 18493 119
imp 18459 18494
all 18495
all 18496
imp 18431 1877
imp 18498 89
imp 18499 89
all 18500
imp 18501 89
imp 1887 18445
imp 18440 18503
imp 18504 89
imp 18502 18505
imp 18506 89
imp 18507 89
imp 1832 18508
imp 18509 89
imp 18510 89
imp 18401 18511
imp 18512 89
imp 18513 89
all 18514
imp 18515 89
imp 18474 1997
imp 18517 89
imp 18518 89
all 18519
imp 18520 89
imp 2003 18445
imp 18440 18522
imp 18523 89
imp 18521 18524
imp 18525 89
imp 18526 89
imp 1995 18527
imp 18528 89
imp 18529 89
imp 18460 18530
imp 18531 89
imp 18532 89
all 18533
imp 18534 89
imp 18535 119
imp 18516 18536
all 18537
all 18538
imp 18431 10099
imp 18540 89
imp 18541 89
all 18542
imp 18543 89
imp 10105 18445
imp 18440 18545
imp 18546 89
imp 18544 18547
imp 18548 89
imp 18549 89
imp 10097 18550
imp 18551 89
imp 18552 89
imp 18401 18553
imp 18554 89
imp 18555 89
all 18556
imp 18557 89
* 480 127
= 18559 0
imp 18560 394
= 64 16490
imp 18562 89
imp 18474 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18560 89
imp 18569 18445
imp 18440 18570
imp 18571 89
imp 18568 18572
imp 18573 89
imp 18574 89
imp 18561 18575
imp 18576 89
imp 18577 89
imp 18460 18578
imp 18579 89
imp 18580 89
all 18581
imp 18582 89
imp 18583 119
imp 18558 18584
all 18585
all 18586
imp 18539 18587
imp 18497 18588
imp 325 18589
imp 376 18590
imp 700 18591
imp 2229 18592
imp 3381 18593
= 12762 51
imp 18595 89
all 18596
imp 18597 89
imp 18598 370
* 5 1135
s 18600
+ 18601 1
= 18602 921
imp 18603 89
all 18604
imp 18605 89
+ 926 18600
= 142 18607
imp 18608 89
all 18609
imp 18610 89
imp 18611 89
imp 18606 18612
imp 18613 89
imp 894 18614
imp 914 18615
all 18616
all 18617
imp 18618 1864
imp 18619 89
imp 18620 89
imp 909 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
imp 18629 6825
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
= 260 1038
imp 18635 89
all 18636
imp 18637 89
= 3494 5
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
imp 6831 18643
imp 18638 18644
imp 18645 89
imp 18634 18646
imp 18647 89
imp 18648 89
imp 7906 18649
imp 18650 89
imp 18651 89
imp 18599 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
imp 18598 394
imp 1914 18615
all 18659
all 18660
imp 18661 1933
imp 18662 89
imp 18663 89
imp 909 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
imp 18672 1946
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 1952 18643
imp 18638 18678
imp 18679 89
imp 18677 18680
imp 18681 89
imp 18682 89
imp 1910 18683
imp 18684 89
imp 18685 89
imp 18658 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 18691 119
imp 18657 18692
all 18693
all 18694
imp 18629 6667
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
imp 6673 18643
imp 18638 18701
imp 18702 89
imp 18700 18703
imp 18704 89
imp 18705 89
imp 7841 18706
imp 18707 89
imp 18708 89
imp 18599 18709
imp 18710 89
imp 18711 89
all 18712
imp 18713 89
imp 18672 1997
imp 18715 89
imp 18716 89
all 18717
imp 18718 89
imp 2003 18643
imp 18638 18720
imp 18721 89
imp 18719 18722
imp 18723 89
imp 18724 89
imp 1995 18725
imp 18726 89
imp 18727 89
imp 18658 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 18733 119
imp 18714 18734
all 18735
all 18736
= 2253 0
imp 18738 370
= 64 2895
imp 18740 89
imp 18629 18741
imp 18742 89
imp 18743 89
all 18744
imp 18745 89
imp 18738 89
imp 18747 18643
imp 18638 18748
imp 18749 89
imp 18746 18750
imp 18751 89
imp 18752 89
imp 18739 18753
imp 18754 89
imp 18755 89
imp 18599 18756
imp 18757 89
imp 18758 89
all 18759
imp 18760 89
imp 18672 2052
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
imp 2058 18643
imp 18638 18767
imp 18768 89
imp 18766 18769
imp 18770 89
imp 18771 89
imp 2049 18772
imp 18773 89
imp 18774 89
imp 18658 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
imp 18780 119
imp 18761 18781
all 18782
all 18783
imp 18737 18784
imp 18695 18785
imp 325 18786
imp 399 18787
imp 2229 18788
imp 6540 18789
imp 3965 18790
all 18791
= 1 910
imp 270 18793
imp 6909 18794
all 18795
imp 18796 89
imp 1886 18797
imp 18798 89
= 12775 51
imp 18800 89
all 18801
imp 18802 89
imp 18803 370
imp 2124 7002
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
= 6914 5
imp 18810 89
all 18811
imp 18812 89
imp 18813 89
imp 7008 18814
imp 1788 18815
imp 18816 89
imp 18809 18817
imp 18818 89
imp 18819 89
imp 7999 18820
imp 18821 89
imp 18822 89
imp 18804 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18803 394
imp 1914 2110
all 18830
all 18831
imp 18832 1933
imp 18833 89
imp 18834 89
imp 909 18835
imp 18836 89
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
all 18841
imp 18842 89
imp 18843 1946
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 1952 18814
imp 1788 18849
imp 18850 89
imp 18848 18851
imp 18852 89
imp 18853 89
imp 1910 18854
imp 18855 89
imp 18856 89
imp 18829 18857
imp 18858 89
imp 18859 89
all 18860
imp 18861 89
imp 18862 119
imp 18828 18863
all 18864
all 18865
imp 2124 1974
imp 18867 89
imp 18868 89
all 18869
imp 18870 89
imp 1980 18814
imp 1788 18872
imp 18873 89
imp 18871 18874
imp 18875 89
imp 18876 89
imp 1972 18877
imp 18878 89
imp 18879 89
imp 18804 18880
imp 18881 89
imp 18882 89
all 18883
imp 18884 89
imp 18843 1997
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 2003 18814
imp 1788 18891
imp 18892 89
imp 18890 18893
imp 18894 89
imp 18895 89
imp 1995 18896
imp 18897 89
imp 18898 89
imp 18829 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 18904 119
imp 18885 18905
all 18906
all 18907
imp 2124 9641
imp 18909 89
imp 18910 89
all 18911
imp 18912 89
imp 9647 18814
imp 1788 18914
imp 18915 89
imp 18913 18916
imp 18917 89
imp 18918 89
imp 9638 18919
imp 18920 89
imp 18921 89
imp 18804 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
imp 18843 2052
imp 18928 89
imp 18929 89
all 18930
imp 18931 89
imp 2058 18814
imp 1788 18933
imp 18934 89
imp 18932 18935
imp 18936 89
imp 18937 89
imp 2049 18938
imp 18939 89
imp 18940 89
imp 18829 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18946 119
imp 18927 18947
all 18948
all 18949
imp 18908 18950
imp 18866 18951
imp 325 18952
imp 399 18953
imp 376 18954
imp 6717 18955
imp 18799 18956
all 18957
all 18958
= 1 1082
imp 270 18960
imp 7063 18961
all 18962
imp 18963 89
imp 18440 18964
imp 18965 89
imp 2348 1877
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
imp 18971 2401
imp 18972 89
imp 18973 89
imp 1832 18974
imp 18975 89
imp 18976 89
imp 2333 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
imp 2393 1946
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 18987 2366
imp 18988 89
imp 18989 89
imp 1910 18990
imp 18991 89
imp 18992 89
imp 2378 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 18998 119
imp 18982 18999
all 19000
all 19001
imp 2348 1974
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
imp 19007 2445
imp 19008 89
imp 19009 89
imp 1972 19010
imp 19011 89
imp 19012 89
imp 2333 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 2393 1997
imp 19019 89
imp 19020 89
all 19021
imp 19022 89
imp 19023 2425
imp 19024 89
imp 19025 89
imp 1995 19026
imp 19027 89
imp 19028 89
imp 2378 19029
imp 19030 89
imp 19031 89
all 19032
imp 19033 89
imp 19034 119
imp 19018 19035
all 19036
all 19037
imp 2348 2027
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 2033 2363
imp 2357 19044
imp 19045 89
imp 19043 19046
imp 19047 89
imp 19048 89
imp 2024 19049
imp 19050 89
imp 19051 89
imp 2333 19052
imp 19053 89
imp 19054 89
all 19055
imp 19056 89
imp 2393 2052
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 2058 2363
imp 2357 19063
imp 19064 89
imp 19062 19065
imp 19066 89
imp 19067 89
imp 2049 19068
imp 19069 89
imp 19070 89
imp 2378 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 19076 119
imp 19057 19077
all 19078
all 19079
imp 19038 19080
imp 19002 19081
imp 325 19082
imp 399 19083
imp 376 19084
imp 700 19085
imp 18966 19086
all 19087
all 19088
all 19089
spec 2087 142 6309
spec 19090 127 19091
spec 18959 17 19092
spec 18792 5 19093
spec 18594 1 19094
intro 19095
gen 19096
gen 19097
gen 19098
gen 19099
gen 19100
mp 2094 18395 19101
intro 19102
= 1339 1088
imp 19104 89
all 19105
imp 19106 89
= 615 1497
imp 19108 89
all 19109
imp 19110 89
* 1469 1045
s 19112
= 1390 19113
imp 19114 89
all 19115
imp 19116 89
* 1 19113
+ 19118 1154
= 1033 19119
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
imp 19117 19124
imp 19125 89
= 6619 2770
imp 19127 89
all 19128
imp 19129 89
+ 2775 6617
= 17 19131
imp 19132 89
all 19133
imp 19134 89
imp 19135 89
imp 19130 19136
imp 19137 89
imp 19138 89
imp 19126 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 10723
imp 19111 19151
imp 700 19152
imp 19107 19153
imp 2357 19154
imp 2761 19155
= 1017 1497
imp 19157 89
all 19158
imp 19159 89
= 1339 1472
imp 19161 89
all 19162
imp 19163 89
* 1083 1033
s 19165
= 1390 19166
imp 19167 89
all 19168
imp 19169 89
* 1 19166
+ 19171 1154
= 1169 19172
imp 19173 89
all 19174
imp 19175 89
imp 19176 89
imp 19170 19177
imp 19178 89
imp 19179 1540
imp 19180 89
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
all 19188
imp 19189 89
imp 19190 1795
imp 19164 19191
imp 2229 19192
imp 19160 19193
imp 2985 19194
imp 3366 19195
all 19196
= 2624 1472
imp 19198 89
all 19199
imp 19200 89
= 636 1170
imp 19202 89
all 19203
imp 19204 89
* 1088 1169
s 19206
= 1390 19207
imp 19208 89
all 19209
imp 19210 89
* 1 19207
+ 19212 1154
= 874 19213
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
imp 19211 19218
imp 19219 89
imp 19220 1428
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
imp 19231 1795
imp 19205 19232
imp 376 19233
imp 19201 19234
imp 3571 19235
imp 3950 19236
all 19237
all 19238
= 615 1170
imp 19240 89
all 19241
imp 19242 89
= 636 875
imp 19244 89
all 19245
imp 19246 89
* 1391 874
s 19248
= 1390 19249
imp 19250 89
all 19251
imp 19252 89
* 1 19249
+ 19254 1154
= 1135 19255
imp 19256 89
all 19257
imp 19258 89
imp 19259 89
imp 19253 19260
imp 19261 89
imp 19262 1428
imp 19263 89
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
all 19268
imp 19269 89
imp 19270 89
all 19271
imp 19272 89
imp 19273 1795
imp 19247 19274
imp 376 19275
imp 19243 19276
imp 4108 19277
imp 4488 19278
all 19279
all 19280
all 19281
= 615 875
imp 19283 89
all 19284
imp 19285 89
= 636 1136
imp 19287 89
all 19288
imp 19289 89
* 1391 1135
s 19291
= 1390 19292
imp 19293 89
all 19294
imp 19295 89
* 1 19292
+ 19297 1154
= 1479 19298
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
imp 19296 19303
imp 19304 89
imp 19305 1428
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
imp 19316 1795
imp 19290 19317
imp 376 19318
imp 19286 19319
imp 4847 19320
imp 4843 19321
all 19322
all 19323
all 19324
all 19325
= 615 1136
imp 19327 89
all 19328
imp 19329 89
= 636 2877
imp 19331 89
all 19332
imp 19333 89
* 1391 1479
s 19335
= 1390 19336
imp 19337 89
all 19338
imp 19339 89
* 1 19336
+ 19341 1154
= 2146 19342
imp 19343 89
all 19344
imp 19345 89
imp 19346 89
imp 19340 19347
imp 19348 89
imp 19349 1428
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
imp 19360 1795
imp 19334 19361
imp 376 19362
imp 19330 19363
imp 5216 19364
imp 5212 19365
all 19366
all 19367
all 19368
all 19369
all 19370
= 615 2877
imp 19372 89
all 19373
imp 19374 89
= 636 3481
imp 19376 89
all 19377
imp 19378 89
= 1137 1590
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
imp 1588 19384
imp 19385 89
imp 19386 1428
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
all 19395
imp 19396 89
imp 19397 1795
imp 19379 19398
imp 376 19399
imp 19375 19400
imp 5562 19401
imp 5558 19402
all 19403
all 19404
all 19405
all 19406
all 19407
all 19408
= 615 3481
imp 19410 89
all 19411
imp 19412 89
imp 16362 1796
imp 376 19414
imp 19413 19415
imp 5872 19416
imp 5868 19417
all 19418
all 19419
all 19420
all 19421
all 19422
all 19423
all 19424
imp 16596 1796
imp 376 19426
imp 1792 19427
imp 6100 19428
imp 6096 19429
all 19430
all 19431
all 19432
all 19433
all 19434
all 19435
all 19436
all 19437
imp 6251 1799
imp 6247 19439
all 19440
all 19441
all 19442
all 19443
all 19444
all 19445
all 19446
all 19447
all 19448
spec 1811 1038 6309
spec 19449 1082 19450
spec 19438 910 19451
spec 19425 870 19452
spec 19409 772 19453
spec 19371 480 19454
spec 19326 142 19455
spec 19282 127 19456
spec 19239 17 19457
spec 19197 5 19458
spec 19156 1 19459
intro 19460
gen 19461
gen 19462
gen 19463
gen 19464
gen 19465
gen 19466
gen 19467
gen 19468
gen 19469
gen 19470
gen 19471
mp 1824 19103 19472
intro 19473
= 483 142
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
* 142 772
* 19480 1
= 19481 17
imp 19482 89
all 19483
imp 19484 89
= 19481 127
imp 19486 89
all 19487
= 483 5
imp 19489 89
all 19490
imp 19491 89
refl 17
law 19493
subst 371 17 514 6309 19494
* 5 142
* 480 17
= 1 19497
* 1 480
= 483 19499
spec 66 142 6309
spec 19500 5 19501
refl 514
law 19503
subst 19498 514 19496 19502 19504
= 483 163
imp 19506 89
all 19507
imp 19508 89
imp 2864 19509
= 2127 69
imp 19511 89
all 19512
imp 19513 89
imp 3475 19514
all 19515
spec 257 127 6309
spec 19516 5 19517
spec 19510 142 19518
mp 2216 19519 6309
subst 19492 19496 514 19505 19520
subst 19492 514 17 19495 19521
mp 541 6309 19522
* 480 870
* 19524 1
= 19525 127
imp 19526 89
all 19527
imp 19528 89
* 772 17
= 2194 19530
imp 19531 89
all 19532
imp 19533 89
imp 19534 4024
imp 4024 19534
imp 19536 89
imp 19535 19537
imp 3374 269
imp 3958 19539
all 19540
imp 3958 269
imp 285 19542
all 19543
* 870 127
= 59 19545
imp 19546 89
all 19547
imp 19548 89
imp 19549 268
imp 268 19549
imp 19551 89
imp 19550 19552
imp 19553 89
imp 19544 19554
imp 6909 269
imp 285 19556
all 19557
* 910 17
= 59 19559
imp 19560 89
all 19561
imp 19562 89
imp 19563 285
imp 285 19563
imp 19565 89
imp 19564 19566
imp 19567 89
imp 19558 19568
all 19569
spec 860 480 6309
spec 19570 5 19571
spec 19555 772 19572
= 1888 870
imp 19574 89
all 19575
imp 19576 89
mp 18796 6309 6309
intro 19578
intro 19579
mp 18798 6309 19580
intro 19581
dne 19582
spec 18795 1 19583
mp 3958 19584 6309
mp 270 19585 6309
subst 3958 1 870 19586 6309
mp 19577 6309 19587
intro 19588
dne 19589
intro 19590
intro 19591
gen 19592
mp 19541 19573 19593
mp 19535 6309 6309
intro 19595
intro 19596
mp 19538 19594 19597
intro 19598
dne 19599
= 2127 481
spec 19532 1 6309
= 480 208
imp 19603 89
all 19604
spec 213 142 6309
= 0 142
spec 12893 142 12894
mp 2229 19608 6309
refl 142
law 19610
subst 1741 142 0 6309 19611
mp 19607 19609 19612
intro 19613
mp 1952 19606 19614
= 2192 19530
* 2192 208
* 19530 208
= 19617 19618
* 19559 208
* 19545 208
= 19620 19621
= 19559 19545
imp 19622 19623
* 1082 127
* 19625 208
= 19626 236
= 19625 5
imp 19627 19628
all 19629
spec 244 2192 6309
spec 19630 19530 19631
spec 19624 1 19632
* 19559 1
* 19545 1
= 19634 19635
* 19559 772
= 19637 1
* 19524 5
* 19530 480
* 772 910
* 19641 17
= 19642 1
* 772 127
= 9144 1
* 772 19497
* 870 19644
= 19647 1
* 480 772
* 17 19649
* 19545 772
= 1 19651
= 19651 1
* 17 772
* 19654 480
* 127 870
* 19656 772
= 19657 1
* 17 2022
* 127 2025
= 19660 246
* 1 870
= 2194 19662
spec 66 772 6309
spec 19663 480 19664
refl 19659
law 19666
subst 19661 2022 19649 19665 19667
* 19656 1
* 127 2194
= 19669 19670
* 514 1
* 142 59
= 19672 19673
all 19674
spec 86 17 6309
spec 19675 772 19676
spec 19671 480 19677
subst 19658 19659 19650 19668 19678
= 19651 13198
spec 19663 17 19664
refl 19640
law 19682
subst 19680 19530 19654 19681 19683
subst 19653 19655 19650 19679 19684
subst 19652 19640 19650 19685 19683
* 772 786
* 127 772
* 870 19688
= 19689 1
* 870 246
= 19635 19691
* 2831 1
* 910 59
= 19693 19694
all 19695
spec 86 772 6309
spec 19696 17 19697
spec 19692 480 19698
subst 19652 19640 19687 19699 19683
subst 19690 19640 19655 19684 19700
subst 19690 19655 19659 19678 19701
subst 19690 19659 19650 19668 19702
= 19647 2194
= 2127 13198
spec 66 480 6309
spec 19705 17 19706
refl 19646
law 19708
subst 19704 19497 786 19707 19709
subst 19648 19687 19650 19703 19710
subst 19648 19650 19640 19686 19711
= 2194 19647
= 1 19644
refl 19497
law 19715
subst 19714 19497 127 6309 19716
refl 127
law 19718
subst 1752 127 19497 19717 19719
subst 19713 19497 127 19720 19709
subst 19645 19646 19640 19712 19721
subst 18267 19644 19640 19722 6309
subst 19643 142 19640 19723 6309
* 5 19524
= 1 19642
* 5 870
* 480 19727
* 17 910
* 772 19729
= 19730 1
* 5 480
* 19732 870
* 19654 1
* 17 2127
= 19734 19735
* 163 1
* 127 59
= 19737 19738
all 19739
spec 86 5 6309
spec 19740 480 19741
spec 19736 870 19742
* 481 870
* 19530 910
* 1 910
= 19745 19746
spec 19705 5 19706
refl 19744
law 19749
subst 19747 481 19732 19748 19750
= 1 19745
* 19530 1
* 772 70
= 19753 19754
* 2192 1
* 870 59
= 19756 19757
all 19758
spec 86 480 6309
spec 19759 5 19760
spec 19755 870 19761
subst 19752 19744 19728 19762 19750
subst 19731 19744 19733 19751 19763
subst 19731 19733 19725 19743 19764
* 480 2192
* 772 19559
= 19767 2127
= 1888 19746
spec 66 870 6309
spec 19769 5 19770
refl 19766
law 19772
subst 19768 2192 19727 19771 19773
* 19641 1
* 772 1888
= 19775 19776
spec 19759 870 19760
spec 19777 5 19778
subst 19643 19766 19728 19774 19779
subst 19643 19728 19725 19765 19780
refl 19639
law 19782
subst 19726 19639 19725 19781 19783
* 19727 480
* 19729 772
= 19786 1
* 5 2230
* 17 6541
= 19789 70
spec 19769 480 19770
refl 19788
law 19792
subst 19790 2230 19524 19791 19793
* 19729 1
* 17 1888
= 19795 19796
spec 19740 870 19741
spec 19797 480 19798
subst 19787 19788 19725 19794 19799
= 19637 13198
* 2192 480
refl 19802
law 19803
subst 19801 2192 19727 19771 19804
subst 19638 19785 19725 19800 19805
subst 19638 19725 19639 19784 19806
subst 19638 19639 19640 19724 19807
subst 19636 480 208 6309 19808
mp 19619 19633 19809
mp 19616 6309 19810
intro 19811
gen 19812
mp 19605 19615 19813
intro 19814
dne 19815
mp 19601 19602 19816
intro 19817
mp 19534 19600 19818
= 19775 142
imp 19820 89
all 19821
imp 19822 89
spec 19821 1 6309
* 19641 5
= 19825 1
* 480 2194
* 772 2831
= 19828 1
= 19828 2127
= 1 2831
refl 2194
law 19832
subst 19831 2194 17 6309 19833
subst 371 17 2194 19834 19494
refl 19827
law 19836
subst 19830 2194 17 19835 19837
subst 19829 19497 127 6309 19838
* 1 19524
= 1 19828
* 480 19662
* 5 910
* 772 19843
= 19844 1
* 19499 870
* 7675 1
* 5 2127
= 19847 19848
spec 86 1 6309
spec 85 480 19850
spec 19849 870 19851
* 483 870
* 2125 910
= 19854 19746
spec 19705 1 19706
refl 19853
law 19857
subst 19855 483 19499 19856 19858
= 1 19854
* 2125 1
* 772 59
= 19861 19862
spec 19759 1 19760
spec 19863 870 19864
subst 19860 19853 19842 19865 19858
subst 19845 19853 19846 19859 19866
subst 19845 19846 19840 19852 19867
spec 19769 1 19770
subst 19830 2194 19662 19869 19837
subst 19829 19842 19840 19868 19870
subst 19841 19827 19840 19871 19837
spec 19777 1 19778
subst 19826 19827 19842 19870 19873
subst 19826 19842 19840 19868 19874
subst 19826 19840 19827 19872 19875
subst 19826 19827 127 19839 19876
mp 19526 19824 19877
intro 19878
mp 19823 6309 19879
intro 19880
gen 19881
mp 4023 19819 19882
intro 19883
dne 19884
mp 19529 6309 19885
intro 19886
gen 19887
mp 19488 19523 19888
intro 19889
dne 19890
mp 19485 6309 19891
intro 19892
gen 19893
mp 456 6309 19894
intro 19895
dne 19896
intro 19897
imp 19478 1759
imp 1759 19478
imp 19900 89
imp 19899 19901
= 2127 5
imp 19903 89
all 19904
imp 19905 89
imp 19906 18267
imp 18267 19906
imp 19908 89
imp 19907 19909
imp 19910 89
imp 292 19911
imp 3381 19912
spec 304 142 6309
spec 19913 127 19914
mp 1747 19915 6309
mp 1758 19916 6309
mp 19899 6309 6309
intro 19918
intro 19919
mp 19902 19917 19920
intro 19921
dne 19922
mp 19478 19923 6309
mp 1759 6309 19924
intro 19925
mp 19479 19898 19926
intro 19927
intro 19928
intro 19929
intro 19930
intro 19931
intro 19932
intro 19933
gen 19934
gen 19935
gen 19936
gen 19937
gen 19938
mp 1784 19474 19939
intro 19940
imp 1655 89
* 614 17
= 59 19943
imp 19944 89
all 19945
imp 19946 89
imp 19947 285
imp 285 19947
imp 19949 89
imp 19948 19950
imp 1447 269
imp 285 19952
all 19953
= 59 939
imp 19955 89
all 19956
imp 19957 89
imp 19958 269
imp 285 19959
all 19960
* 616 127
= 59 19962
imp 19963 89
all 19964
imp 19965 89
imp 19966 268
imp 268 19966
imp 19968 89
imp 19967 19969
imp 19970 89
imp 19961 19971
imp 6346 269
imp 285 19973
all 19974
* 939 17
= 59 19976
imp 19977 89
all 19978
imp 19979 89
imp 19980 285
imp 285 19980
imp 19982 89
imp 19981 19983
imp 19984 89
imp 19975 19985
all 19986
spec 860 333 6309
spec 19987 5 19988
spec 19972 1 19989
= 70 616
imp 19991 89
all 19992
imp 19993 89
mp 274 6309 6309
intro 19995
intro 19996
mp 276 6309 19997
intro 19998
dne 19999
spec 273 1 20000
mp 285 20001 6309
mp 270 20002 6309
subst 19958 1 5 20003 6309
mp 19994 6309 20004
intro 20005
dne 20006
intro 20007
intro 20008
gen 20009
mp 19954 19990 20010
mp 19948 6309 6309
intro 20012
intro 20013
mp 19951 20011 20014
intro 20015
dne 20016
* 333 5
= 8 616
imp 20019 89
all 20020
imp 20021 89
imp 776 427
imp 292 20023
imp 20022 20024
spec 20025 1 6309
= 143 614
imp 20027 89
all 20028
imp 20029 89
= 25 480
imp 20031 89
all 20032
imp 20033 89
= 18215 5
imp 20035 89
all 20036
imp 20037 89
imp 20038 123
imp 20034 20039
spec 140 1 6309
spec 139 127 20041
spec 20040 333 20042
mp 1708 20043 6309
spec 117 127 6309
mp 20030 20044 20045
mp 1643 20026 20046
mp 292 20047 6309
mp 554 20048 6309
subst 296 17 20018 6309 20049
mp 19947 20017 20050
intro 20051
= 7 614
imp 20053 89
all 20054
imp 20055 89
spec 204 1 6309
spec 203 333 20057
spec 190 1 6309
spec 189 127 20059
mp 1708 20060 6309
mp 20056 20058 20061
imp 1655 1656
imp 1656 1655
imp 20064 89
imp 20063 20065
spec 304 1 6309
spec 303 333 20067
mp 292 20068 6309
mp 1454 20069 6309
mp 20063 6309 6309
intro 20071
intro 20072
mp 20066 20070 20073
intro 20074
dne 20075
mp 1655 20076 6309
mp 1656 20062 20077
intro 20078
mp 19942 20052 20079
intro 20080
intro 20081
intro 20082
gen 20083
intro 20084
intro 20085
intro 20086
gen 20087
gen 20088
gen 20089
gen 20090
mp 1736 19941 20091
intro 20092
+ 895 1
= 20094 17
imp 20095 89
all 20096
imp 20097 89
= 8 895
imp 20099 89
all 20100
imp 20101 89
= 25 13705
imp 20103 89
all 20104
imp 20105 89
= 13706 5
imp 20107 89
all 20108
imp 20109 89
imp 20110 123
imp 20106 20111
spec 139 55 20041
spec 20112 5 20113
= 1 55
spec 125 1 6309
spec 124 55 20116
= 1 895
spec 56 1 6309
refl 55
law 20120
subst 20118 55 1 20119 20121
mp 20115 20117 20122
mp 20102 20114 20123
+ 163 1
= 20125 17
imp 20126 89
all 20127
imp 20128 89
= 20094 163
imp 20130 89
all 20131
imp 20132 89
= 13706 161
imp 20134 89
all 20135
imp 20136 89
= 162 5
imp 20138 89
all 20139
imp 20140 89
imp 20141 20110
imp 20137 20142
* 51 127
+ 20144 1
= 20145 17
imp 20146 89
all 20147
imp 20148 89
= 20145 5
imp 20150 89
all 20151
imp 20152 89
imp 123 20153
imp 20149 20154
all 20155
spec 140 55 6309
spec 20156 70 20157
spec 20143 5 20158
= 13706 514
imp 20160 89
all 20161
imp 20162 89
imp 123 20163
imp 700 20164
= 13706 481
imp 20166 89
all 20167
imp 20168 89
imp 123 20169
imp 2229 20170
all 20171
spec 13721 17 13722
spec 20172 1 20173
spec 20165 1 20174
mp 376 20175 6309
spec 107 1 6309
mp 107 20176 20177
mp 20133 20159 20178
= 163 1
imp 20180 20141
spec 125 70 6309
spec 20181 5 20182
refl 5
law 20184
subst 271 5 70 6309 20185
mp 293 20183 20186
mp 20129 20179 20187
mp 20098 20124 20188
intro 20189
intro 20190
gen 20191
gen 20192
gen 20193
mp 1727 20093 20194
intro 20195
imp 12892 325
imp 112 20197
spec 225 0 6309
spec 20198 1 20199
spec 112 1 6309
mp 112 20200 20201
= 0 5
spec 12893 5 12894
mp 399 20204 6309
= 246 0
refl 1
law 20207
subst 286 1 0 6309 20208
mul0 17
law 20210
subst 20206 0 1 20209 20211
subst 657 70 0 20212 6309
subst 271 5 0 20213 20185
mp 20203 20205 20214
intro 20215
refl 0
law 20217
subst 206 0 1 6309 20218
mp 206 20216 20219
intro 20220
mp 12892 20202 20221
intro 20222
intro 20223
gen 20224
gen 20225
gen 20226
mp 1722 20196 20227
intro 20228
imp 776 268
imp 292 20230
imp 1708 20231
spec 20232 1 6309
spec 20040 17 20042
mp 1708 20234 6309
mp 147 20235 6309
mp 1701 20233 20236
mp 292 20237 6309
mp 554 20238 6309
intro 20239
intro 20240
intro 20241
gen 20242
intro 20243
intro 20244
gen 20245
gen 20246
gen 20247
gen 20248
mp 1716 20229 20249
intro 20250
mp 1662 6309 6309
mp 1666 6309 6309
= 624 5
imp 20254 89
all 20255
imp 20256 89
* 1 17
= 70 20258
spec 66 5 6309
spec 20259 1 20260
= 624 163
imp 20262 89
all 20263
imp 20264 89
imp 1462 20265
* 616 1
= 20267 17
imp 20268 89
all 20269
imp 20270 89
= 20267 69
imp 20272 89
all 20273
imp 20274 89
imp 20271 20275
all 20276
spec 257 183 6309
spec 20277 5 20278
spec 20266 1 20279
mp 1670 20280 6309
subst 20257 59 64 20261 20281
mp 1681 20253 20282
intro 20283
mp 1684 20252 20284
intro 20285
intro 20286
mp 1670 6309 6309
intro 20288
intro 20289
mp 1672 6309 20290
intro 20291
dne 20292
mp 1670 20287 20293
intro 20294
intro 20253
intro 20296
mp 1672 6309 20297
intro 20298
dne 20299
mp 1666 20295 20300
intro 20301
mp 1673 6309 6309
intro 20303
intro 20304
mp 1675 6309 20305
intro 20306
dne 20307
mp 1673 20302 20308
intro 20309
intro 20252
intro 20311
mp 1675 6309 20312
intro 20313
dne 20314
mp 1662 20310 20315
intro 20316
mp 1676 20317 6309
intro 20318
mp 1688 6309 20319
= 636 333
imp 20321 89
all 20322
imp 20323 89
spec 1646 183 6309
spec 107 183 6309
mp 20324 20325 20326
mp 1662 20327 6309
mp 1666 20328 6309
mp 1670 20253 20329
intro 20330
mp 1673 20252 20331
intro 20332
intro 20333
mp 1681 6309 6309
intro 20335
intro 20336
mp 1683 6309 20337
intro 20338
dne 20339
mp 1681 20334 20340
intro 20341
mp 1683 6309 20297
intro 20343
dne 20344
mp 1666 20342 20345
intro 20346
mp 1684 6309 6309
intro 20348
intro 20349
mp 1686 6309 20350
intro 20351
dne 20352
mp 1684 20347 20353
intro 20354
mp 1686 6309 20312
intro 20356
dne 20357
mp 1662 20355 20358
intro 20359
mp 1687 20360 6309
intro 20361
mp 1689 20320 20362
intro 20363
intro 20364
gen 20365
gen 20366
gen 20367
gen 20368
mp 1697 20251 20369
intro 20370
= 1339 1038
imp 20372 89
all 20373
imp 20374 89
s 1469
* 20376 1045
s 20377
= 1390 20378
imp 20379 89
all 20380
imp 20381 89
* 1 20378
+ 20383 1154
= 1033 20384
imp 20385 89
all 20386
imp 20387 89
imp 20388 89
imp 20382 20389
imp 20390 89
imp 20391 19139
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
all 20400
imp 20401 89
= 260 616
imp 20403 89
all 20404
imp 20405 89
= 1 616
imp 270 20407
imp 19958 20408
all 20409
imp 20410 89
imp 20406 20411
imp 20412 89
= 20267 1045
imp 20414 89
all 20415
imp 20416 89
= 20267 142
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
imp 20417 20422
imp 20423 89
imp 20424 89
imp 20413 20425
imp 20426 89
* 1083 142
= 20428 910
* 1170 1479
s 20430
= 1390 20431
imp 20432 89
all 20433
imp 20434 89
* 1 20431
+ 20436 1154
= 2146 20437
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
imp 20435 20442
imp 20443 89
imp 20444 7109
imp 20445 89
imp 20446 89
all 20447
imp 20448 89
imp 20449 89
all 20450
imp 20451 89
imp 20452 89
all 20453
imp 20454 89
imp 20444 1540
imp 20456 89
imp 20457 89
all 20458
imp 20459 89
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
all 20464
imp 20465 89
imp 20466 15999
imp 20467 89
imp 20468 89
imp 20455 20469
imp 20470 89
imp 20471 89
imp 20429 20472
imp 20473 89
imp 20474 89
all 20475
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
imp 20427 20489
imp 20427 89
imp 20491 19150
imp 20492 89
imp 20490 20493
imp 20494 89
imp 20402 20495
imp 19111 20496
imp 20375 20497
imp 2761 20498
= 1017 1045
imp 20500 89
all 20501
imp 20502 89
* 2493 1033
s 20504
= 1390 20505
imp 20506 89
all 20507
imp 20508 89
* 1 20505
+ 20510 1154
= 1169 20511
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
imp 20509 20516
imp 20517 89
imp 20518 1540
imp 20519 89
imp 20520 89
all 20521
imp 20522 89
imp 20523 89
all 20524
imp 20525 89
imp 20526 89
all 20527
imp 20528 89
= 6354 1033
imp 20530 89
all 20531
imp 20532 89
imp 20533 6363
imp 20534 89
imp 20535 89
imp 6353 20536
imp 20537 89
* 875 2146
s 20539
= 1390 20540
imp 20541 89
all 20542
imp 20543 89
* 1 20540
+ 20545 1154
= 1137 20546
imp 20547 89
all 20548
imp 20549 89
imp 20550 89
imp 20544 20551
imp 20552 89
imp 20553 6401
imp 20554 89
imp 20555 89
all 20556
imp 20557 89
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
all 20562
imp 20563 89
imp 20553 1540
imp 20565 89
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
all 20573
imp 20574 89
imp 20575 1557
imp 20576 89
imp 20577 89
imp 20564 20578
imp 20579 89
imp 20580 89
imp 6370 20581
imp 20582 89
imp 20583 89
all 20584
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
imp 20589 89
all 20590
imp 20591 89
imp 20592 89
all 20593
imp 20594 89
imp 20595 89
all 20596
imp 20597 89
imp 20538 20598
imp 20538 89
imp 20600 19190
imp 20601 89
imp 20599 20602
imp 20603 89
imp 20529 20604
imp 19164 20605
imp 20503 20606
imp 3366 20607
all 20608
= 2624 1033
imp 20610 89
all 20611
imp 20612 89
* 15904 1169
s 20614
= 1390 20615
imp 20616 89
all 20617
imp 20618 89
* 1 20615
+ 20620 1154
= 874 20621
imp 20622 89
all 20623
imp 20624 89
imp 20625 89
imp 20619 20626
imp 20627 89
imp 20628 1428
imp 20629 89
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
all 20637
imp 20638 89
= 7660 1169
imp 20640 89
all 20641
imp 20642 89
= 7660 127
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
imp 20643 20648
imp 20649 89
imp 20650 89
imp 7659 20651
imp 20652 89
= 15941 870
= 1390 1139
imp 20655 89
all 20656
imp 20657 89
+ 1144 1154
= 1076 20659
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
imp 20658 20664
imp 20665 89
imp 20666 1513
imp 20667 89
imp 20668 89
all 20669
imp 20670 89
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
imp 20666 1540
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
imp 20688 1557
imp 20689 89
imp 20690 89
imp 20677 20691
imp 20692 89
imp 20693 89
imp 20654 20694
imp 20695 89
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
all 20700
imp 20701 89
imp 20702 89
all 20703
imp 20704 89
imp 20705 89
all 20706
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
imp 20653 20711
imp 20653 89
imp 20713 19231
imp 20714 89
imp 20712 20715
imp 20716 89
imp 20639 20717
imp 19205 20718
imp 20613 20719
imp 3950 20720
all 20721
all 20722
= 615 1169
imp 20724 89
all 20725
imp 20726 89
* 1392 874
s 20728
= 1390 20729
imp 20730 89
all 20731
imp 20732 89
* 1 20729
+ 20734 1154
= 1135 20735
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
imp 20733 20740
imp 20741 89
imp 20742 1428
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
imp 20747 89
all 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
= 624 874
imp 20754 89
all 20755
imp 20756 89
imp 20757 1463
imp 20758 89
imp 20759 89
imp 1454 20760
imp 20761 89
* 1472 1076
s 20763
= 1390 20764
imp 20765 89
all 20766
imp 20767 89
* 1 20764
+ 20769 1154
= 2674 20770
imp 20771 89
all 20772
imp 20773 89
imp 20774 89
imp 20768 20775
imp 20776 89
imp 20777 1513
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
imp 20777 1540
imp 20789 89
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
imp 20799 1557
imp 20800 89
imp 20801 89
imp 20788 20802
imp 20803 89
imp 20804 89
imp 1471 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
all 20820
imp 20821 89
imp 20762 20822
imp 20762 89
imp 20824 19273
imp 20825 89
imp 20823 20826
imp 20827 89
imp 20753 20828
imp 19247 20829
imp 20727 20830
imp 4488 20831
all 20832
all 20833
all 20834
= 615 874
imp 20836 89
all 20837
imp 20838 89
* 1392 1135
s 20840
= 1390 20841
imp 20842 89
all 20843
imp 20844 89
* 1 20841
+ 20846 1154
= 1479 20847
imp 20848 89
all 20849
imp 20850 89
imp 20851 89
imp 20845 20852
imp 20853 89
imp 20854 1428
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
all 20863
imp 20864 89
= 624 1135
imp 20866 89
all 20867
imp 20868 89
imp 20869 1463
imp 20870 89
imp 20871 89
imp 1454 20872
imp 20873 89
* 1472 2674
s 20875
= 1390 20876
imp 20877 89
all 20878
imp 20879 89
* 1 20876
+ 20881 1154
= 915 20882
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
imp 20880 20887
imp 20888 89
imp 20889 1513
imp 20890 89
imp 20891 89
all 20892
imp 20893 89
imp 20894 89
all 20895
imp 20896 89
imp 20897 89
all 20898
imp 20899 89
imp 20889 1540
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
imp 20911 1557
imp 20912 89
imp 20913 89
imp 20900 20914
imp 20915 89
imp 20916 89
imp 1471 20917
imp 20918 89
imp 20919 89
all 20920
imp 20921 89
imp 20922 89
all 20923
imp 20924 89
imp 20925 89
all 20926
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
imp 20874 20934
imp 20874 89
imp 20936 19316
imp 20937 89
imp 20935 20938
imp 20939 89
imp 20865 20940
imp 19290 20941
imp 20839 20942
imp 4843 20943
all 20944
all 20945
all 20946
all 20947
= 615 1135
imp 20949 89
all 20950
imp 20951 89
* 1392 1479
s 20953
= 1390 20954
imp 20955 89
all 20956
imp 20957 89
* 1 20954
+ 20959 1154
= 2146 20960
imp 20961 89
all 20962
imp 20963 89
imp 20964 89
imp 20958 20965
imp 20966 89
imp 20967 1428
imp 20968 89
imp 20969 89
all 20970
imp 20971 89
imp 20972 89
all 20973
imp 20974 89
imp 20975 89
all 20976
imp 20977 89
= 624 1479
imp 20979 89
all 20980
imp 20981 89
imp 20982 1463
imp 20983 89
imp 20984 89
imp 1454 20985
imp 20986 89
* 1472 915
s 20988
= 1390 20989
imp 20990 89
all 20991
imp 20992 89
* 1 20989
+ 20994 1154
= 2572 20995
imp 20996 89
all 20997
imp 20998 89
imp 20999 89
imp 20993 21000
imp 21001 89
imp 21002 1513
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
imp 21007 89
all 21008
imp 21009 89
imp 21010 89
all 21011
imp 21012 89
imp 21002 1540
imp 21014 89
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
all 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
imp 21024 1557
imp 21025 89
imp 21026 89
imp 21013 21027
imp 21028 89
imp 21029 89
imp 1471 21030
imp 21031 89
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
all 21036
imp 21037 89
imp 21038 89
all 21039
imp 21040 89
imp 21041 89
all 21042
imp 21043 89
imp 21044 89
all 21045
imp 21046 89
imp 20987 21047
imp 20987 89
imp 21049 19360
imp 21050 89
imp 21048 21051
imp 21052 89
imp 20978 21053
imp 19334 21054
imp 20952 21055
imp 5212 21056
all 21057
all 21058
all 21059
all 21060
all 21061
= 615 1479
imp 21063 89
all 21064
imp 21065 89
= 1137 1400
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
imp 1398 21071
imp 21072 89
imp 21073 1428
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
= 624 2146
imp 21085 89
all 21086
imp 21087 89
imp 21088 1463
imp 21089 89
imp 21090 89
imp 1454 21091
imp 21092 89
= 3179 1481
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
imp 1478 21098
imp 21099 89
imp 21100 1513
imp 21101 89
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
imp 21108 89
all 21109
imp 21110 89
imp 21100 1540
imp 21112 89
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
all 21117
imp 21118 89
imp 21119 89
all 21120
imp 21121 89
imp 21122 1557
imp 21123 89
imp 21124 89
imp 21111 21125
imp 21126 89
imp 21127 89
imp 1471 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
imp 21093 21145
imp 21093 89
imp 21147 19397
imp 21148 89
imp 21146 21149
imp 21150 89
imp 21084 21151
imp 19379 21152
imp 21066 21153
imp 5558 21154
all 21155
all 21156
all 21157
all 21158
all 21159
all 21160
= 615 2146
imp 21162 89
all 21163
imp 21164 89
= 624 1137
imp 21166 89
all 21167
imp 21168 89
imp 21169 1463
imp 21170 89
imp 21171 89
imp 1454 21172
imp 21173 89
imp 21174 1580
imp 21174 89
imp 21176 1608
imp 21177 89
imp 21175 21178
imp 21179 89
imp 1439 21180
imp 16362 21181
imp 21165 21182
imp 5868 21183
all 21184
all 21185
all 21186
all 21187
all 21188
all 21189
all 21190
imp 16631 1580
imp 16693 1608
imp 21193 89
imp 21192 21194
imp 21195 89
imp 1439 21196
imp 16596 21197
imp 1384 21198
imp 6096 21199
all 21200
all 21201
all 21202
all 21203
all 21204
all 21205
all 21206
all 21207
imp 6247 1615
all 21209
all 21210
all 21211
all 21212
all 21213
all 21214
all 21215
all 21216
all 21217
spec 1626 1038 6309
spec 21218 1082 21219
spec 21208 910 21220
spec 21191 870 21221
spec 21161 772 21222
spec 21062 480 21223
spec 20948 142 21224
spec 20835 127 21225
spec 20723 17 21226
spec 20609 5 21227
spec 20499 1 21228
intro 21229
gen 21230
gen 21231
gen 21232
gen 21233
gen 21234
gen 21235
gen 21236
gen 21237
gen 21238
gen 21239
gen 21240
mp 1639 20371 21241
intro 21242
* 51 51
+ 21244 1
= 21245 69
imp 21246 89
all 21247
imp 21248 89
= 321 21244
imp 21250 89
all 21251
imp 21252 89
= 21245 5
imp 21254 89
all 21255
imp 21256 89
imp 21257 325
imp 21253 21258
spec 12650 21244 12651
spec 21259 59 21260
= 51 21244
= 51 1
imp 21263 325
spec 125 51 6309
spec 21264 21244 21265
= 1 21244
spec 56 51 6309
refl 21244
law 21269
subst 21267 21244 51 21268 21270
mp 21262 21266 21271
mp 21253 21261 21272
= 21245 163
imp 21274 89
all 21275
imp 21276 89
imp 325 21277
imp 376 21278
all 20165
spec 13721 5 13722
spec 21280 51 21281
spec 21279 1 21282
mp 399 21283 6309
mp 325 21284 6309
mp 21249 21273 21285
intro 21286
intro 21287
gen 21288
gen 21289
mp 869 21243 21290
intro 21291
imp 800 285
imp 285 800
imp 21294 89
imp 21293 21295
imp 554 269
imp 285 21297
all 21298
* 127 142
= 59 21300
imp 21301 89
all 21302
imp 21303 89
imp 21304 268
imp 268 21304
imp 21306 89
imp 21305 21307
imp 21308 89
imp 21299 21309
= 59 161
imp 21311 89
all 21312
imp 21313 89
imp 21314 427
imp 427 21314
imp 21316 89
imp 21315 21317
imp 21318 89
imp 836 21319
all 21320
spec 848 5 6309
spec 21321 17 21322
spec 21310 1 21323
mp 852 21324 6309
mp 21293 6309 6309
intro 21326
intro 21327
mp 21296 21325 21328
intro 21329
dne 21330
* 1 127
= 246 21332
spec 66 17 6309
spec 21333 5 21334
subst 296 69 1677 21335 6309
mp 800 21331 21336
intro 21337
mp 853 6309 21338
= 1 583
refl 69
law 21341
subst 21340 69 1677 21335 21342
= 70 127
imp 21344 89
all 21345
imp 21346 89
= 70 163
imp 21348 89
all 21349
imp 21350 89
imp 21347 21351
spec 257 1 6309
spec 256 5 21353
spec 21352 17 21354
mp 285 21355 6309
subst 296 1677 69 21343 21356
intro 21357
mp 854 21339 21358
intro 21359
intro 21360
gen 21361
gen 21362
gen 21363
mp 861 21292 21364
intro 21365
* 17 51
spec 53 17 6309
= 59 163
imp 21369 89
all 21370
imp 21371 89
imp 268 821
imp 285 21373
all 21374
imp 21375 89
imp 817 21376
imp 21377 89
imp 21378 89
imp 97 21379
imp 21380 89
= 55 127
imp 21382 89
all 21383
imp 21384 89
imp 427 821
imp 268 21386
all 21387
imp 21388 89
imp 21385 21389
imp 21390 89
imp 21391 89
imp 817 21392
imp 21393 89
= 59 641
imp 21395 89
all 21396
imp 21397 89
* 142 51
= 59 21399
imp 21400 89
all 21401
imp 21402 89
imp 21398 21403
imp 21314 21404
imp 21394 21405
= 55 142
imp 21407 89
all 21408
imp 21409 89
imp 554 821
imp 427 21411
all 21412
imp 21413 89
imp 21410 21414
imp 21415 89
imp 21416 89
imp 21385 21417
imp 21418 89
= 59 21367
imp 21420 89
all 21421
imp 21422 89
imp 795 21423
imp 800 21424
imp 21419 21425
all 21426
imp 554 20023
all 21428
imp 21429 89
imp 767 21430
imp 21431 89
imp 21432 89
imp 771 21433
imp 21434 89
imp 790 800
imp 795 21436
imp 21435 21437
all 21438
all 21439
spec 807 1 6309
spec 806 5 21441
spec 21440 51 21442
spec 21427 17 21443
spec 21406 1 21444
spec 832 1 6309
spec 831 5 21446
mp 836 21447 6309
mp 21381 21445 21448
= 20258 70
spec 21370 17 6309
= 1 163
spec 21333 1 21334
refl 70
law 21454
subst 21452 70 20258 21453 21455
mp 21450 21451 21456
intro 21457
mp 21372 21449 21458
mp 840 21459 6309
subst 296 21367 17 21368 21460
intro 21461
mp 841 6309 21462
= 70 142
imp 21464 89
all 21465
imp 21466 89
= 70 514
imp 21468 89
all 21469
imp 21470 89
imp 21467 21471
spec 256 17 21353
spec 21472 5 21473
mp 268 21474 6309
intro 21475
mp 842 21463 21476
intro 21477
intro 21478
gen 21479
gen 21480
gen 21481
mp 849 21366 21482
intro 21483
spec 97 5 6309
mp 817 6309 21485
spec 97 1 6309
mp 97 6309 21487
spec 809 1 6309
spec 298 51 21489
imp 427 834
spec 21491 1 6309
mp 268 21492 6309
mp 285 21493 6309
mp 269 21490 21494
intro 21495
intro 21496
gen 21497
mp 824 21488 21498
intro 21499
mp 827 21486 21500
intro 21501
intro 21502
gen 21503
gen 21504
mp 833 21484 21505
intro 21506
spec 92 5 6309
subst 457 5 1 6309 21508
intro 21509
gen 21510
gen 21511
mp 810 21507 21512
intro 21513
imp 394 89
= 59 19688
imp 21516 89
all 21517
imp 21518 89
= 59 1762
imp 21520 89
all 21521
imp 21522 89
* 142 870
= 59 21524
imp 21525 89
all 21526
imp 21527 89
= 59 19480
imp 21529 89
all 21530
imp 21531 89
imp 21532 285
imp 21528 21533
all 21534
imp 21535 89
imp 21523 21536
imp 21537 89
imp 21538 89
imp 21519 21539
imp 21540 89
imp 21541 89
all 21542
* 480 910
= 59 21544
imp 21545 89
all 21546
imp 21547 89
imp 21548 428
all 21549
imp 21550 89
imp 285 21551
imp 21552 89
imp 21553 89
imp 21528 21554
imp 21555 89
imp 21556 89
all 21557
imp 21558 89
* 5 127
spec 742 19496 6309
spec 21559 21560 21561
= 70 21300
imp 21563 89
all 21564
imp 21565 89
= 246 1762
imp 21567 89
all 21568
imp 21569 89
= 246 19688
imp 21571 89
all 21572
imp 21573 89
mp 21538 6309 6309
intro 21575
intro 21576
mp 21540 6309 21577
intro 21578
dne 21579
mp 21535 6309 6309
intro 21581
intro 21582
mp 21537 21580 21583
intro 21584
dne 21585
spec 21534 17 21586
= 786 786
spec 21572 480 6309
refl 786
law 21590
mp 21588 21589 21591
intro 21592
mp 21574 21587 21593
= 791 791
spec 21568 142 6309
refl 791
law 21597
mp 21595 21596 21598
intro 21599
mp 21570 21594 21600
* 142 480
= 246 21602
imp 21603 89
all 21604
imp 21605 89
= 70 21602
imp 21607 89
all 21608
imp 21609 89
= 516 5
imp 21611 89
all 21612
imp 21613 89
imp 457 21614
imp 541 21615
= 483 17
imp 21617 89
all 21618
imp 21619 89
imp 296 19492
imp 21620 21621
all 21622
spec 747 17 6309
spec 21623 5 21624
spec 21616 21300 21625
= 246 19480
imp 21627 89
all 21628
imp 21629 89
= 246 21524
imp 21631 89
all 21632
imp 21633 89
= 59 19524
imp 21635 89
all 21636
imp 21637 89
imp 21638 268
imp 21548 21639
= 70 19480
imp 21641 89
all 21642
imp 21643 89
all 21640
imp 21645 89
imp 21644 21646
= 70 21524
imp 21648 89
all 21649
imp 21650 89
imp 21647 89
imp 21652 89
imp 21651 21653
mp 21652 6309 6309
intro 21655
intro 21656
mp 21654 6309 21657
intro 21658
dne 21659
mp 21645 6309 6309
intro 21661
intro 21662
mp 21647 21660 21663
intro 21664
dne 21665
spec 21640 17 21666
mp 21634 21667 6309
mp 21630 21668 6309
mp 250 21626 21669
= 59 19649
imp 21671 89
all 21672
imp 21673 89
* 19497 1
= 21675 481
imp 21676 89
all 21677
imp 21678 89
imp 296 21679
= 19753 2125
imp 21681 89
all 21682
imp 21683 89
imp 296 21684
all 21685
spec 756 127 6309
spec 21686 1 21687
spec 21680 142 21688
imp 3374 776
imp 3958 21690
= 483 772
imp 21692 89
all 21693
imp 21694 89
all 21691
imp 21696 89
imp 21695 21697
= 483 870
imp 21699 89
all 21700
imp 21701 89
imp 21698 89
imp 21703 89
imp 21702 21704
mp 21703 6309 6309
intro 21706
intro 21707
mp 21705 6309 21708
intro 21709
dne 21710
mp 21696 6309 6309
intro 21712
intro 21713
mp 21698 21711 21714
intro 21715
dne 21716
spec 21691 1 21717
= 19672 21524
imp 21719 89
all 21720
imp 21721 89
imp 21679 296
imp 1952 21723
imp 21684 296
imp 1980 21725
all 21726
spec 762 127 6309
spec 21727 1 21728
spec 21724 772 21729
mp 2003 21730 6309
= 1 514
refl 246
law 21733
subst 21732 246 5 6309 21734
mp 21651 6309 6309
intro 21736
intro 21737
mp 21654 6309 21738
intro 21739
dne 21740
subst 21548 5 246 21735 21741
mp 21722 21731 21742
mp 3374 21718 21743
= 19672 19480
imp 21745 89
all 21746
imp 21747 89
spec 21724 480 21729
mp 2003 21749 6309
mp 21644 6309 6309
intro 21751
intro 21752
mp 21647 21660 21753
intro 21754
dne 21755
subst 21638 5 246 21735 21756
mp 21748 21750 21757
mp 776 21744 21758
mp 554 21689 21759
subst 21674 246 5 6309 21760
mp 21610 21670 21761
mp 21606 6309 21762
intro 21763
gen 21764
mp 456 21601 21765
intro 21766
dne 21767
mp 21566 6309 21768
intro 21769
gen 21770
mp 21543 21562 21771
intro 21772
dne 21773
mp 800 6309 21774
intro 21775
= 1 796
= 21332 0
subst 271 5 0 6309 20185
spec 49 17 6309
subst 21778 0 5 21779 21780
refl 1677
law 21782
subst 21777 1677 0 21781 21783
spec 102 1 6309
subst 296 0 1677 21784 21785
mp 800 6309 21786
intro 21787
mp 21515 21776 21788
intro 21789
dne 21790
intro 21791
intro 21792
intro 21793
gen 21794
gen 21795
gen 21796
gen 21797
gen 21798
mp 808 21514 21799
intro 21800
spec 248 1 6309
= 142 208
imp 21803 89
all 21804
spec 213 127 6309
mp 2003 21806 6309
= 163 17
* 163 208
= 21809 235
* 161 208
* 127 208
= 21811 21812
= 161 127
imp 21813 21814
* 18559 208
= 21816 236
= 18559 5
imp 21817 21818
all 21819
spec 244 163 6309
spec 21820 17 21821
spec 21815 1 21822
* 161 1
= 21824 246
* 161 480
= 21826 1
* 641 5
* 2050 17
= 21829 1
spec 19500 17 19501
subst 21830 161 791 21831 6309
* 5 21300
= 1 21829
* 21300 5
* 21602 17
= 21836 1
* 127 19496
* 142 786
= 21839 1
* 21560 142
* 791 1
* 17 516
= 21842 21843
spec 19740 127 19741
spec 21844 142 21845
* 163 142
= 21826 19499
* 1 142
= 516 21849
spec 66 127 6309
spec 21850 5 21851
refl 21847
law 21853
subst 21848 163 21560 21852 21854
= 1 21826
* 142 70
= 21824 21857
* 481 1
* 480 59
= 21859 21860
all 21861
spec 86 127 6309
spec 21862 5 21863
spec 21858 142 21864
subst 21856 21847 21838 21865 21854
subst 21840 21847 21841 21855 21866
subst 21840 21841 21833 21846 21867
* 127 514
* 142 19497
= 21870 516
refl 21869
law 21872
subst 21871 514 19496 19502 21873
* 21602 1
* 142 483
= 21875 21876
spec 21862 142 21863
spec 21877 5 21878
subst 21837 21869 21838 21874 21879
subst 21837 21838 21833 21868 21880
= 21829 20258
spec 19500 127 19501
refl 21828
law 21884
subst 21882 641 21300 21883 21885
subst 21830 21835 21833 21881 21886
subst 21834 21828 21833 21887 21885
subst 21827 21841 21833 21846 21855
subst 21827 21833 21828 21888 21889
subst 21827 21828 791 21832 21890
subst 21825 142 208 6309 21891
mp 21810 21823 21892
mp 21808 6309 21893
intro 21894
gen 21895
mp 21805 21807 21896
intro 21897
dne 21898
mp 293 21802 21899
intro 21900
mp 250 6309 21901
intro 21902
gen 21903
mp 752 6309 21904
intro 21905
dne 21906
intro 21907
intro 21908
gen 21909
gen 21910
gen 21911
mp 763 21801 21912
intro 21913
* 641 1
= 21915 161
imp 21916 89
all 21917
imp 21918 89
spec 21917 1 6309
= 21828 1
* 127 70
* 142 163
= 21923 516
refl 21922
law 21925
subst 21924 70 5 6309 21926
* 1 796
= 1 21923
= 21923 1
* 127 20258
* 142 21560
= 21932 1
* 1 583
* 5 641
= 21935 59
spec 21850 17 21851
refl 21934
law 21938
subst 21936 583 796 21937 21939
* 21332 17
* 19496 1
* 5 516
= 21942 21943
spec 85 127 19850
spec 21944 17 21945
* 246 17
* 514 127
= 21948 21332
spec 21850 1 21851
refl 21947
law 21951
subst 21949 246 21332 21950 21952
= 1 21948
spec 21862 1 21863
spec 19674 17 21955
subst 21954 21947 21931 21956 21952
subst 21933 21947 21941 21953 21957
subst 21933 21941 21934 21946 21958
subst 21933 21934 21928 21940 21959
subst 21924 70 20258 21453 21926
subst 21930 21931 21928 21960 21961
subst 21929 21922 21928 21962 21926
* 796 1
= 21835 1
* 17 21332
= 21838 1
* 20258 127
* 21560 1
* 5 246
= 21969 21970
spec 85 17 19850
spec 21971 127 21972
* 70 127
= 21847 21849
refl 21974
law 21976
subst 21975 70 20258 21453 21977
= 1 21847
spec 19675 1 19676
spec 19739 127 21980
subst 21979 21974 21966 21981 21977
subst 21967 21974 21968 21978 21982
subst 21967 21968 21928 21973 21983
* 17 246
= 21869 246
refl 21985
law 21987
subst 21986 246 21332 21950 21988
* 21300 1
* 127 516
= 21990 21991
spec 19675 127 19676
spec 21992 1 21993
subst 21965 21985 21966 21989 21994
subst 21965 21966 21928 21984 21995
= 21828 64
refl 749
law 21998
subst 21997 583 796 21937 21999
subst 21921 21964 21928 21996 22000
subst 21921 21928 21922 21963 22001
subst 21921 21922 163 21927 22002
mp 750 21920 22003
intro 22004
mp 21919 6309 22005
intro 22006
gen 22007
mp 295 6309 22008
intro 22009
dne 22010
intro 22011
gen 22012
gen 22013
gen 22014
mp 757 21914 22015
intro 22016
= 19673 17
spec 2862 59 6309
* 480 69
= 22020 1
* 19497 5
= 22022 1
= 22022 64
refl 19672
law 22025
subst 22024 514 127 6309 22026
subst 22023 246 17 6309 22027
= 1 22022
* 480 70
= 21675 22030
all 19863
spec 86 142 6309
spec 22032 5 22033
spec 22031 1 22034
subst 22029 19672 19673 22035 22026
subst 22021 19672 17 22028 22036
mp 22018 22019 22037
intro 22038
mp 2864 6309 22039
intro 22040
gen 22041
mp 249 6309 22042
intro 22043
dne 22044
mp 2216 6309 22045
intro 22046
gen 22047
mp 249 6309 22048
intro 22049
dne 22050
intro 22051
intro 22052
gen 22053
gen 22054
gen 22055
mp 748 22017 22056
intro 22057
= 25 17
imp 22059 89
all 22060
imp 22061 89
= 128 127
imp 22063 89
all 22064
imp 22065 89
imp 554 428
all 22067
imp 22068 89
imp 285 22069
imp 22070 89
imp 22071 89
imp 427 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
imp 22066 22077
= 25 142
imp 22079 89
all 22080
imp 22081 89
imp 22082 737
all 22083
spec 740 5 6309
spec 22084 5 22085
spec 22078 1 22086
spec 107 5 6309
mp 22062 22087 22088
gen 22089
gen 22090
mp 743 22058 22091
intro 22092
= 25 333
imp 22094 89
all 22095
imp 22096 89
imp 22097 737
all 22098
all 22099
imp 740 22100
all 22101
= 25 0
imp 22103 89
all 22104
imp 22105 89
imp 22106 737
all 22107
all 22108
ind 740
imp 268 311
all 22111
imp 22112 89
imp 92 22113
imp 22114 89
imp 22115 89
imp 285 22116
imp 22117 89
spec 735 1 6309
= 70 17
imp 22120 89
all 22121
imp 22122 89
imp 268 268
imp 285 22124
all 22125
imp 22126 89
imp 22123 22127
imp 22128 89
imp 22129 89
imp 296 22130
imp 22131 89
spec 309 5 6309
mp 22106 22133 6309
subst 271 5 0 22134 20185
spec 319 1 6309
subst 22132 0 5 22135 22136
mp 22118 22119 22137
intro 22138
intro 22139
gen 22140
gen 22141
mp 22109 22110 22142
imp 370 286
= 377 17
imp 22145 89
all 22146
imp 22147 89
imp 22148 89
imp 355 22149
imp 22150 89
imp 376 22151
imp 22152 89
imp 22144 22153
imp 22154 89
imp 22155 89
all 22156
spec 419 1 6309
spec 418 5 22158
imp 724 89
all 22160
imp 22161 89
imp 571 89
all 22163
imp 20034 737
= 25 772
imp 22166 89
all 22167
imp 22168 89
imp 22169 737
all 22170
spec 22171 1 6309
spec 22165 17 22172
spec 422 1 6309
spec 421 127 22174
= 128 614
imp 22176 89
all 22177
imp 22178 89
= 143 5
imp 22180 89
all 22181
imp 22182 89
imp 22183 201
imp 704 22184
= 636 17
imp 22186 89
all 22187
imp 22188 89
= 636 5
imp 22190 89
all 22191
imp 22192 89
imp 123 22193
imp 22189 22194
all 22195
spec 140 208 6309
spec 22196 17 22197
spec 22185 333 22198
mp 22152 6309 6309
intro 22200
intro 22201
mp 22154 6309 22202
intro 22203
dne 22204
= 0 17
imp 22206 89
= 2 127
imp 22208 89
all 22209
imp 22210 89
spec 20198 17 20199
spec 112 17 6309
mp 22211 22212 22213
subst 206 0 17 6309 20218
mp 370 6309 22215
intro 22216
mp 22207 22214 22217
mp 376 22205 22218
mp 355 6309 6309
intro 22220
intro 22221
mp 22150 22219 22222
intro 22223
dne 22224
mp 355 22199 22225
mp 22179 22226 6309
mp 20056 22175 22227
mp 1708 22173 22228
imp 776 555
all 22230
imp 22231 89
imp 427 22232
imp 22233 89
imp 22234 89
imp 554 22235
imp 22236 89
imp 22237 89
all 22238
imp 22239 89
spec 22238 1 6309
= 17 127
imp 1909 22242
+ 483 127
= 22244 142
imp 22245 89
all 22246
imp 22247 89
imp 22248 89
imp 640 22249
imp 22250 89
imp 2229 22251
imp 22252 89
imp 22243 22253
imp 22254 89
imp 776 285
imp 427 22256
all 22257
imp 22258 89
imp 554 22259
imp 22260 89
imp 22261 89
imp 268 22262
imp 22263 89
imp 22264 22237
imp 22255 22265
= 5 142
imp 1971 22267
+ 2127 17
= 22269 480
imp 22270 89
all 22271
imp 22272 89
imp 22273 89
imp 2145 22274
imp 22275 89
imp 6540 22276
imp 22277 89
imp 22268 22278
imp 22279 89
imp 3374 285
imp 268 22281
all 22282
imp 22283 89
imp 776 22284
imp 22285 89
imp 22286 89
imp 285 22287
imp 22288 89
imp 3374 22256
all 22290
imp 22291 89
imp 554 22292
imp 22293 89
imp 22294 89
imp 776 22295
imp 22296 89
imp 22289 22297
imp 22280 22298
all 22299
imp 1831 695
+ 2194 17
= 22302 127
imp 22303 89
all 22304
imp 22305 89
imp 22306 89
imp 1914 22307
imp 22308 89
imp 6717 22309
imp 22310 89
imp 22301 22311
imp 22312 89
imp 3958 285
imp 268 22314
all 22315
imp 22316 89
imp 3374 22317
imp 22318 89
imp 22319 89
imp 285 22320
imp 22321 89
imp 3958 437
all 22323
imp 22324 89
imp 268 22325
imp 22326 89
imp 22327 89
imp 3374 22328
imp 22329 89
imp 22322 22330
imp 22313 22331
all 22332
all 22333
spec 729 127 6309
spec 22334 17 22335
spec 22300 5 22336
spec 22266 1 22337
mp 716 22338 6309
mp 571 22339 6309
mp 724 22241 22340
intro 22341
mp 22240 6309 22342
intro 22343
gen 22344
mp 22164 22229 22345
intro 22346
dne 22347
mp 22162 6309 22348
intro 22349
gen 22350
mp 22157 22159 22351
intro 22352
dne 22353
mp 737 6309 22354
intro 22355
subst 22132 0 5 21779 22136
mp 22118 22119 22357
intro 22358
mp 737 6309 22359
intro 22360
mp 21515 22356 22361
intro 22362
dne 22363
intro 22364
gen 22365
gen 22366
intro 22367
gen 22368
mp 22102 22143 22369
mp 741 22093 22370
intro 22371
imp 554 22256
all 22373
imp 22374 89
imp 554 22375
imp 22376 89
imp 22377 89
imp 427 22378
imp 22379 89
imp 22380 22237
imp 776 428
all 22382
imp 22383 89
imp 285 22384
imp 22385 89
imp 22386 89
imp 554 22387
imp 22388 89
imp 268 22256
all 22390
imp 22391 89
imp 554 22392
imp 22393 89
imp 22394 89
imp 285 22395
imp 22396 89
imp 22389 22397
all 22398
spec 448 17 6309
spec 22399 127 22400
spec 22381 1 22401
+ 142 483
= 492 22403
imp 22404 89
all 22405
imp 22406 89
imp 22407 89
all 22408
imp 22409 89
+ 142 2125
+ 480 2127
= 22411 22412
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
imp 22264 22380
imp 22419 22420
+ 480 2192
+ 127 2194
= 22422 22423
imp 22424 89
all 22425
imp 22426 89
imp 22427 89
all 22428
imp 22429 89
imp 554 22281
all 22431
imp 22432 89
imp 776 22433
imp 22434 89
imp 22435 89
imp 427 22436
imp 22437 89
imp 22438 22289
imp 22430 22439
all 22440
+ 142 2831
+ 127 1888
= 22442 22443
imp 22444 89
all 22445
imp 22446 89
imp 22447 89
all 22448
imp 22449 89
imp 427 22314
all 22451
imp 22452 89
imp 3374 22453
imp 22454 89
imp 22455 89
imp 268 22456
imp 22457 89
imp 22458 22322
imp 22450 22459
all 22460
all 22461
spec 576 127 6309
spec 22462 5 22463
spec 22441 17 22464
spec 22421 1 22465
imp 1909 371
+ 483 5
= 22468 142
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
imp 650 22473
imp 22474 89
imp 2229 22475
imp 22476 89
imp 22467 22477
imp 22478 89
= 2126 22412
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
all 22484
imp 22485 89
imp 22479 22486
imp 394 1752
= 404 480
imp 22489 89
all 22490
imp 22491 89
imp 22492 89
imp 403 22493
imp 22494 89
imp 399 22495
imp 22496 89
imp 22488 22497
imp 22498 89
+ 772 246
= 468 22500
imp 22501 89
all 22502
imp 22503 89
imp 22504 89
all 22505
imp 22506 89
imp 22499 22507
all 22508
spec 692 17 6309
spec 22509 127 22510
spec 22487 5 22511
mp 716 22512 6309
mp 22410 22466 22513
mp 571 22514 6309
mp 563 22402 22515
intro 22516
intro 22517
gen 22518
gen 22519
gen 22520
gen 22521
mp 730 22372 22522
intro 22523
imp 370 206
= 20125 142
imp 22526 89
imp 582 22527
imp 22528 89
imp 22529 89
all 22530
imp 22531 89
imp 376 22532
imp 22533 89
imp 22525 22534
imp 22535 89
imp 22536 89
all 22537
= 356 480
imp 22539 89
imp 355 22540
imp 22541 89
imp 22542 89
all 22543
imp 22544 89
imp 399 22545
imp 22546 89
imp 601 22547
imp 22548 89
imp 22549 89
all 22550
imp 22551 89
spec 609 17 6309
spec 22552 5 22553
+ 480 516
= 515 22555
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
spec 22560 1 6309
+ 5 70
* 17 0
+ 127 22565
= 22564 22566
spec 684 0 6309
= 468 1
+ 163 17
= 22570 1
* 127 0
+ 142 22572
= 1 22573
= 22573 1
+ 127 0
add0 127
law 22577
= 22573 143
refl 22566
law 22580
subst 22579 22565 0 20211 22581
subst 22575 22576 127 22578 22582
subst 22574 22566 127 22583 22581
= 5 127
imp 370 22585
= 184 127
imp 22587 89
all 22588
imp 22589 89
+ 246 17
= 22591 142
imp 22592 89
all 22593
imp 22594 89
imp 22595 89
imp 22590 22596
imp 22597 89
imp 376 22598
imp 22599 89
imp 22586 22600
imp 22601 89
= 162 480
imp 22603 89
imp 650 22604
imp 22605 89
imp 22606 89
all 22607
imp 22608 89
imp 700 22609
imp 22610 89
imp 1995 22611
imp 22612 89
imp 694 1752
+ 516 5
= 22615 480
imp 22616 89
all 22617
imp 22618 89
imp 22619 89
imp 582 22620
imp 22621 89
imp 700 22622
imp 22623 89
imp 22614 22624
imp 22625 89
imp 22626 22526
imp 22613 22627
+ 19497 1
= 22629 772
imp 22630 89
imp 3421 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 2229 22636
imp 22637 89
imp 1910 22638
imp 22639 89
imp 1909 1741
= 22468 772
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
imp 650 22646
imp 22647 89
imp 2229 22648
imp 22649 89
imp 22641 22650
imp 22651 89
imp 22652 652
imp 22640 22653
all 22654
= 584 870
imp 22656 89
imp 582 22657
imp 22658 89
imp 22659 89
all 22660
imp 22661 89
imp 376 22662
imp 22663 89
imp 578 22664
imp 22665 89
imp 370 3375
= 377 870
imp 22668 89
all 22669
imp 22670 89
imp 22671 89
imp 355 22672
imp 22673 89
imp 376 22674
imp 22675 89
imp 22667 22676
imp 22677 89
= 356 772
imp 22678 22679
imp 22666 22680
all 22681
all 22682
spec 680 127 6309
spec 22683 17 22684
spec 22655 1 22685
spec 22628 5 22686
mp 22536 22687 6309
mp 22602 22688 6309
subst 22571 127 22566 22584 22689
+ 20258 5
= 1 22570
= 22570 42
refl 404
law 22694
subst 22693 70 20258 21453 22695
subst 22692 404 22691 22696 22695
+ 5 20258
= 25 42
spec 15 5 6309
spec 22699 20258 22700
= 468 25
refl 22564
law 22703
subst 22702 70 20258 21453 22704
subst 22569 22698 22691 22701 22705
subst 22569 22691 404 22697 22706
subst 22569 404 22566 22690 22707
mp 22567 22568 22708
intro 22709
mp 686 22563 22710
intro 22711
mp 22562 6309 22712
intro 22713
gen 22714
mp 22538 22554 22715
intro 22716
dne 22717
intro 22718
gen 22719
gen 22720
gen 22721
mp 693 22524 22722
intro 22723
+ 641 1
= 22725 480
imp 22726 89
imp 650 22727
imp 22728 89
imp 22729 89
all 22730
imp 22731 89
imp 700 22732
imp 22733 89
imp 2417 22734
imp 22735 89
imp 22626 588
imp 22736 22737
imp 700 22738
imp 22652 655
imp 22640 22740
imp 2229 22741
all 22742
imp 22679 89
imp 355 22744
imp 22745 89
imp 22678 22746
imp 22666 22747
imp 376 22748
all 22749
all 22750
spec 674 127 6309
spec 22751 17 22752
spec 22743 5 22753
spec 22739 1 22754
mp 376 22755 22218
mp 595 22756 6309
mp 388 22757 6309
mp 357 6309 6309
intro 22759
intro 22760
mp 359 22758 22761
intro 22762
dne 22763
mp 357 6309 22764
intro 22765
+ 583 5
= 22767 1
mp 372 6309 6309
intro 22769
intro 22770
mp 387 6309 22771
intro 22772
dne 22773
mp 370 22774 6309
spec 3 1 6309
= 22767 13
= 583 1
* 0 5
spec 49 5 6309
= 583 20258
subst 22781 17 0 6309 21342
subst 22778 22779 0 22780 22782
refl 356
law 22784
subst 22777 69 0 22783 22785
subst 22768 2 1 22776 22786
subst 22768 1 127 22775 22787
mp 357 6309 22788
intro 22789
mp 758 22766 22790
intro 22791
dne 22792
intro 22793
intro 22794
gen 22795
gen 22796
gen 22797
gen 22798
mp 681 22724 22799
intro 22800
mp 592 6309 6309
intro 22802
intro 22803
mp 594 6309 22804
intro 22805
dne 22806
mp 376 22807 6309
= 22767 142
imp 22809 89
imp 704 22810
imp 22811 89
= 705 480
imp 22813 89
all 22814
imp 22815 89
imp 22816 89
imp 704 22817
imp 22818 89
imp 640 22814
imp 22820 89
+ 2050 1
= 22822 772
imp 22823 89
imp 3421 22824
imp 22825 89
= 127 1
imp 695 89
imp 22827 22828
= 184 480
imp 22830 89
all 22831
imp 22832 89
+ 641 5
= 22834 480
imp 22835 89
imp 22833 22836
imp 22837 89
= 636 772
imp 22839 89
all 22840
imp 22841 89
+ 2050 17
= 22843 772
imp 22844 89
imp 22842 22845
imp 22846 89
+ 481 1
= 22848 772
imp 22849 89
imp 3421 22850
imp 22851 89
= 142 5
imp 22853 658
imp 22854 89
imp 22852 22855
imp 22847 22856
= 615 870
imp 22858 89
all 22859
imp 22860 89
+ 2022 127
= 22862 870
imp 22863 89
imp 22861 22864
imp 22865 89
= 7 870
imp 22867 89
all 22868
imp 22869 89
+ 2125 1
= 22871 870
imp 22872 89
imp 22870 22873
imp 22874 89
= 480 5
imp 22827 89
imp 22876 22877
imp 22878 89
imp 22875 22879
imp 22866 22880
all 22881
= 636 910
imp 22883 89
all 22884
imp 22885 89
+ 2025 17
= 22887 910
imp 22888 89
imp 22886 22889
imp 22890 89
= 7 910
imp 22892 89
all 22893
imp 22894 89
+ 2192 1
= 22896 910
imp 22897 89
imp 22895 22898
imp 22899 89
= 772 5
imp 22901 658
imp 22902 89
imp 22900 22903
imp 22891 22904
all 22905
all 22906
= 636 1082
imp 22908 89
all 22909
imp 22910 89
* 910 127
+ 22912 17
= 22913 1082
imp 22914 89
imp 22911 22915
imp 22916 89
= 7 1082
imp 22918 89
all 22919
imp 22920 89
+ 2831 1
= 22922 1082
imp 22923 89
imp 22921 22924
imp 22925 89
imp 22926 660
imp 22917 22927
all 22928
all 22929
all 22930
= 642 1038
imp 22932 89
imp 640 22933
imp 22934 89
= 651 1038
imp 22936 89
imp 650 22937
imp 22938 89
imp 22939 660
imp 22935 22940
all 22941
all 22942
all 22943
all 22944
spec 667 480 6309
spec 22945 142 22946
spec 22931 127 22947
spec 22907 5 22948
spec 22882 1 22949
spec 22857 17 22950
mp 22838 22951 6309
mp 22821 22952 6309
mp 695 6309 6309
intro 22954
intro 22955
mp 22829 22953 22956
intro 22957
dne 22958
subst 22826 5 17 22959 6309
intro 22960
mp 640 6309 6309
mp 22813 22962 6309
intro 22963
mp 22821 22961 22964
mp 646 6309 22965
intro 22966
gen 22967
mp 22815 6309 22968
intro 22969
dne 22970
intro 22971
mp 22816 6309 6309
intro 22973
intro 22974
mp 22818 6309 22975
intro 22976
dne 22977
mp 22816 22972 22978
intro 22979
mp 704 6309 6309
intro 22981
intro 22982
mp 22818 6309 22983
intro 22984
dne 22985
mp 704 22980 22986
intro 22987
imp 694 22267
imp 700 22819
imp 22990 89
imp 22989 22991
mp 22990 6309 6309
intro 22993
intro 22994
mp 22992 6309 22995
intro 22996
dne 22997
mp 700 22998 6309
mp 22819 22988 22999
intro 23000
mp 585 6309 6309
intro 23002
intro 23003
mp 587 6309 23004
intro 23005
dne 23006
mp 585 23001 23007
intro 23008
mp 582 6309 6309
intro 23010
intro 23011
mp 587 6309 23012
intro 23013
dne 23014
mp 582 23009 23015
intro 23016
mp 588 23017 6309
mp 22812 6309 23018
intro 23019
gen 23020
mp 590 22808 23021
intro 23022
dne 23023
intro 23024
intro 23025
intro 23026
gen 23027
gen 23028
gen 23029
gen 23030
mp 675 22801 23031
intro 23032
spec 326 142 6309
= 321 333
imp 23035 89
all 23036
imp 23037 89
= 321 614
imp 23039 89
all 23040
imp 23041 89
= 615 5
imp 23043 89
all 23044
imp 23045 89
imp 23046 325
imp 23042 23047
spec 12650 183 12651
spec 23048 142 23049
imp 112 331
spec 190 0 6309
spec 23051 17 23052
mp 22211 23053 22213
mp 23038 23050 23054
intro 22962
intro 23056
mp 645 6309 23057
intro 23058
dne 23059
mp 640 23055 23060
mp 2229 23034 23061
= 142 17
imp 656 89
imp 23063 23064
imp 23065 89
= 615 6
imp 23067 89
all 23068
imp 23069 89
* 208 142
+ 23071 127
= 23072 772
imp 23073 89
imp 23070 23074
imp 23075 89
* 208 17
+ 23077 5
= 23078 772
imp 23079 89
imp 188 23080
imp 23081 89
= 128 480
imp 23083 89
all 23084
imp 23085 89
= 18215 127
imp 23087 89
all 23088
imp 23089 89
= 8 772
imp 23091 89
all 23092
imp 23093 89
imp 23094 18267
imp 18223 23095
spec 229 142 6309
spec 23096 17 23097
= 636 183
imp 23099 89
all 23100
imp 23101 89
* 6 127
+ 23103 17
= 23104 870
+ 58 142
= 23106 870
imp 23107 1708
imp 23105 23108
imp 23102 23109
= 615 333
imp 23111 89
all 23112
imp 23113 89
* 183 5
+ 23115 127
= 23116 910
+ 1728 480
= 23118 910
imp 23119 219
imp 23117 23120
imp 23114 23121
all 23122
= 1339 614
imp 23124 89
all 23125
imp 23126 89
+ 20018 142
= 23128 1082
+ 338 17
= 23130 1082
imp 23131 219
imp 23129 23132
imp 23127 23133
all 23134
all 23135
= 622 1038
= 625 1038
imp 23138 219
imp 23137 23139
imp 620 23140
all 23141
all 23142
all 23143
= 622 1045
= 625 1045
imp 23146 219
imp 23145 23147
imp 620 23148
all 23149
all 23150
all 23151
all 23152
spec 634 772 6309
spec 23153 1 23154
spec 23144 5 23155
spec 23136 127 23156
spec 23123 17 23157
spec 23110 142 23158
mp 188 23159 6309
mp 23079 23160 6309
mp 23073 23161 6309
mp 23090 23098 23162
= 1339 183
imp 23164 89
all 23165
imp 23166 89
* 6 480
+ 23168 142
= 23169 870
+ 58 17
= 23171 870
imp 23172 23094
imp 23170 23173
imp 23167 23174
= 1017 333
imp 23176 89
all 23177
imp 23178 89
+ 23115 480
= 23180 910
+ 1728 127
= 23182 910
imp 23183 219
imp 23181 23184
imp 23179 23185
all 23186
= 2624 614
imp 23188 89
all 23189
imp 23190 89
+ 20018 772
= 23192 1082
imp 23193 23132
imp 23191 23194
all 23195
all 23196
spec 23144 127 23155
spec 23197 5 23198
spec 23187 142 23199
spec 23175 17 23200
mp 23070 23201 6309
mp 23073 23202 6309
mp 23079 23203 6309
mp 23086 23163 23204
mp 23063 6309 23205
+ 23071 5
= 23072 23207
+ 1 142
= 23209 42
imp 23210 23063
+ 1 480
= 23212 13
imp 23213 22876
all 23214
spec 46 127 6309
spec 23215 5 23216
spec 23211 23071 23217
= 23169 1
= 870 1
= 23104 23171
subst 1741 142 17 23205 19611
refl 23078
law 23223
subst 23221 17 142 23222 23224
= 1 23104
subst 23226 23078 772 6309 23224
subst 23220 23078 23207 23225 23227
subst 23219 772 23207 23228 6309
mp 23208 23218 23229
mp 656 23206 23230
intro 23231
intro 23232
mp 23079 6309 6309
intro 23234
intro 23235
mp 23081 6309 23236
intro 23237
dne 23238
mp 23079 23233 23239
intro 23240
mp 188 6309 6309
intro 23242
intro 23243
mp 23081 6309 23244
intro 23245
dne 23246
mp 188 23241 23247
intro 23248
+ 21332 17
= 23250 870
imp 23251 89
imp 22193 23252
imp 23253 89
subst 23254 480 208 6309 6309
mp 23082 23249 23255
intro 23256
mp 23073 6309 6309
intro 23258
intro 23259
mp 23075 6309 23260
intro 23261
dne 23262
mp 23073 23257 23263
intro 23264
mp 23070 6309 6309
intro 23266
intro 23267
mp 23075 6309 23268
intro 23269
dne 23270
mp 23070 23265 23271
intro 23272
= 1339 5
imp 23274 89
all 23275
imp 23276 89
+ 19499 142
= 23278 870
imp 23279 89
imp 23277 23280
imp 23281 89
subst 23282 480 208 6309 6309
mp 23076 23273 23283
mp 23066 6309 23284
intro 23285
gen 23286
mp 19605 23062 23287
intro 23288
dne 23289
intro 23290
intro 23291
gen 23292
gen 23293
gen 23294
gen 23295
gen 23296
gen 23297
mp 668 23033 23298
intro 23299
* 616 17
+ 23301 142
s 23302
+ 23303 1
= 23304 23302
imp 23305 89
all 23306
imp 23307 89
spec 196 622 6309
+ 1918 127
+ 23310 1
= 23311 23302
imp 23312 89
all 23313
imp 23314 89
= 23304 23310
imp 23316 89
all 23317
imp 23318 89
* 939 127
+ 23320 480
s 23321
+ 23322 1
+ 19976 142
= 23323 23324
imp 23325 89
all 23326
imp 23327 89
+ 23324 1
= 23329 5
imp 23330 89
all 23331
imp 23332 89
= 23323 5
imp 23334 89
all 23335
imp 23336 89
imp 23333 23337
imp 23328 23338
* 1391 142
+ 23340 772
s 23341
+ 23342 1
= 23343 17
imp 23344 89
all 23345
imp 23346 89
= 23343 5
imp 23348 89
all 23349
imp 23350 89
imp 123 23351
imp 23347 23352
all 23353
s 622
spec 140 23355 6309
spec 23354 625 23356
spec 23339 622 23357
+ 23301 616
+ 23359 1
= 23360 23310
imp 23361 89
all 23362
imp 23363 89
= 23304 23359
imp 23365 89
all 23366
imp 23367 89
+ 23320 939
= 23323 23369
imp 23370 89
all 23371
imp 23372 89
+ 23369 1
= 23374 5
imp 23375 89
all 23376
imp 23377 89
imp 23378 23337
imp 23373 23379
+ 621 614
spec 23354 23381 23356
spec 23380 625 23382
+ 23301 614
+ 23384 1
= 23385 23359
imp 23386 89
all 23387
imp 23388 89
= 23304 23384
imp 23390 89
all 23391
imp 23392 89
+ 23320 616
= 23323 23394
imp 23395 89
all 23396
imp 23397 89
+ 23394 1
= 23399 5
imp 23400 89
all 23401
imp 23402 89
imp 23403 23337
imp 23398 23404
+ 621 333
spec 23354 23406 23356
spec 23405 23381 23407
= 23355 23406
= 23303 1
imp 23410 23337
spec 125 23355 6309
spec 23411 23406 23412
= 1 23384
addS 621 127
law 23415
refl 23406
law 23417
subst 23414 23406 23355 23416 23418
mp 23409 23413 23419
mp 23393 23408 23420
+ 23301 1
= 23422 23301
imp 23423 89
all 23424
imp 23425 89
+ 23320 1
= 23427 23320
imp 23428 89
all 23429
imp 23430 89
+ 23320 5
= 23399 23432
imp 23433 89
all 23434
imp 23435 89
imp 23277 23436
imp 23431 23437
+ 23340 1
= 23439 23340
imp 23440 89
all 23441
imp 23442 89
+ 23340 17
+ 23444 1
+ 23340 5
= 23445 23446
imp 23447 89
all 23448
imp 23449 89
imp 123 23450
imp 23443 23451
all 23452
* 1469 480
+ 23454 1
= 23455 127
imp 23456 89
all 23457
imp 23458 89
+ 23454 17
+ 23460 1
= 23461 150
imp 23462 89
all 23463
imp 23464 89
imp 123 23465
imp 23459 23466
all 23467
all 23468
spec 159 621 6309
spec 23469 621 23470
spec 23453 333 23471
spec 23438 614 23472
spec 107 621 6309
mp 23426 23473 23474
mp 620 23475 6309
mp 23389 23421 23476
mp 23368 23383 23477
+ 1918 1
= 23479 23310
imp 23480 89
all 23481
imp 23482 89
= 23360 1918
imp 23484 89
all 23485
imp 23486 89
= 23374 19976
imp 23488 89
all 23489
imp 23490 89
+ 19976 1
= 23492 5
imp 23493 89
all 23494
imp 23495 89
imp 23496 23378
imp 23491 23497
+ 23340 1391
+ 23499 1
= 23500 17
imp 23501 89
all 23502
imp 23503 89
= 23500 5
imp 23505 89
all 23506
imp 23507 89
imp 123 23508
imp 23504 23509
all 23510
spec 140 23381 6309
spec 23511 624 23512
spec 23498 625 23513
* 616 183
+ 23515 1
= 23516 1918
imp 23517 89
all 23518
imp 23519 89
= 23360 23515
imp 23521 89
all 23522
imp 23523 89
* 939 333
= 23374 23525
imp 23526 89
all 23527
imp 23528 89
+ 23525 1
= 23530 5
imp 23531 89
all 23532
imp 23533 89
imp 23534 23378
imp 23529 23535
* 614 6
spec 23511 23537 23512
spec 23536 624 23538
= 23381 23537
= 23359 1
imp 23541 23378
spec 125 23381 6309
spec 23542 23537 23543
= 1 23515
mulS 614 5
law 23546
refl 23537
law 23548
subst 23545 23537 23381 23547 23549
mp 23540 23544 23550
mp 23524 23539 23551
= 1339 616
imp 23553 89
all 23554
imp 23555 89
= 23530 940
imp 23557 89
all 23558
imp 23559 89
imp 22193 23560
imp 7530 23561
* 1391 17
+ 23563 1
= 23564 2769
imp 23565 89
all 23566
imp 23567 89
imp 123 23568
imp 7534 23569
all 23570
= 3231 127
imp 23572 89
all 23573
imp 23574 89
* 1469 17
+ 23576 1
= 23577 163
imp 23578 89
all 23579
imp 23580 89
imp 123 23581
imp 23575 23582
all 23583
all 23584
spec 172 614 6309
spec 23585 614 23586
spec 23571 6 23587
spec 23562 1 23588
spec 107 614 6309
mp 23556 23589 23590
mp 201 23591 6309
mp 23520 23552 23592
mp 23487 23514 23593
= 625 625
spec 23481 17 6309
refl 625
law 23597
mp 23595 23596 23598
intro 23599
mp 23483 23594 23600
mp 23364 23478 23601
mp 23319 23358 23602
= 625 622
= 23310 1
imp 23605 23333
spec 125 625 6309
spec 23606 622 23607
= 1 23302
refl 622
law 23610
subst 23609 622 480 6309 23611
subst 23605 480 622 23612 6309
mp 23604 23608 23613
mp 23315 23603 23614
mp 23308 23309 23615
intro 23616
imp 219 89
spec 612 1 6309
spec 611 5 23619
mp 23618 23620 6309
mp 201 23617 23621
intro 23622
dne 23623
intro 23624
intro 23625
intro 23626
gen 23627
gen 23628
gen 23629
gen 23630
gen 23631
gen 23632
mp 635 23300 23633
intro 23634
imp 286 89
spec 225 1 6309
spec 224 5 23637
imp 136 89
imp 23639 1701
spec 221 5 6309
spec 23640 1 23641
mp 215 23642 6309
mp 219 23638 23643
imp 657 136
spec 125 5 6309
spec 23645 1 23646
subst 286 1 5 6309 20208
mp 119 23647 23648
mp 123 6309 23649
intro 23650
mp 23636 23644 23651
intro 23652
gen 23653
gen 23654
mp 613 23635 23655
intro 23656
= 356 142
imp 23658 89
imp 355 23659
imp 23660 89
imp 23661 89
all 23662
imp 23663 89
imp 23664 89
all 23665
imp 23666 89
imp 325 23667
spec 368 5 6309
spec 23668 1 23669
mp 206 6309 20219
intro 23671
mp 12892 20202 23672
mp 325 23670 23673
imp 22538 89
imp 694 206
imp 655 89
all 23677
imp 23678 89
imp 700 23679
imp 23680 89
imp 23676 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
spec 23684 5 6309
imp 588 22736
imp 655 22640
all 23689
imp 22746 22666
all 23691
all 23692
spec 599 127 6309
spec 23693 17 23694
spec 23690 5 23695
spec 23688 1 23696
mp 360 23697 6309
mp 595 23687 23698
intro 23699
mp 23686 6309 23700
intro 23701
gen 23702
mp 362 6309 23703
intro 23704
dne 23705
mp 23675 6309 23706
intro 23707
gen 23708
mp 365 23674 23709
intro 23710
dne 23711
mp 608 6309 23712
intro 23713
= 0 0
imp 206 23715
* 5 0
+ 23717 1
= 23718 17
imp 23719 89
imp 403 23720
imp 23721 89
imp 23722 89
all 23723
imp 23724 89
imp 325 23725
imp 23726 89
imp 23716 23727
imp 23728 89
spec 606 0 6309
intro 20218
mp 23716 6309 23731
spec 12893 1 12894
mp 325 23733 6309
mp 12891 23734 20209
intro 23735
dne 23736
intro 23737
mp 23726 23732 23738
intro 23739
mp 23729 23730 23740
intro 23741
mp 608 6309 23742
intro 23743
mp 207 23714 23744
intro 23745
dne 23746
gen 23747
gen 23748
mp 610 23657 23749
intro 23750
spec 12893 17 12894
= 321 183
imp 23753 89
all 23754
imp 23755 89
imp 201 325
imp 23756 23757
spec 12650 208 12651
spec 23758 17 23759
spec 23051 1 23052
mp 112 23761 20201
mp 331 23760 23762
mp 359 6309 22222
intro 23764
dne 23765
mp 355 23763 23766
mp 376 23752 23767
subst 371 17 0 6309 19494
mp 22206 23768 23769
intro 23770
dne 23771
intro 23772
mp 578 6309 23773
spec 589 1 6309
mp 360 23775 6309
intro 23776
intro 23777
mp 592 23774 23778
intro 23779
intro 23780
gen 23781
gen 23782
gen 23783
gen 23784
mp 600 23751 23785
intro 23786
+ 127 69
+ 0 70
= 23788 23789
imp 23790 89
all 23791
imp 23792 89
imp 23793 89
all 23794
imp 23795 89
spec 478 1 6309
spec 477 5 23797
+ 142 69
= 23799 23789
imp 23800 89
all 23801
imp 23802 89
imp 23803 89
all 23804
imp 23805 89
+ 142 70
= 23788 23807
imp 23808 89
all 23809
imp 23810 89
imp 23811 89
all 23812
imp 23813 89
+ 142 163
+ 480 246
= 23815 23816
imp 23817 89
all 23818
imp 23819 89
imp 23820 89
all 23821
imp 23822 89
+ 480 163
+ 17 246
= 23824 23825
imp 23826 89
all 23827
imp 23828 89
imp 23829 89
all 23830
imp 23831 89
= 23815 23825
imp 23833 89
all 23834
imp 23835 89
imp 23836 89
all 23837
imp 23838 89
imp 23832 23839
imp 23823 23840
+ 480 514
= 23842 526
imp 23843 89
all 23844
imp 23845 89
imp 23846 89
all 23847
imp 23848 89
= 23842 517
imp 23850 89
all 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
imp 524 23856
imp 23849 23857
all 23858
spec 512 1 6309
spec 511 5 23860
spec 23859 17 23861
spec 23841 0 23862
+ 127 70
= 23799 23864
imp 23865 89
all 23866
imp 23867 89
imp 23868 89
all 23869
imp 23870 89
= 468 23816
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
all 23876
imp 23877 89
imp 23832 23878
spec 536 1 6309
spec 535 17 23880
spec 23879 5 23881
= 70 480
imp 23883 89
all 23884
imp 23885 89
+ 480 2125
+ 17 2127
= 23887 23888
imp 23889 89
all 23890
imp 23891 89
imp 23892 89
all 23893
imp 23894 89
imp 23895 23832
imp 23886 23896
= 246 772
imp 23898 89
all 23899
imp 23900 89
+ 127 2192
+ 17 2194
= 23902 23903
imp 23904 89
all 23905
imp 23906 89
imp 23907 89
all 23908
imp 23909 89
imp 23910 524
imp 23901 23911
all 23912
spec 546 1 6309
spec 545 127 23914
spec 23913 17 23915
spec 23897 5 23916
mp 560 6309 6309
intro 23918
intro 23919
mp 562 6309 23920
intro 23921
dne 23922
mp 427 6309 6309
intro 23924
intro 23925
mp 559 23923 23926
intro 23927
dne 23928
mp 427 23917 23929
mp 491 23930 6309
mp 23871 23882 23931
mp 23814 23863 23932
spec 549 1 6309
spec 548 17 23934
mp 268 6309 6309
intro 23936
intro 23937
mp 562 6309 23938
intro 23939
dne 23940
mp 268 23935 23941
mp 23806 23933 23942
mp 23796 23798 23943
mp 285 6309 23944
mp 427 6309 23929
imp 554 20230
all 23947
imp 23948 89
imp 23886 23949
imp 23950 89
imp 23951 89
imp 21467 23952
mp 23951 6309 6309
intro 23954
intro 23955
mp 23953 6309 23956
intro 23957
dne 23958
mp 23948 6309 6309
intro 23960
intro 23961
mp 23950 23959 23962
intro 23963
dne 23964
spec 23947 1 23965
+ 480 69
= 23967 23789
imp 23968 89
all 23969
imp 23970 89
imp 23971 89
all 23972
imp 23973 89
spec 477 127 23797
= 23967 23807
imp 23976 89
all 23977
imp 23978 89
imp 23979 89
all 23980
imp 23981 89
+ 772 163
= 23983 23816
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
all 23988
imp 23989 89
= 23983 23825
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
imp 23832 23997
imp 23990 23998
+ 870 514
= 24000 526
imp 24001 89
all 24002
imp 24003 89
imp 24004 89
all 24005
imp 24006 89
= 24000 517
imp 24008 89
all 24009
imp 24010 89
imp 24011 89
all 24012
imp 24013 89
imp 524 24014
imp 24007 24015
all 24016
spec 511 127 23860
spec 24017 17 24018
spec 23999 0 24019
+ 480 70
= 23799 24021
imp 24022 89
all 24023
imp 24024 89
imp 24025 89
all 24026
imp 24027 89
spec 23879 127 23881
= 70 772
imp 24030 89
all 24031
imp 24032 89
= 22422 23903
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
all 24038
imp 24039 89
imp 24040 23832
imp 24033 24041
= 246 870
imp 24043 89
all 24044
imp 24045 89
+ 127 2831
+ 17 1888
= 24047 24048
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
imp 24055 524
imp 24046 24056
all 24057
spec 545 142 23914
spec 24058 17 24059
spec 24042 127 24060
mp 554 24061 6309
+ 142 2127
= 23887 24063
imp 24064 89
all 24065
imp 24066 89
imp 24067 89
all 24068
imp 24069 89
+ 772 2192
= 24071 23903
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
all 24076
imp 24077 89
+ 772 2194
= 2193 24079
imp 24080 89
all 24081
imp 24082 89
imp 24083 89
all 24084
imp 24085 89
imp 24078 24086
= 2832 22443
imp 24088 89
all 24089
imp 24090 89
imp 24091 89
all 24092
imp 24093 89
imp 24055 24094
all 24095
spec 536 142 6309
spec 24096 127 24097
spec 24087 17 24098
mp 24070 24099 6309
mp 22419 24062 24100
mp 24028 24029 24101
mp 23982 24020 24102
mp 268 23935 6309
mp 23806 24103 24104
mp 23974 23975 24105
mp 427 23966 24106
mp 554 24107 6309
intro 24108
intro 24109
gen 24110
mp 565 23946 24111
intro 24112
mp 568 23945 24113
intro 24114
intro 24115
intro 24116
gen 24117
gen 24118
gen 24119
gen 24120
mp 577 23787 24121
intro 24122
+ 0 516
= 515 24124
imp 24125 89
all 24126
imp 24127 89
imp 24128 89
all 24129
imp 24130 89
+ 17 22572
= 24132 469
imp 24133 89
all 24134
imp 24135 89
spec 24129 0 6309
+ 5 22565
= 24138 23789
spec 24134 1 6309
= 24132 1
+ 0 163
= 1 24142
= 24142 1
+ 0 20258
spec 3 20258 6309
= 24142 2
refl 23789
law 24148
subst 24147 70 20258 21453 24149
subst 24144 24145 20258 24146 24150
subst 24143 23789 20258 24151 24149
subst 20180 20258 23789 24152 21453
subst 21452 70 5 6309 21455
subst 657 70 23789 24153 24154
+ 5 0
add0 5
law 24157
= 24132 25
refl 24138
law 24160
subst 24159 22565 0 20211 24161
subst 24141 24156 5 24158 24162
subst 24141 5 23789 24155 24163
mp 24139 24140 24164
intro 24165
mp 24136 24137 24166
intro 24167
mp 24131 6309 24168
intro 24169
gen 24170
mp 295 6309 24171
intro 24172
dne 24173
intro 24174
gen 24175
gen 24176
mp 550 24123 24177
intro 24178
+ 127 2127
= 22411 24180
imp 24181 89
all 24182
imp 24183 89
imp 24184 89
all 24185
imp 24186 89
+ 142 2194
= 22422 24188
imp 24189 89
all 24190
imp 24191 89
imp 24192 89
all 24193
imp 24194 89
+ 772 2831
+ 480 1888
= 24196 24197
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
all 24202
imp 24203 89
* 870 583
+ 480 24205
= 24206 24188
imp 24207 89
all 24208
imp 24209 89
spec 24202 69 6309
* 772 69
+ 142 24212
+ 127 19754
= 24213 24214
spec 24208 70 6309
= 24206 1
* 19530 5
+ 142 24218
* 19545 17
+ 480 24220
= 24221 1
+ 480 19530
= 24223 1
= 22411 1
+ 127 19753
* 19545 5
+ 142 24227
= 24228 1
* 1 19654
+ 24230 127
* 870 163
+ 142 24232
= 1 24233
= 24233 1
+ 127 24230
= 143 23209
spec 15 127 6309
spec 24237 24230 24238
= 24233 143
= 24232 1
* 772 20258
* 870 21560
= 24243 1
* 1 19530
* 5 19545
= 24246 59
refl 24245
law 24248
subst 24247 19530 19654 19681 24249
* 13198 17
* 19727 1
* 5 2194
= 24252 24253
spec 85 772 19850
spec 24254 17 24255
* 2127 17
* 2192 127
= 24258 21332
spec 19663 1 19664
refl 24257
law 24261
subst 24259 2127 13198 24260 24262
= 1 24258
spec 19696 1 19697
spec 19758 17 24265
subst 24264 24257 24242 24266 24262
subst 24244 24257 24251 24263 24267
subst 24244 24251 24245 24256 24268
subst 24244 24245 24230 24250 24269
= 24232 2194
refl 19754
law 24272
subst 24271 70 20258 21453 24273
subst 24241 24242 24230 24270 24274
refl 24214
law 24276
subst 24240 19754 24230 24275 24277
subst 24235 24236 24231 24239 24278
subst 24234 24214 24231 24279 24277
= 24228 143
= 24227 1
* 19656 5
= 24283 1
* 17 13198
* 127 19727
= 24286 1
* 20258 772
spec 21971 772 21972
* 70 772
* 163 870
= 24291 19662
refl 24290
law 24293
subst 24292 70 20258 21453 24294
= 1 24291
spec 19739 772 21980
subst 24296 24290 24285 24297 24294
subst 24287 24290 24288 24295 24298
subst 24287 24288 24230 24289 24299
* 127 2192
= 24301 246
refl 19735
law 24303
subst 24302 2127 13198 24260 24304
spec 19671 1 19677
subst 24284 19735 24285 24305 24306
subst 24284 24285 24230 24300 24307
= 24227 64
refl 19753
law 24310
subst 24309 19530 19654 19681 24311
subst 24282 19734 24230 24308 24312
refl 24226
law 24314
subst 24281 19753 24230 24313 24315
subst 24229 24236 24231 24239 24316
subst 24229 24231 24214 24280 24317
+ 142 64
= 22411 24319
= 1 19545
refl 19530
law 24322
subst 24321 19530 480 6309 24323
refl 484
law 24325
subst 24320 480 19530 24324 24326
subst 24225 24226 24214 24318 24327
subst 24224 484 24214 24328 6309
+ 480 20258
= 24221 24330
refl 24219
law 24332
subst 24331 19530 480 6309 24333
subst 24222 482 24214 24329 24334
* 5 19654
+ 24336 142
= 1 24221
+ 142 24336
= 18215 23212
spec 15 142 6309
spec 24340 24336 24341
= 24221 18215
= 24220 1
* 19654 5
* 19656 17
= 24346 1
* 17 7675
* 17 870
* 127 24349
= 24350 1
* 1677 772
= 21964 21985
spec 19740 17 19741
spec 24353 772 24354
* 69 772
* 583 870
= 24357 19662
refl 24356
law 24359
subst 24358 69 1677 21335 24360
= 1 24357
= 749 21922
spec 19675 5 19676
spec 24363 772 24364
subst 24362 24356 24348 24365 24360
subst 24351 24356 24352 24361 24366
subst 24351 24352 24336 24355 24367
* 17 2125
* 870 17
* 127 24370
= 24371 246
spec 19663 5 19664
refl 24369
law 24374
subst 24372 2125 7675 24373 24375
spec 19671 5 19677
subst 24347 24369 24348 24376 24377
subst 24347 24348 24336 24368 24378
= 24220 20258
refl 24218
law 24381
subst 24380 19530 19654 19681 24382
subst 24344 24345 24336 24379 24383
subst 24343 24218 24336 24384 24333
subst 24222 24339 24337 24342 24385
subst 24338 24219 24337 24386 24333
= 24206 18215
= 24205 1
* 772 1677
* 870 796
= 24391 1
* 5 19530
* 17 19545
= 24394 70
refl 24393
law 24396
subst 24395 19530 19654 19681 24397
* 7675 17
* 24349 1
* 17 2194
= 24400 24401
spec 19740 772 19741
spec 24402 17 24403
* 2125 17
* 24370 127
= 24406 21332
refl 24405
law 24408
subst 24407 2125 7675 24373 24409
= 1 24406
* 24370 1
* 870 70
= 24412 24413
spec 19696 5 19697
spec 24414 17 24415
subst 24411 24405 24390 24416 24409
subst 24392 24405 24399 24410 24417
subst 24392 24399 24393 24404 24418
subst 24392 24393 24336 24398 24419
= 24205 2194
refl 24212
law 24422
subst 24421 69 1677 21335 24423
subst 24389 24390 24336 24420 24424
refl 24213
law 24426
subst 24388 24212 24336 24425 24427
subst 24217 24339 24337 24342 24428
subst 24217 24337 24219 24387 24429
subst 24217 24219 24214 24335 24430
mp 24215 24216 24431
intro 24432
mp 24210 24211 24433
intro 24434
mp 24204 6309 24435
intro 24436
gen 24437
mp 487 6309 24438
intro 24439
dne 24440
mp 24195 6309 24441
intro 24442
gen 24443
mp 490 6309 24444
intro 24445
dne 24446
mp 24187 6309 24447
intro 24448
gen 24449
mp 540 6309 24450
intro 24451
dne 24452
intro 24453
intro 24454
gen 24455
gen 24456
gen 24457
gen 24458
mp 547 24179 24459
intro 24460
spec 22417 1 6309
= 517 515
spec 22405 5 6309
+ 142 19497
= 1 24465
refl 515
law 24467
subst 24466 515 517 6309 24468
mp 24463 24464 24469
intro 24470
mp 22407 24462 24471
intro 24472
mp 22419 6309 24473
intro 24474
gen 24475
mp 520 6309 24476
intro 24477
dne 24478
mp 22410 6309 24479
intro 24480
gen 24481
mp 523 6309 24482
intro 24483
dne 24484
intro 24485
gen 24486
gen 24487
gen 24488
mp 537 24461 24489
intro 24490
= 23887 24180
imp 24492 89
all 24493
imp 24494 89
imp 24495 89
all 24496
imp 24497 89
= 24071 24188
imp 24499 89
all 24500
imp 24501 89
imp 24502 89
all 24503
imp 24504 89
+ 870 2831
= 24506 24197
imp 24507 89
all 24508
imp 24509 89
imp 24510 89
all 24511
imp 24512 89
+ 910 3452
+ 772 2890
= 24514 24515
imp 24516 89
all 24517
imp 24518 89
imp 24519 89
all 24520
imp 24521 89
* 910 148
+ 870 24523
= 24524 24197
imp 24525 89
all 24526
imp 24527 89
spec 24520 150 6309
* 870 150
+ 772 24530
* 870 25
+ 142 24532
= 24531 24533
spec 24526 25 6309
= 24524 1
+ 772 19545
+ 24537 2192
* 910 142
+ 870 24539
+ 24540 19559
= 24541 1
+ 480 24370
+ 24543 2192
+ 772 22912
+ 24545 19559
= 24546 1
+ 22422 24370
+ 772 19559
+ 24549 22912
= 24550 1
+ 24188 24370
+ 480 2831
+ 24553 22912
= 24554 1
+ 24349 142
+ 19662 24556
* 910 150
+ 480 24558
= 1 24559
= 24559 1
+ 19662 24349
+ 142 24562
* 127 910
+ 19843 24564
+ 480 24565
= 24566 1
+ 142 24349
+ 19662 24568
+ 480 24564
+ 19843 24570
+ 19843 1
= 24571 24572
spec 24340 24349 24341
refl 24569
law 24575
subst 24573 24568 24556 24574 24576
+ 480 24572
+ 19843 18215
= 24578 24579
+ 772 8
+ 5 7565
= 24581 24582
all 24583
spec 34 142 6309
spec 24584 19662 24585
spec 24580 24349 24586
subst 24567 24569 24557 24577 24587
= 24559 18215
= 24558 1
* 870 42
+ 5 127
* 910 24592
= 24593 1
+ 2194 24370
+ 2831 22912
= 24596 1
+ 19662 24370
+ 19843 22912
= 24599 24572
spec 19769 17 19770
refl 24598
law 24602
subst 24600 24370 24349 24601 24603
+ 1 22912
= 24596 24605
refl 24595
law 24607
subst 24606 2194 19662 19869 24608
subst 24597 24598 24562 24604 24609
* 910 8
+ 2831 1888
= 24611 24612
* 1082 8
+ 3452 2890
= 24614 24615
all 24616
spec 74 870 6309
spec 24617 1 24618
spec 24613 17 24619
subst 24594 24595 24562 24610 24620
= 24558 1888
+ 1 127
= 128 24623
spec 15 17 6309
spec 24624 1 24625
refl 24532
law 24627
subst 24622 25 42 24626 24628
subst 24590 24591 24562 24621 24629
refl 24533
law 24631
subst 24589 24532 24562 24630 24632
subst 24561 24563 24557 24588 24633
subst 24560 24533 24557 24634 24632
+ 19662 142
+ 24636 24349
+ 19843 480
+ 24638 24564
= 24639 1
+ 24638 1
= 24641 24579
* 17 1082
+ 24643 5
+ 24644 1
+ 24643 8
= 24645 24646
all 24647
spec 23 19662 6309
spec 24648 142 24649
spec 24642 24349 24650
subst 24640 24569 24557 24577 24651
+ 24636 24370
+ 24638 22912
= 24654 24641
refl 24653
law 24656
subst 24655 24370 24349 24601 24657
= 24554 24605
= 24553 1
+ 142 19662
spec 24340 19662 24341
= 24553 18215
refl 24188
law 24664
subst 24663 2194 19662 19869 24665
subst 24660 24661 24636 24662 24666
refl 24552
law 24668
subst 24659 24188 24636 24667 24669
subst 24555 24653 24637 24658 24670
subst 24555 24637 24557 24652 24671
subst 24555 24557 24533 24635 24672
= 24550 24605
refl 24548
law 24675
subst 24674 22422 24188 6309 24676
subst 24551 24552 24533 24673 24677
+ 24349 480
+ 19727 24679
= 1 24550
+ 19727 480
+ 24682 24349
+ 19729 772
+ 24684 24564
= 24685 1
+ 480 24349
+ 19727 24687
+ 772 24564
+ 19729 24689
+ 19729 1
= 24690 24691
+ 1 772
= 7565 24693
spec 15 480 6309
spec 24694 24349 24695
refl 24688
law 24697
subst 24692 24687 24679 24696 24698
+ 24684 1
+ 19729 7565
= 24700 24701
* 127 1082
+ 24703 5
+ 24704 1
+ 24703 8
= 24705 24706
all 24707
spec 23 19727 6309
spec 24708 480 24709
spec 24702 24349 24710
subst 24686 24688 24680 24699 24711
+ 24682 24370
+ 24684 22912
= 24714 24700
refl 24713
law 24716
subst 24715 24370 24349 24601 24717
= 24549 1
+ 480 19727
spec 24694 19727 24695
= 24549 7565
refl 22422
law 24723
subst 24722 2192 19727 19771 24724
subst 24719 24720 24682 24721 24725
subst 24674 22422 24682 24726 24676
subst 24551 24713 24683 24718 24727
subst 24551 24683 24680 24712 24728
subst 24681 24548 24680 24729 24676
+ 24679 19727
+ 24564 772
+ 24732 19729
= 24733 1
+ 24349 24682
+ 24564 24691
+ 24564 1
+ 19729 24737
= 24736 24738
* 142 1082
+ 24740 8
+ 24740 1
+ 5 24742
= 24741 24743
all 24744
spec 34 24349 6309
spec 24745 19727 24746
spec 24739 480 24747
+ 24349 24720
+ 772 19729
+ 24564 24750
= 24751 24737
refl 24749
law 24753
subst 24752 24720 24682 24721 24754
+ 24732 1
+ 24564 7565
= 24756 24757
+ 24740 5
+ 24759 1
= 24760 24741
all 24761
spec 23 24349 6309
spec 24762 480 24763
spec 24758 19727 24764
subst 24734 24749 24735 24755 24765
subst 24734 24735 24680 24748 24766
+ 24679 2192
+ 24732 19559
= 24769 24756
refl 24768
law 24771
subst 24770 2192 19727 19771 24772
+ 1 19559
= 24546 24774
= 24545 1
= 24545 7565
refl 24543
law 24778
subst 24777 24370 24349 24601 24779
subst 24776 24687 24679 24696 24780
refl 24544
law 24782
subst 24775 24543 24679 24781 24783
subst 24547 24768 24731 24773 24784
subst 24547 24731 24680 24767 24785
subst 24547 24680 24548 24730 24786
subst 24547 24548 24533 24678 24787
= 24541 24774
refl 24538
law 24790
subst 24789 24537 24543 6309 24791
subst 24542 24544 24533 24788 24792
+ 19656 772
+ 19727 24794
= 1 24541
+ 24794 19727
* 142 910
+ 24798 870
+ 24799 19729
= 24800 1
+ 19727 772
+ 19656 24802
+ 24798 24691
+ 24798 1
+ 19729 24805
= 24804 24806
* 480 1082
+ 24808 8
+ 24808 1
+ 5 24810
= 24809 24811
all 24812
spec 34 19656 6309
spec 24813 19727 24814
spec 24807 772 24815
+ 772 19727
+ 19656 24817
+ 870 19729
+ 24798 24819
= 24820 24805
+ 1 870
= 1190 24822
spec 15 772 6309
spec 24823 19727 24824
refl 24818
law 24826
subst 24821 24817 24802 24825 24827
+ 24799 1
+ 24798 1190
= 24829 24830
+ 24808 5
+ 24832 1
= 24833 24809
all 24834
spec 23 19656 6309
spec 24835 772 24836
spec 24831 19727 24837
subst 24801 24818 24803 24828 24838
subst 24801 24803 24795 24816 24839
+ 24794 2192
+ 24799 19559
= 24842 24829
refl 24841
law 24844
subst 24843 2192 19727 19771 24845
= 24540 1
+ 772 19656
spec 24823 19656 24824
= 24540 1190
spec 19769 127 19770
refl 24537
law 24852
subst 24850 19545 19656 24851 24853
subst 24847 24848 24794 24849 24854
subst 24789 24537 24794 24855 24791
subst 24542 24841 24797 24846 24856
subst 24542 24797 24795 24840 24857
subst 24796 24538 24795 24858 24791
+ 19727 19656
+ 772 24860
+ 19729 24798
+ 870 24862
= 24863 1
+ 19727 24848
+ 870 24798
+ 19729 24866
= 24867 24691
refl 24865
law 24869
subst 24868 24848 24794 24849 24870
+ 870 24691
+ 19729 1190
= 24872 24873
+ 910 8
+ 5 1825
= 24875 24876
all 24877
spec 34 772 6309
spec 24878 19727 24879
spec 24874 19656 24880
subst 24864 24865 24795 24871 24881
= 24524 1190
= 24523 1
* 870 24592
+ 17 142
* 910 24886
= 24887 1
+ 2192 19545
+ 19559 24539
= 24890 1
+ 19727 19545
+ 19729 24539
= 24893 24691
refl 24892
law 24895
subst 24894 19545 19656 24851 24896
+ 1 24539
= 24890 24898
refl 24889
law 24900
subst 24899 2192 19727 19771 24901
subst 24891 24892 24860 24897 24902
* 910 25
+ 19559 1888
= 24904 24905
spec 24617 5 24618
spec 24906 127 24907
subst 24888 24889 24860 24903 24908
= 24523 1888
spec 24237 5 24238
refl 24530
law 24912
subst 24910 150 24592 24911 24913
subst 24884 24885 24860 24909 24914
refl 24531
law 24916
subst 24883 24530 24860 24915 24917
subst 24536 24861 24795 24882 24918
subst 24536 24795 24538 24859 24919
subst 24536 24538 24533 24793 24920
mp 24534 24535 24921
intro 24922
mp 24528 24529 24923
intro 24924
mp 24522 6309 24925
intro 24926
gen 24927
mp 24191 6309 24928
intro 24929
dne 24930
mp 24513 6309 24931
intro 24932
gen 24933
mp 24194 6309 24934
intro 24935
dne 24936
mp 24505 6309 24937
intro 24938
gen 24939
mp 487 6309 24940
intro 24941
dne 24942
mp 24498 6309 24943
intro 24944
gen 24945
mp 490 6309 24946
intro 24947
dne 24948
intro 24949
intro 24950
gen 24951
gen 24952
gen 24953
gen 24954
mp 513 24491 24955
intro 24956
+ 127 161
= 516 24958
imp 24959 89
all 24960
imp 24961 89
= 516 161
imp 24963 89
all 24964
imp 24965 89
+ 142 5
= 483 24967
imp 24968 89
all 24969
imp 24970 89
imp 24971 19478
imp 19492 24972
= 2127 18
imp 24974 89
all 24975
imp 24976 89
imp 24977 3475
imp 19906 24978
all 24979
spec 466 127 6309
spec 24980 17 24981
spec 24973 163 24982
= 163 163
spec 24964 5 6309
refl 163
law 24986
mp 24984 24985 24987
intro 24988
mp 24966 24983 24989
= 246 468
spec 24960 1 6309
= 514 1
= 1 24958
refl 468
law 24995
subst 24994 468 469 6309 24996
+ 0 514
= 1 24998
= 24998 1
+ 0 21332
spec 3 21332 6309
= 24998 2
refl 469
law 25004
subst 25003 246 21332 21950 25005
subst 25000 25001 21332 25002 25006
subst 24999 469 21332 25007 25005
subst 24993 21332 469 25008 21950
subst 24993 469 468 24997 25009
mp 24991 24992 25010
intro 25011
mp 24962 24990 25012
mp 541 6309 25013
intro 25014
gen 25015
mp 472 6309 25016
intro 25017
dne 25018
mp 250 6309 25019
intro 25020
gen 25021
mp 475 6309 25022
intro 25023
dne 25024
intro 25025
gen 25026
gen 25027
mp 479 24957 25028
intro 25029
+ 5 17
= 246 25031
imp 25032 89
all 25033
imp 25034 89
= 516 18
imp 25036 89
all 25037
imp 25038 89
imp 25039 21614
imp 2216 25040
= 483 18
imp 25042 89
all 25043
imp 25044 89
imp 25045 19492
imp 21620 25046
all 25047
spec 461 17 6309
spec 25048 1 25049
spec 25041 5 25050
mp 457 25051 6309
spec 22699 1 22700
subst 21614 8 13 25053 6309
mp 25035 25052 25054
intro 25055
intro 25056
gen 25057
gen 25058
gen 25059
mp 467 25030 25060
intro 25061
= 516 1071
imp 25063 89
all 25064
+ 1408 1
= 25066 142
imp 25067 89
all 25068
imp 25069 89
spec 102 142 6309
subst 19906 0 17 23769 25071
intro 25072
= 128 0
imp 25074 89
all 25075
imp 25076 89
spec 309 17 6309
+ 127 142
+ 25079 1
+ 0 142
= 25080 25081
imp 25082 89
all 25083
imp 25084 89
+ 24967 1
+ 0 5
= 25086 25087
imp 25088 89
all 25089
imp 25090 89
= 143 0
imp 25092 89
all 25093
imp 25094 89
imp 25091 25095
+ 480 5
+ 25097 1
= 25098 18
imp 25099 89
all 25100
imp 25101 89
= 18215 17
imp 25103 89
all 25104
imp 25105 89
imp 25102 25106
all 25107
spec 181 17 6309
spec 25108 0 25109
spec 25096 127 25110
= 25066 25081
imp 25112 89
all 25113
imp 25114 89
= 25080 1408
imp 25116 89
all 25117
imp 25118 89
+ 142 480
+ 25120 1
+ 480 142
= 25121 25122
imp 25123 89
all 25124
imp 25125 89
+ 25122 1
= 25127 5
imp 25128 89
all 25129
imp 25130 89
= 25121 5
imp 25132 89
all 25133
imp 25134 89
imp 25131 25135
imp 25126 25136
+ 0 127
+ 480 772
+ 25139 1
= 25140 17
imp 25141 89
all 25142
imp 25143 89
= 25140 5
imp 25145 89
all 25146
imp 25147 89
imp 123 25148
imp 25144 25149
all 25150
+ 17 127
spec 140 25152 6309
spec 25151 1071 25153
spec 25137 25138 25154
= 25152 1071
= 25079 1
imp 25157 25135
spec 125 25152 6309
spec 25158 1071 25159
= 1 1408
spec 24237 17 24238
refl 1071
law 25163
subst 25161 1071 25152 25162 25164
mp 25156 25160 25165
mp 25119 25155 25166
= 143 25081
imp 25168 89
all 25169
imp 25170 89
= 25127 480
imp 25172 89
all 25173
imp 25174 89
imp 20038 25131
imp 25175 25176
+ 772 480
+ 25178 1
= 25179 17
imp 25180 89
all 25181
imp 25182 89
= 25179 5
imp 25184 89
all 25185
imp 25186 89
imp 123 25187
imp 25183 25188
all 25189
spec 140 1071 6309
spec 25190 127 25191
spec 25177 25138 25192
mp 25070 25193 6309
= 127 25138
= 142 1
imp 25196 20038
spec 125 127 6309
spec 25197 25138 25198
= 1 25081
spec 3 127 6309
refl 25138
law 25202
subst 25200 25138 127 25201 25203
mp 25195 25199 25204
mp 25171 25194 25205
mp 25115 25167 25206
mp 25085 25111 25207
mp 25077 25078 25208
mp 370 25073 25209
intro 25210
= 22848 142
imp 25212 89
all 25213
imp 25214 89
= 25066 481
imp 25216 89
all 25217
imp 25218 89
= 25127 19530
imp 25220 89
all 25221
imp 25222 89
+ 19530 1
= 25224 5
imp 25225 89
all 25226
imp 25227 89
imp 25228 25131
imp 25223 25229
spec 25190 516 25191
spec 25230 127 25231
= 1071 516
= 1408 1
imp 25234 25131
spec 125 1071 6309
spec 25235 516 25236
= 1 481
refl 516
law 25239
subst 25238 516 1071 6309 25240
mp 25233 25237 25241
mp 25219 25232 25242
= 22629 142
imp 25244 89
all 25245
imp 25246 89
= 22848 19497
imp 25248 89
all 25249
imp 25250 89
= 25224 19644
imp 25252 89
all 25253
imp 25254 89
+ 19644 1
= 25256 5
imp 25257 89
all 25258
imp 25259 89
imp 25260 25228
imp 25255 25261
+ 19545 1
= 25263 17
imp 25264 89
all 25265
imp 25266 89
= 25263 5
imp 25268 89
all 25269
imp 25270 89
imp 123 25271
imp 25267 25272
all 25273
spec 140 516 6309
spec 25274 514 25275
spec 25262 127 25276
= 7565 772
imp 25278 89
all 25279
imp 25280 89
= 25224 2125
imp 25282 89
all 25283
imp 25284 89
imp 123 25285
imp 25281 25286
= 1190 870
imp 25288 89
all 25289
imp 25290 89
+ 24370 1
= 25292 2192
imp 25293 89
all 25294
imp 25295 89
imp 123 25296
imp 25291 25297
all 25298
= 1825 127
imp 25300 89
all 25301
imp 25302 89
+ 19559 1
= 25304 163
imp 25305 89
all 25306
imp 25307 89
imp 123 25308
imp 25303 25309
all 25310
all 25311
spec 172 142 6309
spec 25312 142 25313
spec 25299 1 25314
spec 25287 5 25315
mp 18312 25316 18339
mp 219 25317 23643
mp 25251 25277 25318
= 514 127
= 19497 1
imp 25321 25260
spec 125 514 6309
spec 25322 127 25323
mp 25320 25324 6309
mp 25247 25319 25325
mp 25215 25243 25326
mp 25070 25211 25327
mp 2864 6309 25328
intro 25329
= 2127 142
imp 25331 89
all 25332
imp 25333 89
spec 25332 1 6309
= 22403 1408
+ 1 2125
= 25337 23209
= 2125 142
imp 25338 25339
+ 1 24370
= 25341 13
= 24370 5
imp 25342 25343
all 25344
spec 46 483 6309
spec 25345 127 25346
spec 25340 142 25347
= 23887 1
+ 19497 483
+ 19644 2125
= 25351 1
* 480 25
* 772 150
= 25354 1
= 25354 2127
refl 25353
law 25357
subst 25356 25 5 6309 25358
subst 25355 481 1408 6309 25359
= 1 25354
* 772 128
+ 19644 2127
= 25362 25363
spec 13225 17 13226
spec 25364 1 25365
subst 25361 25353 25350 25366 25358
subst 25352 25353 1408 25360 25367
= 23887 25337
subst 19714 19497 142 6309 19716
refl 22403
law 25371
subst 25369 142 19497 25370 25372
subst 25349 25350 1408 25368 25373
mp 25336 25348 25374
mp 2861 25335 25375
intro 25376
mp 25334 6309 25377
intro 25378
gen 25379
mp 122 6309 25380
intro 25381
dne 25382
mp 2864 6309 25383
intro 25384
mp 215 25330 25385
intro 25386
dne 25387
mp 2864 6309 25388
intro 25389
gen 25390
mp 25065 6309 25391
intro 25392
dne 25393
mp 2216 6309 25394
intro 25395
gen 25396
mp 249 6309 25397
intro 25398
dne 25399
intro 25400
intro 25401
gen 25402
gen 25403
gen 25404
mp 462 25062 25405
intro 25406
mp 433 6309 6309
intro 25408
intro 25409
mp 435 6309 25410
intro 25411
dne 25412
mp 285 6309 6309
intro 25414
intro 25415
mp 432 25413 25416
intro 25417
dne 25418
mp 285 6309 25419
mp 435 6309 23938
intro 25421
dne 25422
mp 268 6309 25423
imp 427 268
imp 554 25425
all 25426
imp 25427 89
imp 21347 25428
imp 25429 89
imp 25430 89
imp 21467 25431
mp 25430 6309 6309
intro 25433
intro 25434
mp 25432 6309 25435
intro 25436
dne 25437
mp 25427 6309 6309
intro 25439
intro 25440
mp 25429 25438 25441
intro 25442
dne 25443
spec 25426 1 25444
mp 427 25445 6309
mp 268 25446 6309
intro 25447
intro 25448
gen 25449
mp 439 25424 25450
intro 25451
mp 442 25420 25452
intro 25453
intro 25454
gen 25455
gen 25456
gen 25457
mp 449 25407 25458
intro 25459
+ 17 51
+ 25461 1
+ 5 51
= 25462 25463
imp 25464 89
all 25465
imp 25466 89
= 25086 18
imp 25468 89
all 25469
imp 25470 89
= 143 17
imp 25472 89
all 25473
imp 25474 89
imp 25471 25475
all 25476
spec 181 5 6309
spec 25477 1 25478
spec 179 51 25479
= 184 25463
imp 25481 89
all 25482
imp 25483 89
= 25462 183
imp 25485 89
all 25486
imp 25487 89
+ 127 51
+ 25489 1
= 25490 333
imp 25491 89
all 25492
imp 25493 89
= 25490 5
imp 25495 89
all 25496
imp 25497 89
imp 22193 25498
imp 25494 25499
+ 1 51
+ 142 51
+ 25502 1
= 25503 17
imp 25504 89
all 25505
imp 25506 89
= 25503 5
imp 25508 89
all 25509
imp 25510 89
imp 123 25511
imp 25507 25512
all 25513
spec 140 25463 6309
spec 25514 6 25515
spec 25500 25501 25516
= 25463 6
= 25461 1
imp 25519 25498
spec 125 25463 6309
spec 25520 6 25521
= 1 183
= 183 1
spec 22699 51 22700
= 1 25461
s 24156
+ 17 0
s 25528
= 25529 208
refl 25527
law 25531
subst 25530 24156 5 24158 25532
addS 5 0
law 25534
subst 25519 25527 6 25533 25535
refl 25463
law 25537
subst 25526 25463 6 25536 25538
subst 25524 25463 13141 25525 25539
refl 6
law 25541
subst 25523 6 13141 25540 25542
subst 25519 13141 6 25543 25525
mp 25518 25522 25544
mp 25488 25517 25545
= 7 25463
imp 25547 89
all 25548
imp 25549 89
imp 201 22193
imp 23102 25551
= 615 17
imp 25553 89
all 25554
imp 25555 89
imp 123 23046
imp 25556 25557
all 25558
spec 140 6 6309
spec 25559 208 25560
spec 25552 25501 25561
mp 188 25562 6309
= 208 25501
= 6 1
imp 25565 201
spec 125 208 6309
spec 25566 25501 25567
= 1 25463
spec 15 1 6309
spec 14 51 25570
refl 25501
law 25572
subst 25569 25501 321 25571 25573
= 25463 1
+ 1 0
s 25576
= 25527 208
add0 1
law 25579
refl 25577
law 25581
subst 25578 25576 1 25580 25582
addS 1 0
law 25584
subst 25575 25577 208 25583 25585
subst 25569 25501 208 25586 25573
subst 25565 25501 321 25571 25587
subst 25565 321 25501 25574 25588
mp 25564 25568 25589
mp 25550 25563 25590
mp 25484 25546 25591
mp 25467 25480 25592
intro 25593
gen 25594
gen 25595
mp 423 25460 25596
intro 25597
imp 388 89
all 25599
imp 25600 89
imp 22626 89
all 25602
imp 25603 89
spec 25602 1 6309
imp 588 22626
imp 655 22652
all 25607
imp 22746 22678
all 25609
all 25610
spec 392 127 6309
spec 25611 17 25612
spec 25608 5 25613
spec 25606 1 25614
mp 360 25615 6309
mp 388 25605 25616
intro 25617
mp 25604 6309 25618
intro 25619
gen 25620
mp 362 6309 25621
intro 25622
dne 25623
mp 25601 6309 25624
intro 25625
gen 25626
mp 365 23674 25627
intro 25628
dne 25629
mp 418 6309 25630
intro 25631
= 5 5
imp 206 25633
+ 59 17
= 25635 17
imp 25636 89
all 25637
imp 25638 89
imp 25639 89
imp 201 25640
imp 25641 89
imp 325 25642
imp 25643 89
imp 25634 25644
imp 25645 89
spec 416 5 6309
intro 20185
mp 25634 6309 25648
mp 25643 25649 23738
intro 25650
mp 25646 25647 25651
intro 25652
mp 418 6309 25653
intro 25654
mp 207 25632 25655
intro 25656
dne 25657
gen 25658
gen 25659
mp 420 25598 25660
intro 25661
mp 372 6309 23773
mp 355 6309 23766
spec 379 5 6309
mp 359 6309 22761
intro 25666
dne 25667
mp 357 25665 25668
intro 25669
mp 381 25664 25670
intro 25671
intro 25672
mp 385 25663 25673
intro 25674
intro 25675
gen 25676
gen 25677
gen 25678
gen 25679
mp 393 25662 25680
intro 25681
spec 326 1 6309
mp 325 25683 6309
imp 22532 89
all 25685
imp 25686 89
imp 22545 89
all 25688
imp 25689 89
subst 271 5 208 6309 20185
= 7 183
imp 25692 89
all 25693
imp 25694 89
+ 1728 5
= 25696 142
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
imp 25695 25701
imp 25702 89
imp 25703 89
all 25704
spec 350 1 6309
spec 349 17 25706
+ 20018 1
= 25708 480
imp 25709 89
imp 20056 25710
imp 25711 89
imp 25712 89
all 25713
imp 25714 89
imp 25715 89
all 25716
imp 25717 89
= 7 616
imp 25719 89
all 25720
imp 25721 89
+ 621 1
= 25723 772
imp 25724 89
imp 25722 25725
imp 25726 89
imp 25727 89
all 25728
imp 25729 89
imp 25730 89
all 25731
imp 25732 89
spec 25731 1 6309
= 184 333
imp 25735 89
all 25736
imp 25737 89
imp 25738 25698
imp 25739 89
spec 25713 5 6309
mp 25738 6309 6309
mp 25697 25742 6309
intro 25743
mp 25740 25741 25744
intro 25745
mp 25715 25734 25746
intro 25747
mp 25733 6309 25748
intro 25749
gen 25750
mp 25699 6309 25751
intro 25752
dne 25753
intro 25754
mp 25700 6309 6309
intro 25756
intro 25757
mp 25702 6309 25758
intro 25759
dne 25760
mp 25700 25755 25761
intro 25762
mp 25695 6309 6309
intro 25764
intro 25765
mp 25702 6309 25766
intro 25767
dne 25768
mp 25695 25763 25769
intro 25770
mp 25703 25771 6309
mp 25718 6309 25772
intro 25773
gen 25774
mp 25705 25707 25775
intro 25776
dne 25777
subst 25690 208 5 25691 25778
mp 25687 6309 25779
intro 25780
gen 25781
mp 211 25684 25782
intro 25783
dne 25784
intro 25785
gen 25786
gen 25787
mp 369 25682 25788
intro 25789
= 339 183
imp 25791 89
all 25792
imp 25793 89
imp 25794 89
imp 337 25795
imp 25796 89
imp 25797 89
all 25798
imp 25799 89
imp 349 25800
all 25801
= 25696 0
imp 25803 89
all 25804
imp 25805 89
imp 25806 89
imp 25695 25807
imp 25808 89
imp 25809 89
all 25810
imp 25811 89
ind 349
+ 58 0
= 25814 0
imp 25815 89
all 25816
imp 25817 89
imp 25818 89
imp 331 25819
imp 25820 89
spec 25810 0 6309
spec 331 1 6309
mp 331 6309 25823
* 208 0
+ 25825 0
= 25826 0
spec 25816 0 6309
* 6 0
+ 25829 0
= 25830 1
mul0 208
law 25832
add0 25825
law 25834
subst 25831 25825 0 25833 25835
mp 25827 25828 25836
intro 25837
mp 25818 25824 25838
intro 25839
mp 25821 25822 25840
intro 25841
mp 25812 25813 25842
+ 624 5
= 25844 333
imp 25845 89
all 25846
imp 25847 89
imp 25848 89
imp 20056 25849
imp 25850 89
imp 25851 89
all 25852
imp 25853 89
mp 343 6309 6309
intro 25855
intro 25856
mp 345 6309 25857
intro 25858
dne 25859
+ 20267 5
= 25861 614
imp 25862 89
all 25863
imp 25864 89
imp 25865 89
imp 25722 25866
imp 25867 89
imp 25868 89
all 25869
imp 25870 89
= 6 333
imp 25872 89
+ 919 1
= 25874 614
imp 25875 89
all 25876
imp 25877 89
+ 624 183
= 25879 333
imp 25880 89
all 25881
imp 25882 89
imp 25883 89
imp 25878 25884
imp 25885 89
spec 25869 6 6309
= 184 614
imp 25888 89
all 25889
imp 25890 89
imp 25524 89
+ 1055 1
= 25893 5
imp 25894 89
all 25895
imp 25896 89
imp 25892 25897
imp 22193 25898
spec 225 6 6309
spec 25899 333 25900
mp 25891 25901 6309
mp 25873 25902 6309
mp 25878 6309 25903
+ 338 6
= 25905 183
spec 25881 1 6309
+ 621 183
= 25908 1
s 339
+ 621 17
s 25911
= 25912 208
refl 25910
law 25914
subst 25913 339 17 6309 25915
addS 338 5
law 25917
subst 25909 25910 183 25916 25918
mp 25906 25907 25919
intro 25920
mp 25883 25904 25921
intro 25922
mp 25886 25887 25923
intro 25924
mp 25871 6309 25925
intro 25926
+ 624 0
= 25928 333
imp 25929 89
all 25930
imp 25931 89
imp 25932 89
imp 23042 25933
imp 25934 89
spec 25869 0 6309
spec 331 127 6309
mp 23042 6309 25937
* 333 208
+ 25939 0
= 25940 183
spec 25930 208 6309
+ 23537 0
= 25943 1
+ 338 333
= 23381 1
+ 64 1
+ 64 183
= 25947 25948
subst 25523 6 333 6309 25542
refl 333
law 25951
subst 1448 333 6 25950 25952
+ 58 6
refl 25954
law 25955
subst 25949 6 333 25953 25956
subst 25946 25905 183 25919 25957
mulS 333 1
law 25959
add0 25939
law 25961
subst 25944 25939 25945 25960 25962
subst 25944 25945 183 25958 25963
mp 25941 25942 25964
intro 25965
mp 25932 25938 25966
intro 25967
mp 25935 25936 25968
intro 25969
mp 25871 6309 25970
intro 25971
mp 25873 25927 25972
intro 25973
dne 25974
mp 25871 6309 25975
intro 25976
gen 25977
mp 342 25860 25978
intro 25979
dne 25980
intro 25981
mp 337 6309 6309
intro 25983
intro 25984
mp 345 6309 25985
intro 25986
dne 25987
mp 337 25982 25988
mp 25854 6309 25989
intro 25990
gen 25991
mp 348 6309 25992
intro 25993
dne 25994
intro 25995
gen 25996
mp 25802 25843 25997
gen 25998
mp 351 25790 25999
intro 26000
gen 23762
mp 332 26001 26002
intro 26003
spec 213 1 6309
mp 207 26005 23736
intro 26006
gen 26007
mp 327 26004 26008
intro 26009
mp 102 6309 21785
spec 92 1 6309
mp 92 6309 26012
intro 6309
intro 26014
gen 26015
mp 313 26013 26016
intro 26017
mp 316 26011 26018
intro 26019
gen 26020
mp 320 26010 26021
intro 26022
spec 229 1 6309
spec 228 0 26024
mp 308 26025 6309
mp 112 26026 20201
intro 26027
gen 26028
mp 310 26023 26029
intro 26030
= 5 51
imp 26032 89
mp 289 6309 6309
intro 26034
intro 26035
mp 291 6309 26036
intro 26037
dne 26038
spec 288 5 26039
mp 296 26040 6309
= 51 5
imp 21263 89
imp 281 26043
spec 204 51 6309
spec 26044 5 26045
mp 264 6309 6309
intro 26047
intro 26048
mp 276 6309 26049
intro 26050
dne 26051
mp 264 26046 26052
subst 271 5 51 6309 20185
mp 26042 26053 26054
intro 26055
mp 26033 26041 26056
intro 26057
mp 297 6309 26058
mp 298 26059 21510
intro 26060
intro 26061
intro 26062
gen 26063
gen 26064
mp 305 26031 26065
intro 26066
= 516 583
imp 26068 89
all 26069
imp 26070 89
* 127 64
= 26072 69
spec 26069 64 6309
* 142 1677
= 26075 1
* 246 5
* 514 17
= 26078 20258
refl 26077
law 26080
subst 26079 246 17 6309 26081
= 1 26078
spec 19674 5 21955
subst 26083 26077 26072 26084 26081
subst 26076 26077 69 26082 26085
mp 26073 26074 26086
intro 26087
mp 26071 6309 26088
intro 26089
gen 26090
mp 249 6309 26091
intro 26092
dne 26093
intro 26094
gen 26095
gen 26096
gen 26097
mp 258 26067 26098
intro 26099
imp 132 89
= 236 235
= 128 142
imp 26103 89
all 26104
imp 26105 89
= 235 21812
imp 26107 22242
imp 26106 26108
= 21812 236
imp 26110 656
imp 25475 26111
all 26112
spec 241 5 6309
spec 26113 17 26114
spec 26109 1 26115
imp 22183 89
imp 26117 1708
spec 221 17 6309
spec 26118 5 26119
mp 26101 26120 6309
mp 734 26116 26121
* 127 6
= 1 26123
refl 235
law 26125
subst 26124 235 236 6309 26126
mp 26102 26122 26127
subst 271 5 17 26128 20185
mp 37 6309 26129
intro 26130
= 21812 235
= 127 17
imp 26132 26133
imp 147 26134
* 142 208
= 26136 236
imp 26137 22853
imp 25106 26138
all 26139
spec 241 17 6309
spec 26140 5 26141
spec 26135 1 26142
mp 132 26143 6309
mp 237 26144 6309
mp 37 6309 26145
intro 26146
mp 26101 26131 26147
intro 26148
dne 26149
intro 26150
gen 26151
gen 26152
gen 26153
mp 245 26100 26154
intro 26155
* 1 6
= 26157 0
= 142 143
+ 142 0
= 1 26160
refl 22576
law 26162
subst 26161 22576 127 22578 26163
subst 26159 0 1 20209 26164
subst 25196 128 17 6309 26165
intro 26166
= 25947 0
+ 1677 1
= 26169 0
imp 26170 206
spec 233 64 6309
spec 26171 1 26172
+ 1677 5
= 26174 1
* 5 183
= 1 26176
mulS 1 5
law 26178
refl 26157
law 26180
subst 26177 26157 25947 26179 26181
subst 26175 26157 0 6309 26182
mp 26168 26173 26183
mp 206 26167 26184
intro 26185
+ 26123 26157
+ 26123 0
= 26187 26188
+ 1 26176
= 26190 25576
= 26176 0
imp 26191 26192
* 17 333
+ 1 26194
= 26195 13
= 26194 5
imp 26196 26197
all 26198
spec 46 26157 6309
spec 26199 0 26200
spec 26193 26123 26201
* 142 183
+ 26203 26176
= 26204 1
* 128 6
* 24967 183
= 26207 1
* 17 6
* 127 183
= 26210 1
+ 26203 0
= 1 26212
add0 26123
law 26214
refl 26188
law 26216
subst 26213 26188 26123 26215 26217
= 1 26203
refl 26123
law 26220
subst 26219 26123 26209 6309 26221
subst 26211 26123 26188 26218 26222
* 1 183
= 26207 26224
refl 26206
law 26226
subst 26225 128 17 6309 26227
subst 26208 26209 26188 26223 26228
+ 21560 127
+ 64 26230
+ 1 26231
= 1 26207
* 24623 13141
+ 5 142
+ 51 17
* 26235 26236
= 26237 1
+ 1 64
+ 26239 26230
+ 5 1677
+ 26241 1
+ 5 26169
= 26242 26243
spec 23 1 6309
spec 22 64 26245
spec 26244 26230 26246
* 1 13141
* 127 13141
+ 26248 26249
* 5 26236
* 142 26236
+ 26251 26252
= 26253 1
+ 26239 26249
+ 26241 26252
= 26256 26242
= 26252 1
+ 127 21560
spec 24237 21560 24238
* 127 51
+ 26261 163
+ 21399 161
= 26263 1
+ 127 163
+ 142 161
= 26266 143
refl 26265
law 26268
subst 26267 163 21560 21852 26269
+ 1 161
= 26263 26271
spec 53 127 6309
refl 26262
law 26274
subst 26272 26261 127 26273 26275
subst 26264 26265 26259 26270 26276
* 142 321
+ 21399 516
= 26278 26279
* 480 8
+ 481 483
= 26281 26282
all 26283
spec 74 127 6309
spec 26284 51 26285
spec 26280 5 26286
subst 26258 26262 26259 26277 26287
subst 26258 26259 26230 26260 26288
refl 26255
law 26290
subst 26257 26249 26230 26289 26291
+ 1 26252
= 26253 26293
= 26251 1
+ 52 64
* 5 51
+ 26297 1677
+ 1 1677
= 26298 26299
spec 53 1 6309
refl 26296
law 26302
subst 26300 52 1 26301 26303
* 5 321
+ 26297 59
= 26305 26306
spec 74 1 6309
spec 73 51 26308
spec 26307 5 26309
subst 26295 26296 26239 26304 26310
refl 26250
law 26312
subst 26294 26248 26239 26311 26313
subst 26254 26255 26240 26292 26314
* 26235 1
+ 59 516
= 26316 26317
spec 80 1 6309
spec 79 127 26319
spec 26318 13141 26320
subst 26238 26250 26240 26315 26321
subst 26238 26240 26232 26247 26322
* 24623 6
* 26235 183
= 26325 26316
refl 26324
law 26327
subst 26326 6 13141 25540 26328
spec 24237 1 24238
subst 26225 128 24623 26330 26227
subst 26208 26324 26234 26329 26331
subst 26208 26234 26232 26323 26332
subst 26233 26206 26232 26333 26227
+ 26230 26239
+ 791 142
+ 26336 26241
= 26337 1
+ 64 127
+ 1 26339
+ 21560 26340
+ 1677 142
+ 5 26342
+ 791 26343
= 26344 1
+ 21560 26339
+ 1 26346
+ 791 26342
+ 5 26348
= 26349 8
+ 791 26169
+ 791 1
+ 1677 26352
= 26351 26353
+ 1762 8
+ 1762 1
+ 5 26356
= 26355 26357
all 26358
spec 34 21560 6309
spec 26359 64 26360
spec 26354 127 26361
refl 26347
law 26363
subst 26350 26346 26231 26362 26364
+ 791 8
+ 5 26352
= 26366 26367
spec 26359 1 26360
spec 26368 26339 26369
subst 26345 26347 26232 26365 26370
+ 127 26239
+ 21560 26372
+ 142 26241
+ 791 26374
= 26375 26352
= 26374 1
+ 127 64
+ 1 26378
+ 142 1677
+ 5 26380
= 26381 8
spec 24237 64 24238
refl 26379
law 26384
subst 26382 26378 26339 26383 26385
+ 142 8
+ 5 143
= 26387 26388
+ 480 8
+ 5 18215
= 26390 26391
all 26392
spec 34 127 6309
spec 26393 1 26394
spec 26389 64 26395
subst 26377 26379 26340 26386 26396
refl 26373
law 26398
subst 26376 26372 26340 26397 26399
+ 26336 1
+ 791 143
= 26401 26402
+ 1762 5
+ 26404 1
= 26405 26355
all 26406
spec 23 21560 6309
spec 26407 127 26408
spec 26403 26239 26409
subst 26338 26373 26341 26400 26410
subst 26338 26341 26232 26371 26411
+ 26230 26157
+ 26336 26176
= 26414 26401
= 26176 1
= 26176 59
subst 26417 6 13141 25540 26181
subst 26416 26248 26239 26311 26418
refl 26413
law 26420
subst 26415 26157 26239 26419 26421
= 26204 26190
= 26203 1
= 26203 516
subst 26425 6 13141 25540 26221
subst 26424 26249 26230 26289 26426
refl 26187
law 26428
subst 26423 26123 26230 26427 26429
subst 26205 26413 26335 26422 26430
subst 26205 26335 26232 26412 26431
subst 26205 26232 26206 26334 26432
subst 26205 26206 26188 26229 26433
mp 26189 26202 26434
mp 26158 26186 26435
mp 26133 6309 26436
intro 26437
gen 26438
mp 131 6309 26439
intro 26440
dne 26441
intro 26442
intro 26443
gen 26444
gen 26445
gen 26446
mp 242 26156 26447
intro 26448
+ 5 208
= 26450 0
= 208 0
imp 26451 26452
imp 232 26453
all 26454
= 25576 0
imp 26456 23715
ind 232
mp 26457 26458 23731
= 9 0
nz 8
law 26461
s 18
= 26463 1
+ 17 6
= 1 26465
addS 5 1
law 26467
refl 26450
law 26469
subst 26466 26450 9 26468 26470
subst 26464 26450 0 6309 26471
mp 26460 26462 26472
intro 26473
dne 26474
intro 26475
intro 26476
gen 26477
mp 26455 26459 26478
gen 26479
mp 234 26449 26480
intro 26481
= 184 17
imp 26483 89
all 26484
imp 26485 89
spec 196 5 6309
spec 25559 1 25560
spec 22195 5 26488
imp 658 22193
imp 136 26490
spec 225 5 6309
spec 26491 1 26492
mp 123 26493 6309
mp 202 26494 6309
mp 201 26489 26495
mp 219 26496 6309
mp 26486 26487 26497
intro 26498
dne 26499
intro 26500
intro 26501
gen 26502
gen 26503
mp 230 26482 26504
intro 26505
mp 207 26005 6309
= 615 127
imp 26508 89
all 26509
imp 26510 89
spec 26509 1 6309
+ 614 5
= 26513 1
= 1 148
refl 150
law 26516
subst 26515 150 17 6309 26517
subst 371 17 150 26518 19494
= 26513 143
+ 51 24623
+ 127 208
+ 142 6
= 1 26523
= 26523 1
+ 127 321
+ 142 13141
= 26527 1
+ 51 128
+ 51 24967
= 26530 321
refl 26529
law 26532
subst 26531 128 24623 26330 26533
+ 142 321
+ 51 143
= 26535 26536
spec 26393 51 26394
spec 26537 1 26538
subst 26528 26529 26521 26534 26539
= 26523 143
refl 26522
law 26542
subst 26541 208 321 25588 26543
subst 26525 26526 26521 26540 26544
subst 26524 26522 26521 26545 26543
+ 51 127
+ 26547 1
+ 51 142
+ 26549 5
= 26550 1
+ 26549 1
= 26552 26536
+ 13141 1
+ 51 8
= 26554 26555
all 26556
spec 23 51 6309
spec 26557 127 26558
spec 26553 1 26559
subst 26551 26529 26521 26534 26560
= 26513 13
= 614 1
spec 24237 51 24238
= 1 25502
= 25502 1
s 22576
s 26160
= 26568 208
refl 26567
law 26570
subst 26569 22576 127 22578 26571
addS 127 0
law 26573
subst 26566 26567 333 26572 26574
refl 25489
law 26576
subst 26565 25489 333 26575 26577
subst 26563 25489 26547 26564 26578
refl 636
law 26580
subst 26562 333 26547 26579 26581
subst 26514 26548 26521 26561 26582
subst 26514 26521 26522 26546 26583
subst 26520 208 5 25691 26584
subst 26514 150 17 26519 26585
mp 22186 26512 26586
intro 26587
mp 26511 6309 26588
intro 26589
gen 26590
mp 211 26507 26591
intro 26592
dne 26593
mp 22189 6309 26594
intro 26595
= 127 128
= 1 22576
add0 17
law 26599
refl 25528
law 26601
subst 26598 25528 17 26600 26602
subst 26597 0 1 20209 26603
subst 22827 25 5 6309 26604
mp 37 6309 26605
intro 26606
dne 26607
mp 22189 6309 26608
intro 26609
mp 207 26596 26610
intro 26611
dne 26612
mp 22189 6309 26613
intro 26614
gen 26615
mp 122 6309 26616
intro 26617
dne 26618
intro 26619
intro 26620
gen 26621
gen 26622
mp 226 26506 26623
intro 26624
imp 201 89
= 8 183
imp 26627 89
all 26628
imp 26629 89
imp 26626 26630
all 26631
imp 221 26632
all 26633
imp 112 89
imp 26635 308
all 26636
ind 221
mp 112 6309 20201
intro 26639
dne 26640
intro 26641
gen 26642
mp 26637 26638 26643
spec 189 17 20059
spec 26118 1 6309
imp 22183 23070
spec 190 17 6309
spec 26647 1 26648
mp 136 26649 6309
subst 23046 208 5 25691 26650
mp 22189 6309 26651
intro 26652
mp 23639 26646 26653
mp 1701 26645 26654
subst 1643 208 5 25691 26655
mp 22097 6309 26656
intro 26657
gen 26658
mp 211 26507 26659
intro 26660
dne 26661
mp 26630 6309 26662
intro 26663
= 8 333
imp 26665 89
all 26666
imp 26667 89
spec 112 6 6309
subst 26668 0 1 20209 26669
mp 26630 6309 26670
intro 26671
mp 207 26664 26672
intro 26673
dne 26674
intro 26675
gen 26676
intro 26677
gen 26678
mp 26634 26644 26679
mp 222 26625 26680
intro 26681
imp 26452 89
= 6 208
imp 26684 89
all 26685
imp 26686 89
imp 26683 26687
imp 213 26688
all 26689
imp 23715 89
= 0 208
imp 26692 89
all 26693
imp 26694 89
imp 26691 26695
ind 213
mp 23715 6309 20218
intro 26698
dne 26699
intro 26700
mp 26696 26697 26701
= 208 208
spec 26685 1 6309
refl 208
law 26705
mp 26703 26704 26706
intro 26707
intro 26708
intro 26709
gen 26710
mp 26690 26702 26711
mp 214 26682 26712
intro 26713
mp 201 26489 6309
spec 124 5 20116
subst 271 5 1 6309 20185
mp 286 26716 26717
mp 219 26715 26718
mp 26486 26487 26719
intro 26720
intro 26721
gen 26722
gen 26723
mp 205 26714 26724
intro 26725
nz 1
law 26727
= 26450 24156
+ 1 6
= 26730 25576
= 6 0
imp 26731 26732
+ 1 183
= 26734 13
= 183 5
imp 26735 26736
all 26737
spec 46 208 6309
spec 26738 0 26739
spec 26733 5 26740
= 26465 1
+ 183 5
= 26743 1
= 1 25528
refl 24156
law 26746
subst 26745 24156 5 24158 26747
subst 26744 5 24156 26748 6309
+ 51 13
= 1 26743
+ 26236 5
= 26752 1
+ 51 18
= 26754 321
refl 26555
law 26756
subst 26755 8 13 25053 26757
+ 26236 1
+ 51 25
= 26759 26760
spec 26557 5 26558
spec 26761 1 26762
subst 26753 26555 26750 26758 26763
= 26743 13
refl 7
law 26766
subst 26765 6 13141 25540 26767
subst 26744 26554 26750 26764 26768
subst 26751 7 26750 26769 26767
+ 5 321
+ 17 13141
= 26772 1
+ 17 321
= 26774 26760
+ 127 8
+ 5 128
= 26776 26777
all 26778
spec 34 5 6309
spec 26779 51 26780
spec 26775 1 26781
subst 26773 26555 26750 26758 26782
= 26465 25
subst 26784 208 321 25588 26470
subst 26742 26771 26750 26783 26785
subst 26742 26750 7 26770 26786
subst 26742 7 24156 26749 26787
mp 26729 26741 26788
mp 26452 26728 26789
mp 89 6309 26790
intro 26791
gen 26792
mp 194 6309 26793
intro 26794
dne 26795
intro 26796
gen 26797
mp 197 26726 26798
intro 26799
spec 23100 1 6309
+ 333 5
= 26802 208
= 1 150
refl 25
law 26805
subst 26804 25 5 6309 26806
subst 271 5 25 26807 20185
= 26802 1
+ 51 42
s 25
s 150
= 1 26812
= 26812 1
+ 42 51
+ 24592 51
= 26816 1
+ 1 26236
= 26771 26555
spec 34 1 6309
spec 33 51 26820
spec 26819 17 26821
+ 1 25461
+ 5 25489
= 26824 8
spec 24624 51 24625
refl 26823
law 26827
subst 26825 25461 26236 26826 26828
+ 24592 1
= 26830 26777
spec 22 17 26245
spec 26831 51 26832
subst 26817 26823 26818 26829 26833
subst 26817 26818 26810 26822 26834
s 42
= 1 26816
+ 42 0
s 26838
+ 24592 0
s 26840
= 26841 208
add0 42
law 26843
refl 26839
law 26845
subst 26842 26838 42 26844 26846
addS 42 0
law 26848
subst 26817 26839 26836 26847 26849
refl 26815
law 26851
subst 26837 26815 26836 26850 26852
= 26812 208
refl 26811
law 26855
subst 26854 25 42 24626 26856
subst 26814 26836 26815 26853 26857
subst 26814 26815 26810 26835 26858
subst 26813 26811 26810 26859 26856
+ 26547 5
= 26861 1
+ 51 150
= 26863 321
refl 26760
law 26865
subst 26864 25 42 24626 26866
= 26548 26529
spec 26557 17 26558
spec 26868 1 26869
subst 26862 26760 26810 26867 26870
= 26802 13
= 333 1
= 1 25489
= 25489 1
= 26567 208
refl 25529
law 26877
subst 26876 25528 17 26600 26878
addS 17 0
law 26880
subst 26875 25529 183 26879 26881
refl 25461
law 26883
subst 26874 25461 183 26882 26884
subst 26873 25461 26236 26826 26885
refl 184
law 26887
subst 26872 183 26236 26886 26888
subst 26809 26759 26810 26871 26889
subst 26809 26810 26811 26860 26890
subst 26803 25 5 26808 26891
mp 185 26801 26892
intro 26893
mp 23102 6309 26894
intro 26895
gen 26896
mp 122 6309 26897
intro 26898
dne 26899
intro 26900
gen 26901
gen 26902
mp 191 26800 26903
intro 26904
spec 145 1 6309
+ 128 5
= 26907 18
= 25086 128
= 24967 127
imp 26909 26910
+ 480 17
+ 26912 1
= 26913 8
= 26912 5
imp 26914 26915
all 26916
spec 40 128 6309
spec 26917 17 26918
spec 26911 5 26919
+ 24967 17
= 26921 1
+ 1 24592
+ 148 5
= 1 26924
= 26924 1
+ 24886 5
= 26927 1
+ 5 24623
spec 26779 1 26780
spec 32 127 26930
+ 17 24967
= 26932 25
refl 26777
law 26934
subst 26933 128 24623 26330 26935
+ 24886 1
+ 17 143
= 26937 26938
= 174 26776
all 26940
spec 23 5 6309
spec 26941 127 26942
spec 26939 1 26943
subst 26928 26777 26929 26936 26944
subst 26928 26929 26923 26931 26945
= 26924 13
refl 174
law 26948
subst 26947 150 24592 24911 26949
subst 26926 26830 26923 26946 26950
subst 26925 174 26923 26951 26949
+ 24623 5
+ 26235 17
= 26954 1
+ 1 150
+ 5 148
= 26957 8
refl 26956
law 26959
subst 26958 150 24592 24911 26960
+ 26235 1
= 26962 26388
spec 22 127 26245
spec 26963 5 26964
subst 26955 26956 26923 26961 26965
= 26921 42
refl 26907
law 26968
subst 26967 128 24623 26330 26969
subst 26922 26953 26923 26966 26970
subst 26922 26923 174 26952 26971
subst 26922 174 18 6309 26972
mp 26908 26920 26973
mp 129 26906 26974
intro 26975
mp 147 6309 26976
intro 26977
gen 26978
mp 177 6309 26979
intro 26980
dne 26981
intro 26982
gen 26983
gen 26984
gen 26985
mp 182 26905 26986
intro 26987
+ 18559 1
= 26989 161
imp 26990 89
all 26991
imp 26992 89
+ 16490 1
= 26994 18559
imp 26995 89
all 26996
imp 26997 89
+ 21560 516
+ 18559 26999
= 27000 161
spec 26996 26999 6309
+ 791 64
+ 16490 27003
= 27004 21332
+ 772 17
= 1 27006
refl 25097
law 27008
subst 27007 25097 142 6309 27009
subst 1741 142 25097 27010 19611
* 27006 5
+ 791 27012
+ 16490 27013
* 27006 1
= 27014 27015
= 1 24967
refl 128
law 27018
subst 27017 128 17 6309 27019
subst 371 17 128 27020 19494
= 27014 1
+ 21560 1762
+ 19499 27023
+ 64 27024
* 25097 128
* 27006 24967
= 1 27027
= 27027 1
+ 5 480
* 27030 24623
+ 17 772
* 27032 26235
= 27033 1
+ 64 21560
+ 19499 1762
+ 27035 27036
+ 1677 791
+ 7675 19480
+ 27038 27039
= 27040 1
+ 21560 27036
+ 64 27042
+ 791 27039
+ 1677 27044
= 27045 26169
+ 7675 1
+ 791 27047
+ 7675 26352
= 27048 27049
spec 26359 19499 26360
spec 27050 1762 27051
refl 27043
law 27053
subst 27046 27042 27024 27052 27054
+ 27038 1
= 27056 26353
+ 796 5
+ 27058 1
+ 796 8
= 27059 27060
all 27061
spec 23 64 6309
spec 27062 21560 27063
spec 27057 27036 27064
subst 27041 27043 27025 27055 27065
* 5 24623
* 480 24623
+ 27067 27068
* 17 26235
* 772 26235
+ 27070 27071
= 27072 1
+ 27035 27068
+ 27038 27071
= 27075 27056
= 27071 1
+ 483 18559
+ 2125 16490
= 27079 1
+ 19499 18559
+ 7675 16490
= 27082 27047
spec 19705 127 19706
refl 27081
law 27085
subst 27083 18559 1762 27084 27086
+ 1 16490
= 27079 27088
refl 27078
law 27090
subst 27089 483 19499 19856 27091
subst 27080 27081 27036 27087 27092
* 772 8
+ 2125 2127
= 27094 27095
spec 13225 1 13226
spec 27096 127 27097
subst 27077 27078 27036 27093 27098
refl 27074
law 27100
subst 27076 27068 27036 27099 27101
+ 1 27071
= 27072 27103
= 27070 1
+ 59 21560
+ 69 791
+ 1 791
= 27107 27108
refl 27106
law 27110
subst 27109 59 64 20261 27111
* 127 8
+ 163 246
= 27113 27114
all 27115
spec 74 5 6309
spec 27116 1 27117
spec 72 127 27118
subst 27105 27106 27035 27112 27119
refl 27069
law 27121
subst 27104 27067 27035 27120 27122
subst 27073 27074 27037 27102 27123
* 27032 1
+ 70 2127
= 27125 27126
* 150 1
+ 246 59
= 27128 27129
all 27130
spec 80 5 6309
spec 27131 480 27132
spec 27127 24623 27133
subst 27034 27069 27037 27124 27134
subst 27034 27037 27025 27066 27135
* 27030 128
* 27032 24967
= 27138 27125
refl 27137
law 27140
subst 27139 128 24623 26330 27141
* 1 24967
= 27027 27143
spec 24694 5 24695
refl 27026
law 27146
subst 27144 25097 27030 27145 27147
subst 27029 27137 27031 27142 27148
subst 27029 27031 27025 27136 27149
subst 27028 27026 27025 27150 27147
+ 19499 21560
+ 64 27152
+ 1762 27153
+ 7675 791
+ 1677 27155
+ 19480 27156
= 27157 1
+ 1762 27152
+ 64 27159
+ 19480 27155
+ 1677 27161
= 27162 26169
= 27161 1
+ 1762 21560
+ 19499 27165
+ 19480 791
+ 7675 27167
= 27168 27047
+ 19480 1
+ 1 19480
= 27170 27171
spec 15 1762 6309
spec 27172 21560 27173
refl 27166
law 27175
subst 27169 27165 27023 27174 27176
+ 19480 27047
+ 7675 27170
= 27178 27179
+ 19524 8
+ 19524 1
+ 5 27182
= 27181 27183
all 27184
spec 34 1762 6309
spec 27185 19499 27186
spec 27180 21560 27187
subst 27164 27166 27024 27177 27188
refl 27160
law 27190
subst 27163 27159 27024 27189 27191
+ 19480 26169
+ 1677 27170
= 27193 27194
spec 27185 64 27186
spec 27195 27152 27196
subst 27158 27160 27025 27192 27197
* 25097 1
+ 21560 27199
+ 1762 27200
+ 19480 27013
= 27202 27170
= 27013 1
+ 64 19499
+ 21560 27205
+ 1677 7675
+ 791 27207
= 27208 1
+ 21560 19499
+ 64 27210
+ 791 7675
+ 1677 27212
= 27213 26169
= 26352 27108
spec 15 21560 6309
spec 27215 19499 27216
refl 27211
law 27218
subst 27214 27210 27152 27217 27219
spec 26354 19499 26361
subst 27209 27211 27153 27220 27221
= 27013 26352
= 27012 1
* 27030 1
* 27032 5
= 27226 1
+ 59 483
+ 69 2125
= 27229 1
+ 64 483
+ 1677 2125
= 27232 26169
refl 27231
law 27234
subst 27233 483 19499 19856 27235
= 27229 25337
refl 27228
law 27238
subst 27237 59 64 20261 27239
subst 27230 27231 27205 27236 27240
spec 27127 1 27133
subst 27227 27228 27205 27241 27242
= 27012 64
refl 27199
law 27245
subst 27244 25097 27030 27145 27246
subst 27224 27225 27205 27243 27247
refl 27200
law 27249
subst 27223 27199 27205 27248 27250
subst 27204 27206 27153 27222 27251
refl 27201
law 27253
subst 27203 27200 27153 27252 27254
+ 1 27013
= 27014 27256
+ 18559 27200
refl 27258
law 27259
subst 27257 18559 1762 27084 27260
subst 27022 27201 27154 27255 27261
subst 27022 27154 27025 27198 27262
subst 27022 27025 27026 27151 27263
subst 27016 128 17 27021 27264
subst 27005 25097 142 27011 27265
mp 27001 27002 27266
intro 27267
mp 26998 6309 27268
intro 27269
gen 27270
mp 131 6309 27271
intro 27272
dne 27273
mp 26993 6309 27274
intro 27275
gen 27276
mp 146 6309 27277
intro 27278
dne 27279
intro 27280
intro 27281
gen 27282
gen 27283
gen 27284
gen 27285
mp 173 26988 27286
intro 27287
+ 12852 1
= 27289 148
imp 27290 89
all 27291
imp 27292 89
+ 772 142
+ 27294 1
= 27295 12852
imp 27296 89
all 27297
imp 27298 89
+ 12852 8
= 27300 148
spec 27297 8 6309
+ 27294 18
= 27303 24623
+ 27006 1
= 27303 27305
= 27303 1
+ 127 480
+ 5 27308
+ 1 27309
+ 25097 128
+ 27006 24967
= 1 27312
= 27312 1
+ 27030 24623
+ 27032 26235
= 27316 1
+ 1 27308
+ 5 27318
spec 32 27308 26930
+ 480 24623
+ 5 27321
+ 772 26235
+ 17 27323
= 27324 25
= 27323 1
+ 1 12852
+ 5 27294
= 27328 8
spec 24694 127 24695
refl 27327
law 27331
subst 27329 12852 27308 27330 27332
+ 870 8
+ 5 1190
= 27334 27335
all 27336
spec 34 480 6309
spec 27337 1 27338
spec 24583 127 27339
subst 27326 27327 27318 27333 27340
refl 27322
law 27342
subst 27325 27321 27318 27341 27343
+ 27032 1
+ 17 7565
= 27345 27346
spec 26941 480 26942
spec 27347 24623 27348
subst 27317 27322 27319 27344 27349
subst 27317 27319 27310 27320 27350
+ 27030 128
+ 27032 24967
= 27353 27345
refl 27352
law 27355
subst 27354 128 24623 26330 27356
+ 1 24967
= 27312 27358
refl 27311
law 27360
subst 27359 25097 27030 27145 27361
subst 27314 27352 27315 27357 27362
subst 27314 27315 27310 27351 27363
subst 27313 27311 27310 27364 27361
+ 27308 13
+ 142 772
+ 27367 25031
= 27368 1
+ 1 27030
+ 127 27370
+ 5 27032
+ 142 27372
= 27373 1
+ 127 27030
+ 1 27375
+ 142 27032
+ 5 27377
= 27378 8
+ 142 25
= 27380 26938
spec 26393 5 26394
spec 27381 480 27382
refl 27376
law 27384
subst 27379 27375 27309 27383 27385
spec 26389 27030 26395
subst 27374 27376 27310 27386 27387
+ 480 13
+ 127 27389
+ 772 25031
+ 142 27391
= 27392 143
= 27391 1
+ 1 25097
+ 5 27006
= 27396 8
refl 27395
law 27398
subst 27397 25097 27030 27145 27399
spec 24583 5 27339
subst 27394 27395 27370 27400 27401
refl 27390
law 27403
subst 27393 27389 27370 27402 27404
+ 27367 1
+ 142 7565
= 27406 27407
= 25098 26390
all 27409
spec 23 127 6309
spec 27410 480 27411
spec 27408 13 27412
subst 27369 27390 27371 27405 27413
subst 27369 27371 27310 27388 27414
+ 27308 8
+ 27367 18
= 27417 27406
refl 27416
law 27419
subst 27418 8 13 25053 27420
+ 1 18
= 27303 27422
refl 27300
law 27424
subst 27423 12852 27308 27330 27425
subst 27307 27416 27366 27421 27426
subst 27307 27366 27310 27415 27427
subst 27307 27310 27311 27365 27428
subst 27306 128 17 27021 27429
subst 27304 25097 142 27011 27430
mp 27301 27302 27431
intro 27432
mp 27299 6309 27433
intro 27434
gen 27435
mp 131 6309 27436
intro 27437
dne 27438
mp 27293 6309 27439
intro 27440
gen 27441
mp 146 6309 27442
intro 27443
dne 27444
intro 27445
intro 27446
gen 27447
gen 27448
gen 27449
gen 27450
mp 160 27288 27451
intro 27452
= 26387 17
spec 23088 8 6309
+ 480 18
= 27456 1
= 27456 13
= 1 26912
refl 24967
law 27460
subst 27459 24967 127 6309 27461
subst 1752 127 24967 27462 19719
+ 1 26235
+ 26912 5
= 1 27465
= 27465 1
+ 17 480
+ 27468 5
= 27469 1
+ 5 23209
spec 32 142 26930
+ 17 25097
= 27473 25
spec 24340 1 24341
refl 26388
law 27476
subst 27474 143 23209 27475 27477
+ 27468 1
+ 17 18215
= 27479 27480
spec 26941 142 26942
spec 27481 1 27482
subst 27470 26388 27471 27478 27483
subst 27470 27471 27464 27472 27484
= 27465 13
spec 24340 5 24341
refl 25086
law 27488
subst 27486 24967 26235 27487 27489
subst 27467 26962 27464 27485 27490
subst 27466 25086 27464 27491 27489
+ 142 13
+ 480 25031
= 27494 1
+ 5 26912
= 27496 8
refl 27358
law 27498
subst 27497 24967 26235 27487 27499
spec 24584 1 24585
spec 26392 5 27501
subst 27495 27358 27464 27500 27502
= 27456 18215
refl 26387
law 27505
subst 27504 8 13 25053 27506
subst 27457 27493 27464 27503 27507
subst 27457 27464 25086 27492 27508
subst 27458 24967 127 27463 27509
subst 27457 128 17 27021 27510
mp 27454 27455 27511
intro 27512
mp 23090 6309 27513
intro 27514
gen 27515
mp 131 6309 27516
intro 27517
dne 27518
mp 25475 6309 27519
intro 27520
gen 27521
mp 131 6309 27522
intro 27523
dne 27524
intro 27525
intro 27526
gen 27527
gen 27528
gen 27529
mp 141 27453 27530
intro 27531
= 24156 1
spec 121 0 6309
= 25528 1
subst 27535 5 1 6309 24158
mp 27533 27534 27536
intro 27537
intro 27538
gen 27539
gen 27540
mp 126 27532 27541
intro 27542
= 25501 208
spec 115 51 6309
= 1 6
subst 27546 208 321 25588 26706
subst 25575 321 208 27547 25571
mp 27544 27545 27548
intro 27549
gen 27550
mp 118 27543 27551
intro 27552
spec 110 1 6309
mp 3 27554 22776
intro 27555
gen 27556
mp 113 27553 27557
intro 27558
= 25576 1
spec 105 0 6309
mp 27560 27561 25580
intro 27562
gen 27563
mp 108 27559 27564
intro 27565
* 1 0
= 27567 0
spec 100 0 6309
mul0 1
law 27570
mp 27568 27569 27571
intro 27572
gen 27573
mp 103 27566 27574
intro 27575
spec 95 1 6309
mp 56 27577 20119
intro 27578
gen 27579
mp 98 27576 27580
intro 27581
spec 90 51 6309
mp 53 27583 26301
intro 27584
gen 27585
mp 93 27582 27586
intro 27587
* 69 208
* 17 236
= 27589 27590
imp 84 27591
all 27592
* 59 0
* 5 27567
= 27594 27595
ind 84
* 69 0
= 27598 1
= 22565 70
= 1 23717
refl 27567
law 27602
subst 27601 27567 0 27571 27603
refl 23717
law 27605
subst 27600 0 27567 27604 27606
= 1 22565
mul0 5
law 27609
subst 27608 23717 0 27610 27606
subst 12891 23717 27595 27607 27611
mul0 59
law 27613
subst 27599 0 27595 27612 27614
mp 27596 27597 27615
* 583 6
= 27617 1
+ 82 69
* 583 5
+ 27620 583
= 27621 1
+ 83 69
* 127 69
+ 27624 583
= 27625 1
+ 59 5
* 17 27627
+ 69 17
* 127 27629
= 27630 246
= 1 26209
mulS 5 1
law 27633
refl 236
law 27635
subst 27632 236 27627 27634 27636
refl 27628
law 27638
subst 27631 27627 236 27637 27639
= 1 27630
* 127 356
+ 27624 246
= 27642 27643
* 142 8
+ 514 516
= 27645 27646
all 27647
spec 74 17 6309
spec 27648 59 27649
spec 27644 5 27650
subst 27641 27628 27623 27651 27639
subst 27626 27628 27590 27640 27652
+ 1 583
= 27621 27654
refl 27619
law 27656
subst 27655 82 83 6309 27657
subst 27622 27623 27590 27653 27658
mulS 69 1
law 27660
subst 27618 27619 27590 27659 27661
intro 27662
gen 27663
mp 27593 27616 27664
gen 27665
gen 27666
mp 87 27588 27667
intro 27668
* 1071 5
= 27670 1
* 1 18
* 5 1071
= 27673 1
+ 20258 64
+ 21560 1677
= 27676 1
+ 70 64
+ 163 1677
= 27679 20125
spec 66 1 6309
spec 65 5 27681
refl 27678
law 27683
subst 27680 64 59 27682 27684
= 27676 26299
spec 65 17 27681
refl 27675
law 27688
subst 27686 20258 70 27687 27689
subst 27677 27678 77 27685 27690
* 5 128
+ 21560 59
= 27692 27693
spec 73 17 26308
spec 27694 5 27695
subst 27674 27675 77 27691 27696
* 1071 1
* 1 1071
= 27698 27699
spec 66 18 6309
spec 27700 1 27701
subst 27671 27672 77 27697 27702
gen 27703
gen 27704
gen 27705
mp 81 27669 27706
intro 27707
* 17 26450
+ 69 235
= 27709 27710
imp 72 27711
all 27712
* 5 25576
+ 59 23717
= 27714 27715
ind 72
* 17 24156
= 27718 1
= 69 1
+ 59 0
+ 69 0
= 27722 356
refl 27721
law 27724
subst 27723 0 23717 27611 27725
= 1 27722
add0 59
law 27728
subst 27727 27721 59 27729 27725
subst 27720 27721 27715 27726 27730
= 27718 70
refl 27714
law 27733
subst 27732 25576 1 25580 27734
subst 27719 59 27715 27731 27735
mp 27716 27717 27736
* 127 26465
= 27738 1
* 17 9
* 127 26463
= 27741 1
+ 68 17
* 127 18
+ 27744 127
= 27745 1
+ 71 17
+ 583 163
+ 27748 127
= 27749 1
+ 70 17
+ 69 27751
+ 163 127
+ 583 27753
= 27754 584
mulS 17 1
law 27756
subst 26124 235 27751 27757 26126
refl 27752
law 27759
subst 27755 27751 235 27758 27760
+ 27748 1
+ 583 20125
= 27762 27763
+ 22834 1
+ 641 8
= 27765 27766
all 27767
spec 23 69 6309
spec 27768 70 27769
spec 27764 17 27770
subst 27750 27752 27710 27761 27771
= 27745 24623
refl 27743
law 27774
subst 27773 68 71 6309 27775
subst 27746 27747 27710 27772 27776
mulS 17 8
law 27778
subst 27742 27743 27710 27777 27779
= 27738 246
refl 27709
law 27782
subst 27781 26450 9 26468 27783
subst 27739 27740 27710 27780 27784
intro 27785
gen 27786
mp 27713 27737 27787
gen 27788
gen 27789
mp 75 27708 27790
intro 27791
* 208 5
= 236 27793
imp 65 27794
all 27795
= 27567 48
ind 65
= 23717 1
= 1 22779
spec 49 1 6309
refl 48
law 27802
subst 27800 48 0 27801 27803
subst 27799 0 48 27804 27571
mp 27797 27798 27805
= 26209 1
= 27629 1
+ 64 5
* 6 17
= 1 27810
spec 62 1 6309
spec 61 5 27812
refl 27793
law 27814
subst 27811 27793 27809 27813 27815
= 27629 42
refl 27627
law 27818
subst 27817 59 64 6309 27819
subst 27808 27809 27793 27816 27820
subst 27807 27627 27793 27821 27634
intro 27822
gen 27823
mp 27796 27806 27824
gen 27825
mp 67 27792 27826
intro 27827
* 6 208
+ 236 208
= 27829 27830
imp 61 27831
all 27832
+ 27567 0
= 25825 27834
ind 61
= 25829 1
+ 23717 0
= 1 27838
add0 27567
law 27840
refl 27834
law 27842
subst 27839 27834 27567 27841 27843
subst 12891 27567 27834 27844 27604
subst 27837 0 27834 27845 25833
mp 27835 27836 27846
* 183 6
= 27848 1
+ 23115 183
= 27850 1
+ 60 6
+ 69 5
+ 27853 183
= 27854 1
+ 60 5
s 27856
+ 27853 17
s 27858
= 27859 1
+ 27627 1
s 27861
+ 27629 5
s 27863
= 27864 1
+ 27627 208
+ 27629 6
= 27867 26730
refl 27866
law 27869
subst 27868 27627 236 27637 27870
= 1 27867
addS 27627 1
law 27873
subst 27872 27866 27862 27874 27870
subst 27865 27866 27830 27871 27875
= 27859 208
+ 27853 1
+ 356 5
= 27878 27879
+ 22767 1
+ 584 5
= 27881 27882
all 27883
spec 29 59 6309
spec 27884 1 27885
spec 27880 5 27886
refl 27857
law 27888
subst 27877 27856 27861 27887 27889
subst 27860 27862 27830 27876 27890
addS 60 5
law 27892
subst 27855 27857 27830 27891 27893
= 27850 26734
subst 27895 58 60 6309 25956
subst 27851 27852 27830 27894 27896
mulS 6 1
law 27898
subst 27849 25954 27830 27897 27899
intro 27900
gen 27901
mp 27833 27847 27902
gen 27903
mp 63 27828 27904
intro 27905
* 51 208
= 27907 208
imp 56 27908
all 27909
* 51 0
= 27911 0
ind 56
mul0 51
law 27914
mp 27912 27913 27915
* 51 6
= 27917 1
+ 55 51
+ 895 51
= 27920 1
+ 55 0
s 27922
+ 895 0
s 27924
= 27925 1
s 55
= 896 208
refl 27927
law 27929
subst 27928 55 1 6309 27930
= 27925 208
add0 55
law 27933
refl 27923
law 27935
subst 27932 27922 55 27934 27936
subst 27926 27927 208 27931 27937
addS 55 0
law 27939
subst 27921 27923 208 27938 27940
mulS 51 1
law 27942
subst 27918 27919 208 27941 27943
intro 27944
gen 27945
mp 27910 27916 27946
mp 57 27906 27947
intro 27948
= 26297 1
+ 27567 1
+ 23717 5
= 27952 1
= 27952 13
refl 27951
law 27955
subst 27954 27567 0 27571 27956
subst 27953 2 1 22776 27957
mulS 1 0
law 27959
subst 27950 27951 1 27958 27960
gen 27961
mp 54 27949 27962
intro 27963
* 0 208
= 27965 0
imp 49 27966
all 27967
* 0 0
= 27969 0
ind 49
mul0 0
law 27972
mp 27970 27971 27973
* 0 6
= 27975 1
+ 48 0
+ 22779 0
= 27978 1
add0 48
law 27980
subst 27979 48 0 6309 27981
mulS 0 1
law 27983
subst 27976 27977 0 27982 27984
intro 27985
gen 27986
mp 27968 27974 27987
mp 50 27964 27988
intro 27989
= 128 25
imp 27991 26133
= 143 8
imp 27993 22853
all 27994
spec 40 17 6309
spec 27995 5 27996
spec 27992 1 27997
= 150 1
= 24592 1
spec 14 5 25570
subst 28000 13 8 28001 6309
subst 27999 42 8 28002 24626
mp 36 27998 28003
intro 28004
gen 28005
gen 28006
gen 28007
mp 47 27990 28008
intro 28009
+ 17 208
= 28011 26450
imp 28012 37
imp 38 28013
all 28014
= 24156 25576
imp 28016 119
ind 38
subst 27535 25576 1 25580 6309
subst 657 24156 1 28019 26748
intro 28020
mp 28017 28018 28021
= 26811 9
inj 25 8
law 28024
+ 127 6
= 28026 1
subst 28027 26450 9 26468 6309
= 1 28026
addS 17 1
law 28030
refl 28011
law 28032
subst 28029 28011 26811 28031 28033
subst 26814 28011 9 28028 28034
mp 28023 28025 28035
mp 36 6309 28036
intro 28037
intro 28038
gen 28039
mp 28015 28022 28040
gen 28041
gen 28042
mp 41 28010 28043
intro 28044
+ 127 18
= 28046 1
+ 1071 5
= 28048 1
+ 25031 1
+ 25152 1
+ 17 128
= 28051 28052
spec 26941 17 26942
spec 28053 1 28054
= 28048 13
spec 24624 5 24625
refl 19
law 28058
subst 28056 18 25031 28057 28059
subst 28049 28050 31 28055 28060
= 1 28048
+ 1071 1
+ 127 25
= 28063 28064
= 25086 26387
all 28066
spec 23 17 6309
spec 28067 5 28068
spec 28065 1 28069
subst 28062 19 20 28070 28059
subst 28047 19 31 28061 28071
gen 28072
gen 28073
gen 28074
mp 35 28045 28075
intro 28076
+ 17 13
+ 150 17
= 1 28079
spec 28067 1 28068
spec 26940 5 28081
refl 26
law 28083
subst 28080 26 28078 28082 28084
= 28046 128
refl 20
law 28087
subst 28086 8 13 25053 28088
subst 28047 28078 26 28085 28089
subst 28049 20 26 28090 28070
gen 28091
gen 28092
gen 28093
mp 30 28077 28094
intro 28095
+ 18 208
+ 17 26450
= 28097 28098
imp 21 28099
all 28100
+ 8 0
+ 5 25576
= 28102 28103
ind 21
+ 18 0
= 28106 1
= 18 25
= 1 24156
refl 25576
law 28110
subst 28109 25576 1 25580 28111
refl 8
law 28113
subst 28108 1 25576 28112 28114
add0 8
law 28116
subst 28107 8 28103 28115 28117
mp 28104 28105 28118
+ 1071 6
= 28120 1
s 19
s 28048
= 28123 1
s 20
s 28046
= 28126 1
+ 17 9
+ 127 26463
= 28129 128
refl 28128
law 28131
subst 28130 9 26450 26471 28132
= 1 28129
addS 17 8
law 28135
subst 28134 28128 28125 28136 28132
subst 28127 28128 28098 28133 28137
= 28123 208
refl 28122
law 28140
subst 28139 19 20 6309 28141
subst 28124 28125 28098 28138 28142
addS 18 1
law 28144
subst 28121 28122 28098 28143 28145
intro 28146
gen 28147
mp 28101 28119 28148
gen 28149
gen 28150
mp 24 28096 28151
intro 28152
+ 208 5
= 26450 28154
imp 14 28155
all 28156
= 25576 2
ind 14
= 1 25087
refl 2
law 28161
subst 28160 2 1 22776 28162
subst 27533 1 2 28163 25580
mp 28158 28159 28164
s 13
+ 6 17
= 1 28167
spec 11 1 6309
spec 10 5 28169
refl 28154
law 28171
subst 28168 28154 28166 28170 28172
= 26463 208
refl 9
law 28175
subst 28174 8 13 6309 28176
subst 26464 28166 28154 28173 28177
subst 26742 9 28154 28178 26468
intro 28179
gen 28180
mp 28157 28165 28181
gen 28182
mp 16 28153 28183
intro 28184
+ 6 208
s 26450
= 28186 28187
imp 10 28188
all 28189
+ 208 0
= 28191 25577
ind 10
+ 6 0
= 28194 1
subst 26684 1 25576 28112 26706
add0 208
law 28197
subst 28195 208 25577 28196 28198
mp 28192 28193 28199
+ 183 6
= 28201 1
s 7
s 26743
= 28204 1
s 9
s 26463
= 28207 208
refl 28206
law 28209
subst 28208 9 26450 26471 28210
= 28204 208
refl 28203
law 28213
subst 28212 7 9 6309 28214
subst 28205 28206 28187 28211 28215
addS 6 1
law 28217
subst 28202 28203 28187 28216 28218
intro 28219
gen 28220
mp 28190 28200 28221
gen 28222
mp 12 28185 28223
intro 28224
+ 0 208
= 28226 208
imp 3 28227
all 28228
+ 0 0
= 28230 0
ind 3
add0 0
law 28233
mp 28231 28232 28234
+ 0 6
= 28236 1
s 2
s 25087
= 28239 208
refl 28238
law 28241
subst 28240 2 1 6309 28242
addS 0 1
law 28244
subst 28237 28238 208 28243 28245
intro 28246
gen 28247
mp 28229 28235 28248
mp 4 28225 28249"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 14
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 8
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 14 result5
    (link Peanis.Theory.pa target part5.rest 8 result6
    (link Peanis.Theory.pa target part6.rest 1 result7 bodyOk))))))))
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
