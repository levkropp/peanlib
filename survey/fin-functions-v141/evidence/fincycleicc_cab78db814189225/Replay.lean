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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n3
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
z
= 1 11
v n1
s 13
= 2 14
imp 12 15
s 11
+ 17 2
= 18 5
imp 19 7
all 20
imp 21 7
+ 14 2
= 23 5
imp 24 7
all 25
imp 26 7
* 5 2
+ 28 13
= 29 1
imp 30 7
all 31
imp 32 7
imp 33 7
imp 27 34
imp 35 7
imp 22 36
imp 37 7
imp 16 38
imp 39 7
imp 10 40
+ 5 2
= 42 0
imp 43 7
all 44
imp 45 7
= 2 13
imp 46 47
imp 48 7
imp 41 49
imp 50 7
imp 51 48
all 52
all 53
all 54
= 3 4
imp 56 7
all 57
imp 58 7
imp 59 15
imp 51 60
all 61
all 62
all 63
= 3 1
imp 65 7
all 66
imp 67 7
= 14 11
imp 69 15
= 18 1
imp 71 7
all 72
imp 73 7
= 23 1
imp 75 7
all 76
imp 77 7
* 1 2
+ 79 13
= 80 1
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 74 87
imp 88 7
imp 70 89
imp 90 7
imp 68 91
= 3 0
imp 93 7
all 94
imp 95 7
imp 96 47
imp 97 7
imp 92 98
imp 99 7
= 2 11
imp 100 101
all 102
all 103
s 5
+ 105 2
v n4
= 106 107
imp 108 7
all 109
imp 110 7
= 4 11
= 13 17
imp 112 113
= 18 107
imp 115 7
all 116
imp 117 7
= 3 107
imp 119 7
all 120
imp 121 7
* 107 2
+ 123 0
= 124 17
imp 125 7
all 126
imp 127 7
imp 128 7
imp 122 129
imp 130 7
imp 118 131
imp 132 7
imp 114 133
imp 134 7
+ 0 13
= 2 136
imp 112 137
= 23 107
imp 139 7
all 140
imp 141 7
+ 123 13
+ 4 0
= 143 144
imp 145 7
all 146
imp 147 7
imp 148 7
imp 142 149
imp 150 7
imp 118 151
imp 152 7
imp 138 153
imp 154 7
= 2 1
imp 155 156
imp 135 157
imp 111 158
all 159
all 160
all 161
all 162
= 13 11
imp 164 101
= 18 0
imp 166 7
all 167
imp 168 7
= 23 0
imp 170 7
all 171
imp 172 7
* 0 2
+ 174 13
= 175 11
imp 176 7
all 177
imp 178 7
imp 179 7
imp 173 180
imp 181 7
imp 169 182
imp 183 7
imp 165 184
imp 185 7
imp 186 101
all 187
all 188
s 107
= 3 190
imp 191 7
all 192
imp 193 7
= 5 11
imp 195 15
= 18 190
imp 197 7
all 198
imp 199 7
= 23 190
imp 201 7
all 202
imp 203 7
* 190 2
+ 205 13
= 206 1
imp 207 7
all 208
imp 209 7
imp 210 7
imp 204 211
imp 212 7
imp 200 213
imp 214 7
imp 196 215
imp 216 7
imp 194 217
+ 190 2
= 219 0
imp 220 7
all 221
imp 222 7
imp 223 47
imp 224 7
imp 218 225
imp 226 7
= 42 107
imp 228 7
all 229
imp 230 7
= 13 0
imp 231 232
+ 107 2
= 234 4
imp 235 7
all 236
imp 237 7
= 13 1
imp 238 239
imp 240 7
imp 233 241
imp 242 7
imp 243 156
imp 227 244
all 245
all 246
all 247
all 248
imp 249 7
imp 189 250
imp 251 7
imp 252 7
imp 163 253
imp 254 7
imp 255 7
imp 104 256
imp 257 7
imp 258 7
imp 64 259
imp 260 7
imp 261 7
imp 55 262
imp 263 7
= 136 2
+ 4 2
= 266 13
imp 267 7
all 268
imp 269 7
imp 265 270
all 271
all 272
all 273
= 3 13
imp 275 7
all 276
imp 277 7
+ 13 2
= 279 0
imp 280 7
all 281
imp 282 7
imp 283 7
imp 278 284
all 285
all 286
v n6
+ 288 4
v n5
= 289 290
+ 288 0
= 292 107
+ 288 13
= 294 2
= 42 190
imp 296 7
all 297
imp 298 7
imp 195 239
+ 205 0
= 301 5
imp 302 7
all 303
imp 304 7
imp 305 7
imp 194 306
imp 307 7
imp 200 308
imp 309 7
imp 300 310
imp 311 7
imp 299 312
= 219 4
imp 314 7
all 315
imp 316 7
imp 317 232
imp 318 7
imp 313 319
imp 320 7
s 288
+ 322 2
= 323 290
imp 324 7
all 325
imp 326 7
= 2 107
imp 327 328
imp 321 329
imp 295 330
imp 293 331
imp 291 332
all 333
all 334
all 335
all 336
all 337
all 338
all 339
= 107 290
= 2 288
imp 341 342
imp 321 343
imp 295 344
imp 293 345
imp 291 346
all 347
all 348
all 349
all 350
all 351
all 352
all 353
s 290
+ 355 2
= 356 288
imp 357 7
all 358
imp 359 7
= 2 190
imp 360 361
imp 321 362
imp 295 363
imp 293 364
imp 291 365
all 366
all 367
all 368
all 369
all 370
all 371
all 372
imp 373 7
imp 354 374
imp 375 7
imp 376 7
imp 340 377
imp 378 7
imp 379 7
imp 287 380
imp 381 7
imp 382 7
imp 274 383
imp 384 7
imp 385 7
imp 264 386
imp 387 7"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
+ 129 1
= 153 18
imp 154 83
all 155
imp 156 83
imp 157 111
all 158
all 159
all 160
s 17
+ 162 1
= 163 6
imp 164 83
all 165
imp 166 83
imp 102 167
all 168
all 169
= 7 5
imp 171 83
all 172
imp 173 83
imp 174 83
all 175
= 163 5
imp 177 83
all 178
imp 179 83
imp 98 83
imp 180 181
all 182
all 183
= 1 0
imp 185 83
s 1
= 5 187
imp 188 83
all 189
imp 190 83
imp 186 191
all 192
imp 102 83
= 8 17
imp 195 83
all 196
imp 197 83
imp 194 198
all 199
all 200
imp 181 180
imp 102 202
all 203
all 204
imp 198 98
imp 102 206
all 207
all 208
+ 51 1
= 210 5
imp 211 83
all 212
imp 213 83
imp 214 191
all 215
= 7 17
imp 217 83
all 218
imp 219 83
imp 194 220
all 221
all 222
s 121
+ 224 1
v n5
s 226
= 225 227
imp 228 83
all 229
imp 230 83
* 224 5
+ 232 106
= 233 226
* 224 1
+ 235 17
= 236 226
imp 237 198
imp 234 238
imp 231 239
all 240
all 241
all 242
all 243
all 244
all 245
s 106
+ 247 1
= 248 226
imp 249 83
all 250
imp 251 83
* 121 106
+ 253 17
= 254 226
imp 255 83
imp 252 256
imp 257 83
= 7 226
imp 259 83
all 260
imp 261 83
* 121 5
+ 263 1
= 264 226
imp 265 83
imp 262 266
imp 267 83
= 106 5
= 17 1
imp 270 83
imp 269 271
imp 272 83
imp 268 273
imp 258 274
all 275
all 276
all 277
all 278
all 279
all 280
= 17 0
= 5 106
imp 282 283
= 210 106
imp 285 83
all 286
imp 287 83
= 163 106
imp 289 83
all 290
imp 291 83
* 106 1
+ 293 17
= 294 121
imp 295 83
all 296
imp 297 83
imp 298 83
imp 292 299
imp 300 83
imp 288 301
imp 302 83
imp 284 303
imp 304 83
= 1 106
imp 282 306
= 7 106
imp 308 83
all 309
imp 310 83
+ 293 5
= 312 121
imp 313 83
all 314
imp 315 83
imp 316 83
imp 311 317
imp 318 83
imp 288 319
imp 320 83
imp 307 321
imp 322 83
imp 323 98
imp 305 324
all 325
all 326
all 327
all 328
= 5 0
imp 330 185
= 210 17
imp 332 83
all 333
imp 334 83
+ 70 5
= 336 0
imp 337 83
all 338
imp 339 83
imp 340 83
imp 220 341
imp 342 83
imp 335 343
imp 344 83
imp 331 345
imp 346 83
imp 347 185
all 348
all 349
imp 180 83
imp 351 198
all 352
all 353
s 129
+ 355 1
= 356 18
imp 357 83
all 358
imp 359 83
= 248 17
imp 361 83
all 362
imp 363 83
imp 360 364
all 365
all 366
all 367
= 163 247
imp 369 83
all 370
imp 371 83
= 162 0
= 1 6
imp 373 374
= 210 247
imp 376 83
all 377
imp 378 83
= 7 247
imp 380 83
all 381
imp 382 83
* 247 1
+ 384 5
= 385 162
imp 386 83
all 387
imp 388 83
imp 389 83
imp 383 390
imp 391 83
imp 379 392
imp 393 83
imp 375 394
imp 395 83
imp 372 396
= 1 5
imp 364 398
imp 399 83
imp 397 400
imp 401 83
imp 402 399
all 403
all 404
all 405
imp 292 374
imp 402 407
all 408
all 409
all 410
= 163 162
imp 412 83
all 413
imp 414 83
= 6 0
imp 416 374
= 210 162
imp 418 83
all 419
imp 420 83
= 7 162
imp 422 83
all 423
imp 424 83
* 162 1
+ 426 5
= 427 162
imp 428 83
all 429
imp 430 83
imp 431 83
imp 425 432
imp 433 83
imp 421 434
imp 435 83
imp 417 436
imp 437 83
imp 415 438
= 163 17
imp 440 83
all 441
imp 442 83
imp 443 398
imp 444 83
imp 439 445
imp 446 83
imp 447 185
all 448
all 449
s 247
+ 451 1
= 452 121
imp 453 83
all 454
imp 455 83
= 106 0
= 5 51
imp 457 458
= 210 121
imp 460 83
all 461
imp 462 83
= 163 121
imp 464 83
all 465
imp 466 83
* 121 1
+ 468 17
= 469 51
imp 470 83
all 471
imp 472 83
imp 473 83
imp 467 474
imp 475 83
imp 463 476
imp 477 83
imp 459 478
imp 479 83
= 1 18
imp 457 481
= 7 121
imp 483 83
all 484
imp 485 83
+ 468 5
+ 106 17
= 487 488
imp 489 83
all 490
imp 491 83
imp 492 83
imp 486 493
imp 494 83
imp 463 495
imp 496 83
imp 482 497
imp 498 83
= 1 162
imp 499 500
imp 480 501
imp 456 502
all 503
all 504
all 505
all 506
= 163 224
imp 508 83
all 509
imp 510 83
= 247 0
imp 512 374
= 210 224
imp 514 83
all 515
imp 516 83
= 7 224
imp 518 83
all 519
imp 520 83
+ 235 5
= 522 162
imp 523 83
all 524
imp 525 83
imp 526 83
imp 521 527
imp 528 83
imp 517 529
imp 530 83
imp 513 531
imp 532 83
imp 511 533
= 225 17
imp 535 83
all 536
imp 537 83
imp 538 398
imp 539 83
imp 534 540
imp 541 83
= 248 121
imp 543 83
all 544
imp 545 83
= 5 17
imp 546 547
= 5 162
imp 126 549
imp 550 83
imp 548 551
imp 552 83
imp 553 500
imp 542 554
all 555
all 556
all 557
all 558
= 18 1
imp 560 115
all 561
all 562
all 563
imp 198 83
imp 180 565
all 566
all 567
v n6
+ 569 106
= 570 226
+ 569 17
= 572 121
+ 569 5
= 574 1
= 248 224
imp 576 83
all 577
imp 578 83
imp 512 549
= 236 247
imp 581 83
all 582
imp 583 83
imp 584 83
imp 511 585
imp 586 83
imp 517 587
imp 588 83
imp 580 589
imp 590 83
imp 579 591
= 225 106
imp 593 83
all 594
imp 595 83
imp 596 547
imp 597 83
imp 592 598
imp 599 83
s 569
+ 601 1
= 602 226
imp 603 83
all 604
imp 605 83
= 1 121
imp 606 607
imp 600 608
imp 575 609
imp 573 610
imp 571 611
all 612
all 613
all 614
all 615
all 616
all 617
all 618
= 121 226
= 1 569
imp 620 621
imp 600 622
imp 575 623
imp 573 624
imp 571 625
all 626
all 627
all 628
all 629
all 630
all 631
all 632
+ 227 1
= 634 569
imp 635 83
all 636
imp 637 83
= 1 224
imp 638 639
imp 600 640
imp 575 641
imp 573 642
imp 571 643
all 644
all 645
all 646
all 647
all 648
all 649
all 650
imp 651 83
imp 633 652
imp 653 83
imp 654 83
imp 619 655
imp 656 83
imp 657 83
imp 568 658
imp 659 83
imp 660 83
imp 564 661
imp 662 83
imp 559 83
imp 350 664
imp 665 83
imp 666 83
imp 507 667
imp 668 83
imp 669 83
imp 450 670
imp 671 83
imp 672 83
imp 411 673
imp 674 83
imp 675 83
imp 406 676
imp 677 83
hyp
mp 406 679 679
mp 411 679 679
mp 450 679 679
mp 507 679 679
mp 350 679 679
mp 559 684 679
intro 685
mp 666 683 686
intro 687
mp 669 682 688
intro 689
mp 672 681 690
intro 691
mp 675 680 692
intro 693
mp 678 679 694
mp 564 679 679
mp 568 679 679
mp 619 679 679
mp 633 679 679
mp 651 699 679
intro 700
mp 654 698 701
intro 702
mp 657 697 703
intro 704
mp 660 696 705
intro 706
mp 663 695 707
intro 708
intro 709
v n7
+ 711 17
= 712 1
+ 569 162
+ 711 247
= 715 187
= 715 1
+ 17 569
+ 51 718
s 572
+ 711 106
s 721
= 1 722
= 722 1
+ 718 51
+ 106 711
+ 726 51
= 727 1
+ 51 569
+ 17 729
+ 106 210
+ 51 107
= 731 732
+ 121 8
+ 5 122
= 734 735
all 736
spec 34 17 679
spec 737 51 738
spec 733 569 739
+ 569 51
+ 17 741
+ 711 51
+ 106 743
= 744 107
+ 711 1
+ 1 711
= 746 747
spec 15 569 679
spec 748 51 749
refl 742
law 751
subst 745 741 729 750 752
+ 726 1
+ 106 746
= 754 755
+ 121 5
+ 757 1
= 758 734
all 759
spec 23 17 679
spec 760 569 761
spec 756 51 762
subst 728 742 730 753 763
subst 728 730 719 740 764
s 718
= 1 727
+ 718 0
s 768
+ 726 0
s 770
= 771 187
add0 718
law 773
refl 769
law 775
subst 772 768 718 774 776
addS 718 0
law 778
subst 728 769 766 777 779
refl 725
law 781
subst 767 725 766 780 782
= 722 187
spec 748 17 749
refl 720
law 786
subst 784 572 718 785 787
subst 724 766 725 783 788
subst 724 725 719 765 789
subst 723 720 719 790 787
+ 51 17
+ 569 792
+ 51 106
+ 711 794
= 795 1
+ 51 572
+ 51 721
= 798 210
refl 797
law 800
subst 799 572 718 785 801
+ 711 210
+ 51 746
= 803 804
v n8
+ 806 8
+ 806 1
+ 5 808
= 807 809
all 810
spec 34 569 679
spec 811 51 812
spec 805 17 813
subst 796 797 719 802 814
= 715 746
= 247 1
+ 17 51
+ 1 106
= 107 819
spec 15 17 679
spec 820 51 821
+ 106 51
= 1 823
= 823 1
+ 17 0
s 826
+ 106 0
s 828
= 829 187
add0 17
law 831
refl 827
law 833
subst 830 826 17 832 834
addS 17 0
law 836
subst 825 827 162 835 837
refl 818
law 839
subst 824 818 162 838 840
subst 817 818 792 822 841
refl 714
law 843
subst 816 162 792 842 844
subst 717 793 719 815 845
subst 717 719 720 791 846
subst 716 572 121 679 847
= 746 715
= 1 17
refl 5
law 851
subst 850 5 162 679 852
subst 849 162 5 853 844
subst 713 714 224 848 854
= 1 712
refl 574
law 857
subst 856 574 1 679 858
subst 98 574 224 855 859
intro 860
= 224 0
= 1 247
imp 862 863
= 210 227
imp 865 83
all 866
imp 867 83
= 7 227
imp 869 83
all 870
imp 871 83
* 227 1
+ 873 5
= 874 224
imp 875 83
all 876
imp 877 83
imp 878 83
imp 872 879
imp 880 83
imp 868 881
imp 882 83
imp 864 883
imp 884 83
imp 231 885
= 634 121
imp 887 83
all 888
imp 889 83
imp 890 306
imp 891 83
imp 886 892
imp 893 83
= 225 226
imp 895 83
all 896
imp 897 83
imp 898 863
imp 894 899
= 163 601
imp 901 83
all 902
imp 903 83
= 227 0
imp 905 374
= 210 601
imp 907 83
all 908
imp 909 83
= 7 601
imp 911 83
all 912
imp 913 83
* 601 1
+ 915 5
= 916 162
imp 917 83
all 918
imp 919 83
imp 920 83
imp 914 921
imp 922 83
imp 910 923
imp 924 83
imp 906 925
imp 926 83
imp 904 927
= 602 17
imp 929 83
all 930
imp 931 83
imp 932 398
imp 933 83
imp 928 934
imp 935 83
= 163 569
imp 937 83
all 938
imp 939 83
imp 940 374
imp 936 941
all 942
spec 410 106 679
spec 943 17 944
spec 900 5 945
mp 600 946 679
mp 546 947 679
mp 549 861 948
intro 949
s 726
+ 951 1
+ 121 711
= 952 953
imp 954 83
all 955
imp 956 83
s 757
+ 958 1
+ 226 5
= 959 960
imp 961 83
all 962
imp 963 83
imp 964 898
s 960
+ 966 1
= 967 18
imp 968 83
all 969
imp 970 83
= 634 17
imp 972 83
all 973
imp 974 83
imp 971 975
all 976
spec 367 17 679
spec 977 106 978
spec 965 569 979
+ 121 806
s 981
+ 982 1
= 983 5
imp 984 83
all 985
imp 986 83
+ 106 569
spec 748 106 749
+ 806 226
= 7 990
imp 991 83
all 992
imp 993 83
+ 806 121
s 995
+ 996 1
= 997 5
imp 998 83
all 999
imp 1000 83
+ 711 121
= 1 1002
refl 570
law 1004
subst 1003 570 226 679 1005
= 7 711
imp 1007 83
all 1008
imp 1009 83
= 1 721
refl 572
law 1012
subst 1011 572 121 679 1013
subst 1010 121 572 1014 679
subst 1001 226 570 1006 1015
subst 994 572 718 785 1016
subst 987 570 988 989 1017
mp 957 980 1018
mp 546 950 1019
intro 1020
intro 1021
intro 1022
intro 1023
intro 1024
gen 1025
gen 1026
gen 1027
gen 1028
gen 1029
gen 1030
gen 1031
mp 651 710 1032
intro 1033
= 106 17
= 746 711
subst 850 5 0 679 852
add0 569
law 1038
subst 1036 0 5 1037 1039
subst 98 574 569 1040 859
intro 1041
= 225 224
imp 1043 83
all 1044
imp 1045 83
= 5 247
imp 512 1047
= 236 224
imp 1049 83
all 1050
imp 1051 83
imp 1052 83
imp 511 1053
imp 1054 83
imp 517 1055
imp 1056 83
imp 1048 1057
imp 1058 83
imp 1046 1059
= 225 121
imp 1061 83
all 1062
imp 1063 83
imp 1064 283
imp 1065 83
imp 1060 1066
imp 1067 83
= 634 227
imp 1069 83
all 1070
imp 1071 83
imp 862 639
= 874 227
imp 1074 83
all 1075
imp 1076 83
imp 1077 83
imp 872 1078
imp 1079 83
imp 868 1080
imp 1081 83
imp 1073 1082
imp 1083 83
imp 1072 1084
= 634 226
imp 1086 83
all 1087
imp 1088 83
imp 1089 607
imp 1090 83
imp 1085 1091
imp 1092 83
imp 1093 185
spec 449 106 679
spec 1094 5 1095
= 17 187
imp 862 1097
= 248 227
imp 1099 83
all 1100
imp 1101 83
+ 873 106
= 1103 6
imp 1104 83
all 1105
imp 1106 83
imp 1107 83
imp 1102 1108
imp 1109 83
imp 868 1110
imp 1111 83
imp 1098 1112
imp 1113 83
imp 872 1114
= 634 5
imp 1116 83
all 1117
imp 1118 83
imp 1119 270
imp 1120 83
imp 1115 1121
imp 1122 83
refl 106
law 1124
subst 607 106 17 679 1125
subst 1123 17 106 1126 679
mp 1068 1096 1127
mp 330 1042 1128
intro 1129
= 570 572
+ 1 121
= 1132 819
= 121 106
imp 1133 1134
+ 1 226
= 1136 13
= 226 5
imp 1137 1138
all 1139
spec 46 106 679
spec 1140 17 1141
spec 1135 569 1142
= 1002 1
= 569 1
= 1 226
refl 121
law 1147
subst 1146 121 226 679 1148
subst 1145 121 572 1014 1149
subst 1144 226 572 1150 679
mp 1131 1143 1151
mp 1035 1130 1152
intro 1153
intro 1154
intro 1155
intro 1156
intro 1157
gen 1158
gen 1159
gen 1160
gen 1161
gen 1162
gen 1163
gen 1164
mp 633 1034 1165
intro 1166
= 746 721
imp 894 891
imp 936 933
all 1170
spec 405 106 679
spec 1171 17 1172
spec 1169 5 1173
mp 600 1174 679
mp 596 1175 679
subst 850 5 17 1176 852
subst 1168 17 5 1177 1013
subst 713 572 121 679 1178
subst 98 574 121 1179 859
intro 1180
s 953
+ 1182 1
= 1183 726
imp 1184 83
all 1185
imp 1186 83
= 967 757
imp 1188 83
all 1189
imp 1190 83
imp 1191 890
s 574
+ 1193 1
= 1194 18
imp 1195 83
all 1196
imp 1197 83
imp 1198 932
all 1199
spec 367 106 679
spec 1200 17 1201
spec 1192 569 1202
+ 226 806
s 1204
+ 1205 1
= 1206 5
imp 1207 83
all 1208
imp 1209 83
= 7 995
imp 1211 83
all 1212
imp 1213 83
s 990
+ 1215 1
= 1216 5
imp 1217 83
all 1218
imp 1219 83
= 7 569
imp 1221 83
all 1222
imp 1223 83
subst 1224 226 570 1006 679
subst 1220 121 572 1014 1225
subst 1214 570 988 989 1226
subst 1210 572 718 785 1227
mp 1187 1203 1228
mp 596 1181 1229
intro 1230
intro 1231
intro 1232
intro 1233
intro 1234
gen 1235
gen 1236
gen 1237
gen 1238
gen 1239
gen 1240
gen 1241
mp 619 1167 1242
intro 1243
spec 175 5 679
= 248 5
imp 1246 83
all 1247
imp 1248 83
imp 102 1249
imp 364 1250
= 225 5
imp 1252 83
all 1253
imp 1254 83
imp 102 1255
imp 538 1256
all 1257
spec 119 6 679
spec 1258 1 1259
spec 1251 5 1260
mp 180 1261 679
mp 198 1262 679
mp 443 1245 1263
intro 1264
intro 1265
gen 1266
gen 1267
mp 568 1244 1268
intro 1269
= 122 5
imp 1271 83
all 1272
imp 1273 83
+ 828 1
= 1275 488
imp 1276 83
all 1277
imp 1278 83
= 107 828
imp 1280 83
all 1281
imp 1282 83
+ 121 0
= 122 1284
imp 1285 83
all 1286
imp 1287 83
+ 1284 1
= 1289 5
imp 1290 83
all 1291
imp 1292 83
imp 1293 1274
imp 1288 1294
+ 226 1
= 1296 17
imp 1297 83
all 1298
imp 1299 83
= 1296 5
imp 1301 83
all 1302
imp 1303 83
imp 102 1304
imp 1300 1305
all 1306
spec 119 17 679
spec 1307 826 1308
spec 1295 18 1309
= 17 826
= 106 1
imp 1312 1274
spec 104 17 679
spec 1313 826 1314
= 1 828
refl 826
law 1317
subst 1316 826 17 832 1318
mp 1311 1315 1319
mp 1283 1310 1320
+ 488 1
= 1322 488
imp 1323 83
all 1324
imp 1325 83
+ 121 106
= 1289 1327
imp 1328 83
all 1329
imp 1330 83
+ 1327 1
= 1332 5
imp 1333 83
all 1334
imp 1335 83
imp 1336 1293
imp 1331 1337
+ 226 0
+ 1339 1
= 1340 17
imp 1341 83
all 1342
imp 1343 83
= 1340 5
imp 1345 83
all 1346
imp 1347 83
imp 102 1348
imp 1344 1349
all 1350
spec 119 826 679
spec 1351 18 1352
spec 1338 18 1353
= 2 17
imp 1355 83
all 1356
imp 1357 83
= 107 106
imp 1359 83
all 1360
imp 1361 83
= 122 121
imp 1363 83
all 1364
imp 1365 83
= 1289 757
imp 1367 83
all 1368
imp 1369 83
imp 91 1370
imp 1366 1371
= 1296 226
imp 1373 83
all 1374
imp 1375 83
+ 226 17
+ 1377 1
= 1378 960
imp 1379 83
all 1380
imp 1381 83
imp 102 1382
imp 1376 1383
all 1384
+ 569 1
= 1386 106
imp 1387 83
all 1388
imp 1389 83
+ 572 1
= 1391 129
imp 1392 83
all 1393
imp 1394 83
imp 102 1395
imp 1390 1396
all 1397
all 1398
spec 138 17 679
spec 1399 17 1400
spec 1385 0 1401
spec 1372 5 1402
spec 86 17 679
mp 1362 1403 1404
spec 91 5 679
mp 1358 1405 1406
mp 1279 1354 1407
= 18 18
= 488 1
imp 1410 1336
spec 104 18 679
spec 1411 18 1412
refl 18
law 1414
mp 1409 1413 1415
mp 1326 1408 1416
mp 1279 1321 1417
subst 1274 18 1 679 1418
intro 1419
gen 1420
gen 1421
gen 1422
mp 564 1270 1423
intro 1424
imp 546 83
imp 862 500
= 874 247
imp 1428 83
all 1429
imp 1430 83
imp 1431 83
imp 872 1432
imp 1433 83
imp 868 1434
imp 1435 83
imp 1427 1436
imp 1437 83
imp 1102 1438
= 634 106
imp 1440 83
all 1441
imp 1442 83
imp 1443 850
imp 1444 83
imp 1439 1445
imp 1446 83
imp 1447 1444
spec 1171 5 1172
spec 1448 1 1449
mp 542 1450 679
= 634 6
imp 1452 83
all 1453
imp 1454 83
imp 1304 1455
spec 169 106 679
spec 1456 17 1457
mp 126 1458 679
subst 1119 162 5 853 1459
mp 538 1451 1460
subst 98 5 162 679 1461
intro 1462
mp 550 679 679
intro 1464
intro 1465
mp 552 679 1466
intro 1467
dne 1468
mp 126 1469 679
mp 549 1463 1470
intro 1471
imp 1255 83
= 8 121
imp 1474 83
all 1475
imp 1476 83
imp 1473 1477
spec 353 17 679
spec 1478 106 1479
mp 1426 1480 679
mp 126 1472 1481
mp 500 679 1482
intro 1483
imp 512 500
= 522 247
imp 1486 83
all 1487
imp 1488 83
imp 1489 83
imp 521 1490
imp 1491 83
imp 517 1492
imp 1493 83
imp 1485 1494
imp 1495 83
imp 579 1496
imp 596 850
imp 1498 83
imp 1497 1499
imp 1500 83
spec 900 1 945
imp 862 188
= 163 227
imp 1504 83
all 1505
imp 1506 83
+ 873 17
= 1508 6
imp 1509 83
all 1510
imp 1511 83
imp 1512 83
imp 1507 1513
imp 1514 83
imp 868 1515
imp 1516 83
imp 1503 1517
imp 1518 83
imp 872 1519
imp 1119 98
imp 1521 83
imp 1520 1522
imp 1523 83
subst 1524 5 17 679 679
mp 1501 1502 1525
mp 546 1526 679
intro 1527
mp 548 679 679
intro 1529
intro 1530
mp 552 679 1531
intro 1532
dne 1533
mp 546 1534 679
mp 547 1528 1535
mp 500 679 1536
intro 1537
mp 1426 1484 1538
intro 1539
dne 1540
intro 1541
intro 1542
gen 1543
gen 1544
gen 1545
gen 1546
mp 559 1425 1547
intro 1548
imp 282 185
= 312 0
imp 1551 83
all 1552
imp 1553 83
imp 1554 83
imp 311 1555
imp 1556 83
imp 288 1557
imp 1558 83
imp 1550 1559
imp 1560 83
imp 1561 185
spec 349 5 679
spec 1562 1 1563
mp 347 1564 679
intro 1565
gen 1566
gen 1567
mp 350 1549 1568
intro 1569
= 162 162
imp 457 1571
+ 468 247
= 1573 247
imp 1574 83
all 1575
imp 1576 83
imp 1577 83
imp 456 1578
imp 1579 83
imp 463 1580
imp 1581 83
imp 1572 1582
imp 1583 83
imp 457 500
= 487 247
imp 1586 83
all 1587
imp 1588 83
imp 1589 83
imp 486 1590
imp 1591 83
imp 463 1592
imp 1593 83
imp 1585 1594
imp 1595 83
= 121 0
imp 1597 1047
= 210 226
imp 1599 83
all 1600
imp 1601 83
= 163 226
imp 1603 83
all 1604
imp 1605 83
* 226 1
+ 1607 17
= 1608 224
imp 1609 83
all 1610
imp 1611 83
imp 1612 83
imp 1606 1613
imp 1614 83
imp 1602 1615
imp 1616 83
imp 1598 1617
imp 1618 83
imp 1597 863
+ 1607 5
= 1621 224
imp 1622 83
all 1623
imp 1624 83
imp 1625 83
imp 262 1626
imp 1627 83
imp 1602 1628
imp 1629 83
imp 1620 1630
imp 1631 83
imp 1632 98
imp 1619 1633
= 226 0
= 5 224
imp 1635 1636
= 210 569
imp 1638 83
all 1639
imp 1640 83
* 569 1
+ 1642 17
= 1643 227
imp 1644 83
all 1645
imp 1646 83
imp 1647 83
imp 940 1648
imp 1649 83
imp 1641 1650
imp 1651 83
imp 1637 1652
imp 1653 83
imp 1635 639
+ 1642 5
= 1656 227
imp 1657 83
all 1658
imp 1659 83
imp 1660 83
imp 1224 1661
imp 1662 83
imp 1641 1663
imp 1664 83
imp 1655 1665
imp 1666 83
imp 1667 98
imp 1654 1668
all 1669
= 5 227
imp 282 1671
= 294 601
imp 1673 83
all 1674
imp 1675 83
imp 1676 83
imp 292 1677
imp 1678 83
imp 288 1679
imp 1680 83
imp 1672 1681
imp 1682 83
= 1 227
imp 282 1684
= 312 601
imp 1686 83
all 1687
imp 1688 83
imp 1689 83
imp 311 1690
imp 1691 83
imp 288 1692
imp 1693 83
imp 1685 1694
imp 1695 83
imp 1696 98
imp 1683 1697
all 1698
all 1699
spec 328 162 679
spec 1700 106 1701
spec 1670 1 1702
spec 1634 162 1703
imp 1597 98
= 1608 5
imp 1706 83
all 1707
imp 1708 83
imp 1709 83
imp 1606 1710
imp 1711 83
imp 1602 1712
imp 1713 83
imp 1705 1714
imp 1715 83
refl 162
law 1717
subst 863 162 792 842 1718
subst 825 792 162 1719 822
= 107 823
subst 850 5 51 679 852
subst 1721 51 5 1722 840
subst 1410 818 162 1720 1723
subst 1716 18 162 1724 679
mp 1596 1704 1725
intro 1718
mp 1572 679 1727
mp 456 679 679
* 106 0
+ 1730 162
= 1731 162
spec 1575 0 679
* 121 0
+ 1734 247
= 1735 1
+ 0 792
spec 3 792 679
+ 0 162
+ 0 247
= 1740 2
refl 1739
law 1742
subst 1741 162 792 842 1743
+ 1 247
= 1735 1745
mul0 106
law 1747
refl 1731
law 1749
subst 1746 1730 0 1748 1750
subst 1736 1739 1737 1744 1751
subst 1736 1737 792 1738 1752
subst 1736 792 162 1719 1753
mp 1732 1733 1754
intro 1755
mp 1577 1729 1756
intro 1757
intro 1758
mp 1581 1728 1759
intro 1760
mp 1584 1726 1761
intro 1762
= 51 51
imp 457 1764
s 51
+ 1766 1
= 1767 121
imp 1768 83
all 1769
imp 1770 83
+ 468 51
= 1772 51
imp 1773 83
all 1774
imp 1775 83
imp 1776 83
imp 1771 1777
imp 1778 83
imp 463 1779
imp 1780 83
imp 1765 1781
imp 1782 83
= 17 51
imp 1597 1784
+ 1607 106
= 1786 51
imp 1787 83
all 1788
imp 1789 83
imp 1790 83
imp 252 1791
imp 1792 83
imp 1602 1793
imp 1794 83
imp 1785 1795
imp 1796 83
= 1 51
imp 1597 1798
= 1621 51
imp 1800 83
all 1801
imp 1802 83
imp 1803 83
imp 262 1804
imp 1805 83
imp 1602 1806
imp 1807 83
imp 1799 1808
imp 1809 83
imp 1810 270
imp 1797 1811
imp 1635 458
= 1643 51
imp 1814 83
all 1815
imp 1816 83
imp 1817 83
imp 940 1818
imp 1819 83
imp 1641 1820
imp 1821 83
imp 1813 1822
imp 1823 83
imp 1635 1798
= 1656 51
imp 1826 83
all 1827
imp 1828 83
imp 1829 83
imp 1224 1830
imp 1831 83
imp 1641 1832
imp 1833 83
imp 1825 1834
imp 1835 83
imp 1836 98
imp 1824 1837
all 1838
imp 282 458
= 294 51
imp 1841 83
all 1842
imp 1843 83
imp 1844 83
imp 292 1845
imp 1846 83
imp 288 1847
imp 1848 83
imp 1840 1849
imp 1850 83
imp 282 1798
= 312 51
imp 1853 83
all 1854
imp 1855 83
imp 1856 83
imp 311 1857
imp 1858 83
imp 288 1859
imp 1860 83
imp 1852 1861
imp 1862 83
imp 1863 98
imp 1851 1864
all 1865
all 1866
spec 328 51 679
spec 1867 106 1868
spec 1839 5 1869
spec 1812 51 1870
mp 480 1871 679
refl 51
law 1873
intro 1874
mp 1765 679 1875
= 1767 451
imp 1877 83
all 1878
imp 1879 83
s 224
= 1767 1881
imp 1882 83
all 1883
imp 1884 83
+ 1881 1
= 1886 5
imp 1887 83
all 1888
imp 1889 83
= 1767 5
imp 1891 83
all 1892
imp 1893 83
imp 1890 1894
imp 1885 1895
= 1767 17
imp 1897 83
all 1898
imp 1899 83
imp 102 1894
imp 1900 1901
all 1902
s 162
spec 119 1766 679
spec 1903 1904 1905
spec 1896 106 1906
= 1767 6
imp 1908 83
all 1909
imp 1910 83
imp 214 1911
spec 169 51 679
spec 1912 162 1913
= 2 106
imp 1915 83
all 1916
imp 1917 83
= 210 6
imp 1919 83
all 1920
imp 1921 83
imp 91 1922
spec 169 0 679
spec 1923 17 1924
spec 91 17 679
mp 1918 1925 1926
mp 379 1914 1927
mp 1880 1907 1928
mp 456 1929 679
mp 1771 679 1930
+ 1730 51
= 1932 51
spec 1774 0 679
+ 1734 51
= 1935 1
+ 0 51
spec 3 51 679
+ 1 51
= 1935 1939
refl 1932
law 1941
subst 1940 1730 0 1748 1942
subst 1936 1937 51 1938 1943
mp 1933 1934 1944
intro 1945
mp 1776 1931 1946
intro 1947
intro 1948
mp 1780 1876 1949
intro 1950
mp 1783 1872 1951
mp 458 1763 1952
intro 1953
intro 1954
intro 1955
gen 1956
gen 1957
gen 1958
gen 1959
mp 507 1570 1960
intro 1961
= 0 6
imp 416 1963
+ 426 0
= 1965 162
imp 1966 83
all 1967
imp 1968 83
imp 1969 83
imp 421 1970
imp 1971 83
imp 421 1972
imp 1973 83
imp 1964 1974
imp 1975 83
imp 373 549
+ 384 17
= 1978 247
imp 1979 83
all 1980
imp 1981 83
imp 1982 83
imp 372 1983
imp 1984 83
imp 379 1985
imp 1986 83
imp 1977 1987
imp 1988 83
imp 373 500
= 385 247
imp 1991 83
all 1992
imp 1993 83
imp 1994 83
imp 383 1995
imp 1996 83
imp 379 1997
imp 1998 83
imp 1990 1999
imp 2000 83
imp 2001 98
imp 1989 2002
imp 512 863
= 522 224
imp 2005 83
all 2006
imp 2007 83
imp 2008 83
imp 521 2009
imp 2010 83
imp 517 2011
imp 2012 83
imp 2004 2013
imp 2014 83
imp 2015 98
imp 1059 2016
all 2017
imp 282 1636
= 294 227
imp 2020 83
all 2021
imp 2022 83
imp 2023 83
imp 292 2024
imp 2025 83
imp 288 2026
imp 2027 83
imp 2019 2028
imp 2029 83
imp 282 639
= 312 227
imp 2032 83
all 2033
imp 2034 83
imp 2035 83
imp 311 2036
imp 2037 83
imp 288 2038
imp 2039 83
imp 2031 2040
imp 2041 83
imp 2042 98
imp 2030 2043
all 2044
all 2045
spec 328 6 679
spec 2046 6 2047
spec 2018 1 2048
spec 2003 0 2049
mp 439 679 679
intro 2051
intro 2052
mp 446 679 2053
intro 2054
dne 2055
spec 86 6 679
mp 415 2056 2057
mp 438 2050 2058
refl 6
law 2060
subst 500 6 0 679 2061
intro 2062
mp 1964 679 2063
mp 421 679 679
* 6 51
+ 2066 0
= 2067 6
spec 1967 51 679
* 162 51
+ 2070 0
= 2071 1
+ 51 5
= 162 1
+ 5 51
= 25 42
spec 15 5 679
spec 2076 51 2077
= 1 818
= 818 1
+ 5 0
s 2081
= 827 187
add0 5
law 2084
refl 2082
law 2086
subst 2083 2081 5 2085 2087
addS 5 0
law 2089
subst 2080 2082 6 2088 2090
refl 2075
law 2092
subst 2079 2075 6 2091 2093
subst 2074 2075 2073 2078 2094
subst 500 6 2073 2095 2061
+ 2073 0
add0 2073
law 2098
+ 1 0
= 2071 2100
= 2070 1
* 2073 51
* 792 51
= 2104 1
* 51 51
* 5 51
+ 2106 2107
* 17 51
+ 2106 2109
= 2110 1
+ 51 2107
+ 51 2109
= 2113 210
spec 53 5 679
refl 2112
law 2116
subst 2114 2107 5 2115 2117
+ 1 2109
= 2110 2119
spec 56 51 679
refl 2108
law 2122
subst 2120 2106 51 2121 2123
subst 2111 2112 2073 2118 2124
* 792 1
+ 55 70
= 2126 2127
* 2073 1
+ 55 59
= 2129 2130
all 2131
spec 80 51 679
spec 2132 5 2133
spec 2128 51 2134
subst 2105 2108 2073 2125 2135
= 2070 52
refl 2066
law 2138
subst 2137 6 2073 2095 2139
subst 2102 2103 2073 2136 2140
refl 2067
law 2142
subst 2101 2066 2073 2141 2143
subst 2072 2097 2073 2099 2144
subst 2072 2073 6 2096 2145
mp 2068 2069 2146
intro 2147
mp 1969 2065 2148
intro 2149
intro 2150
mp 1973 2064 2151
intro 2152
mp 1976 2059 2153
intro 2154
gen 2155
gen 2156
mp 450 1962 2157
intro 2158
= 6 6
imp 373 2160
+ 1904 1
= 2162 247
imp 2163 83
all 2164
imp 2165 83
+ 384 162
= 2167 162
imp 2168 83
all 2169
imp 2170 83
imp 2171 83
imp 2166 2172
imp 2173 83
imp 379 2174
imp 2175 83
imp 2161 2176
imp 2177 83
imp 1496 98
imp 591 2179
imp 862 1047
= 1508 224
imp 2182 83
all 2183
imp 2184 83
imp 2185 83
imp 1507 2186
imp 2187 83
imp 868 2188
imp 2189 83
imp 2181 2190
imp 2191 83
imp 885 98
imp 2192 2193
all 2194
spec 2046 162 2047
spec 2195 1 2196
spec 2180 6 2197
mp 397 679 679
intro 2199
intro 2200
mp 401 679 2201
intro 2202
dne 2203
= 107 247
imp 2205 83
all 2206
imp 2207 83
imp 1274 1249
imp 546 2209
spec 1258 17 1259
spec 2210 162 2211
mp 292 2212 679
spec 96 17 679
mp 2208 2213 2214
mp 372 2204 2215
mp 396 2198 2216
intro 2061
mp 2161 679 2218
= 452 6
imp 2220 83
all 2221
imp 2222 83
imp 1249 2223
spec 169 6 679
spec 2224 17 2225
mp 292 2226 679
mp 2166 679 2227
* 162 0
+ 2229 6
= 2230 6
spec 2169 0 679
* 247 0
+ 2233 162
= 2234 1
+ 0 2073
spec 3 2073 679
+ 0 6
= 1739 2
refl 2238
law 2240
subst 2239 6 2073 2095 2241
+ 1 162
= 2234 2243
= 2233 1
* 792 0
mul0 792
law 2247
* 1 0
= 2233 2249
refl 2229
law 2251
subst 2250 162 792 842 2252
subst 2245 2246 0 2248 2253
refl 2230
law 2255
subst 2244 2229 0 2254 2256
subst 2235 2238 2236 2242 2257
subst 2235 2236 2073 2237 2258
subst 2235 2073 6 2096 2259
mp 2231 2232 2260
intro 2261
mp 2171 2228 2262
intro 2263
intro 2264
mp 2175 2219 2265
intro 2266
mp 2178 2217 2267
intro 2268
intro 2269
gen 2270
gen 2271
gen 2272
mp 411 2159 2273
intro 2274
mp 399 679 679
intro 2276
intro 2277
mp 401 679 2278
intro 2279
dne 2280
mp 364 2281 679
intro 2282
intro 2283
gen 2284
gen 2285
gen 2286
mp 406 2275 2287
intro 2288
+ 247 5
+ 2290 1
= 2291 18
imp 2292 83
all 2293
imp 2294 83
+ 224 5
+ 2296 1
= 2297 129
imp 2298 83
all 2299
imp 2300 83
imp 2301 596
+ 227 5
+ 2303 1
= 2304 18
imp 2305 83
all 2306
imp 2307 83
imp 2308 975
all 2309
spec 160 162 679
spec 2310 5 2311
spec 2302 1 2312
= 2291 355
imp 2314 83
all 2315
imp 2316 83
+ 224 17
+ 2318 1
s 127
= 2319 2320
imp 2321 83
all 2322
imp 2323 83
+ 2320 1
= 2325 5
imp 2326 83
all 2327
imp 2328 83
= 2319 5
imp 2330 83
all 2331
imp 2332 83
imp 2329 2333
imp 2324 2334
+ 227 106
+ 2336 1
= 2337 17
imp 2338 83
all 2339
imp 2340 83
= 2337 5
imp 2342 83
all 2343
imp 2344 83
imp 102 2345
imp 2341 2346
all 2347
s 25
spec 119 163 679
spec 2348 2349 2350
spec 2335 8 2351
= 163 2349
= 2290 1
imp 2354 2333
spec 104 163 679
spec 2355 2349 2356
s 107
= 248 2358
spec 11 17 679
spec 2359 1 2360
mp 2353 2357 2361
mp 2317 2352 2362
mp 360 2363 679
mp 2295 2313 2364
intro 2365
gen 2366
gen 2367
gen 2368
mp 368 2289 2369
intro 2370
spec 222 1 679
spec 221 5 2372
mp 565 2373 679
mp 180 679 2374
intro 2375
dne 2376
intro 2377
gen 2378
gen 2379
mp 354 2371 2380
intro 2381
= 0 0
imp 330 2383
+ 70 0
= 2385 0
imp 2386 83
all 2387
imp 2388 83
imp 2389 83
imp 335 2390
imp 2391 83
imp 335 2392
imp 2393 83
imp 2384 2394
imp 2395 83
imp 282 330
= 294 0
imp 2398 83
all 2399
imp 2400 83
imp 2401 83
imp 292 2402
imp 2403 83
imp 288 2404
imp 2405 83
imp 2397 2406
imp 2407 83
imp 1561 98
imp 2408 2409
imp 457 330
= 469 0
imp 2412 83
all 2413
imp 2414 83
imp 2415 83
imp 467 2416
imp 2417 83
imp 463 2418
imp 2419 83
imp 2411 2420
imp 2421 83
imp 457 185
= 487 0
imp 2424 83
all 2425
imp 2426 83
imp 2427 83
imp 486 2428
imp 2429 83
imp 463 2430
imp 2431 83
imp 2423 2432
imp 2433 83
imp 2434 98
imp 2422 2435
all 2436
all 2410
all 2438
spec 328 0 679
spec 2439 5 2440
spec 2437 1 2441
spec 2410 0 2442
mp 347 2443 679
refl 0
law 2445
intro 2446
mp 2384 679 2447
mp 335 679 679
* 5 0
+ 2450 0
= 2451 0
spec 2387 0 679
* 17 0
+ 2454 0
= 2455 1
+ 0 0
add0 0
law 2458
= 2455 2100
mul0 5
law 2461
refl 2451
law 2463
subst 2460 2450 0 2462 2464
subst 2456 2457 0 2459 2465
mp 2452 2453 2466
intro 2467
mp 2389 2449 2468
intro 2469
intro 2470
mp 2393 2448 2471
intro 2472
mp 2396 2444 2473
intro 2474
gen 2475
gen 2476
mp 350 2382 2477
intro 2478
imp 282 83
imp 546 296
imp 2481 83
= 469 226
imp 2483 83
all 2484
imp 2485 83
imp 2486 83
imp 467 2487
imp 2488 83
imp 252 2484
imp 2490 83
imp 1035 83
imp 98 2492
+ 263 106
= 2494 226
imp 2495 83
imp 898 2496
imp 2497 83
* 226 17
+ 2499 121
= 2500 569
imp 2501 83
imp 638 2502
imp 2503 83
* 226 5
+ 2505 1
= 2506 569
imp 2507 83
imp 1224 2508
imp 2509 83
= 121 1
imp 2511 83
imp 37 2512
imp 2513 83
imp 2510 2514
imp 2504 2515
= 602 711
imp 2517 83
all 2518
imp 2519 83
* 569 106
+ 2521 226
= 2522 711
imp 2523 83
imp 2520 2524
imp 2525 83
* 569 5
+ 2527 1
= 2528 711
imp 2529 83
imp 1010 2530
imp 2531 83
= 226 1
imp 2533 83
imp 269 2534
imp 2535 83
imp 2532 2536
imp 2526 2537
all 2538
= 248 806
imp 2540 83
all 2541
imp 2542 83
* 711 121
+ 2544 17
= 2545 806
imp 2546 83
imp 2543 2547
imp 2548 83
= 7 806
imp 2550 83
all 2551
imp 2552 83
* 711 5
+ 2554 1
= 2555 806
imp 2556 83
imp 2553 2557
imp 2558 83
= 121 5
imp 2560 271
imp 2561 83
imp 2559 2562
imp 2549 2563
all 2564
all 2565
v n9
= 248 2567
imp 2568 83
all 2569
imp 2570 83
* 806 106
+ 2572 17
= 2573 2567
imp 2574 83
imp 2571 2575
imp 2576 83
= 7 2567
imp 2578 83
all 2579
imp 2580 83
* 806 5
+ 2582 1
= 2583 2567
imp 2584 83
imp 2581 2585
imp 2586 83
imp 2587 273
imp 2577 2588
all 2589
all 2590
all 2591
v n10
= 254 2593
imp 2594 83
imp 252 2595
imp 2596 83
= 264 2593
imp 2598 83
imp 262 2599
imp 2600 83
imp 2601 273
imp 2597 2602
all 2603
all 2604
all 2605
all 2606
spec 280 226 679
spec 2607 121 2608
spec 2592 5 2609
spec 2566 106 2610
spec 2539 1 2611
spec 2516 17 2612
mp 2498 2613 679
mp 2491 2614 679
mp 1035 679 679
intro 2616
intro 2617
mp 2493 2615 2618
intro 2619
dne 2620
intro 2621
mp 252 679 679
mp 2483 2623 679
intro 2624
mp 2491 2622 2625
mp 1035 679 2626
intro 2627
gen 2628
mp 2485 679 2629
intro 2630
dne 2631
intro 2632
mp 2486 679 679
intro 2634
intro 2635
mp 2488 679 2636
intro 2637
dne 2638
mp 2486 2633 2639
intro 2640
mp 467 679 679
intro 2642
intro 2643
mp 2488 679 2644
intro 2645
dne 2646
mp 467 2641 2647
intro 2648
= 5 121
imp 457 2650
imp 463 2489
imp 2652 83
imp 2651 2653
mp 2652 679 679
intro 2655
intro 2656
mp 2654 679 2657
intro 2658
dne 2659
= 0 106
imp 2661 83
= 2 121
imp 2663 83
all 2664
imp 2665 83
= 0 1
imp 2667 83
imp 2668 214
imp 91 2669
spec 204 0 679
spec 2670 106 2671
spec 91 106 679
mp 2666 2672 2673
subst 185 0 106 679 2446
mp 457 679 2675
intro 2676
mp 2662 2674 2677
mp 463 2660 2678
mp 2489 2649 2679
intro 2680
mp 546 679 679
mp 295 2682 679
intro 2683
mp 2482 2681 2684
mp 37 679 2685
intro 2686
gen 2687
mp 297 679 2688
intro 2689
dne 2690
intro 2691
mp 298 679 679
intro 2693
intro 2694
mp 300 679 2695
intro 2696
dne 2697
mp 298 2692 2698
intro 2699
mp 292 679 679
intro 2701
intro 2702
mp 300 679 2703
intro 2704
dne 2705
mp 292 2700 2706
intro 2707
mp 302 679 679
intro 2709
intro 2710
mp 304 679 2711
intro 2712
dne 2713
= 0 17
imp 2715 83
spec 2670 17 2671
mp 1918 2717 1926
subst 185 0 17 679 2446
mp 282 679 2719
intro 2720
mp 2716 2718 2721
mp 288 2714 2722
mp 301 2708 2723
mp 98 679 2724
intro 2725
mp 307 679 679
intro 2727
intro 2728
mp 322 679 2729
intro 2730
dne 2731
mp 282 2732 679
refl 1
law 2734
subst 398 1 106 2733 2735
mp 284 679 679
intro 2737
intro 2738
mp 304 679 2739
intro 2740
dne 2741
mp 282 2742 679
subst 270 106 1 2736 2743
mp 98 679 2744
intro 2745
mp 2480 2726 2746
intro 2747
dne 2748
intro 2749
intro 2750
gen 2751
gen 2752
gen 2753
gen 2754
mp 329 2479 2755
intro 2756
= 226 187
imp 2758 83
all 2759
spec 215 121 679
imp 1255 214
imp 517 2762
imp 102 214
imp 335 2764
all 2765
spec 119 51 679
spec 2766 162 2767
spec 2763 121 2768
mp 379 2769 1927
intro 2623
intro 2771
mp 257 679 2772
intro 2773
dne 2774
mp 252 2770 2775
mp 1602 2761 2776
= 121 17
imp 269 83
imp 2778 2779
imp 2780 83
= 225 6
imp 2782 83
all 2783
imp 2784 83
* 187 121
+ 2786 106
= 2787 569
imp 2788 83
imp 2785 2789
imp 2790 83
* 187 17
+ 2792 5
= 2793 569
imp 2794 83
imp 167 2795
imp 2796 83
= 107 226
imp 2798 83
all 2799
imp 2800 83
= 1296 106
imp 2802 83
all 2803
imp 2804 83
= 1386 5
imp 2806 83
all 2807
imp 2808 83
= 8 569
imp 2810 83
all 2811
imp 2812 83
imp 2813 2533
imp 2809 2814
spec 208 121 679
spec 2815 17 2816
= 248 162
imp 2818 83
all 2819
imp 2820 83
* 6 106
+ 2822 17
= 2823 711
+ 58 121
= 2825 711
imp 2826 1477
imp 2824 2827
imp 2821 2828
= 225 247
imp 2830 83
all 2831
imp 2832 83
* 162 5
+ 2834 106
= 2835 806
+ 426 226
= 2837 806
imp 2838 198
imp 2836 2839
imp 2833 2840
all 2841
= 634 224
imp 2843 83
all 2844
imp 2845 83
* 247 5
+ 2847 121
= 2848 2567
= 1978 2567
imp 2850 198
imp 2849 2851
imp 2846 2852
all 2853
all 2854
= 233 2593
= 236 2593
imp 2857 198
imp 2856 2858
imp 231 2859
all 2860
all 2861
all 2862
v n11
= 233 2864
= 236 2864
imp 2866 198
imp 2865 2867
imp 231 2868
all 2869
all 2870
all 2871
all 2872
spec 245 569 679
spec 2873 1 2874
spec 2863 5 2875
spec 2855 106 2876
spec 2842 17 2877
spec 2829 121 2878
mp 167 2879 679
mp 2794 2880 679
mp 2788 2881 679
mp 2805 2817 2882
= 634 162
imp 2884 83
all 2885
imp 2886 83
* 6 226
+ 2888 121
= 2889 711
+ 58 17
= 2891 711
imp 2892 2813
imp 2890 2893
imp 2887 2894
= 602 247
imp 2896 83
all 2897
imp 2898 83
+ 2834 226
= 2900 806
+ 426 106
= 2902 806
imp 2903 198
imp 2901 2904
imp 2899 2905
all 2906
s 711
+ 2908 1
= 2909 224
imp 2910 83
all 2911
imp 2912 83
+ 2847 569
= 2914 2567
imp 2915 2851
imp 2913 2916
all 2917
all 2918
spec 2863 106 2875
spec 2919 5 2920
spec 2907 121 2921
spec 2895 17 2922
mp 2785 2923 679
mp 2788 2924 679
mp 2794 2925 679
mp 2801 2883 2926
mp 2778 679 2927
+ 2786 5
= 2787 2929
= 1132 42
imp 2931 2778
spec 1140 5 1141
spec 2932 2786 2933
= 2889 1
= 711 1
= 2823 2891
subst 1146 121 17 2927 1148
refl 2793
law 2939
subst 2937 17 121 2938 2940
= 1 2823
subst 2942 2793 569 679 2940
subst 2936 2793 2929 2941 2943
subst 2935 569 2929 2944 679
mp 2930 2934 2945
mp 269 2928 2946
intro 2947
intro 2948
mp 2794 679 679
intro 2950
intro 2951
mp 2796 679 2952
intro 2953
dne 2954
mp 2794 2949 2955
intro 2956
mp 167 679 679
intro 2958
intro 2959
mp 2796 679 2960
intro 2961
dne 2962
mp 167 2957 2963
intro 2964
* 1 106
+ 2966 17
= 2967 711
imp 2968 83
imp 1249 2969
imp 2970 83
subst 2971 226 187 679 679
mp 2797 2965 2972
intro 2973
mp 2788 679 679
intro 2975
intro 2976
mp 2790 679 2977
intro 2978
dne 2979
mp 2788 2974 2980
intro 2981
mp 2785 679 679
intro 2983
intro 2984
mp 2790 679 2985
intro 2986
dne 2987
mp 2785 2982 2988
intro 2989
* 1 226
+ 2991 121
= 2992 711
imp 2993 83
imp 1119 2994
imp 2995 83
subst 2996 226 187 679 679
mp 2791 2990 2997
mp 2781 679 2998
intro 2999
gen 3000
mp 2760 2777 3001
intro 3002
dne 3003
intro 3004
intro 3005
gen 3006
gen 3007
gen 3008
gen 3009
gen 3010
gen 3011
mp 281 2757 3012
intro 3013
* 227 17
+ 3015 121
s 3016
+ 3017 1
= 3018 3016
imp 3019 83
all 3020
imp 3021 83
spec 175 233 679
* 227 5
+ 3024 106
+ 3025 1
= 3026 3016
imp 3027 83
all 3028
imp 3029 83
= 3018 3025
imp 3031 83
all 3032
imp 3033 83
* 601 106
+ 3035 226
s 3036
+ 3037 1
* 601 17
+ 3039 121
= 3038 3040
imp 3041 83
all 3042
imp 3043 83
+ 3040 1
= 3045 5
imp 3046 83
all 3047
imp 3048 83
= 3038 5
imp 3050 83
all 3051
imp 3052 83
imp 3049 3053
imp 3044 3054
* 2908 121
+ 3056 569
s 3057
+ 3058 1
= 3059 17
imp 3060 83
all 3061
imp 3062 83
= 3059 5
imp 3064 83
all 3065
imp 3066 83
imp 102 3067
imp 3063 3068
all 3069
s 233
spec 119 3071 679
spec 3070 236 3072
spec 3055 233 3073
+ 3015 227
+ 3075 1
= 3076 3025
imp 3077 83
all 3078
imp 3079 83
= 3018 3075
imp 3081 83
all 3082
imp 3083 83
+ 3035 601
= 3038 3085
imp 3086 83
all 3087
imp 3088 83
+ 3085 1
= 3090 5
imp 3091 83
all 3092
imp 3093 83
imp 3094 3053
imp 3089 3095
+ 232 224
spec 3070 3097 3072
spec 3096 236 3098
+ 3015 224
+ 3100 1
= 3101 3075
imp 3102 83
all 3103
imp 3104 83
= 3018 3100
imp 3106 83
all 3107
imp 3108 83
+ 3035 227
= 3038 3110
imp 3111 83
all 3112
imp 3113 83
+ 3110 1
= 3115 5
imp 3116 83
all 3117
imp 3118 83
imp 3119 3053
imp 3114 3120
+ 232 247
spec 3070 3122 3072
spec 3121 3097 3123
= 3071 3122
= 3017 1
imp 3126 3053
spec 104 3071 679
spec 3127 3122 3128
= 1 3100
addS 232 106
law 3131
refl 3122
law 3133
subst 3130 3122 3071 3132 3134
mp 3125 3129 3135
mp 3109 3124 3136
+ 3015 1
= 3138 3015
imp 3139 83
all 3140
imp 3141 83
+ 3035 1
= 3143 3035
imp 3144 83
all 3145
imp 3146 83
+ 3035 5
= 3115 3148
imp 3149 83
all 3150
imp 3151 83
imp 1119 3152
imp 3147 3153
+ 3056 1
= 3155 3056
imp 3156 83
all 3157
imp 3158 83
+ 3056 17
+ 3160 1
+ 3056 5
= 3161 3162
imp 3163 83
all 3164
imp 3165 83
imp 102 3166
imp 3159 3167
all 3168
s 806
* 3170 226
+ 3171 1
= 3172 106
imp 3173 83
all 3174
imp 3175 83
+ 3171 17
+ 3177 1
= 3178 129
imp 3179 83
all 3180
imp 3181 83
imp 102 3182
imp 3176 3183
all 3184
all 3185
spec 138 232 679
spec 3186 232 3187
spec 3169 247 3188
spec 3154 224 3189
spec 86 232 679
mp 3142 3190 3191
mp 231 3192 679
mp 3105 3137 3193
mp 3084 3099 3194
+ 3024 1
= 3196 3025
imp 3197 83
all 3198
imp 3199 83
= 3076 3024
imp 3201 83
all 3202
imp 3203 83
= 3090 3039
imp 3205 83
all 3206
imp 3207 83
+ 3039 1
= 3209 5
imp 3210 83
all 3211
imp 3212 83
imp 3213 3094
imp 3208 3214
+ 3056 2908
+ 3216 1
= 3217 17
imp 3218 83
all 3219
imp 3220 83
= 3217 5
imp 3222 83
all 3223
imp 3224 83
imp 102 3225
imp 3221 3226
all 3227
spec 119 3097 679
spec 3228 235 3229
spec 3215 236 3230
* 227 162
+ 3232 1
= 3233 3024
imp 3234 83
all 3235
imp 3236 83
= 3076 3232
imp 3238 83
all 3239
imp 3240 83
* 601 247
= 3090 3242
imp 3243 83
all 3244
imp 3245 83
+ 3242 1
= 3247 5
imp 3248 83
all 3249
imp 3250 83
imp 3251 3094
imp 3246 3252
* 224 6
spec 3228 3254 3229
spec 3253 235 3255
= 3097 3254
= 3075 1
imp 3258 3094
spec 104 3097 679
spec 3259 3254 3260
= 1 3232
mulS 224 5
law 3263
refl 3254
law 3265
subst 3262 3254 3097 3264 3266
mp 3257 3261 3267
mp 3241 3256 3268
= 602 601
imp 3270 83
all 3271
imp 3272 83
* 601 5
= 3247 3274
imp 3275 83
all 3276
imp 3277 83
imp 1249 3278
imp 3273 3279
= 2909 2908
imp 3281 83
all 3282
imp 3283 83
* 2908 17
+ 3285 1
* 2908 5
= 3286 3287
imp 3288 83
all 3289
imp 3290 83
imp 102 3291
imp 3284 3292
all 3293
+ 3170 1
= 3295 106
imp 3296 83
all 3297
imp 3298 83
* 3170 17
+ 3300 1
= 3301 142
imp 3302 83
all 3303
imp 3304 83
imp 102 3305
imp 3299 3306
all 3307
all 3308
spec 151 224 679
spec 3309 224 3310
spec 3294 6 3311
spec 3280 1 3312
spec 86 224 679
mp 1072 3313 3314
mp 180 3315 679
mp 3237 3269 3316
mp 3204 3231 3317
= 236 236
spec 3198 17 679
refl 236
law 3321
mp 3319 3320 3322
intro 3323
mp 3200 3318 3324
mp 3080 3195 3325
mp 3034 3074 3326
= 236 233
= 3025 1
imp 3329 3049
spec 104 236 679
spec 3330 233 3331
= 1 3016
refl 233
law 3334
subst 3333 233 226 679 3335
subst 3329 226 233 3336 679
mp 3328 3332 3337
mp 3030 3327 3338
mp 3022 3023 3339
intro 3340
mp 180 3341 2374
intro 3342
dne 3343
intro 3344
intro 3345
intro 3346
gen 3347
gen 3348
gen 3349
gen 3350
gen 3351
gen 3352
mp 246 3014 3353
intro 3354
imp 398 83
spec 204 1 679
spec 203 5 3357
imp 115 83
= 8 106
imp 3360 83
all 3361
imp 3362 83
imp 3359 3363
spec 200 5 679
spec 3364 1 3365
mp 194 3366 679
mp 198 3358 3367
imp 270 115
spec 104 5 679
spec 3369 1 3370
subst 398 1 5 679 2735
mp 98 3371 3372
mp 102 679 3373
intro 3374
mp 3356 3368 3375
intro 3376
gen 3377
gen 3378
mp 223 3355 3379
intro 3380
spec 192 1 679
imp 214 2668
spec 183 0 679
spec 3383 1 3384
mp 214 3385 679
subst 398 1 0 679 2735
mp 2667 3386 3387
intro 3388
mp 186 3382 3389
intro 3390
gen 3391
mp 216 3381 3392
intro 3393
imp 271 1249
imp 115 3395
spec 204 5 679
spec 3396 1 3397
mp 102 3398 679
mp 181 3399 679
mp 180 1261 3400
mp 198 3401 679
mp 443 1245 3402
intro 3403
dne 3404
intro 3405
intro 3406
gen 3407
gen 3408
mp 209 3394 3409
intro 3410
mp 186 3382 679
spec 594 1 679
= 2296 1
= 1 127
refl 129
law 3416
subst 3415 129 17 679 3417
refl 17
law 3419
subst 306 17 129 3418 3420
= 2296 122
subst 850 5 187 679 852
+ 51 819
+ 106 187
+ 121 6
= 1 3426
= 3426 1
+ 121 2073
= 3429 1
+ 51 757
= 3431 210
= 122 1132
spec 15 106 679
spec 3433 1 3434
refl 732
law 3436
subst 3432 107 819 3435 3437
+ 121 210
+ 51 122
= 3439 3440
+ 226 8
+ 5 1296
= 3442 3443
all 3444
spec 34 106 679
spec 3445 51 3446
spec 3441 1 3447
subst 3430 732 3424 3438 3448
= 3426 122
= 6 1
spec 15 1 679
spec 14 51 3452
= 1 2075
= 2075 1
s 2100
= 2082 187
add0 1
law 3458
refl 3456
law 3460
subst 3457 2100 1 3459 3461
addS 1 0
law 3463
subst 3455 3456 187 3462 3464
refl 1939
law 3466
subst 3454 1939 187 3465 3467
subst 3451 1939 210 3453 3468
refl 3425
law 3470
subst 3450 187 210 3469 3471
subst 3428 731 3424 3449 3472
subst 3427 3425 3424 3473 3471
+ 794 1
+ 51 121
+ 3476 5
= 3477 1
+ 3476 1
= 3479 3440
+ 2073 1
+ 51 8
= 3481 3482
all 3483
spec 23 51 679
spec 3484 106 3485
spec 3480 1 3486
subst 3478 732 3424 3438 3487
= 2296 13
= 224 1
spec 3433 51 3434
+ 121 51
= 1 3492
= 3492 1
s 1284
= 3495 187
add0 106
law 3497
refl 829
law 3499
subst 3496 828 106 3498 3500
addS 106 0
law 3502
subst 3494 829 247 3501 3503
refl 823
law 3505
subst 3493 823 247 3504 3506
subst 3490 823 794 3491 3507
refl 248
law 3509
subst 3489 247 794 3508 3510
subst 3414 3475 3424 3488 3511
subst 3414 3424 3425 3474 3512
subst 3422 187 5 3423 3513
subst 3414 129 17 3421 3514
mp 361 3413 3515
intro 3516
mp 596 679 3517
intro 3518
gen 3519
mp 190 3412 3520
intro 3521
dne 3522
mp 364 679 3523
intro 3524
= 106 107
subst 3526 0 1 3387 1319
subst 1312 25 5 679 3527
mp 37 679 3528
intro 3529
dne 3530
mp 364 679 3531
intro 3532
mp 186 3525 3533
intro 3534
dne 3535
mp 364 679 3536
intro 3537
gen 3538
mp 101 679 3539
intro 3540
dne 3541
intro 3542
intro 3543
gen 3544
gen 3545
mp 205 3411 3546
intro 3547
= 8 162
imp 3549 83
all 3550
imp 3551 83
imp 351 3552
all 3553
imp 200 3554
all 3555
imp 91 83
= 8 0
imp 3558 83
all 3559
imp 3560 83
imp 3557 3561
all 3562
ind 200
spec 91 1 679
mp 91 679 3565
intro 3566
dne 3567
intro 3568
gen 3569
mp 3563 3564 3570
= 25 247
imp 3572 83
all 3573
imp 3574 83
= 8 224
imp 3576 83
all 3577
imp 3578 83
spec 169 1 679
spec 168 17 3580
imp 1274 83
imp 3582 1477
spec 3583 1 679
imp 1274 2785
spec 169 17 679
spec 3585 1 3586
mp 115 3587 679
subst 1255 187 5 3423 3588
mp 364 679 3589
intro 3590
mp 3359 3584 3591
mp 3363 3581 3592
subst 3579 187 5 3423 3593
mp 3575 679 3594
intro 3595
gen 3596
mp 190 3412 3597
intro 3598
dne 3599
mp 3552 679 3600
intro 3601
= 8 247
imp 3603 83
all 3604
imp 3605 83
spec 91 6 679
subst 3606 0 1 3387 3607
mp 3552 679 3608
intro 3609
mp 186 3602 3610
intro 3611
dne 3612
intro 3613
gen 3614
intro 3615
gen 3616
mp 3556 3571 3617
mp 201 3548 3618
intro 3619
= 187 0
imp 3621 83
= 6 187
imp 3623 83
all 3624
imp 3625 83
imp 3622 3626
imp 192 3627
all 3628
imp 2383 83
= 0 187
imp 3631 83
all 3632
imp 3633 83
imp 3630 3634
ind 192
mp 2383 679 2446
intro 3637
dne 3638
intro 3639
mp 3635 3636 3640
= 187 187
spec 3624 1 679
refl 187
law 3644
mp 3642 3643 3645
intro 3646
intro 3647
intro 3648
gen 3649
mp 3629 3641 3650
mp 193 3620 3651
intro 3652
spec 104 1 679
spec 103 5 3654
subst 850 5 1 679 852
mp 398 3655 3656
mp 198 1262 3657
mp 443 1245 3658
intro 3659
intro 3660
gen 3661
gen 3662
mp 184 3653 3663
intro 3664
nz 1
law 3666
+ 5 187
= 3668 2081
+ 1 6
= 3670 2100
imp 3671 416
= 2243 13
= 162 5
imp 3673 3674
all 3675
spec 46 187 679
spec 3676 0 3677
spec 3672 5 3678
+ 17 6
= 3680 1
+ 162 5
= 3682 1
= 1 826
refl 2081
law 3685
subst 3684 2081 5 2085 3686
subst 3683 5 2081 3687 679
+ 51 13
= 1 3682
+ 792 5
= 3691 1
+ 51 18
= 3693 210
spec 2076 1 2077
refl 3482
law 3696
subst 3694 8 13 3695 3697
+ 792 1
+ 51 25
= 3699 3700
spec 3484 5 3485
spec 3701 1 3702
subst 3692 3482 3689 3698 3703
= 3682 13
refl 7
law 3706
subst 3705 6 2073 2095 3707
subst 3683 3481 3689 3704 3708
subst 3690 7 3689 3709 3707
+ 5 210
+ 17 2073
= 3712 1
+ 17 210
= 3714 3700
+ 106 8
+ 5 107
= 3716 3717
all 3718
spec 34 5 679
spec 3719 51 3720
spec 3715 1 3721
subst 3713 3482 3689 3698 3722
= 3680 25
refl 3668
law 3725
subst 3724 187 210 3469 3726
subst 3681 3711 3689 3723 3727
subst 3681 3689 7 3710 3728
subst 3681 7 2081 3688 3729
mp 3669 3679 3730
mp 3621 3667 3731
mp 83 679 3732
intro 3733
gen 3734
mp 173 679 3735
intro 3736
dne 3737
intro 3738
gen 3739
mp 176 3665 3740
intro 3741
spec 2819 1 679
= 2290 187
= 1 129
refl 25
law 3746
subst 3745 25 5 679 3747
subst 850 5 25 3748 852
+ 51 42
= 1 355
= 355 1
+ 42 51
+ 5 106
+ 3754 51
= 3755 1
+ 1 792
= 3711 3482
spec 34 1 679
spec 33 51 3759
spec 3758 17 3760
+ 1 818
+ 5 823
= 3763 8
refl 3762
law 3765
subst 3764 818 792 822 3766
+ 3754 1
= 3768 3717
spec 23 1 679
spec 22 17 3770
spec 3769 51 3771
subst 3756 3762 3757 3767 3772
subst 3756 3757 3750 3761 3773
s 42
= 1 3755
+ 42 0
s 3777
+ 3754 0
s 3779
= 3780 187
add0 42
law 3782
refl 3778
law 3784
subst 3781 3777 42 3783 3785
addS 42 0
law 3787
subst 3756 3778 3775 3786 3788
refl 3753
law 3790
subst 3776 3753 3775 3789 3791
= 355 187
spec 820 1 821
refl 2349
law 3795
subst 3793 25 42 3794 3796
subst 3752 3775 3753 3792 3797
subst 3752 3753 3750 3774 3798
subst 3751 2349 3750 3799 3796
+ 794 5
= 3801 1
+ 51 129
= 3803 210
refl 3700
law 3805
subst 3804 25 42 3794 3806
= 3475 732
spec 3484 17 3485
spec 3808 1 3809
subst 3802 3700 3750 3807 3810
= 2290 13
refl 163
law 3813
subst 3812 162 792 842 3814
subst 2354 3699 3750 3811 3815
subst 2354 3750 2349 3800 3816
subst 3744 25 5 3749 3817
mp 164 3743 3818
intro 3819
mp 2821 679 3820
intro 3821
gen 3822
mp 101 679 3823
intro 3824
dne 3825
intro 3826
gen 3827
gen 3828
mp 170 3742 3829
intro 3830
spec 124 1 679
+ 107 5
= 3833 18
= 758 107
= 757 106
imp 3835 3836
= 1378 8
= 1377 5
imp 3838 3839
all 3840
spec 40 107 679
spec 3841 17 3842
spec 3837 5 3843
+ 757 17
= 3845 1
+ 1 3754
+ 127 5
= 1 3848
= 3848 1
+ 17 121
+ 3851 5
= 3852 1
+ 5 819
spec 3719 1 3720
spec 32 106 3855
+ 17 757
= 3857 25
refl 3717
law 3859
subst 3858 107 819 3435 3860
+ 3851 1
+ 17 122
= 3862 3863
= 153 3716
all 3865
spec 23 5 679
spec 3866 106 3867
spec 3864 1 3868
subst 3853 3717 3854 3861 3869
subst 3853 3854 3847 3856 3870
= 3848 13
spec 3433 5 3434
refl 153
law 3874
subst 3872 129 3754 3873 3875
subst 3850 3768 3847 3871 3876
subst 3849 153 3847 3877 3875
+ 819 5
+ 5 121
+ 3880 17
= 3881 1
+ 1 129
+ 5 127
= 3884 8
refl 3883
law 3886
subst 3885 129 3754 3873 3887
+ 3880 1
= 3889 735
spec 22 106 3770
spec 3890 5 3891
subst 3882 3883 3847 3888 3892
= 3845 42
refl 3833
law 3895
subst 3894 107 819 3435 3896
subst 3846 3879 3847 3893 3897
subst 3846 3847 153 3878 3898
subst 3846 153 18 679 3899
mp 3834 3844 3900
mp 108 3832 3901
intro 3902
mp 126 679 3903
intro 3904
gen 3905
mp 156 679 3906
intro 3907
dne 3908
intro 3909
gen 3910
gen 3911
gen 3912
mp 161 3831 3913
intro 3914
* 226 106
+ 3916 1
= 3917 140
imp 3918 83
all 3919
imp 3920 83
* 569 121
+ 3922 1
= 3923 3916
imp 3924 83
all 3925
imp 3926 83
* 5 106
+ 3928 468
+ 3916 3929
= 3930 140
spec 3925 3929 679
* 17 121
+ 3933 64
+ 3922 3934
= 3935 2966
= 1 572
refl 960
law 3938
subst 3937 960 121 679 3939
subst 1146 121 960 3940 1148
* 572 5
+ 3933 3942
+ 3922 3943
* 572 1
= 3944 3945
= 1 757
refl 107
law 3948
subst 3947 107 17 679 3949
subst 306 17 107 3950 3420
= 3944 1
* 106 226
+ 3928 3953
+ 2991 3954
+ 64 3955
* 960 107
* 572 757
= 1 3958
= 3958 1
+ 5 226
* 3961 819
* 718 3880
= 3963 1
+ 64 3928
+ 2991 3953
+ 3965 3966
* 5 17
+ 3968 3933
* 5 569
* 121 569
+ 3970 3971
+ 3969 3972
= 3973 1
+ 3928 3966
+ 64 3975
+ 3933 3972
+ 3968 3977
+ 3968 1
= 3978 3979
+ 3970 1
+ 3933 3981
+ 3933 1
+ 3970 3983
= 3982 3984
+ 3953 8
+ 3953 1
+ 5 3987
= 3986 3988
all 3989
spec 34 3928 679
spec 3990 2991 3991
spec 3985 3953 3992
refl 3976
law 3994
subst 3980 3975 3955 3993 3995
+ 3969 1
+ 3968 3983
= 3997 3998
* 17 106
+ 4000 5
+ 4001 1
+ 4000 8
= 4002 4003
all 4004
spec 23 64 679
spec 4005 3928 4006
spec 3999 3966 4007
subst 3974 3976 3956 3996 4008
* 5 819
* 226 819
+ 4010 4011
* 17 3880
* 569 3880
+ 4013 4014
= 4015 1
+ 3965 4011
+ 3969 4014
= 4018 3997
= 4014 1
+ 1607 3916
+ 2527 3922
= 4022 1
+ 2991 3916
+ 3970 3922
= 4025 3981
* 1 569
= 1642 4027
spec 66 226 679
spec 4028 106 4029
refl 4024
law 4031
subst 4026 3916 3953 4030 4032
+ 1 3922
= 4022 4034
spec 4028 1 4029
refl 4021
law 4037
subst 4035 1607 2991 4036 4038
subst 4023 4024 3966 4033 4039
* 569 8
+ 2527 1642
= 4041 4042
* 711 8
* 711 1
+ 2554 4045
= 4044 4046
all 4047
spec 74 226 679
spec 4048 1 4049
spec 4043 106 4050
subst 4020 4021 3966 4040 4051
refl 4017
law 4053
subst 4019 4011 3966 4052 4054
+ 1 4014
= 4015 4056
= 4013 1
+ 59 3928
+ 69 3933
+ 1 3933
= 4060 4061
* 1 17
= 70 4063
spec 66 5 679
spec 4064 1 4065
refl 4059
law 4067
subst 4062 59 64 4066 4068
* 106 8
+ 142 293
= 4070 4071
all 4072
spec 74 5 679
spec 4073 1 4074
spec 72 106 4075
subst 4058 4059 3965 4069 4076
refl 4012
law 4078
subst 4057 4010 3965 4077 4079
subst 4016 4017 3967 4055 4080
* 718 1
+ 70 1642
= 4082 4083
* 129 1
+ 293 59
= 4085 4086
all 4087
spec 80 5 679
spec 4088 226 4089
spec 4084 819 4090
subst 3964 4012 3967 4081 4091
subst 3964 3967 3956 4009 4092
* 3961 107
* 718 757
= 4095 4082
refl 4094
law 4097
subst 4096 107 819 3435 4098
* 1 757
= 3958 4100
+ 1 569
= 1386 4102
spec 15 226 679
spec 4103 5 4104
refl 3957
law 4106
subst 4101 960 3961 4105 4107
subst 3960 4094 3962 4099 4108
subst 3960 3962 3956 4093 4109
subst 3959 3957 3956 4110 4107
+ 2991 3928
+ 64 4112
+ 3953 4113
+ 3970 3933
+ 3968 4115
+ 3971 4116
= 4117 1
+ 3953 4112
+ 64 4119
+ 3971 4115
+ 3968 4121
= 4122 3979
= 4121 1
+ 3953 3928
+ 2991 4125
+ 3971 3933
+ 3970 4127
= 4128 3981
+ 3971 1
+ 1 3971
= 4130 4131
spec 15 3953 679
spec 4132 3928 4133
refl 4126
law 4135
subst 4129 4125 3954 4134 4136
+ 3971 3981
+ 3970 4130
= 4138 4139
* 226 711
+ 4141 8
+ 4141 1
+ 5 4143
= 4142 4144
all 4145
spec 34 3953 679
spec 4146 2991 4147
spec 4140 3928 4148
subst 4124 4126 3955 4137 4149
refl 4120
law 4151
subst 4123 4119 3955 4150 4152
+ 3971 3979
+ 3968 4130
= 4154 4155
spec 4146 64 4147
spec 4156 4112 4157
subst 4118 4120 3956 4153 4158
* 960 1
+ 3928 4160
+ 3953 4161
+ 3971 3943
= 4163 4130
= 3943 1
+ 64 2991
+ 3928 4166
+ 3968 3970
+ 3933 4168
= 4169 1
+ 3928 2991
+ 64 4171
+ 3933 3970
+ 3968 4173
= 4174 3979
= 3983 4061
spec 15 3928 679
spec 4176 2991 4177
refl 4172
law 4179
subst 4175 4171 4112 4178 4180
+ 3933 3979
= 4182 3998
spec 3990 64 3991
spec 4183 2991 4184
subst 4170 4172 4113 4181 4185
= 3943 3983
= 3942 1
* 3961 1
* 718 5
= 4190 1
+ 59 1607
+ 69 2527
= 4193 1
+ 64 1607
+ 3968 2527
= 4196 3979
refl 4195
law 4198
subst 4197 1607 2991 4036 4199
+ 1 2527
= 4193 4201
refl 4192
law 4203
subst 4202 59 64 4066 4204
subst 4194 4195 4166 4200 4205
spec 4084 1 4090
subst 4191 4192 4166 4206 4207
= 3942 64
refl 4160
law 4210
subst 4209 960 3961 4105 4211
subst 4188 4189 4166 4208 4212
refl 4161
law 4214
subst 4187 4160 4166 4213 4215
subst 4165 4167 4113 4186 4216
refl 4162
law 4218
subst 4164 4161 4113 4217 4219
+ 1 3943
= 3944 4221
+ 3916 4161
refl 4223
law 4224
subst 4222 3916 3953 4030 4225
subst 3952 4162 4114 4220 4226
subst 3952 4114 3956 4159 4227
subst 3952 3956 3957 4111 4228
subst 3946 107 17 3951 4229
subst 3936 960 121 3941 4230
mp 3931 3932 4231
intro 4232
mp 3927 679 4233
intro 4234
gen 4235
mp 110 679 4236
intro 4237
dne 4238
mp 3921 679 4239
intro 4240
gen 4241
mp 125 679 4242
intro 4243
dne 4244
intro 4245
intro 4246
gen 4247
gen 4248
gen 4249
gen 4250
mp 152 3915 4251
intro 4252
+ 226 106
+ 4254 1
= 4255 127
imp 4256 83
all 4257
imp 4258 83
+ 569 121
+ 4260 1
= 4261 4254
imp 4262 83
all 4263
imp 4264 83
+ 4254 8
= 4266 127
spec 4263 8 679
+ 4260 18
= 4269 819
= 4269 1391
= 4269 1
+ 106 226
+ 5 4273
+ 1 4274
+ 960 107
+ 572 757
= 1 4277
= 4277 1
+ 3961 819
+ 718 3880
= 4281 1
+ 1 4273
+ 5 4283
spec 32 4273 3855
+ 226 819
+ 5 4286
+ 569 3880
+ 17 4288
= 4289 25
= 4288 1
+ 1 4254
+ 5 4260
= 4293 8
spec 4103 106 4104
refl 4292
law 4296
subst 4294 4254 4273 4295 4297
+ 569 8
+ 5 1386
= 4299 4300
+ 711 8
+ 5 746
= 4302 4303
all 4304
spec 34 226 679
spec 4305 1 4306
spec 4301 106 4307
subst 4291 4292 4283 4298 4308
refl 4287
law 4310
subst 4290 4286 4283 4309 4311
+ 718 1
+ 17 1386
= 4313 4314
spec 3866 226 3867
spec 4315 819 4316
subst 4282 4287 4284 4312 4317
subst 4282 4284 4275 4285 4318
+ 3961 107
+ 718 757
= 4321 4313
refl 4320
law 4323
subst 4322 107 819 3435 4324
+ 1 757
= 4277 4326
refl 4276
law 4328
subst 4327 960 3961 4105 4329
subst 4279 4320 4280 4325 4330
subst 4279 4280 4275 4319 4331
subst 4278 4276 4275 4332 4329
+ 4273 13
+ 121 569
+ 5 17
+ 4335 4336
= 4337 1
+ 1 3961
+ 106 4339
+ 5 718
+ 121 4341
= 4342 1
+ 106 3961
+ 1 4344
+ 121 718
+ 5 4346
= 4347 8
+ 121 25
= 4349 3863
spec 3445 5 3446
spec 4350 226 4351
refl 4345
law 4353
subst 4348 4344 4274 4352 4354
spec 3445 1 3446
spec 736 3961 4356
subst 4343 4345 4275 4355 4357
+ 226 13
+ 106 4359
+ 569 4336
+ 121 4361
= 4362 122
= 4361 1
+ 1 960
+ 5 572
= 4366 8
refl 4365
law 4368
subst 4367 960 3961 4105 4369
spec 4301 5 4307
subst 4364 4365 4339 4370 4371
refl 4360
law 4373
subst 4363 4359 4339 4372 4374
+ 4335 1
+ 121 1386
= 4376 4377
+ 960 1
= 4379 3442
all 4380
spec 23 106 679
spec 4381 226 4382
spec 4378 13 4383
subst 4338 4360 4340 4375 4384
subst 4338 4340 4275 4358 4385
+ 4273 8
+ 4335 18
= 4388 4376
refl 4387
law 4390
subst 4389 8 13 3695 4391
+ 1 18
= 4269 4393
refl 4266
law 4395
subst 4394 4254 4273 4295 4396
subst 4272 4387 4334 4392 4397
subst 4272 4334 4275 4386 4398
subst 4272 4275 4276 4333 4399
subst 4271 107 17 3951 4400
subst 4270 960 121 3941 4401
mp 4267 4268 4402
intro 4403
mp 4265 679 4404
intro 4405
gen 4406
mp 110 679 4407
intro 4408
dne 4409
mp 4259 679 4410
intro 4411
gen 4412
mp 125 679 4413
intro 4414
dne 4415
intro 4416
intro 4417
gen 4418
gen 4419
gen 4420
gen 4421
mp 139 4253 4422
intro 4423
= 122 17
imp 4425 83
all 4426
imp 4427 83
= 734 17
spec 2803 8 679
+ 226 18
= 4431 1
= 4431 13
= 1 1377
refl 757
law 4435
subst 4434 757 106 679 4436
subst 607 106 757 4437 1125
+ 1 3880
+ 1377 5
= 1 4440
= 4440 1
+ 17 226
+ 4443 5
= 4444 1
+ 5 1132
spec 32 121 3855
+ 17 960
= 4448 25
= 1296 1136
spec 15 121 679
spec 4450 1 4451
refl 735
law 4453
subst 4449 122 1132 4452 4454
+ 4443 1
+ 17 1296
= 4456 4457
spec 3866 121 3867
spec 4458 1 4459
subst 4445 735 4446 4455 4460
subst 4445 4446 4439 4447 4461
= 4440 13
spec 4450 5 4451
refl 758
law 4465
subst 4463 757 3880 4464 4466
subst 4442 3889 4439 4462 4467
subst 4441 758 4439 4468 4466
+ 121 13
+ 226 4336
= 4471 1
+ 5 1377
= 4473 8
refl 4326
law 4475
subst 4474 757 3880 4464 4476
all 4301
spec 34 121 679
spec 4478 1 4479
spec 3444 5 4480
subst 4472 4326 4439 4477 4481
= 4431 1296
refl 734
law 4484
subst 4483 8 13 3695 4485
subst 4432 4470 4439 4482 4486
subst 4432 4439 758 4469 4487
subst 4433 757 106 4438 4488
subst 4432 107 17 3951 4489
mp 4429 4430 4490
intro 4491
mp 2805 679 4492
intro 4493
gen 4494
mp 110 679 4495
intro 4496
dne 4497
mp 4428 679 4498
intro 4499
gen 4500
mp 110 679 4501
intro 4502
dne 4503
intro 4504
intro 4505
gen 4506
gen 4507
gen 4508
mp 120 4424 4509
intro 4510
= 2081 1
spec 100 0 679
= 826 1
subst 4514 5 1 679 2085
mp 4512 4513 4515
intro 4516
intro 4517
gen 4518
gen 4519
mp 105 4511 4520
intro 4521
= 1939 187
spec 94 51 679
subst 374 187 210 3469 3645
subst 3455 210 187 4525 3453
mp 4523 4524 4526
intro 4527
gen 4528
mp 97 4522 4529
intro 4530
spec 89 1 679
spec 3 1 679
mp 3 4532 4533
intro 4534
gen 4535
mp 92 4531 4536
intro 4537
= 2100 1
spec 84 0 679
mp 4539 4540 3459
intro 4541
gen 4542
mp 87 4538 4543
intro 4544
* 488 5
= 4546 1
* 1 18
* 5 488
= 4549 1
+ 4063 64
+ 3928 3968
= 4552 1
+ 70 64
+ 142 3968
+ 142 1
= 4555 4556
spec 66 1 679
spec 65 5 4558
refl 4554
law 4560
subst 4557 64 59 4559 4561
+ 1 3968
= 4552 4563
spec 65 17 4558
refl 4551
law 4566
subst 4564 4063 70 4565 4567
subst 4553 4554 77 4562 4568
* 5 107
+ 3928 59
= 4570 4571
spec 74 1 679
spec 73 17 4573
spec 4572 5 4574
subst 4550 4551 77 4569 4575
* 488 1
* 1 488
= 4577 4578
spec 66 18 679
spec 4579 1 4580
subst 4547 4548 77 4576 4581
gen 4582
gen 4583
gen 4584
mp 81 4545 4585
intro 4586
* 17 3668
* 17 187
+ 69 4589
= 4588 4590
imp 72 4591
all 4592
* 5 2100
+ 59 2450
= 4594 4595
ind 72
* 17 2081
= 4598 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4602 4603
= 1 2454
refl 2450
law 4606
subst 4605 2450 0 2462 4607
refl 4601
law 4609
subst 4604 0 2450 4608 4610
= 1 4602
add0 59
law 4613
subst 4612 4601 59 4614 4610
subst 4600 4601 4595 4611 4615
= 4598 70
refl 4594
law 4618
subst 4617 2100 1 3459 4619
subst 4599 59 4595 4616 4620
mp 4596 4597 4621
* 106 3680
= 4623 1
* 17 9
s 18
* 106 4626
= 4627 1
+ 68 17
* 106 18
+ 4630 106
= 4631 1
+ 71 17
* 106 17
+ 4634 142
+ 4635 106
= 4636 1
+ 70 17
+ 69 4638
+ 142 106
+ 4634 4640
+ 4634 1
= 4641 4642
* 106 6
= 1 4644
mulS 17 1
law 4646
refl 4589
law 4648
subst 4645 4589 4638 4647 4649
refl 4639
law 4651
subst 4643 4638 4589 4650 4652
+ 4635 1
+ 4634 4556
= 4654 4655
+ 253 5
+ 4657 1
+ 253 8
= 4658 4659
all 4660
spec 23 69 679
spec 4661 70 4662
spec 4656 17 4663
subst 4637 4639 4590 4653 4664
= 4631 819
refl 4629
law 4667
subst 4666 68 71 679 4668
subst 4632 4633 4590 4665 4669
mulS 17 8
law 4671
subst 4628 4629 4590 4670 4672
= 4623 293
addS 5 1
law 4675
refl 4588
law 4677
subst 4674 3668 9 4676 4678
subst 4624 4625 4590 4673 4679
intro 4680
gen 4681
mp 4593 4622 4682
gen 4683
gen 4684
mp 75 4587 4685
intro 4686
* 5 187
* 187 5
= 4688 4689
imp 65 4690
all 4691
= 2249 48
ind 65
= 2450 1
* 0 5
= 1 4696
spec 49 1 679
refl 48
law 4699
subst 4697 48 0 4698 4700
mul0 1
law 4702
subst 4695 0 48 4701 4703
mp 4693 4694 4704
* 17 6
= 4706 1
+ 59 5
+ 69 17
= 4709 1
+ 64 5
* 6 17
= 1 4712
spec 62 1 679
spec 61 5 4714
refl 4689
law 4716
subst 4713 4689 4711 4715 4717
= 4709 42
refl 4708
law 4720
subst 4719 59 64 679 4721
subst 4710 4711 4689 4718 4722
mulS 5 1
law 4724
subst 4707 4708 4689 4723 4725
intro 4726
gen 4727
mp 4692 4705 4728
gen 4729
mp 67 4687 4730
intro 4731
* 6 187
+ 4688 187
= 4733 4734
imp 61 4735
all 4736
* 187 0
+ 2249 0
= 4738 4739
ind 61
* 6 0
= 4742 1
= 1 2451
add0 2249
law 4745
refl 4739
law 4747
subst 4744 4739 2249 4746 4748
= 1 2450
refl 2249
law 4751
subst 4750 2249 0 4703 4752
subst 2667 2249 4739 4749 4753
mul0 187
law 4755
subst 4743 0 4739 4754 4756
mp 4740 4741 4757
* 162 6
= 4759 1
+ 58 6
+ 2834 162
= 4762 1
+ 60 6
+ 69 5
+ 4765 162
= 4766 1
+ 60 5
s 4768
+ 4765 17
s 4770
= 4771 1
+ 4708 1
s 4773
+ 4709 5
s 4775
= 4776 1
+ 4708 187
+ 4709 6
= 4779 3670
= 1 4706
refl 4688
law 4782
subst 4781 4688 4708 4725 4783
refl 4778
law 4785
subst 4780 4708 4688 4784 4786
= 1 4779
addS 4708 1
law 4789
subst 4788 4778 4774 4790 4786
subst 4777 4778 4734 4787 4791
= 4771 187
+ 4765 1
+ 4603 5
= 4794 4795
+ 4634 5
+ 4797 1
+ 4642 5
= 4798 4799
all 4800
spec 29 59 679
spec 4801 1 4802
spec 4796 5 4803
refl 4769
law 4805
subst 4793 4768 4773 4804 4806
subst 4772 4774 4734 4792 4807
addS 60 5
law 4809
subst 4767 4769 4734 4808 4810
= 4762 2243
refl 4761
law 4813
subst 4812 58 60 679 4814
subst 4763 4764 4734 4811 4815
mulS 6 1
law 4817
subst 4760 4761 4734 4816 4818
intro 4819
gen 4820
mp 4737 4758 4821
gen 4822
mp 63 4732 4823
intro 4824
* 51 187
= 4826 187
imp 56 4827
all 4828
* 51 0
= 4830 0
ind 56
mul0 51
law 4833
mp 4831 4832 4834
* 51 6
= 4836 1
+ 55 51
* 51 5
+ 4839 51
= 4840 1
+ 55 0
s 4842
+ 4839 0
s 4844
= 4845 1
s 55
s 4839
= 4848 187
refl 4847
law 4850
subst 4849 55 1 679 4851
= 4845 187
add0 55
law 4854
refl 4843
law 4856
subst 4853 4842 55 4855 4857
subst 4846 4847 187 4852 4858
addS 55 0
law 4860
subst 4841 4843 187 4859 4861
mulS 51 1
law 4863
subst 4837 4838 187 4862 4864
intro 4865
gen 4866
mp 4829 4835 4867
mp 57 4825 4868
intro 4869
= 2107 1
+ 2249 1
+ 2450 5
= 4873 1
= 4873 13
refl 4872
law 4876
subst 4875 2249 0 4703 4877
subst 4874 2 1 4533 4878
mulS 1 0
law 4880
subst 4871 4872 1 4879 4881
gen 4882
mp 54 4870 4883
intro 4884
* 0 187
= 4886 0
imp 49 4887
all 4888
* 0 0
= 4890 0
ind 49
mul0 0
law 4893
mp 4891 4892 4894
* 0 6
= 4896 1
+ 48 0
+ 4696 0
= 4899 1
add0 48
law 4901
subst 4900 48 0 679 4902
mulS 0 1
law 4904
subst 4897 4898 0 4903 4905
intro 4906
gen 4907
mp 4889 4895 4908
mp 50 4885 4909
intro 4910
= 107 25
imp 4912 1035
= 122 8
imp 4914 2560
all 4915
spec 40 17 679
spec 4916 5 4917
spec 4913 1 4918
= 129 1
= 3754 1
spec 14 5 3452
subst 4921 13 8 4922 679
subst 4920 42 8 4923 3794
mp 36 4919 4924
intro 4925
gen 4926
gen 4927
gen 4928
mp 47 4911 4929
intro 4930
+ 17 187
= 4932 3668
imp 4933 37
imp 38 4934
all 4935
= 2081 2100
imp 4937 98
ind 38
subst 4514 2100 1 3459 679
subst 270 2081 1 4940 3687
intro 4941
mp 4938 4939 4942
= 2349 9
inj 25 8
law 4945
+ 106 6
= 4947 1
subst 4948 3668 9 4676 679
= 1 4947
addS 17 1
law 4951
refl 4932
law 4953
subst 4950 4932 2349 4952 4954
subst 3752 4932 9 4949 4955
mp 4944 4946 4956
mp 36 679 4957
intro 4958
intro 4959
gen 4960
mp 4936 4943 4961
gen 4962
gen 4963
mp 41 4931 4964
intro 4965
+ 106 18
= 4967 1
+ 488 5
= 4969 1
+ 4336 1
+ 17 106
+ 4972 1
+ 17 107
= 4973 4974
spec 3866 17 3867
spec 4975 1 4976
= 4969 13
spec 820 5 821
refl 19
law 4980
subst 4978 18 4336 4979 4981
subst 4970 4971 31 4977 4982
= 1 4969
+ 106 25
= 1322 4985
spec 760 5 761
spec 4986 1 4987
subst 4984 19 20 4988 4981
subst 4968 19 31 4983 4989
gen 4990
gen 4991
gen 4992
mp 35 4966 4993
intro 4994
+ 17 13
+ 129 17
= 1 4997
spec 760 1 761
spec 3865 5 4999
refl 26
law 5001
subst 4998 26 4996 5000 5002
= 4967 107
refl 20
law 5005
subst 5004 8 13 3695 5006
subst 4968 4996 26 5003 5007
subst 4970 20 26 5008 4988
gen 5009
gen 5010
gen 5011
mp 30 4995 5012
intro 5013
+ 18 187
+ 17 3668
= 5015 5016
imp 21 5017
all 5018
+ 8 0
+ 5 2100
= 5020 5021
ind 21
+ 18 0
= 5024 1
= 18 25
= 1 2081
refl 2100
law 5028
subst 5027 2100 1 3459 5029
refl 8
law 5031
subst 5026 1 2100 5030 5032
add0 8
law 5034
subst 5025 8 5021 5033 5035
mp 5022 5023 5036
+ 488 6
= 5038 1
s 19
s 4969
= 5041 1
s 20
s 4967
= 5044 1
+ 17 9
+ 106 4626
= 5047 107
= 1 3680
subst 5049 3668 9 4676 3726
refl 5046
law 5051
subst 5048 9 3668 5050 5052
= 1 5047
addS 17 8
law 5055
subst 5054 5046 5043 5056 5052
subst 5045 5046 5016 5053 5057
= 5041 187
refl 5040
law 5060
subst 5059 19 20 679 5061
subst 5042 5043 5016 5058 5062
addS 18 1
law 5064
subst 5039 5040 5016 5063 5065
intro 5066
gen 5067
mp 5019 5037 5068
gen 5069
gen 5070
mp 24 5014 5071
intro 5072
+ 187 5
= 3668 5074
imp 14 5075
all 5076
= 2100 2
ind 14
+ 0 5
= 1 5080
refl 2
law 5082
subst 5081 2 1 4533 5083
subst 4512 1 2 5084 3459
mp 5078 5079 5085
= 4626 1
s 13
+ 6 17
= 1 5089
spec 11 1 679
spec 10 5 5091
refl 5074
law 5093
subst 5090 5074 5088 5092 5094
= 4626 187
refl 9
law 5097
subst 5096 8 13 679 5098
subst 5087 5088 5074 5095 5099
subst 3681 9 5074 5100 4676
intro 5101
gen 5102
mp 5077 5086 5103
gen 5104
mp 16 5073 5105
intro 5106
+ 6 187
s 3668
= 5108 5109
imp 10 5110
all 5111
+ 187 0
= 5113 3456
ind 10
+ 6 0
= 5116 1
subst 3623 1 2100 5030 3645
add0 187
law 5119
subst 5117 187 3456 5118 5120
mp 5114 5115 5121
+ 162 6
= 5123 1
s 7
s 3682
= 5126 1
s 9
s 4626
= 5129 187
refl 5128
law 5131
subst 5130 9 3668 5050 5132
= 5126 187
refl 5125
law 5135
subst 5134 7 9 679 5136
subst 5127 5128 5109 5133 5137
addS 6 1
law 5139
subst 5124 5125 5109 5138 5140
intro 5141
gen 5142
mp 5112 5122 5143
gen 5144
mp 12 5107 5145
intro 5146
+ 0 187
= 5148 187
imp 3 5149
all 5150
= 2457 0
ind 3
mp 5152 5153 2459
= 2238 1
s 2
s 5080
= 5157 187
refl 5156
law 5159
subst 5158 2 1 679 5160
addS 0 1
law 5162
subst 5155 5156 187 5161 5163
intro 5164
gen 5165
mp 5151 5154 5166
mp 4 5147 5167"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = (Nat.succ n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ n0)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ n0) * n2) + n1) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → (n1 = n0)) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = n0) → False)) → False) → (((((n0 = 0) → (n2 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (n1 + n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ n1))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n0) * n4) + n3) = (Nat.succ n2)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (n3 = n2)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (n3 = (Nat.succ n1)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = n2) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n2) → False)) → False) → (n6 = n2))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → ((n2 = n1) → (n6 = n0))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n1) → False)) → False) → (n6 = (Nat.succ n2)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = (Nat.succ n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ n0))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) ∧ (∃ n2 : Nat, ((((Nat.succ n0) * n2) + n1) = (Nat.succ n0))))))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → (n1 = n0))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = n0)) → ((((n0 = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = (Nat.succ 0)))))) → ((((n0 = 0) → (n3 = (n1 + n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n1 + n2)))))) → (n3 = (Nat.succ n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = 0))))) → (n1 = 0)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n0))) ∧ (∃ n4 : Nat, ((((Nat.succ n0) * n4) + n3) = (Nat.succ n2))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → (n3 = n2))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → (n3 = (Nat.succ n1))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = n2) → (∃ n3 : Nat, ((n0 + n3) = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((∃ n7 : Nat, (((Nat.succ n1) + n7) = n2)) → (n6 = n2))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((n2 = n1) → (n6 = n0))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((∃ n7 : Nat, (((Nat.succ n2) + n7) = n1)) → (n6 = (Nat.succ n2))))))))))))))))))) :=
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
