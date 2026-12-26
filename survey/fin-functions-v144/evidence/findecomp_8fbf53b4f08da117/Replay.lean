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
= 0 0
v n0
v n1
= 2 3
imp 1 4
bot
imp 1 6
= 0 3
= 2 0
imp 8 9
imp 7 10
imp 8 6
imp 12 9
imp 7 13
imp 14 6
imp 11 15
imp 16 6
imp 17 6
imp 5 18
imp 19 6
imp 20 4
all 21
all 22
v n2
= 24 0
v n3
= 3 26
imp 25 27
imp 25 6
= 24 26
= 3 0
imp 30 31
imp 29 32
imp 30 6
= 3 24
imp 34 35
imp 29 36
imp 37 6
imp 33 38
imp 39 6
imp 40 6
imp 28 41
imp 42 6
= 2 26
imp 25 44
imp 30 9
imp 29 46
= 2 24
imp 34 48
imp 29 49
imp 50 6
imp 47 51
imp 52 6
imp 53 6
imp 45 54
imp 55 6
= 3 2
imp 56 57
imp 43 58
all 59
all 60
all 61
all 62
s 3
s 64
= 65 0
s 0
= 2 67
imp 66 68
+ 67 2
s 24
s 71
= 70 72
imp 73 6
all 74
imp 75 6
+ 64 2
= 77 72
imp 78 6
all 79
imp 80 6
* 72 2
+ 82 3
= 83 67
imp 84 6
all 85
imp 86 6
imp 87 6
imp 81 88
imp 89 6
imp 76 90
imp 91 6
imp 69 92
imp 93 6
imp 94 68
all 95
all 96
imp 97 6
imp 63 98
imp 99 6
imp 100 6
imp 23 101
imp 102 6"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 94
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 142 94
imp 269 76
all 270
imp 271 76
* 94 1
+ 273 17
= 274 109
imp 275 76
all 276
imp 277 76
imp 278 76
imp 272 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
= 1 94
imp 262 286
= 7 94
imp 288 76
all 289
imp 290 76
+ 273 5
= 292 109
imp 293 76
all 294
imp 295 76
imp 296 76
imp 291 297
imp 298 76
imp 268 299
imp 300 76
imp 287 301
imp 302 76
imp 303 86
imp 285 304
all 305
all 306
all 307
all 308
= 0 0
= 1 5
imp 310 311
imp 310 76
= 0 5
imp 314 164
imp 313 315
imp 314 76
imp 317 164
imp 313 318
imp 319 76
imp 316 320
imp 321 76
imp 322 76
imp 312 323
imp 324 76
imp 325 311
all 326
all 327
imp 262 76
= 17 94
= 5 0
imp 330 331
imp 329 332
imp 330 76
= 5 17
imp 334 335
imp 329 336
imp 337 76
imp 333 338
imp 339 76
imp 340 76
imp 264 341
imp 342 76
imp 330 164
imp 329 344
= 1 17
imp 334 346
imp 329 347
imp 348 76
imp 345 349
imp 350 76
imp 351 76
imp 287 352
imp 353 76
imp 354 86
imp 343 355
all 356
all 357
all 358
all 359
s 6
= 361 0
= 1 189
imp 362 363
s 141
= 190 365
imp 366 76
all 367
imp 368 76
= 7 365
imp 370 76
all 371
imp 372 76
* 365 1
+ 374 5
= 375 189
imp 376 76
all 377
imp 378 76
imp 379 76
imp 373 380
imp 381 76
imp 369 382
imp 383 76
imp 364 384
imp 385 76
imp 386 363
all 387
all 388
imp 389 76
imp 360 390
imp 391 76
hyp
mp 328 393 393
mp 360 393 393
mp 389 395 393
intro 396
mp 392 394 397
intro 398
intro 399
= 189 189
imp 362 401
s 189
+ 403 1
= 404 365
imp 405 76
all 406
imp 407 76
+ 374 189
= 409 189
imp 410 76
all 411
imp 412 76
imp 413 76
imp 408 414
imp 415 76
imp 369 416
imp 417 76
imp 402 418
imp 419 76
= 365 0
= 5 189
imp 421 422
s 227
= 190 424
imp 425 76
all 426
imp 427 76
= 142 424
imp 429 76
all 430
imp 431 76
* 424 1
+ 433 17
= 434 189
imp 435 76
all 436
imp 437 76
imp 438 76
imp 432 439
imp 440 76
imp 428 441
imp 442 76
imp 423 443
imp 444 76
imp 421 363
= 7 424
imp 447 76
all 448
imp 449 76
+ 433 5
= 451 189
imp 452 76
all 453
imp 454 76
imp 455 76
imp 450 456
imp 457 76
imp 428 458
imp 459 76
imp 446 460
imp 461 76
imp 462 86
imp 445 463
= 424 0
imp 465 422
s 204
= 190 467
imp 468 76
all 469
imp 470 76
= 142 467
imp 472 76
all 473
imp 474 76
* 467 1
+ 476 17
= 477 189
imp 478 76
all 479
imp 480 76
imp 481 76
imp 475 482
imp 483 76
imp 471 484
imp 485 76
imp 466 486
imp 487 76
imp 465 363
= 7 467
imp 490 76
all 491
imp 492 76
+ 476 5
= 494 189
imp 495 76
all 496
imp 497 76
imp 498 76
imp 493 499
imp 500 76
imp 471 501
imp 502 76
imp 489 503
imp 504 76
imp 505 86
imp 488 506
all 507
imp 262 422
= 274 189
imp 510 76
all 511
imp 512 76
imp 513 76
imp 272 514
imp 515 76
imp 268 516
imp 517 76
imp 509 518
imp 519 76
imp 262 363
= 292 189
imp 522 76
all 523
imp 524 76
imp 525 76
imp 291 526
imp 527 76
imp 268 528
imp 529 76
imp 521 530
imp 531 76
imp 532 86
imp 520 533
all 534
all 535
spec 308 189 393
spec 536 361 537
spec 508 1 538
spec 464 189 539
mp 386 540 393
refl 189
law 542
intro 543
mp 402 393 544
= 190 141
imp 546 76
all 547
imp 548 76
= 404 6
imp 550 76
all 551
imp 552 76
imp 194 553
spec 148 189 393
spec 554 6 555
= 2 17
imp 557 76
all 558
imp 559 76
= 190 6
imp 561 76
all 562
imp 563 76
imp 84 564
spec 148 0 393
spec 565 5 566
spec 84 5 393
mp 560 567 568
mp 549 556 569
mp 408 393 570
* 361 0
+ 572 189
= 573 189
spec 411 0 393
* 365 0
+ 576 189
= 577 1
+ 0 189
spec 3 189 393
+ 1 189
= 577 581
= 576 1
+ 189 5
+ 189 584
* 585 0
mul0 585
law 587
* 1 0
= 576 589
= 365 1
+ 584 189
+ 189 17
+ 593 189
= 594 1
+ 5 189
+ 189 596
+ 17 189
+ 189 598
= 599 190
= 25 42
spec 15 5 393
spec 601 189 602
refl 597
law 604
subst 600 596 584 603 605
+ 593 1
+ 189 25
= 607 608
+ 584 1
+ 189 8
= 610 611
all 612
spec 23 189 393
spec 613 5 614
spec 609 189 615
subst 595 597 585 606 616
s 584
= 1 594
+ 584 0
s 620
+ 593 0
s 622
= 623 166
add0 584
law 625
refl 621
law 627
subst 624 620 584 626 628
addS 584 0
law 630
subst 595 621 618 629 631
refl 592
law 633
subst 619 592 618 632 634
= 365 166
= 141 1
= 1 598
= 598 1
+ 5 0
s 640
+ 17 0
s 642
= 643 166
add0 5
law 645
refl 641
law 647
subst 644 640 5 646 648
addS 5 0
law 650
subst 639 641 6 649 651
refl 596
law 653
subst 638 596 6 652 654
subst 637 596 584 603 655
refl 361
law 657
subst 636 6 584 656 658
subst 591 618 592 635 659
subst 591 592 585 617 660
refl 572
law 662
subst 590 361 585 661 663
subst 583 586 0 588 664
refl 573
law 666
subst 582 572 0 665 667
subst 578 579 189 580 668
mp 574 575 669
intro 670
mp 413 571 671
intro 672
intro 673
mp 417 545 674
intro 675
mp 420 541 676
intro 677
gen 678
gen 679
mp 389 400 680
intro 681
mp 351 393 393
intro 683
intro 684
mp 353 393 685
intro 686
dne 687
mp 348 393 393
intro 689
intro 690
mp 350 688 691
intro 692
dne 693
mp 329 694 393
mp 334 695 393
refl 1
law 697
subst 311 1 17 696 698
mp 340 393 393
intro 700
intro 701
mp 342 393 702
intro 703
dne 704
mp 337 393 393
intro 706
intro 707
mp 339 705 708
intro 709
dne 710
mp 329 711 393
mp 334 712 393
subst 250 17 1 699 713
mp 86 393 714
intro 715
mp 345 393 393
intro 717
intro 718
mp 350 688 719
intro 720
dne 721
mp 329 722 393
mp 330 723 393
subst 311 1 0 724 698
mp 333 393 393
intro 726
intro 727
mp 339 705 728
intro 729
dne 730
mp 329 731 393
mp 330 732 393
subst 250 0 1 725 733
mp 86 393 734
intro 735
mp 334 716 736
intro 737
dne 738
mp 86 393 739
intro 740
mp 287 393 393
intro 742
intro 743
mp 353 393 744
intro 745
dne 746
mp 262 747 393
subst 311 1 94 748 698
mp 264 393 393
intro 750
intro 751
mp 342 393 752
intro 753
dne 754
mp 262 755 393
subst 250 94 1 749 756
mp 86 393 757
intro 758
mp 329 741 759
intro 760
dne 761
intro 762
intro 763
gen 764
gen 765
gen 766
gen 767
mp 360 682 768
intro 769
mp 312 393 393
intro 771
intro 772
mp 324 393 773
intro 774
dne 775
refl 0
law 777
mp 310 776 778
intro 779
gen 780
gen 781
mp 328 770 782
intro 783
= 228 109
imp 785 76
all 786
imp 787 76
imp 788 276
imp 789 76
= 142 109
imp 791 76
all 792
imp 793 76
* 109 1
+ 795 17
= 796 206
imp 797 76
all 798
imp 799 76
imp 800 76
imp 794 801
imp 802 76
= 94 17
imp 232 798
imp 805 76
imp 804 76
imp 86 807
= 205 206
imp 809 76
all 810
imp 811 76
+ 243 94
= 813 206
imp 814 76
imp 812 815
imp 816 76
+ 207 1
v n6
= 818 819
imp 820 76
all 821
imp 822 76
* 206 17
+ 824 109
= 825 819
imp 826 76
imp 823 827
imp 828 76
= 7 819
imp 830 76
all 831
imp 832 76
* 206 5
+ 834 1
= 835 819
imp 836 76
imp 833 837
imp 838 76
= 109 1
imp 840 76
imp 37 841
imp 842 76
imp 839 843
imp 829 844
s 819
+ 846 1
v n7
= 847 848
imp 849 76
all 850
imp 851 76
* 819 94
+ 853 206
= 854 848
imp 855 76
imp 852 856
imp 857 76
= 7 848
imp 859 76
all 860
imp 861 76
* 819 5
+ 863 1
= 864 848
imp 865 76
imp 862 866
imp 867 76
= 206 1
imp 869 76
imp 249 870
imp 871 76
imp 868 872
imp 858 873
all 874
v n8
= 228 876
imp 877 76
all 878
imp 879 76
* 848 109
+ 881 17
= 882 876
imp 883 76
imp 880 884
imp 885 76
= 7 876
imp 887 76
all 888
imp 889 76
* 848 5
+ 891 1
= 892 876
imp 893 76
imp 890 894
imp 895 76
= 109 5
imp 897 251
imp 898 76
imp 896 899
imp 886 900
all 901
all 902
v n9
= 228 904
imp 905 76
all 906
imp 907 76
* 876 94
+ 909 17
= 910 904
imp 911 76
imp 908 912
imp 913 76
= 7 904
imp 915 76
all 916
imp 917 76
* 876 5
+ 919 1
= 920 904
imp 921 76
imp 918 922
imp 923 76
imp 924 253
imp 914 925
all 926
all 927
all 928
v n10
= 234 930
imp 931 76
imp 232 932
imp 933 76
= 244 930
imp 935 76
imp 242 936
imp 937 76
imp 938 253
imp 934 939
all 940
all 941
all 942
all 943
spec 260 206 393
spec 944 109 945
spec 929 5 946
spec 903 94 947
spec 875 1 948
spec 845 17 949
mp 817 950 393
mp 806 951 393
mp 804 393 393
intro 953
intro 954
mp 808 952 955
intro 956
dne 957
intro 958
mp 232 393 393
mp 797 960 393
intro 961
mp 806 959 962
mp 804 393 963
intro 964
gen 965
mp 799 393 966
intro 967
dne 968
intro 969
mp 800 393 393
intro 971
intro 972
mp 802 393 973
intro 974
dne 975
mp 800 970 976
intro 977
mp 794 393 393
intro 979
intro 980
mp 802 393 981
intro 982
dne 983
mp 794 978 984
intro 985
= 190 109
imp 987 76
all 988
imp 989 76
= 94 0
= 5 109
imp 991 992
imp 990 803
imp 994 76
imp 993 995
mp 994 393 393
intro 997
intro 998
mp 996 393 999
intro 1000
dne 1001
= 0 94
imp 1003 76
= 2 109
imp 1005 76
all 1006
imp 1007 76
= 0 1
imp 1009 76
imp 1010 194
imp 84 1011
spec 183 0 393
spec 1012 94 1013
spec 84 94 393
mp 1008 1014 1015
subst 164 0 94 393 778
mp 991 393 1017
intro 1018
mp 1004 1016 1019
mp 990 1002 1020
mp 803 986 1021
intro 1022
mp 788 393 393
mp 275 1024 393
intro 1025
mp 790 1023 1026
mp 37 393 1027
intro 1028
gen 1029
mp 277 393 1030
intro 1031
dne 1032
intro 1033
mp 278 393 393
intro 1035
intro 1036
mp 280 393 1037
intro 1038
dne 1039
mp 278 1034 1040
intro 1041
mp 272 393 393
intro 1043
intro 1044
mp 280 393 1045
intro 1046
dne 1047
mp 272 1042 1048
intro 1049
mp 282 393 393
intro 1051
intro 1052
mp 284 393 1053
intro 1054
dne 1055
= 0 17
imp 1057 76
= 2 94
imp 1059 76
all 1060
imp 1061 76
spec 1012 17 1013
spec 84 17 393
mp 1062 1063 1064
subst 164 0 17 393 778
mp 262 393 1066
intro 1067
mp 1058 1065 1068
mp 268 1056 1069
mp 281 1050 1070
mp 86 393 1071
intro 1072
mp 302 393 744
intro 1074
dne 1075
mp 262 1076 393
subst 311 1 94 1077 698
mp 284 393 752
intro 1079
dne 1080
mp 262 1081 393
subst 250 94 1 1078 1082
mp 86 393 1083
intro 1084
mp 329 1073 1085
intro 1086
dne 1087
intro 1088
intro 1089
gen 1090
gen 1091
gen 1092
gen 1093
mp 309 784 1094
intro 1095
= 206 166
imp 1097 76
all 1098
= 190 206
imp 1100 76
all 1101
imp 1102 76
spec 195 109 393
= 190 227
imp 1105 76
all 1106
imp 1107 76
= 190 204
imp 1109 76
all 1110
imp 1111 76
= 205 5
imp 1113 76
all 1114
imp 1115 76
imp 1116 194
imp 1112 1117
= 190 17
imp 1119 76
all 1120
imp 1121 76
imp 90 194
imp 1122 1123
all 1124
spec 107 189 393
spec 1125 141 1126
spec 1118 109 1127
spec 565 17 566
mp 1062 1129 1064
mp 1108 1128 1130
intro 960
intro 1132
mp 237 393 1133
intro 1134
dne 1135
mp 232 1131 1136
mp 1103 1104 1137
= 109 17
imp 249 76
imp 1139 1140
imp 1141 76
= 205 6
imp 1143 76
all 1144
imp 1145 76
* 166 109
+ 1147 94
= 1148 819
imp 1149 76
imp 1146 1150
imp 1151 76
* 166 17
+ 1153 5
= 1154 819
imp 1155 76
imp 146 1156
imp 1157 76
= 95 206
imp 1159 76
all 1160
imp 1161 76
+ 206 1
= 1163 94
imp 1164 76
all 1165
imp 1166 76
+ 819 1
= 1168 5
imp 1169 76
all 1170
imp 1171 76
= 8 819
imp 1173 76
all 1174
imp 1175 76
imp 1176 869
imp 1172 1177
spec 187 109 393
spec 1178 17 1179
= 228 141
imp 1181 76
all 1182
imp 1183 76
* 6 94
+ 1185 17
= 1186 848
+ 51 109
= 1188 848
= 8 109
imp 1190 76
all 1191
imp 1192 76
imp 1189 1193
imp 1187 1194
imp 1184 1195
= 205 227
imp 1197 76
all 1198
imp 1199 76
* 141 5
+ 1201 94
= 1202 876
* 141 1
+ 1204 206
= 1205 876
imp 1206 177
imp 1203 1207
imp 1200 1208
all 1209
= 818 204
imp 1211 76
all 1212
imp 1213 76
* 227 5
+ 1215 109
= 1216 904
* 227 1
+ 1218 17
= 1219 904
imp 1220 177
imp 1217 1221
imp 1214 1222
all 1223
all 1224
= 213 930
= 216 930
imp 1227 177
imp 1226 1228
imp 211 1229
all 1230
all 1231
all 1232
v n11
= 213 1234
= 216 1234
imp 1236 177
imp 1235 1237
imp 211 1238
all 1239
all 1240
all 1241
all 1242
spec 225 819 393
spec 1243 1 1244
spec 1233 5 1245
spec 1225 94 1246
spec 1210 17 1247
spec 1196 109 1248
mp 146 1249 393
mp 1155 1250 393
mp 1149 1251 393
mp 1167 1180 1252
= 818 141
imp 1254 76
all 1255
imp 1256 76
* 6 206
+ 1258 109
= 1259 848
+ 51 17
= 1261 848
imp 1262 1176
imp 1260 1263
imp 1257 1264
= 847 227
imp 1266 76
all 1267
imp 1268 76
+ 1201 206
= 1270 876
+ 1204 94
= 1272 876
imp 1273 177
imp 1271 1274
imp 1269 1275
all 1276
s 848
+ 1278 1
= 1279 204
imp 1280 76
all 1281
imp 1282 76
+ 1215 819
= 1284 904
imp 1285 1221
imp 1283 1286
all 1287
all 1288
spec 1233 94 1245
spec 1289 5 1290
spec 1277 109 1291
spec 1265 17 1292
mp 1146 1293 393
mp 1149 1294 393
mp 1155 1295 393
mp 1162 1253 1296
mp 1139 393 1297
+ 1147 5
= 1148 1299
+ 1 109
= 1301 42
imp 1302 1139
+ 1 206
= 1304 13
= 206 5
imp 1305 1306
all 1307
spec 46 94 393
spec 1308 5 1309
spec 1303 1147 1310
= 1259 1
= 848 1
= 1186 1261
= 1 206
refl 109
law 1316
subst 1315 109 17 1297 1317
refl 1154
law 1319
subst 1314 17 109 1318 1320
= 1 1186
subst 1322 1154 819 393 1320
subst 1313 1154 1299 1321 1323
subst 1312 819 1299 1324 393
mp 1300 1311 1325
mp 249 1298 1326
intro 1327
intro 1328
mp 1155 393 393
intro 1330
intro 1331
mp 1157 393 1332
intro 1333
dne 1334
mp 1155 1329 1335
intro 1336
mp 146 393 393
intro 1338
intro 1339
mp 1157 393 1340
intro 1341
dne 1342
mp 146 1337 1343
intro 1344
= 228 5
imp 1346 76
all 1347
imp 1348 76
* 1 94
+ 1350 17
= 1351 848
imp 1352 76
imp 1349 1353
imp 1354 76
subst 1355 206 166 393 393
mp 1158 1345 1356
intro 1357
mp 1149 393 393
intro 1359
intro 1360
mp 1151 393 1361
intro 1362
dne 1363
mp 1149 1358 1364
intro 1365
mp 1146 393 393
intro 1367
intro 1368
mp 1151 393 1369
intro 1370
dne 1371
mp 1146 1366 1372
intro 1373
= 818 5
imp 1375 76
all 1376
imp 1377 76
* 1 206
+ 1379 109
= 1380 848
imp 1381 76
imp 1378 1382
imp 1383 76
subst 1384 206 166 393 393
mp 1152 1374 1385
mp 1142 393 1386
intro 1387
gen 1388
mp 1099 1138 1389
intro 1390
dne 1391
intro 1392
intro 1393
gen 1394
gen 1395
gen 1396
gen 1397
gen 1398
gen 1399
mp 261 1096 1400
intro 1401
* 207 17
+ 1403 109
s 1404
+ 1405 1
= 1406 1404
imp 1407 76
all 1408
imp 1409 76
spec 154 213 393
* 207 5
+ 1412 94
+ 1413 1
= 1414 1404
imp 1415 76
all 1416
imp 1417 76
= 1406 1413
imp 1419 76
all 1420
imp 1421 76
* 846 94
+ 1423 206
s 1424
+ 1425 1
* 846 17
+ 1427 109
= 1426 1428
imp 1429 76
all 1430
imp 1431 76
+ 1428 1
= 1433 5
imp 1434 76
all 1435
imp 1436 76
= 1426 5
imp 1438 76
all 1439
imp 1440 76
imp 1437 1441
imp 1432 1442
* 1278 109
+ 1444 819
s 1445
+ 1446 1
= 1447 17
imp 1448 76
all 1449
imp 1450 76
= 1447 5
imp 1452 76
all 1453
imp 1454 76
imp 90 1455
imp 1451 1456
all 1457
s 213
spec 107 1459 393
spec 1458 216 1460
spec 1443 213 1461
+ 1403 207
+ 1463 1
= 1464 1413
imp 1465 76
all 1466
imp 1467 76
= 1406 1463
imp 1469 76
all 1470
imp 1471 76
+ 1423 846
= 1426 1473
imp 1474 76
all 1475
imp 1476 76
+ 1473 1
= 1478 5
imp 1479 76
all 1480
imp 1481 76
imp 1482 1441
imp 1477 1483
+ 212 204
spec 1458 1485 1460
spec 1484 216 1486
+ 1403 204
+ 1488 1
= 1489 1463
imp 1490 76
all 1491
imp 1492 76
= 1406 1488
imp 1494 76
all 1495
imp 1496 76
+ 1423 207
= 1426 1498
imp 1499 76
all 1500
imp 1501 76
+ 1498 1
= 1503 5
imp 1504 76
all 1505
imp 1506 76
imp 1507 1441
imp 1502 1508
+ 212 227
spec 1458 1510 1460
spec 1509 1485 1511
= 1459 1510
= 1405 1
imp 1514 1441
spec 92 1459 393
spec 1515 1510 1516
= 1 1488
addS 212 94
law 1519
refl 1510
law 1521
subst 1518 1510 1459 1520 1522
mp 1513 1517 1523
mp 1497 1512 1524
+ 1403 1
= 1526 1403
imp 1527 76
all 1528
imp 1529 76
+ 1423 1
= 1531 1423
imp 1532 76
all 1533
imp 1534 76
+ 1423 5
= 1503 1536
imp 1537 76
all 1538
imp 1539 76
imp 1378 1540
imp 1535 1541
+ 1444 1
= 1543 1444
imp 1544 76
all 1545
imp 1546 76
+ 1444 17
+ 1548 1
+ 1444 5
= 1549 1550
imp 1551 76
all 1552
imp 1553 76
imp 90 1554
imp 1547 1555
all 1556
s 876
* 1558 206
+ 1559 1
= 1560 94
imp 1561 76
all 1562
imp 1563 76
+ 1559 17
+ 1565 1
= 1566 117
imp 1567 76
all 1568
imp 1569 76
imp 90 1570
imp 1564 1571
all 1572
all 1573
spec 126 212 393
spec 1574 212 1575
spec 1557 227 1576
spec 1542 204 1577
spec 79 212 393
mp 1530 1578 1579
mp 211 1580 393
mp 1493 1525 1581
mp 1472 1487 1582
+ 1412 1
= 1584 1413
imp 1585 76
all 1586
imp 1587 76
= 1464 1412
imp 1589 76
all 1590
imp 1591 76
= 1478 1427
imp 1593 76
all 1594
imp 1595 76
+ 1427 1
= 1597 5
imp 1598 76
all 1599
imp 1600 76
imp 1601 1482
imp 1596 1602
+ 1444 1278
+ 1604 1
= 1605 17
imp 1606 76
all 1607
imp 1608 76
= 1605 5
imp 1610 76
all 1611
imp 1612 76
imp 90 1613
imp 1609 1614
all 1615
spec 107 1485 393
spec 1616 215 1617
spec 1603 216 1618
* 207 141
+ 1620 1
= 1621 1412
imp 1622 76
all 1623
imp 1624 76
= 1464 1620
imp 1626 76
all 1627
imp 1628 76
* 846 227
= 1478 1630
imp 1631 76
all 1632
imp 1633 76
+ 1630 1
= 1635 5
imp 1636 76
all 1637
imp 1638 76
imp 1639 1482
imp 1634 1640
* 204 6
spec 1616 1642 1617
spec 1641 215 1643
= 1485 1642
= 1463 1
imp 1646 1482
spec 92 1485 393
spec 1647 1642 1648
= 1 1620
mulS 204 5
law 1651
refl 1642
law 1653
subst 1650 1642 1485 1652 1654
mp 1645 1649 1655
mp 1629 1644 1656
= 818 207
imp 1658 76
all 1659
imp 1660 76
= 847 846
imp 1662 76
all 1663
imp 1664 76
* 846 5
= 1635 1666
imp 1667 76
all 1668
imp 1669 76
imp 1349 1670
imp 1665 1671
= 1279 1278
imp 1673 76
all 1674
imp 1675 76
* 1278 17
+ 1677 1
* 1278 5
= 1678 1679
imp 1680 76
all 1681
imp 1682 76
imp 90 1683
imp 1676 1684
all 1685
+ 1558 1
= 1687 94
imp 1688 76
all 1689
imp 1690 76
* 1558 17
+ 1692 1
= 1693 130
imp 1694 76
all 1695
imp 1696 76
imp 90 1697
imp 1691 1698
all 1699
all 1700
spec 139 204 393
spec 1701 204 1702
spec 1686 6 1703
spec 1672 1 1704
spec 79 204 393
mp 1661 1705 1706
mp 159 1707 393
mp 1625 1657 1708
mp 1592 1619 1709
= 216 216
spec 1586 17 393
refl 216
law 1713
mp 1711 1712 1714
intro 1715
mp 1588 1710 1716
mp 1468 1583 1717
mp 1422 1462 1718
= 216 213
= 1413 1
imp 1721 1437
spec 92 216 393
spec 1722 213 1723
= 1 1404
refl 213
law 1726
subst 1725 213 206 393 1727
subst 1721 206 213 1728 393
mp 1720 1724 1729
mp 1418 1719 1730
mp 1410 1411 1731
intro 1732
imp 177 76
spec 202 1 393
spec 201 5 1735
mp 1734 1736 393
mp 159 1733 1737
intro 1738
dne 1739
intro 1740
intro 1741
intro 1742
gen 1743
gen 1744
gen 1745
gen 1746
gen 1747
gen 1748
mp 226 1402 1749
intro 1750
imp 311 76
spec 183 1 393
spec 182 5 1753
imp 103 76
= 8 94
imp 1756 76
all 1757
imp 1758 76
imp 1755 1759
spec 179 5 393
spec 1760 1 1761
mp 173 1762 393
mp 177 1754 1763
imp 250 103
spec 92 5 393
spec 1765 1 1766
subst 311 1 5 393 698
mp 86 1767 1768
mp 90 393 1769
intro 1770
mp 1752 1764 1771
intro 1772
gen 1773
gen 1774
mp 203 1751 1775
intro 1776
spec 171 1 393
imp 194 1010
spec 162 0 393
spec 1779 1 1780
mp 194 1781 393
subst 311 1 0 393 698
mp 1009 1782 1783
intro 1784
mp 165 1778 1785
intro 1786
gen 1787
mp 196 1777 1788
intro 1789
= 142 17
imp 1791 76
all 1792
imp 1793 76
spec 154 5 393
= 228 17
imp 1796 76
all 1797
imp 1798 76
imp 90 1349
imp 1799 1800
= 205 17
imp 1802 76
all 1803
imp 1804 76
imp 90 1116
imp 1805 1806
all 1807
spec 107 6 393
spec 1808 1 1809
spec 1801 5 1810
imp 251 1349
imp 103 1812
spec 183 5 393
spec 1813 1 1814
mp 90 1815 393
mp 160 1816 393
mp 159 1811 1817
mp 177 1818 393
mp 1794 1795 1819
intro 1820
dne 1821
intro 1822
intro 1823
gen 1824
gen 1825
mp 188 1790 1826
intro 1827
mp 165 1778 393
= 205 94
imp 1830 76
all 1831
imp 1832 76
spec 1831 1 393
+ 204 5
= 1835 1
= 1 115
refl 117
law 1838
subst 1837 117 17 393 1839
refl 17
law 1841
subst 286 17 117 1840 1842
= 1835 110
refl 5
law 1845
subst 346 5 166 393 1846
+ 1 94
+ 189 1848
+ 94 166
+ 109 6
= 1 1851
= 1851 1
+ 94 190
+ 109 584
= 1855 1
+ 189 95
+ 109 5
+ 189 1858
= 1859 190
= 110 1301
spec 15 94 393
spec 1861 1 1862
refl 1857
law 1864
subst 1860 95 1848 1863 1865
+ 109 190
+ 189 110
= 1867 1868
+ 206 8
+ 5 1163
= 1870 1871
all 1872
spec 34 94 393
spec 1873 189 1874
spec 1869 1 1875
subst 1856 1857 1849 1866 1876
= 1851 110
= 6 1
spec 15 1 393
spec 14 189 1880
= 1 596
= 596 1
+ 1 0
s 1884
= 641 166
add0 1
law 1887
refl 1885
law 1889
subst 1886 1884 1 1888 1890
addS 1 0
law 1892
subst 1883 1885 166 1891 1893
refl 581
law 1895
subst 1882 581 166 1894 1896
subst 1879 581 190 1881 1897
refl 1850
law 1899
subst 1878 166 190 1898 1900
subst 1853 1854 1849 1877 1901
subst 1852 1850 1849 1902 1900
+ 189 94
+ 1904 1
+ 189 109
+ 1906 5
= 1907 1
+ 1906 1
= 1909 1868
spec 613 94 614
spec 1910 1 1911
subst 1908 1857 1849 1866 1912
= 1835 13
= 204 1
+ 94 189
spec 1861 189 1862
+ 109 189
= 1 1918
= 1918 1
+ 94 0
s 1921
+ 109 0
s 1923
= 1924 166
add0 94
law 1926
refl 1922
law 1928
subst 1925 1921 94 1927 1929
addS 94 0
law 1931
subst 1920 1922 227 1930 1932
refl 1916
law 1934
subst 1919 1916 227 1933 1935
subst 1915 1916 1904 1917 1936
refl 228
law 1938
subst 1914 227 1904 1937 1939
subst 1836 1905 1849 1913 1940
subst 1836 1849 1850 1903 1941
subst 1844 166 5 1847 1942
subst 1836 117 17 1843 1943
mp 1796 1834 1944
intro 1945
mp 1833 393 1946
intro 1947
gen 1948
mp 169 1829 1949
intro 1950
dne 1951
mp 1799 393 1952
intro 1953
= 94 1
= 94 95
= 1 1921
add0 17
law 1958
refl 642
law 1960
subst 1957 642 17 1959 1961
subst 1956 0 1 1783 1962
subst 1955 25 5 393 1963
mp 37 393 1964
intro 1965
dne 1966
mp 1799 393 1967
intro 1968
mp 165 1954 1969
intro 1970
dne 1971
mp 1799 393 1972
intro 1973
gen 1974
mp 89 393 1975
intro 1976
dne 1977
intro 1978
intro 1979
gen 1980
gen 1981
mp 184 1828 1982
intro 1983
imp 159 76
= 8 141
imp 1986 76
all 1987
imp 1988 76
imp 1985 1989
all 1990
imp 179 1991
all 1992
imp 84 76
= 8 0
imp 1995 76
all 1996
imp 1997 76
imp 1994 1998
all 1999
ind 179
spec 84 1 393
mp 84 393 2002
intro 2003
dne 2004
intro 2005
gen 2006
mp 2000 2001 2007
= 25 227
imp 2009 76
all 2010
imp 2011 76
= 8 204
imp 2013 76
all 2014
imp 2015 76
spec 148 1 393
spec 147 17 2017
= 110 5
imp 2019 76
all 2020
imp 2021 76
imp 2022 76
imp 2023 1193
spec 2024 1 393
imp 2022 1146
spec 148 17 393
spec 2026 1 2027
mp 103 2028 393
subst 1116 166 5 1847 2029
mp 1799 393 2030
intro 2031
mp 1755 2025 2032
mp 1759 2018 2033
subst 2016 166 5 1847 2034
mp 2012 393 2035
intro 2036
gen 2037
mp 169 1829 2038
intro 2039
dne 2040
mp 1989 393 2041
intro 2042
= 8 227
imp 2044 76
all 2045
imp 2046 76
spec 84 6 393
subst 2047 0 1 1783 2048
mp 1989 393 2049
intro 2050
mp 165 2043 2051
intro 2052
dne 2053
intro 2054
gen 2055
intro 2056
gen 2057
mp 1993 2008 2058
mp 180 1984 2059
intro 2060
= 166 0
imp 2062 76
= 6 166
imp 2064 76
all 2065
imp 2066 76
imp 2063 2067
imp 171 2068
all 2069
= 0 166
imp 2071 76
all 2072
imp 2073 76
imp 313 2074
ind 171
mp 310 393 778
intro 2077
dne 2078
intro 2079
mp 2075 2076 2080
= 166 166
spec 2065 1 393
refl 166
law 2084
mp 2082 2083 2085
intro 2086
intro 2087
intro 2088
gen 2089
mp 2070 2081 2090
mp 172 2061 2091
intro 2092
mp 159 1811 393
spec 92 1 393
spec 91 5 2095
subst 346 5 1 393 1846
mp 311 2096 2097
mp 177 2094 2098
mp 1794 1795 2099
intro 2100
intro 2101
gen 2102
gen 2103
mp 163 2093 2104
intro 2105
nz 1
law 2107
+ 5 166
= 2109 640
+ 1 6
= 2111 1884
= 6 0
imp 2112 2113
+ 1 141
= 2115 13
= 141 5
imp 2116 2117
all 2118
spec 46 166 393
spec 2119 0 2120
spec 2114 5 2121
+ 17 6
= 2123 1
+ 141 5
= 2125 1
= 1 642
refl 640
law 2128
subst 2127 640 5 646 2129
subst 2126 5 640 2130 393
+ 189 13
= 1 2125
+ 593 5
= 2134 1
+ 189 18
= 2136 190
spec 601 1 602
refl 611
law 2139
subst 2137 8 13 2138 2140
spec 609 1 615
subst 2135 611 2132 2141 2142
= 2125 13
refl 7
law 2145
subst 2144 6 584 656 2146
subst 2126 610 2132 2143 2147
subst 2133 7 2132 2148 2146
+ 5 190
+ 17 584
= 2151 1
+ 17 190
= 2153 608
+ 94 8
+ 5 95
= 2155 2156
all 2157
spec 34 5 393
spec 2158 189 2159
spec 2154 1 2160
subst 2152 611 2132 2141 2161
= 2123 25
refl 2109
law 2164
subst 2163 166 190 1898 2165
subst 2124 2150 2132 2162 2166
subst 2124 2132 7 2149 2167
subst 2124 7 640 2131 2168
mp 2110 2122 2169
mp 2062 2108 2170
mp 76 393 2171
intro 2172
gen 2173
mp 152 393 2174
intro 2175
dne 2176
intro 2177
gen 2178
mp 155 2106 2179
intro 2180
spec 1182 1 393
+ 227 5
= 2183 166
= 1 117
refl 25
law 2186
subst 2185 25 5 393 2187
subst 346 5 25 2188 1846
= 2183 1
+ 189 42
s 25
s 117
= 1 2193
= 2193 1
+ 42 189
+ 5 94
+ 2197 189
= 2198 1
+ 1 593
= 2150 611
spec 34 1 393
spec 33 189 2202
spec 2201 17 2203
+ 1 598
+ 5 1916
= 2206 8
= 95 1848
spec 15 17 393
spec 2208 189 2209
refl 2205
law 2211
subst 2207 598 593 2210 2212
+ 2197 1
= 2214 2156
spec 23 1 393
spec 22 17 2216
spec 2215 189 2217
subst 2199 2205 2200 2213 2218
subst 2199 2200 2191 2204 2219
s 42
= 1 2198
+ 42 0
s 2223
+ 2197 0
s 2225
= 2226 166
add0 42
law 2228
refl 2224
law 2230
subst 2227 2223 42 2229 2231
addS 42 0
law 2233
subst 2199 2224 2221 2232 2234
refl 2196
law 2236
subst 2222 2196 2221 2235 2237
= 2193 166
spec 2208 1 2209
refl 2192
law 2241
subst 2239 25 42 2240 2242
subst 2195 2221 2196 2238 2243
subst 2195 2196 2191 2220 2244
subst 2194 2192 2191 2245 2242
+ 1904 5
= 2247 1
+ 189 117
= 2249 190
refl 608
law 2251
subst 2250 25 42 2240 2252
= 1905 1857
spec 613 17 614
spec 2254 1 2255
subst 2248 608 2191 2253 2256
= 2183 13
= 227 1
= 1 1916
= 1916 1
= 1922 166
refl 643
law 2263
subst 2262 642 17 1959 2264
addS 17 0
law 2266
subst 2261 643 141 2265 2267
refl 598
law 2269
subst 2260 598 141 2268 2270
subst 2259 598 593 2210 2271
refl 142
law 2273
subst 2258 141 593 2272 2274
subst 2190 607 2191 2257 2275
subst 2190 2191 2192 2246 2276
subst 2184 25 5 2189 2277
mp 143 2182 2278
intro 2279
mp 1184 393 2280
intro 2281
gen 2282
mp 89 393 2283
intro 2284
dne 2285
intro 2286
gen 2287
gen 2288
mp 149 2181 2289
intro 2290
* 206 94
+ 2292 1
= 2293 128
imp 2294 76
all 2295
imp 2296 76
* 819 109
+ 2298 1
= 2299 2292
imp 2300 76
all 2301
imp 2302 76
* 5 94
+ 2304 795
+ 2292 2305
= 2306 128
spec 2301 2305 393
* 17 109
+ 2309 57
+ 2298 2310
= 2311 1350
+ 206 5
+ 819 17
= 1 2314
refl 2313
law 2316
subst 2315 2313 109 393 2317
subst 1315 109 2313 2318 1317
* 2314 5
+ 2309 2320
+ 2298 2321
* 2314 1
= 2322 2323
= 1 1858
refl 95
law 2326
subst 2325 95 17 393 2327
subst 286 17 95 2328 1842
= 2322 1
* 94 206
+ 2304 2331
+ 1379 2332
+ 57 2333
* 2313 95
* 2314 1858
= 1 2336
= 2336 1
+ 5 206
* 2339 1848
+ 17 819
+ 5 109
* 2341 2342
= 2343 1
+ 57 2304
+ 1379 2331
+ 2345 2346
* 5 17
+ 2348 2309
* 5 819
* 109 819
+ 2350 2351
+ 2349 2352
= 2353 1
+ 2304 2346
+ 57 2355
+ 2309 2352
+ 2348 2357
+ 2348 1
= 2358 2359
+ 2350 1
+ 2309 2361
+ 2309 1
+ 2350 2363
= 2362 2364
+ 2331 8
+ 2331 1
+ 5 2367
= 2366 2368
all 2369
spec 34 2304 393
spec 2370 1379 2371
spec 2365 2331 2372
refl 2356
law 2374
subst 2360 2355 2333 2373 2375
+ 2349 1
+ 2348 2363
= 2377 2378
* 17 94
+ 2380 5
+ 2381 1
+ 2380 8
= 2382 2383
all 2384
spec 23 57 393
spec 2385 2304 2386
spec 2379 2346 2387
subst 2354 2356 2334 2376 2388
* 5 1848
* 206 1848
+ 2390 2391
* 17 2342
* 819 2342
+ 2393 2394
= 2395 1
+ 2345 2391
+ 2349 2394
= 2398 2377
= 2394 1
* 206 1
+ 2401 2292
+ 863 2298
= 2403 1
+ 1379 2292
+ 2350 2298
= 2406 2361
* 819 1
* 1 819
= 2408 2409
spec 59 206 393
spec 2410 94 2411
refl 2405
law 2413
subst 2407 2292 2331 2412 2414
+ 1 2298
= 2403 2416
spec 2410 1 2411
refl 2402
law 2419
subst 2417 2401 1379 2418 2420
subst 2404 2405 2346 2415 2421
* 819 8
+ 863 2408
= 2423 2424
* 848 8
* 848 1
+ 891 2427
= 2426 2428
all 2429
spec 67 206 393
spec 2430 1 2431
spec 2425 94 2432
subst 2400 2402 2346 2422 2433
refl 2397
law 2435
subst 2399 2391 2346 2434 2436
+ 1 2394
= 2395 2438
= 2393 1
+ 52 2304
+ 62 2309
+ 1 2309
= 2442 2443
* 1 17
= 63 2445
spec 59 5 393
spec 2446 1 2447
refl 2441
law 2449
subst 2444 52 57 2448 2450
* 94 8
+ 130 273
= 2452 2453
all 2454
spec 67 5 393
spec 2455 1 2456
spec 65 94 2457
subst 2440 2441 2345 2451 2458
refl 2392
law 2460
subst 2439 2390 2345 2459 2461
subst 2396 2397 2347 2437 2462
* 2341 1
+ 63 2408
= 2464 2465
* 117 1
+ 273 52
= 2467 2468
all 2469
spec 73 5 393
spec 2470 206 2471
spec 2466 1848 2472
subst 2344 2392 2347 2463 2473
subst 2344 2347 2334 2389 2474
* 2339 95
* 2341 1858
= 2477 2464
refl 2476
law 2479
subst 2478 95 1848 1863 2480
* 1 1858
= 2336 2482
+ 1 819
= 1168 2484
spec 15 206 393
spec 2485 5 2486
refl 2335
law 2488
subst 2483 2313 2339 2487 2489
subst 2338 2476 2340 2481 2490
subst 2338 2340 2334 2475 2491
subst 2337 2335 2334 2492 2489
+ 1379 2304
+ 57 2494
+ 2331 2495
+ 2350 2309
+ 2348 2497
+ 2351 2498
= 2499 1
+ 2331 2494
+ 57 2501
+ 2351 2497
+ 2348 2503
= 2504 2359
= 2503 1
+ 2331 2304
+ 1379 2507
+ 2351 2309
+ 2350 2509
= 2510 2361
+ 2351 1
+ 1 2351
= 2512 2513
spec 15 2331 393
spec 2514 2304 2515
refl 2508
law 2517
subst 2511 2507 2332 2516 2518
+ 2351 2361
+ 2350 2512
= 2520 2521
* 206 848
+ 2523 8
+ 2523 1
+ 5 2525
= 2524 2526
all 2527
spec 34 2331 393
spec 2528 1379 2529
spec 2522 2304 2530
subst 2506 2508 2333 2519 2531
refl 2502
law 2533
subst 2505 2501 2333 2532 2534
+ 2351 2359
+ 2348 2512
= 2536 2537
spec 2528 57 2529
spec 2538 2494 2539
subst 2500 2502 2334 2535 2540
* 2313 1
+ 2304 2542
+ 2331 2543
+ 2351 2321
= 2545 2512
= 2321 1
+ 57 1379
+ 2304 2548
+ 2348 2350
+ 2309 2550
= 2551 1
+ 2304 1379
+ 57 2553
+ 2309 2350
+ 2348 2555
= 2556 2359
= 2363 2443
spec 15 2304 393
spec 2558 1379 2559
refl 2554
law 2561
subst 2557 2553 2494 2560 2562
+ 2309 2359
= 2564 2378
spec 2370 57 2371
spec 2565 1379 2566
subst 2552 2554 2495 2563 2567
= 2321 2363
= 2320 1
* 2339 1
* 2341 5
= 2572 1
+ 52 2401
+ 62 863
= 2575 1
+ 57 2401
+ 2348 863
= 2578 2359
refl 2577
law 2580
subst 2579 2401 1379 2418 2581
+ 1 863
= 2575 2583
refl 2574
law 2585
subst 2584 52 57 2448 2586
subst 2576 2577 2548 2582 2587
spec 2466 1 2472
subst 2573 2574 2548 2588 2589
= 2320 57
refl 2542
law 2592
subst 2591 2313 2339 2487 2593
subst 2570 2571 2548 2590 2594
refl 2543
law 2596
subst 2569 2542 2548 2595 2597
subst 2547 2549 2495 2568 2598
refl 2544
law 2600
subst 2546 2543 2495 2599 2601
+ 1 2321
= 2322 2603
+ 2292 2543
refl 2605
law 2606
subst 2604 2292 2331 2412 2607
subst 2330 2544 2496 2602 2608
subst 2330 2496 2334 2541 2609
subst 2330 2334 2335 2493 2610
subst 2324 95 17 2329 2611
subst 2312 2313 109 2319 2612
mp 2307 2308 2613
intro 2614
mp 2303 393 2615
intro 2616
gen 2617
mp 98 393 2618
intro 2619
dne 2620
mp 2297 393 2621
intro 2622
gen 2623
mp 113 393 2624
intro 2625
dne 2626
intro 2627
intro 2628
gen 2629
gen 2630
gen 2631
gen 2632
mp 140 2291 2633
intro 2634
+ 206 94
+ 2636 1
= 2637 115
imp 2638 76
all 2639
imp 2640 76
+ 819 109
+ 2642 1
= 2643 2636
imp 2644 76
all 2645
imp 2646 76
+ 2636 8
= 2648 115
spec 2645 8 393
+ 2642 18
= 2651 1848
+ 2314 1
= 2651 2653
= 2651 1
+ 94 206
+ 5 2656
+ 1 2657
+ 2313 95
+ 2314 1858
= 1 2660
= 2660 1
+ 2339 1848
+ 2341 2342
= 2664 1
+ 1 2656
+ 5 2666
spec 2158 1 2159
spec 32 2656 2668
+ 206 1848
+ 5 2670
+ 819 2342
+ 17 2672
= 2673 25
= 2672 1
+ 1 2636
+ 5 2642
= 2677 8
spec 2485 94 2486
refl 2676
law 2680
subst 2678 2636 2656 2679 2681
+ 819 8
+ 5 1168
= 2683 2684
+ 848 8
+ 848 1
+ 5 2687
= 2686 2688
all 2689
spec 34 206 393
spec 2690 1 2691
spec 2685 94 2692
subst 2675 2676 2666 2682 2693
refl 2671
law 2695
subst 2674 2670 2666 2694 2696
+ 2341 1
+ 17 1168
= 2698 2699
+ 117 1
= 2701 2155
all 2702
spec 23 5 393
spec 2703 206 2704
spec 2700 1848 2705
subst 2665 2671 2667 2697 2706
subst 2665 2667 2658 2669 2707
+ 2339 95
+ 2341 1858
= 2710 2698
refl 2709
law 2712
subst 2711 95 1848 1863 2713
+ 1 1858
= 2660 2715
refl 2659
law 2717
subst 2716 2313 2339 2487 2718
subst 2662 2709 2663 2714 2719
subst 2662 2663 2658 2708 2720
subst 2661 2659 2658 2721 2718
+ 2656 13
+ 109 819
+ 5 17
+ 2724 2725
= 2726 1
+ 1 2339
+ 94 2728
+ 5 2341
+ 109 2730
= 2731 1
+ 94 2339
+ 1 2733
+ 109 2341
+ 5 2735
= 2736 8
+ 109 25
+ 17 110
= 2738 2739
spec 1873 5 1874
spec 2740 206 2741
refl 2734
law 2743
subst 2737 2733 2657 2742 2744
+ 109 8
+ 5 110
= 2746 2747
spec 1873 1 1874
spec 2748 2339 2749
subst 2732 2734 2658 2745 2750
+ 206 13
+ 94 2752
+ 819 2725
+ 109 2754
= 2755 110
= 2754 1
+ 1 2313
+ 5 2314
= 2759 8
refl 2758
law 2761
subst 2760 2313 2339 2487 2762
spec 2685 5 2692
subst 2757 2758 2728 2763 2764
refl 2753
law 2766
subst 2756 2752 2728 2765 2767
+ 2724 1
+ 109 1168
= 2769 2770
+ 2313 1
= 2772 1870
all 2773
spec 23 94 393
spec 2774 206 2775
spec 2771 13 2776
subst 2727 2753 2729 2768 2777
subst 2727 2729 2658 2751 2778
+ 2656 8
+ 2724 18
= 2781 2769
refl 2780
law 2783
subst 2782 8 13 2138 2784
+ 1 18
= 2651 2786
refl 2648
law 2788
subst 2787 2636 2656 2679 2789
subst 2655 2780 2723 2785 2790
subst 2655 2723 2658 2779 2791
subst 2655 2658 2659 2722 2792
subst 2654 95 17 2329 2793
subst 2652 2313 109 2319 2794
mp 2649 2650 2795
intro 2796
mp 2647 393 2797
intro 2798
gen 2799
mp 98 393 2800
intro 2801
dne 2802
mp 2641 393 2803
intro 2804
gen 2805
mp 113 393 2806
intro 2807
dne 2808
intro 2809
intro 2810
gen 2811
gen 2812
gen 2813
gen 2814
mp 127 2635 2815
intro 2816
= 110 17
imp 2818 76
all 2819
imp 2820 76
= 2746 17
spec 1165 8 393
+ 206 18
= 2824 1
= 2824 13
= 1 109
+ 206 17
= 1 2828
refl 1858
law 2830
subst 2829 1858 94 393 2831
refl 94
law 2833
subst 2827 94 1858 2832 2834
+ 1 2342
+ 1858 1
+ 2828 5
= 1 2838
= 2838 1
+ 2342 1
+ 17 206
+ 2842 5
= 2843 1
+ 5 1301
spec 32 109 2668
+ 17 2313
= 2847 25
= 1163 1304
spec 15 109 393
spec 2849 1 2850
refl 2747
law 2852
subst 2848 110 1301 2851 2853
+ 2842 1
+ 17 1163
= 2855 2856
spec 2703 109 2704
spec 2857 1 2858
subst 2844 2747 2845 2854 2859
subst 2844 2845 2836 2846 2860
= 2838 13
spec 2849 5 2850
refl 2837
law 2864
subst 2862 1858 2342 2863 2865
subst 2840 2841 2836 2861 2866
subst 2839 2837 2836 2867 2865
+ 109 13
+ 206 2725
= 2870 1
+ 5 2828
= 2872 8
refl 2715
law 2874
subst 2873 1858 2342 2863 2875
all 2685
spec 34 109 393
spec 2877 1 2878
spec 1872 5 2879
subst 2871 2715 2836 2876 2880
= 2824 1163
refl 2746
law 2883
subst 2882 8 13 2138 2884
subst 2825 2869 2836 2881 2885
subst 2825 2836 2837 2868 2886
subst 2826 1858 94 2835 2887
subst 2825 95 17 2329 2888
mp 2822 2823 2889
intro 2890
mp 1167 393 2891
intro 2892
gen 2893
mp 98 393 2894
intro 2895
dne 2896
mp 2821 393 2897
intro 2898
gen 2899
mp 98 393 2900
intro 2901
dne 2902
intro 2903
intro 2904
gen 2905
gen 2906
gen 2907
mp 108 2817 2908
intro 2909
= 640 1
spec 88 0 393
= 642 1
subst 2913 5 1 393 646
mp 2911 2912 2914
intro 2915
intro 2916
gen 2917
gen 2918
mp 93 2910 2919
intro 2920
spec 82 1 393
spec 3 1 393
mp 3 2922 2923
intro 2924
gen 2925
mp 85 2921 2926
intro 2927
= 1884 1
spec 77 0 393
mp 2929 2930 1888
intro 2931
gen 2932
mp 80 2928 2933
intro 2934
+ 94 17
* 2936 5
= 2937 1
* 1 18
* 5 2936
= 2940 1
+ 2445 57
+ 2304 2348
= 2943 1
+ 63 57
+ 130 2348
+ 130 1
= 2946 2947
spec 59 1 393
spec 58 5 2949
refl 2945
law 2951
subst 2948 57 52 2950 2952
+ 1 2348
= 2943 2954
spec 58 17 2949
refl 2942
law 2957
subst 2955 2445 63 2956 2958
subst 2944 2945 70 2953 2959
* 5 95
+ 2304 52
= 2961 2962
spec 67 1 393
spec 66 17 2964
spec 2963 5 2965
subst 2941 2942 70 2960 2966
* 2936 1
* 1 2936
= 2968 2969
spec 59 18 393
spec 2970 1 2971
subst 2938 2939 70 2967 2972
gen 2973
gen 2974
gen 2975
mp 74 2935 2976
intro 2977
* 17 2109
* 17 166
+ 62 2980
= 2979 2981
imp 65 2982
all 2983
* 5 1884
* 5 0
+ 52 2986
= 2985 2987
ind 65
* 17 640
= 2990 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2994 2995
* 17 0
= 1 2997
mul0 5
law 2999
refl 2986
law 3001
subst 2998 2986 0 3000 3002
refl 2993
law 3004
subst 2996 0 2986 3003 3005
= 1 2994
add0 52
law 3008
subst 3007 2993 52 3009 3005
subst 2992 2993 2987 3006 3010
= 2990 63
refl 2985
law 3013
subst 3012 1884 1 1888 3014
subst 2991 52 2987 3011 3015
mp 2988 2989 3016
* 94 2123
= 3018 1
* 17 9
s 18
* 94 3021
= 3022 1
+ 61 17
* 94 18
+ 3025 94
= 3026 1
+ 64 17
* 94 17
+ 3029 130
+ 3030 94
= 3031 1
+ 63 17
+ 62 3033
+ 130 94
+ 3029 3035
+ 3029 1
= 3036 3037
* 94 6
= 1 3039
mulS 17 1
law 3041
refl 2980
law 3043
subst 3040 2980 3033 3042 3044
refl 3034
law 3046
subst 3038 3033 2980 3045 3047
+ 3030 1
+ 3029 2947
= 3049 3050
+ 233 5
+ 3052 1
+ 233 8
= 3053 3054
all 3055
spec 23 62 393
spec 3056 63 3057
spec 3051 17 3058
subst 3032 3034 2981 3048 3059
= 3026 1848
refl 3024
law 3062
subst 3061 61 64 393 3063
subst 3027 3028 2981 3060 3064
mulS 17 8
law 3066
subst 3023 3024 2981 3065 3067
= 3018 273
addS 5 1
law 3070
refl 2979
law 3072
subst 3069 2109 9 3071 3073
subst 3019 3020 2981 3068 3074
intro 3075
gen 3076
mp 2984 3017 3077
gen 3078
gen 3079
mp 68 2978 3080
intro 3081
* 5 166
* 166 5
= 3083 3084
imp 58 3085
all 3086
= 589 48
ind 58
= 2986 1
* 0 5
= 1 3091
spec 49 1 393
refl 48
law 3094
subst 3092 48 0 3093 3095
mul0 1
law 3097
subst 3090 0 48 3096 3098
mp 3088 3089 3099
* 17 6
= 3101 1
+ 52 5
+ 62 17
= 3104 1
+ 57 5
* 6 17
= 1 3107
spec 55 1 393
spec 54 5 3109
refl 3084
law 3111
subst 3108 3084 3106 3110 3112
= 3104 42
refl 3103
law 3115
subst 3114 52 57 393 3116
subst 3105 3106 3084 3113 3117
mulS 5 1
law 3119
subst 3102 3103 3084 3118 3120
intro 3121
gen 3122
mp 3087 3100 3123
gen 3124
mp 60 3082 3125
intro 3126
* 6 166
+ 3083 166
= 3128 3129
imp 54 3130
all 3131
* 166 0
+ 589 0
= 3133 3134
ind 54
* 6 0
= 3137 1
+ 2986 0
= 1 3139
add0 589
law 3141
refl 3134
law 3143
subst 3140 3134 589 3142 3144
= 1 2986
refl 589
law 3147
subst 3146 589 0 3098 3148
subst 1009 589 3134 3145 3149
mul0 166
law 3151
subst 3138 0 3134 3150 3152
mp 3135 3136 3153
* 141 6
= 3155 1
+ 51 6
+ 1201 141
= 3158 1
+ 53 6
+ 62 5
+ 3161 141
= 3162 1
+ 53 5
s 3164
+ 3161 17
s 3166
= 3167 1
+ 3103 1
s 3169
+ 3104 5
s 3171
= 3172 1
+ 3103 166
+ 3104 6
= 3175 2111
= 1 3101
refl 3083
law 3178
subst 3177 3083 3103 3120 3179
refl 3174
law 3181
subst 3176 3103 3083 3180 3182
= 1 3175
addS 3103 1
law 3185
subst 3184 3174 3170 3186 3182
subst 3173 3174 3129 3183 3187
= 3167 166
+ 3161 1
+ 2995 5
= 3190 3191
+ 3029 5
+ 3193 1
+ 3037 5
= 3194 3195
all 3196
spec 29 52 393
spec 3197 1 3198
spec 3192 5 3199
refl 3165
law 3201
subst 3189 3164 3169 3200 3202
subst 3168 3170 3129 3188 3203
addS 53 5
law 3205
subst 3163 3165 3129 3204 3206
= 3158 2115
refl 3157
law 3209
subst 3208 51 53 393 3210
subst 3159 3160 3129 3207 3211
mulS 6 1
law 3213
subst 3156 3157 3129 3212 3214
intro 3215
gen 3216
mp 3132 3154 3217
gen 3218
mp 56 3127 3219
intro 3220
* 0 166
= 3222 0
imp 49 3223
all 3224
* 0 0
= 3226 0
ind 49
mul0 0
law 3229
mp 3227 3228 3230
* 0 6
= 3232 1
+ 48 0
+ 3091 0
= 3235 1
add0 48
law 3237
subst 3236 48 0 393 3238
mulS 0 1
law 3240
subst 3233 3234 0 3239 3241
intro 3242
gen 3243
mp 3225 3231 3244
mp 50 3221 3245
intro 3246
= 95 25
imp 3248 804
= 110 8
imp 3250 897
all 3251
spec 40 17 393
spec 3252 5 3253
spec 3249 1 3254
= 117 1
= 2197 1
spec 14 5 1880
subst 3257 13 8 3258 393
subst 3256 42 8 3259 2240
mp 36 3255 3260
intro 3261
gen 3262
gen 3263
gen 3264
mp 47 3247 3265
intro 3266
+ 17 166
= 3268 2109
imp 3269 37
imp 38 3270
all 3271
= 640 1884
imp 3273 86
ind 38
subst 2913 1884 1 1888 393
subst 250 640 1 3276 2130
intro 3277
mp 3274 3275 3278
= 2192 9
inj 25 8
law 3281
+ 94 6
= 3283 1
subst 3284 2109 9 3071 393
= 1 3283
addS 17 1
law 3287
refl 3268
law 3289
subst 3286 3268 2192 3288 3290
subst 2195 3268 9 3285 3291
mp 3280 3282 3292
mp 36 393 3293
intro 3294
intro 3295
gen 3296
mp 3272 3279 3297
gen 3298
gen 3299
mp 41 3267 3300
intro 3301
+ 94 18
= 3303 1
+ 2936 5
= 3305 1
+ 2725 1
+ 17 94
+ 3308 1
+ 17 95
= 3309 3310
spec 2703 17 2704
spec 3311 1 3312
= 3305 13
spec 2208 5 2209
refl 19
law 3316
subst 3314 18 2725 3315 3317
subst 3306 3307 31 3313 3318
= 1 3305
+ 2936 1
+ 94 25
= 3321 3322
= 2837 2746
all 3324
spec 23 17 393
spec 3325 5 3326
spec 3323 1 3327
subst 3320 19 20 3328 3317
subst 3304 19 31 3319 3329
gen 3330
gen 3331
gen 3332
mp 35 3302 3333
intro 3334
+ 17 13
+ 117 17
= 1 3337
spec 3325 1 3326
spec 2702 5 3339
refl 26
law 3341
subst 3338 26 3336 3340 3342
= 3303 95
refl 20
law 3345
subst 3344 8 13 2138 3346
subst 3304 3336 26 3343 3347
subst 3306 20 26 3348 3328
gen 3349
gen 3350
gen 3351
mp 30 3335 3352
intro 3353
+ 18 166
+ 17 2109
= 3355 3356
imp 21 3357
all 3358
+ 8 0
+ 5 1884
= 3360 3361
ind 21
+ 18 0
= 3364 1
= 18 25
= 1 640
refl 1884
law 3368
subst 3367 1884 1 1888 3369
refl 8
law 3371
subst 3366 1 1884 3370 3372
add0 8
law 3374
subst 3365 8 3361 3373 3375
mp 3362 3363 3376
+ 2936 6
= 3378 1
s 19
s 3305
= 3381 1
s 20
s 3303
= 3384 1
+ 17 9
+ 94 3021
= 3387 95
= 1 2123
subst 3389 2109 9 3071 2165
refl 3386
law 3391
subst 3388 9 2109 3390 3392
= 1 3387
addS 17 8
law 3395
subst 3394 3386 3383 3396 3392
subst 3385 3386 3356 3393 3397
= 3381 166
refl 3380
law 3400
subst 3399 19 20 393 3401
subst 3382 3383 3356 3398 3402
addS 18 1
law 3404
subst 3379 3380 3356 3403 3405
intro 3406
gen 3407
mp 3359 3377 3408
gen 3409
gen 3410
mp 24 3354 3411
intro 3412
+ 166 5
= 2109 3414
imp 14 3415
all 3416
= 1884 2
ind 14
+ 0 5
= 1 3420
refl 2
law 3422
subst 3421 2 1 2923 3423
subst 2911 1 2 3424 1888
mp 3418 3419 3425
= 3021 1
s 13
+ 6 17
= 1 3429
spec 11 1 393
spec 10 5 3431
refl 3414
law 3433
subst 3430 3414 3428 3432 3434
= 3021 166
refl 9
law 3437
subst 3436 8 13 393 3438
subst 3427 3428 3414 3435 3439
subst 2124 9 3414 3440 3071
intro 3441
gen 3442
mp 3417 3426 3443
gen 3444
mp 16 3413 3445
intro 3446
+ 6 166
s 2109
= 3448 3449
imp 10 3450
all 3451
+ 166 0
= 3453 1885
ind 10
+ 6 0
= 3456 1
subst 2064 1 1884 3370 2085
add0 166
law 3459
subst 3457 166 1885 3458 3460
mp 3454 3455 3461
+ 141 6
= 3463 1
s 7
s 2125
= 3466 1
s 9
s 3021
= 3469 166
refl 3468
law 3471
subst 3470 9 2109 3390 3472
= 3466 166
refl 3465
law 3475
subst 3474 7 9 393 3476
subst 3467 3468 3449 3473 3477
addS 6 1
law 3479
subst 3464 3465 3449 3478 3480
intro 3481
gen 3482
mp 3452 3462 3483
gen 3484
mp 12 3447 3485
intro 3486
+ 0 166
= 3488 166
imp 3 3489
all 3490
+ 0 0
= 3492 0
ind 3
add0 0
law 3495
mp 3493 3494 3496
+ 0 6
= 3498 1
s 2
s 3420
= 3501 166
refl 3500
law 3503
subst 3502 2 1 393 3504
addS 0 1
law 3506
subst 3499 3500 166 3505 3507
intro 3508
gen 3509
mp 3491 3497 3510
mp 4 3487 3511"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((((0 = 0) → (n1 = n0)) → ((((((0 = 0) → False) → ((0 = n0) → (n1 = 0))) → ((((0 = 0) → False) → (((0 = n0) → False) → (n1 = 0))) → False)) → False) → False)) → False) → (n1 = n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((((n1 = 0) → False) → ((n1 = n0) → (n2 = 0))) → ((((n1 = 0) → False) → (((n1 = n0) → False) → (n2 = n1))) → False)) → False) → False)) → False) → (((((n1 = 0) → (n3 = n0)) → ((((((n1 = 0) → False) → ((n1 = n0) → (n3 = 0))) → ((((n1 = 0) → False) → (((n1 = n0) → False) → (n3 = n1))) → False)) → False) → False)) → False) → (n2 = n3))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ n0)) = 0) → (n1 = (Nat.succ 0))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ n0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) * n2) + n1) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((((0 = 0) → (n1 = n0)) ∧ ((((0 = 0) → False) → ((0 = n0) → (n1 = 0))) ∧ (((0 = 0) → False) → (((0 = n0) → False) → (n1 = 0))))) → (n1 = n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((((n1 = 0) → False) → ((n1 = n0) → (n2 = 0))) ∧ (((n1 = 0) → False) → (((n1 = n0) → False) → (n2 = n1))))) → ((((n1 = 0) → (n3 = n0)) ∧ ((((n1 = 0) → False) → ((n1 = n0) → (n3 = 0))) ∧ (((n1 = 0) → False) → (((n1 = n0) → False) → (n3 = n1))))) → (n2 = n3))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ n0)) = 0) → (n1 = (Nat.succ 0))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ n0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ n0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) * n2) + n1) = (Nat.succ 0)))))) → (n1 = (Nat.succ 0))))))) :=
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
