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
imp 387 7
= 356 107
imp 389 7
all 390
imp 391 7
= 42 290
imp 393 7
all 394
imp 395 7
imp 396 232
+ 290 2
= 398 4
imp 399 7
all 400
imp 401 7
imp 231 239
imp 402 403
= 398 107
imp 405 7
all 406
imp 407 7
= 0 4
= 13 107
imp 409 410
imp 408 411
imp 412 7
imp 404 413
imp 414 7
imp 415 7
imp 318 416
imp 417 7
imp 418 7
imp 397 419
imp 420 7
imp 410 361
imp 410 7
= 13 190
imp 424 328
imp 423 425
imp 424 7
imp 427 47
imp 423 428
imp 429 7
imp 426 430
imp 431 7
imp 432 7
imp 422 433
imp 434 7
= 42 355
imp 436 7
all 437
imp 438 7
= 2 0
imp 439 440
imp 317 440
= 356 4
imp 443 7
all 444
imp 445 7
imp 231 156
imp 446 447
imp 409 361
imp 392 449
imp 450 7
imp 448 451
imp 452 7
imp 453 7
imp 442 454
imp 455 7
imp 456 7
imp 441 457
imp 458 7
imp 435 459
imp 421 460
imp 392 461
all 462
all 463
all 464
all 465
all 466
= 266 107
imp 468 7
all 469
imp 470 7
imp 122 47
= 234 0
imp 473 7
all 474
imp 475 7
imp 476 60
= 2 4
imp 232 478
imp 238 479
imp 480 7
imp 477 481
imp 482 7
imp 483 7
imp 48 484
imp 485 7
imp 486 7
imp 472 487
imp 488 7
imp 489 47
imp 471 490
all 491
all 492
all 493
all 494
imp 194 47
imp 223 60
= 2 5
imp 232 498
imp 317 499
imp 500 7
imp 497 501
imp 502 7
imp 503 7
imp 48 504
imp 505 7
imp 506 7
imp 496 507
imp 508 7
imp 489 509
imp 471 510
all 511
all 512
all 513
all 514
+ 4 13
= 516 0
imp 238 517
imp 471 164
imp 519 7
imp 518 520
imp 521 7
imp 317 43
= 266 190
imp 524 7
all 525
imp 526 7
imp 527 101
imp 528 7
imp 523 529
imp 530 7
s 2
= 13 532
imp 317 533
imp 531 534
imp 522 535
all 536
all 537
all 538
all 539
= 266 0
imp 541 7
all 542
imp 543 7
+ 0 2
= 545 13
imp 544 546
= 545 4
imp 548 7
all 549
imp 550 7
imp 551 101
imp 552 7
imp 547 553
imp 554 7
imp 555 552
all 556
all 557
all 558
imp 559 7
imp 540 560
imp 561 7
imp 562 7
imp 515 563
imp 564 7
imp 565 7
imp 495 566
imp 567 7
imp 568 7
imp 467 569
imp 570 7
imp 571 7
imp 388 572
imp 573 7"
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
imp 167 102
all 369
all 370
= 25 106
imp 372 83
all 373
imp 374 83
imp 375 195
imp 111 185
imp 377 83
imp 376 378
imp 379 83
imp 380 376
all 381
all 382
all 383
imp 380 377
all 385
all 386
all 387
= 163 247
imp 389 83
all 390
imp 391 83
= 162 0
= 1 6
imp 393 394
= 210 247
imp 396 83
all 397
imp 398 83
= 7 247
imp 400 83
all 401
imp 402 83
* 247 1
+ 404 5
= 405 162
imp 406 83
all 407
imp 408 83
imp 409 83
imp 403 410
imp 411 83
imp 399 412
imp 413 83
imp 395 414
imp 415 83
imp 392 416
= 1 5
imp 364 418
imp 419 83
imp 417 420
imp 421 83
imp 422 419
all 423
all 424
all 425
imp 292 394
imp 422 427
all 428
all 429
all 430
= 163 162
imp 432 83
all 433
imp 434 83
= 6 0
imp 436 394
= 210 162
imp 438 83
all 439
imp 440 83
= 7 162
imp 442 83
all 443
imp 444 83
* 162 1
+ 446 5
= 447 162
imp 448 83
all 449
imp 450 83
imp 451 83
imp 445 452
imp 453 83
imp 441 454
imp 455 83
imp 437 456
imp 457 83
imp 435 458
= 163 17
imp 460 83
all 461
imp 462 83
imp 463 418
imp 464 83
imp 459 465
imp 466 83
imp 467 185
all 468
all 469
s 247
+ 471 1
= 472 121
imp 473 83
all 474
imp 475 83
= 106 0
= 5 51
imp 477 478
= 210 121
imp 480 83
all 481
imp 482 83
= 163 121
imp 484 83
all 485
imp 486 83
* 121 1
+ 488 17
= 489 51
imp 490 83
all 491
imp 492 83
imp 493 83
imp 487 494
imp 495 83
imp 483 496
imp 497 83
imp 479 498
imp 499 83
= 1 18
imp 477 501
= 7 121
imp 503 83
all 504
imp 505 83
+ 488 5
+ 106 17
= 507 508
imp 509 83
all 510
imp 511 83
imp 512 83
imp 506 513
imp 514 83
imp 483 515
imp 516 83
imp 502 517
imp 518 83
= 1 162
imp 519 520
imp 500 521
imp 476 522
all 523
all 524
all 525
all 526
= 163 224
imp 528 83
all 529
imp 530 83
= 247 0
imp 532 394
= 210 224
imp 534 83
all 535
imp 536 83
= 7 224
imp 538 83
all 539
imp 540 83
+ 235 5
= 542 162
imp 543 83
all 544
imp 545 83
imp 546 83
imp 541 547
imp 548 83
imp 537 549
imp 550 83
imp 533 551
imp 552 83
imp 531 553
= 225 17
imp 555 83
all 556
imp 557 83
imp 558 418
imp 559 83
imp 554 560
imp 561 83
= 248 121
imp 563 83
all 564
imp 565 83
= 5 17
imp 566 567
= 5 162
imp 126 569
imp 570 83
imp 568 571
imp 572 83
imp 573 520
imp 562 574
all 575
all 576
all 577
all 578
= 18 1
imp 580 115
all 581
all 582
all 583
imp 198 83
imp 180 585
all 586
all 587
v n6
+ 589 106
= 590 226
+ 589 17
= 592 121
+ 589 5
= 594 1
= 248 224
imp 596 83
all 597
imp 598 83
imp 532 569
= 236 247
imp 601 83
all 602
imp 603 83
imp 604 83
imp 531 605
imp 606 83
imp 537 607
imp 608 83
imp 600 609
imp 610 83
imp 599 611
= 225 106
imp 613 83
all 614
imp 615 83
imp 616 567
imp 617 83
imp 612 618
imp 619 83
s 589
+ 621 1
= 622 226
imp 623 83
all 624
imp 625 83
= 1 121
imp 626 627
imp 620 628
imp 595 629
imp 593 630
imp 591 631
all 632
all 633
all 634
all 635
all 636
all 637
all 638
= 121 226
= 1 589
imp 640 641
imp 620 642
imp 595 643
imp 593 644
imp 591 645
all 646
all 647
all 648
all 649
all 650
all 651
all 652
+ 227 1
= 654 589
imp 655 83
all 656
imp 657 83
= 1 224
imp 658 659
imp 620 660
imp 595 661
imp 593 662
imp 591 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
= 654 121
imp 672 83
all 673
imp 674 83
imp 252 567
+ 226 1
= 677 106
imp 678 83
all 679
imp 680 83
imp 566 569
imp 681 682
= 677 121
imp 684 83
all 685
imp 686 83
= 17 106
= 5 121
imp 688 689
imp 687 690
imp 691 83
imp 683 692
imp 693 83
imp 694 83
imp 617 695
imp 696 83
imp 697 83
imp 676 698
imp 699 83
imp 689 659
imp 689 83
= 5 224
imp 703 627
imp 702 704
imp 703 83
imp 706 418
imp 702 707
imp 708 83
imp 705 709
imp 710 83
imp 711 83
imp 701 712
imp 713 83
= 248 227
imp 715 83
all 716
imp 717 83
= 1 17
imp 718 719
imp 616 719
= 654 106
imp 722 83
all 723
imp 724 83
imp 566 520
imp 725 726
imp 688 659
imp 675 728
imp 729 83
imp 727 730
imp 731 83
imp 732 83
imp 721 733
imp 734 83
imp 735 83
imp 720 736
imp 737 83
imp 714 738
imp 700 739
imp 675 740
all 741
all 742
all 743
all 744
all 745
= 107 121
imp 747 83
all 748
imp 749 83
imp 487 418
= 122 17
imp 752 83
all 753
imp 754 83
imp 755 427
imp 567 306
imp 126 757
imp 758 83
imp 756 759
imp 760 83
imp 761 83
imp 419 762
imp 763 83
imp 764 83
imp 751 765
imp 766 83
imp 767 418
imp 750 768
all 769
all 770
all 771
all 772
imp 531 418
imp 558 427
= 1 247
imp 567 776
imp 616 777
imp 778 83
imp 775 779
imp 780 83
imp 781 83
imp 419 782
imp 783 83
imp 784 83
imp 774 785
imp 786 83
imp 767 787
imp 750 788
all 789
all 790
all 791
all 792
= 129 17
imp 126 794
imp 750 330
imp 796 83
imp 795 797
imp 798 83
imp 616 361
= 107 224
imp 801 83
all 802
imp 803 83
imp 804 185
imp 805 83
imp 800 806
imp 807 83
imp 616 188
imp 808 809
imp 799 810
all 811
all 812
all 813
all 814
imp 111 99
imp 375 185
imp 817 83
imp 816 818
imp 819 83
imp 820 817
all 821
all 822
all 823
imp 824 83
imp 815 825
imp 826 83
imp 827 83
imp 793 828
imp 829 83
imp 830 83
imp 773 831
imp 832 83
imp 833 83
imp 746 834
imp 835 83
imp 579 83
imp 350 837
imp 838 83
imp 839 83
imp 527 840
imp 841 83
imp 842 83
imp 470 843
imp 844 83
imp 845 83
imp 431 846
imp 847 83
imp 848 83
imp 426 849
imp 850 83
imp 671 83
imp 653 852
imp 853 83
imp 854 83
imp 639 855
imp 856 83
imp 857 83
imp 588 858
imp 859 83
imp 860 83
imp 584 861
imp 862 83
imp 863 83
imp 851 864
imp 865 83
hyp
mp 426 867 867
mp 431 867 867
mp 470 867 867
mp 527 867 867
mp 350 867 867
mp 579 872 867
intro 873
mp 839 871 874
intro 875
mp 842 870 876
intro 877
mp 845 869 878
intro 879
mp 848 868 880
intro 881
mp 851 867 882
mp 584 867 867
mp 588 867 867
mp 639 867 867
mp 653 867 867
mp 671 887 867
intro 888
mp 854 886 889
intro 890
mp 857 885 891
intro 892
mp 860 884 893
intro 894
mp 863 883 895
intro 896
mp 866 867 897
mp 746 867 867
mp 773 867 867
mp 793 867 867
mp 815 867 867
mp 824 902 867
intro 903
mp 827 901 904
intro 905
mp 830 900 906
intro 907
mp 833 899 908
intro 909
mp 836 898 910
intro 911
intro 912
imp 126 108
imp 750 185
imp 915 83
imp 914 916
imp 917 83
imp 918 915
= 25 121
imp 920 83
all 921
imp 922 83
= 8 106
imp 923 924
imp 755 185
imp 926 83
imp 925 927
imp 928 83
imp 929 926
all 930
spec 387 5 867
spec 931 17 932
spec 919 1 933
mp 820 934 867
mp 375 935 867
intro 936
intro 937
gen 938
gen 939
gen 940
mp 824 913 941
intro 942
+ 106 187
= 129 944
+ 1 6
= 42 946
= 17 6
imp 947 948
+ 1 106
= 950 13
imp 951 269
all 952
spec 46 5 867
spec 953 187 954
spec 949 106 955
= 127 1
= 106 1
+ 224 5
= 959 1
+ 51 950
+ 121 6
= 1 962
= 962 1
+ 106 210
+ 51 5
+ 121 966
= 967 1
+ 51 107
+ 121 5
+ 51 970
= 971 210
+ 1 121
= 122 973
spec 15 106 867
spec 974 1 975
refl 969
law 977
subst 972 107 950 976 978
+ 121 210
+ 51 122
= 980 981
+ 226 8
+ 5 677
= 983 984
all 985
spec 34 106 867
spec 986 51 987
spec 982 1 988
subst 968 969 961 979 989
= 962 122
= 6 1
+ 1 51
spec 15 1 867
spec 14 51 994
+ 5 51
= 1 996
= 996 1
+ 1 0
s 999
+ 5 0
s 1001
= 1002 187
add0 1
law 1004
refl 1000
law 1006
subst 1003 999 1 1005 1007
addS 1 0
law 1009
subst 998 1000 187 1008 1010
refl 993
law 1012
subst 997 993 187 1011 1013
subst 992 993 210 995 1014
refl 944
law 1016
subst 991 187 210 1015 1017
subst 964 965 961 990 1018
subst 963 944 961 1019 1017
+ 51 106
+ 1021 1
+ 51 121
+ 1023 5
= 1024 1
+ 1023 1
= 1026 981
+ 966 1
+ 51 8
= 1028 1029
all 1030
spec 23 51 867
spec 1031 106 1032
spec 1027 1 1033
subst 1025 969 961 979 1034
= 959 13
= 224 1
+ 106 51
spec 974 51 975
+ 121 51
= 1 1040
= 1040 1
+ 106 0
s 1043
+ 121 0
s 1045
= 1046 187
add0 106
law 1048
refl 1044
law 1050
subst 1047 1043 106 1049 1051
addS 106 0
law 1053
subst 1042 1044 247 1052 1054
refl 1038
law 1056
subst 1041 1038 247 1055 1057
subst 1037 1038 1021 1039 1058
refl 248
law 1060
subst 1036 247 1021 1059 1061
subst 960 1022 961 1035 1062
subst 960 961 944 1020 1063
= 1 959
imp 675 613
= 122 227
imp 1067 83
all 1068
imp 1069 83
imp 1070 185
imp 1071 83
imp 1066 1072
imp 1073 83
imp 1074 1066
= 25 226
imp 1076 83
all 1077
imp 1078 83
= 8 121
imp 1079 1080
= 677 17
imp 1082 83
all 1083
imp 1084 83
imp 1085 185
imp 1086 83
imp 1081 1087
imp 1088 83
imp 1089 1081
all 1090
spec 383 17 867
spec 1091 247 1092
spec 1075 1 1093
mp 808 1094 867
mp 616 1095 867
subst 1065 248 17 1096 1061
subst 958 248 944 1064 1097
imp 687 123
= 122 226
imp 1100 83
all 1101
imp 1102 83
imp 1103 185
imp 1104 83
imp 1099 1105
imp 1106 83
imp 1107 1099
spec 1091 106 1092
spec 1108 5 1109
mp 799 1110 867
= 122 224
imp 1112 83
all 1113
imp 1114 83
= 677 227
imp 1116 83
all 1117
imp 1118 83
= 654 5
imp 1120 83
all 1121
imp 1122 83
= 677 5
imp 1124 83
all 1125
imp 1126 83
imp 1123 1127
imp 1119 1128
+ 589 1
= 1130 17
imp 1131 83
all 1132
imp 1133 83
= 1130 5
imp 1135 83
all 1136
imp 1137 83
imp 102 1138
imp 1134 1139
all 1140
spec 119 106 867
spec 1141 247 1142
spec 1129 17 1143
spec 96 106 867
mp 1115 1144 1145
mp 616 1146 867
mp 126 1111 1147
subst 957 17 944 1098 1148
mp 945 956 1149
intro 1150
intro 1151
intro 1152
gen 1153
gen 1154
gen 1155
gen 1156
mp 815 943 1157
intro 1158
imp 252 719
imp 681 726
imp 688 627
imp 687 1162
imp 1163 83
imp 1161 1164
imp 1165 83
imp 1166 83
imp 721 1167
imp 1168 83
imp 1169 83
imp 1160 1170
imp 1171 83
imp 1172 719
imp 1103 1173
= 677 589
imp 1175 83
all 1176
imp 1177 83
= 163 589
imp 1179 83
all 1180
imp 1181 83
imp 1182 418
= 654 17
imp 1184 83
all 1185
imp 1186 83
imp 1187 418
= 163 226
imp 1189 83
all 1190
imp 1191 83
imp 1192 394
imp 1134 1193
= 1130 226
imp 1195 83
all 1196
imp 1197 83
= 1 226
imp 689 1199
imp 1198 1200
imp 1201 83
imp 1194 1202
imp 1203 83
imp 1204 83
imp 1188 1205
imp 1206 83
imp 1207 83
imp 1183 1208
imp 1209 83
imp 1210 418
imp 1178 1211
all 1212
v n7
= 107 1214
imp 1215 83
all 1216
imp 1217 83
= 163 1214
imp 1219 83
all 1220
imp 1221 83
imp 1222 418
+ 1214 1
= 1224 17
imp 1225 83
all 1226
imp 1227 83
imp 1228 427
= 1224 106
imp 1230 83
all 1231
imp 1232 83
imp 567 641
imp 1233 1234
imp 1235 83
imp 1229 1236
imp 1237 83
imp 1238 83
imp 419 1239
imp 1240 83
imp 1241 83
imp 1223 1242
imp 1243 83
imp 1244 418
imp 1218 1245
all 1246
all 1247
spec 772 106 867
spec 1248 17 1249
spec 1213 5 1250
spec 1174 1 1251
mp 750 1252 867
mp 767 1253 867
intro 1254
mp 774 867 1255
mp 419 867 1255
= 225 121
imp 1258 83
all 1259
imp 1260 83
spec 175 106 867
= 122 5
imp 1263 83
all 1264
imp 1265 83
imp 1266 1123
imp 675 1267
= 622 17
imp 1269 83
all 1270
imp 1271 83
= 622 5
imp 1273 83
all 1274
imp 1275 83
imp 102 1276
imp 1272 1277
all 1278
spec 119 247 867
spec 1279 17 1280
spec 1268 106 1281
imp 115 1123
imp 725 1283
spec 1279 5 1280
spec 1284 17 1285
mp 558 1286 867
= 25 162
imp 1288 83
all 1289
imp 1290 83
= 107 247
imp 1292 83
all 1293
imp 1294 83
= 248 5
imp 1296 83
all 1297
imp 1298 83
imp 1299 115
imp 1295 1300
imp 102 1266
imp 755 1302
all 1303
spec 119 5 867
spec 1304 6 1305
spec 1301 17 1306
spec 96 5 867
mp 1291 1307 1308
mp 292 1309 867
mp 375 1287 1310
mp 616 1282 1311
mp 750 1312 867
mp 1261 1262 1313
intro 1314
dne 1315
intro 1316
intro 1317
mp 775 867 1318
mp 616 1282 867
mp 750 1320 867
mp 1261 1262 1321
intro 1322
dne 1323
intro 1324
intro 1325
mp 778 1319 1326
intro 1327
mp 781 1257 1328
intro 1329
mp 784 1256 1330
intro 1331
intro 1332
intro 1333
gen 1334
gen 1335
gen 1336
gen 1337
mp 793 1159 1338
intro 1339
imp 487 83
imp 364 83
refl 5
law 1343
subst 719 5 106 867 1344
mp 764 867 867
intro 1346
intro 1347
mp 766 867 1348
intro 1349
dne 1350
mp 761 867 867
intro 1352
intro 1353
mp 763 1351 1354
intro 1355
dne 1356
mp 758 867 867
intro 1358
intro 1359
mp 760 1357 1360
intro 1361
dne 1362
imp 115 1127
imp 681 1364
spec 1141 5 1142
spec 1365 17 1366
imp 1299 83
imp 924 83
all 1369
imp 1370 83
imp 1368 1371
spec 353 5 867
spec 1372 106 1373
mp 1341 1374 867
mp 755 1367 1375
= 225 5
imp 1377 83
all 1378
imp 1379 83
imp 1380 83
imp 1080 83
all 1382
imp 1383 83
imp 1381 1384
spec 353 17 867
spec 1385 5 1386
mp 1342 1387 867
mp 375 1376 1388
mp 126 1363 1389
mp 567 1390 867
subst 98 106 5 1345 1391
intro 1392
imp 1371 270
imp 115 1394
spec 208 5 867
spec 1395 17 1396
mp 375 1397 1388
imp 1127 1266
imp 1103 1399
imp 102 1127
imp 1085 1401
all 1402
spec 119 17 867
spec 1403 106 1404
spec 1400 5 1405
mp 750 1406 867
mp 755 1407 1375
mp 111 1398 1408
mp 567 1393 1409
intro 1410
spec 1395 106 1396
imp 1266 115
imp 750 1413
spec 1304 17 1305
spec 1414 106 1415
mp 375 1416 1388
mp 750 1417 867
mp 923 1412 1418
mp 755 1419 1375
mp 283 1411 1420
mp 418 867 1421
intro 1422
mp 419 867 867
intro 1424
intro 1425
mp 763 1351 1426
intro 1427
dne 1428
mp 364 1429 867
mp 418 867 1430
intro 1431
mp 1342 1423 1432
intro 1433
dne 1434
mp 418 867 1435
intro 1436
mp 751 867 867
intro 1438
intro 1439
mp 766 867 1440
intro 1441
dne 1442
mp 487 1443 867
mp 418 867 1444
intro 1445
mp 1341 1437 1446
intro 1447
dne 1448
intro 1449
intro 1450
gen 1451
gen 1452
gen 1453
gen 1454
mp 773 1340 1455
intro 1456
imp 252 83
= 17 121
refl 17
law 1460
subst 306 17 121 867 1461
mp 711 867 867
intro 1463
intro 1464
mp 713 867 1465
intro 1466
dne 1467
mp 705 867 867
intro 1469
intro 1470
mp 710 1468 1471
intro 1472
dne 1473
imp 1199 83
subst 719 5 224 867 1344
= 121 224
= 654 227
imp 1478 83
all 1479
imp 1480 83
= 226 1
imp 1482 83
imp 1276 1483
spec 183 121 867
spec 1484 224 1485
spec 86 224 867
mp 1481 1486 1487
= 1 227
refl 224
law 1490
subst 1489 224 121 867 1491
mp 1477 1488 1492
intro 1493
subst 1475 224 5 1476 1494
mp 702 1474 1495
mp 703 1496 867
subst 98 121 17 1462 1497
intro 1498
= 187 227
subst 1500 121 17 1462 1491
subst 270 162 224 1501 867
mp 703 1499 1502
intro 1503
mp 697 867 867
intro 1505
intro 1506
mp 699 867 1507
intro 1508
dne 1509
mp 694 867 867
intro 1511
intro 1512
mp 696 1510 1513
intro 1514
dne 1515
mp 683 867 867
intro 1517
intro 1518
mp 693 1516 1519
intro 1520
dne 1521
= 121 17
imp 1482 1138
spec 104 121 867
spec 1524 17 1525
mp 1523 1526 1462
mp 681 1522 1527
subst 262 121 17 1462 867
mp 566 1528 1529
mp 569 1504 1530
intro 1531
= 107 226
imp 1533 83
all 1534
imp 1535 83
imp 1384 958
imp 1266 1537
spec 208 17 867
spec 1538 121 1539
= 225 6
imp 1541 83
all 1542
imp 1543 83
imp 1544 1266
spec 370 17 867
spec 1545 121 1546
mp 718 1547 867
mp 1536 1540 1548
spec 1385 121 1386
mp 1458 1550 867
mp 681 1549 1551
mp 1459 1532 1552
mp 719 867 1553
intro 1554
mp 708 867 867
intro 1556
intro 1557
mp 710 1468 1558
intro 1559
dne 1560
subst 719 5 17 867 1344
imp 958 83
imp 1380 1563
spec 183 17 867
spec 1564 121 1565
mp 252 1566 867
subst 1475 17 5 1562 1567
mp 702 1561 1568
imp 1489 83
spec 1564 224 1565
= 225 589
imp 1572 83
all 1573
imp 1574 83
imp 1138 1380
imp 1575 1576
imp 102 1123
imp 1187 1578
all 1579
spec 119 162 867
spec 1580 121 1581
spec 1577 224 1582
mp 252 1583 867
spec 96 121 867
mp 1119 1584 1585
mp 718 1571 1586
subst 1570 17 5 1562 1587
mp 706 1569 1588
subst 98 5 17 867 1589
intro 1590
mp 676 867 867
intro 1592
intro 1593
mp 699 867 1594
intro 1595
dne 1596
mp 252 1597 867
mp 567 1591 1598
mp 719 867 1599
intro 1600
mp 1458 1555 1601
intro 1602
dne 1603
intro 1604
mp 720 867 1605
spec 1484 17 1485
imp 1127 1276
imp 626 1608
s 1214
+ 1610 1
= 1611 17
imp 1612 83
all 1613
imp 1614 83
= 1611 5
imp 1616 83
all 1617
imp 1618 83
imp 102 1619
imp 1615 1620
all 1621
spec 119 224 867
spec 1622 106 1623
spec 1609 17 1624
mp 675 1625 867
mp 126 1626 1147
mp 725 1607 1627
mp 1523 1628 1462
intro 1629
subst 1475 17 5 1562 1630
mp 702 1561 1631
= 224 17
s 227
+ 1634 1
= 1635 106
imp 1636 83
all 1637
imp 1638 83
s 621
+ 1640 1
= 1641 5
imp 1642 83
all 1643
imp 1644 83
= 227 1
imp 1646 83
imp 1645 1647
spec 183 224 867
spec 1648 17 1649
= 1635 224
imp 1651 83
all 1652
imp 1653 83
= 1641 227
imp 1655 83
all 1656
imp 1657 83
imp 1123 1645
imp 1658 1659
s 1610
+ 1661 1
= 1662 17
imp 1663 83
all 1664
imp 1665 83
= 1662 5
imp 1667 83
all 1668
imp 1669 83
imp 102 1670
imp 1666 1671
all 1672
s 224
spec 119 1674 867
spec 1673 247 1675
spec 1660 17 1676
= 1641 6
imp 1678 83
all 1679
imp 1680 83
imp 1276 1681
spec 169 224 867
spec 1682 106 1683
mp 675 1684 867
mp 1654 1677 1685
mp 616 1686 867
mp 1639 1650 1687
subst 306 17 224 867 1461
mp 1633 1688 1689
intro 1690
subst 1570 17 5 1562 1691
mp 706 1632 1692
subst 98 5 17 867 1693
intro 1694
mp 617 867 867
intro 1696
intro 1697
mp 696 1510 1698
intro 1699
dne 1700
mp 616 1701 867
mp 567 1695 1702
intro 1703
mp 721 867 1704
subst 719 5 162 867 1344
= 121 162
= 654 247
imp 1708 83
all 1709
imp 1710 83
spec 1484 162 1485
= 622 6
imp 1713 83
all 1714
imp 1715 83
imp 1138 1716
spec 169 121 867
spec 1717 17 1718
= 1130 621
imp 1720 83
all 1721
imp 1722 83
imp 1276 1138
imp 1723 1724
= 1224 5
imp 1726 83
all 1727
imp 1728 83
imp 102 1729
imp 1228 1730
all 1731
spec 119 121 867
spec 1732 224 1733
spec 1725 17 1734
mp 1119 1735 1585
mp 725 1736 867
mp 681 1719 1737
mp 1711 1712 1738
refl 162
law 1740
subst 776 162 121 867 1741
mp 1707 1739 1742
intro 1743
subst 1475 162 5 1706 1744
mp 702 1561 1745
= 224 162
= 1635 247
imp 1748 83
all 1749
imp 1750 83
spec 1648 162 1649
spec 1682 17 1683
mp 725 1753 867
mp 1751 1752 1754
subst 776 162 224 867 1741
mp 1747 1755 1756
intro 1757
subst 1570 162 5 1706 1758
mp 706 1746 1759
subst 98 5 162 867 1760
intro 1761
mp 681 1522 1737
mp 566 1763 867
mp 569 1762 1764
intro 1765
intro 1766
mp 727 867 1767
mp 701 867 867
intro 1769
intro 1770
mp 713 867 1771
intro 1772
dne 1773
mp 689 1774 867
intro 1775
mp 691 867 867
intro 1777
intro 1778
mp 693 1516 1779
intro 1780
dne 1781
spec 1725 106 1734
mp 1119 1783 1585
mp 675 1784 867
mp 687 1782 1785
mp 688 1786 867
mp 689 1776 1787
intro 1788
intro 1789
mp 729 1768 1790
intro 1791
mp 732 1705 1792
intro 1793
mp 735 1606 1794
intro 1795
intro 1796
intro 1797
intro 1798
gen 1799
gen 1800
gen 1801
gen 1802
gen 1803
mp 746 1457 1804
intro 1805
+ 1214 17
= 1807 1
+ 589 162
+ 1214 247
= 1810 187
= 1810 1
+ 17 589
+ 51 1813
s 592
+ 1214 106
s 1816
= 1 1817
= 1817 1
+ 1813 51
+ 106 1214
+ 1821 51
= 1822 1
+ 51 589
+ 17 1824
= 965 969
+ 121 8
+ 5 122
= 1827 1828
all 1829
spec 34 17 867
spec 1830 51 1831
spec 1826 589 1832
+ 589 51
+ 17 1834
+ 1214 51
+ 106 1836
= 1837 107
+ 1 1214
= 1224 1839
spec 15 589 867
spec 1840 51 1841
refl 1835
law 1843
subst 1838 1834 1824 1842 1844
+ 1821 1
+ 106 1224
= 1846 1847
+ 970 1
= 1849 1827
all 1850
spec 23 17 867
spec 1851 589 1852
spec 1848 51 1853
subst 1823 1835 1825 1845 1854
subst 1823 1825 1814 1833 1855
s 1813
= 1 1822
+ 1813 0
s 1859
+ 1821 0
s 1861
= 1862 187
add0 1813
law 1864
refl 1860
law 1866
subst 1863 1859 1813 1865 1867
addS 1813 0
law 1869
subst 1823 1860 1857 1868 1870
refl 1820
law 1872
subst 1858 1820 1857 1871 1873
= 1817 187
spec 1840 17 1841
refl 1815
law 1877
subst 1875 592 1813 1876 1878
subst 1819 1857 1820 1874 1879
subst 1819 1820 1814 1856 1880
subst 1818 1815 1814 1881 1878
+ 51 17
+ 589 1883
+ 1214 1021
= 1885 1
+ 51 592
+ 51 1816
= 1888 210
refl 1887
law 1890
subst 1889 592 1813 1876 1891
+ 1214 210
+ 51 1224
= 1893 1894
v n8
+ 1896 8
+ 1896 1
+ 5 1898
= 1897 1899
all 1900
spec 34 589 867
spec 1901 51 1902
spec 1895 17 1903
subst 1886 1887 1814 1892 1904
= 1810 1224
= 247 1
+ 17 51
= 107 950
spec 15 17 867
spec 1909 51 1910
= 1 1038
= 1038 1
+ 17 0
s 1914
= 1044 187
add0 17
law 1917
refl 1915
law 1919
subst 1916 1914 17 1918 1920
addS 17 0
law 1922
subst 1913 1915 162 1921 1923
refl 1908
law 1925
subst 1912 1908 162 1924 1926
subst 1907 1908 1883 1911 1927
refl 1809
law 1929
subst 1906 162 1883 1928 1930
subst 1812 1884 1814 1905 1931
subst 1812 1814 1815 1882 1932
subst 1811 592 121 867 1933
= 1224 1810
subst 1935 162 5 1706 1930
subst 1808 1809 224 1934 1936
= 1 1807
refl 594
law 1939
subst 1938 594 1 867 1940
subst 98 594 224 1937 1941
intro 1942
= 224 0
imp 1944 776
= 210 227
imp 1946 83
all 1947
imp 1948 83
= 7 227
imp 1950 83
all 1951
imp 1952 83
* 227 1
+ 1954 5
= 1955 224
imp 1956 83
all 1957
imp 1958 83
imp 1959 83
imp 1953 1960
imp 1961 83
imp 1949 1962
imp 1963 83
imp 1945 1964
imp 1965 83
imp 231 1966
imp 675 306
imp 1968 83
imp 1967 1969
imp 1970 83
= 225 226
imp 1972 83
all 1973
imp 1974 83
imp 1975 776
imp 1971 1976
= 163 621
imp 1978 83
all 1979
imp 1980 83
= 227 0
imp 1982 394
= 210 621
imp 1984 83
all 1985
imp 1986 83
= 7 621
imp 1988 83
all 1989
imp 1990 83
* 621 1
+ 1992 5
= 1993 162
imp 1994 83
all 1995
imp 1996 83
imp 1997 83
imp 1991 1998
imp 1999 83
imp 1987 2000
imp 2001 83
imp 1983 2002
imp 2003 83
imp 1981 2004
imp 1272 418
imp 2006 83
imp 2005 2007
imp 2008 83
imp 1182 394
imp 2009 2010
all 2011
spec 430 106 867
spec 2012 17 2013
spec 1977 5 2014
mp 620 2015 867
mp 566 2016 867
mp 569 1943 2017
intro 2018
s 1821
+ 2020 1
+ 121 1214
= 2021 2022
imp 2023 83
all 2024
imp 2025 83
s 970
+ 2027 1
+ 226 5
= 2028 2029
imp 2030 83
all 2031
imp 2032 83
imp 2033 1975
s 2029
+ 2035 1
= 2036 18
imp 2037 83
all 2038
imp 2039 83
imp 2040 1187
all 2041
spec 367 17 867
spec 2042 106 2043
spec 2034 589 2044
+ 121 1896
s 2046
+ 2047 1
= 2048 5
imp 2049 83
all 2050
imp 2051 83
+ 106 589
spec 1840 106 1841
+ 1896 226
= 7 2055
imp 2056 83
all 2057
imp 2058 83
+ 1896 121
s 2060
+ 2061 1
= 2062 5
imp 2063 83
all 2064
imp 2065 83
+ 1214 121
= 1 2067
refl 590
law 2069
subst 2068 590 226 867 2070
= 7 1214
imp 2072 83
all 2073
imp 2074 83
= 1 1816
refl 592
law 2077
subst 2076 592 121 867 2078
subst 2075 121 592 2079 867
subst 2066 226 590 2071 2080
subst 2059 592 1813 1876 2081
subst 2052 590 2053 2054 2082
mp 2026 2045 2083
mp 566 2019 2084
intro 2085
intro 2086
intro 2087
intro 2088
intro 2089
gen 2090
gen 2091
gen 2092
gen 2093
gen 2094
gen 2095
gen 2096
mp 671 1806 2097
intro 2098
= 106 17
= 1224 1214
subst 719 5 0 867 1344
add0 589
law 2103
subst 2101 0 5 2102 2104
subst 98 594 589 2105 1941
intro 2106
= 225 224
imp 2108 83
all 2109
imp 2110 83
= 5 247
imp 532 2112
= 236 224
imp 2114 83
all 2115
imp 2116 83
imp 2117 83
imp 531 2118
imp 2119 83
imp 537 2120
imp 2121 83
imp 2113 2122
imp 2123 83
imp 2111 2124
imp 1261 283
imp 2126 83
imp 2125 2127
imp 2128 83
imp 1944 659
= 1955 227
imp 2131 83
all 2132
imp 2133 83
imp 2134 83
imp 1953 2135
imp 2136 83
imp 1949 2137
imp 2138 83
imp 2130 2139
imp 2140 83
imp 1481 2141
= 654 226
imp 2143 83
all 2144
imp 2145 83
imp 2146 627
imp 2147 83
imp 2142 2148
imp 2149 83
imp 2150 185
spec 469 106 867
spec 2151 5 2152
= 17 187
imp 1944 2154
+ 1954 106
= 2156 6
imp 2157 83
all 2158
imp 2159 83
imp 2160 83
imp 718 2161
imp 2162 83
imp 1949 2163
imp 2164 83
imp 2155 2165
imp 2166 83
imp 1953 2167
imp 1123 270
imp 2169 83
imp 2168 2170
imp 2171 83
refl 106
law 2173
subst 627 106 17 867 2174
subst 2172 17 106 2175 867
mp 2129 2153 2176
mp 330 2107 2177
intro 2178
= 590 592
= 973 950
= 121 106
imp 2181 2182
+ 1 226
= 2184 13
= 226 5
imp 2185 2186
all 2187
spec 46 106 867
spec 2188 17 2189
spec 2183 589 2190
= 2067 1
= 589 1
refl 121
law 2194
subst 1199 121 226 867 2195
subst 2193 121 592 2079 2196
subst 2192 226 592 2197 867
mp 2180 2191 2198
mp 2100 2179 2199
intro 2200
intro 2201
intro 2202
intro 2203
intro 2204
gen 2205
gen 2206
gen 2207
gen 2208
gen 2209
gen 2210
gen 2211
mp 653 2099 2212
intro 2213
= 1224 1816
imp 1971 1968
imp 2009 2006
all 2217
spec 425 106 867
spec 2218 17 2219
spec 2216 5 2220
mp 620 2221 867
mp 616 2222 867
subst 719 5 17 2223 1344
subst 2215 17 5 2224 2078
subst 1808 592 121 867 2225
subst 98 594 121 2226 1941
intro 2227
s 2022
+ 2229 1
= 2230 1821
imp 2231 83
all 2232
imp 2233 83
= 2036 970
imp 2235 83
all 2236
imp 2237 83
imp 2238 675
s 594
+ 2240 1
= 2241 18
imp 2242 83
all 2243
imp 2244 83
imp 2245 1272
all 2246
spec 367 106 867
spec 2247 17 2248
spec 2239 589 2249
+ 226 1896
s 2251
+ 2252 1
= 2253 5
imp 2254 83
all 2255
imp 2256 83
= 7 2060
imp 2258 83
all 2259
imp 2260 83
s 2055
+ 2262 1
= 2263 5
imp 2264 83
all 2265
imp 2266 83
= 7 589
imp 2268 83
all 2269
imp 2270 83
subst 2271 226 590 2071 867
subst 2267 121 592 2079 2272
subst 2261 590 2053 2054 2273
subst 2257 592 1813 1876 2274
mp 2234 2250 2275
mp 616 2228 2276
intro 2277
intro 2278
intro 2279
intro 2280
intro 2281
gen 2282
gen 2283
gen 2284
gen 2285
gen 2286
gen 2287
gen 2288
mp 639 2214 2289
intro 2290
spec 175 5 867
imp 102 1299
imp 364 2293
imp 102 1380
imp 558 2295
all 2296
spec 119 6 867
spec 2297 1 2298
spec 2294 5 2299
mp 180 2300 867
mp 198 2301 867
mp 463 2292 2302
intro 2303
intro 2304
gen 2305
gen 2306
mp 588 2291 2307
intro 2308
+ 1043 1
= 2310 508
imp 2311 83
all 2312
imp 2313 83
= 107 1043
imp 2315 83
all 2316
imp 2317 83
= 122 1045
imp 2319 83
all 2320
imp 2321 83
+ 1045 1
= 2323 5
imp 2324 83
all 2325
imp 2326 83
imp 2327 1266
imp 2322 2328
spec 1403 1914 1404
spec 2329 18 2330
= 17 1914
imp 958 1266
spec 104 17 867
spec 2333 1914 2334
= 1 1043
refl 1914
law 2337
subst 2336 1914 17 1918 2338
mp 2332 2335 2339
mp 2318 2331 2340
+ 508 1
= 2342 508
imp 2343 83
all 2344
imp 2345 83
+ 121 106
= 2323 2347
imp 2348 83
all 2349
imp 2350 83
+ 2347 1
= 2352 5
imp 2353 83
all 2354
imp 2355 83
imp 2356 2327
imp 2351 2357
+ 226 0
+ 2359 1
= 2360 17
imp 2361 83
all 2362
imp 2363 83
= 2360 5
imp 2365 83
all 2366
imp 2367 83
imp 102 2368
imp 2364 2369
all 2370
spec 119 1914 867
spec 2371 18 2372
spec 2358 18 2373
= 2 17
imp 2375 83
all 2376
imp 2377 83
= 107 106
imp 2379 83
all 2380
imp 2381 83
= 122 121
imp 2383 83
all 2384
imp 2385 83
= 2323 970
imp 2387 83
all 2388
imp 2389 83
imp 91 2390
imp 2386 2391
= 677 226
imp 2393 83
all 2394
imp 2395 83
+ 226 17
+ 2397 1
= 2398 2029
imp 2399 83
all 2400
imp 2401 83
imp 102 2402
imp 2396 2403
all 2404
= 1130 106
imp 2406 83
all 2407
imp 2408 83
+ 592 1
= 2410 129
imp 2411 83
all 2412
imp 2413 83
imp 102 2414
imp 2409 2415
all 2416
all 2417
spec 138 17 867
spec 2418 17 2419
spec 2405 0 2420
spec 2392 5 2421
spec 86 17 867
mp 2382 2422 2423
spec 91 5 867
mp 2378 2424 2425
mp 2314 2374 2426
= 18 18
= 508 1
imp 2429 2356
spec 104 18 867
spec 2430 18 2431
refl 18
law 2433
mp 2428 2432 2434
mp 2346 2427 2435
mp 2314 2341 2436
subst 1266 18 1 867 2437
intro 2438
gen 2439
gen 2440
gen 2441
mp 584 2309 2442
intro 2443
imp 566 83
imp 1944 520
= 1955 247
imp 2447 83
all 2448
imp 2449 83
imp 2450 83
imp 1953 2451
imp 2452 83
imp 1949 2453
imp 2454 83
imp 2446 2455
imp 2456 83
imp 718 2457
imp 725 719
imp 2459 83
imp 2458 2460
imp 2461 83
imp 2462 2459
spec 2218 5 2219
spec 2463 1 2464
mp 562 2465 867
= 654 6
imp 2467 83
all 2468
imp 2469 83
imp 1127 2470
spec 169 106 867
spec 2471 17 2472
mp 126 2473 867
subst 1123 162 5 1706 2474
mp 558 2466 2475
subst 98 5 162 867 2476
intro 2477
mp 570 867 867
intro 2479
intro 2480
mp 572 867 2481
intro 2482
dne 2483
mp 126 2484 867
mp 569 2478 2485
intro 2486
spec 1385 106 1386
mp 2445 2488 867
mp 126 2487 2489
mp 520 867 2490
intro 2491
imp 532 520
= 542 247
imp 2494 83
all 2495
imp 2496 83
imp 2497 83
imp 541 2498
imp 2499 83
imp 537 2500
imp 2501 83
imp 2493 2502
imp 2503 83
imp 599 2504
imp 721 83
imp 2505 2506
imp 2507 83
spec 1977 1 2014
imp 1944 188
= 163 227
imp 2511 83
all 2512
imp 2513 83
+ 1954 17
= 2515 6
imp 2516 83
all 2517
imp 2518 83
imp 2519 83
imp 2514 2520
imp 2521 83
imp 1949 2522
imp 2523 83
imp 2510 2524
imp 2525 83
imp 1953 2526
imp 1123 98
imp 2528 83
imp 2527 2529
imp 2530 83
subst 2531 5 17 867 867
mp 2508 2509 2532
mp 566 2533 867
intro 2534
mp 568 867 867
intro 2536
intro 2537
mp 572 867 2538
intro 2539
dne 2540
mp 566 2541 867
mp 567 2535 2542
mp 520 867 2543
intro 2544
mp 2445 2492 2545
intro 2546
dne 2547
intro 2548
intro 2549
gen 2550
gen 2551
gen 2552
gen 2553
mp 579 2444 2554
intro 2555
imp 282 185
= 312 0
imp 2558 83
all 2559
imp 2560 83
imp 2561 83
imp 311 2562
imp 2563 83
imp 288 2564
imp 2565 83
imp 2557 2566
imp 2567 83
imp 2568 185
spec 349 5 867
spec 2569 1 2570
mp 347 2571 867
intro 2572
gen 2573
gen 2574
mp 350 2556 2575
intro 2576
= 162 162
imp 477 2578
+ 488 247
= 2580 247
imp 2581 83
all 2582
imp 2583 83
imp 2584 83
imp 476 2585
imp 2586 83
imp 483 2587
imp 2588 83
imp 2579 2589
imp 2590 83
imp 477 520
= 507 247
imp 2593 83
all 2594
imp 2595 83
imp 2596 83
imp 506 2597
imp 2598 83
imp 483 2599
imp 2600 83
imp 2592 2601
imp 2602 83
= 121 0
imp 2604 2112
= 210 226
imp 2606 83
all 2607
imp 2608 83
* 226 1
+ 2610 17
= 2611 224
imp 2612 83
all 2613
imp 2614 83
imp 2615 83
imp 1192 2616
imp 2617 83
imp 2609 2618
imp 2619 83
imp 2605 2620
imp 2621 83
imp 2604 776
+ 2610 5
= 2624 224
imp 2625 83
all 2626
imp 2627 83
imp 2628 83
imp 262 2629
imp 2630 83
imp 2609 2631
imp 2632 83
imp 2623 2633
imp 2634 83
imp 2635 98
imp 2622 2636
= 226 0
imp 2638 703
= 210 589
imp 2640 83
all 2641
imp 2642 83
* 589 1
+ 2644 17
= 2645 227
imp 2646 83
all 2647
imp 2648 83
imp 2649 83
imp 1182 2650
imp 2651 83
imp 2643 2652
imp 2653 83
imp 2639 2654
imp 2655 83
imp 2638 659
+ 2644 5
= 2658 227
imp 2659 83
all 2660
imp 2661 83
imp 2662 83
imp 2271 2663
imp 2664 83
imp 2643 2665
imp 2666 83
imp 2657 2667
imp 2668 83
imp 2669 98
imp 2656 2670
all 2671
= 5 227
imp 282 2673
= 294 621
imp 2675 83
all 2676
imp 2677 83
imp 2678 83
imp 292 2679
imp 2680 83
imp 288 2681
imp 2682 83
imp 2674 2683
imp 2684 83
imp 282 1489
= 312 621
imp 2687 83
all 2688
imp 2689 83
imp 2690 83
imp 311 2691
imp 2692 83
imp 288 2693
imp 2694 83
imp 2686 2695
imp 2696 83
imp 2697 98
imp 2685 2698
all 2699
all 2700
spec 328 162 867
spec 2701 106 2702
spec 2672 1 2703
spec 2637 162 2704
imp 2604 98
= 2611 5
imp 2707 83
all 2708
imp 2709 83
imp 2710 83
imp 1192 2711
imp 2712 83
imp 2609 2713
imp 2714 83
imp 2706 2715
imp 2716 83
subst 776 162 1883 1928 1741
subst 1913 1883 162 2718 1911
= 107 1038
subst 719 5 51 867 1344
subst 2720 51 5 2721 1926
subst 2429 1908 162 2719 2722
subst 2717 18 162 2723 867
mp 2603 2705 2724
intro 1741
mp 2579 867 2726
mp 476 867 867
* 106 0
+ 2729 162
= 2730 162
spec 2582 0 867
* 121 0
+ 2733 247
= 2734 1
+ 0 1883
spec 3 1883 867
+ 0 162
+ 0 247
= 2739 2
refl 2738
law 2741
subst 2740 162 1883 1928 2742
+ 1 247
= 2734 2744
mul0 106
law 2746
refl 2730
law 2748
subst 2745 2729 0 2747 2749
subst 2735 2738 2736 2743 2750
subst 2735 2736 1883 2737 2751
subst 2735 1883 162 2718 2752
mp 2731 2732 2753
intro 2754
mp 2584 2728 2755
intro 2756
intro 2757
mp 2588 2727 2758
intro 2759
mp 2591 2725 2760
intro 2761
= 51 51
imp 477 2763
s 51
+ 2765 1
= 2766 121
imp 2767 83
all 2768
imp 2769 83
+ 488 51
= 2771 51
imp 2772 83
all 2773
imp 2774 83
imp 2775 83
imp 2770 2776
imp 2777 83
imp 483 2778
imp 2779 83
imp 2764 2780
imp 2781 83
= 17 51
imp 2604 2783
+ 2610 106
= 2785 51
imp 2786 83
all 2787
imp 2788 83
imp 2789 83
imp 252 2790
imp 2791 83
imp 2609 2792
imp 2793 83
imp 2784 2794
imp 2795 83
= 1 51
imp 2604 2797
= 2624 51
imp 2799 83
all 2800
imp 2801 83
imp 2802 83
imp 262 2803
imp 2804 83
imp 2609 2805
imp 2806 83
imp 2798 2807
imp 2808 83
imp 2809 270
imp 2796 2810
imp 2638 478
= 2645 51
imp 2813 83
all 2814
imp 2815 83
imp 2816 83
imp 1182 2817
imp 2818 83
imp 2643 2819
imp 2820 83
imp 2812 2821
imp 2822 83
imp 2638 2797
= 2658 51
imp 2825 83
all 2826
imp 2827 83
imp 2828 83
imp 2271 2829
imp 2830 83
imp 2643 2831
imp 2832 83
imp 2824 2833
imp 2834 83
imp 2835 98
imp 2823 2836
all 2837
imp 282 478
= 294 51
imp 2840 83
all 2841
imp 2842 83
imp 2843 83
imp 292 2844
imp 2845 83
imp 288 2846
imp 2847 83
imp 2839 2848
imp 2849 83
imp 282 2797
= 312 51
imp 2852 83
all 2853
imp 2854 83
imp 2855 83
imp 311 2856
imp 2857 83
imp 288 2858
imp 2859 83
imp 2851 2860
imp 2861 83
imp 2862 98
imp 2850 2863
all 2864
all 2865
spec 328 51 867
spec 2866 106 2867
spec 2838 5 2868
spec 2811 51 2869
mp 500 2870 867
refl 51
law 2872
intro 2873
mp 2764 867 2874
= 2766 471
imp 2876 83
all 2877
imp 2878 83
= 2766 1674
imp 2880 83
all 2881
imp 2882 83
+ 1674 1
= 2884 5
imp 2885 83
all 2886
imp 2887 83
= 2766 5
imp 2889 83
all 2890
imp 2891 83
imp 2888 2892
imp 2883 2893
= 2766 17
imp 2895 83
all 2896
imp 2897 83
imp 102 2892
imp 2898 2899
all 2900
s 162
spec 119 2765 867
spec 2901 2902 2903
spec 2894 106 2904
= 2766 6
imp 2906 83
all 2907
imp 2908 83
imp 214 2909
spec 169 51 867
spec 2910 162 2911
= 2 106
imp 2913 83
all 2914
imp 2915 83
= 210 6
imp 2917 83
all 2918
imp 2919 83
imp 91 2920
spec 169 0 867
spec 2921 17 2922
spec 91 17 867
mp 2916 2923 2924
mp 399 2912 2925
mp 2879 2905 2926
mp 476 2927 867
mp 2770 867 2928
+ 2729 51
= 2930 51
spec 2773 0 867
+ 2733 51
= 2933 1
+ 0 51
spec 3 51 867
= 2933 993
refl 2930
law 2938
subst 2937 2729 0 2747 2939
subst 2934 2935 51 2936 2940
mp 2931 2932 2941
intro 2942
mp 2775 2929 2943
intro 2944
intro 2945
mp 2779 2875 2946
intro 2947
mp 2782 2871 2948
mp 478 2762 2949
intro 2950
intro 2951
intro 2952
gen 2953
gen 2954
gen 2955
gen 2956
mp 527 2577 2957
intro 2958
= 0 6
imp 436 2960
+ 446 0
= 2962 162
imp 2963 83
all 2964
imp 2965 83
imp 2966 83
imp 441 2967
imp 2968 83
imp 441 2969
imp 2970 83
imp 2961 2971
imp 2972 83
imp 393 569
+ 404 17
= 2975 247
imp 2976 83
all 2977
imp 2978 83
imp 2979 83
imp 392 2980
imp 2981 83
imp 399 2982
imp 2983 83
imp 2974 2984
imp 2985 83
imp 393 520
= 405 247
imp 2988 83
all 2989
imp 2990 83
imp 2991 83
imp 403 2992
imp 2993 83
imp 399 2994
imp 2995 83
imp 2987 2996
imp 2997 83
imp 2998 98
imp 2986 2999
imp 532 776
= 542 224
imp 3002 83
all 3003
imp 3004 83
imp 3005 83
imp 541 3006
imp 3007 83
imp 537 3008
imp 3009 83
imp 3001 3010
imp 3011 83
imp 3012 98
imp 2124 3013
all 3014
imp 282 703
= 294 227
imp 3017 83
all 3018
imp 3019 83
imp 3020 83
imp 292 3021
imp 3022 83
imp 288 3023
imp 3024 83
imp 3016 3025
imp 3026 83
imp 282 659
= 312 227
imp 3029 83
all 3030
imp 3031 83
imp 3032 83
imp 311 3033
imp 3034 83
imp 288 3035
imp 3036 83
imp 3028 3037
imp 3038 83
imp 3039 98
imp 3027 3040
all 3041
all 3042
spec 328 6 867
spec 3043 6 3044
spec 3015 1 3045
spec 3000 0 3046
mp 459 867 867
intro 3048
intro 3049
mp 466 867 3050
intro 3051
dne 3052
spec 86 6 867
mp 435 3053 3054
mp 458 3047 3055
refl 6
law 3057
subst 520 6 0 867 3058
intro 3059
mp 2961 867 3060
mp 441 867 867
* 6 51
+ 3063 0
= 3064 6
spec 2964 51 867
* 162 51
+ 3067 0
= 3068 1
= 162 1
= 25 42
spec 15 5 867
spec 3071 51 3072
= 1 1908
= 1908 1
= 1915 187
add0 5
law 3077
refl 1002
law 3079
subst 3076 1001 5 3078 3080
addS 5 0
law 3082
subst 3075 1002 6 3081 3083
refl 996
law 3085
subst 3074 996 6 3084 3086
subst 3070 996 966 3073 3087
subst 520 6 966 3088 3058
+ 966 0
add0 966
law 3091
= 3068 999
= 3067 1
* 966 51
* 1883 51
= 3096 1
* 51 51
* 5 51
+ 3098 3099
* 17 51
+ 3098 3101
= 3102 1
+ 51 3099
+ 51 3101
= 3105 210
spec 53 5 867
refl 3104
law 3108
subst 3106 3099 5 3107 3109
+ 1 3101
= 3102 3111
spec 56 51 867
refl 3100
law 3114
subst 3112 3098 51 3113 3115
subst 3103 3104 966 3110 3116
* 1883 1
+ 55 70
= 3118 3119
* 966 1
+ 55 59
= 3121 3122
all 3123
spec 80 51 867
spec 3124 5 3125
spec 3120 51 3126
subst 3097 3100 966 3117 3127
= 3067 52
refl 3063
law 3130
subst 3129 6 966 3088 3131
subst 3094 3095 966 3128 3132
refl 3064
law 3134
subst 3093 3063 966 3133 3135
subst 3069 3090 966 3092 3136
subst 3069 966 6 3089 3137
mp 3065 3066 3138
intro 3139
mp 2966 3062 3140
intro 3141
intro 3142
mp 2970 3061 3143
intro 3144
mp 2973 3056 3145
intro 3146
gen 3147
gen 3148
mp 470 2959 3149
intro 3150
= 6 6
imp 393 3152
+ 2902 1
= 3154 247
imp 3155 83
all 3156
imp 3157 83
+ 404 162
= 3159 162
imp 3160 83
all 3161
imp 3162 83
imp 3163 83
imp 3158 3164
imp 3165 83
imp 399 3166
imp 3167 83
imp 3153 3168
imp 3169 83
imp 2504 98
imp 611 3171
imp 1944 2112
= 2515 224
imp 3174 83
all 3175
imp 3176 83
imp 3177 83
imp 2514 3178
imp 3179 83
imp 1949 3180
imp 3181 83
imp 3173 3182
imp 3183 83
imp 1966 98
imp 3184 3185
all 3186
spec 3043 162 3044
spec 3187 1 3188
spec 3172 6 3189
mp 417 867 867
intro 3191
intro 3192
mp 421 867 3193
intro 3194
dne 3195
imp 1266 1299
imp 566 3197
spec 2297 17 2298
spec 3198 162 3199
mp 292 3200 867
spec 96 17 867
mp 1295 3201 3202
mp 392 3196 3203
mp 416 3190 3204
intro 3058
mp 3153 867 3206
= 472 6
imp 3208 83
all 3209
imp 3210 83
imp 1299 3211
spec 169 6 867
spec 3212 17 3213
mp 292 3214 867
mp 3158 867 3215
* 162 0
+ 3217 6
= 3218 6
spec 3161 0 867
* 247 0
+ 3221 162
= 3222 1
+ 0 966
spec 3 966 867
+ 0 6
= 2738 2
refl 3226
law 3228
subst 3227 6 966 3088 3229
+ 1 162
= 3222 3231
= 3221 1
* 1883 0
mul0 1883
law 3235
* 1 0
= 3221 3237
refl 3217
law 3239
subst 3238 162 1883 1928 3240
subst 3233 3234 0 3236 3241
refl 3218
law 3243
subst 3232 3217 0 3242 3244
subst 3223 3226 3224 3230 3245
subst 3223 3224 966 3225 3246
subst 3223 966 6 3089 3247
mp 3219 3220 3248
intro 3249
mp 3163 3216 3250
intro 3251
intro 3252
mp 3167 3207 3253
intro 3254
mp 3170 3205 3255
intro 3256
intro 3257
gen 3258
gen 3259
gen 3260
mp 431 3151 3261
intro 3262
mp 421 867 1426
intro 3264
dne 3265
mp 364 3266 867
intro 3267
intro 3268
gen 3269
gen 3270
gen 3271
mp 426 3263 3272
intro 3273
mp 377 867 867
intro 3275
intro 3276
mp 379 867 3277
intro 3278
dne 3279
mp 111 3280 867
intro 3281
intro 3282
gen 3283
gen 3284
gen 3285
mp 388 3274 3286
intro 3287
mp 376 867 867
intro 3289
intro 3290
mp 379 867 3291
intro 3292
dne 3293
mp 375 3294 867
intro 3295
intro 3296
gen 3297
gen 3298
gen 3299
mp 384 3288 3300
intro 3301
+ 1908 1
= 3303 996
imp 3304 83
all 3305
imp 3306 83
= 1849 18
imp 3308 83
all 3309
imp 3310 83
imp 3311 755
all 3312
spec 160 5 867
spec 3313 1 3314
spec 158 51 3315
= 163 996
imp 3317 83
all 3318
imp 3319 83
= 3303 162
imp 3321 83
all 3322
imp 3323 83
+ 1038 1
= 3325 247
imp 3326 83
all 3327
imp 3328 83
= 3325 5
imp 3330 83
all 3331
imp 3332 83
imp 1299 3333
imp 3329 3334
+ 1040 1
= 3336 17
imp 3337 83
all 3338
imp 3339 83
= 3336 5
imp 3341 83
all 3342
imp 3343 83
imp 102 3344
imp 3340 3345
all 3346
spec 119 996 867
spec 3347 6 3348
spec 3335 993 3349
= 996 6
imp 3075 3333
spec 104 996 867
spec 3352 6 3353
subst 3075 966 6 3089 3073
mp 3351 3354 3355
mp 3324 3350 3356
= 7 996
imp 3358 83
all 3359
imp 3360 83
= 248 162
imp 3362 83
all 3363
imp 3364 83
imp 180 1299
imp 3365 3366
spec 2297 187 2298
spec 3367 993 3368
mp 167 3369 867
= 187 993
imp 992 180
spec 104 187 867
spec 3372 993 3373
subst 997 993 210 995 1013
subst 992 210 993 3375 1015
mp 3371 3374 3376
mp 3361 3370 3377
mp 3320 3357 3378
mp 3307 3316 3379
intro 3380
gen 3381
gen 3382
mp 371 3302 3383
intro 3384
+ 247 5
+ 3386 1
= 3387 18
imp 3388 83
all 3389
imp 3390 83
+ 959 1
= 3392 129
imp 3393 83
all 3394
imp 3395 83
imp 3396 616
+ 227 5
+ 3398 1
= 3399 18
imp 3400 83
all 3401
imp 3402 83
imp 3403 1187
all 3404
spec 160 162 867
spec 3405 5 3406
spec 3397 1 3407
= 3387 355
imp 3409 83
all 3410
imp 3411 83
+ 224 17
+ 3413 1
s 127
= 3414 3415
imp 3416 83
all 3417
imp 3418 83
+ 3415 1
= 3420 5
imp 3421 83
all 3422
imp 3423 83
= 3414 5
imp 3425 83
all 3426
imp 3427 83
imp 3424 3428
imp 3419 3429
+ 227 106
+ 3431 1
= 3432 17
imp 3433 83
all 3434
imp 3435 83
= 3432 5
imp 3437 83
all 3438
imp 3439 83
imp 102 3440
imp 3436 3441
all 3442
s 25
spec 119 163 867
spec 3443 3444 3445
spec 3430 8 3446
= 163 3444
= 3386 1
imp 3449 3428
spec 104 163 867
spec 3450 3444 3451
s 107
= 248 3453
spec 11 17 867
spec 3454 1 3455
mp 3448 3452 3456
mp 3412 3447 3457
mp 360 3458 867
mp 3391 3408 3459
intro 3460
gen 3461
gen 3462
gen 3463
mp 368 3385 3464
intro 3465
spec 222 1 867
spec 221 5 3467
mp 585 3468 867
mp 180 867 3469
intro 3470
dne 3471
intro 3472
gen 3473
gen 3474
mp 354 3466 3475
intro 3476
= 0 0
imp 330 3478
+ 70 0
= 3480 0
imp 3481 83
all 3482
imp 3483 83
imp 3484 83
imp 335 3485
imp 3486 83
imp 335 3487
imp 3488 83
imp 3479 3489
imp 3490 83
imp 282 330
= 294 0
imp 3493 83
all 3494
imp 3495 83
imp 3496 83
imp 292 3497
imp 3498 83
imp 288 3499
imp 3500 83
imp 3492 3501
imp 3502 83
imp 2568 98
imp 3503 3504
imp 477 330
= 489 0
imp 3507 83
all 3508
imp 3509 83
imp 3510 83
imp 487 3511
imp 3512 83
imp 483 3513
imp 3514 83
imp 3506 3515
imp 3516 83
imp 477 185
= 507 0
imp 3519 83
all 3520
imp 3521 83
imp 3522 83
imp 506 3523
imp 3524 83
imp 483 3525
imp 3526 83
imp 3518 3527
imp 3528 83
imp 3529 98
imp 3517 3530
all 3531
all 3505
all 3533
spec 328 0 867
spec 3534 5 3535
spec 3532 1 3536
spec 3505 0 3537
mp 347 3538 867
refl 0
law 3540
intro 3541
mp 3479 867 3542
mp 335 867 867
* 5 0
+ 3545 0
= 3546 0
spec 3482 0 867
* 17 0
+ 3549 0
= 3550 1
+ 0 0
add0 0
law 3553
= 3550 999
mul0 5
law 3556
refl 3546
law 3558
subst 3555 3545 0 3557 3559
subst 3551 3552 0 3554 3560
mp 3547 3548 3561
intro 3562
mp 3484 3544 3563
intro 3564
intro 3565
mp 3488 3543 3566
intro 3567
mp 3491 3539 3568
intro 3569
gen 3570
gen 3571
mp 350 3477 3572
intro 3573
imp 282 83
imp 566 296
imp 3576 83
= 489 226
imp 3578 83
all 3579
imp 3580 83
imp 3581 83
imp 487 3582
imp 3583 83
imp 252 3579
imp 3585 83
imp 2100 83
imp 98 3587
+ 263 106
= 3589 226
imp 3590 83
imp 1975 3591
imp 3592 83
* 226 17
+ 3594 121
= 3595 589
imp 3596 83
imp 658 3597
imp 3598 83
* 226 5
+ 3600 1
= 3601 589
imp 3602 83
imp 2271 3603
imp 3604 83
= 121 1
imp 3606 83
imp 37 3607
imp 3608 83
imp 3605 3609
imp 3599 3610
= 622 1214
imp 3612 83
all 3613
imp 3614 83
* 589 106
+ 3616 226
= 3617 1214
imp 3618 83
imp 3615 3619
imp 3620 83
* 589 5
+ 3622 1
= 3623 1214
imp 3624 83
imp 2075 3625
imp 3626 83
imp 269 1483
imp 3628 83
imp 3627 3629
imp 3621 3630
all 3631
= 248 1896
imp 3633 83
all 3634
imp 3635 83
* 1214 121
+ 3637 17
= 3638 1896
imp 3639 83
imp 3636 3640
imp 3641 83
= 7 1896
imp 3643 83
all 3644
imp 3645 83
* 1214 5
+ 3647 1
= 3648 1896
imp 3649 83
imp 3646 3650
imp 3651 83
= 121 5
imp 3653 271
imp 3654 83
imp 3652 3655
imp 3642 3656
all 3657
all 3658
v n9
= 248 3660
imp 3661 83
all 3662
imp 3663 83
* 1896 106
+ 3665 17
= 3666 3660
imp 3667 83
imp 3664 3668
imp 3669 83
= 7 3660
imp 3671 83
all 3672
imp 3673 83
* 1896 5
+ 3675 1
= 3676 3660
imp 3677 83
imp 3674 3678
imp 3679 83
imp 3680 273
imp 3670 3681
all 3682
all 3683
all 3684
v n10
= 254 3686
imp 3687 83
imp 252 3688
imp 3689 83
= 264 3686
imp 3691 83
imp 262 3692
imp 3693 83
imp 3694 273
imp 3690 3695
all 3696
all 3697
all 3698
all 3699
spec 280 226 867
spec 3700 121 3701
spec 3685 5 3702
spec 3659 106 3703
spec 3632 1 3704
spec 3611 17 3705
mp 3593 3706 867
mp 3586 3707 867
mp 2100 867 867
intro 3709
intro 3710
mp 3588 3708 3711
intro 3712
dne 3713
intro 3714
mp 252 867 867
mp 3578 3716 867
intro 3717
mp 3586 3715 3718
mp 2100 867 3719
intro 3720
gen 3721
mp 3580 867 3722
intro 3723
dne 3724
intro 3725
mp 3581 867 867
intro 3727
intro 3728
mp 3583 867 3729
intro 3730
dne 3731
mp 3581 3726 3732
intro 3733
mp 487 867 867
intro 3735
intro 3736
mp 3583 867 3737
intro 3738
dne 3739
mp 487 3734 3740
intro 3741
imp 477 689
imp 483 3584
imp 3744 83
imp 3743 3745
mp 3744 867 867
intro 3747
intro 3748
mp 3746 867 3749
intro 3750
dne 3751
= 0 106
imp 3753 83
= 2 121
imp 3755 83
all 3756
imp 3757 83
= 0 1
imp 3759 83
imp 3760 214
imp 91 3761
spec 204 0 867
spec 3762 106 3763
spec 91 106 867
mp 3758 3764 3765
subst 185 0 106 867 3541
mp 477 867 3767
intro 3768
mp 3754 3766 3769
mp 483 3752 3770
mp 3584 3742 3771
intro 3772
mp 566 867 867
mp 295 3774 867
intro 3775
mp 3577 3773 3776
mp 37 867 3777
intro 3778
gen 3779
mp 297 867 3780
intro 3781
dne 3782
intro 3783
mp 298 867 867
intro 3785
intro 3786
mp 300 867 3787
intro 3788
dne 3789
mp 298 3784 3790
intro 3791
mp 292 867 867
intro 3793
intro 3794
mp 300 867 3795
intro 3796
dne 3797
mp 292 3792 3798
intro 3799
mp 302 867 867
intro 3801
intro 3802
mp 304 867 3803
intro 3804
dne 3805
= 0 17
imp 3807 83
spec 3762 17 3763
mp 2916 3809 2924
subst 185 0 17 867 3541
mp 282 867 3811
intro 3812
mp 3808 3810 3813
mp 288 3806 3814
mp 301 3800 3815
mp 98 867 3816
intro 3817
mp 307 867 867
intro 3819
intro 3820
mp 322 867 3821
intro 3822
dne 3823
mp 282 3824 867
refl 1
law 3826
subst 418 1 106 3825 3827
mp 284 867 867
intro 3829
intro 3830
mp 304 867 3831
intro 3832
dne 3833
mp 282 3834 867
subst 270 106 1 3828 3835
mp 98 867 3836
intro 3837
mp 3575 3818 3838
intro 3839
dne 3840
intro 3841
intro 3842
gen 3843
gen 3844
gen 3845
gen 3846
mp 329 3574 3847
intro 3848
= 226 187
imp 3850 83
all 3851
spec 215 121 867
imp 1380 214
imp 537 3854
imp 102 214
imp 335 3856
all 3857
spec 119 51 867
spec 3858 162 3859
spec 3855 121 3860
mp 399 3861 2925
intro 3716
intro 3863
mp 257 867 3864
intro 3865
dne 3866
mp 252 3862 3867
mp 2609 3853 3868
imp 269 83
imp 1523 3870
imp 3871 83
* 187 121
+ 3873 106
= 3874 589
imp 3875 83
imp 1544 3876
imp 3877 83
* 187 17
+ 3879 5
= 3880 589
imp 3881 83
imp 167 3882
imp 3883 83
= 8 589
imp 3885 83
all 3886
imp 3887 83
imp 3888 1482
imp 1138 3889
spec 208 121 867
spec 3890 17 3891
* 6 106
+ 3893 17
= 3894 1214
+ 58 121
= 3896 1214
imp 3897 1384
imp 3895 3898
imp 3365 3899
= 225 247
imp 3901 83
all 3902
imp 3903 83
* 162 5
+ 3905 106
= 3906 1896
+ 446 226
= 3908 1896
imp 3909 198
imp 3907 3910
imp 3904 3911
all 3912
= 654 224
imp 3914 83
all 3915
imp 3916 83
* 247 5
+ 3918 121
= 3919 3660
= 2975 3660
imp 3921 198
imp 3920 3922
imp 3917 3923
all 3924
all 3925
= 233 3686
= 236 3686
imp 3928 198
imp 3927 3929
imp 231 3930
all 3931
all 3932
all 3933
v n11
= 233 3935
= 236 3935
imp 3937 198
imp 3936 3938
imp 231 3939
all 3940
all 3941
all 3942
all 3943
spec 245 589 867
spec 3944 1 3945
spec 3934 5 3946
spec 3926 106 3947
spec 3913 17 3948
spec 3900 121 3949
mp 167 3950 867
mp 3881 3951 867
mp 3875 3952 867
mp 681 3892 3953
= 654 162
imp 3955 83
all 3956
imp 3957 83
* 6 226
+ 3959 121
= 3960 1214
+ 58 17
= 3962 1214
imp 3963 3888
imp 3961 3964
imp 3958 3965
= 622 247
imp 3967 83
all 3968
imp 3969 83
+ 3905 226
= 3971 1896
+ 446 106
= 3973 1896
imp 3974 198
imp 3972 3975
imp 3970 3976
all 3977
= 1611 224
imp 3979 83
all 3980
imp 3981 83
+ 3918 589
= 3983 3660
imp 3984 3922
imp 3982 3985
all 3986
all 3987
spec 3934 106 3946
spec 3988 5 3989
spec 3978 121 3990
spec 3966 17 3991
mp 1544 3992 867
mp 3875 3993 867
mp 3881 3994 867
mp 1536 3954 3995
mp 1523 867 3996
+ 3873 5
= 3874 3998
= 973 42
imp 4000 1523
spec 2188 5 2189
spec 4001 3873 4002
= 3960 1
= 1214 1
= 3894 3962
subst 1199 121 17 3996 2195
refl 3880
law 4008
subst 4006 17 121 4007 4009
= 1 3894
subst 4011 3880 589 867 4009
subst 4005 3880 3998 4010 4012
subst 4004 589 3998 4013 867
mp 3999 4003 4014
mp 269 3997 4015
intro 4016
intro 4017
mp 3881 867 867
intro 4019
intro 4020
mp 3883 867 4021
intro 4022
dne 4023
mp 3881 4018 4024
intro 4025
mp 167 867 867
intro 4027
intro 4028
mp 3883 867 4029
intro 4030
dne 4031
mp 167 4026 4032
intro 4033
* 1 106
+ 4035 17
= 4036 1214
imp 4037 83
imp 1299 4038
imp 4039 83
subst 4040 226 187 867 867
mp 3884 4034 4041
intro 4042
mp 3875 867 867
intro 4044
intro 4045
mp 3877 867 4046
intro 4047
dne 4048
mp 3875 4043 4049
intro 4050
mp 1544 867 867
intro 4052
intro 4053
mp 3877 867 4054
intro 4055
dne 4056
mp 1544 4051 4057
intro 4058
* 1 226
+ 4060 121
= 4061 1214
imp 4062 83
imp 1123 4063
imp 4064 83
subst 4065 226 187 867 867
mp 3878 4059 4066
mp 3872 867 4067
intro 4068
gen 4069
mp 3852 3869 4070
intro 4071
dne 4072
intro 4073
intro 4074
gen 4075
gen 4076
gen 4077
gen 4078
gen 4079
gen 4080
mp 281 3849 4081
intro 4082
* 227 17
+ 4084 121
s 4085
+ 4086 1
= 4087 4085
imp 4088 83
all 4089
imp 4090 83
spec 175 233 867
* 227 5
+ 4093 106
+ 4094 1
= 4095 4085
imp 4096 83
all 4097
imp 4098 83
= 4087 4094
imp 4100 83
all 4101
imp 4102 83
* 621 106
+ 4104 226
s 4105
+ 4106 1
* 621 17
+ 4108 121
= 4107 4109
imp 4110 83
all 4111
imp 4112 83
+ 4109 1
= 4114 5
imp 4115 83
all 4116
imp 4117 83
= 4107 5
imp 4119 83
all 4120
imp 4121 83
imp 4118 4122
imp 4113 4123
* 1610 121
+ 4125 589
s 4126
+ 4127 1
= 4128 17
imp 4129 83
all 4130
imp 4131 83
= 4128 5
imp 4133 83
all 4134
imp 4135 83
imp 102 4136
imp 4132 4137
all 4138
s 233
spec 119 4140 867
spec 4139 236 4141
spec 4124 233 4142
+ 4084 227
+ 4144 1
= 4145 4094
imp 4146 83
all 4147
imp 4148 83
= 4087 4144
imp 4150 83
all 4151
imp 4152 83
+ 4104 621
= 4107 4154
imp 4155 83
all 4156
imp 4157 83
+ 4154 1
= 4159 5
imp 4160 83
all 4161
imp 4162 83
imp 4163 4122
imp 4158 4164
+ 232 224
spec 4139 4166 4141
spec 4165 236 4167
+ 4084 224
+ 4169 1
= 4170 4144
imp 4171 83
all 4172
imp 4173 83
= 4087 4169
imp 4175 83
all 4176
imp 4177 83
+ 4104 227
= 4107 4179
imp 4180 83
all 4181
imp 4182 83
+ 4179 1
= 4184 5
imp 4185 83
all 4186
imp 4187 83
imp 4188 4122
imp 4183 4189
+ 232 247
spec 4139 4191 4141
spec 4190 4166 4192
= 4140 4191
= 4086 1
imp 4195 4122
spec 104 4140 867
spec 4196 4191 4197
= 1 4169
addS 232 106
law 4200
refl 4191
law 4202
subst 4199 4191 4140 4201 4203
mp 4194 4198 4204
mp 4178 4193 4205
+ 4084 1
= 4207 4084
imp 4208 83
all 4209
imp 4210 83
+ 4104 1
= 4212 4104
imp 4213 83
all 4214
imp 4215 83
+ 4104 5
= 4184 4217
imp 4218 83
all 4219
imp 4220 83
imp 1123 4221
imp 4216 4222
+ 4125 1
= 4224 4125
imp 4225 83
all 4226
imp 4227 83
+ 4125 17
+ 4229 1
+ 4125 5
= 4230 4231
imp 4232 83
all 4233
imp 4234 83
imp 102 4235
imp 4228 4236
all 4237
s 1896
* 4239 226
+ 4240 1
= 4241 106
imp 4242 83
all 4243
imp 4244 83
+ 4240 17
+ 4246 1
= 4247 129
imp 4248 83
all 4249
imp 4250 83
imp 102 4251
imp 4245 4252
all 4253
all 4254
spec 138 232 867
spec 4255 232 4256
spec 4238 247 4257
spec 4223 224 4258
spec 86 232 867
mp 4211 4259 4260
mp 231 4261 867
mp 4174 4206 4262
mp 4153 4168 4263
+ 4093 1
= 4265 4094
imp 4266 83
all 4267
imp 4268 83
= 4145 4093
imp 4270 83
all 4271
imp 4272 83
= 4159 4108
imp 4274 83
all 4275
imp 4276 83
+ 4108 1
= 4278 5
imp 4279 83
all 4280
imp 4281 83
imp 4282 4163
imp 4277 4283
+ 4125 1610
+ 4285 1
= 4286 17
imp 4287 83
all 4288
imp 4289 83
= 4286 5
imp 4291 83
all 4292
imp 4293 83
imp 102 4294
imp 4290 4295
all 4296
spec 119 4166 867
spec 4297 235 4298
spec 4284 236 4299
* 227 162
+ 4301 1
= 4302 4093
imp 4303 83
all 4304
imp 4305 83
= 4145 4301
imp 4307 83
all 4308
imp 4309 83
* 621 247
= 4159 4311
imp 4312 83
all 4313
imp 4314 83
+ 4311 1
= 4316 5
imp 4317 83
all 4318
imp 4319 83
imp 4320 4163
imp 4315 4321
* 224 6
spec 4297 4323 4298
spec 4322 235 4324
= 4166 4323
= 4144 1
imp 4327 4163
spec 104 4166 867
spec 4328 4323 4329
= 1 4301
mulS 224 5
law 4332
refl 4323
law 4334
subst 4331 4323 4166 4333 4335
mp 4326 4330 4336
mp 4310 4325 4337
= 622 621
imp 4339 83
all 4340
imp 4341 83
* 621 5
= 4316 4343
imp 4344 83
all 4345
imp 4346 83
imp 1299 4347
imp 4342 4348
= 1611 1610
imp 4350 83
all 4351
imp 4352 83
* 1610 17
+ 4354 1
* 1610 5
= 4355 4356
imp 4357 83
all 4358
imp 4359 83
imp 102 4360
imp 4353 4361
all 4362
+ 4239 1
= 4364 106
imp 4365 83
all 4366
imp 4367 83
* 4239 17
+ 4369 1
= 4370 142
imp 4371 83
all 4372
imp 4373 83
imp 102 4374
imp 4368 4375
all 4376
all 4377
spec 151 224 867
spec 4378 224 4379
spec 4363 6 4380
spec 4349 1 4381
mp 1481 4382 1487
mp 180 4383 867
mp 4306 4338 4384
mp 4273 4300 4385
= 236 236
spec 4267 17 867
refl 236
law 4389
mp 4387 4388 4390
intro 4391
mp 4269 4386 4392
mp 4149 4264 4393
mp 4103 4143 4394
= 236 233
= 4094 1
imp 4397 4118
spec 104 236 867
spec 4398 233 4399
= 1 4085
refl 233
law 4402
subst 4401 233 226 867 4403
subst 4397 226 233 4404 867
mp 4396 4400 4405
mp 4099 4395 4406
mp 4091 4092 4407
intro 4408
mp 180 4409 3469
intro 4410
dne 4411
intro 4412
intro 4413
intro 4414
gen 4415
gen 4416
gen 4417
gen 4418
gen 4419
gen 4420
mp 246 4083 4421
intro 4422
imp 418 83
spec 204 1 867
spec 203 5 4425
imp 115 83
imp 4427 1371
spec 200 5 867
spec 4428 1 4429
mp 194 4430 867
mp 198 4426 4431
imp 270 115
spec 104 5 867
spec 4433 1 4434
subst 418 1 5 867 3827
mp 98 4435 4436
mp 102 867 4437
intro 4438
mp 4424 4432 4439
intro 4440
gen 4441
gen 4442
mp 223 4423 4443
intro 4444
spec 192 1 867
imp 214 3760
spec 183 0 867
spec 4447 1 4448
mp 214 4449 867
subst 418 1 0 867 3827
mp 3759 4450 4451
intro 4452
mp 186 4446 4453
intro 4454
gen 4455
mp 216 4445 4456
intro 4457
imp 271 1299
imp 115 4459
spec 204 5 867
spec 4460 1 4461
mp 102 4462 867
mp 181 4463 867
mp 180 2300 4464
mp 198 4465 867
mp 463 2292 4466
intro 4467
dne 4468
intro 4469
intro 4470
gen 4471
gen 4472
mp 209 4458 4473
intro 4474
mp 186 4446 867
spec 614 1 867
= 1 127
refl 129
law 4479
subst 4478 129 17 867 4480
subst 306 17 129 4481 1461
= 959 122
subst 719 5 187 867 1344
subst 4483 187 5 4484 1064
subst 960 129 17 4482 4485
mp 361 4477 4486
intro 4487
mp 616 867 4488
intro 4489
gen 4490
mp 190 4476 4491
intro 4492
dne 4493
mp 364 867 4494
intro 4495
= 106 107
subst 4497 0 1 4451 2339
subst 958 25 5 867 4498
mp 37 867 4499
intro 4500
dne 4501
mp 364 867 4502
intro 4503
mp 186 4496 4504
intro 4505
dne 4506
mp 364 867 4507
intro 4508
gen 4509
mp 101 867 4510
intro 4511
dne 4512
intro 4513
intro 4514
gen 4515
gen 4516
mp 205 4475 4517
intro 4518
= 8 162
imp 4520 83
all 4521
imp 4522 83
imp 351 4523
all 4524
imp 200 4525
all 4526
imp 91 83
= 8 0
imp 4529 83
all 4530
imp 4531 83
imp 4528 4532
all 4533
ind 200
spec 91 1 867
mp 91 867 4536
intro 4537
dne 4538
intro 4539
gen 4540
mp 4534 4535 4541
= 25 247
imp 4543 83
all 4544
imp 4545 83
= 8 224
imp 4547 83
all 4548
imp 4549 83
spec 169 1 867
spec 168 17 4551
imp 1266 83
imp 4553 1384
spec 4554 1 867
imp 1266 1544
spec 169 17 867
spec 4556 1 4557
mp 115 4558 867
subst 1380 187 5 4484 4559
mp 364 867 4560
intro 4561
mp 4427 4555 4562
mp 1371 4552 4563
subst 4550 187 5 4484 4564
mp 4546 867 4565
intro 4566
gen 4567
mp 190 4476 4568
intro 4569
dne 4570
mp 4523 867 4571
intro 4572
= 8 247
imp 4574 83
all 4575
imp 4576 83
spec 91 6 867
subst 4577 0 1 4451 4578
mp 4523 867 4579
intro 4580
mp 186 4573 4581
intro 4582
dne 4583
intro 4584
gen 4585
intro 4586
gen 4587
mp 4527 4542 4588
mp 201 4519 4589
intro 4590
= 187 0
imp 4592 83
= 6 187
imp 4594 83
all 4595
imp 4596 83
imp 4593 4597
imp 192 4598
all 4599
imp 3478 83
= 0 187
imp 4602 83
all 4603
imp 4604 83
imp 4601 4605
ind 192
mp 3478 867 3541
intro 4608
dne 4609
intro 4610
mp 4606 4607 4611
= 187 187
spec 4595 1 867
refl 187
law 4615
mp 4613 4614 4616
intro 4617
intro 4618
intro 4619
gen 4620
mp 4600 4612 4621
mp 193 4591 4622
intro 4623
spec 104 1 867
spec 103 5 4625
subst 719 5 1 867 1344
mp 418 4626 4627
mp 198 2301 4628
mp 463 2292 4629
intro 4630
intro 4631
gen 4632
gen 4633
mp 184 4624 4634
intro 4635
nz 1
law 4637
+ 5 187
= 4639 1001
= 946 999
imp 4641 436
= 3231 13
= 162 5
imp 4643 4644
all 4645
spec 46 187 867
spec 4646 0 4647
spec 4642 5 4648
+ 17 6
= 4650 1
+ 162 5
= 4652 1
= 1 1914
refl 1001
law 4655
subst 4654 1001 5 3078 4656
subst 4653 5 1001 4657 867
+ 51 13
= 1 4652
+ 1883 5
= 4661 1
+ 51 18
= 4663 210
spec 3071 1 3072
refl 1029
law 4666
subst 4664 8 13 4665 4667
+ 1883 1
+ 51 25
= 4669 4670
spec 1031 5 1032
spec 4671 1 4672
subst 4662 1029 4659 4668 4673
= 4652 13
refl 7
law 4676
subst 4675 6 966 3088 4677
subst 4653 1028 4659 4674 4678
subst 4660 7 4659 4679 4677
+ 5 210
+ 17 966
= 4682 1
+ 17 210
= 4684 4670
+ 106 8
+ 5 107
= 4686 4687
all 4688
spec 34 5 867
spec 4689 51 4690
spec 4685 1 4691
subst 4683 1029 4659 4668 4692
= 4650 25
refl 4639
law 4695
subst 4694 187 210 1015 4696
subst 4651 4681 4659 4693 4697
subst 4651 4659 7 4680 4698
subst 4651 7 1001 4658 4699
mp 4640 4649 4700
mp 4592 4638 4701
mp 83 867 4702
intro 4703
gen 4704
mp 173 867 4705
intro 4706
dne 4707
intro 4708
gen 4709
mp 176 4636 4710
intro 4711
spec 3363 1 867
= 3386 187
= 1 129
refl 25
law 4716
subst 4715 25 5 867 4717
subst 719 5 25 4718 1344
+ 51 42
= 1 355
= 355 1
+ 42 51
+ 5 106
+ 4724 51
= 4725 1
+ 1 1883
= 4681 1029
spec 34 1 867
spec 33 51 4729
spec 4728 17 4730
+ 1 1908
+ 5 1038
= 4733 8
refl 4732
law 4735
subst 4734 1908 1883 1911 4736
+ 4724 1
= 4738 4687
spec 23 1 867
spec 22 17 4740
spec 4739 51 4741
subst 4726 4732 4727 4737 4742
subst 4726 4727 4720 4731 4743
s 42
= 1 4725
+ 42 0
s 4747
+ 4724 0
s 4749
= 4750 187
add0 42
law 4752
refl 4748
law 4754
subst 4751 4747 42 4753 4755
addS 42 0
law 4757
subst 4726 4748 4745 4756 4758
refl 4723
law 4760
subst 4746 4723 4745 4759 4761
= 355 187
spec 1909 1 1910
refl 3444
law 4765
subst 4763 25 42 4764 4766
subst 4722 4745 4723 4762 4767
subst 4722 4723 4720 4744 4768
subst 4721 3444 4720 4769 4766
+ 1021 5
= 4771 1
+ 51 129
= 4773 210
refl 4670
law 4775
subst 4774 25 42 4764 4776
= 1022 969
spec 1031 17 1032
spec 4778 1 4779
subst 4772 4670 4720 4777 4780
= 3386 13
refl 163
law 4783
subst 4782 162 1883 1928 4784
subst 3449 4669 4720 4781 4785
subst 3449 4720 3444 4770 4786
subst 4714 25 5 4719 4787
mp 164 4713 4788
intro 4789
mp 3365 867 4790
intro 4791
gen 4792
mp 101 867 4793
intro 4794
dne 4795
intro 4796
gen 4797
gen 4798
mp 170 4712 4799
intro 4800
spec 124 1 867
+ 107 5
= 4803 18
= 1849 107
= 970 106
imp 4805 4806
= 2398 8
= 2397 5
imp 4808 4809
all 4810
spec 40 107 867
spec 4811 17 4812
spec 4807 5 4813
+ 970 17
= 4815 1
+ 1 4724
+ 127 5
= 1 4818
= 4818 1
+ 17 121
+ 4821 5
= 4822 1
+ 5 950
spec 4689 1 4690
spec 32 106 4825
+ 17 970
= 4827 25
refl 4687
law 4829
subst 4828 107 950 976 4830
+ 4821 1
+ 17 122
= 4832 4833
= 153 4686
all 4835
spec 23 5 867
spec 4836 106 4837
spec 4834 1 4838
subst 4823 4687 4824 4831 4839
subst 4823 4824 4817 4826 4840
= 4818 13
spec 974 5 975
refl 153
law 4844
subst 4842 129 4724 4843 4845
subst 4820 4738 4817 4841 4846
subst 4819 153 4817 4847 4845
+ 950 5
+ 5 121
+ 4850 17
= 4851 1
+ 1 129
+ 5 127
= 4854 8
refl 4853
law 4856
subst 4855 129 4724 4843 4857
+ 4850 1
= 4859 1828
spec 22 106 4740
spec 4860 5 4861
subst 4852 4853 4817 4858 4862
= 4815 42
refl 4803
law 4865
subst 4864 107 950 976 4866
subst 4816 4849 4817 4863 4867
subst 4816 4817 153 4848 4868
subst 4816 153 18 867 4869
mp 4804 4814 4870
mp 108 4802 4871
intro 4872
mp 126 867 4873
intro 4874
gen 4875
mp 156 867 4876
intro 4877
dne 4878
intro 4879
gen 4880
gen 4881
gen 4882
mp 161 4801 4883
intro 4884
* 226 106
+ 4886 1
= 4887 140
imp 4888 83
all 4889
imp 4890 83
* 589 121
+ 4892 1
= 4893 4886
imp 4894 83
all 4895
imp 4896 83
* 5 106
+ 4898 488
+ 4886 4899
= 4900 140
spec 4895 4899 867
* 17 121
+ 4903 64
+ 4892 4904
= 4905 4035
= 1 592
refl 2029
law 4908
subst 4907 2029 121 867 4909
subst 1199 121 2029 4910 2195
* 592 5
+ 4903 4912
+ 4892 4913
* 592 1
= 4914 4915
= 1 970
refl 107
law 4918
subst 4917 107 17 867 4919
subst 306 17 107 4920 1461
= 4914 1
* 106 226
+ 4898 4923
+ 4060 4924
+ 64 4925
* 2029 107
* 592 970
= 1 4928
= 4928 1
+ 5 226
* 4931 950
* 1813 4850
= 4933 1
+ 64 4898
+ 4060 4923
+ 4935 4936
* 5 17
+ 4938 4903
* 5 589
* 121 589
+ 4940 4941
+ 4939 4942
= 4943 1
+ 4898 4936
+ 64 4945
+ 4903 4942
+ 4938 4947
+ 4938 1
= 4948 4949
+ 4940 1
+ 4903 4951
+ 4903 1
+ 4940 4953
= 4952 4954
+ 4923 8
+ 4923 1
+ 5 4957
= 4956 4958
all 4959
spec 34 4898 867
spec 4960 4060 4961
spec 4955 4923 4962
refl 4946
law 4964
subst 4950 4945 4925 4963 4965
+ 4939 1
+ 4938 4953
= 4967 4968
* 17 106
+ 4970 5
+ 4971 1
+ 4970 8
= 4972 4973
all 4974
spec 23 64 867
spec 4975 4898 4976
spec 4969 4936 4977
subst 4944 4946 4926 4966 4978
* 5 950
* 226 950
+ 4980 4981
* 17 4850
* 589 4850
+ 4983 4984
= 4985 1
+ 4935 4981
+ 4939 4984
= 4988 4967
= 4984 1
+ 2610 4886
+ 3622 4892
= 4992 1
+ 4060 4886
+ 4940 4892
= 4995 4951
* 1 589
= 2644 4997
spec 66 226 867
spec 4998 106 4999
refl 4994
law 5001
subst 4996 4886 4923 5000 5002
+ 1 4892
= 4992 5004
spec 4998 1 4999
refl 4991
law 5007
subst 5005 2610 4060 5006 5008
subst 4993 4994 4936 5003 5009
* 589 8
+ 3622 2644
= 5011 5012
* 1214 8
* 1214 1
+ 3647 5015
= 5014 5016
all 5017
spec 74 226 867
spec 5018 1 5019
spec 5013 106 5020
subst 4990 4991 4936 5010 5021
refl 4987
law 5023
subst 4989 4981 4936 5022 5024
+ 1 4984
= 4985 5026
= 4983 1
+ 59 4898
+ 69 4903
+ 1 4903
= 5030 5031
* 1 17
= 70 5033
spec 66 5 867
spec 5034 1 5035
refl 5029
law 5037
subst 5032 59 64 5036 5038
* 106 8
+ 142 293
= 5040 5041
all 5042
spec 74 5 867
spec 5043 1 5044
spec 72 106 5045
subst 5028 5029 4935 5039 5046
refl 4982
law 5048
subst 5027 4980 4935 5047 5049
subst 4986 4987 4937 5025 5050
* 1813 1
+ 70 2644
= 5052 5053
* 129 1
+ 293 59
= 5055 5056
all 5057
spec 80 5 867
spec 5058 226 5059
spec 5054 950 5060
subst 4934 4982 4937 5051 5061
subst 4934 4937 4926 4979 5062
* 4931 107
* 1813 970
= 5065 5052
refl 5064
law 5067
subst 5066 107 950 976 5068
* 1 970
= 4928 5070
+ 1 589
= 1130 5072
spec 15 226 867
spec 5073 5 5074
refl 4927
law 5076
subst 5071 2029 4931 5075 5077
subst 4930 5064 4932 5069 5078
subst 4930 4932 4926 5063 5079
subst 4929 4927 4926 5080 5077
+ 4060 4898
+ 64 5082
+ 4923 5083
+ 4940 4903
+ 4938 5085
+ 4941 5086
= 5087 1
+ 4923 5082
+ 64 5089
+ 4941 5085
+ 4938 5091
= 5092 4949
= 5091 1
+ 4923 4898
+ 4060 5095
+ 4941 4903
+ 4940 5097
= 5098 4951
+ 4941 1
+ 1 4941
= 5100 5101
spec 15 4923 867
spec 5102 4898 5103
refl 5096
law 5105
subst 5099 5095 4924 5104 5106
+ 4941 4951
+ 4940 5100
= 5108 5109
* 226 1214
+ 5111 8
+ 5111 1
+ 5 5113
= 5112 5114
all 5115
spec 34 4923 867
spec 5116 4060 5117
spec 5110 4898 5118
subst 5094 5096 4925 5107 5119
refl 5090
law 5121
subst 5093 5089 4925 5120 5122
+ 4941 4949
+ 4938 5100
= 5124 5125
spec 5116 64 5117
spec 5126 5082 5127
subst 5088 5090 4926 5123 5128
* 2029 1
+ 4898 5130
+ 4923 5131
+ 4941 4913
= 5133 5100
= 4913 1
+ 64 4060
+ 4898 5136
+ 4938 4940
+ 4903 5138
= 5139 1
+ 4898 4060
+ 64 5141
+ 4903 4940
+ 4938 5143
= 5144 4949
= 4953 5031
spec 15 4898 867
spec 5146 4060 5147
refl 5142
law 5149
subst 5145 5141 5082 5148 5150
+ 4903 4949
= 5152 4968
spec 4960 64 4961
spec 5153 4060 5154
subst 5140 5142 5083 5151 5155
= 4913 4953
= 4912 1
* 4931 1
* 1813 5
= 5160 1
+ 59 2610
+ 69 3622
= 5163 1
+ 64 2610
+ 4938 3622
= 5166 4949
refl 5165
law 5168
subst 5167 2610 4060 5006 5169
+ 1 3622
= 5163 5171
refl 5162
law 5173
subst 5172 59 64 5036 5174
subst 5164 5165 5136 5170 5175
spec 5054 1 5060
subst 5161 5162 5136 5176 5177
= 4912 64
refl 5130
law 5180
subst 5179 2029 4931 5075 5181
subst 5158 5159 5136 5178 5182
refl 5131
law 5184
subst 5157 5130 5136 5183 5185
subst 5135 5137 5083 5156 5186
refl 5132
law 5188
subst 5134 5131 5083 5187 5189
+ 1 4913
= 4914 5191
+ 4886 5131
refl 5193
law 5194
subst 5192 4886 4923 5000 5195
subst 4922 5132 5084 5190 5196
subst 4922 5084 4926 5129 5197
subst 4922 4926 4927 5081 5198
subst 4916 107 17 4921 5199
subst 4906 2029 121 4911 5200
mp 4901 4902 5201
intro 5202
mp 4897 867 5203
intro 5204
gen 5205
mp 110 867 5206
intro 5207
dne 5208
mp 4891 867 5209
intro 5210
gen 5211
mp 125 867 5212
intro 5213
dne 5214
intro 5215
intro 5216
gen 5217
gen 5218
gen 5219
gen 5220
mp 152 4885 5221
intro 5222
+ 226 106
+ 5224 1
= 5225 127
imp 5226 83
all 5227
imp 5228 83
+ 589 121
+ 5230 1
= 5231 5224
imp 5232 83
all 5233
imp 5234 83
+ 5224 8
= 5236 127
spec 5233 8 867
+ 5230 18
= 5239 950
= 5239 2410
= 5239 1
+ 106 226
+ 5 5243
+ 1 5244
+ 2029 107
+ 592 970
= 1 5247
= 5247 1
+ 4931 950
+ 1813 4850
= 5251 1
+ 1 5243
+ 5 5253
spec 32 5243 4825
+ 226 950
+ 5 5256
+ 589 4850
+ 17 5258
= 5259 25
= 5258 1
+ 1 5224
+ 5 5230
= 5263 8
spec 5073 106 5074
refl 5262
law 5266
subst 5264 5224 5243 5265 5267
+ 589 8
+ 5 1130
= 5269 5270
+ 1214 8
+ 5 1224
= 5272 5273
all 5274
spec 34 226 867
spec 5275 1 5276
spec 5271 106 5277
subst 5261 5262 5253 5268 5278
refl 5257
law 5280
subst 5260 5256 5253 5279 5281
+ 1813 1
+ 17 1130
= 5283 5284
spec 4836 226 4837
spec 5285 950 5286
subst 5252 5257 5254 5282 5287
subst 5252 5254 5245 5255 5288
+ 4931 107
+ 1813 970
= 5291 5283
refl 5290
law 5293
subst 5292 107 950 976 5294
+ 1 970
= 5247 5296
refl 5246
law 5298
subst 5297 2029 4931 5075 5299
subst 5249 5290 5250 5295 5300
subst 5249 5250 5245 5289 5301
subst 5248 5246 5245 5302 5299
+ 5243 13
+ 121 589
+ 5 17
+ 5305 5306
= 5307 1
+ 1 4931
+ 106 5309
+ 5 1813
+ 121 5311
= 5312 1
+ 106 4931
+ 1 5314
+ 121 1813
+ 5 5316
= 5317 8
+ 121 25
= 5319 4833
spec 986 5 987
spec 5320 226 5321
refl 5315
law 5323
subst 5318 5314 5244 5322 5324
spec 986 1 987
spec 1829 4931 5326
subst 5313 5315 5245 5325 5327
+ 226 13
+ 106 5329
+ 589 5306
+ 121 5331
= 5332 122
= 5331 1
+ 1 2029
+ 5 592
= 5336 8
refl 5335
law 5338
subst 5337 2029 4931 5075 5339
spec 5271 5 5277
subst 5334 5335 5309 5340 5341
refl 5330
law 5343
subst 5333 5329 5309 5342 5344
+ 5305 1
+ 121 1130
= 5346 5347
+ 2029 1
= 5349 983
all 5350
spec 23 106 867
spec 5351 226 5352
spec 5348 13 5353
subst 5308 5330 5310 5345 5354
subst 5308 5310 5245 5328 5355
+ 5243 8
+ 5305 18
= 5358 5346
refl 5357
law 5360
subst 5359 8 13 4665 5361
+ 1 18
= 5239 5363
refl 5236
law 5365
subst 5364 5224 5243 5265 5366
subst 5242 5357 5304 5362 5367
subst 5242 5304 5245 5356 5368
subst 5242 5245 5246 5303 5369
subst 5241 107 17 4921 5370
subst 5240 2029 121 4911 5371
mp 5237 5238 5372
intro 5373
mp 5235 867 5374
intro 5375
gen 5376
mp 110 867 5377
intro 5378
dne 5379
mp 5229 867 5380
intro 5381
gen 5382
mp 125 867 5383
intro 5384
dne 5385
intro 5386
intro 5387
gen 5388
gen 5389
gen 5390
gen 5391
mp 139 5223 5392
intro 5393
= 1827 17
spec 679 8 867
+ 226 18
= 5397 1
= 5397 13
= 1 2397
refl 970
law 5401
subst 5400 970 106 867 5402
subst 627 106 970 5403 2174
+ 1 4850
+ 2397 5
= 1 5406
= 5406 1
+ 17 226
+ 5409 5
= 5410 1
+ 5 973
spec 32 121 4825
+ 17 2029
= 5414 25
= 677 2184
spec 15 121 867
spec 5416 1 5417
refl 1828
law 5419
subst 5415 122 973 5418 5420
+ 5409 1
+ 17 677
= 5422 5423
spec 4836 121 4837
spec 5424 1 5425
subst 5411 1828 5412 5421 5426
subst 5411 5412 5405 5413 5427
= 5406 13
spec 5416 5 5417
refl 1849
law 5431
subst 5429 970 4850 5430 5432
subst 5408 4859 5405 5428 5433
subst 5407 1849 5405 5434 5432
+ 121 13
+ 226 5306
= 5437 1
+ 5 2397
= 5439 8
refl 5296
law 5441
subst 5440 970 4850 5430 5442
all 5271
spec 34 121 867
spec 5444 1 5445
spec 985 5 5446
subst 5438 5296 5405 5443 5447
= 5397 677
refl 1827
law 5450
subst 5449 8 13 4665 5451
subst 5398 5436 5405 5448 5452
subst 5398 5405 1849 5435 5453
subst 5399 970 106 5404 5454
subst 5398 107 17 4921 5455
mp 5395 5396 5456
intro 5457
mp 681 867 5458
intro 5459
gen 5460
mp 110 867 5461
intro 5462
dne 5463
mp 755 867 5464
intro 5465
gen 5466
mp 110 867 5467
intro 5468
dne 5469
intro 5470
intro 5471
gen 5472
gen 5473
gen 5474
mp 120 5394 5475
intro 5476
= 1001 1
spec 100 0 867
= 1914 1
subst 5480 5 1 867 3078
mp 5478 5479 5481
intro 5482
intro 5483
gen 5484
gen 5485
mp 105 5477 5486
intro 5487
= 993 187
spec 94 51 867
subst 394 187 210 1015 4616
subst 998 210 187 5491 995
mp 5489 5490 5492
intro 5493
gen 5494
mp 97 5488 5495
intro 5496
spec 89 1 867
spec 3 1 867
mp 3 5498 5499
intro 5500
gen 5501
mp 92 5497 5502
intro 5503
= 999 1
spec 84 0 867
mp 5505 5506 1005
intro 5507
gen 5508
mp 87 5504 5509
intro 5510
* 508 5
= 5512 1
* 1 18
* 5 508
= 5515 1
+ 5033 64
+ 4898 4938
= 5518 1
+ 70 64
+ 142 4938
+ 142 1
= 5521 5522
spec 66 1 867
spec 65 5 5524
refl 5520
law 5526
subst 5523 64 59 5525 5527
+ 1 4938
= 5518 5529
spec 65 17 5524
refl 5517
law 5532
subst 5530 5033 70 5531 5533
subst 5519 5520 77 5528 5534
* 5 107
+ 4898 59
= 5536 5537
spec 74 1 867
spec 73 17 5539
spec 5538 5 5540
subst 5516 5517 77 5535 5541
* 508 1
* 1 508
= 5543 5544
spec 66 18 867
spec 5545 1 5546
subst 5513 5514 77 5542 5547
gen 5548
gen 5549
gen 5550
mp 81 5511 5551
intro 5552
* 17 4639
* 17 187
+ 69 5555
= 5554 5556
imp 72 5557
all 5558
* 5 999
+ 59 3545
= 5560 5561
ind 72
* 17 1001
= 5564 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 5568 5569
= 1 3549
refl 3545
law 5572
subst 5571 3545 0 3557 5573
refl 5567
law 5575
subst 5570 0 3545 5574 5576
= 1 5568
add0 59
law 5579
subst 5578 5567 59 5580 5576
subst 5566 5567 5561 5577 5581
= 5564 70
refl 5560
law 5584
subst 5583 999 1 1005 5585
subst 5565 59 5561 5582 5586
mp 5562 5563 5587
* 106 4650
= 5589 1
* 17 9
s 18
* 106 5592
= 5593 1
+ 68 17
* 106 18
+ 5596 106
= 5597 1
+ 71 17
* 106 17
+ 5600 142
+ 5601 106
= 5602 1
+ 70 17
+ 69 5604
+ 142 106
+ 5600 5606
+ 5600 1
= 5607 5608
* 106 6
= 1 5610
mulS 17 1
law 5612
refl 5555
law 5614
subst 5611 5555 5604 5613 5615
refl 5605
law 5617
subst 5609 5604 5555 5616 5618
+ 5601 1
+ 5600 5522
= 5620 5621
+ 253 5
+ 5623 1
+ 253 8
= 5624 5625
all 5626
spec 23 69 867
spec 5627 70 5628
spec 5622 17 5629
subst 5603 5605 5556 5619 5630
= 5597 950
refl 5595
law 5633
subst 5632 68 71 867 5634
subst 5598 5599 5556 5631 5635
mulS 17 8
law 5637
subst 5594 5595 5556 5636 5638
= 5589 293
addS 5 1
law 5641
refl 5554
law 5643
subst 5640 4639 9 5642 5644
subst 5590 5591 5556 5639 5645
intro 5646
gen 5647
mp 5559 5588 5648
gen 5649
gen 5650
mp 75 5553 5651
intro 5652
* 5 187
* 187 5
= 5654 5655
imp 65 5656
all 5657
= 3237 48
ind 65
= 3545 1
* 0 5
= 1 5662
spec 49 1 867
refl 48
law 5665
subst 5663 48 0 5664 5666
mul0 1
law 5668
subst 5661 0 48 5667 5669
mp 5659 5660 5670
* 17 6
= 5672 1
+ 59 5
+ 69 17
= 5675 1
+ 64 5
* 6 17
= 1 5678
spec 62 1 867
spec 61 5 5680
refl 5655
law 5682
subst 5679 5655 5677 5681 5683
= 5675 42
refl 5674
law 5686
subst 5685 59 64 867 5687
subst 5676 5677 5655 5684 5688
mulS 5 1
law 5690
subst 5673 5674 5655 5689 5691
intro 5692
gen 5693
mp 5658 5671 5694
gen 5695
mp 67 5653 5696
intro 5697
* 6 187
+ 5654 187
= 5699 5700
imp 61 5701
all 5702
* 187 0
+ 3237 0
= 5704 5705
ind 61
* 6 0
= 5708 1
= 1 3546
add0 3237
law 5711
refl 5705
law 5713
subst 5710 5705 3237 5712 5714
= 1 3545
refl 3237
law 5717
subst 5716 3237 0 5669 5718
subst 3759 3237 5705 5715 5719
mul0 187
law 5721
subst 5709 0 5705 5720 5722
mp 5706 5707 5723
* 162 6
= 5725 1
+ 58 6
+ 3905 162
= 5728 1
+ 60 6
+ 69 5
+ 5731 162
= 5732 1
+ 60 5
s 5734
+ 5731 17
s 5736
= 5737 1
+ 5674 1
s 5739
+ 5675 5
s 5741
= 5742 1
+ 5674 187
+ 5675 6
= 5745 946
= 1 5672
refl 5654
law 5748
subst 5747 5654 5674 5691 5749
refl 5744
law 5751
subst 5746 5674 5654 5750 5752
= 1 5745
addS 5674 1
law 5755
subst 5754 5744 5740 5756 5752
subst 5743 5744 5700 5753 5757
= 5737 187
+ 5731 1
+ 5569 5
= 5760 5761
+ 5600 5
+ 5763 1
+ 5608 5
= 5764 5765
all 5766
spec 29 59 867
spec 5767 1 5768
spec 5762 5 5769
refl 5735
law 5771
subst 5759 5734 5739 5770 5772
subst 5738 5740 5700 5758 5773
addS 60 5
law 5775
subst 5733 5735 5700 5774 5776
= 5728 3231
refl 5727
law 5779
subst 5778 58 60 867 5780
subst 5729 5730 5700 5777 5781
mulS 6 1
law 5783
subst 5726 5727 5700 5782 5784
intro 5785
gen 5786
mp 5703 5724 5787
gen 5788
mp 63 5698 5789
intro 5790
* 51 187
= 5792 187
imp 56 5793
all 5794
* 51 0
= 5796 0
ind 56
mul0 51
law 5799
mp 5797 5798 5800
* 51 6
= 5802 1
+ 55 51
* 51 5
+ 5805 51
= 5806 1
+ 55 0
s 5808
+ 5805 0
s 5810
= 5811 1
s 55
s 5805
= 5814 187
refl 5813
law 5816
subst 5815 55 1 867 5817
= 5811 187
add0 55
law 5820
refl 5809
law 5822
subst 5819 5808 55 5821 5823
subst 5812 5813 187 5818 5824
addS 55 0
law 5826
subst 5807 5809 187 5825 5827
mulS 51 1
law 5829
subst 5803 5804 187 5828 5830
intro 5831
gen 5832
mp 5795 5801 5833
mp 57 5791 5834
intro 5835
= 3099 1
+ 3237 1
+ 3545 5
= 5839 1
= 5839 13
refl 5838
law 5842
subst 5841 3237 0 5669 5843
subst 5840 2 1 5499 5844
mulS 1 0
law 5846
subst 5837 5838 1 5845 5847
gen 5848
mp 54 5836 5849
intro 5850
* 0 187
= 5852 0
imp 49 5853
all 5854
* 0 0
= 5856 0
ind 49
mul0 0
law 5859
mp 5857 5858 5860
* 0 6
= 5862 1
+ 48 0
+ 5662 0
= 5865 1
add0 48
law 5867
subst 5866 48 0 867 5868
mulS 0 1
law 5870
subst 5863 5864 0 5869 5871
intro 5872
gen 5873
mp 5855 5861 5874
mp 50 5851 5875
intro 5876
= 107 25
imp 5878 2100
= 122 8
imp 5880 3653
all 5881
spec 40 17 867
spec 5882 5 5883
spec 5879 1 5884
= 129 1
= 4724 1
spec 14 5 994
subst 5887 13 8 5888 867
subst 5886 42 8 5889 4764
mp 36 5885 5890
intro 5891
gen 5892
gen 5893
gen 5894
mp 47 5877 5895
intro 5896
+ 17 187
= 5898 4639
imp 5899 37
imp 38 5900
all 5901
= 1001 999
imp 5903 98
ind 38
subst 5480 999 1 1005 867
subst 270 1001 1 5906 4657
intro 5907
mp 5904 5905 5908
= 3444 9
inj 25 8
law 5911
+ 106 6
= 5913 1
subst 5914 4639 9 5642 867
= 1 5913
addS 17 1
law 5917
refl 5898
law 5919
subst 5916 5898 3444 5918 5920
subst 4722 5898 9 5915 5921
mp 5910 5912 5922
mp 36 867 5923
intro 5924
intro 5925
gen 5926
mp 5902 5909 5927
gen 5928
gen 5929
mp 41 5897 5930
intro 5931
+ 106 18
= 5933 1
+ 508 5
= 5935 1
+ 5306 1
+ 17 106
+ 5938 1
+ 17 107
= 5939 5940
spec 4836 17 4837
spec 5941 1 5942
= 5935 13
spec 1909 5 1910
refl 19
law 5946
subst 5944 18 5306 5945 5947
subst 5936 5937 31 5943 5948
= 1 5935
+ 106 25
= 2342 5951
spec 1851 5 1852
spec 5952 1 5953
subst 5950 19 20 5954 5947
subst 5934 19 31 5949 5955
gen 5956
gen 5957
gen 5958
mp 35 5932 5959
intro 5960
+ 17 13
+ 129 17
= 1 5963
spec 1851 1 1852
spec 4835 5 5965
refl 26
law 5967
subst 5964 26 5962 5966 5968
= 5933 107
refl 20
law 5971
subst 5970 8 13 4665 5972
subst 5934 5962 26 5969 5973
subst 5936 20 26 5974 5954
gen 5975
gen 5976
gen 5977
mp 30 5961 5978
intro 5979
+ 18 187
+ 17 4639
= 5981 5982
imp 21 5983
all 5984
+ 8 0
+ 5 999
= 5986 5987
ind 21
+ 18 0
= 5990 1
= 18 25
= 1 1001
refl 999
law 5994
subst 5993 999 1 1005 5995
refl 8
law 5997
subst 5992 1 999 5996 5998
add0 8
law 6000
subst 5991 8 5987 5999 6001
mp 5988 5989 6002
+ 508 6
= 6004 1
s 19
s 5935
= 6007 1
s 20
s 5933
= 6010 1
+ 17 9
+ 106 5592
= 6013 107
= 1 4650
subst 6015 4639 9 5642 4696
refl 6012
law 6017
subst 6014 9 4639 6016 6018
= 1 6013
addS 17 8
law 6021
subst 6020 6012 6009 6022 6018
subst 6011 6012 5982 6019 6023
= 6007 187
refl 6006
law 6026
subst 6025 19 20 867 6027
subst 6008 6009 5982 6024 6028
addS 18 1
law 6030
subst 6005 6006 5982 6029 6031
intro 6032
gen 6033
mp 5985 6003 6034
gen 6035
gen 6036
mp 24 5980 6037
intro 6038
+ 187 5
= 4639 6040
imp 14 6041
all 6042
= 999 2
ind 14
+ 0 5
= 1 6046
refl 2
law 6048
subst 6047 2 1 5499 6049
subst 5478 1 2 6050 1005
mp 6044 6045 6051
= 5592 1
s 13
+ 6 17
= 1 6055
spec 11 1 867
spec 10 5 6057
refl 6040
law 6059
subst 6056 6040 6054 6058 6060
= 5592 187
refl 9
law 6063
subst 6062 8 13 867 6064
subst 6053 6054 6040 6061 6065
subst 4651 9 6040 6066 5642
intro 6067
gen 6068
mp 6043 6052 6069
gen 6070
mp 16 6039 6071
intro 6072
+ 6 187
s 4639
= 6074 6075
imp 10 6076
all 6077
+ 187 0
= 6079 1000
ind 10
+ 6 0
= 6082 1
subst 4594 1 999 5996 4616
add0 187
law 6085
subst 6083 187 1000 6084 6086
mp 6080 6081 6087
+ 162 6
= 6089 1
s 7
s 4652
= 6092 1
s 9
s 5592
= 6095 187
refl 6094
law 6097
subst 6096 9 4639 6016 6098
= 6092 187
refl 6091
law 6101
subst 6100 7 9 867 6102
subst 6093 6094 6075 6099 6103
addS 6 1
law 6105
subst 6090 6091 6075 6104 6106
intro 6107
gen 6108
mp 6078 6088 6109
gen 6110
mp 12 6073 6111
intro 6112
+ 0 187
= 6114 187
imp 3 6115
all 6116
= 3552 0
ind 3
mp 6118 6119 3554
= 3226 1
s 2
s 6046
= 6123 187
refl 6122
law 6125
subst 6124 2 1 867 6126
addS 0 1
law 6128
subst 6121 6122 187 6127 6129
intro 6130
gen 6131
mp 6117 6120 6132
mp 4 6113 6133"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 4 result4 bodyOk)))))
theorem exportedNegative :
    (((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = (Nat.succ n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ n0)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ n0) * n2) + n1) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → (n1 = n0)) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = n0) → False)) → False) → (((((n0 = 0) → (n2 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (n1 + n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ n1))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n0) * n4) + n3) = (Nat.succ n2)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (n3 = n2)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (n3 = (Nat.succ n1)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = n2) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n2) → False)) → False) → (n6 = n2))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → ((n2 = n1) → (n6 = n0))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n1) → False)) → False) → (n6 = (Nat.succ n2)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (n3 = n2)) → ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (n3 = n2)) → ((((((∀ n5 : Nat, (((n0 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n1) → False)) → False) → (n3 = (Nat.succ n2)))) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((n2 = n1) → (n3 = n0))) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = n0) → (n4 = (Nat.succ n0))) → ((((((n3 = n0) → False) → ((n3 = (Nat.succ n0)) → (n4 = n0))) → ((((n3 = n0) → False) → (((n3 = (Nat.succ n0)) → False) → (n4 = n3))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ n0)) → False)) → False) → (n4 = n2)) → ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (n4 = n2)) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n1) → False)) → False) → (n4 = (Nat.succ n2)))) → ((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → ((n2 = n1) → (n4 = (Nat.succ n0)))) → False)) → False) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (n3 = n2)) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False) → (n3 = n2)) → ((((((∀ n4 : Nat, (((n0 + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (n3 = (Nat.succ n2)))) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n2 = n1) → (n3 = n0))) → False)) → False) → False)) → False) → False)) → False) → (n3 = n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (n3 = n2)) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False) → (n3 = n2)) → ((((((∀ n4 : Nat, (((n0 + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (n3 = (Nat.succ n2)))) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n2 = n1) → (n3 = n0))) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (n3 = n2)) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False) → (n3 = n2)) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (n3 = (Nat.succ n2)))) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((n2 = n1) → (n3 = (Nat.succ n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((Nat.succ n0) + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = (Nat.succ n3))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = (Nat.succ n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ n0))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) ∧ (∃ n2 : Nat, ((((Nat.succ n0) * n2) + n1) = (Nat.succ n0))))))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → (n1 = n0))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = n0)) → ((((n0 = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = (Nat.succ 0)))))) → ((((n0 = 0) → (n3 = (n1 + n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n1 + n2)))))) → (n3 = (Nat.succ n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = 0))))) → (n1 = 0)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n0))) ∧ (∃ n4 : Nat, ((((Nat.succ n0) * n4) + n3) = (Nat.succ n2))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → (n3 = n2))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → (n3 = (Nat.succ n1))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = n2) → (∃ n3 : Nat, ((n0 + n3) = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((∃ n7 : Nat, (((Nat.succ n1) + n7) = n2)) → (n6 = n2))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((n2 = n1) → (n6 = n0))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((∃ n7 : Nat, (((Nat.succ n2) + n7) = n1)) → (n6 = (Nat.succ n2))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (n3 = n2)) ∧ (((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (n3 = n2)) ∧ (((∃ n5 : Nat, ((n0 + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n1)) → (n3 = (Nat.succ n2)))) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → ((n2 = n1) → (n3 = n0)))))) → ((((n3 = n0) → (n4 = (Nat.succ n0))) ∧ ((((n3 = n0) → False) → ((n3 = (Nat.succ n0)) → (n4 = n0))) ∧ (((n3 = n0) → False) → (((n3 = (Nat.succ n0)) → False) → (n4 = n3))))) → (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ n0))) → (n4 = n2)) ∧ (((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (n4 = n2)) ∧ (((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n1)) → (n4 = (Nat.succ n2)))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((n2 = n1) → (n4 = (Nat.succ n0))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n1 + n4) = n0)) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → (n3 = n2)) ∧ (((∃ n4 : Nat, (((Nat.succ n1) + n4) = n2)) → (n3 = n2)) ∧ (((∃ n4 : Nat, ((n0 + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → (n3 = (Nat.succ n2)))) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n2 = n1) → (n3 = n0)))))) → (n3 = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n1 + n4) = n0)) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → (n3 = n2)) ∧ (((∃ n4 : Nat, (((Nat.succ n1) + n4) = n2)) → (n3 = n2)) ∧ (((∃ n4 : Nat, ((n0 + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → (n3 = (Nat.succ n2)))) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n2 = n1) → (n3 = n0)))))) → (((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) → (n3 = n2)) ∧ (((∃ n4 : Nat, (((Nat.succ n1) + n4) = n2)) → (n3 = n2)) ∧ (((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → (n3 = (Nat.succ n2)))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((n2 = n1) → (n3 = (Nat.succ n0))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = 0))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (((Nat.succ n0) + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n0))) → (n3 = 0))) → ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = (Nat.succ n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))))))))))) :=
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
