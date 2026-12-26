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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
= 25 33
imp 101 10
all 102
imp 103 10
* 24 6
s 105
+ 106 2
s 24
* 108 0
s 109
= 107 110
imp 111 10
all 112
imp 113 10
* 2 110
+ 115 105
= 4 116
imp 117 10
all 118
imp 119 10
imp 120 10
imp 114 121
imp 122 10
imp 64 123
imp 104 124
all 125
all 126
+ 5 2
v n5
s 129
* 130 6
s 131
= 128 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 4
= 14 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
imp 145 10
imp 127 146
imp 147 10
imp 148 10
imp 100 149
imp 150 10
imp 151 10
all 152
imp 153 10
imp 154 10
all 155
imp 156 10
= 0 82
v n9
= 25 159
imp 160 10
all 161
imp 162 10
imp 163 124
all 164
all 165
s 33
* 167 6
s 168
= 128 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 4
= 14 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
imp 182 10
imp 166 183
imp 184 10
imp 185 10
imp 100 186
imp 187 10
imp 188 10
all 189
imp 190 10
imp 191 10
all 192
imp 193 10
+ 83 2
+ 40 26
= 195 196
imp 197 10
all 198
imp 199 10
+ 33 129
= 195 201
imp 200 202
+ 196 2
= 204 83
imp 205 10
all 206
imp 207 10
= 2 82
imp 208 209
imp 210 10
imp 203 211
imp 212 10
= 32 26
imp 214 10
all 215
imp 216 10
= 6 82
imp 217 218
+ 26 2
= 220 6
imp 221 10
all 222
imp 223 10
+ 159 0
= 225 4
+ 130 2
= 227 169
imp 228 10
all 229
imp 230 10
+ 174 129
= 14 232
imp 233 10
all 234
imp 235 10
imp 236 10
imp 231 237
imp 238 10
imp 239 10
imp 166 240
imp 241 10
imp 242 10
imp 100 243
imp 244 10
imp 245 10
all 246
imp 247 10
imp 248 10
all 249
imp 250 10
v n14
= 25 252
imp 253 10
all 254
imp 255 10
imp 256 124
all 257
all 258
v n12
s 260
* 261 6
s 262
= 128 263
imp 264 10
all 265
imp 266 10
* 2 263
+ 268 4
= 14 269
imp 270 10
all 271
imp 272 10
imp 273 10
imp 267 274
imp 275 10
imp 276 10
imp 259 277
imp 278 10
imp 279 10
imp 100 280
imp 281 10
imp 282 10
all 283
imp 284 10
imp 285 10
all 286
imp 287 10
= 25 40
imp 289 10
all 290
imp 291 10
imp 292 124
all 293
all 294
s 26
* 296 6
s 297
= 3 298
imp 299 10
all 300
imp 301 10
* 2 298
+ 303 0
= 14 304
imp 305 10
all 306
imp 307 10
imp 308 10
imp 302 309
imp 310 10
imp 311 10
imp 295 312
imp 313 10
imp 314 10
imp 100 315
imp 316 10
imp 317 10
all 318
imp 319 10
imp 320 10
all 321
imp 322 10
* 6 2
* 324 129
= 325 14
imp 326 10
imp 323 327
imp 328 10
imp 329 10
imp 288 330
imp 331 10
imp 332 10
imp 251 333
imp 334 10
imp 335 10
imp 226 336
imp 337 10
imp 338 10
all 339
imp 340 10
imp 341 10
all 342
imp 343 10
imp 344 10
all 345
imp 346 10
imp 347 10
all 348
imp 349 10
imp 224 350
imp 351 10
imp 219 352
imp 353 10
imp 354 10
imp 213 355
imp 356 10
imp 357 10
all 358
imp 359 10
= 14 324
imp 361 10
imp 360 362
imp 363 10
imp 364 10
imp 194 365
imp 366 10
imp 367 10
all 368
imp 369 10
imp 370 10
all 371
imp 372 10
imp 158 373
= 195 4
imp 375 10
all 376
imp 377 10
+ 0 2
= 379 4
imp 380 10
all 381
imp 382 10
+ 296 2
= 384 129
imp 385 10
all 386
imp 387 10
imp 388 209
+ 129 2
= 390 26
imp 391 10
all 392
imp 393 10
+ 40 0
= 395 159
= 227 263
imp 397 10
all 398
imp 399 10
+ 268 129
= 14 401
imp 402 10
all 403
imp 404 10
imp 405 10
imp 400 406
imp 407 10
imp 408 10
imp 259 409
imp 410 10
imp 411 10
imp 100 412
imp 413 10
imp 414 10
all 415
imp 416 10
imp 417 10
all 418
imp 419 10
v n13
= 25 421
imp 422 10
all 423
imp 424 10
imp 425 124
all 426
all 427
v n11
s 429
* 430 6
s 431
= 128 432
imp 433 10
all 434
imp 435 10
* 2 432
+ 437 4
= 14 438
imp 439 10
all 440
imp 441 10
imp 442 10
imp 436 443
imp 444 10
imp 445 10
imp 428 446
imp 447 10
imp 448 10
imp 100 449
imp 450 10
imp 451 10
all 452
imp 453 10
imp 454 10
all 455
imp 456 10
* 324 4
= 458 14
imp 459 10
imp 323 460
imp 461 10
imp 462 10
imp 457 463
imp 464 10
imp 465 10
imp 420 466
imp 467 10
imp 468 10
imp 396 469
imp 470 10
imp 471 10
all 472
imp 473 10
imp 474 10
all 475
imp 476 10
imp 477 10
all 478
imp 479 10
imp 480 10
all 481
imp 482 10
imp 394 483
imp 484 10
imp 389 485
imp 486 10
imp 487 362
imp 488 10
imp 489 10
imp 194 490
imp 491 10
imp 492 10
all 493
imp 494 10
imp 495 10
all 496
imp 497 10
imp 383 498
imp 378 499
= 128 0
imp 501 10
all 502
imp 503 10
imp 504 209
imp 378 505
imp 506 10
imp 500 507
imp 508 10
imp 509 10
imp 374 510
imp 511 10
* 14 2
= 513 6
imp 514 10
all 515
imp 516 10
imp 512 517
imp 157 518
all 519
all 520
all 521
all 522
all 523
imp 524 10
imp 81 525
imp 526 10"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
+ 51 1
= 236 6
imp 237 89
all 238
imp 239 89
all 240
= 236 17
imp 242 89
all 243
imp 244 89
= 236 5
imp 246 89
all 247
imp 248 89
= 236 69
imp 250 89
all 251
imp 252 89
imp 249 253
imp 245 254
all 255
all 256
* 117 1
= 258 17
imp 259 89
all 260
imp 261 89
= 258 69
imp 263 89
all 264
imp 265 89
imp 262 266
all 267
all 268
all 269
imp 178 113
all 271
all 272
= 25 69
imp 274 89
all 275
imp 276 89
imp 249 277
all 278
all 279
= 8 117
imp 281 89
all 282
imp 283 89
= 59 17
imp 285 89
all 286
imp 287 89
imp 284 288
imp 249 289
all 290
imp 126 89
imp 291 292
imp 293 89
imp 294 89
imp 249 295
imp 296 89
imp 297 89
all 298
imp 299 89
all 300
all 301
s 117
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 17
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
imp 316 89
all 317
imp 318 89
all 319
all 320
* 173 117
s 322
= 7 323
imp 324 89
all 325
imp 326 89
* 323 1
+ 328 5
= 329 132
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
* 1 323
+ 337 5
= 132 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 327 343
imp 344 89
imp 336 345
all 346
all 347
all 348
all 349
imp 345 89
all 351
imp 352 89
all 353
all 354
all 355
imp 249 202
all 357
* 5 5
* 5 359
s 360
= 58 361
imp 362 89
all 363
imp 364 89
imp 249 365
all 366
* 117 17
* 368 59
* 153 70
= 369 370
all 371
all 372
all 373
all 374
= 236 132
imp 376 89
all 377
imp 378 89
= 8 132
imp 380 89
all 381
imp 382 89
v n5
= 59 384
imp 385 89
all 386
imp 387 89
imp 383 388
imp 249 389
all 390
= 25 117
imp 392 89
all 393
imp 394 89
= 7 17
imp 396 89
all 397
imp 398 89
* 173 384
s 400
* 401 5
* 303 384
s 403
* 404 1
s 405
= 402 406
imp 407 89
all 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 399 413
imp 395 414
imp 391 415
imp 379 416
all 417
all 418
all 419
all 420
s 70
* 5 422
+ 423 1
* 17 424
s 425
s 69
* 427 422
= 426 428
all 429
all 430
all 431
= 59 117
imp 433 89
all 434
imp 435 89
imp 209 436
imp 249 437
all 438
= 7 117
imp 440 89
all 441
imp 442 89
* 6 132
s 444
* 445 1
* 303 132
s 447
* 448 17
s 449
= 446 450
imp 451 89
all 452
imp 453 89
imp 443 454
all 455
imp 456 89
all 457
imp 458 89
imp 439 459
imp 245 460
all 461
all 462
s 308
+ 368 5
* 464 465
+ 17 466
* 1 465
+ 468 17
* 469 303
+ 470 5
= 467 471
all 472
all 473
all 474
all 475
= 174 448
imp 477 89
all 478
imp 479 89
* 1 448
+ 481 17
= 384 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
* 448 1
= 490 5
imp 491 89
all 492
imp 493 89
+ 384 5
= 495 482
imp 496 89
all 497
imp 498 89
imp 499 89
imp 480 500
imp 501 89
imp 494 502
imp 489 503
all 504
all 505
all 506
all 507
all 508
= 236 117
imp 510 89
all 511
imp 512 89
= 59 132
imp 514 89
all 515
imp 516 89
imp 284 517
imp 249 518
all 519
= 5 482
imp 521 89
all 522
imp 523 89
imp 524 89
imp 480 525
imp 526 89
= 174 384
imp 528 89
all 529
imp 530 89
v n6
* 173 532
s 533
= 7 534
imp 535 89
all 536
imp 537 89
v n7
* 1 534
+ 540 5
= 539 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 538 546
imp 547 89
= 117 541
imp 549 89
all 550
imp 551 89
imp 552 89
imp 538 553
imp 554 89
imp 548 555
imp 531 556
all 557
all 558
imp 559 89
imp 527 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 284 565
imp 520 566
imp 513 567
all 568
all 569
all 570
all 571
imp 345 383
all 573
all 574
all 575
all 576
imp 205 399
all 578
all 579
s 132
+ 581 1
s 384
= 582 583
imp 584 89
all 585
imp 586 89
* 581 5
+ 588 117
= 589 384
* 581 1
+ 591 17
= 592 384
imp 593 209
imp 590 594
imp 587 595
all 596
all 597
all 598
all 599
all 600
all 601
= 174 303
imp 603 89
all 604
imp 605 89
+ 308 17
= 607 132
imp 608 89
all 609
imp 610 89
imp 611 89
imp 606 612
imp 613 89
= 309 132
imp 615 89
all 616
imp 617 89
imp 618 89
imp 307 619
imp 620 89
imp 621 109
imp 614 622
all 623
all 624
all 625
all 626
imp 345 336
all 628
all 629
all 630
all 631
= 7 448
imp 633 89
all 634
imp 635 89
+ 481 5
= 384 637
imp 638 89
all 639
imp 640 89
imp 641 89
imp 636 642
imp 643 89
imp 644 109
imp 489 645
all 646
all 647
all 648
all 649
all 650
= 133 5
imp 652 89
all 653
imp 654 89
* 173 132
s 656
= 7 657
imp 658 89
all 659
imp 660 89
* 1 657
+ 662 5
= 117 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 661 668
imp 669 89
imp 548 670
imp 531 671
all 672
all 673
imp 674 89
all 675
imp 676 89
imp 655 677
imp 291 678
imp 249 679
all 680
all 681
all 682
all 683
+ 303 1
s 588
= 685 686
imp 687 89
all 688
imp 689 89
* 1 686
+ 691 117
= 17 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 690 697
imp 698 89
= 174 532
imp 700 89
all 701
imp 702 89
* 173 539
s 704
= 7 705
imp 706 89
all 707
imp 708 89
v n8
* 1 705
+ 711 5
= 710 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 709 717
imp 718 89
imp 719 345
imp 703 720
all 721
all 722
imp 723 89
imp 699 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
all 732
all 733
all 734
all 735
= 0 0
imp 191 737
+ 132 117
= 739 384
s 51
+ 741 1
* 51 5
s 743
= 742 744
imp 745 89
all 746
imp 747 89
* 1 744
+ 749 51
= 17 750
imp 751 89
all 752
imp 753 89
imp 754 89
imp 748 755
imp 756 89
v n10
= 174 758
imp 759 89
all 760
imp 761 89
* 173 5
s 763
+ 764 1
s 173
* 766 117
s 767
= 765 768
imp 769 89
all 770
imp 771 89
* 1 768
+ 773 763
= 132 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
imp 345 781
imp 762 782
all 783
all 784
+ 583 1
s 710
* 787 5
s 788
= 786 789
imp 790 89
all 791
imp 792 89
* 1 789
+ 794 384
= 17 795
imp 796 89
all 797
imp 798 89
imp 799 89
imp 793 800
imp 801 89
imp 802 89
imp 785 803
imp 804 89
imp 805 89
imp 757 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
v n9
= 174 815
imp 816 89
all 817
imp 818 89
imp 819 782
all 820
all 821
s 539
* 823 5
s 824
= 582 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 132
= 17 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
imp 838 89
imp 822 839
imp 840 89
imp 841 89
imp 757 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 847 89
all 848
imp 849 89
= 174 710
imp 851 89
all 852
imp 853 89
imp 854 782
all 855
all 856
s 532
* 858 5
s 859
= 685 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 117
= 17 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
imp 873 89
imp 857 874
imp 875 89
imp 876 89
imp 757 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 882 89
all 883
imp 884 89
* 59 0
= 886 17
imp 887 89
imp 885 888
imp 889 89
imp 890 89
imp 850 891
imp 892 89
imp 893 89
imp 814 894
imp 895 89
imp 896 89
imp 740 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 209 911
imp 912 89
imp 738 913
imp 914 89
imp 191 915
all 916
all 917
= 174 0
imp 919 89
all 920
imp 921 89
imp 922 782
all 923
all 924
imp 757 89
imp 925 926
imp 927 89
imp 928 89
imp 757 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
* 173 710
s 938
= 7 939
imp 940 89
all 941
imp 942 89
* 1 939
+ 944 5
= 815 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 943 950
imp 951 89
imp 952 548
imp 531 953
all 954
all 955
= 174 117
imp 957 89
all 958
imp 959 89
= 384 663
imp 961 89
all 962
imp 963 89
imp 964 89
imp 661 965
imp 966 89
imp 967 548
imp 960 968
imp 956 969
all 970
all 971
all 972
all 973
all 974
all 975
all 976
imp 703 782
all 978
all 979
imp 699 89
imp 980 981
imp 982 89
imp 983 89
imp 757 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 174 858
imp 993 89
all 994
imp 995 89
imp 996 782
all 997
all 998
* 581 117
s 1000
+ 1001 1
s 581
* 1003 5
s 1004
= 1002 1005
imp 1006 89
all 1007
imp 1008 89
* 1 1005
+ 1010 1000
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1009 1016
imp 1017 89
imp 1018 89
imp 999 1019
imp 1020 89
imp 1021 89
imp 757 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 992 1030
all 1031
all 1032
imp 992 89
all 1034
imp 1035 89
all 1036
+ 384 117
= 1038 532
v n11
= 174 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 782
all 1045
all 1046
s 815
* 1048 5
s 1049
= 786 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 384
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1047 1064
imp 1065 89
imp 1066 89
imp 757 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
= 582 789
imp 1076 89
all 1077
imp 1078 89
+ 794 132
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1079 1085
imp 1086 89
imp 1087 89
imp 785 1088
imp 1089 89
imp 1090 89
imp 757 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
* 59 132
= 1100 17
+ 823 1
= 1102 532
imp 1103 89
all 1104
imp 1105 89
= 132 0
imp 1106 1107
+ 532 1
= 1109 539
imp 1110 89
all 1111
imp 1112 89
+ 815 117
= 1114 758
v n15
= 174 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 782
all 1121
all 1122
v n13
s 1124
* 1125 5
s 1126
= 786 1127
imp 1128 89
all 1129
imp 1130 89
* 1 1127
+ 1132 384
= 17 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1131 1138
imp 1139 89
imp 1140 89
imp 1123 1141
imp 1142 89
imp 1143 89
imp 757 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
v n14
= 174 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 782
all 1158
all 1159
v n12
s 1161
* 1162 5
s 1163
= 582 1164
imp 1165 89
all 1166
imp 1167 89
* 1 1164
+ 1169 132
= 17 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1168 1175
imp 1176 89
imp 1177 89
imp 1160 1178
imp 1179 89
imp 1180 89
imp 757 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
* 59 710
= 1190 17
imp 1191 89
imp 885 1192
imp 1193 89
imp 1194 89
imp 1189 1195
imp 1196 89
imp 1197 89
imp 1152 1198
imp 1199 89
imp 1200 89
imp 1115 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1113 1215
imp 1216 89
imp 1108 1217
imp 1218 89
imp 1101 1219
imp 885 1220
imp 1099 1221
imp 1075 1222
imp 1039 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
all 1230
= 7 0
imp 1232 89
all 1233
imp 1234 89
= 51 0
imp 1235 1236
+ 0 117
= 1238 132
= 786 825
imp 1240 89
all 1241
imp 1242 89
+ 830 384
= 17 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1243 1249
imp 1250 89
imp 1251 89
imp 822 1252
imp 1253 89
imp 1254 89
imp 757 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
= 582 744
imp 1264 89
all 1265
imp 1266 89
+ 749 132
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1275 89
imp 925 1276
imp 1277 89
imp 1278 89
imp 757 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
* 59 51
= 1288 17
imp 1289 89
imp 885 1290
imp 1291 89
imp 1292 89
imp 1287 1293
imp 1294 89
imp 1295 89
imp 1263 1296
imp 1297 89
imp 1298 89
imp 1239 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 102 1313
imp 1314 89
imp 1237 1315
imp 1316 89
all 1317
imp 191 89
imp 1319 209
all 1320
all 1321
= 685 744
imp 1323 89
all 1324
imp 1325 89
+ 749 117
= 17 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1326 1332
imp 1333 89
imp 1334 89
imp 925 1335
imp 1336 89
imp 1337 89
imp 757 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
= 1 51
imp 1346 1347
all 1348
= 685 1005
imp 1350 89
all 1351
imp 1352 89
+ 1010 117
= 17 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1353 1359
imp 1360 89
imp 1361 89
imp 999 1362
imp 1363 89
imp 1364 89
imp 757 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
= 174 539
imp 1374 89
all 1375
imp 1376 89
imp 1377 782
all 1378
all 1379
* 583 5
s 1381
= 685 1382
imp 1383 89
all 1384
imp 1385 89
* 1 1382
+ 1387 117
= 17 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1386 1393
imp 1394 89
imp 1395 89
imp 1380 1396
imp 1397 89
imp 1398 89
imp 757 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
* 173 1
= 5 1408
imp 1409 89
imp 1407 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1373 1415
all 1416
all 1417
= 582 1382
imp 1419 89
all 1420
imp 1421 89
+ 1387 132
= 17 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1422 1428
imp 1429 89
imp 1430 89
imp 1380 1431
imp 1432 89
imp 1433 89
imp 757 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1407 109
imp 1442 1443
all 1444
all 1445
all 1446
imp 885 1101
imp 1099 1448
imp 1075 1449
imp 1039 1450
imp 1219 1451
all 1452
all 1453
all 1454
all 1455
all 1456
all 1457
all 1458
+ 303 17
= 1460 132
= 786 132
imp 1462 89
all 1463
imp 1464 89
= 5 0
imp 1465 1466
= 133 384
imp 1468 89
all 1469
imp 1470 89
+ 539 117
= 1472 710
= 174 1124
imp 1474 89
all 1475
imp 1476 89
imp 1477 782
all 1478
all 1479
s 1040
* 1481 5
s 1482
= 786 1483
imp 1484 89
all 1485
imp 1486 89
* 1 1483
+ 1488 384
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
imp 757 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
= 174 1161
imp 1509 89
all 1510
imp 1511 89
imp 1512 782
all 1513
all 1514
s 758
* 1516 5
s 1517
= 582 1518
imp 1519 89
all 1520
imp 1521 89
* 1 1518
+ 1523 132
= 17 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1522 1529
imp 1530 89
imp 1531 89
imp 1515 1532
imp 1533 89
imp 1534 89
imp 757 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
* 59 384
= 1544 17
imp 1545 89
imp 885 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1550 89
imp 1551 89
imp 1508 1552
imp 1553 89
imp 1554 89
imp 1473 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1471 1569
imp 1570 89
imp 1467 1571
imp 1572 89
= 786 581
imp 1574 89
all 1575
imp 1576 89
imp 1577 196
= 582 384
imp 1579 89
all 1580
imp 1581 89
+ 823 117
= 1583 710
= 174 1162
imp 1585 89
all 1586
imp 1587 89
imp 1588 782
all 1589
all 1590
s 1516
* 1592 5
s 1593
= 582 1594
imp 1595 89
all 1596
imp 1597 89
* 1 1594
+ 1599 132
= 17 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1598 1605
imp 1606 89
imp 1607 89
imp 1591 1608
imp 1609 89
imp 1610 89
imp 757 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1101 89
imp 885 1620
imp 1621 89
imp 1622 89
imp 1619 1623
imp 1624 89
imp 1625 89
imp 1508 1626
imp 1627 89
imp 1628 89
imp 1584 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1582 1643
imp 1644 89
imp 1578 1645
imp 1646 89
s 583
+ 1648 1
= 1649 581
imp 1650 89
all 1651
imp 1652 89
imp 1653 221
= 1583 787
= 174 1125
imp 1656 89
all 1657
imp 1658 89
imp 1659 782
all 1660
all 1661
s 1481
* 1663 5
s 1664
= 786 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 384
= 17 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
imp 1678 89
imp 1662 1679
imp 1680 89
imp 1681 89
imp 757 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
+ 384 132
* 59 1691
= 1692 17
imp 1693 89
imp 885 1694
imp 1695 89
imp 1696 89
imp 1619 1697
imp 1698 89
imp 1699 89
imp 1690 1700
imp 1701 89
imp 1702 89
imp 1655 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 587 1717
imp 1718 89
imp 1654 1719
imp 1720 89
imp 1647 1721
imp 1573 1722
imp 1461 1723
all 1724
all 1725
all 1726
all 1727
all 1728
imp 992 249
all 1730
all 1731
= 685 17
imp 1733 89
all 1734
imp 1735 89
imp 1736 196
imp 1099 1623
imp 1738 89
imp 1739 89
imp 1075 1740
imp 1741 89
imp 1742 89
imp 1039 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 395 1757
imp 1758 89
imp 1737 1759
imp 1760 89
imp 1761 196
imp 1736 1762
all 1763
all 1764
all 1765
= 582 117
imp 1767 89
all 1768
imp 1769 89
imp 1770 1466
= 118 132
imp 1772 89
all 1773
imp 1774 89
+ 532 117
= 1776 539
= 786 1518
imp 1778 89
all 1779
imp 1780 89
+ 1523 384
= 17 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
imp 1789 89
imp 1515 1790
imp 1791 89
imp 1792 89
imp 757 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
= 582 1050
imp 1802 89
all 1803
imp 1804 89
+ 1055 132
= 17 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 1813 89
imp 1047 1814
imp 1815 89
imp 1816 89
imp 757 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 1549
imp 1826 89
imp 1827 89
imp 1801 1828
imp 1829 89
imp 1830 89
imp 1777 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1775 1845
imp 1846 89
imp 1771 1847
imp 1848 89
imp 1770 196
imp 1825 1623
imp 1851 89
imp 1852 89
imp 1801 1853
imp 1854 89
imp 1855 89
imp 1777 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1775 1870
imp 1871 89
imp 1850 1872
imp 1873 89
imp 1874 109
imp 1849 1875
all 1876
all 1877
all 1878
all 1879
imp 185 1236
= 739 132
imp 850 1293
imp 1883 89
imp 1884 89
imp 1263 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 97 1902
imp 1903 89
imp 1881 1904
imp 1905 89
all 1906
= 582 303
imp 1908 89
all 1909
imp 1910 89
imp 1911 196
= 685 132
imp 1913 89
all 1914
imp 1915 89
+ 858 117
= 1917 539
= 174 1481
imp 1919 89
all 1920
imp 1921 89
imp 1922 782
all 1923
all 1924
s 1048
* 1926 5
s 1927
= 582 1928
imp 1929 89
all 1930
imp 1931 89
* 1 1928
+ 1933 132
= 17 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1932 1939
imp 1940 89
imp 1941 89
imp 1925 1942
imp 1943 89
imp 1944 89
imp 757 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 1623
imp 1954 89
imp 1955 89
imp 1801 1956
imp 1957 89
imp 1958 89
imp 1918 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1916 1973
imp 1974 89
imp 1912 1975
imp 1976 89
+ 1003 1
= 1978 303
imp 1979 89
all 1980
imp 1981 89
imp 1982 221
= 685 581
imp 1984 89
all 1985
imp 1986 89
= 1917 823
= 786 1594
imp 1989 89
all 1990
imp 1991 89
+ 1599 384
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 2000 89
imp 1591 2001
imp 2002 89
imp 2003 89
imp 757 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 1953 1697
imp 2013 89
imp 2014 89
imp 2012 2015
imp 2016 89
imp 2017 89
imp 1988 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 1987 2032
imp 2033 89
imp 1983 2034
imp 2035 89
imp 1977 2036
imp 1849 2037
all 2038
all 2039
all 2040
all 2041
imp 1761 89
all 2043
imp 2044 89
all 2045
all 2046
imp 1106 196
imp 1189 1623
imp 2049 89
imp 2050 89
imp 1152 2051
imp 2052 89
imp 2053 89
imp 1115 2054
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
imp 2065 89
all 2066
imp 2067 89
imp 1113 2068
imp 2069 89
imp 2048 2070
imp 2071 89
= 132 59
imp 2073 89
imp 2072 2074
imp 2075 89
imp 2076 89
imp 1099 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
= 582 860
imp 2086 89
all 2087
imp 2088 89
+ 865 132
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2089 2095
imp 2096 89
imp 2097 89
imp 857 2098
imp 2099 89
imp 2100 89
imp 757 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 1465 196
imp 1543 1623
imp 2111 89
imp 2112 89
imp 1508 2113
imp 2114 89
imp 2115 89
imp 1473 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 1471 2130
imp 2131 89
imp 2110 2132
imp 2133 89
= 17 59
imp 2134 2135
imp 2109 2136
imp 2085 2137
all 2138
all 2139
all 2140
all 2141
all 2142
+ 858 1
= 2144 384
imp 2145 89
all 2146
imp 2147 89
imp 2148 196
+ 384 1
= 2150 532
imp 2151 89
all 2152
imp 2153 89
+ 710 117
= 2155 815
= 786 1164
imp 2157 89
all 2158
imp 2159 89
+ 1169 384
= 17 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
imp 2168 89
imp 1160 2169
imp 2170 89
imp 2171 89
imp 757 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
= 582 1483
imp 2181 89
all 2182
imp 2183 89
+ 1488 132
= 17 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 2192 89
imp 1480 2193
imp 2194 89
imp 2195 89
imp 757 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 1623
imp 2205 89
imp 2206 89
imp 2180 2207
imp 2208 89
imp 2209 89
imp 2156 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2154 2224
imp 2225 89
imp 2149 2226
imp 2227 89
imp 2135 89
imp 2228 2229
imp 2230 89
imp 2231 89
imp 850 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
= 70 5
imp 2241 89
all 2242
imp 2243 89
imp 2240 2244
imp 1442 2245
all 2246
all 2247
all 2248
all 2249
imp 395 206
imp 122 196
imp 2252 89
imp 2251 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
all 2258
all 2259
= 236 739
imp 2261 89
all 2262
imp 2263 89
+ 117 17
= 236 2265
imp 2264 2266
+ 739 1
= 2268 51
imp 2269 89
all 2270
imp 2271 89
imp 2272 196
imp 2273 89
imp 2267 2274
imp 2275 89
imp 443 1466
= 1776 132
imp 1263 1828
imp 2279 89
imp 2280 89
imp 2278 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 126 2295
imp 2296 89
imp 2277 2297
imp 2298 89
imp 2299 89
imp 2276 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
all 2308
all 2309
= 18 117
imp 1775 2311
imp 137 1466
imp 2313 89
imp 2312 2314
imp 2315 89
imp 1775 392
imp 137 196
imp 2318 89
imp 2317 2319
imp 2320 89
imp 2321 109
imp 2316 2322
all 2323
all 2324
all 2325
all 2326
= 236 1691
imp 2328 89
all 2329
imp 2330 89
imp 2331 2261
+ 1691 1
= 2333 51
imp 2334 89
all 2335
imp 2336 89
imp 2337 196
imp 2338 89
imp 2332 2339
imp 2340 89
= 7 132
imp 2342 89
all 2343
imp 2344 89
= 17 0
imp 2345 2346
= 1472 132
* 59 532
= 2349 17
imp 2350 89
imp 885 2351
imp 2352 89
imp 2353 89
imp 1543 2354
imp 2355 89
imp 2356 89
imp 1263 2357
imp 2358 89
imp 2359 89
imp 2348 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 655 2374
imp 2375 89
imp 2347 2376
imp 2377 89
imp 2378 89
imp 2341 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2276 2299
imp 2384 2385
all 2386
all 2387
all 2388
all 2389
imp 2345 1466
imp 1263 1552
imp 2392 89
imp 2393 89
imp 2348 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 655 2408
imp 2409 89
imp 2391 2410
imp 2411 89
imp 2412 89
imp 2341 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 109
imp 2384 2419
all 2420
all 2421
all 2422
all 2423
+ 710 539
= 236 2425
imp 2426 89
all 2427
imp 2428 89
+ 539 532
= 236 2430
imp 2429 2431
+ 2425 1
= 2433 51
imp 2434 89
all 2435
imp 2436 89
imp 2437 196
imp 2438 89
imp 2432 2439
imp 2440 89
= 7 539
imp 2442 89
all 2443
imp 2444 89
imp 2445 1466
+ 539 1
= 2447 5
imp 2448 89
all 2449
imp 2450 89
+ 758 117
= 2452 132
= 582 1127
imp 2454 89
all 2455
imp 2456 89
+ 1132 132
= 17 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2457 2463
imp 2464 89
imp 2465 89
imp 1123 2466
imp 2467 89
imp 2468 89
imp 757 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 1549
imp 2478 89
imp 2479 89
imp 1263 2480
imp 2481 89
imp 2482 89
imp 2453 2483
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
imp 2451 2497
imp 2498 89
imp 2446 2499
imp 2500 89
imp 2501 89
imp 2441 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 2074
imp 2508 89
imp 2509 89
imp 1099 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
+ 532 384
= 236 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 2328
+ 2519 1
= 2525 51
imp 2526 89
all 2527
imp 2528 89
imp 2529 196
imp 2530 89
imp 2524 2531
imp 2532 89
= 7 384
imp 2534 89
all 2535
imp 2536 89
imp 2537 1466
= 2150 5
imp 2539 89
all 2540
imp 2541 89
= 2155 132
imp 2204 1549
imp 2544 89
imp 2545 89
imp 1263 2546
imp 2547 89
imp 2548 89
imp 2543 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2542 2563
imp 2564 89
imp 2538 2565
imp 2566 89
imp 2567 89
imp 2533 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 2135
imp 2109 2574
imp 2518 2575
all 2576
all 2577
all 2578
all 2579
all 2580
imp 2431 89
all 2582
imp 2583 89
imp 2584 2520
+ 2430 1
= 2586 51
imp 2587 89
all 2588
imp 2589 89
imp 2590 196
imp 2591 89
imp 2585 2592
imp 2593 89
= 7 532
imp 2595 89
all 2596
imp 2597 89
imp 2598 1466
= 1109 5
imp 2600 89
all 2601
imp 2602 89
= 1114 132
imp 1189 1549
imp 2605 89
imp 2606 89
imp 1263 2607
imp 2608 89
imp 2609 89
imp 2604 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2603 2624
imp 2625 89
imp 2599 2626
imp 2627 89
imp 2628 89
imp 2594 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 2229
imp 2635 89
imp 2636 89
imp 850 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 2244
imp 1442 2646
all 2647
all 2648
all 2649
all 2650
= 117 0
+ 710 532
= 236 2653
imp 2654 89
all 2655
imp 2656 89
+ 539 384
= 236 2658
imp 2657 2659
+ 2653 1
= 2661 51
imp 2662 89
all 2663
imp 2664 89
imp 2665 196
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 2629
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 2229
imp 2675 89
imp 2676 89
imp 850 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2652 2685
imp 1775 2240
imp 379 2687
imp 379 1850
imp 2689 89
imp 2688 2690
imp 2691 89
imp 2692 89
imp 2686 2693
imp 2694 89
imp 2695 2244
imp 1442 2696
all 2697
all 2698
all 2699
all 2700
all 2701
hyp
mp 736 2703 2703
mp 2702 2704 2703
intro 2705
intro 2706
imp 2652 89
imp 1775 89
= 258 5
imp 2710 89
all 2711
imp 2712 89
= 1 5
mp 379 2703 2703
mp 1770 2715 2703
refl 1
law 2717
subst 2714 1 0 2716 2718
spec 92 5 2703
subst 2713 0 1 2719 2720
intro 2721
imp 655 89
imp 2723 2345
spec 579 17 2703
spec 2724 117 2725
mp 2709 2726 2703
mp 1770 2722 2727
mp 2244 2703 2728
intro 2729
= 786 860
imp 2731 89
all 2732
imp 2733 89
+ 865 384
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2742 89
imp 857 2743
imp 2744 89
imp 2745 89
imp 757 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2072 2229
imp 2755 89
imp 2756 89
imp 1099 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 2713
imp 2754 2766
+ 787 1
= 2768 539
imp 2769 89
all 2770
imp 2771 89
imp 2772 196
= 2447 710
imp 2774 89
all 2775
imp 2776 89
= 2452 1040
v n16
= 174 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 782
all 2784
all 2785
s 1153
* 2787 5
s 2788
= 786 2789
imp 2790 89
all 2791
imp 2792 89
* 1 2789
+ 2794 384
= 17 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
imp 2802 89
imp 2786 2803
imp 2804 89
imp 2805 89
imp 757 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2477 1623
imp 2815 89
imp 2816 89
imp 2814 2817
imp 2818 89
imp 2819 89
imp 2778 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2777 2834
imp 2835 89
imp 2773 2836
imp 2837 89
imp 2838 2229
imp 2839 89
imp 2840 89
imp 1825 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 2244
imp 850 2850
all 2851
+ 1048 1
= 2853 384
imp 2854 89
all 2855
imp 2856 89
imp 2857 196
= 2150 815
imp 2859 89
all 2860
imp 2861 89
= 2155 1161
v n17
= 174 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 782
all 2869
all 2870
s 1116
* 2872 5
s 2873
= 786 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 384
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 89
imp 2871 2888
imp 2889 89
imp 2890 89
imp 757 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 2207
imp 2900 89
imp 2901 89
imp 2863 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2862 2916
imp 2917 89
imp 2858 2918
imp 2919 89
imp 2920 2229
imp 2921 89
imp 2922 89
imp 850 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 2244
imp 1442 2932
all 2933
all 2934
spec 2249 117 2703
spec 2935 17 2936
spec 2852 5 2937
spec 2767 1 2938
mp 1442 2939 2703
mp 1775 2715 2703
mp 2240 2940 2941
mp 2244 2703 2942
intro 2943
mp 2709 2730 2944
intro 2945
dne 2946
intro 2947
= 0 117
imp 2949 89
= 2 132
imp 2951 89
all 2952
imp 2953 89
= 0 1
imp 2955 89
imp 2956 249
imp 102 2957
spec 215 0 2703
spec 2958 117 2959
spec 102 117 2703
mp 2954 2960 2961
refl 0
law 2963
subst 196 0 117 2703 2964
mp 2652 2703 2965
intro 2966
mp 2950 2962 2967
mp 379 2948 2968
mp 2244 2703 2969
intro 2970
+ 815 539
= 236 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 2654
+ 2972 1
= 2978 51
imp 2979 89
all 2980
imp 2981 89
imp 2982 196
imp 2983 89
imp 2977 2984
imp 2985 89
imp 2986 2502
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 2229
imp 2992 89
imp 2993 89
imp 1099 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 2713
imp 2754 3003
+ 758 710
= 236 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 2973
+ 3005 1
= 3011 51
imp 3012 89
all 3013
imp 3014 89
imp 3015 196
imp 3016 89
imp 3010 3017
imp 3018 89
= 7 710
imp 3020 89
all 3021
imp 3022 89
imp 3023 1466
+ 710 1
= 3025 5
imp 3026 89
all 3027
imp 3028 89
+ 1040 117
= 3030 132
= 582 2789
imp 3032 89
all 3033
imp 3034 89
+ 2794 132
= 17 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3035 3041
imp 3042 89
imp 3043 89
imp 2786 3044
imp 3045 89
imp 3046 89
imp 757 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 1549
imp 3056 89
imp 3057 89
imp 1263 3058
imp 3059 89
imp 3060 89
imp 3031 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3029 3075
imp 3076 89
imp 3024 3077
imp 3078 89
imp 3079 89
imp 3019 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 2229
imp 3086 89
imp 3087 89
imp 1825 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 2244
imp 850 3097
all 3098
+ 1040 532
= 236 3100
imp 3101 89
all 3102
imp 3103 89
+ 758 384
= 236 3105
imp 3104 3106
+ 3100 1
= 3108 51
imp 3109 89
all 3110
imp 3111 89
imp 3112 196
imp 3113 89
imp 3107 3114
imp 3115 89
imp 3116 2629
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 2229
imp 3122 89
imp 3123 89
imp 850 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 2244
imp 1442 3133
all 3134
all 3135
spec 2650 132 2703
spec 3136 17 3137
spec 3099 5 3138
spec 3004 1 3139
mp 1442 3140 2703
mp 2652 2703 2703
mp 2685 3141 3142
mp 2244 2703 3143
intro 3144
mp 2708 2971 3145
intro 3146
dne 3147
intro 3148
mp 2689 2703 2703
intro 3150
intro 3151
mp 2691 2703 3152
intro 3153
dne 3154
mp 2689 3149 3155
intro 3156
mp 2688 2703 2703
intro 3158
intro 3159
mp 2691 2703 3160
intro 3161
dne 3162
mp 2688 3157 3163
intro 3164
mp 2692 2703 2703
intro 3166
intro 3167
mp 2694 2703 3168
intro 3169
dne 3170
mp 2692 3165 3171
intro 3172
mp 2686 2703 2703
intro 3174
intro 3175
mp 2694 2703 3176
intro 3177
dne 3178
mp 2686 3173 3179
intro 3180
mp 2695 3181 2703
intro 3182
intro 3183
gen 3184
gen 3185
gen 3186
gen 3187
gen 3188
mp 2702 2707 3189
intro 3190
imp 2573 89
all 3192
= 236 1472
imp 3194 89
all 3195
imp 3196 89
+ 532 17
= 236 3198
imp 3197 3199
+ 1472 1
= 3201 51
imp 3202 89
all 3203
imp 3204 89
imp 3205 196
imp 3206 89
imp 3200 3207
imp 3208 89
imp 3209 2300
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
spec 2309 117 2703
spec 3217 17 3218
spec 260 1 2703
= 1 17
= 117 59
imp 3222 89
imp 2507 3223
imp 3224 89
imp 3225 89
imp 1099 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
+ 815 710
= 236 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 2426
+ 3235 1
= 3241 51
imp 3242 89
all 3243
imp 3244 89
imp 3245 196
imp 3246 89
imp 3240 3247
imp 3248 89
imp 3249 3080
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 2074
imp 3255 89
imp 3256 89
imp 1825 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 2144 825
imp 3266 89
all 3267
imp 3268 89
+ 830 532
= 17 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3269 3275
imp 3276 89
imp 3277 89
imp 822 3278
imp 3279 89
imp 3280 89
imp 757 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
= 17 258
imp 2634 3290
imp 3289 3291
imp 3265 3292
+ 758 815
= 236 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 3236
+ 3294 1
= 3300 51
imp 3301 89
all 3302
imp 3303 89
imp 3304 196
imp 3305 89
imp 3299 3306
imp 3307 89
= 7 815
imp 3309 89
all 3310
imp 3311 89
imp 3312 1466
+ 815 1
= 3314 5
imp 3315 89
all 3316
imp 3317 89
+ 1161 117
= 3319 132
= 582 2874
imp 3321 89
all 3322
imp 3323 89
+ 2879 132
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 89
imp 2871 3333
imp 3334 89
imp 3335 89
imp 757 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 1549
imp 3345 89
imp 3346 89
imp 1263 3347
imp 3348 89
imp 3349 89
imp 3320 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3318 3364
imp 3365 89
imp 3313 3366
imp 3367 89
imp 3368 89
imp 3308 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
= 384 59
imp 3375 89
imp 3374 3376
imp 3377 89
imp 3378 89
imp 1543 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 2507 3222
imp 1099 3388
imp 3387 3389
all 3390
+ 1040 758
= 236 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 3295
+ 3392 1
= 3398 51
imp 3399 89
all 3400
imp 3401 89
imp 3402 196
imp 3403 89
imp 3397 3404
imp 3405 89
= 7 758
imp 3407 89
all 3408
imp 3409 89
imp 3410 1466
+ 758 1
= 3412 5
imp 3413 89
all 3414
imp 3415 89
+ 1124 117
= 3417 132
v n18
= 174 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 782
all 3424
all 3425
s 2779
* 3427 5
s 3428
= 582 3429
imp 3430 89
all 3431
imp 3432 89
* 1 3429
+ 3434 132
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3433 3440
imp 3441 89
imp 3442 89
imp 3426 3443
imp 3444 89
imp 3445 89
imp 757 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 1549
imp 3455 89
imp 3456 89
imp 1263 3457
imp 3458 89
imp 3459 89
imp 3418 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3416 3474
imp 3475 89
imp 3411 3476
imp 3477 89
imp 3478 89
imp 3406 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 2074
imp 3485 89
imp 3486 89
imp 2204 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3254 2135
imp 1825 3496
imp 3495 3497
all 3498
all 3499
+ 1161 539
= 236 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 3101
+ 3501 1
= 3507 51
imp 3508 89
all 3509
imp 3510 89
imp 3511 196
imp 3512 89
imp 3506 3513
imp 3514 89
imp 3515 2502
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 2074
imp 3521 89
imp 3522 89
imp 1099 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3106 89
all 3532
imp 3533 89
+ 815 132
= 236 3535
imp 3534 3536
+ 3105 1
= 3538 51
imp 3539 89
all 3540
imp 3541 89
imp 3542 196
imp 3543 89
imp 3537 3544
imp 3545 89
imp 3546 2568
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 2135
imp 2109 3552
imp 3531 3553
all 3554
all 3555
all 3556
spec 2580 132 2703
spec 3557 117 3558
spec 3500 5 3559
spec 3391 17 3560
spec 3293 1 3561
mp 3234 3562 2703
mp 2754 3563 2703
mp 2573 3564 2703
refl 5
law 3566
subst 3221 5 70 3565 3567
mp 2241 3220 3568
intro 3569
mp 262 2703 3570
intro 3571
gen 3572
mp 3193 3219 3573
intro 3574
dne 3575
intro 3576
intro 3577
gen 3578
gen 3579
gen 3580
gen 3581
mp 2651 3191 3582
intro 3583
= 117 69
= 132 368
= 384 1
* 132 117
= 64 3588
= 2144 789
imp 3590 89
all 3591
imp 3592 89
+ 794 532
= 17 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 89
imp 785 3602
imp 3603 89
imp 3604 89
imp 757 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
= 685 1050
imp 3614 89
all 3615
imp 3616 89
+ 1055 117
= 17 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3617 3623
imp 3624 89
imp 3625 89
imp 1047 3626
imp 3627 89
imp 3628 89
imp 757 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
= 17 1
imp 3637 3638
imp 1075 3639
= 685 1518
imp 3641 89
all 3642
imp 3643 89
+ 1523 117
= 17 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3644 3650
imp 3651 89
imp 3652 89
imp 1515 3653
imp 3654 89
imp 3655 89
imp 757 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 109
imp 1543 3665
all 3666
spec 1446 384 2703
spec 3667 5 3668
spec 3640 117 3669
mp 1099 3670 2703
mp 3613 3671 2703
subst 3221 5 117 3672 3567
* 132 1
= 3674 3588
imp 2445 2652
* 59 539
= 3677 17
imp 3678 89
imp 885 3679
imp 3680 89
imp 3681 89
imp 2477 3682
imp 3683 89
imp 3684 89
imp 1263 3685
imp 3686 89
imp 3687 89
imp 2453 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 2451 3702
imp 3703 89
imp 3676 3704
imp 3705 89
imp 3706 89
imp 2441 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3023 2346
imp 3055 2354
imp 3714 89
imp 3715 89
imp 1263 3716
imp 3717 89
imp 3718 89
imp 3031 3719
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
imp 3730 89
all 3731
imp 3732 89
imp 3029 3733
imp 3734 89
imp 3713 3735
imp 3736 89
imp 3737 89
imp 3249 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3254 109
imp 3743 3744
imp 3312 2346
imp 3344 2354
imp 3747 89
imp 3748 89
imp 1263 3749
imp 3750 89
imp 3751 89
imp 3320 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3318 3766
imp 3767 89
imp 3746 3768
imp 3769 89
imp 3770 89
imp 3308 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3374 109
imp 3776 3777
all 3778
+ 1040 132
= 236 3780
imp 3781 89
all 3782
imp 3783 89
= 236 2452
imp 3784 3785
+ 3780 1
= 3787 51
imp 3788 89
all 3789
imp 3790 89
imp 3791 196
imp 3792 89
imp 3786 3793
imp 3794 89
imp 3795 2379
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3795 2413
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 109
imp 3800 3806
all 3807
all 3808
spec 2423 532 2703
spec 3809 384 3810
spec 3779 1 3811
spec 3745 17 3812
mp 2507 3813 2703
mp 3712 3814 2703
subst 2714 1 17 3815 2718
refl 368
law 3817
subst 3675 17 1 3816 3818
subst 3589 117 5 3673 3819
subst 3587 59 368 3820 2703
intro 3821
mp 2073 2703 2703
intro 3823
intro 3824
mp 2508 2703 3825
intro 3826
dne 3827
mp 2073 3822 3828
intro 3829
mp 2507 2703 2703
intro 3831
intro 3832
mp 2508 2703 3833
intro 3834
dne 3835
mp 2507 3830 3836
intro 3837
mp 2509 2703 2703
intro 3839
intro 3840
mp 2511 2703 3841
intro 3842
dne 3843
mp 2509 3838 3844
intro 3845
mp 1099 2703 2703
intro 3847
intro 3848
mp 2511 2703 3849
intro 3850
dne 3851
mp 1099 3846 3852
intro 3853
mp 2512 3854 2703
mp 3586 2703 3855
intro 3856
gen 3857
mp 2514 2703 3858
intro 3859
dne 3860
mp 3585 2703 3861
intro 3862
gen 3863
mp 2517 2703 3864
intro 3865
dne 3866
intro 3867
intro 3868
intro 3869
gen 3870
gen 3871
gen 3872
gen 3873
gen 3874
mp 2581 3584 3875
intro 3876
imp 531 2652
= 2150 17
imp 3879 89
all 3880
imp 3881 89
= 2155 384
imp 2204 3682
imp 3884 89
imp 3885 89
imp 814 3886
imp 3887 89
imp 3888 89
imp 3883 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3882 3903
imp 3904 89
imp 3878 3905
imp 3906 89
imp 531 196
imp 814 2207
imp 3909 89
imp 3910 89
imp 3883 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3882 3925
imp 3926 89
imp 3908 3927
imp 3928 89
= 117 1
imp 3929 3930
imp 3907 3931
= 685 532
imp 3933 89
all 3934
imp 3935 89
imp 3936 1466
= 1109 117
imp 3938 89
all 3939
imp 3940 89
= 1114 532
imp 1075 2607
imp 3943 89
imp 3944 89
imp 3942 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3941 3959
imp 3960 89
imp 3937 3961
imp 3962 89
imp 3936 196
imp 1075 2051
imp 3965 89
imp 3966 89
imp 3942 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3941 3981
imp 3982 89
imp 3964 3983
imp 3984 89
imp 3985 109
imp 3963 3986
all 3987
spec 1879 1 2703
spec 1878 117 3989
spec 3988 17 3990
spec 3932 5 3991
mp 2378 3992 2703
imp 2537 2346
imp 2204 2354
imp 3995 89
imp 3996 89
imp 1263 3997
imp 3998 89
imp 3999 89
imp 2543 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 2542 4014
imp 4015 89
imp 3994 4016
imp 4017 89
imp 4018 89
imp 2533 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 2598 2652
imp 1189 3682
imp 4026 89
imp 4027 89
imp 1263 4028
imp 4029 89
imp 4030 89
imp 2604 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 2603 4045
imp 4046 89
imp 4025 4047
imp 4048 89
imp 4049 89
imp 2594 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 2533 4018
imp 4055 4056
imp 2445 2346
imp 2477 2354
imp 4059 89
imp 4060 89
imp 1263 4061
imp 4062 89
imp 4063 89
imp 2453 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 2451 4078
imp 4079 89
imp 4058 4080
imp 4081 89
imp 4082 89
imp 2441 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 2594 2628
imp 4088 4089
all 4090
imp 3536 89
all 4092
imp 4093 89
= 236 2155
imp 4094 4095
+ 3535 1
= 4097 51
imp 4098 89
all 4099
imp 4100 89
imp 4101 196
imp 4102 89
imp 4096 4103
imp 4104 89
imp 4105 2379
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4095 89
all 4111
imp 4112 89
+ 539 17
= 236 4114
imp 4113 4115
+ 2155 1
= 4117 51
imp 4118 89
all 4119
imp 4120 89
imp 4121 196
imp 4122 89
imp 4116 4123
imp 4124 89
imp 4125 2299
imp 4110 4126
all 4127
all 4128
spec 2389 132 2703
spec 4129 117 4130
spec 4091 5 4131
spec 4057 1 4132
mp 4024 4133 2703
mp 2341 4134 2703
mp 2412 3993 4135
intro 4136
mp 2378 2703 2703
intro 4138
intro 4139
mp 2380 2703 4140
intro 4141
dne 4142
mp 2378 4137 4143
intro 4144
mp 2341 2703 2703
intro 4146
intro 4147
mp 2380 2703 4148
intro 4149
dne 4150
mp 2341 4145 4151
intro 4152
mp 2381 4153 2703
mp 37 2703 4154
intro 4155
gen 4156
mp 2383 2703 4157
intro 4158
dne 4159
intro 4160
intro 4161
gen 4162
gen 4163
gen 4164
gen 4165
mp 2424 3877 4166
intro 4167
= 174 132
imp 4169 89
all 4170
imp 4171 89
imp 4172 2346
= 133 17
imp 4174 89
all 4175
imp 4176 89
= 1472 384
imp 814 2357
imp 4179 89
imp 4180 89
imp 4178 4181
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
imp 4177 4195
imp 4196 89
imp 4173 4197
imp 4198 89
imp 2537 2652
imp 1263 3886
imp 4201 89
imp 4202 89
imp 2543 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 2542 4217
imp 4218 89
imp 4200 4219
imp 4220 89
+ 51 5
= 4222 739
imp 2331 4223
imp 2337 1466
imp 4225 89
imp 4224 4226
imp 4227 89
= 4222 1691
imp 2523 4229
imp 2529 1466
imp 4231 89
imp 4230 4232
imp 4233 89
imp 2533 109
imp 4234 4235
= 4222 2519
imp 2584 4237
imp 2590 1466
imp 4239 89
imp 4238 4240
imp 4241 89
imp 2594 109
imp 4242 4243
all 4244
= 118 2425
imp 4246 89
all 4247
imp 4248 89
= 18 2430
imp 4249 4250
= 2433 117
imp 4252 89
all 4253
imp 4254 89
imp 4255 1466
imp 4256 89
imp 4251 4257
imp 4258 89
= 25 2430
imp 4249 4260
imp 4255 196
imp 4262 89
imp 4261 4263
imp 4264 89
imp 4265 109
imp 4259 4266
all 4267
all 4268
spec 2326 739 2703
spec 4269 51 4270
spec 4245 1 4271
spec 4236 5 4272
mp 2341 4273 2703
mp 4228 4274 2703
subst 4221 1 5 4275 2703
intro 4276
mp 2378 4277 4143
intro 4278
mp 2341 4279 4151
intro 4280
mp 2381 4281 2703
mp 4199 2703 4282
intro 4283
gen 4284
mp 2383 2703 4285
intro 4286
dne 4287
intro 4288
intro 4289
gen 4290
gen 4291
gen 4292
gen 4293
mp 2390 4168 4294
intro 4295
imp 137 89
= 18 25
+ 1 117
= 4299 13
= 117 5
imp 4300 4301
all 4302
spec 46 5 2703
spec 4303 1 4304
spec 44 17 4305
= 2265 1
= 1 140
mp 2317 2703 2703
intro 4309
intro 4310
mp 2320 2703 4311
intro 4312
dne 4313
imp 2542 89
= 8 384
imp 4316 89
all 4317
imp 4318 89
imp 4315 4319
spec 211 117 2703
spec 4320 17 4321
mp 4297 4322 2703
mp 1775 4314 4323
refl 25
law 4325
subst 4308 25 117 4324 4326
mp 2312 2703 2703
intro 4328
intro 4329
mp 2315 2703 4330
intro 4331
dne 4332
mp 1775 4333 4323
subst 4307 117 25 4327 4334
mp 4298 4306 4335
mp 109 2703 4336
intro 4337
mp 2318 2703 2703
intro 4339
intro 4340
mp 2320 2703 4341
intro 4342
dne 4343
mp 137 4344 2703
subst 2714 1 0 4345 2718
mp 2313 2703 2703
intro 4347
intro 4348
mp 2315 2703 4349
intro 4350
dne 4351
mp 137 4352 2703
subst 3638 0 1 4346 4353
mp 109 2703 4354
intro 4355
mp 4297 4338 4356
intro 4357
dne 4358
intro 4359
intro 4360
gen 4361
gen 4362
gen 4363
gen 4364
mp 2327 4296 4365
intro 4366
imp 2266 89
all 4368
imp 4369 89
= 236 18
imp 4370 4371
+ 2265 1
= 4373 51
imp 4374 89
all 4375
imp 4376 89
imp 4377 196
imp 4378 89
imp 4372 4379
imp 4380 89
imp 4381 89
all 4382
= 25 739
imp 4384 89
all 4385
imp 4386 89
= 8 2265
imp 4387 4388
= 2268 17
imp 4390 89
all 4391
imp 4392 89
imp 4393 196
imp 4394 89
imp 4389 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
spec 2259 8 2703
spec 4400 51 4401
imp 2418 89
all 4403
imp 4404 89
imp 960 196
= 1776 384
imp 814 1853
imp 4408 89
imp 4409 89
imp 4407 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 122 4424
imp 4425 89
imp 4406 4426
imp 4427 89
imp 4428 89
all 4429
spec 2046 1 2703
spec 2045 5 4431
imp 3193 89
spec 3192 1 2703
= 4222 2265
imp 2264 4435
imp 2272 1466
imp 4437 89
imp 4436 4438
imp 4439 89
imp 4440 4429
imp 4441 89
spec 2416 5 2703
mp 4440 2703 2703
mp 4428 4444 2703
intro 4445
mp 4442 4443 4446
intro 4447
mp 2418 4434 4448
intro 4449
mp 4433 2703 4450
intro 4451
gen 4452
mp 4430 4432 4453
intro 4454
dne 4455
mp 4405 2703 4456
intro 4457
gen 4458
mp 4383 4402 4459
intro 4460
dne 4461
gen 4462
gen 4463
mp 2310 4367 4464
intro 4465
imp 292 284
spec 211 5 2703
spec 4467 1 4468
mp 205 4469 2703
imp 2321 89
all 4471
imp 4472 89
spec 4471 1 2703
intro 2703
mp 2251 2703 4475
mp 122 2703 2703
intro 4477
dne 4478
intro 4479
mp 2252 4476 4480
intro 4481
mp 2255 4474 4482
intro 4483
mp 4473 2703 4484
intro 4485
gen 4486
mp 208 4470 4487
intro 4488
dne 4489
mp 2258 2703 4490
intro 4491
+ 1 0
= 4493 5
imp 209 4494
imp 113 737
imp 4496 89
imp 4495 4497
imp 4498 89
spec 2256 0 2703
+ 5 0
= 4501 1
spec 219 1 2703
spec 218 5 4503
mp 209 4504 2703
mp 113 4505 2703
add0 1
law 4507
subst 4502 1 5 4506 4508
intro 4509
mp 4495 2703 4510
intro 2964
mp 4496 4511 4512
intro 4513
mp 4499 4500 4514
intro 4515
mp 2258 2703 4516
intro 4517
mp 205 4492 4518
intro 4519
dne 4520
gen 4521
gen 4522
mp 2260 4466 4523
intro 4524
imp 2134 89
all 4526
= 2144 17
imp 4528 89
all 4529
imp 4530 89
imp 4531 196
= 25 532
imp 4533 89
all 4534
imp 4535 89
= 1038 815
imp 2180 1740
imp 4538 89
imp 4539 89
imp 4537 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4536 4554
imp 4555 89
imp 4532 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
spec 2046 117 2703
spec 4561 17 4562
imp 2072 3223
imp 4564 89
imp 4565 89
imp 1099 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 2838 2074
imp 4575 89
imp 4576 89
imp 1825 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 2228 3290
imp 3289 4586
imp 4585 4587
= 2853 710
imp 4589 89
all 4590
imp 4591 89
imp 4592 196
= 3025 815
imp 4594 89
all 4595
imp 4596 89
= 3030 1161
imp 3055 1623
imp 4599 89
imp 4600 89
imp 2899 4601
imp 4602 89
imp 4603 89
imp 4598 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4597 4618
imp 4619 89
imp 4593 4620
imp 4621 89
imp 4622 3376
imp 4623 89
imp 4624 89
imp 1543 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 2072 3222
imp 1099 4634
imp 4633 4635
all 4636
+ 1516 1
= 4638 815
imp 4639 89
all 4640
imp 4641 89
imp 4642 196
= 3314 758
imp 4644 89
all 4645
imp 4646 89
= 3319 1124
= 786 3429
imp 4649 89
all 4650
imp 4651 89
+ 3434 384
= 17 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4652 4658
imp 4659 89
imp 4660 89
imp 3426 4661
imp 4662 89
imp 4663 89
imp 757 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 3344 1623
imp 4673 89
imp 4674 89
imp 4672 4675
imp 4676 89
imp 4677 89
imp 4648 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4647 4692
imp 4693 89
imp 4643 4694
imp 4695 89
imp 4696 2074
imp 4697 89
imp 4698 89
imp 2204 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 2838 2135
imp 1825 4708
imp 4707 4709
all 4710
all 4711
+ 1481 1
= 4713 532
imp 4714 89
all 4715
imp 4716 89
imp 4717 196
= 1109 1040
imp 4719 89
all 4720
imp 4721 89
= 1114 1153
v n19
= 174 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 782
all 4729
all 4730
s 2864
* 4732 5
s 4733
= 786 4734
imp 4735 89
all 4736
imp 4737 89
* 1 4734
+ 4739 384
= 17 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4738 4745
imp 4746 89
imp 4747 89
imp 4731 4748
imp 4749 89
imp 4750 89
imp 757 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 2051
imp 4760 89
imp 4761 89
imp 4723 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4722 4776
imp 4777 89
imp 4718 4778
imp 4779 89
imp 4780 2074
imp 4781 89
imp 4782 89
imp 1099 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
= 2853 132
imp 4792 89
all 4793
imp 4794 89
imp 4795 196
= 133 815
imp 4797 89
all 4798
imp 4799 89
= 1472 1161
imp 2899 2113
imp 4802 89
imp 4803 89
imp 4801 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4800 4818
imp 4819 89
imp 4796 4820
imp 4821 89
imp 4822 2135
imp 2109 4823
imp 4791 4824
all 4825
all 4826
all 4827
spec 2142 132 2703
spec 4828 117 4829
spec 4712 5 4830
spec 4637 17 4831
spec 4588 1 4832
mp 4574 4833 2703
mp 2754 4834 2703
mp 2134 4835 2703
subst 3221 5 70 4836 3567
mp 2241 3220 4837
intro 4838
mp 262 2703 4839
intro 4840
gen 4841
mp 4527 4563 4842
intro 4843
dne 4844
intro 4845
intro 4846
gen 4847
gen 4848
gen 4849
gen 4850
mp 2250 4525 4851
intro 4852
imp 1106 2346
imp 1189 2354
imp 4855 89
imp 4856 89
imp 1152 4857
imp 4858 89
imp 4859 89
imp 1115 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 1113 4874
imp 4875 89
imp 4854 4876
imp 4877 89
imp 2772 1466
imp 2814 2480
imp 4880 89
imp 4881 89
imp 2778 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 2777 4896
imp 4897 89
imp 4879 4898
imp 4899 89
imp 2838 109
imp 4900 4901
imp 4592 1466
imp 2899 3058
imp 4904 89
imp 4905 89
imp 4598 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4597 4920
imp 4921 89
imp 4903 4922
imp 4923 89
imp 4622 109
imp 4924 4925
all 4926
= 4638 117
imp 4928 89
all 4929
imp 4930 89
imp 4931 1466
= 118 758
imp 4933 89
all 4934
imp 4935 89
= 1776 1124
imp 4672 1828
imp 4938 89
imp 4939 89
imp 4937 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4936 4954
imp 4955 89
imp 4932 4956
imp 4957 89
imp 4931 196
imp 4672 1853
imp 4960 89
imp 4961 89
imp 4937 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4936 4976
imp 4977 89
imp 4959 4978
imp 4979 89
imp 4980 109
imp 4958 4981
all 4982
all 4983
spec 1879 532 2703
spec 4984 384 4985
spec 4927 1 4986
spec 4902 17 4987
mp 2072 4988 2703
mp 4878 4989 2703
subst 2714 1 17 4990 2718
subst 3675 17 1 4991 3818
subst 3589 117 5 3673 4992
subst 3587 59 368 4993 2703
intro 4994
mp 2075 2703 3825
intro 4996
dne 4997
mp 2073 4995 4998
intro 4999
mp 2072 2703 2703
intro 5001
intro 5002
mp 2075 2703 5003
intro 5004
dne 5005
mp 2072 5000 5006
intro 5007
mp 2076 2703 2703
intro 5009
intro 5010
mp 2078 2703 5011
intro 5012
dne 5013
mp 2076 5008 5014
intro 5015
mp 2078 2703 3849
intro 5017
dne 5018
mp 1099 5016 5019
intro 5020
mp 2079 5021 2703
mp 3586 2703 5022
intro 5023
gen 5024
mp 2081 2703 5025
intro 5026
dne 5027
mp 3585 2703 5028
intro 5029
gen 5030
mp 2084 2703 5031
intro 5032
dne 5033
intro 5034
intro 5035
intro 5036
gen 5037
gen 5038
gen 5039
gen 5040
gen 5041
mp 2143 4853 5042
intro 5043
s 303
+ 5045 1
= 5046 17
imp 5047 89
all 5048
imp 5049 89
imp 5050 196
= 25 303
imp 5052 89
all 5053
imp 5054 89
= 1038 858
= 786 1928
imp 5057 89
all 5058
imp 5059 89
+ 1933 384
= 17 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5060 5066
imp 5067 89
imp 5068 89
imp 1925 5069
imp 5070 89
imp 5071 89
imp 757 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 1740
imp 5081 89
imp 5082 89
imp 5056 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5055 5097
imp 5098 89
imp 5051 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
all 5104
imp 2046 5105
all 5106
imp 245 196
= 25 0
imp 5109 89
all 5110
imp 5111 89
= 1038 0
= 786 744
imp 5114 89
all 5115
imp 5116 89
+ 749 384
= 17 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5117 5123
imp 5124 89
imp 5125 89
imp 925 5126
imp 5127 89
imp 5128 89
imp 757 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 1740
imp 5138 89
imp 5139 89
imp 5113 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5112 5154
imp 5155 89
imp 5108 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
all 5161
ind 2046
imp 249 737
imp 221 89
all 5165
imp 5166 89
= 739 0
imp 5137 894
imp 5169 89
imp 5170 89
imp 5168 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5167 5185
imp 5186 89
imp 5164 5187
imp 5188 89
spec 5159 0 2703
imp 249 5189
spec 917 0 2703
spec 5191 1 5192
spec 2958 1 2959
spec 102 1 2703
mp 102 5194 5195
subst 196 0 1 2703 2964
mp 196 2703 5197
intro 5198
mp 2956 5196 5199
mp 249 5193 5200
mp 5189 5190 5201
intro 5202
mp 5161 2703 5203
intro 5204
imp 249 1236
imp 5137 1885
imp 5207 89
imp 5208 89
imp 5168 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5167 5223
imp 5224 89
imp 5206 5225
imp 5226 89
spec 5159 51 2703
subst 2714 1 0 2703 2718
spec 1317 0 2703
subst 5227 0 1 5229 5230
mp 5227 5228 5231
intro 5232
mp 5161 2703 5233
intro 5234
mp 197 5205 5235
intro 5236
dne 5237
gen 5238
mp 5162 5163 5239
spec 203 1 2703
mp 197 5241 2703
= 1978 117
imp 5243 89
all 5244
imp 5245 89
imp 5246 196
= 118 581
imp 5248 89
all 5249
imp 5250 89
= 1776 823
imp 2012 1853
imp 5253 89
imp 5254 89
imp 5252 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5251 5269
imp 5270 89
imp 5247 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
= 582 17
imp 5277 89
all 5278
imp 5279 89
imp 5280 196
= 25 132
imp 5282 89
all 5283
imp 5284 89
= 1038 539
imp 1801 1740
imp 5287 89
imp 5288 89
imp 5286 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5285 5303
imp 5304 89
imp 5281 5305
imp 5306 89
imp 5307 89
all 5308
= 786 17
imp 5310 89
all 5311
imp 5312 89
imp 5313 196
= 25 384
imp 5315 89
all 5316
imp 5317 89
= 1038 710
imp 1508 1740
imp 5320 89
imp 5321 89
imp 5319 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5318 5336
imp 5337 89
imp 5314 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
spec 5343 1 2703
= 1649 132
imp 5345 89
all 5346
imp 5347 89
imp 5348 196
= 133 583
imp 5350 89
all 5351
imp 5352 89
= 1472 787
imp 1690 2113
imp 5355 89
imp 5356 89
imp 5354 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5353 5371
imp 5372 89
imp 5349 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
= 786 303
imp 5379 89
all 5380
imp 5381 89
imp 5382 196
= 685 384
imp 5384 89
all 5385
imp 5386 89
= 1917 710
imp 1508 1956
imp 5389 89
imp 5390 89
imp 5388 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5387 5405
imp 5406 89
imp 5383 5407
imp 5408 89
imp 5409 89
all 5410
spec 4561 6 2703
s 858
+ 5413 1
= 5414 384
imp 5415 89
all 5416
imp 5417 89
imp 5418 196
= 2150 858
imp 5420 89
all 5421
imp 5422 89
= 2155 1048
= 174 2787
imp 5425 89
all 5426
imp 5427 89
imp 5428 782
all 5429
all 5430
s 1162
* 5432 5
s 5433
= 786 5434
imp 5435 89
all 5436
imp 5437 89
* 1 5434
+ 5439 384
= 17 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5438 5445
imp 5446 89
imp 5447 89
imp 5431 5448
imp 5449 89
imp 5450 89
imp 757 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 2207
imp 5460 89
imp 5461 89
imp 5424 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5423 5476
imp 5477 89
imp 5419 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5348 221
imp 1543 1697
imp 5485 89
imp 5486 89
imp 1690 5487
imp 5488 89
imp 5489 89
imp 5354 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5353 5504
imp 5505 89
imp 5484 5506
imp 5507 89
spec 5481 8 2703
= 5414 5
imp 5510 89
all 5511
imp 5512 89
= 18 0
imp 5513 5514
= 8 858
imp 5516 89
all 5517
imp 5518 89
= 739 1048
* 59 2519
= 5521 17
imp 5522 89
imp 885 5523
imp 5524 89
imp 5525 89
imp 850 5526
imp 5527 89
imp 5528 89
imp 5459 5529
imp 5530 89
imp 5531 89
imp 5520 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5519 5546
imp 5547 89
imp 5515 5548
imp 5549 89
= 1 132
refl 117
law 5552
subst 5551 117 173 2703 5553
= 786 117
imp 5555 89
all 5556
imp 5557 89
imp 5558 1466
= 118 384
imp 5560 89
all 5561
imp 5562 89
= 1776 710
imp 1508 1828
imp 5565 89
imp 5566 89
imp 5564 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5563 5581
imp 5582 89
imp 5559 5583
imp 5584 89
= 2144 132
imp 5586 89
all 5587
imp 5588 89
imp 5589 2346
= 133 532
imp 5591 89
all 5592
imp 5593 89
= 1472 815
imp 2180 2357
imp 5596 89
imp 5597 89
imp 5595 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5594 5612
imp 5613 89
imp 5590 5614
imp 5615 89
= 2144 581
imp 5617 89
all 5618
imp 5619 89
imp 5620 196
= 582 532
imp 5622 89
all 5623
imp 5624 89
= 1583 815
imp 2180 1626
imp 5627 89
imp 5628 89
imp 5626 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5625 5643
imp 5644 89
imp 5621 5645
imp 5646 89
= 5414 581
imp 5648 89
all 5649
imp 5650 89
imp 5651 5109
= 582 858
imp 5653 89
all 5654
imp 5655 89
= 1583 1048
+ 532 132
* 59 5658
= 5659 17
imp 5660 89
imp 885 5661
imp 5662 89
imp 5663 89
imp 1619 5664
imp 5665 89
imp 5666 89
imp 5459 5667
imp 5668 89
imp 5669 89
imp 5657 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5656 5684
imp 5685 89
imp 5652 5686
imp 5687 89
imp 5647 5688
imp 5616 5689
= 1102 384
imp 5691 89
all 5692
imp 5693 89
imp 5694 1466
= 2150 539
imp 5696 89
all 5697
imp 5698 89
= 2155 758
imp 1152 2546
imp 5701 89
imp 5702 89
imp 5700 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5699 5717
imp 5718 89
imp 5695 5719
imp 5720 89
= 1102 583
imp 5722 89
all 5723
imp 5724 89
imp 5725 196
= 786 539
imp 5727 89
all 5728
imp 5729 89
+ 787 117
= 5731 758
= 582 1665
imp 5733 89
all 5734
imp 5735 89
+ 1670 132
= 17 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5736 5742
imp 5743 89
imp 5744 89
imp 1662 5745
imp 5746 89
imp 5747 89
imp 757 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 1623
imp 5757 89
imp 5758 89
imp 1152 5759
imp 5760 89
imp 5761 89
imp 5732 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5730 5776
imp 5777 89
imp 5726 5778
imp 5779 89
s 823
+ 5781 1
= 5782 583
imp 5783 89
all 5784
imp 5785 89
imp 5786 221
= 786 823
imp 5788 89
all 5789
imp 5790 89
= 5731 1516
= 174 2872
imp 5793 89
all 5794
imp 5795 89
imp 5796 782
all 5797
all 5798
s 1125
* 5800 5
s 5801
= 786 5802
imp 5803 89
all 5804
imp 5805 89
* 1 5802
+ 5807 384
= 17 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5806 5813
imp 5814 89
imp 5815 89
imp 5799 5816
imp 5817 89
imp 5818 89
imp 757 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5756 1697
imp 5828 89
imp 5829 89
imp 5827 5830
imp 5831 89
imp 5832 89
imp 5792 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5791 5847
imp 5848 89
imp 5787 5849
imp 5850 89
imp 5780 5851
imp 5721 5852
all 5853
= 2768 117
imp 5855 89
all 5856
imp 5857 89
imp 5858 1466
= 118 710
imp 5860 89
all 5861
imp 5862 89
= 1776 1040
imp 2814 1828
imp 5865 89
imp 5866 89
imp 5864 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5863 5881
imp 5882 89
imp 5859 5883
imp 5884 89
= 2768 303
imp 5886 89
all 5887
imp 5888 89
imp 5889 196
= 685 710
imp 5891 89
all 5892
imp 5893 89
= 1917 1040
imp 2814 1956
imp 5896 89
imp 5897 89
imp 5895 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5894 5912
imp 5913 89
imp 5890 5914
imp 5915 89
s 787
+ 5917 1
= 5918 303
imp 5919 89
all 5920
imp 5921 89
imp 5922 221
= 685 787
imp 5924 89
all 5925
imp 5926 89
= 1917 1481
= 174 3427
imp 5929 89
all 5930
imp 5931 89
imp 5932 782
all 5933
all 5934
s 2787
* 5936 5
s 5937
= 786 5938
imp 5939 89
all 5940
imp 5941 89
* 1 5938
+ 5943 384
= 17 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5942 5949
imp 5950 89
imp 5951 89
imp 5935 5952
imp 5953 89
imp 5954 89
imp 757 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 2015
imp 5964 89
imp 5965 89
imp 5928 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5927 5980
imp 5981 89
imp 5923 5982
imp 5983 89
imp 5916 5984
imp 5885 5985
all 5986
all 5987
spec 2041 132 2703
spec 5988 17 5989
spec 5854 5 5990
spec 5690 1 5991
mp 5585 5992 2703
mp 5409 5993 2703
subst 5550 173 117 5554 5994
mp 5508 5509 5995
intro 5996
mp 5483 2703 5997
intro 5998
gen 5999
mp 5411 5412 6000
intro 6001
dne 6002
mp 5378 2703 6003
intro 6004
gen 6005
mp 5309 5344 6006
intro 6007
dne 6008
mp 5276 2703 6009
intro 6010
gen 6011
mp 201 5242 6012
intro 6013
dne 6014
mp 5104 2703 6015
intro 6016
+ 766 1
= 6018 5
imp 6019 89
all 6020
imp 6021 89
imp 6022 1236
= 8 173
imp 6024 89
all 6025
imp 6026 89
= 739 583
= 174 1516
imp 6029 89
all 6030
imp 6031 89
imp 6032 782
all 6033
all 6034
* 5917 5
s 6036
= 786 6037
imp 6038 89
all 6039
imp 6040 89
* 1 6037
+ 6042 384
= 17 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6041 6048
imp 6049 89
imp 6050 89
imp 6035 6051
imp 6052 89
imp 6053 89
imp 757 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 1885
imp 6063 89
imp 6064 89
imp 6028 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6027 6079
imp 6080 89
imp 6023 6081
imp 6082 89
spec 5102 51 2703
= 5046 5
imp 6085 89
all 6086
imp 6087 89
imp 6088 1236
= 8 303
imp 6090 89
all 6091
imp 6092 89
= 739 858
imp 5080 1885
imp 6095 89
imp 6096 89
imp 6094 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6093 6111
imp 6112 89
imp 6089 6113
imp 6114 89
spec 1317 6 2703
subst 6115 0 1 5229 6116
mp 6083 6084 6117
intro 6118
mp 5104 2703 6119
intro 6120
mp 197 6017 6121
intro 6122
dne 6123
gen 6124
intro 6125
gen 6126
mp 5107 5240 6127
mp 2047 5044 6128
intro 6129
imp 1770 89
= 117 17
imp 6132 89
= 17 117
imp 6134 89
imp 3930 89
= 582 5
imp 6137 89
all 6138
imp 6139 89
imp 6136 6140
imp 655 6141
spec 215 17 2703
spec 6142 117 6143
= 786 5
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6149 4319
spec 1321 117 2703
spec 6150 17 6151
mp 6131 6152 2703
mp 1775 6144 6153
= 1 117
refl 17
law 6156
subst 6155 17 117 2703 6157
mp 6132 2703 6158
intro 6159
mp 6135 6154 6160
imp 1653 5514
imp 1619 5526
imp 6163 89
imp 6164 89
imp 1690 6165
imp 6166 89
imp 6167 89
imp 1655 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 587 6182
imp 6183 89
imp 6162 6184
imp 6185 89
imp 1577 1466
imp 1619 1549
imp 6188 89
imp 6189 89
imp 1508 6190
imp 6191 89
imp 6192 89
imp 1584 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 1582 6207
imp 6208 89
imp 6187 6209
imp 6210 89
imp 1465 2346
imp 1508 2357
imp 6213 89
imp 6214 89
imp 1473 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 1471 6229
imp 6230 89
imp 6212 6231
imp 6232 89
+ 581 5
= 6234 384
imp 2148 2652
imp 2180 3886
imp 6237 89
imp 6238 89
imp 2156 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 2154 6253
imp 6254 89
imp 6236 6255
imp 6256 89
= 2144 583
imp 6258 89
all 6259
imp 6260 89
imp 6261 196
= 786 532
imp 6263 89
all 6264
imp 6265 89
= 5731 815
imp 2180 5759
imp 6268 89
imp 6269 89
imp 6267 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6266 6284
imp 6285 89
imp 6262 6286
imp 6287 89
= 5414 583
imp 6289 89
all 6290
imp 6291 89
= 118 0
imp 6292 6293
= 786 858
imp 6295 89
all 6296
imp 6297 89
= 5731 1048
+ 539 132
* 59 6300
= 6301 17
imp 6302 89
imp 885 6303
imp 6304 89
imp 6305 89
imp 5756 6306
imp 6307 89
imp 6308 89
imp 5459 6309
imp 6310 89
imp 6311 89
imp 6299 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6298 6326
imp 6327 89
imp 6294 6328
imp 6329 89
imp 6288 6330
imp 6257 6331
imp 6235 6332
+ 583 17
= 6334 532
imp 1106 1466
imp 1152 2607
imp 6337 89
imp 6338 89
imp 1115 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 1113 6353
imp 6354 89
imp 6336 6355
imp 6356 89
= 1102 858
imp 6358 89
all 6359
imp 6360 89
imp 6361 196
= 2144 539
imp 6363 89
all 6364
imp 6365 89
+ 1048 117
= 6367 758
= 582 5434
imp 6369 89
all 6370
imp 6371 89
+ 5439 132
= 17 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6372 6378
imp 6379 89
imp 6380 89
imp 5431 6381
imp 6382 89
imp 6383 89
imp 757 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 1623
imp 6393 89
imp 6394 89
imp 1152 6395
imp 6396 89
imp 6397 89
imp 6368 6398
imp 6399 89
imp 6400 89
all 6401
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
imp 6366 6412
imp 6413 89
imp 6362 6414
imp 6415 89
= 5782 858
imp 6417 89
all 6418
imp 6419 89
imp 6420 221
= 2144 823
imp 6422 89
all 6423
imp 6424 89
= 6367 1516
imp 6392 1697
imp 6427 89
imp 6428 89
imp 5827 6429
imp 6430 89
imp 6431 89
imp 6426 6432
imp 6433 89
imp 6434 89
all 6435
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
imp 6425 6446
imp 6447 89
imp 6421 6448
imp 6449 89
imp 6416 6450
imp 6357 6451
imp 6335 6452
all 6453
+ 858 17
= 6455 539
= 2768 823
imp 6457 89
all 6458
imp 6459 89
imp 6460 196
= 1102 710
imp 6462 89
all 6463
imp 6464 89
+ 1516 117
= 6466 1040
= 582 5802
imp 6468 89
all 6469
imp 6470 89
+ 5807 132
= 17 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6471 6477
imp 6478 89
imp 6479 89
imp 5799 6480
imp 6481 89
imp 6482 89
imp 757 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 1623
imp 6492 89
imp 6493 89
imp 2814 6494
imp 6495 89
imp 6496 89
imp 6467 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6465 6511
imp 6512 89
imp 6461 6513
imp 6514 89
= 5918 823
imp 6516 89
all 6517
imp 6518 89
imp 6519 221
= 1102 787
imp 6521 89
all 6522
imp 6523 89
= 6466 1481
imp 6491 1697
imp 6526 89
imp 6527 89
imp 5963 6528
imp 6529 89
imp 6530 89
imp 6525 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6524 6545
imp 6546 89
imp 6520 6547
imp 6548 89
imp 6515 6549
imp 4900 6550
imp 6456 6551
all 6552
all 6553
= 1460 710
imp 4795 1466
imp 2899 1552
imp 6557 89
imp 6558 89
imp 4801 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 4800 6573
imp 6574 89
imp 6556 6575
imp 6576 89
= 2853 581
imp 6578 89
all 6579
imp 6580 89
imp 6581 196
= 582 815
imp 6583 89
all 6584
imp 6585 89
= 1583 1161
imp 2899 1626
imp 6588 89
imp 6589 89
imp 6587 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6586 6604
imp 6605 89
imp 6582 6606
imp 6607 89
+ 1926 1
= 6609 581
imp 6610 89
all 6611
imp 6612 89
imp 6613 221
= 582 1048
imp 6615 89
all 6616
imp 6617 89
= 1583 1162
= 174 4732
imp 6620 89
all 6621
imp 6622 89
imp 6623 782
all 6624
all 6625
s 2872
* 6627 5
s 6628
= 786 6629
imp 6630 89
all 6631
imp 6632 89
* 1 6629
+ 6634 384
= 17 6635
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 6633 6640
imp 6641 89
imp 6642 89
imp 6626 6643
imp 6644 89
imp 6645 89
imp 757 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 1700
imp 6655 89
imp 6656 89
imp 6619 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6618 6671
imp 6672 89
imp 6614 6673
imp 6674 89
imp 6608 6675
imp 6577 6676
imp 6555 6677
all 6678
all 6679
all 6680
spec 1728 132 2703
spec 6681 117 6682
spec 6554 1 6683
spec 6454 17 6684
spec 6333 5 6685
mp 1913 6686 2703
mp 6233 6687 2703
mp 6211 6688 2703
mp 6186 2703 6689
intro 6690
gen 6691
mp 1915 6161 6692
intro 6693
dne 6694
mp 2036 2703 6695
intro 6696
imp 1653 196
imp 1690 1626
imp 6699 89
imp 6700 89
imp 1655 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 587 6715
imp 6716 89
imp 6698 6717
imp 6718 89
= 1 18
= 13 51
= 685 117
imp 6722 89
all 6723
imp 6724 89
imp 6725 1236
= 118 117
imp 6727 89
all 6728
imp 6729 89
= 1776 532
imp 1825 1293
imp 6732 89
imp 6733 89
imp 1075 6734
imp 6735 89
imp 6736 89
imp 6731 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6730 6751
imp 6752 89
imp 6726 6753
imp 6754 89
imp 6725 1466
imp 1075 1828
imp 6757 89
imp 6758 89
imp 6731 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6730 6773
imp 6774 89
imp 6756 6775
imp 6776 89
= 582 132
imp 6778 89
all 6779
imp 6780 89
imp 6781 2346
= 133 132
imp 6783 89
all 6784
imp 6785 89
= 1472 539
imp 1801 2357
imp 6788 89
imp 6789 89
imp 6787 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6786 6804
imp 6805 89
imp 6782 6806
imp 6807 89
imp 6781 196
imp 1801 2113
imp 6810 89
imp 6811 89
imp 6787 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6786 6826
imp 6827 89
imp 6809 6828
imp 6829 89
imp 6830 3638
imp 6808 6831
= 786 384
imp 6833 89
all 6834
imp 6835 89
imp 6836 1466
= 2150 384
imp 6838 89
all 6839
imp 6840 89
= 2155 710
imp 1508 2546
imp 6843 89
imp 6844 89
imp 6842 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6841 6859
imp 6860 89
imp 6837 6861
imp 6862 89
imp 6836 196
imp 1508 2207
imp 6865 89
imp 6866 89
imp 6842 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6841 6881
imp 6882 89
imp 6864 6883
imp 6884 89
imp 6885 109
imp 6863 6886
all 6887
= 2144 117
imp 6889 89
all 6890
imp 6891 89
imp 6892 1466
= 118 532
imp 6894 89
all 6895
imp 6896 89
= 1776 815
imp 2180 1828
imp 6899 89
imp 6900 89
imp 6898 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6897 6915
imp 6916 89
imp 6893 6917
imp 6918 89
imp 6892 196
imp 2180 1853
imp 6921 89
imp 6922 89
imp 6898 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6897 6937
imp 6938 89
imp 6920 6939
imp 6940 89
imp 6941 109
imp 6919 6942
all 6943
all 6944
spec 1879 17 2703
spec 6945 17 6946
spec 6888 5 6947
spec 6832 51 6948
subst 2378 117 17 2703 2703
mp 6777 6949 6950
spec 1906 17 2703
mp 6755 6951 6952
subst 3221 5 51 6953 3567
= 236 51
imp 1647 196
imp 1577 6956
imp 4558 196
imp 4531 6958
all 6959
spec 1765 117 2703
spec 6960 173 6961
spec 6957 1 6962
= 7 581
imp 6964 89
all 6965
imp 6966 89
subst 5551 117 17 2703 5553
spec 97 173 2703
subst 6967 17 117 6968 6969
mp 1911 6963 6970
mp 1977 6971 2703
subst 2714 1 0 6972 2718
add0 51
law 6974
subst 6955 0 1 6973 6975
subst 6721 51 5 6954 6976
refl 8
law 6978
subst 6720 8 51 6977 6979
imp 6967 1236
= 1583 132
imp 1619 1293
imp 6983 89
imp 6984 89
imp 1263 6985
imp 6986 89
imp 6987 89
imp 6982 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 6140 7002
imp 7003 89
imp 6981 7004
imp 7005 89
= 303 198
refl 173
law 7008
subst 7007 17 117 6968 7009
spec 1906 173 2703
subst 7006 173 303 7010 7011
subst 6719 51 8 6980 7012
mp 2036 2703 7013
intro 7014
mp 6133 6697 7015
intro 7016
dne 7017
mp 2036 2703 7018
intro 7019
= 13 0
imp 2134 196
imp 1465 7022
spec 6960 17 6961
spec 7023 5 7024
mp 1770 7025 2703
mp 1849 7026 2703
subst 3221 5 0 7027 3567
= 2 0
= 118 303
imp 7030 89
all 7031
imp 7032 89
imp 655 6148
imp 1465 7034
= 2144 5
imp 7036 89
all 7037
imp 7038 89
imp 113 7039
imp 4531 7040
all 7041
spec 130 303 2703
spec 7042 17 7043
spec 7035 173 7044
mp 1770 7045 2703
spec 107 17 2703
mp 7033 7046 7047
mp 1911 6963 7048
mp 1977 7049 2703
subst 2714 1 0 7050 2718
add0 0
law 7052
subst 7029 0 1 7051 7053
subst 7021 0 5 7028 7054
subst 6720 8 0 7055 6979
= 1649 5
imp 7057 89
all 7058
imp 7059 89
imp 7060 737
= 8 583
imp 7062 89
all 7063
imp 7064 89
= 739 787
imp 1690 894
imp 7067 89
imp 7068 89
imp 7066 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7065 7083
imp 7084 89
imp 7061 7085
imp 7086 89
imp 7060 7087
spec 917 303 2703
spec 7088 173 7089
= 1649 6
imp 7091 89
all 7092
imp 7093 89
imp 6148 7094
spec 180 303 2703
spec 7095 17 7096
mp 1770 7097 2703
mp 1982 7090 7098
subst 6719 0 8 7056 7099
mp 2036 2703 7100
intro 7101
mp 6131 7020 7102
intro 7103
dne 7104
intro 7105
intro 7106
gen 7107
gen 7108
gen 7109
gen 7110
mp 2042 6130 7111
intro 7112
spec 1036 1 2703
= 174 17
imp 7115 89
all 7116
imp 7117 89
imp 7118 1236
= 25 17
imp 7120 89
all 7121
imp 7122 89
= 1038 384
imp 1099 1293
imp 7125 89
imp 7126 89
imp 814 7127
imp 7128 89
imp 7129 89
imp 7124 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7123 7144
imp 7145 89
imp 7119 7146
imp 7147 89
* 52 51
= 7149 1
= 4501 5
+ 17 0
= 7152 17
= 1288 5
imp 7154 6755
imp 1346 7155
imp 1442 7156
imp 1442 7157
imp 7153 7158
+ 117 0
= 7160 117
imp 6781 1236
imp 1543 1293
imp 7163 89
imp 7164 89
imp 1801 7165
imp 7166 89
imp 7167 89
imp 6787 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 6786 7182
imp 7183 89
imp 7162 7184
imp 7185 89
imp 1289 7186
imp 1346 7187
imp 2109 7188
imp 2754 7189
imp 7161 7190
all 7191
+ 132 0
= 7193 132
imp 6836 1236
imp 2204 1293
imp 7196 89
imp 7197 89
imp 1508 7198
imp 7199 89
imp 7200 89
imp 6842 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 6841 7215
imp 7216 89
imp 7195 7217
imp 7218 89
imp 1289 7219
imp 1346 7220
imp 850 7221
imp 1263 7222
imp 7194 7223
all 7224
all 7225
= 2144 532
imp 7227 89
all 7228
imp 7229 89
imp 7230 1236
= 1109 532
imp 7232 89
all 7233
imp 7234 89
= 1114 815
imp 1189 1293
imp 7237 89
imp 7238 89
imp 2180 7239
imp 7240 89
imp 7241 89
imp 7236 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7235 7256
imp 7257 89
imp 7231 7258
imp 7259 89
imp 1289 7260
imp 885 7261
imp 1099 7262
imp 814 7263
imp 7124 7264
all 7265
all 7266
all 7267
= 1102 539
imp 7269 89
all 7270
imp 7271 89
imp 7272 1107
= 2447 539
imp 7274 89
all 7275
imp 7276 89
= 2452 758
imp 2477 1195
imp 7279 89
imp 7280 89
imp 1152 7281
imp 7282 89
imp 7283 89
imp 7278 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7277 7298
imp 7299 89
imp 7273 7300
imp 7301 89
imp 1101 7302
imp 885 7303
imp 1825 7304
imp 1075 7305
imp 6731 7306
all 7307
all 7308
all 7309
all 7310
= 2768 532
imp 7312 89
all 7313
imp 7314 89
imp 7315 1107
= 1109 710
imp 7317 89
all 7318
imp 7319 89
= 1114 1040
imp 2814 1198
imp 7322 89
imp 7323 89
imp 7321 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7320 7338
imp 7339 89
imp 7316 7340
imp 7341 89
imp 1101 7342
imp 885 7343
imp 1099 7344
imp 1801 7345
imp 5286 7346
all 7347
all 7348
all 7349
all 7350
all 7351
spec 1230 5 2703
spec 7352 5 7353
spec 7311 51 7354
spec 7268 0 7355
spec 7226 1 7356
spec 7192 1 7357
spec 7159 51 7358
add0 5
law 7360
mp 7151 7359 7361
mp 992 7362 2703
mp 992 7363 2703
mp 937 7364 2703
* 5 51
* 7366 51
= 7367 1
spec 53 1 2703
= 7367 52
refl 7149
law 7371
subst 7370 52 1 7369 7372
subst 7368 52 1 7369 7373
mp 7150 7365 7374
mp 7148 2703 7375
intro 7376
gen 7377
mp 1035 7114 7378
intro 7379
dne 7380
gen 7381
mp 1907 7113 7382
intro 7383
= 685 789
imp 7385 89
all 7386
imp 7387 89
+ 794 117
= 17 7389
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 7388 7394
imp 7395 89
imp 7396 89
imp 785 7397
imp 7398 89
imp 7399 89
imp 757 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
spec 1036 132 2703
= 132 117
imp 885 89
all 7413
spec 1036 17 2703
= 384 132
= 69 198
imp 7417 89
all 7418
spec 203 59 2703
= 0 59
imp 249 2956
spec 194 0 2703
spec 7422 59 7423
= 236 153
imp 7425 89
all 7426
imp 7427 89
imp 249 7428
imp 513 7429
spec 256 5 2703
spec 7430 1 7431
imp 3664 249
spec 1731 532 2703
spec 7433 5 7434
mp 1825 7435 2703
mp 245 7432 7436
= 685 825
imp 7438 89
all 7439
imp 7440 89
+ 830 117
= 17 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7441 7447
imp 7448 89
imp 7449 89
imp 822 7450
imp 7451 89
imp 7452 89
imp 757 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 249
spec 1731 117 2703
spec 7462 1 7463
mp 885 7464 2703
mp 249 7437 7465
mp 253 7424 7466
= 1 69
refl 59
law 7469
subst 7468 59 0 2703 7470
mp 7421 7467 7471
intro 7472
mp 90 7420 7473
= 532 384
* 532 198
* 384 198
= 7476 7477
* 539 198
= 7479 7476
= 539 532
imp 7480 7481
* 710 198
= 7483 226
= 710 5
imp 7484 7485
all 7486
spec 234 532 2703
spec 7487 384 7488
spec 7482 1 7489
* 539 1
* 532 1
= 7491 7492
* 539 368
= 7494 1
* 69 532
* 384 69
* 368 539
= 7498 1
= 132 1
* 69 384
* 368 532
= 7502 1
* 17 384
* 5 7504
* 532 368
= 1 7506
= 7506 1
* 5 17
* 384 7509
* 17 117
* 532 7511
= 7512 1
* 384 17
* 5 7514
* 532 117
* 17 7516
= 7517 70
* 1 532
= 7492 7519
spec 66 384 2703
spec 7520 17 7521
refl 7515
law 7523
subst 7518 7514 7504 7522 7524
* 5 384
* 7526 17
* 17 532
* 7528 1
* 17 7492
= 7529 7530
* 153 1
* 117 59
= 7532 7533
all 7534
spec 86 5 2703
spec 7535 384 7536
spec 7531 17 7537
* 384 5
* 7539 17
* 532 17
* 7541 117
* 1 117
= 7542 7543
spec 7520 5 7521
refl 7540
law 7546
subst 7544 7539 7526 7545 7547
= 1 7542
* 7541 1
* 532 70
= 7550 7551
* 539 5
* 7553 1
* 539 59
= 7554 7555
all 7556
spec 86 384 2703
spec 7557 5 7558
spec 7552 17 7559
subst 7549 7540 7510 7560 7547
subst 7513 7540 7527 7548 7561
subst 7513 7527 7515 7538 7562
subst 7513 7515 7505 7525 7563
= 7506 7492
= 258 7543
spec 66 17 2703
spec 7566 5 7567
refl 7497
law 7569
subst 7565 69 7509 7568 7570
subst 7508 7510 7505 7564 7571
subst 7507 7497 7505 7572 7570
* 7509 384
* 7511 1
* 17 258
= 7575 7576
spec 7535 17 7536
spec 7577 384 7578
= 7502 7519
refl 7501
law 7581
subst 7580 69 7509 7568 7582
subst 7503 7574 7505 7579 7583
subst 7503 7505 7497 7573 7584
= 1 7502
= 2144 1483
imp 7587 89
all 7588
imp 7589 89
+ 1488 532
= 17 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7590 7596
imp 7597 89
imp 7598 89
imp 1480 7599
imp 7600 89
imp 7601 89
imp 757 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
= 6300 710
= 384 0
imp 4592 7612
* 59 815
= 7614 17
imp 7615 89
imp 885 7616
imp 7617 89
imp 7618 89
imp 3055 7619
imp 7620 89
imp 7621 89
imp 2899 7622
imp 7623 89
imp 7624 89
imp 4598 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 4597 7639
imp 7640 89
imp 7613 7641
imp 7642 89
= 532 0
imp 4642 7644
* 59 758
= 7646 17
imp 7647 89
imp 885 7648
imp 7649 89
imp 7650 89
imp 3344 7651
imp 7652 89
imp 7653 89
imp 4672 7654
imp 7655 89
imp 7656 89
imp 4648 7657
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
imp 4647 7671
imp 7672 89
imp 7645 7673
imp 7674 89
+ 710 384
= 7676 815
= 1102 1164
imp 7678 89
all 7679
imp 7680 89
+ 1169 539
= 17 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7681 7687
imp 7688 89
imp 7689 89
imp 1160 7690
imp 7691 89
imp 7692 89
imp 757 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
* 258 532
= 7702 132
imp 7408 7703
imp 7610 7704
imp 7701 7705
imp 7677 7706
imp 7675 7707
= 4713 758
imp 7709 89
all 7710
imp 7711 89
= 539 0
imp 7712 7713
= 3412 1040
imp 7715 89
all 7716
imp 7717 89
= 3417 1153
* 59 1040
= 7720 17
imp 7721 89
imp 885 7722
imp 7723 89
imp 7724 89
imp 3454 7725
imp 7726 89
imp 7727 89
imp 4759 7728
imp 7729 89
imp 7730 89
imp 7719 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7718 7745
imp 7746 89
imp 7714 7747
imp 7748 89
+ 815 532
= 7750 758
= 2768 1127
imp 7752 89
all 7753
imp 7754 89
+ 1132 710
= 17 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 7755 7761
imp 7762 89
imp 7763 89
imp 1123 7764
imp 7765 89
imp 7766 89
imp 757 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
= 3677 384
imp 3637 7776
imp 1189 7777
imp 7775 7778
imp 7751 7779
imp 7749 7780
all 7781
+ 1162 1
= 7783 1040
imp 7784 89
all 7785
imp 7786 89
= 710 0
imp 7787 7788
+ 1040 1
= 7790 1161
imp 7791 89
all 7792
imp 7793 89
+ 1153 117
= 7795 1116
v n20
= 174 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 782
all 7802
all 7803
s 3419
* 7805 5
s 7806
= 786 7807
imp 7808 89
all 7809
imp 7810 89
* 1 7807
+ 7812 384
= 17 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7811 7818
imp 7819 89
imp 7820 89
imp 7804 7821
imp 7822 89
imp 7823 89
imp 757 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
= 582 4734
imp 7833 89
all 7834
imp 7835 89
+ 4739 132
= 17 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7836 7842
imp 7843 89
imp 7844 89
imp 4731 7845
imp 7846 89
imp 7847 89
imp 757 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
* 59 1161
= 7857 17
imp 7858 89
imp 885 7859
imp 7860 89
imp 7861 89
imp 7856 7862
imp 7863 89
imp 7864 89
imp 7832 7865
imp 7866 89
imp 7867 89
imp 7796 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7794 7882
imp 7883 89
imp 7789 7884
imp 7885 89
+ 758 539
= 7887 1040
imp 3664 1191
imp 2477 7889
imp 2814 7890
imp 7888 7891
imp 7886 7892
all 7893
all 7894
+ 1125 1
= 7896 1161
imp 7897 89
all 7898
imp 7899 89
= 815 0
imp 7900 7901
+ 1161 1
= 7903 1124
imp 7904 89
all 7905
imp 7906 89
+ 1116 117
= 7908 2779
v n21
= 174 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 782
all 7915
all 7916
s 4724
* 7918 5
s 7919
= 786 7920
imp 7921 89
all 7922
imp 7923 89
* 1 7920
+ 7925 384
= 17 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7924 7931
imp 7932 89
imp 7933 89
imp 7917 7934
imp 7935 89
imp 7936 89
imp 757 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
= 582 7807
imp 7946 89
all 7947
imp 7948 89
+ 7812 132
= 17 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7949 7955
imp 7956 89
imp 7957 89
imp 7804 7958
imp 7959 89
imp 7960 89
imp 757 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
* 59 1124
= 7970 17
imp 7971 89
imp 885 7972
imp 7973 89
imp 7974 89
imp 7969 7975
imp 7976 89
imp 7977 89
imp 7945 7978
imp 7979 89
imp 7980 89
imp 7909 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7907 7995
imp 7996 89
imp 7902 7997
imp 7998 89
imp 885 7615
imp 3055 8000
imp 2899 8001
imp 4598 8002
imp 7999 8003
all 8004
all 8005
all 8006
+ 2787 1
= 8008 1124
imp 8009 89
all 8010
imp 8011 89
imp 8012 1107
+ 1124 1
= 8014 1153
imp 8015 89
all 8016
imp 8017 89
+ 2779 117
= 8019 2864
v n22
= 174 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 782
all 8026
all 8027
s 7797
* 8029 5
s 8030
= 786 8031
imp 8032 89
all 8033
imp 8034 89
* 1 8031
+ 8036 384
= 17 8037
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 8035 8042
imp 8043 89
imp 8044 89
imp 8028 8045
imp 8046 89
imp 8047 89
imp 757 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
= 582 7920
imp 8057 89
all 8058
imp 8059 89
+ 7925 132
= 17 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8060 8066
imp 8067 89
imp 8068 89
imp 7917 8069
imp 8070 89
imp 8071 89
imp 757 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 1195
imp 8081 89
imp 8082 89
imp 8056 8083
imp 8084 89
imp 8085 89
imp 8020 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8018 8100
imp 8101 89
imp 8013 8102
imp 8103 89
imp 3344 1448
imp 4672 8105
imp 4648 8106
imp 8104 8107
all 8108
all 8109
all 8110
all 8111
+ 2872 1
= 8113 532
imp 8114 89
all 8115
imp 8116 89
imp 8117 1107
= 1109 1116
imp 8119 89
all 8120
imp 8121 89
= 1114 3419
v n23
= 174 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 782
all 8129
all 8130
s 7910
* 8132 5
s 8133
= 786 8134
imp 8135 89
all 8136
imp 8137 89
* 1 8134
+ 8139 384
= 17 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8138 8145
imp 8146 89
imp 8147 89
imp 8131 8148
imp 8149 89
imp 8150 89
imp 757 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 1198
imp 8160 89
imp 8161 89
imp 8123 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8122 8176
imp 8177 89
imp 8118 8178
imp 8179 89
= 1038 1153
imp 4759 1449
imp 8181 8182
imp 8180 8183
all 8184
all 8185
all 8186
all 8187
all 8188
spec 1458 710 2703
spec 8189 539 8190
spec 8112 384 8191
spec 8007 132 8192
spec 7895 117 8193
spec 7782 17 8194
spec 7708 5 8195
mp 7643 8196 2703
mp 7611 8197 2703
mp 7610 8198 2703
mp 1801 8199 2703
mp 850 8200 2703
subst 7586 7501 117 8201 7582
subst 7500 7501 7497 7585 8202
imp 4592 7644
imp 3055 7651
imp 8205 89
imp 8206 89
imp 2899 8207
imp 8208 89
imp 8209 89
imp 4598 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 4597 8224
imp 8225 89
imp 8204 8226
imp 8227 89
imp 4642 7713
imp 3344 7725
imp 8230 89
imp 8231 89
imp 4672 8232
imp 8233 89
imp 8234 89
imp 4648 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 4647 8249
imp 8250 89
imp 8229 8251
imp 8252 89
* 258 539
= 8254 132
imp 7408 8255
imp 7610 8256
imp 7701 8257
imp 7677 8258
imp 8253 8259
imp 7712 7788
imp 3454 7862
imp 8262 89
imp 8263 89
imp 4759 8264
imp 8265 89
imp 8266 89
imp 7719 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 7718 8281
imp 8282 89
imp 8261 8283
imp 8284 89
= 1190 384
imp 3637 8286
imp 1189 8287
imp 7775 8288
imp 7751 8289
imp 8285 8290
all 8291
imp 7787 7901
imp 7856 7975
imp 8294 89
imp 8295 89
imp 7832 8296
imp 8297 89
imp 8298 89
imp 7796 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 7794 8313
imp 8314 89
imp 8293 8315
imp 8316 89
imp 3664 7615
imp 2477 8318
imp 2814 8319
imp 7888 8320
imp 8317 8321
all 8322
all 8323
= 758 0
imp 7900 8325
* 59 1153
= 8327 17
imp 8328 89
imp 885 8329
imp 8330 89
imp 8331 89
imp 7969 8332
imp 8333 89
imp 8334 89
imp 7945 8335
imp 8336 89
imp 8337 89
imp 7909 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 7907 8352
imp 8353 89
imp 8326 8354
imp 8355 89
imp 885 7647
imp 3055 8357
imp 2899 8358
imp 4598 8359
imp 8356 8360
all 8361
all 8362
all 8363
spec 8112 532 8191
spec 8364 132 8365
spec 8324 117 8366
spec 8292 17 8367
spec 8260 5 8368
mp 8228 8369 2703
mp 7611 8370 2703
mp 7610 8371 2703
mp 1801 8372 2703
mp 850 8373 2703
subst 7499 117 7497 8203 8374
* 5 7528
= 1 7498
* 7509 532
spec 7577 532 7578
* 1 539
= 7498 8380
refl 7496
law 8382
subst 8381 69 7509 7568 8383
subst 7499 8378 8376 8379 8384
subst 8377 7496 8376 8385 8383
* 532 7509
* 539 7511
= 8388 1
* 5 7541
* 539 117
* 17 8391
= 8392 70
= 7491 8380
spec 66 532 2703
spec 8394 17 8395
refl 8390
law 8397
subst 8393 7541 7528 8396 8398
* 5 532
* 8400 17
* 17 539
* 8402 1
* 17 7491
= 8403 8404
spec 7535 532 7536
spec 8405 17 8406
* 532 5
* 8408 17
* 539 17
* 8410 117
= 8411 7543
spec 8394 5 8395
refl 8409
law 8414
subst 8412 8408 8400 8413 8415
= 1 8411
* 8410 1
* 539 70
= 8418 8419
* 710 5
* 8421 1
* 710 59
= 8422 8423
all 8424
spec 86 532 2703
spec 8425 5 8426
spec 8420 17 8427
subst 8417 8409 8387 8428 8415
subst 8389 8409 8401 8416 8429
subst 8389 8401 8390 8407 8430
subst 8389 8390 8376 8399 8431
= 7494 7491
* 532 69
refl 8434
law 8435
subst 8433 69 7509 7568 8436
subst 7495 8387 8376 8432 8437
subst 7495 8376 7496 8386 8438
subst 7495 7496 7497 8375 8439
subst 7493 69 198 2703 8440
mp 7478 7490 8441
mp 7475 2703 8442
intro 8443
gen 8444
mp 7419 7474 8445
intro 8446
dne 8447
mp 7416 2703 8448
intro 8449
gen 8450
mp 7414 7415 8451
intro 8452
dne 8453
mp 7412 2703 8454
intro 8455
gen 8456
mp 7410 7411 8457
intro 8458
dne 8459
mp 6132 2703 8460
intro 8461
gen 8462
mp 7410 7411 8463
intro 8464
dne 8465
mp 37 2703 8466
intro 8467
gen 8468
mp 1774 6153 8469
intro 8470
dne 8471
mp 109 2703 8472
intro 8473
spec 7023 1 7024
mp 1770 8475 2703
mp 1874 8476 2703
subst 2714 1 0 8477 2718
subst 3638 0 1 8478 7027
mp 109 2703 8479
intro 8480
mp 6131 8474 8481
intro 8482
dne 8483
intro 8484
intro 8485
gen 8486
gen 8487
gen 8488
gen 8489
mp 1880 7384 8490
intro 8491
mp 1737 2703 2703
intro 8493
intro 8494
mp 1760 2703 8495
intro 8496
dne 8497
mp 1736 8498 2703
intro 8499
intro 8500
gen 8501
gen 8502
gen 8503
mp 1766 8492 8504
intro 8505
imp 1373 249
all 8507
imp 1731 8508
all 8509
imp 1346 249
all 8511
ind 1731
spec 1348 1 2703
mp 1346 8514 2703
subst 2714 1 51 8515 2718
spec 240 0 2703
subst 249 51 1 8516 8517
intro 8518
gen 8519
mp 8512 8513 8520
= 174 823
imp 8522 89
all 8523
imp 8524 89
imp 8525 782
all 8526
all 8527
* 1648 5
s 8529
= 685 8530
imp 8531 89
all 8532
imp 8533 89
* 1 8530
+ 8535 117
= 17 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8534 8541
imp 8542 89
imp 8543 89
imp 8528 8544
imp 8545 89
imp 8546 89
imp 757 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
= 5 308
imp 8556 89
imp 885 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8555 8562
spec 1417 5 2703
spec 8563 1 8564
mp 1373 8565 2703
subst 3221 5 1408 2703 3567
= 236 303
imp 8568 89
all 8569
imp 8570 89
= 236 581
imp 8572 89
all 8573
imp 8574 89
= 236 588
imp 8576 89
all 8577
imp 8578 89
imp 249 8579
imp 8575 8580
spec 256 173 2703
spec 8581 1 8582
spec 240 17 2703
mp 8571 8583 8584
imp 885 249
spec 8586 1 2703
mp 1407 8587 2703
mp 249 8585 8588
subst 249 1408 5 8567 8589
intro 8590
mp 1409 2703 2703
intro 8592
intro 8593
mp 1411 2703 8594
intro 8595
dne 8596
mp 1409 8591 8597
intro 8598
mp 1407 2703 2703
intro 8600
intro 8601
mp 1411 2703 8602
intro 8603
dne 8604
mp 1407 8599 8605
intro 8606
mp 1412 8607 2703
mp 245 2703 8608
intro 8609
gen 8610
mp 1414 8566 8611
intro 8612
dne 8613
intro 8614
gen 8615
intro 8616
gen 8617
mp 8510 8521 8618
mp 1732 8506 8619
intro 8620
imp 6292 5514
imp 5756 5526
imp 8623 89
imp 8624 89
imp 5459 8625
imp 8626 89
imp 8627 89
imp 6299 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 6298 8642
imp 8643 89
imp 8622 8644
imp 8645 89
= 2265 0
imp 6420 8647
* 59 2430
= 8649 17
imp 8650 89
imp 885 8651
imp 8652 89
imp 8653 89
imp 6392 8654
imp 8655 89
imp 8656 89
imp 5827 8657
imp 8658 89
imp 8659 89
imp 6426 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 6425 8674
imp 8675 89
imp 8648 8676
imp 8677 89
imp 6519 5168
* 59 2425
= 8680 17
imp 8681 89
imp 885 8682
imp 8683 89
imp 8684 89
imp 6491 8685
imp 8686 89
imp 8687 89
imp 5963 8688
imp 8689 89
imp 8690 89
imp 6525 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 6524 8705
imp 8706 89
imp 8679 8707
imp 8708 89
* 583 1
* 859 8710
* 8711 739
* 823 17
= 8712 8713
* 787 117
s 8715
+ 8716 1
= 8717 6037
imp 8718 89
all 8719
imp 8720 89
+ 6042 8715
= 17 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8721 8727
imp 8728 89
imp 8729 89
imp 6035 8730
imp 8731 89
imp 8732 89
imp 757 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
* 1048 132
s 8742
+ 8743 1
= 8744 1928
imp 8745 89
all 8746
imp 8747 89
+ 1933 8742
= 17 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8748 8754
imp 8755 89
imp 8756 89
imp 1925 8757
imp 8758 89
imp 8759 89
imp 757 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
* 1516 384
s 8769
+ 8770 1
= 8771 1594
imp 8772 89
all 8773
imp 8774 89
+ 1599 8769
= 17 8776
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 8775 8781
imp 8782 89
imp 8783 89
imp 1591 8784
imp 8785 89
imp 8786 89
imp 757 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
+ 858 583
= 8796 823
+ 823 858
= 8798 787
* 1481 532
s 8800
+ 8801 1
= 8802 1665
imp 8803 89
all 8804
imp 8805 89
+ 1670 8800
= 17 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8806 8812
imp 8813 89
imp 8814 89
imp 1662 8815
imp 8816 89
imp 8817 89
imp 757 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
= 685 1928
imp 8827 89
all 8828
imp 8829 89
+ 1933 117
= 17 8831
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 8830 8836
imp 8837 89
imp 8838 89
imp 1925 8839
imp 8840 89
imp 8841 89
imp 757 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
* 8713 1
* 8851 1691
= 8852 8715
= 6609 787
imp 8854 89
all 8855
imp 8856 89
= 1691 0
imp 8857 8858
= 2768 1048
imp 8860 89
all 8861
imp 8862 89
+ 1481 117
= 8864 1162
= 582 5938
imp 8866 89
all 8867
imp 8868 89
+ 5943 132
= 17 8870
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 8869 8875
imp 8876 89
imp 8877 89
imp 5935 8878
imp 8879 89
imp 8880 89
imp 757 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
* 59 3235
= 8890 17
imp 8891 89
imp 885 8892
imp 8893 89
imp 8894 89
imp 8889 8895
imp 8896 89
imp 8897 89
imp 6654 8898
imp 8899 89
imp 8900 89
imp 8865 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8863 8915
imp 8916 89
imp 8859 8917
imp 8918 89
imp 8853 8919
imp 8850 8920
imp 8795 8921
imp 8826 8922
imp 8799 8923
+ 787 823
= 8925 1048
* 1162 539
s 8927
+ 8928 1
= 8929 5434
imp 8930 89
all 8931
imp 8932 89
+ 5439 8927
= 17 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8933 8939
imp 8940 89
imp 8941 89
imp 5431 8942
imp 8943 89
imp 8944 89
imp 757 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
= 685 1594
imp 8954 89
all 8955
imp 8956 89
+ 1599 117
= 17 8958
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
imp 8957 8963
imp 8964 89
imp 8965 89
imp 1591 8966
imp 8967 89
imp 8968 89
imp 757 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
= 5521 8742
+ 1592 1
= 8979 1048
imp 8980 89
all 8981
imp 8982 89
= 2519 0
imp 8983 8984
= 2853 1516
imp 8986 89
all 8987
imp 8988 89
+ 1162 117
= 8990 1125
= 174 7805
imp 8992 89
all 8993
imp 8994 89
imp 8995 782
all 8996
all 8997
s 3427
* 8999 5
s 9000
= 786 9001
imp 9002 89
all 9003
imp 9004 89
* 1 9001
+ 9006 384
= 17 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9005 9012
imp 9013 89
imp 9014 89
imp 8998 9015
imp 9016 89
imp 9017 89
imp 757 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
= 582 6629
imp 9027 89
all 9028
imp 9029 89
+ 6634 132
= 17 9031
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 9030 9036
imp 9037 89
imp 9038 89
imp 6626 9039
imp 9040 89
imp 9041 89
imp 757 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
* 59 3294
= 9051 17
imp 9052 89
imp 885 9053
imp 9054 89
imp 9055 89
imp 9050 9056
imp 9057 89
imp 9058 89
imp 9026 9059
imp 9060 89
imp 9061 89
imp 8991 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 8989 9076
imp 9077 89
imp 8985 9078
imp 9079 89
imp 8978 9080
imp 8977 9081
imp 5756 9082
imp 8953 9083
imp 8926 9084
all 9085
+ 1048 787
= 9087 1516
= 685 1665
imp 9089 89
all 9090
imp 9091 89
+ 1670 117
= 17 9093
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 9092 9098
imp 9099 89
imp 9100 89
imp 1662 9101
imp 9102 89
imp 9103 89
imp 757 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
+ 1663 1
= 9113 1516
imp 9114 89
all 9115
imp 9116 89
= 2430 0
imp 9117 9118
= 4638 1481
imp 9120 89
all 9121
imp 9122 89
+ 1125 117
= 9124 2787
= 174 7918
imp 9126 89
all 9127
imp 9128 89
imp 9129 782
all 9130
all 9131
s 4732
* 9133 5
s 9134
= 786 9135
imp 9136 89
all 9137
imp 9138 89
* 1 9135
+ 9140 384
= 17 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9139 9146
imp 9147 89
imp 9148 89
imp 9132 9149
imp 9150 89
imp 9151 89
imp 757 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
= 582 9001
imp 9161 89
all 9162
imp 9163 89
+ 9006 132
= 17 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9164 9170
imp 9171 89
imp 9172 89
imp 8998 9173
imp 9174 89
imp 9175 89
imp 757 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
* 59 3392
= 9185 17
imp 9186 89
imp 885 9187
imp 9188 89
imp 9189 89
imp 9184 9190
imp 9191 89
imp 9192 89
imp 9160 9193
imp 9194 89
imp 9195 89
imp 9125 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9123 9210
imp 9211 89
imp 9119 9212
imp 9213 89
imp 8650 9214
imp 9112 9215
imp 6392 9216
imp 5827 9217
imp 9088 9218
all 9219
all 9220
+ 5432 1
= 9222 1481
imp 9223 89
all 9224
imp 9225 89
= 2425 0
imp 9226 9227
= 4713 1162
imp 9229 89
all 9230
imp 9231 89
+ 2787 117
= 9233 2872
= 174 8029
imp 9235 89
all 9236
imp 9237 89
imp 9238 782
all 9239
all 9240
s 7805
* 9242 5
s 9243
= 786 9244
imp 9245 89
all 9246
imp 9247 89
* 1 9244
+ 9249 384
= 17 9250
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 9248 9255
imp 9256 89
imp 9257 89
imp 9241 9258
imp 9259 89
imp 9260 89
imp 757 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
= 582 9135
imp 9270 89
all 9271
imp 9272 89
+ 9140 132
= 17 9274
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
imp 9273 9279
imp 9280 89
imp 9281 89
imp 9132 9282
imp 9283 89
imp 9284 89
imp 757 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
+ 1161 1040
* 59 9294
= 9295 17
imp 9296 89
imp 885 9297
imp 9298 89
imp 9299 89
imp 9293 9300
imp 9301 89
imp 9302 89
imp 9269 9303
imp 9304 89
imp 9305 89
imp 9234 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9232 9320
imp 9321 89
imp 9228 9322
imp 9323 89
imp 8681 9324
imp 885 9325
imp 6491 9326
imp 5963 9327
imp 6525 9328
all 9329
all 9330
all 9331
+ 5800 1
= 9333 1162
imp 9334 89
all 9335
imp 9336 89
imp 9337 1107
= 7783 1125
imp 9339 89
all 9340
imp 9341 89
+ 2872 117
= 9343 3427
= 174 8132
imp 9345 89
all 9346
imp 9347 89
imp 9348 782
all 9349
all 9350
s 7918
* 9352 5
s 9353
= 786 9354
imp 9355 89
all 9356
imp 9357 89
* 1 9354
+ 9359 384
= 17 9360
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 9358 9365
imp 9366 89
imp 9367 89
imp 9351 9368
imp 9369 89
imp 9370 89
imp 757 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
= 582 9244
imp 9380 89
all 9381
imp 9382 89
+ 9249 132
= 17 9384
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
imp 9383 9389
imp 9390 89
imp 9391 89
imp 9241 9392
imp 9393 89
imp 9394 89
imp 757 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 1195
imp 9404 89
imp 9405 89
imp 9379 9406
imp 9407 89
imp 9408 89
imp 9344 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9342 9423
imp 9424 89
imp 9338 9425
imp 9426 89
imp 1101 9427
imp 885 9428
imp 8889 9429
imp 6654 9430
imp 8865 9431
all 9432
all 9433
all 9434
all 9435
= 1038 1125
+ 5936 1
= 9438 532
imp 9439 89
all 9440
imp 9441 89
imp 9442 1107
= 1109 2787
imp 9444 89
all 9445
imp 9446 89
= 1114 4732
s 8021
= 174 9449
imp 9450 89
all 9451
imp 9452 89
imp 9453 782
all 9454
all 9455
s 8029
* 9457 5
s 9458
= 786 9459
imp 9460 89
all 9461
imp 9462 89
* 1 9459
+ 9464 384
= 17 9465
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9463 9470
imp 9471 89
imp 9472 89
imp 9456 9473
imp 9474 89
imp 9475 89
imp 757 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 1198
imp 9485 89
imp 9486 89
imp 9448 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9447 9501
imp 9502 89
imp 9443 9503
imp 9504 89
imp 1101 9505
imp 885 9506
imp 1099 9507
imp 9026 9508
imp 9437 9509
all 9510
all 9511
all 9512
all 9513
all 9514
spec 1230 823 2703
spec 9515 858 9516
spec 9436 739 9517
spec 9332 583 9518
spec 9221 8713 9519
spec 9086 859 9520
spec 8924 8710 9521
= 8798 1
+ 858 384
s 9524
+ 823 532
s 9526
= 9527 198
refl 9525
law 9529
subst 9528 9524 539 2703 9530
+ 384 532
+ 51 9532
+ 51 9533
= 1 9527
= 9527 1
+ 9533 51
+ 532 539
+ 51 9538
+ 9539 51
= 9540 1
+ 9532 51
+ 51 9542
+ 9538 51
+ 51 9544
= 9545 236
= 9544 1
+ 51 532
+ 384 9548
+ 532 236
+ 51 1109
= 9550 9551
+ 539 8
+ 5 2447
= 9553 9554
all 9555
spec 34 384 2703
spec 9556 51 9557
spec 9552 532 9558
+ 532 51
+ 384 9560
+ 539 51
+ 532 9562
= 9563 1109
+ 1 539
= 2447 9565
spec 15 532 2703
spec 9566 51 9567
refl 9561
law 9569
subst 9564 9560 9548 9568 9570
+ 9538 1
+ 532 2447
= 9572 9573
+ 539 5
+ 9575 1
= 9576 9553
all 9577
spec 23 384 2703
spec 9578 532 9579
spec 9574 51 9580
subst 9547 9561 9549 9571 9581
subst 9547 9549 9533 9559 9582
refl 9543
law 9584
subst 9546 9542 9533 9583 9585
+ 9539 1
+ 51 9572
= 9587 9588
+ 4222 1
+ 51 8
= 9590 9591
all 9592
spec 23 51 2703
spec 9593 9532 9594
spec 9589 51 9595
subst 9541 9543 9534 9586 9596
s 9533
= 1 9540
+ 9533 0
s 9600
+ 9539 0
s 9602
= 9603 198
add0 9533
law 9605
refl 9601
law 9607
subst 9604 9600 9533 9606 9608
addS 9533 0
law 9610
subst 9541 9601 9598 9609 9611
refl 9537
law 9613
subst 9599 9537 9598 9612 9614
= 9526 1
+ 9548 384
+ 51 539
+ 9618 532
= 9619 1
+ 51 2519
+ 51 2430
= 9622 236
spec 9566 384 9567
refl 9621
law 9625
subst 9623 2519 9532 9624 9626
+ 9618 1
+ 51 2447
= 9628 9629
spec 9593 532 9594
spec 9630 384 9631
subst 9620 9621 9533 9627 9632
+ 1 532
= 9526 9634
= 823 1
= 1 9562
= 9562 1
+ 532 0
s 9639
+ 539 0
s 9641
= 9642 198
add0 532
law 9644
refl 9640
law 9646
subst 9643 9639 532 9645 9647
addS 532 0
law 9649
subst 9638 9640 858 9648 9650
refl 9560
law 9652
subst 9637 9560 858 9651 9653
subst 9636 9560 9548 9568 9654
refl 9524
law 9656
subst 9635 858 9548 9655 9657
subst 9616 9617 9533 9633 9658
subst 9528 9524 9533 9659 9530
subst 9536 9598 9537 9615 9660
subst 9536 9537 9534 9597 9661
subst 9535 9525 9534 9662 9530
+ 51 384
+ 9548 9664
+ 9618 9548
= 9666 1
+ 532 9664
+ 51 9668
+ 539 9548
+ 51 9670
= 9671 236
= 9670 1
+ 539 236
= 9674 9629
+ 710 8
+ 5 3025
= 9676 9677
all 9678
spec 34 532 2703
spec 9679 51 9680
spec 9675 384 9681
subst 9673 9621 9533 9627 9682
refl 9669
law 9684
subst 9672 9668 9533 9683 9685
spec 9630 9664 9631
subst 9667 9669 9534 9686 9687
+ 9548 583
+ 9618 858
= 9690 9628
= 858 1
+ 384 51
= 1109 9634
spec 15 384 2703
spec 9694 51 9695
= 1 9560
= 9560 1
+ 384 0
s 9699
= 9640 198
add0 384
law 9702
refl 9700
law 9704
subst 9701 9699 384 9703 9705
addS 384 0
law 9707
subst 9698 9700 583 9706 9708
refl 9693
law 9710
subst 9697 9693 583 9709 9711
subst 9692 9693 9664 9696 9712
refl 9689
law 9714
subst 9691 583 9664 9713 9715
+ 1 858
= 8798 9717
refl 8796
law 9719
subst 9718 858 9548 9655 9720
subst 9523 9689 9665 9716 9721
subst 9523 9665 9534 9688 9722
subst 9523 9534 9525 9663 9723
subst 9523 9525 823 9531 9724
mp 8797 9522 9725
= 685 1483
imp 9727 89
all 9728
imp 9729 89
+ 1488 117
= 17 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9730 9736
imp 9737 89
imp 9738 89
imp 1480 9739
imp 9740 89
imp 9741 89
imp 757 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
* 1481 117
s 9751
+ 9752 1
= 9753 1665
imp 9754 89
all 9755
imp 9756 89
+ 1670 9751
= 17 9758
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9757 9763
imp 9764 89
imp 9765 89
imp 1662 9766
imp 9767 89
imp 9768 89
imp 757 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9750 9777
spec 1032 539 2703
spec 9778 17 9779
mp 1801 9780 2703
mp 8795 9726 9781
* 1516 117
s 9783
+ 9784 1
= 9785 1594
imp 9786 89
all 9787
imp 9788 89
+ 1599 9783
= 17 9790
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 9789 9795
imp 9796 89
imp 9797 89
imp 1591 9798
imp 9799 89
imp 9800 89
imp 757 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 3664 9809
spec 1032 532 2703
spec 9810 5 9811
mp 1825 9812 2703
mp 8768 9782 9813
* 1048 117
s 9815
+ 9816 1
= 9817 1928
imp 9818 89
all 9819
imp 9820 89
+ 1933 9815
= 17 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9821 9827
imp 9828 89
imp 9829 89
imp 1925 9830
imp 9831 89
imp 9832 89
imp 757 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 3637 9841
spec 1032 384 2703
spec 9842 1 9843
mp 7408 9844 2703
mp 8741 9814 9845
* 8713 859
* 9847 1691
= 9848 1
* 5 8710
* 9850 132
* 858 9851
* 859 1
* 9853 117
* 583 9854
+ 9852 9855
* 17 859
* 9857 384
* 823 9858
* 8713 5
* 9860 132
* 858 9861
+ 9859 9862
= 9863 1
* 858 17
* 583 17
+ 9865 9866
* 823 117
* 858 117
+ 9868 9869
* 198 117
= 9870 9871
= 1 710
= 1 9526
subst 9874 9524 539 2703 9657
refl 539
law 9876
subst 9873 539 9524 9875 9877
= 9870 1
+ 7504 7528
+ 17 9880
+ 17 9881
* 9525 17
* 9527 117
= 1 9884
= 9884 1
* 9534 17
+ 51 9539
* 9888 117
= 9889 1
* 51 17
* 9533 17
+ 9891 9892
* 51 117
* 9539 117
+ 9894 9895
= 9896 1
+ 17 9892
+ 117 9895
= 9899 118
= 9895 1
* 9532 17
+ 9891 9902
* 9538 117
+ 9894 9904
= 9905 1
+ 17 9902
+ 117 9904
= 9908 118
= 9904 1
+ 7514 7541
+ 7516 8391
= 9912 1
+ 7504 7541
* 117 532
+ 9915 8391
+ 9915 1
= 9916 9917
refl 9914
law 9919
subst 9918 7541 7528 8396 9920
+ 1 8391
= 9912 9922
refl 9911
law 9924
subst 9923 7514 7504 7522 9925
subst 9913 9914 9880 9921 9926
* 9538 1
+ 7492 7491
= 9928 9929
* 9575 1
+ 7491 59
= 9931 9932
all 9933
spec 80 384 2703
spec 9934 532 9935
spec 9930 17 9936
subst 9910 9911 9880 9927 9937
refl 9907
law 9939
subst 9909 9902 9880 9938 9940
+ 1 9904
= 9905 9942
spec 56 17 2703
refl 9903
law 9945
subst 9943 9891 17 9944 9946
subst 9906 9907 9881 9941 9947
* 9539 1
+ 55 9928
= 9949 9950
* 4222 1
+ 55 59
= 9952 9953
all 9954
spec 80 51 2703
spec 9955 9532 9956
spec 9951 17 9957
subst 9901 9903 9881 9948 9958
refl 9898
law 9960
subst 9900 9892 9881 9959 9961
+ 1 9895
= 9896 9963
refl 9893
law 9965
subst 9964 9891 17 9944 9966
subst 9897 9898 9882 9962 9967
* 9888 1
+ 55 9949
= 9969 9970
spec 9955 9533 9956
spec 9971 17 9972
subst 9890 9893 9882 9968 9973
= 9884 7543
refl 9883
law 9976
subst 9975 9525 9534 9662 9977
subst 9886 9887 9882 9974 9978
subst 9885 9883 9882 9979 9977
+ 17 7528
+ 17 7504
+ 9981 9982
* 117 539
+ 117 9984
+ 117 9915
+ 9985 9986
= 9987 1
+ 7528 9982
+ 17 9989
+ 9984 9986
+ 117 9991
= 9992 118
= 9991 1
+ 7528 7504
+ 17 9995
+ 9984 9915
+ 117 9997
= 9998 118
+ 9984 1
+ 1 9984
= 10000 10001
spec 15 7528 2703
spec 10002 7504 10003
refl 9996
law 10005
subst 9999 9995 9880 10004 10006
+ 9984 118
+ 117 10000
= 10008 10009
* 132 710
+ 10011 8
+ 10011 1
+ 5 10013
= 10012 10014
all 10015
spec 34 7528 2703
spec 10016 17 10017
spec 10010 7504 10018
subst 9994 9996 9881 10007 10019
refl 9990
law 10021
subst 9993 9989 9881 10020 10022
+ 9985 1
= 10024 10009
+ 132 5
+ 10026 1
+ 132 8
= 10027 10028
all 10029
spec 23 17 2703
spec 10030 7528 10031
spec 10025 9982 10032
subst 9988 9990 9882 10023 10033
+ 9981 9866
+ 9985 9869
= 10036 10024
= 9869 1
* 9664 17
* 9548 117
= 10040 1
+ 9891 7514
+ 9894 7516
= 10043 1
+ 17 7514
+ 117 7516
= 10046 118
refl 10045
law 10048
subst 10047 7514 7504 7522 10049
+ 1 7516
= 10043 10051
refl 10042
law 10053
subst 10052 9891 17 9944 10054
subst 10044 10045 9982 10050 10055
* 9548 1
+ 55 7492
= 10057 10058
spec 9955 384 9956
spec 10059 17 10060
subst 10041 10042 9982 10056 10061
= 9869 7543
refl 9866
law 10064
subst 10063 583 9664 9713 10065
subst 10038 10039 9982 10062 10066
refl 10035
law 10068
subst 10037 9866 9982 10067 10069
+ 1 9869
= 9870 10071
= 9868 1
* 9548 17
* 9618 117
= 10075 1
+ 9891 7541
+ 9894 8391
= 10078 1
+ 17 7541
+ 117 8391
= 10081 118
refl 10080
law 10083
subst 10082 7541 7528 8396 10084
= 10078 9922
refl 10077
law 10087
subst 10086 9891 17 9944 10088
subst 10079 10080 9981 10085 10089
* 9618 1
+ 55 7491
= 10091 10092
spec 9955 532 9956
spec 10093 17 10094
subst 10076 10077 9981 10090 10095
= 9868 7543
refl 9865
law 10098
subst 10097 858 9548 9655 10099
subst 10073 10074 9981 10096 10100
refl 9867
law 10102
subst 10072 9865 9981 10101 10103
subst 9879 10035 9983 10070 10104
subst 9879 9983 9882 10034 10105
subst 9879 9882 9883 9980 10106
subst 9872 9524 539 9878 10107
* 823 1
+ 10109 9862
= 10110 9870
= 1 9858
+ 532 583
= 10113 539
imp 2772 1107
imp 2814 7281
imp 10116 89
imp 10117 89
imp 2778 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 2777 10132
imp 10133 89
imp 10115 10134
imp 10135 89
+ 539 858
= 10137 710
* 70 384
= 10139 117
imp 8850 10140
imp 1801 10141
imp 7610 10142
imp 10138 10143
imp 7643 10144
+ 710 823
= 10146 815
= 2349 132
imp 8977 10148
imp 2204 10149
imp 7701 10150
imp 10147 10151
imp 7675 10152
all 10153
+ 815 787
= 10155 758
imp 9112 3678
imp 1189 10157
imp 1152 10158
imp 10156 10159
imp 7749 10160
all 10161
all 10162
imp 885 1191
imp 2477 10164
imp 2814 10165
imp 2778 10166
imp 7886 10167
all 10168
all 10169
all 10170
imp 7900 1107
imp 7969 1195
imp 10173 89
imp 10174 89
imp 7945 10175
imp 10176 89
imp 10177 89
imp 7909 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 7907 10192
imp 10193 89
imp 10172 10194
imp 10195 89
imp 3055 1448
imp 2899 10197
imp 4598 10198
imp 10196 10199
all 10200
all 10201
all 10202
all 10203
= 8008 532
imp 10205 89
all 10206
imp 10207 89
imp 10208 1107
= 1109 1153
imp 10210 89
all 10211
imp 10212 89
= 1114 2864
imp 8056 1198
imp 10215 89
imp 10216 89
imp 10214 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10213 10231
imp 10232 89
imp 10209 10233
imp 10234 89
= 1038 1124
imp 4672 1449
imp 10236 10237
imp 10235 10238
all 10239
all 10240
all 10241
all 10242
all 10243
spec 1458 539 2703
spec 10244 532 10245
spec 10204 132 10246
spec 10171 583 10247
spec 10163 17 10248
spec 10154 5 10249
spec 10145 8710 10250
mp 10136 10251 2703
= 10137 1
subst 9874 9524 9533 9659 9657
= 10137 2447
refl 10113
law 10256
subst 10255 583 9664 9713 10257
subst 10253 9668 9533 9683 10258
subst 10253 9533 9524 10254 10259
subst 10253 9524 539 2703 10260
mp 10114 10252 10261
mp 1801 10262 2703
mp 1825 10263 2703
mp 8741 10264 9845
refl 9851
law 10266
subst 10112 9851 17 10265 10267
* 858 1
+ 9868 10269
= 10270 9870
= 1 9861
= 9524 539
imp 6460 2652
imp 6491 3682
imp 10275 89
imp 10276 89
imp 2814 10277
imp 10278 89
imp 10279 89
imp 6467 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 6465 10294
imp 10295 89
imp 10274 10296
imp 10297 89
= 2853 787
imp 10299 89
all 10300
imp 10301 89
imp 10302 1107
= 2768 815
imp 10304 89
all 10305
imp 10306 89
= 8864 1161
imp 8889 1195
imp 10309 89
imp 10310 89
imp 2899 10311
imp 10312 89
imp 10313 89
imp 10308 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10307 10328
imp 10329 89
imp 10303 10330
imp 10331 89
= 9526 710
* 8851 132
= 10334 117
imp 3637 10335
imp 8795 10336
imp 7610 10337
imp 10333 10338
imp 10332 10339
= 4638 1048
imp 10341 89
all 10342
imp 10343 89
imp 10344 7612
= 2853 758
imp 10346 89
all 10347
imp 10348 89
= 8990 1124
imp 9050 7619
imp 10351 89
imp 10352 89
imp 4672 10353
imp 10354 89
imp 10355 89
imp 10350 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 10349 10370
imp 10371 89
imp 10345 10372
imp 10373 89
+ 787 539
= 10375 815
= 1544 132
imp 3664 10377
imp 5756 10378
imp 7701 10379
imp 10376 10380
imp 10374 10381
all 10382
= 4713 1516
imp 10384 89
all 10385
imp 10386 89
imp 10387 7644
= 4638 1040
imp 10389 89
all 10390
imp 10391 89
= 9124 1153
imp 9184 7651
imp 10394 89
imp 10395 89
imp 4759 10396
imp 10397 89
imp 10398 89
imp 10393 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10392 10413
imp 10414 89
imp 10388 10415
imp 10416 89
+ 1048 710
= 10418 758
imp 9750 2350
imp 6392 10420
imp 1152 10421
imp 10419 10422
imp 10417 10423
all 10424
all 10425
= 7783 1481
imp 10427 89
all 10428
imp 10429 89
imp 10430 7713
= 4713 1161
imp 10432 89
all 10433
imp 10434 89
= 9233 1116
imp 9293 7725
imp 10437 89
imp 10438 89
imp 7832 10439
imp 10440 89
imp 10441 89
imp 10436 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10435 10456
imp 10457 89
imp 10431 10458
imp 10459 89
imp 885 3678
imp 6491 10461
imp 2814 10462
imp 6467 10463
imp 10460 10464
all 10465
all 10466
all 10467
= 7896 1162
imp 10469 89
all 10470
imp 10471 89
imp 10472 1107
= 7783 1124
imp 10474 89
all 10475
imp 10476 89
= 9343 2779
imp 7945 9406
imp 10479 89
imp 10480 89
imp 10478 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 10477 10495
imp 10496 89
imp 10473 10497
imp 10498 89
imp 8889 1448
imp 2899 10500
imp 10308 10501
imp 10499 10502
all 10503
all 10504
all 10505
all 10506
spec 10244 858 10245
spec 10507 117 10508
spec 10468 384 10509
spec 10426 17 10510
spec 10383 859 10511
spec 10340 1 10512
mp 10298 10513 2703
mp 10273 10514 2703
mp 1801 10515 2703
mp 8768 10516 9813
mp 7408 10517 2703
refl 9854
law 10519
subst 10272 9854 17 10518 10520
subst 10271 17 9854 10521 10103
subst 10111 17 9851 10268 10522
subst 9864 9867 8713 10108 10523
* 5 117
* 1 10525
* 117 384
* 5 10527
* 1 10528
* 384 532
* 117 10530
* 5 10531
* 1 10532
* 5 9915
* 1 10534
* 5 132
* 1 10536
* 132 384
* 5 10538
* 1 10539
* 132 10530
* 5 10541
* 1 10542
* 132 532
* 5 10544
* 1 10545
+ 10543 10546
+ 10540 10547
+ 10537 10548
+ 10535 10549
+ 10533 10550
+ 10529 10551
+ 10526 10552
= 1 9863
+ 10533 10535
+ 10529 10555
+ 10526 10556
+ 10549 10557
* 17 10530
* 5 10559
* 532 539
* 384 10561
* 17 10562
* 5 10563
* 384 539
* 17 10565
* 5 10566
+ 10564 10567
+ 10560 10568
+ 7505 10569
* 17 132
* 5 10571
* 17 10544
* 5 10573
* 132 10561
* 17 10575
* 5 10576
* 132 539
* 17 10578
* 5 10579
+ 10577 10580
+ 10574 10581
+ 10572 10582
+ 10570 10583
= 10584 1
+ 10535 10548
+ 10533 10586
+ 10529 10587
+ 10526 10588
+ 10537 10589
+ 10580 10569
+ 10577 10591
+ 10574 10592
+ 10572 10593
+ 7505 10594
= 10595 1
+ 10537 10588
+ 10526 10597
+ 7505 10593
+ 10572 10599
+ 10572 1
= 10600 10601
= 10599 1
+ 10537 10587
+ 10529 10604
+ 7505 10592
+ 10574 10606
+ 10574 1
= 10607 10608
= 10606 1
+ 10537 10586
+ 10533 10611
+ 7505 10591
+ 10577 10613
+ 10577 1
= 10614 10615
+ 10580 1
+ 7505 10617
+ 7505 1
+ 10580 10619
= 10618 10620
* 17 9915
+ 10622 8
+ 10622 1
+ 5 10624
= 10623 10625
all 10626
spec 34 10537 2703
spec 10627 10535 10628
spec 10621 10548 10629
refl 10612
law 10631
subst 10616 10611 10550 10630 10632
+ 7505 10615
+ 10577 10619
= 10634 10635
spec 10627 10533 10628
spec 10636 10586 10637
subst 10610 10612 10551 10633 10638
refl 10605
law 10640
subst 10609 10604 10551 10639 10641
+ 7505 10608
+ 10574 10619
= 10643 10644
spec 10627 10529 10628
spec 10645 10587 10646
subst 10603 10605 10552 10642 10647
refl 10598
law 10649
subst 10602 10597 10552 10648 10650
+ 7505 10601
+ 10572 10619
= 10652 10653
spec 10627 10526 10628
spec 10654 10588 10655
subst 10596 10598 10553 10651 10656
+ 10548 10557
+ 10537 10658
+ 10569 10583
+ 7505 10660
= 10661 10619
= 10660 1
+ 10535 10547
+ 10533 10664
+ 10529 10665
+ 10526 10666
+ 10540 10667
+ 10580 10568
+ 10577 10669
+ 10574 10670
+ 10572 10671
+ 10560 10672
= 10673 1
+ 10540 10666
+ 10526 10675
+ 10560 10671
+ 10572 10677
= 10678 10601
= 10677 1
+ 10540 10665
+ 10529 10681
+ 10560 10670
+ 10574 10683
= 10684 10608
= 10683 1
+ 10540 10664
+ 10533 10687
+ 10560 10669
+ 10577 10689
= 10690 10615
+ 10560 10617
+ 10560 1
+ 10580 10693
= 10692 10694
* 117 10561
* 17 10696
+ 10697 8
+ 10697 1
+ 5 10699
= 10698 10700
all 10701
spec 34 10540 2703
spec 10702 10535 10703
spec 10695 10547 10704
refl 10688
law 10706
subst 10691 10687 10586 10705 10707
+ 10560 10615
+ 10577 10693
= 10709 10710
spec 10702 10533 10703
spec 10711 10664 10712
subst 10686 10688 10587 10708 10713
refl 10682
law 10715
subst 10685 10681 10587 10714 10716
+ 10560 10608
+ 10574 10693
= 10718 10719
spec 10702 10529 10703
spec 10720 10665 10721
subst 10680 10682 10588 10717 10722
refl 10676
law 10724
subst 10679 10675 10588 10723 10725
+ 10560 10601
+ 10572 10693
= 10727 10728
spec 10702 10526 10703
spec 10729 10666 10730
subst 10674 10676 10589 10726 10731
+ 10547 10557
+ 10540 10733
+ 10568 10583
+ 10560 10735
= 10736 10693
= 10735 1
+ 10535 10546
+ 10533 10739
+ 10529 10740
+ 10526 10741
+ 10543 10742
+ 10580 10567
+ 10577 10744
+ 10574 10745
+ 10572 10746
+ 10564 10747
= 10748 1
+ 10543 10741
+ 10526 10750
+ 10564 10746
+ 10572 10752
= 10753 10601
= 10752 1
+ 10543 10740
+ 10529 10756
+ 10564 10745
+ 10574 10758
= 10759 10608
= 10758 1
+ 10543 10739
+ 10533 10762
+ 10564 10744
+ 10577 10764
= 10765 10615
+ 10564 10617
+ 10564 1
+ 10580 10768
= 10767 10769
* 539 710
* 532 10771
* 117 10772
* 17 10773
+ 10774 8
+ 10774 1
+ 5 10776
= 10775 10777
all 10778
spec 34 10543 2703
spec 10779 10535 10780
spec 10770 10546 10781
refl 10763
law 10783
subst 10766 10762 10664 10782 10784
+ 10564 10615
+ 10577 10768
= 10786 10787
spec 10779 10533 10780
spec 10788 10739 10789
subst 10761 10763 10665 10785 10790
refl 10757
law 10792
subst 10760 10756 10665 10791 10793
+ 10564 10608
+ 10574 10768
= 10795 10796
spec 10779 10529 10780
spec 10797 10740 10798
subst 10755 10757 10666 10794 10799
refl 10751
law 10801
subst 10754 10750 10666 10800 10802
+ 10564 10601
+ 10572 10768
= 10804 10805
spec 10779 10526 10780
spec 10806 10741 10807
subst 10749 10751 10667 10803 10808
+ 10546 10557
+ 10543 10810
+ 10567 10583
+ 10564 10812
= 10813 10768
= 10812 1
+ 10546 10556
+ 10526 10816
+ 10567 10582
+ 10572 10818
= 10819 10601
= 10818 1
+ 10546 10555
+ 10529 10822
+ 10567 10581
+ 10574 10824
= 10825 10608
= 10824 1
+ 10546 10535
+ 10533 10828
+ 10567 10580
+ 10577 10830
= 10831 10615
+ 10567 1
+ 1 10567
= 10833 10834
spec 15 10546 2703
spec 10835 10535 10836
refl 10829
law 10838
subst 10832 10828 10739 10837 10839
+ 10567 10615
+ 10577 10833
= 10841 10842
* 532 710
* 117 10844
* 17 10845
+ 10846 8
+ 10846 1
+ 5 10848
= 10847 10849
all 10850
spec 34 10546 2703
spec 10851 10533 10852
spec 10843 10535 10853
subst 10827 10829 10740 10840 10854
refl 10823
law 10856
subst 10826 10822 10740 10855 10857
+ 10567 10608
+ 10574 10833
= 10859 10860
spec 10851 10529 10852
spec 10861 10555 10862
subst 10821 10823 10741 10858 10863
refl 10817
law 10865
subst 10820 10816 10741 10864 10866
+ 10567 10601
+ 10572 10833
= 10868 10869
spec 10851 10526 10852
spec 10870 10556 10871
subst 10815 10817 10742 10867 10872
refl 10811
law 10874
subst 10814 10810 10742 10873 10875
+ 10568 1
+ 10564 10833
= 10877 10878
+ 10774 5
+ 10880 1
= 10881 10775
all 10882
spec 23 10543 2703
spec 10883 10546 10884
spec 10879 10557 10885
subst 10738 10811 10743 10876 10886
subst 10738 10743 10667 10809 10887
refl 10734
law 10889
subst 10737 10733 10667 10888 10890
+ 10569 1
+ 10560 10877
= 10892 10893
+ 10697 5
+ 10895 1
= 10896 10698
all 10897
spec 23 10540 2703
spec 10898 10547 10899
spec 10894 10557 10900
subst 10663 10734 10668 10891 10901
subst 10663 10668 10589 10732 10902
refl 10659
law 10904
subst 10662 10658 10589 10903 10905
+ 10570 1
+ 7505 10892
= 10907 10908
+ 10622 5
+ 10910 1
= 10911 10623
all 10912
spec 23 10537 2703
spec 10913 10548 10914
spec 10909 10557 10915
subst 10585 10659 10590 10906 10916
subst 10585 10590 10553 10657 10917
+ 10549 9855
+ 10570 9862
= 10920 10907
= 9862 1
+ 10526 10535
* 9664 10923
+ 10572 10580
* 9548 10925
= 10926 1
+ 10529 10533
+ 10923 10928
+ 10574 10577
+ 10925 10930
= 10931 1
+ 10535 10928
+ 10526 10933
+ 10580 10930
+ 10572 10935
= 10936 10601
= 10935 1
+ 10535 10533
+ 10529 10939
+ 10580 10577
+ 10574 10941
= 10942 10608
+ 1 10580
= 10617 10944
spec 15 10535 2703
spec 10945 10533 10946
refl 10940
law 10948
subst 10943 10939 10555 10947 10949
+ 10580 10608
+ 10574 10617
= 10951 10952
* 384 710
* 117 10954
* 17 10955
+ 10956 8
+ 10956 1
+ 5 10958
= 10957 10959
all 10960
spec 34 10535 2703
spec 10961 10529 10962
spec 10953 10533 10963
subst 10938 10940 10556 10950 10964
refl 10934
law 10966
subst 10937 10933 10556 10965 10967
+ 10925 1
+ 10572 10617
= 10969 10970
* 17 10527
+ 10972 5
+ 10973 1
+ 10972 8
= 10974 10975
all 10976
spec 23 10526 2703
spec 10977 10535 10978
spec 10971 10928 10979
subst 10932 10934 10557 10968 10980
* 51 10923
* 384 10923
+ 10982 10983
* 51 10925
* 532 10925
+ 10985 10986
= 10987 1
+ 10923 10983
+ 10925 10986
= 10990 10969
= 10986 1
* 384 10526
* 384 10535
+ 10993 10994
* 532 10572
* 532 10580
+ 10996 10997
= 10998 1
+ 10529 10994
+ 10574 10997
= 11001 10608
= 10997 1
* 384 10534
* 1 11004
* 532 10579
* 5 11006
= 11007 59
= 11006 1
* 384 9915
* 5 11010
* 532 10578
* 17 11012
= 11013 70
= 11012 1
* 10527 532
* 10544 1
* 132 7492
= 11017 11018
* 7539 1
* 384 59
= 11020 11021
all 11022
spec 86 117 2703
spec 11023 384 11024
spec 11019 532 11025
* 384 117
* 11027 532
* 532 132
* 11029 539
= 11030 8380
spec 7520 117 7521
refl 11028
law 11033
subst 11031 11027 10527 11032 11034
= 1 11030
* 11029 1
* 532 3674
= 11037 11038
spec 7557 117 7558
spec 11039 532 11040
subst 11036 11028 11010 11041 11034
subst 11015 11028 11016 11035 11042
subst 11015 11016 10531 11026 11043
refl 11011
law 11045
subst 11014 11010 10531 11044 11046
* 7526 9915
spec 7531 9915 7537
* 7539 9915
* 7541 10578
* 1 10578
= 11051 11052
refl 11050
law 11054
subst 11053 7539 7526 7545 11055
= 1 11051
spec 7552 9915 7559
subst 11057 11050 11004 11058 11055
subst 11009 11050 11048 11056 11059
subst 11009 11048 11011 11049 11060
subst 11009 11011 10532 11047 11061
refl 11005
law 11063
subst 11008 11004 10532 11062 11064
* 1 384
* 11066 10534
* 8400 1
* 5 7492
= 11068 11069
spec 86 1 2703
spec 85 384 11071
spec 11070 10534 11072
* 384 1
* 11074 10534
* 8408 10579
* 1 10579
= 11076 11077
spec 7520 1 7521
refl 11075
law 11080
subst 11078 11074 11066 11079 11081
= 1 11076
* 8408 1
* 532 59
= 11084 11085
spec 7557 1 7558
spec 11086 10534 11087
subst 11083 11075 10994 11088 11081
subst 11003 11075 11067 11082 11089
subst 11003 11067 11005 11073 11090
subst 11003 11005 10533 11065 11091
refl 11000
law 11093
subst 11002 10994 10533 11092 11094
+ 1 10997
= 10998 11096
= 10996 1
* 384 10525
* 1 11099
* 532 10571
* 5 11101
= 11102 59
= 11101 1
* 5 11027
* 17 11029
= 11106 70
refl 11105
law 11108
subst 11107 11027 10527 11032 11109
* 7526 117
spec 7531 117 7537
* 7539 117
* 7541 132
* 1 132
= 11114 11115
refl 11113
law 11117
subst 11116 7539 7526 7545 11118
= 1 11114
spec 7552 117 7559
subst 11120 11113 11099 11121 11118
subst 11104 11113 11111 11119 11122
subst 11104 11111 11105 11112 11123
subst 11104 11105 10528 11110 11124
refl 11100
law 11126
subst 11103 11099 10528 11125 11127
* 11066 10525
spec 11070 10525 11072
* 11074 10525
* 8408 10571
* 1 10571
= 11132 11133
refl 11131
law 11135
subst 11134 11074 11066 11079 11136
= 1 11132
spec 11086 10525 11087
subst 11138 11131 10993 11139 11136
subst 11098 11131 11129 11137 11140
subst 11098 11129 11100 11130 11141
subst 11098 11100 10529 11128 11142
refl 10995
law 11144
subst 11097 10993 10529 11143 11145
subst 10999 11000 10928 11095 11146
* 532 10601
+ 10996 7492
= 11148 11149
* 539 8
+ 7553 7491
= 11151 11152
all 11153
spec 74 384 2703
spec 11154 10526 11155
spec 11150 10535 11156
subst 10992 10995 10928 11147 11157
refl 10989
law 11159
subst 10991 10983 10928 11158 11160
+ 1 10986
= 10987 11162
= 10985 1
* 51 10526
* 51 10535
+ 11165 11166
* 51 10572
* 51 10580
+ 11168 11169
= 11170 1
+ 10526 11166
+ 10572 11169
= 11173 10601
spec 56 10535 2703
refl 11172
law 11176
subst 11174 11166 10535 11175 11177
+ 1 11169
= 11170 11179
spec 56 10526 2703
refl 11167
law 11182
subst 11180 11165 10526 11181 11183
subst 11171 11172 10923 11178 11184
* 51 10601
+ 11168 55
= 11186 11187
* 51 8
+ 743 55
= 11189 11190
all 11191
spec 74 51 2703
spec 11192 10526 11193
spec 11188 10535 11194
subst 11164 11167 10923 11185 11195
refl 10984
law 11197
subst 11163 10982 10923 11196 11198
subst 10988 10989 10929 11161 11199
spec 10059 10923 10060
subst 10927 10984 10929 11200 11201
subst 10927 10929 10557 10981 11202
* 9664 9854
* 9548 9861
= 11205 10057
= 9861 1
* 1 8400
+ 64 11208
* 11209 117
* 5 8402
+ 7509 11211
* 11212 132
= 11213 1
* 64 117
* 11208 117
+ 11215 11216
* 7509 132
* 11211 132
+ 11218 11219
= 11220 1
+ 10526 11216
+ 10572 11219
= 11223 10601
= 11219 1
* 8400 117
* 1 11226
* 8402 132
* 5 11228
= 11229 59
= 11228 1
* 5 7516
* 539 132
* 17 11233
= 11234 70
spec 8394 117 8395
refl 11232
law 11237
subst 11235 7516 9915 11236 11238
spec 8405 117 8406
subst 11231 11232 10534 11239 11240
refl 11227
law 11242
subst 11230 11226 10534 11241 11243
* 11211 1
* 5 8403
= 11245 11246
spec 85 8400 11071
spec 11247 117 11248
subst 11225 11227 10535 11244 11249
refl 11222
law 11251
subst 11224 11216 10535 11250 11252
+ 1 11219
= 11220 11254
* 7509 1
* 5 70
= 11256 11257
spec 85 5 11071
spec 11258 117 11259
refl 11217
law 11261
subst 11255 11215 10526 11260 11262
subst 11221 11222 10923 11253 11263
* 11212 1
+ 11256 11245
= 11265 11266
+ 7511 5
* 11268 1
+ 7575 59
= 11269 11270
all 11271
spec 80 64 2703
spec 11272 11208 11273
spec 11267 117 11274
subst 11214 11217 10923 11264 11275
= 9861 11115
= 9860 1
+ 5 8400
* 11279 1
+ 17 8402
* 11281 5
= 11282 1
+ 59 11068
* 8402 5
+ 69 11285
= 11286 1
+ 64 11068
+ 7509 11285
+ 7509 1
= 11289 11290
= 11285 1
* 5 7519
* 5 539
* 17 11294
= 11295 1
* 64 532
spec 11258 532 11259
* 69 539
= 11299 8380
* 1 17
= 70 11301
spec 66 5 2703
spec 11302 1 11303
refl 2349
law 11305
subst 11300 59 64 11304 11306
= 1 11299
spec 7535 1 7536
spec 84 532 11309
subst 11308 2349 11293 11310 11306
subst 11296 2349 11297 11307 11311
subst 11296 11297 11208 11298 11312
* 17 7553
= 11314 70
spec 8394 1 8395
refl 11069
law 11317
subst 11315 7492 7519 11316 11318
spec 8405 1 8406
subst 11292 11069 11293 11319 11320
subst 11292 11293 11208 11313 11321
refl 11288
law 11323
subst 11291 11068 11208 11322 11324
+ 1 11285
= 11286 11326
refl 11284
law 11328
subst 11327 59 64 11304 11329
subst 11287 11288 11209 11325 11330
* 11281 1
+ 70 8403
= 11332 11333
* 140 1
+ 258 59
= 11335 11336
all 11337
spec 80 5 2703
spec 11338 8400 11339
spec 11334 1 11340
subst 11283 11284 11209 11331 11341
= 9860 64
= 8713 1
* 9548 5
* 9618 17
= 11346 1
+ 743 8408
+ 9891 8410
= 11349 1
+ 5 8408
+ 17 8410
= 11352 25
refl 11351
law 11354
subst 11353 8408 8400 8413 11355
+ 1 8410
= 11349 11357
spec 56 5 2703
refl 11348
law 11360
subst 11358 743 5 11359 11361
subst 11350 11351 11279 11356 11362
spec 10093 5 10094
subst 11347 11348 11279 11363 11364
= 8713 11301
refl 859
law 11367
subst 11366 858 9548 9655 11368
subst 11344 11345 11279 11365 11369
refl 9853
law 11371
subst 11343 859 11279 11370 11372
subst 11278 11280 11209 11342 11373
subst 11277 9853 11209 11374 10520
subst 11207 11210 10923 11276 11375
refl 11204
law 11377
subst 11206 9854 10923 11376 11378
* 1 9861
= 9862 11380
refl 9855
law 11382
subst 11381 583 9664 9713 11383
subst 10922 11204 10924 11379 11384
subst 10922 10924 10557 11203 11385
refl 10919
law 11387
subst 10921 9855 10557 11386 11388
+ 1 9862
= 9863 11390
= 9859 1
+ 10537 10540
* 9548 11393
+ 7505 10560
* 9618 11395
= 11396 1
+ 11393 10547
+ 11395 1
+ 7505 10693
= 11399 11400
spec 10913 10540 10914
spec 11401 10547 11402
* 51 11393
* 532 11393
+ 11404 11405
* 51 11395
* 539 11395
+ 11407 11408
= 11409 1
+ 11393 11405
+ 11395 11408
= 11412 11399
= 11408 1
+ 10546 10543
spec 10835 10543 10836
* 532 10537
* 532 10540
+ 11417 11418
* 539 7505
* 539 10560
+ 11420 11421
= 11422 1
+ 10546 11418
+ 10567 11421
= 11425 10833
= 11421 1
* 532 10539
* 1 11428
* 539 10559
* 5 11430
= 11431 59
= 11430 1
* 532 10538
* 5 11434
* 539 10530
* 17 11436
= 11437 70
= 11436 1
* 532 384
* 132 11440
* 539 532
* 384 11442
= 11443 11074
spec 8394 384 8395
refl 11441
law 11446
subst 11444 11440 10530 11445 11447
* 10544 384
* 10565 1
* 384 7491
= 11450 11451
all 11086
spec 86 132 2703
spec 11453 532 11454
spec 11452 384 11455
* 11029 384
* 539 384
* 11458 532
= 11459 7519
spec 8394 132 8395
refl 11457
law 11462
subst 11460 11029 10544 11461 11463
= 1 11459
* 11458 1
* 539 11074
= 11466 11467
spec 8425 132 8426
spec 11468 384 11469
subst 11465 11457 11434 11470 11463
subst 11439 11457 11449 11464 11471
subst 11439 11449 11441 11456 11472
subst 11439 11441 10541 11448 11473
refl 11435
law 11475
subst 11438 11434 10541 11474 11476
* 8400 10538
spec 8405 10538 8406
* 8408 10538
* 8410 10530
* 1 10530
= 11481 11482
refl 11480
law 11484
subst 11483 8408 8400 8413 11485
= 1 11481
spec 8420 10538 8427
subst 11487 11480 11428 11488 11485
subst 11433 11480 11478 11486 11489
subst 11433 11478 11435 11479 11490
subst 11433 11435 10542 11477 11491
refl 11429
law 11493
subst 11432 11428 10542 11492 11494
* 7519 10539
* 11294 1
* 5 7491
= 11497 11498
spec 85 532 11071
spec 11499 10539 11500
* 7492 10539
* 7553 10559
* 1 10559
= 11503 11504
refl 11502
law 11506
subst 11505 7492 7519 11316 11507
= 1 11503
spec 8425 1 8426
spec 7556 10539 11510
subst 11509 11502 11418 11511 11507
subst 11427 11502 11496 11508 11512
subst 11427 11496 11429 11501 11513
subst 11427 11429 10543 11495 11514
refl 11424
law 11516
subst 11426 11418 10543 11515 11517
+ 1 11421
= 11422 11519
= 11420 1
* 532 10536
* 1 11522
* 539 7504
* 5 11524
= 11525 59
= 11524 1
* 5 11029
* 17 11458
= 11529 70
refl 11528
law 11531
subst 11530 11029 10544 11461 11532
* 8400 132
spec 8405 132 8406
* 8408 132
* 8410 384
= 11537 11066
refl 11536
law 11539
subst 11538 8408 8400 8413 11540
= 1 11537
spec 8420 132 8427
subst 11542 11536 11522 11543 11540
subst 11527 11536 11534 11541 11544
subst 11527 11534 11528 11535 11545
subst 11527 11528 10545 11533 11546
refl 11523
law 11548
subst 11526 11522 10545 11547 11549
* 7519 10536
spec 11499 10536 11500
* 7492 10536
* 7553 7504
* 1 7504
= 11554 11555
refl 11553
law 11557
subst 11556 7492 7519 11316 11558
= 1 11554
spec 7556 10536 11510
subst 11560 11553 11417 11561 11558
subst 11521 11553 11551 11559 11562
subst 11521 11551 11523 11552 11563
subst 11521 11523 10546 11550 11564
refl 11419
law 11566
subst 11520 11417 10546 11565 11567
subst 11423 11424 11415 11518 11568
* 539 10619
+ 11420 7491
= 11570 11571
* 710 8
* 710 1
+ 8421 11574
= 11573 11575
all 11576
spec 74 532 2703
spec 11577 10537 11578
spec 11572 10540 11579
subst 11414 11419 11415 11569 11580
subst 11414 11415 10547 11416 11581
refl 11411
law 11583
subst 11413 11405 10547 11582 11584
+ 1 11408
= 11409 11586
= 11407 1
* 51 10537
* 51 10540
+ 11589 11590
* 51 7505
* 51 10560
+ 11592 11593
= 11594 1
+ 10537 11590
+ 7505 11593
= 11597 10619
spec 56 10540 2703
refl 11596
law 11600
subst 11598 11590 10540 11599 11601
+ 1 11593
= 11594 11603
spec 56 10537 2703
refl 11591
law 11606
subst 11604 11589 10537 11605 11607
subst 11595 11596 11393 11602 11608
* 51 10619
+ 11592 55
= 11610 11611
spec 11192 10537 11193
spec 11612 10540 11613
subst 11588 11591 11393 11609 11614
refl 11406
law 11616
subst 11587 11404 11393 11615 11617
subst 11410 11411 11398 11585 11618
spec 10093 11393 10094
subst 11397 11406 11398 11619 11620
subst 11397 11398 10549 11403 11621
* 9548 9851
* 9618 9858
= 11624 10091
= 9858 1
* 1 7526
+ 64 11627
* 11628 132
+ 7509 8376
* 11630 384
= 11631 1
* 64 132
* 11627 132
+ 11633 11634
* 8376 384
+ 7574 11636
= 11637 1
+ 10537 11634
+ 7505 11636
= 11640 10619
= 11636 1
* 7526 132
* 1 11643
* 7528 384
* 5 11645
= 11646 59
= 11645 1
* 384 132
* 5 11649
* 17 11440
= 11651 70
spec 7520 132 7521
refl 11650
law 11654
subst 11652 11649 10538 11653 11655
spec 7531 132 7537
subst 11648 11650 10539 11656 11657
refl 11644
law 11659
subst 11647 11643 10539 11658 11660
* 8376 1
* 5 7529
= 11662 11663
spec 85 7526 11071
spec 11664 132 11665
subst 11642 11644 10540 11661 11666
refl 11639
law 11668
subst 11641 11634 10540 11667 11669
+ 1 11636
= 11637 11671
spec 11258 132 11259
refl 11635
law 11674
subst 11672 11633 10537 11673 11675
subst 11638 11639 11393 11670 11676
* 11630 1
+ 11256 11662
= 11678 11679
spec 11272 11627 11273
spec 11680 132 11681
subst 11632 11635 11393 11677 11682
= 9858 11066
= 9857 1
+ 1 11066
* 5 11686
* 17 11279
= 11688 1
* 5 11066
+ 59 11690
* 17 8400
+ 69 11692
= 11693 1
+ 64 11690
+ 7509 11692
= 11696 11290
= 11692 1
* 64 384
spec 11258 384 11259
= 7496 7519
refl 1544
law 11702
subst 11701 59 64 11304 11703
= 1 7496
spec 84 384 11309
subst 11705 1544 11690 11706 11703
subst 11698 1544 11699 11704 11707
subst 11698 11699 11627 11700 11708
refl 11695
law 11710
subst 11697 11690 11627 11709 11711
+ 1 11692
= 11693 11713
refl 11691
law 11715
subst 11714 59 64 11304 11716
subst 11694 11695 11628 11712 11717
* 117 8
+ 153 258
= 11719 11720
all 11721
spec 74 5 2703
spec 11722 1 11723
spec 72 11066 11724
subst 11689 11691 11628 11718 11725
= 9857 70
= 859 1
* 9664 1
= 11345 1
+ 55 11074
= 11348 1
+ 1 11074
= 11351 8
refl 11733
law 11735
subst 11734 11074 11066 11079 11736
+ 1 8408
= 11348 11738
spec 56 1 2703
refl 11731
law 11741
subst 11739 55 1 11740 11742
subst 11732 11733 11686 11737 11743
spec 10059 1 10060
subst 11730 11731 11686 11744 11745
= 859 64
refl 8710
law 11748
subst 11747 583 9664 9713 11749
subst 11728 11729 11686 11746 11750
refl 9850
law 11752
subst 11727 8710 11686 11751 11753
subst 11685 11687 11628 11726 11754
subst 11684 9850 11628 11755 10267
subst 11626 11629 11393 11683 11756
refl 11623
law 11758
subst 11625 9851 11393 11757 11759
* 1 9858
= 9859 11761
refl 9852
law 11763
subst 11762 858 9548 9655 11764
subst 11392 11623 11394 11760 11765
subst 11392 11394 10549 11622 11766
refl 9856
law 11768
subst 11391 9852 10549 11767 11769
subst 9864 10919 10558 11389 11770
subst 9864 10558 10553 10918 11771
subst 10554 9856 10553 11772 11769
* 5 10530
* 1 11774
+ 11775 11208
+ 11627 11776
+ 64 11777
+ 117 132
* 11778 11779
* 17 10561
* 5 11781
+ 11782 11211
+ 8376 11783
+ 7509 11784
+ 132 384
* 11785 11786
= 11787 1
+ 10526 10537
+ 11789 10588
+ 10572 7505
+ 11791 10593
= 11792 1
+ 11791 1
= 11794 10653
spec 10977 10537 10978
spec 11795 10588 11796
subst 11793 10598 10553 10651 11797
* 64 11779
* 11777 11779
+ 11799 11800
* 7509 11786
* 11784 11786
+ 11802 11803
= 11804 1
+ 11789 11800
+ 11791 11803
= 11807 11794
= 11803 1
+ 10529 10540
+ 11810 10665
+ 10574 10560
+ 11812 10670
= 11813 1
+ 11812 1
= 11815 10719
* 117 10565
* 17 11817
+ 11818 5
+ 11819 1
+ 11818 8
= 11820 11821
all 11822
spec 23 10529 2703
spec 11823 10540 11824
spec 11816 10665 11825
subst 11814 10682 10588 10717 11826
* 11627 11779
* 11776 11779
+ 11828 11829
* 8376 11786
* 11783 11786
+ 11831 11832
= 11833 1
+ 11810 11829
+ 11812 11832
= 11836 11815
= 11832 1
+ 10533 10543
+ 11839 10739
+ 10577 10564
+ 11841 10744
= 11842 1
+ 11841 1
= 11844 10787
* 384 10771
* 117 11846
* 17 11847
+ 11848 5
+ 11849 1
+ 11848 8
= 11850 11851
all 11852
spec 23 10533 2703
spec 11853 10543 11854
spec 11845 10739 11855
subst 11843 10763 10665 10785 11856
* 11775 11779
* 11208 11779
+ 11858 11859
* 11782 11786
* 11211 11786
+ 11861 11862
= 11863 1
+ 11839 11859
+ 11841 11862
= 11866 11844
= 11862 1
* 11208 132
+ 11216 11869
* 11211 384
+ 11219 11871
= 11872 1
+ 10535 11869
+ 10580 11871
= 11875 10617
= 11871 1
* 1 11534
* 8402 384
* 5 11879
= 11880 59
= 11879 1
subst 11882 11528 10545 11533 11535
refl 11878
law 11884
subst 11881 11534 10545 11883 11885
spec 11247 132 11248
subst 11877 11878 10546 11886 11887
refl 11874
law 11889
subst 11876 11869 10546 11888 11890
+ 1 11871
= 11872 11892
refl 11870
law 11894
subst 11893 11216 10535 11250 11895
subst 11873 11874 10739 11891 11896
* 11211 133
+ 11219 11245
= 11898 11899
* 117 710
* 17 11901
* 11902 8
* 11902 5
* 11902 1
+ 11904 11905
= 11903 11906
all 11907
spec 74 11208 2703
spec 11908 117 11909
spec 11900 132 11910
subst 11868 11870 10739 11897 11911
refl 11865
law 11913
subst 11867 11859 10739 11912 11914
+ 1 11862
= 11863 11916
= 11861 1
* 11775 117
* 11775 132
+ 11919 11920
* 11782 132
* 11782 384
+ 11922 11923
= 11924 1
+ 10533 11920
+ 10577 11923
= 11927 10615
= 11923 1
* 11774 132
* 1 11930
* 11781 384
* 5 11932
= 11933 59
= 11932 1
* 10530 132
* 5 11936
* 10561 384
* 17 11938
= 11939 70
= 11938 1
* 384 10544
* 532 10565
= 11943 1
* 10538 532
* 10530 1
* 384 7492
= 11946 11947
spec 11453 384 11454
spec 11948 532 11949
* 11649 532
* 11440 539
= 11952 8380
refl 11951
law 11954
subst 11953 11649 10538 11653 11955
= 1 11952
* 11440 1
* 532 11074
= 11958 11959
spec 7557 132 7558
spec 11960 532 11961
subst 11957 11951 11942 11962 11955
subst 11944 11951 11945 11956 11963
subst 11944 11945 10541 11950 11964
* 384 11029
* 532 11458
= 11967 7492
refl 11966
law 11969
subst 11968 11029 10544 11461 11970
* 10561 1
* 532 7491
= 11972 11973
spec 7557 532 7558
spec 11974 132 11975
subst 11941 11966 11942 11971 11976
subst 11941 11942 10541 11965 11977
refl 11937
law 11979
subst 11940 11936 10541 11978 11980
* 11781 1
* 17 11972
= 11982 11983
spec 7535 10530 7536
spec 11984 132 11985
subst 11935 11937 10542 11981 11986
refl 11931
law 11988
subst 11934 11930 10542 11987 11989
* 11782 1
* 5 11982
= 11991 11992
spec 85 11774 11071
spec 11993 132 11994
subst 11929 11931 10543 11990 11995
refl 11926
law 11997
subst 11928 11920 10543 11996 11998
+ 1 11923
= 11924 12000
= 11922 1
* 11774 117
* 1 12003
* 11781 132
* 5 12005
= 12006 59
= 12005 1
* 10530 117
* 5 12009
* 10561 132
* 17 12011
= 12012 70
= 12011 1
* 384 7516
* 532 11233
= 12016 7492
refl 12015
law 12018
subst 12017 7516 9915 11236 12019
spec 11974 117 11975
subst 12014 12015 11010 12020 12021
subst 12014 11010 10531 11044 12022
refl 12010
law 12024
subst 12013 12009 10531 12023 12025
spec 11984 117 11985
subst 12008 12010 10532 12026 12027
refl 12004
law 12029
subst 12007 12003 10532 12028 12030
spec 11993 117 11994
subst 12002 12004 10533 12031 12032
refl 11921
law 12034
subst 12001 11919 10533 12033 12035
subst 11925 11926 11839 11999 12036
* 11782 133
+ 11922 11991
= 12038 12039
* 117 10771
* 17 12041
* 12042 8
* 12042 5
* 12042 1
+ 12044 12045
= 12043 12046
all 12047
spec 74 11775 2703
spec 12048 117 12049
spec 12040 132 12050
subst 11918 11921 11839 12037 12051
refl 11860
law 12053
subst 11917 11858 11839 12052 12054
subst 11864 11865 11840 11915 12055
* 11783 1
+ 11991 11245
= 12057 12058
+ 12042 5
* 12060 1
+ 12045 59
= 12061 12062
all 12063
spec 80 11775 2703
spec 12064 11208 12065
spec 12059 11779 12066
subst 11838 11860 11840 12056 12067
subst 11838 11840 10665 11857 12068
refl 11835
law 12070
subst 11837 11829 10665 12069 12071
+ 1 11832
= 11833 12073
= 11831 1
* 11627 117
+ 12076 11634
* 8376 132
+ 12078 11636
= 12079 1
+ 10529 11634
+ 10574 11636
= 12082 10608
refl 12081
law 12084
subst 12083 11634 10540 11667 12085
= 12079 11671
= 12078 1
* 1 11111
* 7528 132
* 5 12090
= 12091 59
= 12090 1
subst 12093 11105 10528 11110 11112
refl 12089
law 12095
subst 12092 11111 10528 12094 12096
spec 11664 117 11665
subst 12088 12089 10529 12097 12098
refl 12077
law 12100
subst 12087 12076 10529 12099 12101
subst 12080 12081 11810 12086 12102
* 8376 133
+ 12078 11662
= 12104 12105
* 17 9984
* 12107 8
* 12107 5
* 12107 1
+ 12109 12110
= 12108 12111
all 12112
spec 74 11627 2703
spec 12113 117 12114
spec 12106 132 12115
subst 12075 12077 11810 12103 12116
refl 11830
law 12118
subst 12074 11828 11810 12117 12119
subst 11834 11835 11811 12072 12120
* 11784 1
+ 11662 12057
= 12122 12123
+ 12107 5
* 12125 1
+ 12110 59
= 12126 12127
all 12128
spec 80 11627 2703
spec 12129 11776 12130
spec 12124 11779 12131
subst 11809 11830 11811 12121 12132
subst 11809 11811 10588 11827 12133
refl 11806
law 12135
subst 11808 11800 10588 12134 12136
+ 1 11803
= 11804 12138
= 11802 1
+ 11215 11633
+ 11218 7574
= 12142 1
+ 10526 11633
+ 10572 7574
= 12145 10601
refl 12144
law 12147
subst 12146 11633 10537 11673 12148
+ 1 7574
= 12142 12150
refl 12141
law 12152
subst 12151 11215 10526 11260 12153
subst 12143 12144 11789 12149 12154
* 7509 133
+ 11218 11256
= 12156 12157
* 7511 8
* 7511 5
+ 12160 7575
= 12159 12161
all 12162
spec 74 64 2703
spec 12163 117 12164
spec 12158 132 12165
subst 12140 12141 11789 12155 12166
refl 11801
law 12168
subst 12139 11799 11789 12167 12169
subst 11805 11806 11790 12137 12170
* 11785 1
+ 11256 12122
= 12172 12173
spec 11272 11777 11273
spec 12174 11779 12175
subst 11788 11801 11790 12171 12176
subst 11788 11790 10553 11798 12177
* 11778 739
* 11785 1691
= 12180 12172
+ 1 384
= 2150 12182
spec 15 132 2703
spec 12183 117 12184
refl 12179
law 12186
subst 12181 739 11779 12185 12187
* 1 1691
= 9848 12189
= 9847 1
* 11279 11686
* 11281 11279
= 12193 1
+ 11628 11776
+ 11630 1
+ 8376 1
+ 7509 12197
= 12196 12198
+ 11268 1
+ 7511 8
= 12200 12201
all 12202
spec 23 64 2703
spec 12203 11627 12204
spec 12199 11776 12205
* 8400 11686
+ 11687 12207
* 8402 11279
+ 11688 12209
= 12210 1
+ 11628 12207
+ 11630 12209
= 12213 12196
= 12209 1
+ 11208 11775
+ 11211 1
+ 1 11211
= 12217 12218
spec 15 11208 2703
spec 12219 11775 12220
* 8400 11066
+ 11068 12222
* 8402 8400
+ 11285 12224
= 12225 1
+ 11208 12222
+ 11211 12224
= 12228 12217
= 12224 1
* 5 11482
* 5 10561
* 17 12232
= 12233 1
* 64 10530
spec 11258 10530 11259
* 59 10530
* 69 10561
* 1 10561
= 12238 12239
refl 12237
law 12241
subst 12240 59 64 11304 12242
= 1 12238
spec 84 10530 11309
subst 12244 12237 12231 12245 12242
subst 12234 12237 12235 12243 12246
subst 12234 12235 11775 12236 12247
* 532 11066
* 5 12249
* 539 8400
* 17 12251
= 12252 70
= 12251 1
* 1 11440
* 5 11442
= 12256 59
refl 12255
law 12258
subst 12257 11440 10530 11445 12259
* 7519 384
spec 11499 384 11500
* 7492 384
* 7553 532
= 12264 7519
refl 12263
law 12266
subst 12265 7492 7519 11316 12267
= 1 12264
spec 7556 384 11510
subst 12269 12263 12249 12270 12267
subst 12254 12263 12261 12268 12271
subst 12254 12261 12255 12262 12272
subst 12254 12255 11482 12260 12273
refl 12250
law 12275
subst 12253 12249 11482 12274 12276
spec 8405 11066 8406
subst 12230 12250 12231 12277 12278
subst 12230 12231 11775 12248 12279
refl 12227
law 12281
subst 12229 12222 11775 12280 12282
+ 1 12224
= 12225 12284
refl 12223
law 12286
subst 12285 11068 11208 11322 12287
subst 12226 12227 12216 12283 12288
* 8402 8
+ 11285 8403
= 12290 12291
* 11901 8
* 11901 5
* 11901 1
+ 12294 12295
= 12293 12296
all 12297
spec 74 8400 2703
spec 12298 1 12299
spec 12292 11066 12300
subst 12215 12223 12216 12289 12301
subst 12215 12216 11776 12221 12302
refl 12212
law 12304
subst 12214 12207 11776 12303 12305
+ 1 12209
= 12210 12307
refl 12208
law 12309
subst 12308 11687 11628 11726 12310
subst 12211 12212 12195 12306 12311
spec 11334 11686 11340
subst 12194 12208 12195 12312 12313
subst 12194 12195 11778 12206 12314
* 11279 8710
* 11281 859
= 12317 11332
refl 12316
law 12319
subst 12318 8710 11686 11751 12320
* 1 859
= 9847 12322
refl 8711
law 12324
subst 12323 859 11279 11370 12325
subst 12191 12316 12192 12321 12326
subst 12191 12192 11778 12315 12327
refl 8712
law 12329
subst 12190 8711 11778 12328 12330
subst 9849 12179 11780 12188 12331
subst 9849 11780 10553 12178 12332
subst 9849 10553 9856 11773 12333
subst 9849 9856 8713 10524 12334
mp 8714 9846 12335
mp 8709 2703 12336
intro 12337
gen 12338
mp 7410 7411 12339
intro 12340
dne 12341
mp 8678 2703 12342
intro 12343
gen 12344
mp 7410 7411 12345
intro 12346
dne 12347
mp 8646 2703 12348
intro 12349
gen 12350
mp 7410 7411 12351
intro 12352
dne 12353
intro 12354
intro 12355
intro 12356
gen 12357
gen 12358
gen 12359
gen 12360
gen 12361
mp 1729 8621 12362
intro 12363
mp 1216 2703 2703
intro 12365
intro 12366
mp 1218 2703 12367
intro 12368
dne 12369
spec 1111 117 2703
mp 1039 12371 2703
intro 12372
mp 1113 12370 12373
= 7501 117
= 7502 132
* 3588 539
= 12377 384
* 11649 710
= 12379 532
* 11440 815
= 12381 1
= 1 539
= 2853 1127
imp 12384 89
all 12385
imp 12386 89
+ 1132 815
= 17 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12387 12393
imp 12394 89
imp 12395 89
imp 1123 12396
imp 12397 89
imp 12398 89
imp 757 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
= 4638 2789
imp 12408 89
all 12409
imp 12410 89
+ 2794 758
= 17 12412
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
imp 12411 12417
imp 12418 89
imp 12419 89
imp 2786 12420
imp 12421 89
imp 12422 89
imp 757 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
= 685 2789
imp 12432 89
all 12433
imp 12434 89
+ 2794 117
= 17 12436
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 12435 12441
imp 12442 89
imp 12443 89
imp 2786 12444
imp 12445 89
imp 12446 89
imp 757 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
= 539 1
imp 12455 12456
imp 12431 12457
= 685 2874
imp 12459 89
all 12460
imp 12461 89
+ 2879 117
= 17 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 12462 12468
imp 12469 89
imp 12470 89
imp 2871 12471
imp 12472 89
imp 12473 89
imp 757 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
imp 12482 109
imp 3344 12483
all 12484
spec 1446 758 2703
spec 12485 532 12486
spec 12458 17 12487
mp 12407 12488 2703
mp 1152 12489 2703
refl 532
law 12491
subst 12383 532 17 12490 12492
* 11066 815
= 12494 117
= 1 532
= 2768 1164
imp 12497 89
all 12498
imp 12499 89
+ 1169 710
= 17 12501
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 12500 12506
imp 12507 89
imp 12508 89
imp 1160 12509
imp 12510 89
imp 12511 89
imp 757 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
= 685 1127
imp 12521 89
all 12522
imp 12523 89
+ 1132 117
= 17 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 12524 12530
imp 12531 89
imp 12532 89
imp 1123 12533
imp 12534 89
imp 12535 89
imp 757 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
all 12542
imp 12543 89
= 532 1
imp 12544 12545
imp 12407 12546
imp 12455 109
imp 3055 12548
all 12549
spec 1446 815 2703
spec 12550 384 12551
spec 12547 5 12552
mp 12520 12553 2703
mp 1189 12554 2703
refl 384
law 12556
subst 12496 384 5 12555 12557
* 70 815
= 12559 117
= 1 384
= 1102 1518
imp 12562 89
all 12563
imp 12564 89
+ 1523 539
= 17 12566
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 12565 12571
imp 12572 89
imp 12573 89
imp 1515 12574
imp 12575 89
imp 12576 89
imp 757 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
= 2768 1483
imp 12586 89
all 12587
imp 12588 89
+ 1488 710
= 17 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 12589 12595
imp 12596 89
imp 12597 89
imp 1480 12598
imp 12599 89
imp 12600 89
imp 757 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
imp 9750 3587
imp 12609 12610
= 685 1164
imp 12612 89
all 12613
imp 12614 89
+ 1169 117
= 17 12616
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 12615 12621
imp 12622 89
imp 12623 89
imp 1160 12624
imp 12625 89
imp 12626 89
imp 757 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 12635 109
imp 1189 12636
all 12637
spec 1446 539 2703
spec 12638 132 12639
spec 12611 1 12640
mp 12585 12641 2703
imp 531 782
all 12643
all 12644
* 303 5
s 12646
= 582 12647
imp 12648 89
all 12649
imp 12650 89
* 1 12647
+ 12652 132
= 17 12653
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 12651 12658
imp 12659 89
imp 12660 89
imp 12645 12661
imp 12662 89
imp 12663 89
imp 757 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
= 1114 2972
+ 1 132
+ 1 710
= 12674 12675
= 132 710
imp 12676 12677
= 12182 13
= 384 5
imp 12679 12680
all 12681
spec 46 117 2703
spec 12682 539 12683
spec 12678 815 12684
+ 758 132
= 12686 1
= 1 3005
refl 2972
law 12689
subst 12688 2972 758 2703 12690
subst 12687 758 2972 12691 2703
mp 12673 12685 12692
subst 12672 117 539 12693 2703
mp 3664 12642 12694
refl 132
law 12696
subst 12561 132 1 12695 12697
subst 12560 1 132 12698 2703
subst 12495 5 384 12558 12699
subst 12382 17 532 12493 12700
intro 12701
mp 1191 2703 2703
intro 12703
intro 12704
mp 1193 2703 12705
intro 12706
dne 12707
mp 1191 12702 12708
intro 12709
mp 885 2703 2703
intro 12711
intro 12712
mp 1193 2703 12713
intro 12714
dne 12715
mp 885 12710 12716
intro 12717
mp 1194 2703 2703
intro 12719
intro 12720
mp 1196 2703 12721
intro 12722
dne 12723
mp 1194 12718 12724
intro 12725
mp 1189 2703 2703
intro 12727
intro 12728
mp 1196 2703 12729
intro 12730
dne 12731
mp 1189 12726 12732
intro 12733
mp 1197 2703 2703
intro 12735
intro 12736
mp 1199 2703 12737
intro 12738
dne 12739
mp 1197 12734 12740
intro 12741
mp 1152 2703 2703
intro 12743
intro 12744
mp 1199 2703 12745
intro 12746
dne 12747
mp 1152 12742 12748
intro 12749
mp 1200 2703 2703
intro 12751
intro 12752
mp 1202 2703 12753
intro 12754
dne 12755
mp 1200 12750 12756
intro 12757
mp 1115 2703 2703
intro 12759
intro 12760
mp 1202 2703 12761
intro 12762
dne 12763
mp 1115 12758 12764
intro 12765
mp 1203 12766 2703
mp 12380 2703 12767
intro 12768
gen 12769
mp 1205 2703 12770
intro 12771
dne 12772
mp 12378 2703 12773
intro 12774
gen 12775
mp 1208 2703 12776
intro 12777
dne 12778
mp 12376 2703 12779
intro 12780
gen 12781
mp 1211 2703 12782
intro 12783
dne 12784
mp 12375 2703 12785
intro 12786
gen 12787
mp 1214 12374 12788
intro 12789
dne 12790
intro 12791
intro 12792
intro 12793
intro 12794
intro 12795
gen 12796
gen 12797
gen 12798
gen 12799
gen 12800
gen 12801
gen 12802
mp 1459 12364 12803
intro 12804
= 582 8530
imp 12806 89
all 12807
imp 12808 89
+ 8535 132
= 17 12810
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
imp 12809 12815
imp 12816 89
imp 12817 89
imp 8528 12818
imp 12819 89
imp 12820 89
imp 757 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 8555 109
imp 12829 12830
all 12831
all 12832
imp 1446 12833
all 12834
imp 1346 109
imp 1287 12836
all 12837
all 12838
ind 1446
spec 1348 5 2703
mp 1287 12841 2703
subst 3638 51 1 8516 12842
intro 12843
intro 12844
gen 12845
gen 12846
mp 12839 12840 12847
= 17 308
imp 12849 89
imp 885 12850
imp 12851 89
imp 12852 89
all 12853
= 174 787
imp 12855 89
all 12856
imp 12857 89
imp 12858 782
all 12859
all 12860
* 5413 5
s 12862
= 685 12863
imp 12864 89
all 12865
imp 12866 89
* 1 12863
+ 12868 117
= 17 12869
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
imp 12867 12874
imp 12875 89
imp 12876 89
imp 12861 12877
imp 12878 89
imp 12879 89
imp 757 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
= 5 591
imp 12889 89
imp 7461 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12888 12895
spec 1417 17 2703
spec 12896 5 12897
mp 12829 12898 2703
= 17 591
imp 12900 89
imp 7461 12901
imp 12902 89
imp 12903 89
all 12904
= 582 12863
imp 12906 89
all 12907
imp 12908 89
+ 12868 132
= 17 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12909 12915
imp 12916 89
imp 12917 89
imp 12861 12918
imp 12919 89
imp 12920 89
imp 757 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
= 174 1048
imp 12930 89
all 12931
imp 12932 89
imp 12933 782
all 12934
all 12935
* 5781 5
s 12937
= 685 12938
imp 12939 89
all 12940
imp 12941 89
* 1 12938
+ 12943 117
= 17 12944
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
imp 12942 12949
imp 12950 89
imp 12951 89
imp 12936 12952
imp 12953 89
imp 12954 89
imp 757 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
= 5 8710
imp 12964 89
imp 7408 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12963 12970
spec 1417 117 2703
spec 12971 5 12972
mp 12929 12973 2703
= 9866 1
mp 12900 2703 2703
intro 12976
intro 12977
mp 12902 2703 12978
intro 12979
dne 12980
subst 6155 17 591 12981 6157
= 9866 8710
imp 7408 3638
imp 814 12984
imp 3637 109
imp 1825 12986
all 12987
spec 12988 5 2703
spec 12985 1 12989
= 117 588
imp 12991 89
imp 850 12992
mp 850 2703 2703
intro 12994
intro 12995
mp 12993 2703 12996
intro 12997
dne 12998
mp 850 12990 12999
mp 7461 2703 2703
intro 13001
intro 13002
mp 12902 2703 13003
intro 13004
dne 13005
mp 7461 13000 13006
refl 588
law 13008
subst 12983 5 1 13007 13009
subst 12975 591 17 12982 13010
mp 12991 2703 2703
intro 13012
intro 13013
mp 12993 2703 13014
intro 13015
dne 13016
subst 7500 588 17 13011 13017
mp 6132 2703 13018
intro 13019
gen 13020
mp 12905 12974 13021
intro 13022
dne 13023
mp 37 2703 13024
intro 13025
gen 13026
mp 12854 12899 13027
intro 13028
dne 13029
intro 13030
intro 13031
gen 13032
gen 13033
intro 13034
gen 13035
mp 12835 12848 13036
mp 1447 12805 13037
intro 13038
imp 12854 89
= 117 591
imp 13041 89
imp 7461 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
s 9866
= 7 13048
imp 13049 89
all 13050
imp 13051 89
* 1 13048
+ 13053 5
= 117 13054
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 13052 13059
imp 13060 89
imp 13061 89
all 13062
= 384 338
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 327 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
all 13073
spec 355 5 2703
spec 13074 1 13075
spec 353 117 13076
= 132 8710
imp 13078 89
imp 7408 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
spec 13082 1 2703
= 132 750
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
imp 748 13090
imp 13091 89
= 532 338
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
imp 327 13097
imp 13098 89
= 532 774
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 772 13104
imp 13105 89
imp 13099 13106
imp 854 13107
all 13108
all 13109
= 174 860
imp 13111 89
all 13112
imp 13113 89
+ 865 17
= 132 13115
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
imp 13114 13120
imp 13121 89
imp 13122 89
imp 13110 13123
imp 13124 89
imp 13125 89
imp 13092 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
spec 7459 17 2703
s 9891
= 742 13133
imp 13134 89
all 13135
imp 13136 89
* 1 13133
+ 13138 51
= 117 13139
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
imp 13137 13144
imp 13145 89
* 766 132
s 13147
= 765 13148
imp 13149 89
all 13150
imp 13151 89
* 1 13148
+ 13153 763
= 384 13154
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
imp 13152 13159
imp 13160 89
imp 967 13161
imp 1377 13162
all 13163
all 13164
imp 13165 13062
imp 13166 89
imp 13167 89
imp 13146 13168
imp 13169 89
spec 13129 5 2703
mp 13146 2703 2703
= 7 404
imp 13173 89
all 13174
imp 13175 89
* 1 404
+ 13177 5
= 532 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 13176 13183
imp 13184 89
+ 12647 1
* 5045 384
s 13187
= 13186 13188
imp 13189 89
all 13190
imp 13191 89
* 1 13188
+ 13193 12646
= 532 13194
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 13192 13199
imp 13200 89
imp 13185 13201
imp 5927 13202
* 766 532
s 13204
= 765 13205
imp 13206 89
all 13207
imp 13208 89
* 1 13205
+ 13210 763
= 539 13211
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 13209 13216
imp 13217 89
imp 548 13218
imp 12933 13219
all 13220
spec 13221 5 2703
spec 13203 1 13222
= 2447 823
imp 13224 89
all 13225
imp 13226 89
= 685 5
imp 13228 89
all 13229
imp 13230 89
imp 3029 13231
imp 5894 13232
imp 113 6140
imp 5280 13234
all 13235
spec 130 6 2703
spec 13236 532 13237
spec 13233 858 13238
mp 1377 13239 2703
spec 107 532 2703
mp 13227 13240 13241
mp 8525 13223 13242
mp 967 13243 2703
intro 13244
intro 13245
gen 13246
gen 13247
mp 13165 2703 13248
mp 13061 13249 2703
intro 13250
mp 13167 13172 13251
intro 13252
mp 13170 13171 13253
intro 13254
mp 13131 13132 13255
intro 13256
mp 7461 2703 13257
+ 1382 1
* 1648 17
s 13260
= 13259 13261
imp 13262 89
all 13263
imp 13264 89
* 1 13261
+ 13266 1381
= 117 13267
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
imp 13265 13272
imp 13273 89
= 582 13261
imp 13275 89
all 13276
imp 13277 89
+ 13266 132
= 117 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 13278 13284
imp 13285 89
* 5413 117
s 13287
= 786 13288
imp 13289 89
all 13290
imp 13291 89
* 1 13288
+ 13293 384
= 132 13294
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13292 13299
imp 13300 89
= 7 13288
imp 13302 89
all 13303
imp 13304 89
+ 13293 5
= 132 13306
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
imp 13305 13311
imp 13312 89
imp 13313 7500
imp 13301 13314
* 5781 132
s 13316
= 174 13317
imp 13318 89
all 13319
imp 13320 89
* 1 13317
+ 13322 17
= 384 13323
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
imp 13321 13328
imp 13329 89
= 7 13317
imp 13331 89
all 13332
imp 13333 89
+ 13322 5
= 384 13335
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 13334 13340
imp 13341 89
imp 13342 109
imp 13330 13343
all 13344
= 174 404
imp 13346 89
all 13347
imp 13348 89
+ 13177 17
= 532 13350
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
imp 13349 13355
imp 13356 89
imp 13185 109
imp 13357 13358
all 13359
all 13360
= 539 482
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
imp 480 13366
imp 13367 89
= 539 637
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 636 13373
imp 13374 89
imp 13375 109
imp 13368 13376
all 13377
all 13378
all 13379
spec 650 17 2703
spec 13380 5 13381
spec 13361 581 13382
spec 13345 117 13383
spec 13315 591 13384
mp 13286 13385 2703
= 786 583
imp 13387 89
all 13388
imp 13389 89
= 2144 858
imp 13391 89
all 13392
imp 13393 89
s 9869
= 7 13395
imp 13396 89
all 13397
imp 13398 89
* 1 13395
+ 13400 5
= 132 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13399 13406
imp 13407 89
+ 860 1
= 13409 13288
imp 13410 89
all 13411
imp 13412 89
+ 13293 859
= 132 13414
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 13413 13419
imp 13420 89
imp 13408 13421
imp 13394 13422
imp 8525 13162
all 13424
spec 13425 132 2703
spec 13423 1 13426
spec 97 581 2703
mp 13390 13427 13428
mp 13061 13429 2703
mp 13274 13386 13430
mp 13041 13258 13431
intro 13432
mp 13044 13085 13433
intro 13434
mp 13084 2703 13435
intro 13436
gen 13437
mp 13063 13077 13438
intro 13439
dne 13440
intro 13441
mp 1361 2703 2703
intro 13443
intro 13444
mp 1363 2703 13445
intro 13446
dne 13447
mp 1361 13442 13448
intro 13449
mp 999 2703 2703
intro 13451
intro 13452
mp 1363 2703 13453
intro 13454
dne 13455
mp 999 13450 13456
intro 13457
mp 1364 2703 2703
intro 13459
intro 13460
mp 1366 2703 13461
intro 13462
dne 13463
mp 1364 13458 13464
intro 13465
mp 757 2703 2703
intro 13467
intro 13468
mp 1366 2703 13469
intro 13470
dne 13471
mp 757 13466 13472
intro 13473
mp 1367 13474 2703
mp 13047 2703 13475
intro 13476
gen 13477
mp 1369 2703 13478
intro 13479
dne 13480
mp 13040 2703 13481
intro 13482
gen 13483
mp 1372 2703 13484
intro 13485
dne 13486
intro 13487
gen 13488
gen 13489
mp 1418 13039 13490
intro 13491
= 5 51
= 17 51
= 582 13133
imp 13495 89
all 13496
imp 13497 89
+ 13138 132
= 117 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13498 13504
imp 13505 89
= 7 13133
imp 13507 89
all 13508
imp 13509 89
+ 13138 5
= 117 13511
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 13510 13516
imp 13517 89
imp 13518 3930
imp 13506 13519
s 9894
= 174 13521
imp 13522 89
all 13523
imp 13524 89
* 1 13521
+ 13526 17
= 132 13527
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
imp 13525 13532
imp 13533 89
= 7 13521
imp 13535 89
all 13536
imp 13537 89
+ 13526 5
= 132 13539
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 13538 13544
imp 13545 89
imp 13546 109
imp 13534 13547
all 13548
= 532 482
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 480 13554
imp 13555 89
= 532 637
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 636 13561
imp 13562 89
imp 13563 109
imp 13556 13564
all 13565
all 13566
all 13567
spec 650 5 2703
spec 13568 1 13569
spec 648 0 13570
spec 13549 17 13571
spec 13520 51 13572
mp 1334 13573 2703
mp 757 13574 2703
intro 13575
mp 1334 2703 2703
intro 13577
intro 13578
mp 1336 2703 13579
intro 13580
dne 13581
mp 1334 13576 13582
intro 13583
mp 925 2703 2703
intro 13585
intro 13586
mp 1336 2703 13587
intro 13588
dne 13589
mp 925 13584 13590
intro 13591
mp 1337 2703 2703
intro 13593
intro 13594
mp 1339 2703 13595
intro 13596
dne 13597
mp 1337 13592 13598
intro 13599
mp 1339 2703 13469
intro 13601
dne 13602
mp 757 13600 13603
intro 13604
mp 1340 13605 2703
mp 13494 2703 13606
intro 13607
gen 13608
mp 1342 2703 13609
intro 13610
dne 13611
mp 13493 2703 13612
intro 13613
gen 13614
mp 1345 2703 13615
intro 13616
dne 13617
intro 13618
gen 13619
mp 1349 13492 13620
intro 13621
imp 209 89
spec 579 1 2703
spec 578 5 13624
mp 13623 13625 2703
mp 191 2703 13626
intro 13627
dne 13628
intro 13629
gen 13630
gen 13631
mp 1322 13622 13632
intro 13633
imp 922 1236
= 2 17
imp 13636 89
all 13637
imp 13638 89
= 1238 384
imp 814 1296
imp 13641 89
imp 13642 89
imp 13640 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13639 13657
imp 13658 89
imp 13635 13659
imp 13660 89
* 55 51
= 13662 1
+ 0 5
= 13664 5
+ 0 17
= 13666 17
= 13662 5
= 685 0
imp 13669 89
all 13670
imp 13671 89
imp 13672 1236
= 2 117
imp 13674 89
all 13675
imp 13676 89
= 1238 532
imp 1075 1296
imp 13679 89
imp 13680 89
imp 13678 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13677 13695
imp 13696 89
imp 13673 13697
imp 13698 89
imp 13668 13699
imp 1407 13700
imp 937 13701
imp 1442 13702
imp 13667 13703
= 1238 117
= 582 0
imp 13706 89
all 13707
imp 13708 89
imp 13709 1236
= 1238 539
imp 1801 1296
imp 13712 89
imp 13713 89
imp 13711 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 2954 13728
imp 13729 89
imp 13710 13730
imp 13731 89
imp 1289 13732
imp 885 13733
imp 1287 13734
imp 2754 13735
imp 13705 13736
all 13737
+ 0 132
= 13739 132
= 786 0
imp 13741 89
all 13742
imp 13743 89
imp 13744 1236
= 2 384
imp 13746 89
all 13747
imp 13748 89
= 1238 710
imp 1508 1296
imp 13751 89
imp 13752 89
imp 13750 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13749 13767
imp 13768 89
imp 13745 13769
imp 13770 89
imp 1289 13771
imp 7461 13772
imp 1287 13773
imp 1263 13774
imp 13740 13775
all 13776
all 13777
= 2144 0
imp 13779 89
all 13780
imp 13781 89
imp 13782 1236
= 2 532
imp 13784 89
all 13785
imp 13786 89
= 1238 815
imp 2180 1296
imp 13789 89
imp 13790 89
imp 13788 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 13787 13805
imp 13806 89
imp 13783 13807
imp 13808 89
imp 1289 13809
imp 885 13810
imp 1287 13811
imp 814 13812
imp 13640 13813
all 13814
all 13815
all 13816
= 1102 0
imp 13818 89
all 13819
imp 13820 89
imp 13821 1107
= 2 539
imp 13823 89
all 13824
imp 13825 89
= 1238 758
imp 1287 1195
imp 13828 89
imp 13829 89
imp 1152 13830
imp 13831 89
imp 13832 89
imp 13827 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 13826 13847
imp 13848 89
imp 13822 13849
imp 13850 89
imp 1101 13851
imp 885 13852
imp 1287 13853
imp 1075 13854
imp 13678 13855
all 13856
all 13857
all 13858
all 13859
spec 7352 0 7353
spec 13860 51 13861
spec 13817 5 13862
spec 13778 1 13863
spec 13738 51 13864
spec 13704 1 13865
spec 3 5 2703
mp 13665 13866 13867
mp 992 13868 2703
mp 937 13869 2703
mp 992 13870 2703
* 743 51
= 13872 1
= 13872 52
refl 13662
law 13875
subst 13874 55 1 11740 13876
subst 13873 52 1 7369 13877
mp 13663 13871 13878
mp 13661 2703 13879
intro 13880
gen 13881
mp 1035 7114 13882
intro 13883
dne 13884
gen 13885
mp 1318 13634 13886
intro 13887
spec 186 532 2703
= 2768 5
imp 13890 89
all 13891
imp 13892 89
imp 2451 13893
imp 2772 13894
= 2853 17
imp 13896 89
all 13897
imp 13898 89
= 2853 5
imp 13900 89
all 13901
imp 13902 89
imp 113 13903
imp 13899 13904
all 13905
spec 130 858 2703
spec 13906 384 13907
spec 13895 532 13908
mp 1106 13909 2703
mp 1113 13910 12373
mp 7272 13889 13911
intro 13912
dne 13913
intro 13914
mp 1108 2703 13915
= 2653 815
imp 3637 3679
imp 13918 89
imp 13919 89
imp 2204 13920
imp 13921 89
imp 13922 89
imp 2180 13923
imp 13924 89
imp 13925 89
imp 13917 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
spec 1213 117 2703
= 2658 710
= 1102 1483
imp 13940 89
all 13941
imp 13942 89
+ 1488 539
= 17 13944
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
imp 13943 13949
imp 13950 89
imp 13951 89
imp 1480 13952
imp 13953 89
imp 13954 89
imp 757 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 10148 89
imp 7408 13964
imp 13965 89
imp 13966 89
imp 1543 13967
imp 13968 89
imp 13969 89
imp 13963 13970
imp 13971 89
imp 13972 89
imp 13939 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
spec 13935 17 2703
= 5658 539
= 2144 1518
imp 13984 89
all 13985
imp 13986 89
+ 1523 532
= 17 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13987 13993
imp 13994 89
imp 13995 89
imp 1515 13996
imp 13997 89
imp 13998 89
imp 757 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 10140 89
imp 7461 14008
imp 14009 89
imp 14010 89
imp 1075 14011
imp 14012 89
imp 14013 89
imp 14007 14014
imp 14015 89
imp 14016 89
imp 13983 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
spec 13979 5 2703
spec 14020 1 2703
mp 1039 2703 2703
mp 1075 2703 2703
mp 1101 12711 2703
intro 14027
mp 1622 3847 14028
intro 14029
mp 1739 14026 14030
intro 14031
mp 1742 14025 14032
intro 14033
mp 1745 14024 14034
intro 14035
mp 14022 14023 14036
intro 14037
mp 13981 13982 14038
intro 14039
mp 13937 13938 14040
intro 14041
intro 14042
mp 1216 13916 14043
intro 14044
intro 14045
intro 14046
intro 14047
intro 14048
intro 14049
gen 14050
gen 14051
gen 14052
gen 14053
gen 14054
gen 14055
gen 14056
mp 1231 13888 14057
intro 14058
imp 1373 89
all 14060
imp 14061 89
imp 1036 14062
all 14063
imp 1346 89
all 14065
imp 14066 89
ind 1036
spec 14065 51 2703
mp 937 14069 2703
intro 14070
mp 14067 14068 14071
imp 8555 89
all 14073
imp 14074 89
spec 14073 58 2703
* 583 117
s 14077
+ 14078 1
= 14079 8530
imp 14080 89
all 14081
imp 14082 89
+ 8535 14077
= 17 14084
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
imp 14083 14089
imp 14090 89
imp 14091 89
imp 8528 14092
imp 14093 89
imp 14094 89
imp 757 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 1407 14103
spec 1032 5 2703
spec 14104 1 14105
mp 992 14106 2703
mp 1030 14076 14107
intro 14108
mp 14075 2703 14109
intro 14110
gen 14111
mp 1035 2703 14112
intro 14113
dne 14114
intro 14115
gen 14116
mp 14064 14072 14117
mp 1037 14059 14118
intro 14119
* 583 132
s 14121
+ 14122 1
= 14123 8530
imp 14124 89
all 14125
imp 14126 89
+ 8535 14121
= 17 14128
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 14127 14133
imp 14134 89
imp 14135 89
imp 8528 14136
imp 14137 89
imp 14138 89
imp 757 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
* 858 384
s 14148
+ 14149 1
= 14150 12863
imp 14151 89
all 14152
imp 14153 89
+ 12868 14148
= 17 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 14154 14160
imp 14161 89
imp 14162 89
imp 12861 14163
imp 14164 89
imp 14165 89
imp 757 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
= 7 401
imp 14175 89
all 14176
imp 14177 89
* 1 401
+ 14179 5
= 532 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14178 14185
imp 14186 89
imp 14187 345
imp 12858 14188
all 14189
all 14190
imp 14191 89
imp 14162 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 548 345
imp 12933 14200
all 14201
all 14202
imp 14203 89
imp 12951 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
* 303 17
= 815 712
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 709 14218
imp 14219 89
imp 14220 345
imp 703 14221
all 14222
all 14223
imp 14224 89
imp 699 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
all 14233
all 14234
spec 735 5 2703
spec 14235 1 14236
spec 733 303 14237
spec 14212 14213 14238
* 823 532
s 14240
+ 14241 1
= 14242 12938
imp 14243 89
all 14244
imp 14245 89
+ 12943 14240
= 17 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 14246 14252
imp 14253 89
imp 14254 89
imp 12936 14255
imp 14256 89
imp 14257 89
imp 757 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
* 787 539
s 14267
+ 14268 1
= 14269 6037
imp 14270 89
all 14271
imp 14272 89
+ 6042 14267
= 17 14274
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
imp 14273 14279
imp 14280 89
imp 14281 89
imp 6035 14282
imp 14283 89
imp 14284 89
imp 757 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
= 117 750
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
imp 748 14298
imp 14299 89
= 384 774
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
imp 772 14305
imp 14306 89
imp 13070 14307
imp 12933 14308
all 14309
all 14310
= 117 14247
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 14246 14316
imp 14317 89
imp 14318 89
imp 14311 14319
imp 14320 89
imp 14321 89
imp 14300 14322
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
spec 14291 5 2703
spec 14325 1 2703
= 742 13521
imp 14330 89
all 14331
imp 14332 89
+ 13526 51
= 132 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
imp 14333 14339
imp 14340 89
= 236 858
imp 14342 89
all 14343
imp 14344 89
= 236 823
imp 14346 89
all 14347
imp 14348 89
* 51 132
s 14350
= 7 14351
imp 14352 89
all 14353
imp 14354 89
* 1 14351
+ 14356 5
= 384 14357
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 14355 14362
imp 14363 89
imp 14364 13518
imp 14349 14365
spec 14190 0 2703
spec 14366 51 14367
spec 240 384 2703
mp 14345 14368 14369
mp 14341 14370 2703
mp 757 2703 14371
= 5 539
imp 14373 89
* 766 384
s 14375
= 765 14376
imp 14377 89
all 14378
imp 14379 89
* 1 14376
+ 14381 763
= 532 14382
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 14380 14387
imp 14388 89
= 6018 787
imp 14390 89
all 14391
imp 14392 89
= 5046 1048
imp 14394 89
all 14395
imp 14396 89
* 5045 532
s 14398
= 7 14399
imp 14400 89
all 14401
imp 14402 89
* 1 14399
+ 14404 5
= 539 14405
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 14403 14410
imp 14411 89
* 5045 132
s 14413
= 7 14414
imp 14415 89
all 14416
imp 14417 89
* 1 14414
+ 14419 5
= 384 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 14418 14425
imp 14426 89
imp 14412 14427
imp 14397 14428
imp 719 14187
imp 6032 14430
all 14431
spec 14432 6 2703
spec 14429 58 14433
= 5046 6
imp 14435 89
all 14436
imp 14437 89
imp 13231 14438
spec 180 6 2703
spec 14439 539 14440
mp 854 14441 2703
mp 14393 14434 14442
= 685 815
imp 14444 89
all 14445
imp 14446 89
* 303 532
s 14448
= 7 14449
imp 14450 89
all 14451
imp 14452 89
* 1 14449
+ 14454 5
= 539 14455
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 14453 14460
imp 14461 89
= 13186 14399
imp 14463 89
all 14464
imp 14465 89
+ 14404 12646
= 539 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 14466 14472
imp 14473 89
imp 14462 14474
imp 14447 14475
* 766 539
s 14477
= 765 14478
imp 14479 89
all 14480
imp 14481 89
* 1 14478
+ 14483 763
= 710 14484
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 14482 14489
imp 14490 89
imp 719 14491
imp 762 14492
all 14493
spec 14494 5 2703
spec 14476 1 14495
mp 854 14496 2703
all 14432
imp 1922 953
all 14499
all 14500
= 685 1048
imp 14502 89
all 14503
imp 14504 89
imp 644 14462
imp 14505 14506
imp 14501 14507
* 173 815
s 14509
= 7 14510
imp 14511 89
all 14512
imp 14513 89
* 1 14510
+ 14515 5
= 758 14516
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
imp 14514 14521
imp 14522 89
imp 14523 719
imp 1588 14524
all 14525
all 14526
imp 14187 719
imp 6032 14528
imp 14527 14529
all 14530
* 173 758
s 14532
= 7 14533
imp 14534 89
all 14535
imp 14536 89
* 1 14533
+ 14538 5
= 1040 14539
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 14537 14544
imp 14545 89
imp 14546 952
imp 531 14547
all 14548
all 14549
imp 548 952
imp 960 14551
imp 14550 14552
all 14553
all 14554
* 173 1040
s 14556
= 7 14557
imp 14558 89
all 14559
imp 14560 89
* 1 14557
+ 14562 5
= 1161 14563
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
imp 14561 14568
imp 14569 89
= 758 541
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
imp 538 14575
imp 14576 89
imp 14570 14577
imp 531 14578
all 14579
all 14580
= 710 663
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 661 14586
imp 14587 89
imp 14588 14523
imp 960 14589
imp 14581 14590
all 14591
all 14592
all 14593
* 173 1161
s 14595
= 7 14596
imp 14597 89
all 14598
imp 14599 89
* 1 14596
+ 14601 5
= 1124 14602
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 14600 14607
imp 14608 89
imp 14609 548
imp 531 14610
all 14611
all 14612
imp 967 14546
imp 960 14614
imp 14613 14615
all 14616
all 14617
all 14618
all 14619
= 1153 945
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 943 14625
imp 14626 89
imp 14627 548
imp 531 14628
all 14629
all 14630
= 1161 541
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 538 14636
imp 14637 89
imp 967 14638
imp 960 14639
imp 14631 14640
all 14641
all 14642
all 14643
all 14644
all 14645
spec 976 384 2703
spec 14646 132 14647
spec 14620 117 14648
spec 14594 17 14649
spec 14555 823 14650
spec 14531 5 14651
spec 14508 1 14652
mp 14498 14653 2703
mp 12858 14654 2703
mp 345 14655 2703
mp 14187 14497 14656
mp 14389 14443 14657
intro 14658
= 25 710
imp 14660 89
all 14661
imp 14662 89
imp 3638 89
imp 14664 13231
imp 126 14665
spec 215 5 2703
spec 14666 539 14667
= 685 6
imp 14669 89
all 14670
imp 14671 89
imp 14672 126
spec 272 5 2703
spec 14673 539 14674
mp 12858 14675 2703
mp 14663 14668 14676
mp 14374 14677 2703
mp 854 14659 14678
mp 781 2703 14679
intro 14680
* 6 17
s 14682
+ 14683 1
s 6
* 14685 132
s 14686
= 14684 14687
imp 14688 89
all 14689
imp 14690 89
* 1 14687
+ 14692 14682
= 384 14693
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
imp 14691 14698
imp 14699 89
subst 3221 5 539 2703 3567
+ 1050 1
* 1926 132
s 14703
= 14702 14704
imp 14705 89
all 14706
imp 14707 89
* 1 14704
+ 14709 1049
= 384 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14708 14715
imp 14716 89
= 7 8716
imp 14718 89
all 14719
imp 14720 89
* 1 8716
+ 14722 5
= 132 14723
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 14721 14728
imp 14729 89
= 1102 8716
imp 14731 89
all 14732
imp 14733 89
+ 14722 539
= 132 14735
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
imp 14734 14740
imp 14741 89
= 2768 8743
imp 14743 89
all 14744
imp 14745 89
* 1 8743
+ 14747 710
= 384 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14746 14753
imp 14754 89
= 7 8743
imp 14756 89
all 14757
imp 14758 89
+ 14747 5
= 384 14760
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 14759 14765
imp 14766 89
imp 14767 12456
imp 14755 14768
= 174 8770
imp 14770 89
all 14771
imp 14772 89
* 1 8770
+ 14774 17
= 532 14775
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
imp 14773 14780
imp 14781 89
= 7 8770
imp 14783 89
all 14784
imp 14785 89
+ 14774 5
= 532 14787
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 14786 14792
imp 14793 89
imp 14794 109
imp 14782 14795
all 14796
= 174 14449
imp 14798 89
all 14799
imp 14800 89
+ 14454 17
= 539 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14801 14807
imp 14808 89
imp 14462 109
imp 14809 14810
all 14811
all 14812
= 710 482
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
imp 480 14818
imp 14819 89
= 710 637
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 636 14825
imp 14826 89
imp 14827 109
imp 14820 14828
all 14829
all 14830
all 14831
spec 650 117 2703
spec 14832 17 14833
spec 14813 539 14834
spec 14797 532 14835
spec 14769 1 14836
* 787 384
s 14838
= 1102 14839
imp 14840 89
all 14841
imp 14842 89
* 1 14839
+ 14844 539
= 532 14845
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 14843 14850
imp 14851 89
= 2768 787
imp 14853 89
all 14854
imp 14855 89
= 2853 1048
imp 14857 89
all 14858
imp 14859 89
* 1048 532
s 14861
= 7 14862
imp 14863 89
all 14864
imp 14865 89
* 1 14862
+ 14867 5
= 539 14868
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14866 14873
imp 14874 89
imp 14875 14767
imp 14860 14876
spec 14432 539 2703
spec 14877 532 14878
spec 97 823 2703
mp 14856 14879 14880
mp 14852 14881 2703
mp 14742 14837 14882
= 174 445
imp 14884 89
all 14885
imp 14886 89
* 1 445
+ 14888 17
= 384 14889
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 14887 14894
imp 14895 89
subst 14896 5 539 2703 2703
mp 14730 14883 14897
subst 14717 532 1 14898 2703
subst 14700 539 5 14701 14899
mp 781 2703 14900
intro 14901
mp 14374 14681 14902
intro 14903
dne 14904
intro 14905
intro 14906
gen 14907
gen 14908
mp 12861 2703 14909
mp 14162 14910 2703
intro 14911
mp 14165 14372 14912
intro 14913
mp 14168 14329 14914
intro 14915
mp 14327 14328 14916
intro 14917
intro 14918
mp 14191 2703 2703
intro 14920
intro 14921
mp 14193 2703 14922
intro 14923
dne 14924
mp 14191 14919 14925
intro 14926
mp 14162 2703 2703
intro 14928
intro 14929
mp 14193 2703 14930
intro 14931
dne 14932
mp 14162 14927 14933
intro 14934
mp 14194 14935 2703
mp 14293 2703 14936
intro 14937
gen 14938
mp 14196 2703 14939
intro 14940
dne 14941
mp 14266 2703 14942
intro 14943
gen 14944
mp 14199 14239 14945
intro 14946
dne 14947
intro 14948
mp 699 2703 2703
intro 14950
intro 14951
mp 982 2703 14952
intro 14953
dne 14954
mp 699 14949 14955
intro 14956
mp 980 2703 2703
intro 14958
intro 14959
mp 982 2703 14960
intro 14961
dne 14962
mp 980 14957 14963
intro 14964
mp 983 2703 2703
intro 14966
intro 14967
mp 985 2703 14968
intro 14969
dne 14970
mp 983 14965 14971
intro 14972
mp 985 2703 13469
intro 14974
dne 14975
mp 757 14973 14976
intro 14977
mp 986 14978 2703
mp 14174 2703 14979
intro 14980
gen 14981
mp 988 2703 14982
intro 14983
dne 14984
mp 14147 2703 14985
intro 14986
gen 14987
mp 991 2703 14988
intro 14989
dne 14990
intro 14991
gen 14992
gen 14993
mp 1033 14120 14994
intro 14995
* 303 539
s 14997
= 7 14998
imp 14999 89
all 15000
imp 15001 89
* 1 14998
+ 15003 5
= 710 15004
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
imp 15002 15009
imp 15010 89
imp 15011 89
all 15012
imp 952 89
all 15014
imp 15015 89
= 758 338
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 327 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
all 15026
spec 355 532 2703
spec 15027 384 15028
spec 15016 5 15029
= 174 14998
imp 15031 89
all 15032
imp 15033 89
+ 15003 17
= 710 15035
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
imp 15034 15040
imp 15041 89
* 581 710
s 15043
= 7 15044
imp 15045 89
all 15046
imp 15047 89
* 1 15044
+ 15049 5
= 815 15050
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
imp 15048 15055
imp 15056 89
* 581 532
s 15058
= 174 15059
imp 15060 89
all 15061
imp 15062 89
* 1 15059
+ 15064 17
= 539 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 15063 15070
imp 15071 89
= 7 15059
imp 15073 89
all 15074
imp 15075 89
+ 15064 5
= 539 15077
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
imp 15076 15082
imp 15083 89
imp 15084 109
imp 15072 15085
* 583 539
s 15087
= 174 15088
imp 15089 89
all 15090
imp 15091 89
* 1 15088
+ 15093 17
= 710 15094
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
imp 15092 15099
imp 15100 89
= 7 15088
imp 15102 89
all 15103
imp 15104 89
+ 15093 5
= 710 15106
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
imp 15105 15111
imp 15112 89
imp 15113 109
imp 15101 15114
all 15115
* 303 710
s 15117
= 174 15118
imp 15119 89
all 15120
imp 15121 89
* 1 15118
+ 15123 17
= 815 15124
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 15122 15129
imp 15130 89
= 7 15118
imp 15132 89
all 15133
imp 15134 89
+ 15123 5
= 815 15136
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 15135 15141
imp 15142 89
imp 15143 109
imp 15131 15144
all 15145
all 15146
= 758 482
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 480 15152
imp 15153 89
= 758 637
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 636 15159
imp 15160 89
imp 15161 109
imp 15154 15162
all 15163
all 15164
all 15165
spec 650 384 2703
spec 15166 132 15167
spec 15147 17 15168
spec 15116 1 15169
spec 15086 5 15170
imp 15057 15084
imp 1582 15172
imp 703 14524
all 15174
spec 15175 17 2703
spec 15173 1 15176
mp 1916 15177 2703
mp 15011 15178 2703
mp 13185 15171 15179
mp 13357 15180 2703
subst 15057 1 5 15181 2703
mp 15042 2703 15182
intro 15183
gen 15184
mp 15013 15030 15185
intro 15186
dne 15187
intro 15188
intro 15189
intro 15190
gen 15191
gen 15192
gen 15193
gen 15194
gen 15195
gen 15196
gen 15197
mp 977 14996 15198
intro 15199
= 51 750
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 748 15205
imp 15206 89
= 51 338
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 327 15212
imp 15213 89
= 51 774
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 772 15219
imp 15220 89
imp 15214 15221
imp 922 15222
all 15223
all 15224
imp 15207 89
imp 15225 15226
imp 15227 89
imp 15228 89
imp 15207 15229
imp 15230 89
imp 15231 89
all 15232
imp 15233 89
spec 935 51 2703
* 51 51
s 15236
= 742 15237
imp 15238 89
all 15239
imp 15240 89
* 1 15237
+ 15242 51
= 51 15243
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 15241 15248
imp 15249 89
* 173 51
s 15251
= 7 15252
imp 15253 89
all 15254
imp 15255 89
* 1 15252
+ 15257 5
= 51 15258
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
imp 15256 15263
imp 15264 89
* 766 51
s 15266
= 765 15267
imp 15268 89
all 15269
imp 15270 89
* 1 15267
+ 15272 763
= 51 15273
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
imp 15271 15278
imp 15279 89
imp 15265 15280
imp 922 15281
all 15282
all 15283
imp 15250 89
imp 15284 15285
imp 15286 89
imp 15287 89
imp 15250 15288
imp 15289 89
spec 15232 51 2703
+ 741 0
= 15292 15237
spec 15239 0 2703
= 15292 1
+ 51 51
= 1 15237
= 15237 1
= 1 15296
= 15296 1
+ 51 0
s 15301
= 15302 198
refl 15302
law 15304
subst 15303 15301 51 6975 15305
addS 51 0
law 15307
subst 15300 15302 741 15306 15308
refl 15296
law 15310
subst 15299 15296 741 15309 15311
= 15237 198
spec 56 51 2703
refl 15237
law 15315
subst 15313 15236 51 15314 15316
subst 15298 741 15296 15312 15317
subst 15297 15237 15296 15318 15316
+ 15296 0
add0 15296
law 15321
= 15292 4493
refl 15292
law 15324
subst 15323 741 15296 15312 15325
subst 15295 15320 15296 15322 15326
subst 15295 15296 15237 15319 15327
mp 15293 15294 15328
intro 15329
mp 15241 2703 15330
* 0 15237
+ 15332 51
= 51 15333
spec 15245 0 2703
= 1 15333
= 15333 1
+ 0 51
spec 3 51 2703
+ 1 51
= 15333 15340
= 15332 1
* 0 15296
spec 49 15296 2703
= 15332 48
refl 15332
law 15346
subst 15345 15237 15296 15318 15347
subst 15342 15343 0 15344 15348
refl 15333
law 15350
subst 15341 15332 0 15349 15351
subst 15337 15338 51 15339 15352
subst 15336 15333 51 15353 15351
mp 15334 15335 15354
intro 15355
mp 15247 15331 15356
intro 15357
mp 15250 2703 15358
spec 186 5 2703
imp 102 13231
imp 13672 15361
spec 13236 0 13237
spec 15362 5 15363
mp 922 15364 2703
spec 102 5 2703
mp 13639 15365 15366
mp 7118 15360 15367
intro 15368
dne 15369
intro 15370
intro 15371
gen 15372
gen 15373
mp 15284 2703 15374
mp 15250 15375 15358
intro 15376
mp 15287 15359 15377
intro 15378
mp 15290 15291 15379
intro 15380
mp 15234 15235 15381
intro 15382
mp 937 15200 15383
intro 15384
mp 738 2703 4512
imp 113 13231
imp 1736 15387
spec 13236 1 13237
spec 15388 5 15389
mp 191 15390 2703
mp 209 15391 2703
mp 7118 15360 15392
intro 15393
dne 15394
intro 15395
mp 912 15386 15396
intro 15397
intro 15398
gen 15399
gen 15400
mp 918 15385 15401
intro 15402
imp 383 288
imp 249 15404
all 15405
+ 384 17
+ 15407 1
= 15408 5
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
imp 15406 15413
imp 15414 89
imp 15415 89
imp 249 15416
imp 15417 89
imp 15418 89
all 15419
+ 1776 1
= 15421 5
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 291 15426
imp 15427 89
imp 15428 89
imp 249 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
spec 301 118 2703
spec 15434 5 15435
imp 952 345
imp 1377 15437
all 15438
all 15439
imp 15440 89
imp 1430 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 719 670
imp 703 15450
all 15451
all 15452
imp 15453 89
all 15454
imp 4319 288
imp 249 15456
all 15457
imp 952 670
imp 1377 15459
all 15460
all 15461
imp 15462 89
all 15463
imp 15464 89
imp 2603 15465
imp 15458 15466
imp 249 15467
imp 14523 670
imp 531 15469
all 15470
all 15471
imp 15472 89
all 15473
imp 15474 89
imp 2451 15475
imp 291 15476
imp 249 15477
all 15478
= 1040 541
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
imp 538 15484
imp 15485 89
imp 15486 670
imp 531 15487
all 15488
all 15489
imp 15490 89
all 15491
imp 15492 89
imp 3029 15493
imp 291 15494
imp 249 15495
all 15496
all 15497
spec 683 132 2703
spec 15498 117 15499
spec 15479 17 15500
spec 15468 1 15501
mp 249 15502 2703
mp 15406 15503 2703
= 2150 15407
imp 15505 89
all 15506
imp 15507 89
= 1109 1776
imp 15509 89
all 15510
imp 15511 89
imp 15425 2603
imp 15512 15513
= 2447 17
imp 15515 89
all 15516
imp 15517 89
imp 113 2451
imp 15518 15519
all 15520
spec 130 132 2703
spec 15521 10026 15522
spec 15514 1 15523
= 10026 10026
spec 15506 5 2703
refl 10026
law 15527
mp 15525 15526 15528
intro 15529
mp 15508 15524 15530
mp 15412 15531 2703
mp 2542 15504 15532
imp 14523 345
imp 854 15534
all 15535
all 15536
imp 15537 89
imp 2742 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
= 582 14078
imp 15547 89
all 15548
imp 15549 89
* 1 14078
+ 15551 132
= 5 15552
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 15550 15557
imp 15558 89
= 132 14180
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 14178 15564
imp 15565 89
= 117 14180
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
imp 14178 15571
imp 15572 89
imp 15566 15573
imp 1377 15574
all 15575
all 15576
imp 15577 89
imp 15559 15578
imp 15579 89
imp 15580 89
all 15581
imp 4319 436
imp 249 15583
all 15584
= 8 532
imp 15586 89
all 15587
imp 15588 89
imp 15589 517
imp 249 15590
all 15591
* 858 132
s 15593
= 174 15594
imp 15595 89
all 15596
imp 15597 89
* 1 15594
+ 15599 17
= 5 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 15598 15605
imp 15606 89
= 384 541
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
imp 538 15612
imp 15613 89
imp 15614 555
imp 854 15615
all 15616
all 15617
imp 15618 89
imp 15607 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
imp 284 15624
imp 15592 15625
imp 513 15626
imp 284 388
imp 249 15628
all 15629
= 5 13350
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 13349 15635
imp 15636 89
= 532 712
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
imp 709 15642
imp 15643 89
= 117 712
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 709 15649
imp 15650 89
imp 15644 15651
imp 531 15652
all 15653
all 15654
imp 15655 89
imp 15637 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 383 15661
imp 15630 15662
imp 379 15663
all 15664
spec 571 1 2703
spec 570 5 15666
spec 15665 117 15667
spec 15627 17 15668
mp 245 15669 2703
mp 15585 15670 2703
= 15421 17
imp 15672 89
all 15673
imp 15674 89
= 118 1776
imp 15676 89
all 15677
imp 15678 89
= 133 6300
imp 15680 89
all 15681
imp 15682 89
+ 6300 1
= 15684 5
imp 15685 89
all 15686
imp 15687 89
imp 15688 655
imp 15683 15689
imp 113 2542
imp 3882 15691
all 15692
spec 130 17 2703
spec 15693 15407 15694
spec 15690 5 15695
+ 17 384
= 15697 15407
spec 15677 384 2703
= 118 4299
spec 15 17 2703
spec 15700 384 15701
mp 15698 15699 15702
intro 15703
mp 15679 15696 15704
mp 15675 15705 2703
mp 122 15671 15706
imp 14546 345
imp 819 15708
all 15709
all 15710
imp 15711 89
imp 3277 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
spec 15718 1 2703
imp 952 15573
imp 1377 15722
all 15723
all 15724
imp 15725 89
imp 15559 15726
imp 15727 89
spec 15541 17 2703
mp 15559 2703 2703
= 384 14455
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 14453 15735
imp 15736 89
= 132 14455
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 14453 15742
imp 15743 89
imp 15737 15744
imp 5894 15745
= 384 712
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
imp 709 15751
imp 15752 89
imp 15644 15753
imp 819 15754
all 15755
spec 15756 5 2703
spec 15746 1 15757
mp 1377 15758 2703
* 303 815
s 15760
= 7 15761
imp 15762 89
all 15763
imp 15764 89
* 1 15761
+ 15766 5
= 758 15767
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 15765 15772
imp 15773 89
imp 15774 15737
imp 5894 15775
imp 14546 15644
imp 819 15777
all 15778
spec 15779 5 2703
spec 15776 1 15780
mp 1377 15781 2703
mp 952 15782 2703
mp 15566 15759 15783
intro 15784
intro 15785
gen 15786
gen 15787
mp 15725 15730 15788
intro 15789
mp 15728 15729 15790
intro 15791
mp 15543 15721 15792
intro 15793
intro 15794
mp 15577 2703 2703
intro 15796
intro 15797
mp 15579 2703 15798
intro 15799
dne 15800
mp 15577 15795 15801
intro 15802
intro 15730
intro 15804
mp 15579 2703 15805
intro 15806
dne 15807
mp 15559 15803 15808
intro 15809
mp 15580 15810 2703
mp 15720 2703 15811
intro 15812
gen 15813
mp 15582 15707 15814
intro 15815
dne 15816
mp 15546 2703 15817
intro 15818
gen 15819
mp 15455 15533 15820
intro 15821
dne 15822
intro 15823
mp 15412 2703 2703
intro 15825
intro 15826
mp 15414 2703 15827
intro 15828
dne 15829
mp 15412 15824 15830
intro 15831
mp 15406 2703 2703
intro 15833
intro 15834
mp 15414 2703 15835
intro 15836
dne 15837
mp 15406 15832 15838
intro 15839
mp 15415 2703 2703
intro 15841
intro 15842
mp 15417 2703 15843
intro 15844
dne 15845
mp 15415 15840 15846
intro 15847
mp 249 2703 2703
intro 15849
intro 15850
mp 15417 2703 15851
intro 15852
dne 15853
mp 249 15848 15854
intro 15855
mp 15418 15856 2703
mp 15449 2703 15857
intro 15858
gen 15859
mp 15420 15436 15860
intro 15861
dne 15862
gen 15863
gen 15864
gen 15865
gen 15866
mp 736 15403 15867
intro 15868
imp 719 15573
imp 4172 15870
all 15871
all 15872
imp 15873 89
all 15874
imp 15875 89
imp 284 15876
all 15877
spec 15877 5 2703
spec 97 5 2703
mp 7123 15879 15880
intro 15881
= 174 581
imp 15883 89
all 15884
imp 15885 89
imp 15886 15870
all 15887
all 15888
imp 15889 89
all 15890
imp 15891 89
imp 443 15892
imp 15877 15893
all 15894
imp 922 671
all 15896
all 15897
imp 15898 89
all 15899
imp 15900 89
imp 13639 15901
ind 15877
= 0 338
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 327 15908
imp 15909 89
imp 14187 15910
imp 922 15911
all 15912
all 15913
spec 15899 0 2703
mp 15914 15915 15374
intro 15916
intro 15917
mp 15902 15903 15918
mp 284 2703 2703
= 174 583
imp 15921 89
all 15922
imp 15923 89
imp 952 555
imp 15924 15925
all 15926
all 15927
imp 15928 89
all 15929
imp 15930 89
imp 14462 89
all 15932
imp 719 89
all 15934
imp 15935 89
= 815 338
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 327 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
all 15946
spec 355 384 2703
spec 15947 132 15948
spec 15936 5 15949
imp 14523 15651
imp 996 15951
all 15952
all 15953
imp 15954 89
all 15955
imp 15956 89
* 581 384
s 15958
= 174 15959
imp 15960 89
all 15961
imp 15962 89
* 1 15959
+ 15964 17
= 5 15965
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 15963 15970
imp 15971 89
imp 15753 15651
imp 703 15973
all 15974
all 15975
imp 15976 89
imp 15972 15977
imp 15978 89
imp 15979 89
all 15980
= 236 384
imp 15982 89
all 15983
imp 15984 89
= 59 532
imp 15986 89
all 15987
imp 15988 89
imp 4319 15989
imp 249 15990
all 15991
* 583 532
s 15993
= 174 15994
imp 15995 89
all 15996
imp 15997 89
* 1 15994
+ 15999 17
= 5 16000
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
imp 15998 16005
imp 16006 89
= 532 945
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
imp 943 16012
imp 16013 89
= 117 945
imp 16015 89
all 16016
imp 16017 89
imp 16018 89
imp 943 16019
imp 16020 89
imp 16014 16021
imp 1377 16022
all 16023
all 16024
imp 16025 89
imp 16007 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 4319 16031
imp 15992 16032
imp 15985 16033
= 236 532
imp 16035 89
all 16036
imp 16037 89
= 59 539
imp 16039 89
all 16040
imp 16041 89
imp 284 16042
imp 249 16043
all 16044
= 5 15035
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
imp 15034 16050
imp 16051 89
= 539 14516
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 14514 16057
imp 16058 89
= 117 14516
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 14514 16064
imp 16065 89
imp 16059 16066
imp 531 16067
all 16068
all 16069
imp 16070 89
imp 16052 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 15589 16076
imp 16045 16077
imp 16038 16078
all 16079
= 710 541
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 538 16085
imp 16086 89
imp 16087 555
imp 531 16088
all 16089
all 16090
imp 16091 89
imp 527 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 284 16097
imp 520 16098
imp 513 16099
all 16100
all 16101
spec 571 5 2703
spec 16102 117 16103
spec 16080 17 16104
spec 16034 1 16105
mp 379 16106 2703
= 8 539
imp 16108 89
all 16109
imp 16110 89
imp 16111 15989
imp 249 16112
spec 16113 1 2703
mp 249 16114 2703
imp 2542 113
imp 5318 16116
spec 130 1 2703
spec 129 117 16118
spec 16117 384 16119
mp 383 16120 2703
mp 5594 16121 2703
mp 15589 16115 16122
intro 16123
intro 16124
gen 16125
mp 391 16107 16126
= 2447 132
imp 16128 89
all 16129
imp 16130 89
imp 3029 113
imp 14663 16132
spec 129 532 16118
spec 16133 117 16134
* 581 539
s 16136
= 7 16137
imp 16138 89
all 16139
imp 16140 89
* 1 16137
+ 16142 5
= 710 16143
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 16141 16148
imp 16149 89
= 8 710
imp 16151 89
all 16152
imp 16153 89
imp 16150 16154
= 8 815
imp 16156 89
all 16157
imp 16158 89
imp 952 16159
all 16160
= 8 758
imp 16162 89
all 16163
imp 16164 89
imp 15023 16165
all 16166
all 16167
spec 576 532 2703
spec 16168 384 16169
spec 16161 17 16170
spec 16155 1 16171
mp 14462 16172 2703
mp 16111 16135 16173
mp 16131 16174 2703
mp 383 16127 16175
imp 14546 16021
imp 8525 16177
all 16178
all 16179
imp 16180 89
all 16181
imp 16182 89
spec 16181 1 2703
= 5 384
imp 16185 89
= 685 539
imp 16187 89
all 16188
imp 16189 89
= 532 15136
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
imp 15135 16195
imp 16196 89
= 132 15136
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
imp 15135 16202
imp 16203 89
imp 16197 16204
imp 16190 16205
= 384 14516
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 14514 16211
imp 16212 89
imp 16059 16213
imp 854 16214
all 16215
spec 16216 5 2703
spec 16206 1 16217
mp 703 16218 2703
* 303 758
s 16220
= 7 16221
imp 16222 89
all 16223
imp 16224 89
* 1 16221
+ 16226 5
= 1040 16227
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
imp 16225 16232
imp 16233 89
imp 16234 16197
imp 16190 16235
imp 14570 16059
imp 854 16237
all 16238
spec 16239 5 2703
spec 16236 1 16240
mp 703 16241 2703
mp 14523 16242 2703
mp 15753 16219 16243
intro 16244
spec 14666 384 14667
spec 14673 384 14674
mp 996 16247 2703
mp 4536 16246 16248
mp 16186 16249 2703
mp 703 16245 16250
mp 15651 2703 16251
intro 16252
* 6 710
s 16254
= 174 16255
imp 16256 89
all 16257
imp 16258 89
* 1 16255
+ 16260 17
= 132 16261
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
imp 16259 16266
imp 16267 89
subst 3221 5 384 2703 3567
* 858 815
s 16270
= 7 16271
imp 16272 89
all 16273
imp 16274 89
* 1 16271
+ 16276 5
= 758 16277
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
imp 16275 16282
imp 16283 89
* 823 710
s 16285
= 7 16286
imp 16287 89
all 16288
imp 16289 89
* 1 16286
+ 16291 5
= 132 16292
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 16290 16297
imp 16298 89
= 582 16271
imp 16300 89
all 16301
imp 16302 89
+ 16276 132
= 758 16304
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 16303 16309
imp 16310 89
* 823 758
s 16312
= 786 16313
imp 16314 89
all 16315
imp 16316 89
* 1 16313
+ 16318 384
= 1040 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
imp 16317 16324
imp 16325 89
= 7 16313
imp 16327 89
all 16328
imp 16329 89
+ 16318 5
= 1040 16331
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
imp 16330 16336
imp 16337 89
imp 16338 7500
imp 16326 16339
* 787 1040
s 16341
= 174 16342
imp 16343 89
all 16344
imp 16345 89
* 1 16342
+ 16347 17
= 1161 16348
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
imp 16346 16353
imp 16354 89
= 7 16342
imp 16356 89
all 16357
imp 16358 89
+ 16347 5
= 1161 16360
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
imp 16359 16365
imp 16366 89
imp 16367 109
imp 16355 16368
all 16369
* 303 1161
s 16371
= 174 16372
imp 16373 89
all 16374
imp 16375 89
* 1 16372
+ 16377 17
= 1124 16378
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
imp 16376 16383
imp 16384 89
= 7 16372
imp 16386 89
all 16387
imp 16388 89
+ 16377 5
= 1124 16390
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
imp 16389 16395
imp 16396 89
imp 16397 109
imp 16385 16398
all 16399
all 16400
= 1153 482
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
imp 480 16406
imp 16407 89
= 1153 637
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
imp 636 16413
imp 16414 89
imp 16415 109
imp 16408 16416
all 16417
all 16418
all 16419
spec 650 815 2703
spec 16420 710 16421
spec 16401 384 16422
spec 16370 117 16423
spec 16340 1 16424
mp 16311 16425 2703
mp 16284 16426 2703
subst 16299 117 1 16427 2703
intro 16428
* 6 758
s 16430
= 174 16431
imp 16432 89
all 16433
imp 16434 89
* 1 16431
+ 16436 17
= 1040 16437
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 16435 16442
imp 16443 89
subst 12496 384 5 16269 12557
subst 16444 5 384 16445 2703
mp 16284 16429 16446
subst 16268 384 5 16269 16447
mp 15651 2703 16448
intro 16449
mp 16186 16253 16450
intro 16451
dne 16452
intro 16453
intro 16454
gen 16455
gen 16456
mp 15954 16184 16457
intro 16458
intro 16459
mp 15976 2703 2703
intro 16461
intro 16462
mp 15978 2703 16463
intro 16464
dne 16465
mp 15976 16460 16466
intro 16467
mp 15972 2703 2703
intro 16469
intro 16470
mp 15978 2703 16471
intro 16472
dne 16473
mp 15972 16468 16474
intro 16475
mp 15979 16476 2703
mp 16183 2703 16477
intro 16478
gen 16479
mp 15981 16176 16480
intro 16481
dne 16482
mp 15957 2703 16483
intro 16484
gen 16485
mp 15933 15950 16486
intro 16487
dne 16488
mp 15931 2703 16489
intro 16490
gen 16491
mp 15875 15920 16492
intro 16493
dne 16494
intro 16495
= 25 173
imp 16497 89
all 16498
imp 16499 89
imp 191 113
imp 16500 16501
spec 129 198 16118
spec 16502 17 16503
spec 107 1 2703
mp 107 16504 16505
mp 443 16506 2703
mp 284 16496 16507
intro 16508
intro 16509
gen 16510
mp 15895 15919 16511
mp 15878 15882 16512
intro 16513
intro 16514
intro 16515
gen 16516
gen 16517
gen 16518
gen 16519
mp 684 15869 16520
intro 16521
+ 490 5
= 16523 384
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
imp 636 16528
imp 16529 89
+ 490 17
= 16531 384
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 480 16536
imp 16537 89
= 685 15959
imp 16539 89
all 16540
imp 16541 89
* 15959 1
+ 16543 117
= 16544 532
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16542 16549
imp 16550 89
= 7 15959
imp 16552 89
all 16553
imp 16554 89
+ 16543 5
= 16556 532
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 16555 16561
imp 16562 89
imp 16563 3638
imp 16551 16564
* 15994 1
+ 16566 17
= 16567 539
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 15998 16572
imp 16573 89
= 7 15994
imp 16575 89
all 16576
imp 16577 89
+ 16566 5
= 16579 539
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
imp 16578 16584
imp 16585 89
imp 16586 109
imp 16574 16587
all 16588
= 607 710
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 606 16594
imp 16595 89
= 309 710
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
imp 307 16601
imp 16602 89
imp 16603 109
imp 16596 16604
all 16605
all 16606
spec 626 132 2703
spec 16607 322 16608
spec 16589 5 16609
spec 16565 1 16610
+ 15964 5
= 532 16612
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 16555 16617
imp 16618 89
imp 16619 16563
* 534 1
+ 16621 5
= 16622 539
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 538 16627
imp 16628 89
imp 548 16629
all 16630
= 710 338
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 327 16636
imp 16637 89
= 329 710
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
imp 327 16643
imp 16644 89
imp 16638 16645
all 16646
all 16647
spec 631 132 2703
spec 16648 117 16649
spec 16631 17 16650
spec 16620 5 16651
mp 489 16652 2703
mp 16538 16611 16653
spec 16620 1 16651
mp 644 16655 2703
mp 16530 16654 16656
intro 16657
intro 16658
gen 16659
gen 16660
gen 16661
gen 16662
gen 16663
mp 651 16522 16664
intro 16665
mp 327 2703 2703
intro 16667
intro 16668
mp 344 2703 16669
intro 16670
dne 16671
mp 327 2703 16672
mp 342 2703 2703
intro 16674
intro 16675
mp 344 2703 16676
intro 16677
dne 16678
spec 16533 1 2703
* 448 5
+ 16681 17
= 16682 1
subst 12561 132 338 2703 12697
= 16682 42
= 490 481
spec 66 323 2703
spec 16686 1 16687
refl 329
law 16689
subst 16685 328 337 16688 16690
subst 16683 338 132 16684 16691
mp 330 16680 16692
intro 16693
mp 16535 2703 16694
intro 16695
gen 16696
mp 341 16679 16697
intro 16698
dne 16699
mp 333 16673 16700
intro 16701
intro 16702
gen 16703
gen 16704
gen 16705
gen 16706
mp 632 16666 16707
intro 16708
imp 593 89
all 16710
+ 588 17
= 589 16712
= 12674 4299
imp 16714 7412
spec 12682 17 12683
spec 16715 588 16716
+ 9866 132
= 16718 1
+ 8710 117
+ 9866 117
= 16720 16721
imp 284 3638
imp 126 16723
spec 219 5 2703
spec 16724 1 16725
= 685 583
imp 16727 89
all 16728
imp 16729 89
+ 1381 117
= 16731 532
+ 8710 132
= 16733 532
imp 16734 209
imp 16732 16735
imp 5656 16736
+ 859 132
= 16738 539
+ 10269 384
= 16740 539
imp 16741 209
imp 16739 16742
imp 5791 16743
all 16744
= 2144 787
imp 16746 89
all 16747
imp 16748 89
+ 824 384
= 16750 710
+ 10109 17
= 16752 710
imp 16753 209
imp 16751 16754
imp 16749 16755
all 16756
all 16757
+ 788 117
= 16759 815
* 787 1
+ 16761 17
= 16762 815
imp 16763 209
imp 16760 16764
imp 6618 16765
all 16766
all 16767
all 16768
= 589 758
= 592 758
imp 16771 209
imp 16770 16772
imp 587 16773
all 16774
all 16775
all 16776
all 16777
spec 601 384 2703
spec 16778 132 16779
spec 16769 17 16780
spec 16758 117 16781
spec 16745 1 16782
spec 16737 5 16783
mp 16730 16784 2703
mp 593 16785 2703
mp 590 16786 2703
mp 113 16726 16787
= 16718 532
= 16720 532
imp 16790 284
imp 16789 16791
imp 6298 16792
+ 859 384
= 16794 539
+ 10269 132
= 16796 539
imp 16797 209
imp 16795 16798
imp 6425 16799
all 16800
+ 824 532
= 16802 710
imp 16803 16754
imp 6524 16804
all 16805
all 16806
spec 16769 117 16780
spec 16807 17 16808
spec 16801 5 16809
spec 16793 1 16810
mp 587 16811 2703
mp 590 16812 2703
mp 593 16813 2703
mp 209 16788 16814
subst 3221 5 1 16815 3567
subst 2714 1 5 16816 2718
refl 16712
law 16818
subst 16722 5 1 16817 16819
= 1 16731
refl 592
law 16822
subst 16821 592 384 2703 16823
subst 12545 592 16712 16820 16824
subst 16719 384 16712 16825 2703
mp 16713 16717 16826
mp 6132 2703 16827
intro 16828
gen 16829
mp 16711 2703 16830
intro 16831
dne 16832
mp 37 2703 16833
intro 16834
gen 16835
mp 610 2703 16836
intro 16837
dne 16838
intro 16839
mp 618 2703 2703
intro 16841
intro 16842
mp 620 2703 16843
intro 16844
dne 16845
mp 618 16840 16846
intro 16847
mp 307 2703 2703
intro 16849
intro 16850
mp 620 2703 16851
intro 16852
dne 16853
mp 307 16848 16854
intro 16855
mp 621 16856 2703
intro 16857
mp 611 2703 2703
intro 16859
intro 16860
mp 613 2703 16861
intro 16862
dne 16863
mp 611 16858 16864
intro 16865
mp 606 2703 2703
intro 16867
intro 16868
mp 613 2703 16869
intro 16870
dne 16871
mp 606 16866 16872
intro 16873
mp 614 16874 2703
intro 16875
intro 16876
gen 16877
gen 16878
gen 16879
gen 16880
mp 627 16709 16881
intro 16882
s 16718
+ 16884 1
= 16885 16718
imp 16886 89
all 16887
imp 16888 89
spec 186 589 2703
+ 16731 1
= 16891 16718
imp 16892 89
all 16893
imp 16894 89
= 16885 16731
imp 16896 89
all 16897
imp 16898 89
+ 9869 384
s 16900
+ 16901 1
+ 9865 132
= 16902 16903
imp 16904 89
all 16905
imp 16906 89
+ 16903 1
= 16908 5
imp 16909 89
all 16910
imp 16911 89
= 16902 5
imp 16913 89
all 16914
imp 16915 89
imp 16912 16916
imp 16907 16917
* 823 132
+ 16919 532
s 16920
+ 16921 1
= 16922 17
imp 16923 89
all 16924
imp 16925 89
= 16922 5
imp 16927 89
all 16928
imp 16929 89
imp 113 16930
imp 16926 16931
all 16932
s 589
spec 130 16934 2703
spec 16933 592 16935
spec 16918 589 16936
+ 9866 583
+ 16938 1
= 16939 16731
imp 16940 89
all 16941
imp 16942 89
= 16885 16938
imp 16944 89
all 16945
imp 16946 89
+ 9869 858
= 16902 16948
imp 16949 89
all 16950
imp 16951 89
+ 16948 1
= 16953 5
imp 16954 89
all 16955
imp 16956 89
imp 16957 16916
imp 16952 16958
+ 588 581
spec 16933 16960 16935
spec 16959 592 16961
+ 9866 581
+ 16963 1
= 16964 16938
imp 16965 89
all 16966
imp 16967 89
= 16885 16963
imp 16969 89
all 16970
imp 16971 89
+ 9869 583
= 16902 16973
imp 16974 89
all 16975
imp 16976 89
+ 16973 1
= 16978 5
imp 16979 89
all 16980
imp 16981 89
imp 16982 16916
imp 16977 16983
+ 588 303
spec 16933 16985 16935
spec 16984 16960 16986
= 16934 16985
= 16884 1
imp 16989 16916
spec 115 16934 2703
spec 16990 16985 16991
= 1 16963
addS 588 117
law 16994
refl 16985
law 16996
subst 16993 16985 16934 16995 16997
mp 16988 16992 16998
mp 16972 16987 16999
+ 9866 1
= 17001 9866
imp 17002 89
all 17003
imp 17004 89
+ 9869 1
= 17006 9869
imp 17007 89
all 17008
imp 17009 89
+ 9869 5
= 16978 17011
imp 17012 89
all 17013
imp 17014 89
imp 6148 17015
imp 17010 17016
+ 16919 1
= 17018 16919
imp 17019 89
all 17020
imp 17021 89
+ 16919 17
+ 17023 1
+ 16919 5
= 17024 17025
imp 17026 89
all 17027
imp 17028 89
imp 113 17029
imp 17022 17030
all 17031
+ 14838 1
= 17033 117
imp 17034 89
all 17035
imp 17036 89
+ 14838 17
+ 17038 1
= 17039 140
imp 17040 89
all 17041
imp 17042 89
imp 113 17043
imp 17037 17044
all 17045
all 17046
spec 149 588 2703
spec 17047 588 17048
spec 17032 303 17049
spec 17017 581 17050
spec 97 588 2703
mp 17005 17051 17052
mp 587 17053 2703
mp 16968 17000 17054
mp 16947 16962 17055
+ 1381 1
= 17057 16731
imp 17058 89
all 17059
imp 17060 89
= 16939 1381
imp 17062 89
all 17063
imp 17064 89
= 16953 9865
imp 17066 89
all 17067
imp 17068 89
+ 9865 1
= 17070 5
imp 17071 89
all 17072
imp 17073 89
imp 17074 16957
imp 17069 17075
+ 16919 823
+ 17077 1
= 17078 17
imp 17079 89
all 17080
imp 17081 89
= 17078 5
imp 17083 89
all 17084
imp 17085 89
imp 113 17086
imp 17082 17087
all 17088
spec 130 16960 2703
spec 17089 591 17090
spec 17076 592 17091
* 583 173
+ 17093 1
= 17094 1381
imp 17095 89
all 17096
imp 17097 89
= 16939 17093
imp 17099 89
all 17100
imp 17101 89
* 858 303
= 16953 17103
imp 17104 89
all 17105
imp 17106 89
+ 17103 1
= 17108 5
imp 17109 89
all 17110
imp 17111 89
imp 17112 16957
imp 17107 17113
* 581 6
spec 17089 17115 17090
spec 17114 591 17116
= 16960 17115
= 16938 1
imp 17119 16957
spec 115 16960 2703
spec 17120 17115 17121
= 1 17093
mulS 581 5
law 17124
refl 17115
law 17126
subst 17123 17115 16960 17125 17127
mp 17118 17122 17128
mp 17102 17117 17129
= 17108 859
imp 17131 89
all 17132
imp 17133 89
imp 13231 17134
imp 13394 17135
= 1102 823
imp 17137 89
all 17138
imp 17139 89
+ 8713 1
= 17141 824
imp 17142 89
all 17143
imp 17144 89
imp 113 17145
imp 17140 17146
all 17147
* 787 17
+ 17149 1
= 17150 153
imp 17151 89
all 17152
imp 17153 89
imp 113 17154
imp 5858 17155
all 17156
all 17157
spec 162 581 2703
spec 17158 581 17159
spec 17148 6 17160
spec 17136 1 17161
mp 13390 17162 13428
mp 191 17163 2703
mp 17098 17130 17164
mp 17065 17092 17165
= 592 592
spec 17059 17 2703
mp 17167 17168 16823
intro 17169
mp 17061 17166 17170
mp 16943 17056 17171
mp 16899 16937 17172
= 592 589
= 16731 1
imp 17175 16912
spec 115 592 2703
spec 17176 589 17177
= 1 16718
refl 589
law 17180
subst 17179 589 384 2703 17181
subst 17175 384 589 17182 2703
mp 17174 17178 17183
mp 16895 17173 17184
mp 16889 16890 17185
intro 17186
mp 191 17187 13626
intro 17188
dne 17189
intro 17190
intro 17191
intro 17192
gen 17193
gen 17194
gen 17195
gen 17196
gen 17197
gen 17198
mp 602 16883 17199
intro 17200
imp 2714 89
spec 215 1 2703
spec 214 5 17203
mp 209 17204 4470
imp 3638 126
spec 115 5 2703
spec 17206 1 17207
subst 2714 1 5 2703 2718
mp 109 17208 17209
mp 113 2703 17210
intro 17211
mp 17202 17205 17212
intro 17213
gen 17214
gen 17215
mp 580 17201 17216
intro 17217
+ 5 337
= 17219 132
spec 5316 337 2703
* 5 448
+ 17 17222
= 17223 1
= 25 42
spec 15 5 2703
spec 17225 337 17226
subst 17224 338 132 16684 17227
mp 17220 17221 17228
intro 17229
mp 5318 2703 17230
intro 17231
gen 17232
mp 341 16679 17233
intro 17234
dne 17235
intro 17236
gen 17237
gen 17238
gen 17239
gen 17240
mp 577 17218 17241
intro 17242
* 6 384
s 17244
* 17245 1
* 15959 17
s 17247
= 17246 17248
imp 17249 89
all 17250
imp 17251 89
imp 2345 17252
all 17253
imp 17254 89
all 17255
imp 209 388
imp 249 17257
all 17258
* 6 532
s 17260
* 17261 1
* 14449 17
s 17263
= 17262 17264
imp 17265 89
all 17266
imp 17267 89
imp 443 17268
all 17269
imp 17270 89
all 17271
imp 17272 89
imp 17259 17273
imp 379 17274
spec 462 17 2703
spec 17275 5 17276
mp 513 17277 2703
mp 520 17278 2703
+ 15964 117
= 5 17280
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
imp 16542 17285
imp 17286 89
imp 719 15651
imp 703 17288
all 17289
all 17290
imp 17291 89
imp 17287 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
s 16681
* 447 384
+ 17299 17
* 17298 17300
+ 384 17301
= 17302 482
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
imp 480 17307
imp 17308 89
* 15994 117
s 17310
* 15993 539
+ 17312 132
* 17311 17313
+ 539 17314
= 17315 541
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
imp 538 17320
imp 17321 89
imp 548 17322
imp 531 17323
all 17324
all 17325
imp 17326 89
imp 17309 17327
imp 17328 89
s 328
* 322 132
+ 17331 5
* 17330 17332
+ 132 17333
spec 17295 17334 2703
= 25 447
imp 17336 89
all 17337
imp 17338 89
imp 126 14672
spec 180 5 2703
spec 17340 322 17341
= 133 447
imp 17343 89
all 17344
imp 17345 89
imp 2542 126
imp 5563 17347
imp 113 655
imp 4177 17349
all 17350
spec 130 5 2703
spec 17351 117 17352
spec 17348 322 17353
mp 5285 17354 2703
+ 14350 1
= 17356 447
imp 17357 89
all 17358
imp 17359 89
= 133 14350
imp 17361 89
all 17362
imp 17363 89
* 51 384
= 2150 17365
imp 17366 89
all 17367
imp 17368 89
+ 17365 1
= 17370 5
imp 17371 89
all 17372
imp 17373 89
imp 17374 2542
imp 17369 17375
= 1109 17
imp 17377 89
all 17378
imp 17379 89
imp 113 2603
imp 17380 17381
all 17382
spec 130 117 2703
spec 17383 9894 17384
spec 17376 322 17385
= 117 9894
imp 7500 2542
spec 115 117 2703
spec 17388 9894 17389
= 1 14350
spec 56 117 2703
refl 9894
law 17393
subst 17391 9894 117 17392 17394
mp 17387 17390 17395
mp 17364 17386 17396
= 17370 588
imp 17398 89
all 17399
imp 17400 89
imp 2542 17401
imp 8575 17402
= 236 583
imp 17404 89
all 17405
imp 17406 89
+ 9891 1
= 17408 1381
imp 17409 89
all 17410
imp 17411 89
imp 113 17412
imp 17407 17413
all 17414
= 17408 153
imp 17416 89
all 17417
imp 17418 89
imp 113 17419
imp 513 17420
all 17421
all 17422
spec 162 51 2703
spec 17423 173 17424
spec 17415 117 17425
spec 17403 117 17426
mp 8571 17427 8584
spec 97 117 2703
mp 6786 17428 17429
mp 17360 17397 17430
mp 17346 17355 17431
mp 17339 17342 17432
mp 480 2703 17433
* 1 17332
+ 17435 132
* 17436 323
+ 17437 5
= 17334 17438
spec 17304 17436 2703
s 490
* 17441 17300
+ 384 17442
* 1 17300
+ 17444 384
* 17445 448
+ 17446 17
= 17443 17447
s 16543
* 15958 532
+ 17450 5
* 17449 17451
+ 532 17452
* 1 17451
+ 17454 532
* 17455 15959
+ 17456 5
= 17453 17457
all 17458
s 16566
* 15993 17
+ 17461 5
* 17460 17462
+ 17 17463
* 1 17462
+ 17465 17
* 17466 15994
+ 17467 5
= 17464 17468
all 17469
all 17470
spec 475 322 2703
spec 17471 132 17472
spec 17459 5 17473
spec 17448 1 17474
mp 17439 17440 17475
intro 17476
mp 17306 17434 17477
intro 17478
mp 17309 2703 17479
= 16621 17314
imp 17481 89
all 17482
imp 17483 89
* 14998 1
= 17485 5
imp 17486 89
all 17487
imp 17488 89
+ 710 5
= 17490 15035
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
imp 15034 17495
imp 17496 89
imp 17489 17497
imp 15042 17498
+ 17450 117
* 17248 17500
= 174 15044
imp 17502 89
all 17503
imp 17504 89
+ 15049 17
= 815 17506
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
imp 17505 17511
imp 17512 89
* 15044 1
= 17514 5
imp 17515 89
all 17516
imp 17517 89
+ 815 5
= 17519 17506
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
imp 17505 17524
imp 17525 89
imp 17518 17526
imp 17513 17527
all 17528
= 174 15761
imp 17530 89
all 17531
imp 17532 89
+ 15766 17
= 758 17534
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
imp 17533 17539
imp 17540 89
* 15761 1
= 17542 5
imp 17543 89
all 17544
imp 17545 89
+ 758 5
= 17547 17534
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
imp 17533 17552
imp 17553 89
imp 17546 17554
imp 17541 17555
all 17556
all 17557
= 1040 482
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
imp 480 17563
imp 17564 89
+ 1040 5
= 17566 482
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
imp 480 17571
imp 17572 89
imp 494 17573
imp 17565 17574
all 17575
all 17576
all 17577
spec 508 532 2703
spec 17578 384 17579
spec 17558 5 17580
spec 17529 1 17581
spec 17499 17501 17582
mp 548 17583 2703
= 16621 17311
imp 17585 89
all 17586
imp 17587 89
* 858 539
s 17589
* 17590 132
s 17591
= 17485 17592
imp 17593 89
all 17594
imp 17595 89
* 17592 5
= 17485 17597
imp 17598 89
all 17599
imp 17600 89
imp 17596 17601
= 17514 17
imp 17603 89
all 17604
imp 17605 89
= 17514 69
imp 17607 89
all 17608
imp 17609 89
imp 17606 17610
all 17611
spec 269 17245 2703
spec 17612 17248 17613
spec 17602 17500 17614
* 6 539
s 17616
* 17617 1
= 17618 17592
imp 17619 89
all 17620
imp 17621 89
imp 2598 17622
spec 17623 5 2703
mp 531 17624 2703
mp 17588 17615 17625
mp 17484 17584 17626
intro 17627
intro 17628
gen 17629
gen 17630
mp 17326 17480 17631
intro 17632
mp 17329 17335 17633
intro 17634
mp 17297 2703 17635
intro 17636
gen 17637
mp 17256 17279 17638
intro 17639
dne 17640
intro 17641
intro 17642
intro 17643
gen 17644
gen 17645
gen 17646
gen 17647
mp 572 17243 17648
intro 17649
mp 480 2703 2703
intro 17651
intro 17652
mp 488 2703 17653
intro 17654
dne 17655
mp 480 2703 17656
mp 486 2703 2703
intro 17658
intro 17659
mp 488 2703 17660
intro 17661
dne 17662
= 3198 17280
imp 17664 89
all 17665
imp 17666 89
= 16543 17
imp 17668 89
all 17669
+ 15999 132
= 1472 17671
imp 17672 89
all 17673
imp 17674 89
* 8 15959
+ 17676 117
= 3198 17677
spec 17673 8 2703
* 18 15994
+ 17680 132
= 4299 17681
* 5 15959
+ 17683 117
subst 12383 532 17684 2703 12492
* 17 15994
+ 17686 132
+ 17687 1
= 17688 17681
* 15994 5
= 1 17690
refl 16543
law 17692
subst 17691 16543 17 2703 17693
subst 6155 17 16543 17694 6157
+ 17687 17690
= 17696 1
* 1 10538
+ 7526 117
+ 10539 17699
+ 5 17700
+ 11066 17701
+ 17698 17702
+ 1 17703
= 1 17681
= 17681 1
+ 10539 7526
+ 5 17707
+ 11066 17708
+ 17698 17709
+ 1 17710
+ 17711 117
+ 10559 7528
+ 17 17713
+ 8400 17714
+ 11774 17715
+ 5 17716
+ 17717 132
= 17718 1
+ 17710 117
+ 1 17720
+ 17716 132
+ 5 17722
= 17723 8
= 17722 1
+ 17709 117
+ 17698 17726
+ 17715 132
+ 11774 17728
+ 11774 1
= 17729 17730
= 17728 1
+ 17708 117
+ 11066 17733
+ 17714 132
+ 8400 17735
+ 8400 1
= 17736 17737
= 17735 1
+ 17707 117
+ 5 17740
+ 17713 132
+ 17 17742
= 17743 25
+ 17713 1
+ 7528 1
+ 10559 17746
= 17745 17747
+ 10696 5
+ 17749 1
+ 10696 8
= 17750 17751
all 17752
spec 23 10539 2703
spec 17753 7526 17754
spec 17748 117 17755
refl 17741
law 17757
subst 17744 17740 17700 17756 17758
+ 17714 1
+ 17 17745
= 17760 17761
+ 117 8
= 164 17763
all 17764
spec 23 5 2703
spec 17765 17707 17766
spec 17762 117 17767
subst 17739 17741 17701 17759 17768
refl 17734
law 17770
subst 17738 17733 17701 17769 17771
+ 17715 1
+ 8400 17760
= 17773 17774
+ 8402 5
+ 17776 1
+ 8402 8
= 17777 17778
all 17779
spec 23 11066 2703
spec 17780 17708 17781
spec 17775 117 17782
subst 17732 17734 17702 17772 17783
refl 17727
law 17785
subst 17731 17726 17702 17784 17786
+ 17716 1
+ 11774 17773
= 17788 17789
+ 11781 5
+ 17791 1
+ 11781 8
= 17792 17793
all 17794
spec 23 17698 2703
spec 17795 17709 17796
spec 17790 117 17797
subst 17725 17727 17703 17787 17798
refl 17721
law 17800
subst 17724 17720 17703 17799 17801
+ 17717 1
+ 5 17788
= 17803 17804
spec 23 1 2703
spec 22 17710 17806
spec 17805 117 17807
subst 17719 17721 17704 17802 17808
= 17681 12674
= 17680 1
+ 10538 384
+ 51 17812
* 13 17813
+ 5 17
+ 10530 532
+ 51 17816
* 17815 17817
= 17818 1
+ 17698 11066
+ 1 17820
+ 17821 17708
+ 11774 8400
+ 5 17823
+ 17824 17714
= 17825 1
+ 17820 17708
+ 1 17827
+ 17823 17714
+ 5 17829
= 17830 8
+ 17823 1
+ 11774 17737
= 17832 17833
spec 17795 11066 17796
spec 17834 17708 17835
refl 17828
law 17837
subst 17831 17827 17710 17836 17838
+ 17824 1
+ 5 17832
= 17840 17841
spec 22 17820 17806
spec 17842 17708 17843
subst 17826 17828 17711 17839 17844
* 1 17813
* 5 17813
+ 17846 17847
* 5 17817
* 17 17817
+ 17849 17850
= 17851 1
+ 17821 17847
+ 17824 17850
= 17854 17840
= 17850 1
* 5 17812
+ 7366 17857
* 17 51
* 17 17816
+ 17859 17860
= 17861 1
+ 5 17857
+ 17 17860
= 17864 25
+ 10530 1
* 17 17866
+ 10559 70
= 17867 17868
spec 11722 10538 11723
spec 17869 384 17870
refl 17863
law 17872
subst 17865 17857 17707 17871 17873
+ 1 17860
= 17861 17875
spec 53 5 2703
refl 17858
law 17878
subst 17876 7366 5 17877 17879
subst 17862 17863 17708 17874 17880
* 17 236
+ 17859 70
= 17882 17883
spec 11722 51 11723
spec 17884 17812 17885
subst 17856 17858 17708 17881 17886
refl 17853
law 17888
subst 17855 17847 17708 17887 17889
+ 1 17850
= 17851 17891
= 17849 1
* 1 17812
+ 52 17894
* 5 17816
+ 7366 17896
= 17897 1
+ 1 17894
+ 5 17896
= 17900 8
* 5 17866
+ 11774 59
= 17902 17903
spec 74 1 2703
spec 73 10538 17905
spec 17904 384 17906
refl 17899
law 17908
subst 17901 17894 17820 17907 17909
+ 1 17896
= 17897 17911
refl 17895
law 17913
subst 17912 52 1 7369 17914
subst 17898 17899 17821 17910 17915
* 5 236
+ 7366 59
= 17917 17918
spec 73 51 17905
spec 17919 17812 17920
subst 17893 17895 17821 17916 17921
refl 17848
law 17923
subst 17892 17846 17821 17922 17924
subst 17852 17853 17822 17890 17925
* 17815 1
+ 59 70
= 17927 17928
spec 80 1 2703
spec 79 5 17930
spec 17929 17813 17931
subst 17819 17848 17822 17926 17932
subst 17819 17822 17711 17845 17933
* 13 15959
* 17815 15994
= 17936 17927
= 15994 1
+ 17812 51
+ 17816 51
= 17940 1
+ 10538 9664
+ 10530 236
+ 51 17866
= 17943 17944
+ 10561 8
+ 10561 1
+ 5 17947
= 17946 17948
all 17949
spec 34 10538 2703
spec 17950 51 17951
spec 17945 384 17952
+ 10538 9693
+ 10530 9560
= 17955 17866
refl 17954
law 17957
subst 17956 9693 9664 9696 17958
+ 17816 1
+ 10530 1109
= 17960 17961
+ 10561 5
+ 17963 1
= 17964 17946
all 17965
spec 23 10538 2703
spec 17966 384 17967
spec 17962 51 17968
subst 17941 17954 17942 17959 17969
subst 17941 17942 17813 17953 17970
s 17812
= 1 17940
+ 17812 0
s 17974
+ 17816 0
s 17976
= 17977 198
add0 17812
law 17979
refl 17975
law 17981
subst 17978 17974 17812 17980 17982
addS 17812 0
law 17984
subst 17941 17975 17972 17983 17985
refl 17939
law 17987
subst 17973 17939 17972 17986 17988
= 15994 198
= 15993 1
+ 51 132
* 17992 384
* 9664 532
= 17994 1
+ 384 10538
spec 9694 10538 9695
+ 17365 10538
* 51 532
+ 17999 10530
+ 1 10530
= 18000 18001
spec 56 384 2703
refl 17998
law 18004
subst 18002 17365 384 18003 18005
= 11729 11731
spec 9955 132 9956
spec 18007 384 18008
subst 17995 17998 17996 18006 18009
subst 17995 17996 17812 17997 18010
= 15993 7519
= 583 1
+ 132 51
spec 12183 51 12184
= 1 9693
= 9693 1
s 7193
= 9700 198
add0 132
law 18020
refl 18018
law 18022
subst 18019 7193 132 18021 18023
addS 132 0
law 18025
subst 18017 18018 581 18024 18026
refl 18014
law 18028
subst 18016 18014 581 18027 18029
subst 18013 18014 17992 18015 18030
refl 15958
law 18032
subst 18012 581 17992 18031 18033
subst 17991 17993 17812 18011 18034
refl 15959
law 18036
subst 17990 15958 17812 18035 18037
subst 17938 17972 17939 17989 18038
subst 17938 17939 17813 17971 18039
refl 17935
law 18041
subst 17937 15959 17813 18040 18042
= 17680 15999
spec 17225 1 17226
refl 17676
law 18046
subst 18044 8 13 18045 18047
subst 17811 17935 17814 18043 18048
subst 17811 17814 17711 17934 18049
refl 17677
law 18051
subst 17810 17676 17711 18050 18052
subst 17706 17712 17704 17809 18053
subst 17705 17677 17704 18054 18052
+ 17701 17821
+ 7528 132
+ 10559 18057
+ 17 18058
+ 18059 17824
= 18060 1
+ 11066 17700
+ 17698 18062
+ 1 18063
+ 5 18064
+ 8400 18058
+ 11774 18066
+ 5 18067
+ 17 18068
= 18069 1
+ 5 18063
+ 1 18071
+ 17 18067
+ 5 18073
= 18074 8
= 18073 1
+ 5 18062
+ 17698 18077
+ 17 18066
+ 11774 18079
= 18080 17730
+ 17 17737
+ 8400 25
= 18082 18083
+ 5 118
= 17763 18085
all 18086
spec 34 5 2703
spec 18087 11066 18088
spec 18084 17700 18089
refl 18078
law 18091
subst 18081 18077 17702 18090 18092
+ 17 17730
+ 11774 25
= 18094 18095
spec 18087 17698 18088
spec 18096 18062 18097
subst 18076 18078 17703 18093 18098
refl 18072
law 18100
subst 18075 18071 17703 18099 18101
spec 18087 1 18088
spec 32 18063 18103
subst 18070 18072 17704 18102 18104
+ 17700 17821
+ 5 18106
+ 18058 17824
+ 17 18108
= 18109 25
= 18108 1
+ 11066 17699
+ 17698 18112
+ 1 18113
+ 10539 18114
+ 8400 18057
+ 11774 18116
+ 5 18117
+ 10559 18118
= 18119 1
+ 10539 18113
+ 1 18121
+ 10559 18117
+ 5 18123
= 18124 8
= 18123 1
+ 10539 18112
+ 17698 18127
+ 10559 18116
+ 11774 18129
= 18130 17730
+ 10559 17737
+ 10559 1
+ 8400 18133
= 18132 18134
+ 10696 1
+ 5 18136
= 17751 18137
all 18138
spec 34 10539 2703
spec 18139 11066 18140
spec 18135 17699 18141
refl 18128
law 18143
subst 18131 18127 18062 18142 18144
+ 10559 17730
+ 11774 18133
= 18146 18147
spec 18139 17698 18140
spec 18148 18112 18149
subst 18126 18128 18063 18145 18150
refl 18122
law 18152
subst 18125 18121 18063 18151 18153
+ 10559 8
+ 5 18133
= 18155 18156
spec 18139 1 18140
spec 18157 18113 18158
subst 18120 18122 18064 18154 18159
+ 17699 17821
+ 10539 18161
+ 18057 17824
+ 10559 18163
= 18164 18133
= 18163 1
+ 11066 117
+ 17698 18167
+ 1 18168
+ 7526 18169
+ 8400 132
+ 11774 18171
+ 5 18172
+ 7528 18173
= 18174 1
+ 7526 18168
+ 1 18176
+ 7528 18172
+ 5 18178
= 18179 8
= 18178 1
+ 7526 18167
+ 17698 18182
+ 7528 18171
+ 11774 18184
= 18185 17730
+ 7528 17737
+ 8400 17746
= 18187 18188
+ 9984 8
+ 5 10000
= 18190 18191
all 18192
spec 34 7526 2703
spec 18193 11066 18194
spec 18189 117 18195
refl 18183
law 18197
subst 18186 18182 18112 18196 18198
+ 7528 17730
+ 11774 17746
= 18200 18201
spec 18193 17698 18194
spec 18202 18167 18203
subst 18181 18183 18113 18199 18204
refl 18177
law 18206
subst 18180 18176 18113 18205 18207
+ 7528 8
+ 5 17746
= 18209 18210
spec 18193 1 18194
spec 18211 18168 18212
subst 18175 18177 18114 18208 18213
+ 117 17821
+ 7526 18215
+ 132 17824
+ 7528 18217
= 18218 17746
= 18217 1
+ 117 17820
+ 1 18221
+ 132 17823
+ 5 18223
= 18224 8
= 18223 1
+ 117 11066
+ 17698 18227
+ 132 8400
+ 11774 18229
= 18230 17730
= 133 12674
spec 15 117 2703
spec 18232 11066 18233
refl 18228
law 18235
subst 18231 18227 18167 18234 18236
+ 132 17730
+ 11774 133
= 18238 18239
+ 384 8
+ 5 2150
= 18241 18242
all 18243
spec 34 117 2703
spec 18244 17698 18245
spec 18240 11066 18246
subst 18226 18228 18168 18237 18247
refl 18222
law 18249
subst 18225 18221 18168 18248 18250
+ 5 133
= 10028 18252
spec 18244 1 18245
spec 18253 17820 18254
subst 18220 18222 18169 18251 18255
refl 18216
law 18257
subst 18219 18215 18169 18256 18258
+ 18057 1
+ 7528 133
= 18260 18261
+ 9984 5
+ 18263 1
= 18264 18190
all 18265
spec 23 7526 2703
spec 18266 117 18267
spec 18262 17821 18268
subst 18166 18216 18170 18259 18269
subst 18166 18170 18114 18214 18270
refl 18162
law 18272
subst 18165 18161 18114 18271 18273
+ 18058 1
+ 10559 18260
= 18275 18276
spec 17753 17699 17754
spec 18277 17821 18278
subst 18111 18162 18115 18274 18279
subst 18111 18115 18064 18160 18280
refl 18107
law 18282
subst 18110 18106 18064 18281 18283
+ 18059 1
+ 17 18275
= 18285 18286
spec 17765 17700 17766
spec 18287 17821 18288
subst 18061 18107 18065 18284 18289
subst 18061 18065 17704 18105 18290
+ 17701 16543
+ 18059 17690
= 18293 18285
= 17690 1
* 17813 1
* 17817 5
= 18297 1
* 17812 1
+ 55 18299
* 17816 5
+ 743 18301
= 18302 1
+ 1 18299
+ 5 18301
= 18305 8
= 18301 1
* 10538 1
+ 18308 11074
* 10530 5
+ 18310 8408
= 18311 1
+ 17698 11074
+ 11774 8408
= 18314 17730
refl 18313
law 18316
subst 18315 11074 11066 11079 18317
= 18311 11738
= 18310 1
* 132 11066
* 384 8400
= 18322 1
* 11115 384
* 7526 1
* 5 11074
= 18325 18326
spec 85 132 11071
spec 18327 384 18328
* 3674 384
* 7539 532
= 18331 7519
= 11074 11066
spec 66 132 2703
spec 18333 1 18334
refl 18330
law 18336
subst 18332 3674 11115 18335 18337
= 1 18331
spec 11453 1 11454
spec 11022 384 18340
subst 18339 18330 18321 18341 18337
subst 18323 18330 18324 18338 18342
subst 18323 18324 17698 18329 18343
* 132 11074
* 384 8408
= 18346 11074
refl 18345
law 18348
subst 18347 11074 11066 11079 18349
spec 11948 1 11949
subst 18320 18345 18321 18350 18351
subst 18320 18321 17698 18344 18352
refl 18309
law 18354
subst 18319 18308 17698 18353 18355
subst 18312 18313 17820 18318 18356
* 17816 1
+ 11946 7492
= 18358 18359
* 17963 1
+ 11972 59
= 18361 18362
all 18363
spec 80 10538 2703
spec 18364 384 18365
spec 18360 1 18366
subst 18307 18309 17820 18357 18367
refl 18304
law 18369
subst 18306 18299 17820 18368 18370
+ 1 18301
= 18302 18372
refl 18300
law 18374
subst 18373 55 1 11740 18375
subst 18303 18304 17821 18371 18376
* 17817 1
+ 55 18358
= 18378 18379
spec 9955 17812 9956
spec 18380 1 18381
subst 18298 18300 17821 18377 18382
= 17690 64
subst 18384 15959 17813 18040 17693
subst 18295 18296 17821 18383 18385
refl 18292
law 18387
subst 18294 16543 17821 18386 18388
+ 1 17690
= 17696 18390
= 17687 1
= 17687 12674
= 17686 1
= 17686 70
refl 17683
law 18396
subst 18395 15959 17813 18040 18397
subst 18394 17847 17708 17887 18398
refl 17684
law 18400
subst 18393 17683 17708 18399 18401
subst 18392 17733 17701 17769 18402
+ 17684 16543
refl 18404
law 18405
subst 18391 17684 17701 18403 18406
subst 17697 18292 18056 18389 18407
subst 17697 18056 17704 18291 18408
subst 17697 17704 17677 18055 18409
subst 17689 16543 17 17695 18410
subst 17682 17684 532 17685 18411
mp 17678 17679 18412
intro 18413
mp 17675 2703 18414
intro 18415
gen 18416
mp 17670 2703 18417
intro 18418
dne 18419
mp 17667 2703 18420
intro 18421
gen 18422
mp 485 17663 18423
intro 18424
dne 18425
mp 499 17657 18426
intro 18427
intro 18428
intro 18429
gen 18430
gen 18431
gen 18432
gen 18433
gen 18434
mp 509 17650 18435
intro 18436
+ 3588 17
* 686 18438
+ 117 18439
= 18440 1
* 1 7511
* 117 117
* 17 18443
* 1 18444
+ 17 7511
+ 5 18446
+ 18445 18447
+ 18442 18448
+ 10526 18449
+ 64 18450
* 5 18438
+ 18452 117
* 18453 581
+ 18454 17
= 1 18455
= 18455 1
+ 18445 18446
+ 18442 18458
+ 10526 18459
+ 64 18460
+ 18461 5
* 117 132
* 5 18463
* 132 132
* 117 18465
* 5 18466
+ 117 18463
+ 18467 18468
+ 18464 18469
+ 10572 18470
+ 7509 18471
+ 18472 17
= 18473 1
+ 18460 5
+ 64 18475
+ 18471 17
+ 7509 18477
= 18478 11290
= 18477 1
+ 18459 5
+ 10526 18481
+ 18470 17
+ 10572 18483
= 18484 10601
= 18483 1
+ 18458 5
+ 18442 18487
+ 18469 17
+ 18464 18489
+ 18464 1
= 18490 18491
= 18489 1
+ 18446 5
+ 18445 18494
+ 18468 17
+ 18467 18496
+ 18467 1
= 18497 18498
= 18496 1
+ 5 7511
+ 17 18501
+ 117 25
+ 17 118
= 18503 18504
all 18253
spec 34 17 2703
spec 18506 5 18507
spec 18505 7511 18508
+ 17 11268
+ 18463 17
+ 117 18511
= 18512 118
+ 18463 1
+ 1 18463
= 18514 18515
spec 15 7511 2703
spec 18516 5 18517
refl 18510
law 18519
subst 18513 11268 18501 18518 18520
+ 18468 1
+ 117 18514
= 18522 18523
spec 10030 7511 10031
spec 18524 5 18525
subst 18500 18510 18502 18521 18526
subst 18500 18502 18447 18509 18527
refl 18495
law 18529
subst 18499 18494 18447 18528 18530
+ 18469 1
+ 18467 18522
= 18532 18533
* 384 384
* 132 18535
* 17 18536
+ 18537 5
+ 18538 1
+ 18537 8
= 18539 18540
all 18541
spec 23 18445 2703
spec 18542 18446 18543
spec 18534 5 18544
subst 18493 18495 18448 18531 18545
refl 18488
law 18547
subst 18492 18487 18448 18546 18548
+ 18470 1
+ 18464 18532
= 18550 18551
* 17 10538
+ 18553 5
+ 18554 1
+ 18553 8
= 18555 18556
all 18557
spec 23 18442 2703
spec 18558 18458 18559
spec 18552 5 18560
subst 18486 18488 18449 18549 18561
refl 18482
law 18563
subst 18485 18481 18449 18562 18564
+ 18471 1
+ 10572 18550
= 18566 18567
spec 10977 18459 10978
spec 18568 5 18569
subst 18480 18482 18450 18565 18570
refl 18476
law 18572
subst 18479 18475 18450 18571 18573
+ 18472 1
+ 7509 18566
= 18575 18576
spec 12203 18460 12204
spec 18577 5 18578
subst 18474 18476 18451 18574 18579
= 18455 42
= 18454 1
+ 18442 17
+ 64 18583
+ 51 117
* 18584 18585
+ 18464 117
+ 7509 18587
* 18588 17992
= 18589 1
+ 64 10526
+ 18591 18459
+ 7509 10572
+ 18593 1
+ 7509 10601
= 18594 18595
spec 12203 10526 12204
spec 18596 18459 18597
* 64 18585
* 18583 18585
+ 18599 18600
* 7509 17992
* 18587 17992
+ 18602 18603
= 18604 1
+ 18591 18600
+ 18593 18603
= 18607 18594
= 18603 1
+ 18442 18445
+ 18610 18446
+ 18464 18467
+ 18612 1
+ 18464 18498
= 18613 18614
spec 18558 18445 18559
spec 18615 18446 18616
* 18442 18585
* 17 18585
+ 18618 18619
* 18464 17992
* 117 17992
+ 18621 18622
= 18623 1
+ 18610 18619
+ 18612 18622
= 18626 18613
= 18622 1
+ 17859 7511
* 117 51
+ 18630 18463
= 18631 18515
spec 53 17 2703
refl 18629
law 18634
subst 18632 17859 17 18633 18635
* 117 236
+ 18630 258
= 18637 18638
* 132 8
* 132 5
+ 18641 3674
= 18640 18642
all 18643
spec 74 17 2703
spec 18644 51 18645
spec 18639 117 18646
subst 18628 18629 18446 18636 18647
refl 18625
law 18649
subst 18627 18619 18446 18648 18650
+ 1 18622
= 18623 18652
= 18621 1
* 18442 51
* 18442 117
+ 18655 18656
* 18464 51
* 18464 132
+ 18658 18659
= 18660 1
+ 18442 18656
+ 18464 18659
= 18663 18491
= 18659 1
* 7511 117
* 1 18666
* 18463 132
* 5 18668
= 18669 59
* 18463 1
* 117 3674
= 18671 18672
* 18641 1
* 132 59
= 18674 18675
all 18676
spec 86 17 2703
spec 18677 117 18678
spec 18673 117 18679
refl 18667
law 18681
subst 18670 18666 18444 18680 18682
* 18464 1
* 5 18671
= 18684 18685
spec 85 7511 11071
spec 18686 117 18687
subst 18665 18667 18445 18683 18688
refl 18662
law 18690
subst 18664 18656 18445 18689 18691
+ 1 18659
= 18660 18693
spec 53 18442 2703
refl 18657
law 18696
subst 18694 18655 18442 18695 18697
subst 18661 18662 18610 18692 18698
* 18464 236
+ 18658 18684
= 18700 18701
* 18553 8
* 18553 5
* 18553 1
+ 18704 18705
= 18703 18706
all 18707
spec 74 18442 2703
spec 18708 51 18709
spec 18702 117 18710
subst 18654 18657 18610 18699 18711
refl 18620
law 18713
subst 18653 18618 18610 18712 18714
subst 18624 18625 18611 18651 18715
* 18587 1
+ 18684 258
= 18717 18718
* 18554 1
+ 18705 59
= 18720 18721
all 18722
spec 80 18442 2703
spec 18723 17 18724
spec 18719 18585 18725
subst 18609 18620 18611 18716 18726
subst 18609 18611 18459 18617 18727
refl 18606
law 18729
subst 18608 18600 18459 18728 18730
+ 1 18603
= 18604 18732
= 18602 1
* 64 51
+ 18735 11215
* 7509 51
+ 18737 11218
= 18738 1
+ 64 11215
+ 7509 11218
= 18741 11290
refl 18740
law 18743
subst 18742 11215 10526 11260 18744
+ 1 11218
= 18738 18746
spec 53 64 2703
refl 18736
law 18749
subst 18747 18735 64 18748 18750
subst 18739 18740 18591 18745 18751
* 7509 236
+ 18737 11256
= 18753 18754
spec 12163 51 12164
spec 18755 117 18756
subst 18734 18736 18591 18752 18757
refl 18601
law 18759
subst 18733 18599 18591 18758 18760
subst 18605 18606 18592 18731 18761
* 18588 1
+ 11256 18717
= 18763 18764
spec 11272 18583 11273
spec 18765 18585 18766
subst 18590 18601 18592 18762 18767
subst 18590 18592 18461 18598 18768
* 18584 303
* 18588 581
= 18771 18763
= 581 1
+ 117 51
spec 18232 51 18233
= 1 18014
= 18014 1
s 7160
= 18018 198
add0 117
law 18780
refl 18778
law 18782
subst 18779 7160 117 18781 18783
addS 117 0
law 18785
subst 18777 18778 303 18784 18786
refl 18774
law 18788
subst 18776 18774 303 18787 18789
subst 18773 18774 18585 18775 18790
refl 18770
law 18792
subst 18772 303 18585 18791 18793
* 1 581
= 18454 18795
= 18453 1
+ 64 18442
+ 18798 17
+ 7509 18464
+ 18800 1
+ 7509 18491
= 18801 18802
spec 12203 18442 12204
spec 18803 17 18804
= 18453 4299
= 18452 1
* 1 18501
* 5 25
+ 7509 59
= 18809 18810
spec 73 5 17905
spec 18811 7511 18812
= 18452 59
= 18438 1
= 18438 42
= 3674 11115
spec 66 117 2703
spec 18817 17 18818
refl 465
law 18820
subst 18816 368 7511 18819 18821
subst 18815 11268 18501 18518 18822
refl 468
law 18824
subst 18814 465 18501 18823 18825
subst 18807 18808 18798 18813 18826
refl 469
law 18828
subst 18806 468 18798 18827 18829
subst 18797 18799 18584 18805 18830
refl 470
law 18832
subst 18796 469 18584 18831 18833
subst 18582 18770 18586 18794 18834
subst 18582 18586 18461 18769 18835
refl 471
law 18837
subst 18581 470 18461 18836 18838
subst 18457 18462 18451 18580 18839
subst 18456 471 18451 18840 18838
+ 18445 18501
+ 18442 18842
+ 10526 18843
+ 64 18844
+ 17 18845
+ 17 18463
+ 18467 18847
+ 18464 18848
+ 10572 18849
+ 7509 18850
+ 117 18851
= 18852 1
+ 17 18844
+ 64 18854
+ 117 18850
+ 7509 18856
= 18857 11290
= 18856 1
+ 17 18843
+ 10526 18860
+ 117 18849
+ 10572 18862
= 18863 10601
= 18862 1
+ 17 18842
+ 18442 18866
+ 117 18848
+ 18464 18868
= 18869 18491
= 18868 1
+ 18445 18502
+ 117 18847
+ 18467 18873
= 18874 18498
refl 18872
law 18876
subst 18875 18502 18447 18509 18877
+ 117 18498
+ 18467 118
= 18879 18880
spec 18506 18445 18507
spec 18881 18501 18882
subst 18871 18872 18448 18878 18883
refl 18867
law 18885
subst 18870 18866 18448 18884 18886
+ 117 18491
+ 18464 118
= 18888 18889
spec 18506 18442 18507
spec 18890 18842 18891
subst 18865 18867 18449 18887 18892
refl 18861
law 18894
subst 18864 18860 18449 18893 18895
+ 117 10601
+ 10572 118
= 18897 18898
spec 18506 10526 18507
spec 18899 18843 18900
subst 18859 18861 18450 18896 18901
refl 18855
law 18903
subst 18858 18854 18450 18902 18904
+ 117 11290
+ 7509 118
= 18906 18907
spec 18506 64 18507
spec 18908 18844 18909
subst 18853 18855 18451 18905 18910
= 18440 118
= 18439 1
+ 1 7543
+ 51 18914
* 18915 18501
+ 5 10536
+ 51 18917
* 18918 18847
= 18919 1
+ 10526 18610
+ 64 18921
+ 18501 18922
+ 10572 18612
+ 7509 18924
+ 18847 18925
= 18926 1
+ 18445 7511
+ 18442 18928
+ 10526 18929
+ 64 18930
+ 5 18931
+ 18467 18463
+ 18464 18933
+ 10572 18934
+ 7509 18935
+ 17 18936
= 18937 1
+ 5 18930
+ 64 18939
+ 17 18935
+ 7509 18941
= 18942 11290
= 18941 1
+ 5 18929
+ 10526 18945
+ 17 18934
+ 10572 18947
= 18948 10601
= 18947 1
+ 5 18928
+ 18442 18951
+ 17 18933
+ 18464 18953
= 18954 18491
+ 17 18498
+ 18467 25
= 18956 18957
spec 18087 18445 18088
spec 18958 7511 18959
refl 18952
law 18961
subst 18955 18951 18842 18960 18962
+ 17 18491
+ 18464 25
= 18964 18965
spec 18087 18442 18088
spec 18966 18928 18967
subst 18950 18952 18843 18963 18968
refl 18946
law 18970
subst 18949 18945 18843 18969 18971
+ 17 10601
+ 10572 25
= 18973 18974
spec 18087 10526 18088
spec 18975 18929 18976
subst 18944 18946 18844 18972 18977
refl 18940
law 18979
subst 18943 18939 18844 18978 18980
+ 17 11290
+ 7509 25
= 18982 18983
spec 18087 64 18088
spec 18984 18930 18985
subst 18938 18940 18845 18981 18986
+ 7511 18922
+ 5 18988
+ 18463 18925
+ 17 18990
= 18991 25
= 18990 1
+ 7511 18921
+ 64 18994
+ 18463 18924
+ 7509 18996
= 18997 11290
= 18996 1
+ 7511 18610
+ 10526 19000
+ 18463 18612
+ 10572 19002
= 19003 10601
= 19002 1
+ 7511 18445
+ 18442 19006
+ 18463 18467
+ 18464 19008
= 19009 18491
spec 18516 18445 18517
refl 19007
law 19012
subst 19010 19006 18928 19011 19013
+ 18463 18491
+ 18464 18514
= 19015 19016
+ 10538 8
+ 10538 1
+ 5 19019
= 19018 19020
all 19021
spec 34 7511 2703
spec 19022 18442 19023
spec 19017 18445 19024
subst 19005 19007 18929 19014 19025
refl 19001
law 19027
subst 19004 19000 18929 19026 19028
+ 18463 10601
+ 10572 18514
= 19030 19031
spec 19022 10526 19023
spec 19032 18610 19033
subst 18999 19001 18930 19029 19034
refl 18995
law 19036
subst 18998 18994 18930 19035 19037
+ 18463 11290
+ 7509 18514
= 19039 19040
spec 19022 64 19023
spec 19041 18921 19042
subst 18993 18995 18931 19038 19043
refl 18989
law 19045
subst 18992 18988 18931 19044 19046
+ 18847 1
+ 17 18514
= 19048 19049
spec 17765 7511 17766
spec 19050 18922 19051
subst 18927 18989 18932 19047 19052
subst 18927 18932 18845 18987 19053
* 51 18501
* 18914 18501
+ 19055 19056
* 51 18847
* 18917 18847
+ 19058 19059
= 19060 1
+ 18501 19056
+ 18847 19059
= 19063 19048
= 19059 1
+ 10526 18445
+ 18798 19066
+ 10572 18467
+ 18800 19068
= 19069 1
+ 18442 19066
+ 64 19071
+ 18464 19068
+ 7509 19073
= 19074 11290
+ 18464 10601
+ 10572 18491
= 19076 19077
+ 18553 1
+ 5 19079
= 18556 19080
all 19081
spec 34 18442 2703
spec 19082 10526 19083
spec 19078 18445 19084
refl 19072
law 19086
subst 19075 19071 18921 19085 19087
spec 18803 19066 18804
subst 19070 19072 18922 19088 19089
* 7543 18501
+ 18808 19091
* 5 18847
* 10536 18847
+ 19093 19094
= 19095 1
+ 18798 19091
+ 18800 19094
= 19098 18801
= 19094 1
* 7543 5
* 7543 7511
+ 19101 19102
* 10536 17
* 10536 18463
+ 19104 19105
= 19106 1
+ 10526 19102
+ 10572 19105
= 19109 10601
= 19105 1
* 117 7511
* 1 19112
* 132 18463
* 5 19114
= 19115 59
= 19114 1
* 368 117
* 3588 132
= 19119 11115
refl 19118
law 19121
subst 19120 368 7511 18819 19122
= 1 19119
* 3588 1
* 132 258
= 19125 19126
spec 11023 17 11024
spec 19127 117 19128
subst 19124 19118 19112 19129 19122
subst 19117 19118 18666 19123 19130
subst 19117 18666 18444 18680 19131
refl 19113
law 19133
subst 19116 19112 18444 19132 19134
* 10536 1
* 5 3674
= 19136 19137
spec 85 117 11071
spec 19138 7511 19139
subst 19111 19113 18445 19135 19140
refl 19108
law 19142
subst 19110 19102 18445 19141 19143
+ 1 19105
= 19106 19145
= 19104 1
* 1 153
* 5 151
= 19149 59
spec 18817 5 18818
refl 19148
law 19152
subst 19150 153 10525 19151 19153
spec 19138 5 19139
subst 19147 19148 10526 19154 19155
refl 19103
law 19157
subst 19146 19101 10526 19156 19158
subst 19107 19108 19066 19144 19159
* 10536 25
+ 19104 19136
= 19161 19162
* 7504 8
* 7504 5
* 7504 1
+ 19165 19166
= 19164 19167
all 19168
spec 74 7543 2703
spec 19169 5 19170
spec 19163 7511 19171
subst 19100 19103 19066 19160 19172
refl 19097
law 19174
subst 19099 19091 19066 19173 19175
+ 1 19094
= 19095 19177
refl 19092
law 19179
subst 19178 18808 18798 18813 19180
subst 19096 19097 19067 19176 19181
* 18917 1
+ 59 19136
= 19183 19184
spec 79 7543 17930
spec 19185 18501 19186
subst 19065 19092 19067 19182 19187
subst 19065 19067 18922 19090 19188
refl 19062
law 19190
subst 19064 19056 18922 19189 19191
+ 1 19059
= 19060 19193
= 19058 1
* 51 7511
+ 743 19196
* 51 18463
+ 9891 19198
= 19199 1
+ 5 19196
+ 17 19198
= 19202 25
spec 56 7511 2703
refl 19201
law 19205
subst 19203 19196 7511 19204 19206
+ 1 19198
= 19199 19208
refl 19197
law 19210
subst 19209 743 5 11359 19211
subst 19200 19201 18501 19207 19212
* 51 25
+ 9891 55
= 19214 19215
spec 11192 5 11193
spec 19216 7511 19217
subst 19195 19197 18501 19213 19218
refl 19057
law 19220
subst 19194 19055 18501 19219 19221
subst 19061 19062 18923 19192 19222
* 18918 1
+ 55 19183
= 19224 19225
spec 9955 18914 9956
spec 19226 18501 19227
subst 18920 19057 18923 19223 19228
subst 18920 18923 18845 19054 19229
* 18915 465
* 18918 18438
= 19232 19224
refl 19231
law 19234
subst 19233 465 18501 18823 19235
* 1 18438
= 18439 19237
= 686 1
+ 18914 51
+ 18917 51
= 19241 1
+ 51 7543
+ 1 19243
+ 5 236
= 19245 9591
spec 34 1 2703
spec 33 51 19247
spec 19246 7543 19248
+ 7543 51
+ 1 19250
+ 10536 51
+ 5 19252
= 19253 8
+ 10536 1
+ 1 10536
= 19255 19256
spec 15 7543 2703
spec 19257 51 19258
refl 19251
law 19260
subst 19254 19250 19243 19259 19261
+ 18917 1
+ 5 19255
= 19263 19264
spec 22 7543 17806
spec 19265 51 19266
subst 19242 19251 19244 19262 19267
subst 19242 19244 18915 19249 19268
s 18914
= 1 19241
+ 18914 0
s 19272
+ 18917 0
s 19274
= 19275 198
add0 18914
law 19277
refl 19273
law 19279
subst 19276 19272 18914 19278 19280
addS 18914 0
law 19282
subst 19242 19273 19270 19281 19283
refl 19240
law 19285
subst 19271 19240 19270 19284 19286
= 686 198
= 588 1
* 18585 1
* 17992 5
= 19291 1
+ 55 258
+ 743 18641
= 19294 1
+ 1 258
+ 5 18641
= 19297 8
spec 18817 1 18818
refl 19296
law 19300
subst 19298 258 7543 19299 19301
+ 1 18641
= 19294 19303
refl 19293
law 19305
subst 19304 55 1 11740 19306
subst 19295 19296 18914 19302 19307
* 17992 1
+ 55 3674
= 19309 19310
spec 9955 117 9956
spec 19311 1 19312
subst 19292 19293 18914 19308 19313
= 588 64
refl 308
law 19316
subst 19315 303 18585 18791 19317
subst 19289 19290 18914 19314 19318
refl 464
law 19320
subst 19288 308 18914 19319 19321
subst 19239 19270 19240 19287 19322
subst 19239 19240 18915 19269 19323
refl 466
law 19325
subst 19238 464 18915 19324 19326
subst 18913 19231 18916 19236 19327
subst 18913 18916 18845 19230 19328
refl 467
law 19330
subst 18912 466 18845 19329 19331
subst 18441 18846 18451 18911 19332
subst 18441 18451 471 18841 19333
gen 19334
gen 19335
gen 19336
gen 19337
mp 476 18437 19338
intro 19339
imp 443 17252
all 19341
imp 19342 89
all 19343
imp 19344 89
imp 209 19345
all 19346
spec 19346 1 2703
spec 97 1 2703
mp 97 19348 19349
intro 19350
imp 307 17252
all 19352
imp 19353 89
all 19354
imp 19355 89
imp 399 19356
imp 19346 19357
all 19358
imp 1235 454
all 19360
imp 19361 89
all 19362
imp 19363 89
imp 102 19364
ind 19346
* 6 117
s 19367
* 19368 1
* 323 0
s 19370
= 19369 19371
imp 19372 89
all 19373
imp 19374 89
imp 1235 19375
all 19376
spec 19362 0 2703
spec 186 1 2703
imp 102 191
imp 922 19380
all 15388
spec 130 198 2703
spec 19382 0 19383
spec 19381 1 19384
mp 1235 19385 2703
mp 102 19386 5195
mp 185 19379 19387
intro 19388
dne 19389
intro 19390
gen 19391
mp 19377 19378 19392
intro 19393
intro 19394
mp 19365 19366 19395
spec 16502 5 16503
mp 107 19397 16505
mp 399 19398 2703
mp 209 2703 19399
* 15994 17
s 19401
= 17262 19402
imp 19403 89
all 19404
imp 19405 89
imp 6967 19406
all 19407
imp 19408 89
all 19409
imp 19410 89
* 404 5
= 19412 17449
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
all 19417
* 534 5
= 19419 17460
imp 19420 89
all 19421
imp 19422 89
imp 19423 89
all 19424
imp 19425 89
imp 2345 19426
imp 6786 19427
imp 15992 19428
imp 15985 19429
imp 15589 16042
imp 249 19431
all 19432
* 705 5
s 17485
= 19434 19435
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 399 19442
imp 5318 19443
imp 19433 19444
imp 16038 19445
all 19446
= 236 539
imp 19448 89
all 19449
imp 19450 89
= 59 710
imp 19452 89
all 19453
imp 19454 89
imp 383 19455
imp 249 19456
all 19457
* 939 5
* 15118 1
s 19460
= 19459 19461
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
imp 399 19468
imp 395 19469
imp 19458 19470
imp 19451 19471
all 19472
all 19473
spec 420 117 2703
spec 19474 17 19475
spec 19447 17 19476
spec 19430 5 19477
mp 379 19478 2703
mp 391 19479 2703
spec 97 17 2703
mp 6730 19480 19481
mp 960 19482 2703
= 7 583
imp 19484 89
all 19485
imp 19486 89
* 17590 17
s 19488
= 17618 19489
imp 19490 89
all 19491
imp 19492 89
imp 19487 19493
all 19494
imp 19495 89
all 19496
imp 19497 89
= 7 858
imp 19499 89
all 19500
imp 19501 89
* 16255 1
* 16286 17
s 19504
= 19503 19505
imp 19506 89
all 19507
imp 19508 89
imp 19502 19509
all 19510
imp 19511 89
all 19512
imp 19513 89
* 132 19489
+ 19515 17
* 17590 19516
s 19517
= 17618 19518
imp 19519 89
all 19520
imp 19521 89
imp 19487 19522
all 19523
* 17 17449
+ 19525 1
spec 19512 19526 2703
* 939 1
= 19528 5
imp 19529 89
all 19530
imp 19531 89
s 17690
* 17311 19533
* 117 19533
+ 19535 5
* 15994 19536
s 19537
= 1 19518
* 17590 1
s 19540
* 132 19541
+ 19542 1
* 17590 19543
s 19544
* 17592 19541
= 19545 19546
* 16286 1
s 19548
* 5 19549
+ 19550 1
* 16286 19551
s 19552
* 16286 5
s 19554
* 19555 19549
= 19553 19556
all 19557
spec 431 15994 2703
spec 19558 117 19559
spec 19547 5 19560
refl 19538
law 19562
subst 19539 19538 19534 19561 19563
imp 5551 89
* 17592 19489
= 17618 19566
imp 19567 89
all 19568
imp 19569 89
* 16286 384
s 19571
= 19528 19572
imp 19573 89
all 19574
imp 19575 89
* 19572 5
= 19528 19577
imp 19578 89
all 19579
imp 19580 89
imp 19576 19581
= 17542 17
imp 19583 89
all 19584
imp 19585 89
= 17542 69
imp 19587 89
all 19588
imp 19589 89
imp 19586 19590
all 19591
* 198 532
s 19593
spec 269 19594 2703
spec 19592 17311 19595
spec 19582 19533 19596
= 19503 19572
imp 19598 89
all 19599
imp 19600 89
imp 2598 19601
spec 19602 1 2703
spec 214 132 17203
spec 272 1 2703
spec 271 132 19605
mp 19487 19606 2703
mp 4319 19604 19607
mp 19565 19608 2703
mp 2537 19603 19609
mp 17622 19597 19610
mp 19570 2703 19611
intro 19612
* 16286 117
s 19614
* 19572 19615
= 19503 19616
imp 19617 89
all 19618
imp 19619 89
subst 2714 1 132 2703 2718
* 858 710
s 19622
* 19623 1
= 19624 5
imp 19625 89
all 19626
imp 19627 89
* 19533 17311
= 1 19566
* 17592 1
* 1 17592
= 19631 19632
spec 66 17311 2703
spec 19633 19533 19634
refl 19534
law 19636
subst 19630 19534 19629 19635 19637
* 15088 1
= 19639 19489
imp 19640 89
all 19641
imp 19642 89
= 19624 19615
imp 19644 89
all 19645
imp 19646 89
* 19615 5
= 19624 19648
imp 19649 89
all 19650
imp 19651 89
imp 19647 19652
* 823 815
s 19654
* 19655 1
= 19656 17
imp 19657 89
all 19658
imp 19659 89
= 19656 69
imp 19661 89
all 19662
imp 19663 89
imp 19660 19664
all 19665
spec 269 15059 2703
spec 19666 19533 19667
spec 19653 17311 19668
* 15059 17
= 19670 19533
spec 19641 17 2703
mp 19671 19672 2703
intro 19673
mp 19643 19669 19674
subst 19628 19629 19534 19638 19675
subst 19620 132 1 19621 19676
mp 19570 2703 19677
intro 19678
mp 19565 19613 19679
intro 19680
dne 19681
subst 19532 19534 19538 19564 19682
intro 19683
gen 19684
mp 19524 19527 19685
intro 19686
mp 19514 2703 19687
intro 19688
gen 19689
mp 19415 2703 19690
intro 19691
dne 19692
mp 19498 2703 19693
intro 19694
gen 19695
mp 19418 19483 19696
intro 19697
dne 19698
mp 19411 2703 19699
intro 19700
gen 19701
mp 19344 19400 19702
intro 19703
dne 19704
intro 19705
intro 19706
gen 19707
mp 19359 19396 19708
mp 19347 19351 19709
intro 19710
intro 19711
gen 19712
gen 19713
mp 463 19340 19714
intro 19715
s 153
* 17 19717
+ 19718 5
* 117 19719
s 19720
= 19721 1
* 17 17
* 5 19723
* 1 19724
+ 11301 7509
+ 19725 19726
+ 51 19727
s 368
* 19729 19717
= 1 19730
= 19730 1
+ 51 7509
+ 51 11301
* 19733 19734
+ 51 7511
+ 51 10525
* 19736 19737
= 19738 1
+ 19725 7509
+ 19734 19740
* 5 18444
+ 19742 7511
+ 19737 19743
= 19744 1
+ 11301 19740
+ 51 19746
+ 10525 19743
+ 51 19748
= 19749 236
+ 19742 1
+ 10525 19751
+ 10525 1
+ 19742 19753
= 19752 19754
+ 10571 8
+ 10571 1
+ 5 19757
= 19756 19758
all 19759
spec 34 11301 2703
spec 19760 19725 19761
spec 19755 7509 19762
refl 19747
law 19764
subst 19750 19746 19727 19763 19765
+ 19737 1
+ 51 19753
= 19767 19768
spec 9593 11301 9594
spec 19769 19740 19770
subst 19745 19747 19728 19766 19771
* 51 19734
* 7509 19734
+ 19773 19774
* 51 19737
* 7511 19737
+ 19776 19777
= 19778 1
+ 19734 19774
+ 19737 19777
= 19781 19767
= 19777 1
+ 7509 19725
+ 7511 1
+ 1 7511
= 19785 19786
spec 15 7509 2703
spec 19787 19725 19788
* 7509 11301
+ 18737 19790
* 7511 51
* 7511 10525
+ 19792 19793
= 19794 1
+ 7509 19790
+ 7511 19793
= 19797 19785
= 19793 1
* 1 19723
* 5 19800
* 5 18443
* 17 19802
= 19803 1
* 64 19723
spec 11258 19723 11259
* 59 19723
* 69 18443
* 1 18443
= 19808 19809
refl 19807
law 19811
subst 19810 59 64 11304 19812
= 1 19808
spec 84 19723 11309
subst 19814 19807 19801 19815 19812
subst 19804 19807 19805 19813 19816
subst 19804 19805 19725 19806 19817
* 17 11301
* 5 19819
* 117 10525
* 17 19821
= 19822 70
= 19821 1
* 11301 17
* 10525 1
* 5 258
= 19826 19827
spec 85 17 11071
spec 19828 17 19829
* 70 17
* 153 117
= 19832 7543
spec 7566 1 7567
refl 19831
law 19835
subst 19833 70 11301 19834 19836
= 1 19832
spec 18677 1 18678
spec 7534 17 19839
subst 19838 19831 19819 19840 19836
subst 19824 19831 19825 19837 19841
subst 19824 19825 19800 19830 19842
refl 19820
law 19844
subst 19823 19819 19800 19843 19845
spec 7577 11301 7578
subst 19799 19820 19801 19846 19847
subst 19799 19801 19725 19818 19848
refl 19796
law 19850
subst 19798 19790 19725 19849 19851
+ 1 19793
= 19794 19853
spec 53 7509 2703
refl 19791
law 19856
subst 19854 18737 7509 19855 19857
subst 19795 19796 19784 19852 19858
* 7511 236
+ 19792 7575
= 19860 19861
* 18463 8
* 18463 5
+ 19864 18671
= 19863 19865
all 19866
spec 74 7509 2703
spec 19867 51 19868
spec 19862 11301 19869
subst 19783 19791 19784 19859 19870
subst 19783 19784 19740 19789 19871
refl 19780
law 19873
subst 19782 19774 19740 19872 19874
+ 1 19777
= 19778 19876
= 19776 1
* 51 11301
+ 15236 19879
* 51 10525
+ 15236 19881
= 19882 1
+ 51 19879
+ 51 19881
= 19885 236
spec 56 11301 2703
refl 19884
law 19888
subst 19886 19879 11301 19887 19889
+ 1 19881
= 19882 19891
refl 19880
law 19893
subst 19892 15236 51 15314 19894
subst 19883 19884 19734 19890 19895
* 51 236
+ 15236 55
= 19897 19898
spec 11192 51 11193
spec 19899 11301 19900
subst 19878 19880 19734 19896 19901
refl 19775
law 19903
subst 19877 19773 19734 19902 19904
subst 19779 19780 19741 19875 19905
* 19736 1
+ 55 7575
= 19907 19908
spec 9955 7509 9956
spec 19909 19734 19910
subst 19739 19775 19741 19906 19911
subst 19739 19741 19728 19772 19912
* 19733 422
* 19736 19717
= 19915 19907
= 19717 1
+ 11301 51
+ 1 10525
= 19753 19919
spec 15 11301 2703
spec 19920 51 19921
s 11301
+ 10525 51
= 1 19924
= 19924 1
+ 11301 0
s 19927
+ 10525 0
s 19929
= 19930 198
add0 11301
law 19932
refl 19928
law 19934
subst 19931 19927 11301 19933 19935
addS 11301 0
law 19937
subst 19926 19928 19923 19936 19938
refl 19918
law 19940
subst 19925 19918 19923 19939 19941
= 19717 198
refl 422
law 19944
subst 19943 70 11301 19834 19945
subst 19917 19923 19918 19942 19946
subst 19917 19918 19734 19922 19947
refl 19914
law 19949
subst 19916 422 19734 19948 19950
* 1 19717
= 19730 19952
= 19729 1
+ 7509 51
spec 19787 51 19788
s 7509
+ 7511 51
= 1 19958
= 19958 1
+ 7509 0
s 19961
+ 7511 0
s 19963
= 19964 198
add0 7509
law 19966
refl 19962
law 19968
subst 19965 19961 7509 19967 19969
addS 7509 0
law 19971
subst 19960 19962 19957 19970 19972
refl 19955
law 19974
subst 19959 19955 19957 19973 19975
= 19729 198
refl 427
law 19978
subst 19977 69 7509 7568 19979
subst 19954 19957 19955 19976 19980
subst 19954 19955 19733 19956 19981
refl 428
law 19983
subst 19953 427 19733 19982 19984
subst 19732 19914 19735 19951 19985
subst 19732 19735 19728 19913 19986
subst 19731 428 19728 19987 19984
+ 19727 51
+ 10525 7511
+ 19742 19990
+ 19991 51
= 19992 1
+ 51 19726
+ 19725 19994
+ 19742 236
+ 51 19751
= 19996 19997
* 17 18466
+ 19999 8
+ 19999 1
+ 5 20001
= 20000 20002
all 20003
spec 34 19725 2703
spec 20004 51 20005
spec 19998 19726 20006
+ 19726 51
+ 19725 20008
+ 19990 51
+ 19742 20010
= 20011 19751
= 20010 1
+ 11301 19733
+ 10525 236
= 20015 19768
spec 19760 51 19761
spec 20016 7509 20017
+ 11301 19955
+ 10525 19958
= 20020 19753
refl 20019
law 20022
subst 20021 19955 19733 19956 20023
+ 19990 1
+ 10525 19785
= 20025 20026
+ 10571 5
+ 20028 1
= 20029 19756
all 20030
spec 23 11301 2703
spec 20031 7509 20032
spec 20027 51 20033
subst 20013 20019 20014 20024 20034
subst 20013 20014 19994 20018 20035
refl 20009
law 20037
subst 20012 20008 19994 20036 20038
+ 19991 1
+ 19742 20025
= 20040 20041
+ 19999 5
+ 20043 1
= 20044 20000
all 20045
spec 23 19725 2703
spec 20046 19726 20047
spec 20042 51 20048
subst 19993 20009 19995 20039 20049
subst 19993 19995 19728 20007 20050
s 19727
= 1 19992
+ 19727 0
s 20054
+ 19991 0
s 20056
= 20057 198
add0 19727
law 20059
refl 20055
law 20061
subst 20058 20054 19727 20060 20062
addS 19727 0
law 20064
subst 19993 20055 20052 20063 20065
refl 19989
law 20067
subst 20053 19989 20052 20066 20068
= 19721 198
= 19720 1
* 1 7509
+ 20072 5
+ 1 20073
* 17 20074
* 5 7511
+ 20076 17
+ 5 20077
* 117 20078
= 20079 1
* 17 20073
+ 70 20081
* 117 20077
+ 153 20083
= 20084 1
+ 11301 20081
+ 10525 20083
= 20087 19753
= 20083 1
* 17 20072
+ 20090 69
* 117 20076
+ 20092 368
= 20093 1
+ 19725 69
+ 19742 368
= 20096 19751
refl 20095
law 20098
subst 20097 69 7509 7568 20099
+ 1 368
= 20093 20101
= 20092 1
* 17 7509
* 1 20104
* 5 19112
= 20106 59
= 19112 1
* 7509 17
spec 7577 17 7578
* 69 17
= 19118 7543
refl 20111
law 20113
subst 20112 69 7509 7568 20114
= 1 19118
* 368 1
* 117 70
= 20117 20118
spec 18677 5 18678
spec 20119 17 20120
subst 20116 20111 20104 20121 20114
subst 20108 20111 20109 20115 20122
subst 20108 20109 19724 20110 20123
refl 20105
law 20125
subst 20107 20104 19724 20124 20126
* 11301 7509
spec 19828 7509 19829
* 70 7509
* 153 7511
= 20131 18442
refl 20130
law 20133
subst 20132 70 11301 19834 20134
= 1 20131
spec 7534 7509 19839
subst 20136 20130 20090 20137 20134
subst 20103 20130 20128 20135 20138
subst 20103 20128 20105 20129 20139
subst 20103 20105 19725 20127 20140
refl 20091
law 20142
subst 20102 20090 19725 20141 20143
subst 20094 20095 19740 20100 20144
+ 20076 1
* 117 20146
+ 20092 258
= 20147 20148
spec 18644 20072 18645
spec 20149 5 20150
subst 20089 20091 19740 20145 20151
refl 20086
law 20153
subst 20088 20081 19740 20152 20154
+ 1 20083
= 20084 20156
refl 20082
law 20158
subst 20157 70 11301 19834 20159
subst 20085 20086 19746 20155 20160
spec 18644 1 18645
spec 11721 20073 20162
subst 20080 20082 19746 20161 20163
subst 20080 19746 19727 19763 20164
= 19720 258
= 19719 1
+ 20073 1
+ 20077 5
= 20169 1
+ 20072 13
+ 20076 8
+ 5 20146
= 20172 20173
* 17 18463
+ 20175 8
+ 20175 1
+ 5 20177
= 20176 20178
all 20179
spec 34 20072 2703
spec 20180 1 20181
spec 20174 5 20182
+ 20072 8
+ 20076 18
= 20185 20146
refl 20184
law 20187
subst 20186 8 13 18045 20188
+ 20077 1
+ 20076 25
= 20190 20191
+ 20175 5
+ 20193 1
= 20194 20176
all 20195
spec 23 20072 2703
spec 20196 5 20197
spec 20192 1 20198
subst 20170 20184 20171 20189 20199
subst 20170 20171 20074 20183 20200
= 19719 13
= 19718 1
* 5 19734
* 17 19737
= 20205 1
+ 5 20072
spec 17225 20072 17226
* 5 11301
+ 7366 20209
* 17 10525
+ 17859 20211
= 20212 1
+ 5 20209
+ 17 20211
= 20215 25
= 20211 1
* 64 17
spec 11258 17 11259
* 59 17
* 69 117
= 20221 7543
refl 20220
law 20223
subst 20222 59 64 11304 20224
= 1 20221
spec 84 17 11309
subst 20226 20220 20209 20227 20224
subst 20217 20220 20218 20225 20228
subst 20217 20218 20072 20219 20229
refl 20214
law 20231
subst 20216 20209 20072 20230 20232
+ 1 20211
= 20212 20234
refl 20210
law 20236
subst 20235 7366 5 17877 20237
subst 20213 20214 20207 20233 20238
spec 17884 11301 17885
subst 20206 20210 20207 20239 20240
subst 20206 20207 20073 20208 20241
= 19718 70
refl 423
law 20244
subst 20243 422 19734 19948 20245
subst 20203 20204 20073 20242 20246
refl 424
law 20248
subst 20202 423 20073 20247 20249
subst 20167 20168 20074 20201 20250
refl 425
law 20252
subst 20166 424 20074 20251 20253
subst 20071 20075 19727 20165 20254
refl 426
law 20256
subst 20070 425 19727 20255 20257
subst 19722 20052 19989 20069 20258
subst 19722 19989 19728 20051 20259
subst 19722 19728 428 19988 20260
gen 20261
gen 20262
gen 20263
mp 432 19716 20264
intro 20265
* 14449 5
* 15059 1
s 20268
= 20267 20269
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
all 20274
imp 20275 89
= 58 384
imp 20277 89
all 20278
spec 15991 198 2703
spec 240 1 2703
mp 240 20280 20281
imp 655 191
imp 4172 20283
spec 19382 17 19383
spec 20284 117 20285
+ 198 5
= 20287 17
spec 441 5 2703
+ 6 17
= 20290 1
+ 51 13
+ 173 5
= 1 20293
= 20293 1
+ 51 17
+ 20296 5
= 20297 1
+ 51 18
= 20299 236
refl 9591
law 20301
subst 20300 8 13 18045 20302
+ 20296 1
+ 51 25
= 20304 20305
spec 9593 5 9594
spec 20306 1 20307
subst 20298 9591 20292 20303 20308
= 20293 13
= 173 1
+ 5 51
spec 17225 51 17226
+ 17 51
= 1 20314
= 20314 1
s 4501
s 7152
= 20318 198
refl 20317
law 20320
subst 20319 4501 5 7361 20321
addS 5 0
law 20323
subst 20316 20317 6 20322 20324
refl 20312
law 20326
subst 20315 20312 6 20325 20327
subst 20311 20312 4222 20313 20328
refl 7
law 20330
subst 20310 6 4222 20329 20331
subst 20295 9590 20292 20309 20332
subst 20294 7 20292 20333 20331
+ 236 5
spec 9593 1 9594
spec 9592 5 20336
= 20290 42
= 6 1
spec 15 1 2703
spec 14 51 20340
= 1 20312
= 20312 1
s 4493
= 20317 198
refl 20344
law 20346
subst 20345 4493 1 4508 20347
addS 1 0
law 20349
subst 20343 20344 198 20348 20350
refl 15340
law 20352
subst 20342 15340 198 20351 20353
subst 20339 15340 236 20341 20354
refl 20287
law 20356
subst 20338 198 236 20355 20357
subst 20291 20335 20292 20337 20358
subst 20291 20292 7 20334 20359
subst 20291 7 17 2703 20360
mp 20288 20289 20361
intro 20362
mp 443 20286 20363
mp 1775 20364 2703
mp 2345 20282 20365
* 16137 5
s 19639
= 20367 20368
imp 20369 89
all 20370
imp 20371 89
imp 20372 89
all 20373
imp 20374 89
* 14449 1
* 14448 14448
* 14448 20377
s 20378
= 20376 20379
imp 20380 89
all 20381
= 236 14448
imp 20383 89
all 20384
imp 20385 89
spec 366 400 2703
spec 8581 384 8582
mp 8571 20388 8584
mp 16038 20389 2703
mp 20386 20387 20390
* 583 710
s 20392
* 20393 5
s 19624
= 20394 20395
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
all 20400
imp 20401 89
* 581 17
* 581 16136
* 20403 20404
+ 20405 5
* 16137 20406
= 20407 20368
imp 20408 89
all 20409
imp 20410 89
* 303 14448
* 12646 20412
+ 20413 1
spec 20400 20414 2703
* 14449 20414
* 15059 20413
s 20417
= 20416 20418
spec 20409 20413 2703
= 20407 1
* 14449 20413
+ 20422 20376
* 16137 20405
+ 20424 20367
= 20425 1
+ 20422 20379
* 16136 16136
* 16136 20428
s 20429
+ 20424 20430
= 20431 1
* 533 20413
s 20433
+ 20422 20434
* 14997 20405
s 20436
+ 20424 20437
= 20438 1
+ 14449 533
* 20440 20413
s 20441
+ 16137 14997
* 20443 20405
s 20444
* 1 20405
s 20446
= 20445 20447
= 1 15088
= 15088 1
+ 303 173
* 20451 532
s 20452
+ 581 303
* 20454 539
s 20455
= 20456 1
+ 14448 533
s 20458
= 1 20443
+ 16137 1
+ 16136 1
s 20462
= 20461 20463
spec 11 14448 2703
spec 20464 533 20465
refl 20440
law 20467
subst 20460 20440 20459 20466 20468
= 20456 198
* 20454 1
+ 591 308
= 20471 20472
+ 583 5
* 20474 1
+ 8710 59
= 20475 20476
all 20477
spec 80 303 2703
spec 20478 173 20479
spec 20473 532 20480
refl 20453
law 20482
subst 20470 20452 20458 20481 20483
subst 20457 20459 20440 20469 20484
s 8380
= 15088 20486
s 1460
= 1 20454
addS 303 17
law 20490
refl 20451
law 20492
subst 20489 20451 20488 20491 20493
= 583 198
+ 581 117
= 1 20496
refl 1460
law 20498
subst 20497 1460 132 2703 20499
refl 581
law 20501
subst 20495 132 1460 20500 20502
subst 18013 20488 20451 20494 20503
refl 15059
law 20505
subst 20487 581 20451 20504 20506
subst 20450 20453 20440 20485 20507
subst 20449 15059 20440 20508 20506
refl 20442
law 20510
subst 20448 20440 15059 20509 20511
+ 20422 20433
s 20513
+ 20424 20436
s 20515
= 20516 198
= 1 20444
* 20443 1
* 16137 1
* 14997 1
+ 20520 20521
= 20519 20522
+ 20393 5
* 20524 1
* 20393 1
+ 20526 59
= 20525 20527
all 20528
spec 80 14449 2703
spec 20529 533 20530
spec 20523 20413 20531
refl 20441
law 20533
subst 20518 20441 20513 20532 20534
refl 20514
law 20536
subst 20517 20513 20441 20535 20537
addS 20422 20433
law 20539
subst 20439 20514 20442 20538 20540
subst 20439 20442 20418 20512 20541
+ 20424 198
= 20431 20543
= 1 20436
= 20436 1
* 173 12646
* 532 20412
* 20547 20548
* 539 20404
* 1 20550
= 20551 20429
* 303 20403
= 1 20553
= 20553 1
* 303 763
* 581 14213
= 20557 591
refl 20556
law 20559
subst 20558 763 532 2703 20560
+ 20076 10525
+ 7509 20562
+ 5 20563
= 1 20557
= 20557 1
+ 5 7509
* 18585 20567
* 17992 18446
= 20569 1
+ 20567 20562
+ 18446 1
+ 17 19785
= 20572 20573
spec 17765 7509 17766
spec 20574 20562 20575
* 51 20567
* 117 20567
+ 20577 20578
* 51 18446
* 132 18446
+ 20580 20581
= 20582 1
+ 20567 20578
+ 18446 20581
= 20585 20572
= 20581 1
+ 10525 20076
+ 1 10571
= 19757 20589
spec 15 10525 2703
spec 20590 20076 20591
* 117 7509
+ 153 20593
* 132 7511
+ 151 20595
= 20596 1
+ 10525 20593
+ 10571 20595
= 20599 19757
= 20595 1
* 5 368
* 17 3588
= 20603 70
refl 20602
law 20605
subst 20604 368 7511 18819 20606
* 10525 17
* 10571 1
* 17 3674
= 20609 20610
spec 7535 117 7536
spec 20611 17 20612
* 153 17
* 151 117
= 20615 7543
refl 20614
law 20617
subst 20616 153 10525 19151 20618
= 1 20615
* 151 1
* 132 70
= 20621 20622
spec 11023 5 11024
spec 20623 17 20624
subst 20620 20614 20593 20625 20618
subst 20601 20614 20608 20619 20626
subst 20601 20608 20602 20613 20627
subst 20601 20602 20076 20607 20628
refl 20598
law 20630
subst 20600 20593 20076 20629 20631
+ 1 20595
= 20596 20633
refl 20594
law 20635
subst 20634 153 10525 19151 20636
subst 20597 20598 20588 20632 20637
* 132 25
+ 151 3674
= 20639 20640
* 384 8
+ 7539 11074
= 20642 20643
all 20644
spec 74 117 2703
spec 20645 5 20646
spec 20641 7509 20647
subst 20587 20594 20588 20638 20648
subst 20587 20588 20562 20592 20649
refl 20584
law 20651
subst 20586 20578 20562 20650 20652
+ 1 20581
= 20582 20654
= 20580 1
* 51 7509
+ 743 20657
+ 9891 19196
= 20659 1
+ 5 20657
+ 17 19196
= 20662 25
spec 56 7509 2703
refl 20661
law 20665
subst 20663 20657 7509 20664 20666
+ 1 19196
= 20659 20668
refl 20658
law 20670
subst 20669 743 5 11359 20671
subst 20660 20661 20567 20667 20672
spec 19216 7509 19217
subst 20656 20658 20567 20673 20674
refl 20579
law 20676
subst 20655 20577 20567 20675 20677
subst 20583 20584 20571 20653 20678
spec 19311 20567 19312
subst 20570 20579 20571 20679 20680
subst 20570 20571 20564 20576 20681
* 18585 763
* 17992 14213
= 20684 19309
= 14213 1
* 20296 5
* 18585 17
= 20688 1
+ 743 69
+ 9891 368
= 20691 1
+ 5 69
+ 17 368
= 20694 25
refl 20693
law 20696
subst 20695 69 7509 7568 20697
= 20691 20101
refl 20690
law 20700
subst 20699 743 5 11359 20701
subst 20692 20693 20567 20698 20702
= 19290 19293
spec 9955 17 9956
spec 20704 5 20705
subst 20689 20690 20567 20703 20706
= 14213 11301
= 303 1
spec 15700 51 15701
= 1 18774
= 18774 1
= 18778 198
add0 17
law 20714
refl 20318
law 20716
subst 20713 7152 17 20715 20717
addS 17 0
law 20719
subst 20712 20318 173 20718 20720
refl 20314
law 20722
subst 20711 20314 173 20721 20723
subst 20709 20314 20296 20710 20724
refl 763
law 20726
subst 20708 173 20296 20725 20727
subst 20686 20687 20567 20707 20728
refl 20683
law 20730
subst 20685 763 20567 20729 20731
* 1 14213
= 20557 20733
subst 20734 303 18585 18791 20560
subst 20566 20683 20568 20732 20735
subst 20566 20568 20564 20682 20736
subst 20565 20556 20564 20737 20560
+ 5 10525
* 20296 20739
+ 17 10571
* 18585 20741
= 20742 1
+ 7509 20076
+ 20739 20744
+ 7511 20175
+ 20741 20746
= 20747 1
+ 10525 20744
+ 5 20749
+ 10571 20746
+ 17 20751
= 20752 25
= 20751 1
+ 7509 20588
+ 10571 20175
+ 7511 20756
= 20757 19785
refl 20755
law 20759
subst 20758 20588 20562 20592 20760
+ 10571 19785
+ 7511 19757
= 20762 20763
+ 10527 8
+ 10527 1
+ 5 20766
= 20765 20767
all 20768
spec 34 10525 2703
spec 20769 7509 20770
spec 20764 20076 20771
subst 20754 20755 20563 20761 20772
refl 20750
law 20774
subst 20753 20749 20563 20773 20775
+ 20741 1
+ 17 19757
= 20777 20778
spec 17765 10525 17766
spec 20779 20744 20780
subst 20748 20750 20564 20776 20781
* 51 20739
* 17 20739
+ 20783 20784
* 51 20741
* 117 20741
+ 20786 20787
= 20788 1
+ 20739 20784
+ 20741 20787
= 20791 20777
= 20787 1
+ 69 20211
* 117 10571
+ 368 20795
= 20796 1
+ 7509 20211
+ 7511 20795
= 20799 19785
= 20795 1
* 7509 117
spec 7577 117 7578
* 368 132
= 20804 11115
refl 20221
law 20806
subst 20805 69 7509 7568 20807
= 1 20804
spec 20119 117 20120
subst 20809 20221 20211 20810 20807
subst 20801 20221 20802 20808 20811
subst 20801 20802 20076 20803 20812
refl 20798
law 20814
subst 20800 20211 20076 20813 20815
+ 1 20795
= 20796 20817
refl 20794
law 20819
subst 20818 69 7509 7568 20820
subst 20797 20798 20744 20816 20821
* 117 25
+ 368 258
= 20823 20824
spec 18644 5 18645
spec 20825 10525 20826
subst 20793 20794 20744 20822 20827
refl 20790
law 20829
subst 20792 20784 20744 20828 20830
+ 1 20787
= 20788 20832
= 20786 1
+ 743 19881
* 51 10571
+ 9891 20836
= 20837 1
+ 5 19881
+ 17 20836
= 20840 25
spec 56 10525 2703
refl 20839
law 20843
subst 20841 19881 10525 20842 20844
+ 1 20836
= 20837 20846
refl 20835
law 20848
subst 20847 743 5 11359 20849
subst 20838 20839 20739 20845 20850
spec 19216 10525 19217
subst 20834 20835 20739 20851 20852
refl 20785
law 20854
subst 20833 20783 20739 20853 20855
subst 20789 20790 20745 20831 20856
spec 20704 20739 20705
subst 20743 20785 20745 20857 20858
subst 20743 20745 20564 20782 20859
* 20296 12646
* 18585 20403
= 20862 19290
= 20403 1
* 18585 5
* 17992 17
= 20866 1
+ 743 153
+ 9891 151
= 20869 1
+ 5 153
+ 17 151
= 20872 25
refl 20871
law 20874
subst 20873 153 10525 19151 20875
+ 1 151
= 20869 20877
refl 20868
law 20879
subst 20878 743 5 11359 20880
subst 20870 20871 20739 20876 20881
spec 19311 5 19312
subst 20867 20868 20739 20882 20883
= 20403 11301
refl 12646
law 20886
subst 20885 303 18585 18791 20887
subst 20864 20865 20739 20884 20888
refl 20861
law 20890
subst 20863 12646 20739 20889 20891
* 1 20403
= 20553 20893
refl 20547
law 20895
subst 20894 173 20296 20725 20896
subst 20555 20861 20740 20892 20897
subst 20555 20740 20564 20860 20898
subst 20555 20564 20556 20738 20899
subst 20555 20556 14448 20561 20900
subst 20554 20547 14448 20901 20896
* 16136 1
= 20903 20429
= 1 20550
= 20550 1
* 532 303
* 20907 14448
* 539 581
* 20909 16136
* 1 16136
= 20910 20911
spec 8394 303 8395
refl 20908
law 20914
subst 20912 20907 14448 20913 20915
= 1 20910
* 20909 1
* 539 591
= 20918 20919
spec 8425 303 8426
spec 20920 14448 20921
subst 20917 20908 20548 20922 20915
subst 20906 20908 20377 20916 20923
refl 20548
law 20925
subst 20905 20548 20377 20924 20926
refl 20378
law 20928
subst 20904 20377 20548 20927 20929
subst 20552 14448 20547 20902 20930
* 20403 1
* 14997 20932
* 20553 7491
= 20933 20934
* 15043 59
* 588 11574
= 20936 20937
all 20938
* 9866 59
* 1381 70
= 20940 20941
all 20942
all 20943
spec 374 173 2703
spec 20944 532 20945
spec 20939 12646 20946
spec 20935 20412 20947
subst 20546 20549 20378 20931 20948
refl 20433
law 20950
subst 20545 20433 20378 20949 20951
refl 20427
law 20953
subst 20544 20378 20433 20952 20954
subst 20432 20435 20418 20542 20955
+ 20424 1
= 20425 20957
refl 20423
law 20959
subst 20958 20376 20379 2703 20960
subst 20426 20427 20418 20956 20961
+ 20405 1
* 16137 20963
+ 20424 20520
= 20964 20965
* 20393 8
+ 20394 20526
= 20967 20968
all 20969
spec 74 14449 2703
spec 20970 20413 20971
spec 20966 1 20972
subst 20421 20423 20418 20962 20973
mp 20419 20420 20974
intro 20975
mp 20411 20415 20976
intro 20977
mp 20402 2703 20978
intro 20979
gen 20980
mp 20382 20391 20981
intro 20982
dne 20983
mp 20375 2703 20984
intro 20985
gen 20986
mp 20279 20366 20987
intro 20988
dne 20989
mp 20276 2703 20990
intro 20991
gen 20992
mp 398 2703 20993
intro 20994
dne 20995
intro 20996
intro 20997
intro 20998
intro 20999
gen 21000
gen 21001
gen 21002
gen 21003
mp 421 20266 21004
intro 21005
* 3588 69
= 21007 1
* 117 83
* 117 69
* 132 21010
= 21011 1
* 117 11257
* 151 153
= 1 21014
spec 20623 70 20624
refl 370
law 21017
subst 21015 370 21013 21016 21018
= 21011 3674
= 21010 1
* 17 153
= 1 21022
= 21022 1
= 21022 70
refl 11257
law 21026
subst 21025 70 11301 19834 21027
subst 21024 20209 20072 20230 21028
subst 21023 11257 20072 21029 21027
* 17 64
= 20593 1
* 1 69
= 20602 59
refl 21033
law 21035
subst 21034 69 7509 7568 21036
* 11301 5
spec 19828 5 19829
* 70 5
= 20614 11301
refl 21040
law 21042
subst 21041 70 11301 19834 21043
= 1 20614
spec 7534 5 19839
subst 21045 21040 21031 21046 21043
subst 21032 21040 21038 21044 21047
subst 21032 21038 21033 21039 21048
subst 21032 21033 20072 21037 21049
= 21010 258
refl 83
law 21052
subst 21051 59 64 11304 21053
subst 21021 21031 20072 21050 21054
subst 21021 20072 11257 21030 21055
refl 21009
law 21057
subst 21020 83 11257 21056 21058
subst 21012 21013 370 21019 21059
spec 19127 59 19128
subst 21008 21009 370 21060 21061
gen 21062
gen 21063
gen 21064
gen 21065
mp 375 21006 21066
intro 21067
spec 357 1 2703
mp 249 21069 2703
* 17 19723
s 21071
= 1408 21072
imp 21073 89
all 21074
imp 21075 89
s 59
* 6 21077
= 21078 361
spec 21074 21077 2703
s 64
* 198 21081
* 1 1
* 1 21083
s 21084
= 21082 21085
subst 3221 5 198 2703 3567
* 6 5
s 21088
* 14685 21089
= 21090 1
+ 21083 21084
+ 21083 21092
+ 21083 21093
+ 1 21094
+ 1 21095
+ 1 21096
+ 51 21097
+ 51 21098
* 198 198
* 198 21100
s 21101
* 6 6
* 6 21103
s 21104
= 1 21105
= 21105 1
+ 21098 51
+ 359 360
+ 359 21109
+ 359 21110
+ 5 21111
+ 5 21112
+ 5 21113
+ 51 21114
+ 21115 51
= 21116 1
+ 21097 51
+ 51 21118
+ 21114 51
+ 51 21120
= 21121 236
= 21120 1
+ 51 21096
+ 1 21124
spec 19246 21096 19248
+ 21096 51
+ 1 21127
+ 21113 51
+ 5 21129
= 21130 8
= 21129 1
+ 51 21095
+ 1 21133
spec 19246 21095 19248
+ 21095 51
+ 1 21136
+ 21112 51
+ 5 21138
= 21139 8
= 21138 1
+ 51 21094
+ 1 21142
spec 19246 21094 19248
+ 21094 51
+ 1 21145
+ 21111 51
+ 5 21147
= 21148 8
= 21147 1
+ 51 21093
+ 21083 21151
+ 359 236
+ 359 1
+ 51 21154
= 21153 21155
+ 19723 8
+ 19723 1
+ 5 21158
= 21157 21159
all 21160
spec 34 21083 2703
spec 21161 51 21162
spec 21156 21093 21163
+ 21093 51
+ 21083 21165
+ 21110 51
+ 359 21167
= 21168 21154
= 21167 1
+ 51 21092
+ 21083 21171
spec 21156 21092 21163
+ 21092 51
+ 21083 21174
+ 21109 51
+ 359 21176
= 21177 21154
= 21176 1
+ 51 21084
+ 21083 21180
spec 21156 21084 21163
+ 21084 51
+ 21083 21183
+ 360 51
+ 359 21185
= 21186 21154
+ 360 1
+ 1 360
= 21188 21189
spec 15 21084 2703
spec 21190 51 21191
refl 21184
law 21193
subst 21187 21183 21180 21192 21194
+ 21109 1
+ 359 21188
= 21196 21197
+ 19723 5
+ 21199 1
= 21200 21157
all 21201
spec 23 21083 2703
spec 21202 21084 21203
spec 21198 51 21204
subst 21179 21184 21181 21195 21205
subst 21179 21181 21171 21182 21206
refl 21175
law 21208
subst 21178 21174 21171 21207 21209
+ 21110 1
+ 359 21196
= 21211 21212
spec 21202 21092 21203
spec 21213 51 21214
subst 21170 21175 21172 21210 21215
subst 21170 21172 21151 21173 21216
refl 21166
law 21218
subst 21169 21165 21151 21217 21219
+ 21111 1
+ 359 21211
= 21221 21222
spec 21202 21093 21203
spec 21223 51 21224
subst 21150 21166 21152 21220 21225
subst 21150 21152 21142 21164 21226
refl 21146
law 21228
subst 21149 21145 21142 21227 21229
+ 21112 1
+ 5 21221
= 21231 21232
spec 22 21094 17806
spec 21233 51 21234
subst 21141 21146 21143 21230 21235
subst 21141 21143 21133 21144 21236
refl 21137
law 21238
subst 21140 21136 21133 21237 21239
+ 21113 1
+ 5 21231
= 21241 21242
spec 22 21095 17806
spec 21243 51 21244
subst 21132 21137 21134 21240 21245
subst 21132 21134 21124 21135 21246
refl 21128
law 21248
subst 21131 21127 21124 21247 21249
+ 21114 1
+ 5 21241
= 21251 21252
spec 22 21096 17806
spec 21253 51 21254
subst 21123 21128 21125 21250 21255
subst 21123 21125 21098 21126 21256
refl 21119
law 21258
subst 21122 21118 21098 21257 21259
+ 21115 1
+ 51 21251
= 21261 21262
spec 9593 21097 9594
spec 21263 51 21264
subst 21117 21119 21099 21260 21265
s 21098
= 1 21116
+ 21098 0
s 21269
+ 21115 0
s 21271
= 21272 198
add0 21098
law 21274
refl 21270
law 21276
subst 21273 21269 21098 21275 21277
addS 21098 0
law 21279
subst 21117 21270 21267 21278 21280
refl 21108
law 21282
subst 21268 21108 21267 21281 21283
= 21105 198
= 21104 1
+ 1 21083
+ 1 21287
+ 51 21288
* 236 21289
+ 5 359
+ 5 21291
+ 51 21292
* 4222 21293
= 21294 1
+ 1 21093
+ 21289 21296
+ 5 21110
+ 21293 21298
= 21299 1
+ 21288 21296
+ 51 21301
+ 21292 21298
+ 51 21303
= 21304 236
= 21303 1
+ 21287 21296
+ 1 21307
+ 21291 21298
+ 5 21309
= 21310 8
= 21309 1
+ 21083 21296
+ 1 21313
+ 359 21298
+ 5 21315
= 21316 8
+ 359 8
+ 5 21154
= 21318 21319
spec 21161 1 21162
spec 21320 21093 21321
refl 21314
law 21323
subst 21317 21313 21095 21322 21324
+ 21291 1
= 21326 21319
spec 22 21083 17806
spec 21327 21296 21328
subst 21312 21314 21096 21325 21329
refl 21308
law 21331
subst 21311 21307 21096 21330 21332
+ 21292 1
+ 5 21326
= 21334 21335
spec 22 21287 17806
spec 21336 21296 21337
subst 21306 21308 21097 21333 21338
refl 21302
law 21340
subst 21305 21301 21097 21339 21341
+ 21293 1
+ 51 21334
= 21343 21344
spec 9593 21288 9594
spec 21345 21296 21346
subst 21300 21302 21098 21342 21347
* 51 21289
* 1 21289
+ 21349 21350
* 51 21293
* 5 21293
+ 21352 21353
= 21354 1
+ 21289 21350
+ 21293 21353
= 21357 21343
= 21353 1
* 1 21288
+ 52 21360
* 5 21292
+ 7366 21362
= 21363 1
+ 1 21360
+ 5 21362
= 21366 8
= 21362 1
* 1 21287
+ 21083 21369
* 5 21291
+ 359 21371
= 21372 21154
* 5 8
+ 359 59
= 21374 21375
spec 73 1 17905
spec 21376 21083 21377
refl 21370
law 21379
subst 21373 21369 21092 21378 21380
spec 21376 21287 21377
subst 21368 21370 21093 21381 21382
refl 21365
law 21384
subst 21367 21360 21093 21383 21385
+ 1 21362
= 21363 21387
refl 21361
law 21389
subst 21388 52 1 7369 21390
subst 21364 21365 21296 21386 21391
spec 17919 21288 17920
subst 21359 21361 21296 21392 21393
refl 21356
law 21395
subst 21358 21350 21296 21394 21396
+ 1 21353
= 21354 21398
= 21352 1
* 51 21288
+ 15236 21401
* 51 21292
+ 15236 21403
= 21404 1
+ 51 21401
+ 51 21403
= 21407 236
= 21403 1
* 51 21287
+ 55 21410
* 51 21291
+ 743 21412
= 21413 1
+ 1 21410
+ 5 21412
= 21416 8
= 21412 1
* 51 21083
+ 55 21419
* 51 359
+ 743 21421
= 21422 1
+ 1 21419
+ 5 21421
= 21425 8
spec 56 21083 2703
refl 21424
law 21428
subst 21426 21419 21083 21427 21429
+ 1 21421
= 21422 21431
refl 21420
law 21433
subst 21432 55 1 11740 21434
subst 21423 21424 21287 21430 21435
spec 11192 1 11193
spec 11191 21083 21437
subst 21418 21420 21287 21436 21438
refl 21415
law 21440
subst 21417 21410 21287 21439 21441
+ 1 21412
= 21413 21443
refl 21411
law 21445
subst 21444 55 1 11740 21446
subst 21414 21415 21288 21442 21447
spec 11191 21287 21437
subst 21409 21411 21288 21448 21449
refl 21406
law 21451
subst 21408 21401 21288 21450 21452
+ 1 21403
= 21404 21454
refl 21402
law 21456
subst 21455 15236 51 15314 21457
subst 21405 21406 21289 21453 21458
spec 19899 21288 19900
subst 21400 21402 21289 21459 21460
refl 21351
law 21462
subst 21399 21349 21289 21461 21463
subst 21355 21356 21297 21397 21464
spec 9955 1 9956
spec 9954 21289 21466
subst 21295 21351 21297 21465 21467
subst 21295 21297 21098 21348 21468
* 236 21100
* 4222 21103
= 21471 9952
= 21103 1
* 236 236
* 4222 4222
= 21475 1
+ 236 21287
spec 9592 21287 20336
* 1 236
+ 19897 21479
* 51 4222
* 5 4222
+ 21481 21482
= 21483 1
+ 236 21479
+ 4222 21482
= 21486 9590
= 21482 1
+ 52 21083
+ 7366 359
+ 1 359
= 21490 21491
refl 21489
law 21493
subst 21492 52 1 7369 21494
spec 17919 1 17920
subst 21488 21489 21287 21495 21496
refl 21485
law 21498
subst 21487 21479 21287 21497 21499
+ 1 21482
= 21483 21501
= 21481 1
+ 15236 743
= 21504 1
+ 51 55
+ 51 743
= 21507 236
refl 21506
law 21509
subst 21508 55 1 11740 21510
+ 1 743
= 21504 21512
refl 19898
law 21514
subst 21513 15236 51 15314 21515
subst 21505 21506 236 21511 21516
spec 19899 1 19900
subst 21503 19898 236 21517 21518
refl 21480
law 21520
subst 21502 19897 236 21519 21521
subst 21484 21485 21477 21500 21522
spec 9954 236 21466
subst 21476 21480 21477 21523 21524
subst 21476 21477 21289 21478 21525
* 236 198
* 4222 6
= 21528 9952
refl 21527
law 21530
subst 21529 198 236 20355 21531
* 1 6
= 21103 21533
refl 21100
law 21535
subst 21534 198 236 20355 21536
subst 21473 21527 21474 21532 21537
subst 21473 21474 21289 21526 21538
refl 21470
law 21540
subst 21472 21100 21289 21539 21541
* 1 21103
= 21104 21543
refl 21101
law 21545
subst 21544 198 236 20355 21546
subst 21286 21470 21290 21542 21547
subst 21286 21290 21098 21469 21548
refl 21102
law 21550
subst 21285 21101 21098 21549 21551
subst 21107 21267 21108 21284 21552
subst 21107 21108 21099 21266 21553
subst 21106 21102 21099 21554 21551
+ 51 236
+ 51 21287
* 21556 21557
+ 51 4222
+ 51 21291
* 21559 21560
= 21561 1
+ 1 21296
+ 51 21563
+ 21557 21564
+ 5 21298
+ 51 21566
+ 21560 21567
= 21568 1
+ 21287 21564
+ 51 21570
+ 21291 21567
+ 51 21572
= 21573 236
= 21572 1
+ 21083 21564
+ 1 21576
+ 359 21567
+ 5 21578
= 21579 8
= 21578 1
+ 21083 21563
+ 51 21582
+ 359 21566
+ 51 21584
= 21585 236
= 21584 1
spec 21320 21296 21321
subst 21587 21314 21096 21325 21588
refl 21583
law 21590
subst 21586 21582 21096 21589 21591
spec 21156 21563 21163
subst 21581 21583 21124 21592 21593
refl 21577
law 21595
subst 21580 21576 21124 21594 21596
spec 21327 21564 21328
subst 21575 21577 21125 21597 21598
subst 21575 21125 21098 21126 21599
refl 21571
law 21601
subst 21574 21570 21098 21600 21602
+ 21560 1
+ 51 21326
= 21604 21605
spec 9593 21287 9594
spec 21606 21564 21607
subst 21569 21571 21099 21603 21608
* 51 21557
* 236 21557
+ 21610 21611
* 51 21560
* 4222 21560
+ 21613 21614
= 21615 1
+ 21557 21611
+ 21560 21614
= 21618 21604
= 21614 1
+ 1 21092
+ 21557 21621
+ 5 21109
+ 21560 21623
= 21624 1
+ 21287 21621
+ 51 21626
+ 21291 21623
+ 51 21628
= 21629 236
= 21628 1
+ 21083 21621
+ 1 21632
+ 359 21623
+ 5 21634
= 21635 8
spec 21320 21092 21321
refl 21633
law 21638
subst 21636 21632 21296 21637 21639
spec 21327 21621 21328
subst 21631 21633 21563 21640 21641
refl 21627
law 21643
subst 21630 21626 21563 21642 21644
spec 21606 21621 21607
subst 21625 21627 21564 21645 21646
* 1 21557
+ 21610 21648
* 5 21560
+ 21613 21650
= 21651 1
+ 21557 21648
+ 21560 21650
= 21654 21604
= 21650 1
+ 52 21369
+ 7366 21371
= 21658 1
+ 1 21369
+ 5 21371
= 21661 8
refl 21660
law 21663
subst 21662 21369 21092 21378 21664
+ 1 21371
= 21658 21666
refl 21657
law 21668
subst 21667 52 1 7369 21669
subst 21659 21660 21621 21665 21670
spec 17919 21287 17920
subst 21656 21657 21621 21671 21672
refl 21653
law 21674
subst 21655 21648 21621 21673 21675
+ 1 21650
= 21651 21677
= 21613 1
+ 15236 21410
+ 15236 21412
= 21681 1
+ 51 21410
+ 51 21412
= 21684 236
refl 21683
law 21686
subst 21685 21410 21287 21439 21687
= 21681 21443
refl 21680
law 21690
subst 21689 15236 51 15314 21691
subst 21682 21683 21557 21688 21692
spec 19899 21287 19900
subst 21679 21680 21557 21693 21694
refl 21649
law 21696
subst 21678 21610 21557 21695 21697
subst 21652 21653 21622 21676 21698
spec 9954 21557 21466
subst 21620 21649 21622 21699 21700
subst 21620 21622 21564 21647 21701
refl 21617
law 21703
subst 21619 21611 21564 21702 21704
+ 1 21614
= 21615 21706
refl 21612
law 21708
subst 21707 21610 21557 21695 21709
subst 21616 21617 21565 21705 21710
* 21559 1
+ 55 9952
= 21712 21713
spec 9955 236 9956
spec 21714 21557 21715
subst 21562 21612 21565 21711 21716
subst 21562 21565 21099 21609 21717
* 198 1
s 21719
* 21556 21720
* 21559 21089
= 21722 21712
= 21089 1
+ 21287 51
+ 21291 51
= 21726 1
+ 51 21083
+ 1 21728
spec 19246 21083 19248
+ 21083 51
+ 1 21731
+ 359 51
+ 5 21733
= 21734 8
= 21154 21491
spec 15 21083 2703
spec 21736 51 21737
refl 21732
law 21739
subst 21735 21731 21728 21738 21740
spec 21327 51 21328
subst 21727 21732 21729 21741 21742
subst 21727 21729 21557 21730 21743
s 21287
= 1 21726
+ 21287 0
s 21747
+ 21291 0
s 21749
= 21750 198
add0 21287
law 21752
refl 21748
law 21754
subst 21751 21747 21287 21753 21755
addS 21287 0
law 21757
subst 21727 21748 21745 21756 21758
refl 21725
law 21760
subst 21746 21725 21745 21759 21761
= 21089 198
= 21088 1
* 236 1
* 4222 5
= 21766 1
+ 55 21083
+ 743 359
= 21769 21491
refl 21768
law 21771
subst 21770 55 1 11740 21772
spec 9954 1 21466
subst 21767 21768 21287 21773 21774
= 21088 64
refl 21719
law 21777
subst 21776 198 236 20355 21778
subst 21764 21765 21287 21775 21779
refl 21720
law 21781
subst 21763 21719 21287 21780 21782
subst 21724 21745 21725 21762 21783
subst 21724 21725 21557 21744 21784
refl 21721
law 21786
subst 21723 21720 21557 21785 21787
* 1 21089
= 21090 21789
s 198
= 14685 1
+ 236 51
+ 4222 51
= 21794 1
+ 51 15340
+ 51 20312
= 21797 236
refl 21796
law 21799
subst 21798 15340 236 20341 21800
spec 9592 51 20336
subst 21795 21796 21556 21801 21802
s 236
= 1 21794
+ 236 0
s 21806
+ 4222 0
s 21808
= 21809 198
add0 236
law 21811
refl 21807
law 21813
subst 21810 21806 236 21812 21814
addS 236 0
law 21816
subst 21795 21807 21804 21815 21817
refl 21793
law 21819
subst 21805 21793 21804 21818 21820
= 14685 198
refl 21791
law 21823
subst 21822 198 236 20355 21824
subst 21792 21804 21793 21821 21825
subst 21792 21793 21556 21803 21826
* 21791 21720
refl 21828
law 21829
subst 21790 21791 21556 21827 21830
subst 21091 21721 21558 21788 21831
subst 21091 21558 21099 21718 21832
subst 21091 21099 21102 21555 21833
subst 21086 198 5 21087 21834
mp 21079 21080 21835
intro 21836
mp 21076 2703 21837
intro 21838
gen 21839
mp 201 21070 21840
intro 21841
dne 21842
intro 21843
gen 21844
mp 367 21068 21845
intro 21846
spec 7422 1 7423
mp 249 21848 2703
mp 2955 21849 5229
intro 21850
mp 197 5241 21851
intro 21852
gen 21853
mp 358 21847 21854
intro 21855
imp 336 89
all 21857
= 16523 17
imp 21859 89
all 21860
imp 21861 89
imp 21862 89
imp 636 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
* 198 5
spec 320 21869 2703
spec 21868 17 21870
imp 644 89
all 21872
imp 21873 89
spec 21872 1 2703
imp 16530 644
* 401 1
+ 21877 5
= 21878 532
imp 21879 89
all 21880
imp 21881 89
imp 21882 89
imp 14178 21883
imp 21884 89
imp 21885 14187
all 21886
= 329 539
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
imp 327 21892
imp 21893 89
= 539 338
imp 21895 89
all 21896
imp 21897 89
imp 21898 89
imp 327 21899
imp 21900 89
imp 21894 21901
all 21902
all 21903
spec 349 117 2703
spec 21904 17 21905
spec 21887 5 21906
spec 21876 1 21907
mp 336 21908 2703
mp 345 21875 21909
intro 21910
mp 21874 2703 21911
intro 21912
gen 21913
mp 21858 21871 21914
intro 21915
dne 21916
gen 21917
gen 21918
gen 21919
mp 356 21856 21920
intro 21921
mp 335 2703 16669
intro 21923
dne 21924
mp 327 2703 21925
mp 333 2703 2703
intro 21927
intro 21928
mp 335 2703 21929
intro 21930
dne 21931
spec 484 1 2703
= 1 16682
subst 21934 329 132 2703 16690
subst 3587 329 338 16691 21935
mp 339 21933 21936
intro 21937
mp 486 2703 21938
intro 21939
gen 21940
mp 332 21932 21941
intro 21942
dne 21943
mp 342 21926 21944
intro 21945
intro 21946
gen 21947
gen 21948
gen 21949
gen 21950
mp 350 21922 21951
intro 21952
= 309 173
imp 21954 89
all 21955
imp 21956 89
imp 21957 89
imp 307 21958
imp 21959 89
imp 21960 89
all 21961
imp 21962 89
imp 319 21963
all 21964
= 7 173
imp 21966 89
all 21967
imp 21968 89
+ 1408 5
= 21970 0
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
imp 21969 21975
imp 21976 89
imp 21977 89
all 21978
imp 21979 89
ind 319
+ 58 0
= 21982 0
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
imp 240 21987
imp 21988 89
spec 21978 0 2703
mp 240 2703 20281
* 198 0
+ 21992 0
= 21993 0
spec 21984 0 2703
* 6 0
+ 21996 0
= 21997 1
mul0 198
law 21999
add0 21992
law 22001
subst 21998 21992 0 22000 22002
mp 21994 21995 22003
intro 22004
mp 21986 21991 22005
intro 22006
mp 21989 21990 22007
intro 22008
mp 21980 21981 22009
+ 591 5
= 22011 303
imp 22012 89
all 22013
imp 22014 89
imp 22015 89
imp 6967 22016
imp 22017 89
imp 22018 89
all 22019
imp 22020 89
mp 313 2703 2703
intro 22022
intro 22023
mp 315 2703 22024
intro 22025
dne 22026
+ 8710 5
= 22028 581
imp 22029 89
all 22030
imp 22031 89
imp 22032 89
imp 19487 22033
imp 22034 89
imp 22035 89
all 22036
imp 22037 89
= 6 303
imp 22039 89
= 6018 581
imp 22041 89
all 22042
imp 22043 89
+ 591 173
= 22045 303
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
imp 22044 22050
imp 22051 89
spec 22036 6 2703
imp 20311 89
imp 22054 6088
imp 13231 22055
spec 215 6 2703
spec 22056 303 22057
mp 15886 22058 2703
mp 22040 22059 2703
mp 22044 2703 22060
+ 308 6
= 22062 173
spec 22047 1 2703
+ 588 173
= 22065 1
s 309
s 16712
= 22068 198
refl 22067
law 22070
subst 22069 309 17 2703 22071
addS 308 5
law 22073
subst 22066 22067 173 22072 22074
mp 22063 22064 22075
intro 22076
mp 22049 22061 22077
intro 22078
mp 22052 22053 22079
intro 22080
mp 22038 2703 22081
intro 22082
+ 591 0
= 22084 303
imp 22085 89
all 22086
imp 22087 89
imp 22088 89
imp 8575 22089
imp 22090 89
spec 22036 0 2703
spec 240 117 2703
mp 8575 2703 22093
* 303 198
+ 22095 0
= 22096 173
spec 22086 198 2703
+ 17115 0
= 22099 1
+ 308 303
= 16960 1
+ 64 1
+ 64 173
= 22103 22104
= 1 581
= 1 173
refl 6
law 22108
subst 22107 6 303 2703 22109
refl 303
law 22111
subst 22106 303 6 22110 22112
+ 58 6
refl 22114
law 22115
subst 22105 6 303 22113 22116
subst 22102 22062 173 22075 22117
mulS 303 1
law 22119
add0 22095
law 22121
subst 22100 22095 22101 22120 22122
subst 22100 22101 173 22118 22123
mp 22097 22098 22124
intro 22125
mp 22088 22094 22126
intro 22127
mp 22091 22092 22128
intro 22129
mp 22038 2703 22130
intro 22131
mp 22040 22083 22132
intro 22133
dne 22134
mp 22038 2703 22135
intro 22136
gen 22137
mp 312 22027 22138
intro 22139
dne 22140
intro 22141
mp 315 2703 16851
intro 22143
dne 22144
mp 307 22142 22145
mp 22021 2703 22146
intro 22147
gen 22148
mp 318 2703 22149
intro 22150
dne 22151
intro 22152
gen 22153
mp 21965 22010 22154
gen 22155
mp 321 21953 22156
intro 22157
imp 6093 288
imp 249 22159
all 22160
imp 22161 292
imp 22162 89
imp 22163 89
imp 249 22164
imp 22165 89
imp 22166 89
all 22167
imp 22168 89
imp 300 22169
all 22170
imp 5167 288
imp 249 22172
all 22173
imp 22174 205
imp 22175 89
imp 22176 89
imp 249 22177
imp 22178 89
imp 22179 89
all 22180
imp 22181 89
ind 300
= 59 173
imp 22184 89
all 22185
imp 22186 89
imp 5167 22187
imp 249 22188
all 22189
imp 107 89
imp 22190 22191
imp 22192 89
imp 22193 89
imp 240 22194
imp 22195 89
spec 22180 198 2703
= 236 0
imp 22198 89
all 22199
imp 22200 89
spec 186 0 2703
imp 113 249
imp 245 22203
all 22204
spec 130 51 2703
spec 22205 1 22206
spec 22204 0 22207
mp 249 22208 2703
mp 5167 22209 2703
mp 22201 22202 22210
intro 22211
dne 22212
intro 22213
intro 22214
gen 22215
mp 22190 2703 22216
mp 107 22217 16505
intro 22218
mp 22193 21991 22219
intro 22220
mp 22196 22197 22221
intro 22222
mp 22182 22183 22223
= 8 581
imp 22225 89
all 22226
imp 22227 89
imp 22228 288
imp 249 22229
all 22230
imp 22231 2723
imp 22232 89
imp 22233 89
imp 249 22234
imp 22235 89
imp 22236 89
all 22237
imp 22238 89
* 5 173
= 236 22240
imp 22241 89
all 22242
imp 22243 89
* 17 303
= 59 22245
imp 22246 89
all 22247
imp 22248 89
imp 6093 22249
imp 249 22250
all 22251
= 118 22240
imp 22253 89
all 22254
imp 22255 89
imp 22256 89
imp 22252 22257
imp 22258 89
imp 22259 89
imp 22244 22260
imp 22261 89
spec 22237 21533 2703
= 236 173
imp 22264 89
all 22265
imp 22266 89
spec 256 1 2703
spec 255 6 22268
mp 249 22269 2703
spec 240 5 2703
mp 22267 22270 22271
mp 22244 2703 22272
imp 22107 89
= 70 117
imp 22275 89
all 22276
imp 22277 89
= 70 153
imp 22279 89
all 22280
imp 22281 89
imp 22278 22282
spec 269 1 2703
spec 268 5 22284
spec 22283 173 22285
imp 383 436
imp 249 22287
spec 22288 1 2703
mp 249 22289 2703
spec 271 17 19605
spec 214 173 17203
mp 6093 22292 2703
mp 22274 22293 2703
mp 307 22291 22294
mp 284 22290 22295
mp 288 22286 22296
mp 22249 2703 22297
intro 22298
= 64 22240
spec 22247 5 2703
= 11301 22245
subst 2714 1 173 2703 2718
* 1 303
= 308 22304
spec 66 173 2703
spec 22305 5 22306
subst 22302 173 1 22303 22307
mp 22300 22301 22308
intro 22309
mp 22249 2703 22310
intro 22311
mp 22274 22299 22312
intro 22313
dne 22314
intro 22315
intro 22316
gen 22317
mp 22252 2703 22318
= 8 22240
imp 22320 89
all 22321
imp 22322 89
spec 15693 1 15694
spec 17350 21533 22324
mp 126 22325 2703
spec 279 1 2703
spec 278 6 22327
mp 22267 22328 22271
mp 22323 22326 22329
mp 22256 22319 22330
intro 22331
mp 22259 22273 22332
intro 22333
mp 22262 22263 22334
intro 22335
intro 22336
mp 126 2703 2703
intro 22338
intro 22339
mp 293 2703 22340
intro 22341
dne 22342
mp 126 22337 22343
intro 22344
mp 291 2703 2703
intro 22346
intro 22347
mp 293 2703 22348
intro 22349
dne 22350
mp 291 22345 22351
intro 22352
mp 294 2703 2703
intro 22354
intro 22355
mp 296 2703 22356
intro 22357
dne 22358
mp 294 22353 22359
intro 22360
mp 296 2703 15851
intro 22362
dne 22363
mp 249 22361 22364
intro 22365
mp 297 22366 2703
mp 22239 2703 22367
intro 22368
gen 22369
mp 299 2703 22370
intro 22371
dne 22372
intro 22373
gen 22374
mp 22171 22224 22375
gen 22376
mp 302 22158 22377
intro 22378
+ 17859 1
= 22380 69
imp 22381 89
all 22382
imp 22383 89
= 25 17859
imp 22385 89
all 22386
imp 22387 89
= 118 18630
imp 22389 89
all 22390
imp 22391 89
+ 18630 1
= 22393 5
imp 22394 89
all 22395
imp 22396 89
imp 22397 126
imp 22392 22398
spec 17351 7366 17352
spec 22399 59 22400
= 5 7366
spec 17206 7366 17207
= 1 17859
refl 7366
law 22405
subst 22404 7366 5 17877 22406
mp 22402 22403 22407
mp 22388 22401 22408
= 22393 153
imp 22410 89
all 22411
imp 22412 89
imp 249 22413
imp 6730 22414
= 152 18641
imp 22416 89
all 22417
imp 22418 89
imp 113 22419
imp 6786 22420
all 22421
= 2150 117
imp 22423 89
all 22424
imp 22425 89
+ 7514 1
= 22427 153
imp 22428 89
all 22429
imp 22430 89
imp 113 22431
imp 22426 22432
all 22433
all 22434
spec 162 5 2703
spec 22435 5 22436
spec 22422 51 22437
spec 22415 1 22438
mp 7123 22439 15880
mp 249 22440 2703
mp 22384 22409 22441
intro 22442
gen 22443
gen 22444
mp 280 22379 22445
intro 22446
+ 20314 1
= 22448 20312
imp 22449 89
all 22450
imp 22451 89
= 10027 18
imp 22453 89
all 22454
imp 22455 89
imp 22456 4177
all 22457
spec 171 5 2703
spec 22458 1 22459
spec 169 51 22460
= 174 20312
imp 22462 89
all 22463
imp 22464 89
= 22448 173
imp 22466 89
all 22467
imp 22468 89
+ 18774 1
= 22470 303
imp 22471 89
all 22472
imp 22473 89
= 22470 5
imp 22475 89
all 22476
imp 22477 89
imp 13231 22478
imp 22474 22479
+ 18014 1
= 22481 17
imp 22482 89
all 22483
imp 22484 89
= 22481 5
imp 22486 89
all 22487
imp 22488 89
imp 113 22489
imp 22485 22490
all 22491
spec 130 20312 2703
spec 22492 6 22493
spec 22480 15340 22494
= 20312 6
imp 20316 22478
spec 115 20312 2703
spec 22497 6 22498
subst 22107 6 4222 20329 22109
subst 20316 4222 6 22500 20313
mp 22496 22499 22501
mp 22469 22495 22502
= 7 20312
imp 22504 89
all 22505
imp 22506 89
= 685 173
imp 22508 89
all 22509
imp 22510 89
imp 191 13231
imp 22511 22512
spec 13236 198 13237
spec 22513 15340 22514
mp 178 22515 2703
= 198 15340
imp 20339 191
spec 115 198 2703
spec 22518 15340 22519
subst 20342 15340 236 20341 20353
subst 20339 236 15340 22521 20355
mp 22517 22520 22522
mp 22507 22516 22523
mp 22465 22503 22524
mp 22452 22461 22525
intro 22526
gen 22527
gen 22528
mp 273 22447 22529
intro 22530
= 3674 368
imp 22532 89
all 22533
imp 22534 89
* 117 64
= 22536 69
spec 22533 64 2703
* 132 7509
= 22539 1
* 258 5
* 18641 17
= 22542 11301
refl 22541
law 22544
subst 22543 258 17 2703 22545
= 1 22542
spec 11023 1 11024
spec 18676 5 22548
subst 22547 22541 22536 22549 22545
subst 22540 22541 69 22546 22550
mp 22537 22538 22551
intro 22552
mp 22535 2703 22553
intro 22554
gen 22555
mp 261 2703 22556
intro 22557
dne 22558
intro 22559
gen 22560
gen 22561
gen 22562
mp 270 22531 22563
intro 22564
+ 15236 1
= 22566 69
imp 22567 89
all 22568
imp 22569 89
= 236 15236
imp 22571 89
all 22572
imp 22573 89
= 22566 5
imp 22575 89
all 22576
imp 22577 89
imp 22578 249
imp 22574 22579
spec 22205 15236 22206
spec 22580 59 22581
= 51 15236
= 51 1
imp 22584 249
spec 115 51 2703
spec 22585 15236 22586
= 1 15236
refl 15236
law 22589
subst 22588 15236 51 15314 22590
mp 22583 22587 22591
mp 22574 22582 22592
= 22566 153
imp 22594 89
all 22595
imp 22596 89
imp 249 22597
imp 513 22598
= 17408 18641
imp 22600 89
all 22601
imp 22602 89
imp 113 22603
imp 379 22604
all 22605
spec 17423 5 17424
spec 22606 51 22607
spec 22599 1 22608
mp 245 22609 2703
mp 249 22610 2703
mp 22570 22593 22611
intro 22612
intro 22613
gen 22614
gen 22615
mp 257 22565 22616
intro 22617
imp 102 240
spec 180 0 2703
spec 22619 1 22620
mp 102 22621 5195
gen 22622
mp 241 22618 22623
intro 22624
imp 122 89
= 226 225
* 117 198
= 225 22628
imp 22629 6134
imp 1775 22630
= 22628 226
imp 22632 4301
imp 4177 22633
all 22634
spec 231 5 2703
spec 22635 17 22636
spec 22631 1 22637
imp 2723 383
spec 211 17 2703
spec 22639 5 22640
mp 22626 22641 2703
mp 395 22638 22642
* 117 6
= 1 22644
refl 225
law 22646
subst 22645 225 226 2703 22647
mp 22627 22643 22648
subst 3221 5 17 22649 3567
mp 37 2703 22650
intro 22651
= 22628 225
imp 22653 6132
imp 137 22654
* 132 198
= 22656 226
= 132 5
imp 22657 22658
imp 3882 22659
all 22660
spec 231 17 2703
spec 22661 5 22662
spec 22655 1 22663
mp 122 22664 2703
mp 227 22665 2703
mp 37 2703 22666
intro 22667
mp 22626 22652 22668
intro 22669
dne 22670
intro 22671
gen 22672
gen 22673
gen 22674
mp 235 22625 22675
intro 22676
= 21533 0
= 132 133
= 1 7193
refl 7160
law 22681
subst 22680 7160 117 18781 22682
subst 22679 0 1 5229 22683
subst 7500 118 17 2703 22684
intro 22685
= 22103 0
= 11290 0
imp 22688 196
spec 223 64 2703
spec 22689 1 22690
+ 7509 5
= 22692 1
= 1 22240
mulS 1 5
law 22695
refl 21533
law 22697
subst 22694 21533 22103 22696 22698
subst 22693 21533 0 2703 22699
mp 22687 22691 22700
mp 196 22686 22701
intro 22702
+ 22644 21533
+ 22644 0
= 22704 22705
+ 1 22240
= 22707 4493
= 22240 0
imp 22708 22709
+ 1 22245
= 22711 13
= 22245 5
imp 22712 22713
all 22714
spec 46 21533 2703
spec 22715 0 22716
spec 22710 22644 22717
* 132 173
+ 22719 22240
= 22720 1
* 118 6
* 10026 173
= 22723 1
* 17 6
* 117 173
= 22726 1
+ 22719 0
= 1 22728
add0 22644
law 22730
refl 22705
law 22732
subst 22729 22705 22644 22731 22733
= 1 22719
refl 22644
law 22736
subst 22735 22644 22725 2703 22737
subst 22727 22644 22705 22734 22738
* 1 173
= 22723 22740
refl 22722
law 22742
subst 22741 118 17 2703 22743
subst 22724 22725 22705 22739 22744
+ 10525 117
+ 64 22746
+ 1 22747
= 1 22723
* 4299 4222
+ 5 132
* 22751 20296
= 22752 1
+ 1 64
+ 22754 22746
+ 20567 1
+ 5 11290
= 22756 22757
spec 22 64 17806
spec 22758 22746 22759
* 1 4222
* 117 4222
+ 22761 22762
* 5 20296
* 132 20296
+ 22764 22765
= 22766 1
+ 22754 22762
+ 20567 22765
= 22769 22756
= 22765 1
+ 117 10525
spec 18232 10525 18233
+ 18630 153
* 132 51
+ 22775 151
= 22776 1
+ 117 153
+ 132 151
= 22779 133
refl 22778
law 22781
subst 22780 153 10525 19151 22782
= 22776 20877
spec 53 117 2703
refl 22774
law 22786
subst 22784 18630 117 22785 22787
subst 22777 22778 22772 22783 22788
* 132 236
+ 22775 3674
= 22790 22791
spec 20645 51 20646
spec 22792 5 22793
subst 22771 22774 22772 22789 22794
subst 22771 22772 22746 22773 22795
refl 22768
law 22797
subst 22770 22762 22746 22796 22798
+ 1 22765
= 22766 22800
= 22764 1
+ 52 64
+ 7366 7509
+ 1 7509
= 22804 22805
refl 22803
law 22807
subst 22806 52 1 7369 22808
spec 17919 5 17920
subst 22802 22803 22754 22809 22810
refl 22763
law 22812
subst 22801 22761 22754 22811 22813
subst 22767 22768 22755 22799 22814
* 22751 1
+ 59 3674
= 22816 22817
spec 79 117 17930
spec 22818 4222 22819
subst 22753 22763 22755 22815 22820
subst 22753 22755 22748 22760 22821
* 4299 6
* 22751 173
= 22824 22816
refl 22823
law 22826
subst 22825 6 4222 20329 22827
spec 18232 1 18233
subst 22741 118 4299 22829 22743
subst 22724 22823 22750 22828 22830
subst 22724 22750 22748 22822 22831
subst 22749 22722 22748 22832 22743
+ 22746 22754
+ 10571 132
+ 22835 20567
= 22836 1
+ 64 117
+ 1 22838
+ 10525 22839
+ 7509 132
+ 5 22841
+ 10571 22842
= 22843 1
+ 10525 22838
+ 1 22845
+ 10571 22841
+ 5 22847
= 22848 8
+ 10571 11290
+ 7509 19757
= 22850 22851
spec 20769 64 20770
spec 22852 117 22853
refl 22846
law 22855
subst 22849 22845 22747 22854 22856
spec 20769 1 20770
spec 19759 22838 22858
subst 22844 22846 22748 22857 22859
+ 117 22754
+ 10525 22861
+ 132 20567
+ 10571 22863
= 22864 19757
= 22863 1
+ 117 64
+ 1 22867
+ 132 7509
+ 5 22869
= 22870 8
spec 18232 64 18233
refl 22868
law 22873
subst 22871 22867 22838 22872 22874
spec 18253 64 18254
subst 22866 22868 22839 22875 22876
refl 22862
law 22878
subst 22865 22861 22839 22877 22879
+ 22835 1
+ 10571 133
= 22881 22882
+ 10527 5
+ 22884 1
= 22885 20765
all 22886
spec 23 10525 2703
spec 22887 117 22888
spec 22883 22754 22889
subst 22837 22862 22840 22880 22890
subst 22837 22840 22748 22860 22891
+ 22746 21533
+ 22835 22240
= 22894 22881
= 22240 1
= 22240 59
subst 22897 6 4222 20329 22698
subst 22896 22761 22754 22811 22898
refl 22893
law 22900
subst 22895 21533 22754 22899 22901
= 22720 22707
= 22719 1
= 22719 3674
subst 22905 6 4222 20329 22737
subst 22904 22762 22746 22796 22906
refl 22704
law 22908
subst 22903 22644 22746 22907 22909
subst 22721 22893 22834 22902 22910
subst 22721 22834 22748 22892 22911
subst 22721 22748 22722 22833 22912
subst 22721 22722 22705 22745 22913
mp 22706 22718 22914
mp 22678 22703 22915
mp 6132 2703 22916
intro 22917
gen 22918
mp 121 2703 22919
intro 22920
dne 22921
intro 22922
intro 22923
gen 22924
gen 22925
gen 22926
mp 232 22677 22927
intro 22928
+ 5 198
= 22930 0
= 198 0
imp 22931 22932
imp 222 22933
all 22934
= 4493 0
imp 22936 737
ind 222
mp 22937 22938 4512
= 9 0
nz 8
law 22941
s 18
= 22943 1
+ 17 6
= 1 22945
addS 5 1
law 22947
refl 22930
law 22949
subst 22946 22930 9 22948 22950
subst 22944 22930 0 2703 22951
mp 22940 22942 22952
intro 22953
dne 22954
intro 22955
intro 22956
gen 22957
mp 22935 22939 22958
gen 22959
mp 224 22929 22960
intro 22961
spec 14666 1 14667
mp 113 22963 2703
mp 192 22964 2703
mp 191 15390 22965
mp 209 22966 2703
mp 7118 15360 22967
intro 22968
dne 22969
intro 22970
intro 22971
gen 22972
gen 22973
mp 220 22962 22974
intro 22975
spec 1768 1 2703
= 6234 1
= 1 138
refl 140
law 22980
subst 22979 140 17 2703 22981
subst 6155 17 140 22982 6157
= 6234 133
+ 51 4299
+ 117 198
+ 132 6
= 1 22987
= 22987 1
+ 117 236
+ 132 4222
= 22991 1
+ 51 118
+ 51 10026
= 22994 236
refl 22993
law 22996
subst 22995 118 4299 22829 22997
+ 132 236
+ 51 133
= 22999 23000
spec 18244 51 18245
spec 23001 1 23002
subst 22992 22993 22985 22998 23003
= 22987 133
refl 22986
law 23006
subst 23005 198 236 20355 23007
subst 22989 22990 22985 23004 23008
subst 22988 22986 22985 23009 23007
+ 18585 1
+ 17992 5
= 23012 1
+ 17992 1
= 23014 23000
spec 9593 117 9594
spec 23015 1 23016
subst 23013 22993 22985 22998 23017
= 6234 13
refl 685
law 23020
subst 23019 303 18585 18791 23021
subst 22978 23011 22985 23018 23022
subst 22978 22985 22986 23010 23023
subst 22984 198 5 21087 23024
subst 22978 140 17 22983 23025
mp 1733 22977 23026
intro 23027
mp 1770 2703 23028
intro 23029
gen 23030
mp 201 5242 23031
intro 23032
dne 23033
mp 1736 2703 23034
intro 23035
= 117 118
= 1 7160
refl 7152
law 23039
subst 23038 7152 17 20715 23040
subst 23037 0 1 5229 23041
subst 3930 25 5 2703 23042
mp 37 2703 23043
intro 23044
dne 23045
mp 1736 2703 23046
intro 23047
mp 197 23036 23048
intro 23049
dne 23050
mp 1736 2703 23051
intro 23052
gen 23053
mp 112 2703 23054
intro 23055
dne 23056
intro 23057
intro 23058
gen 23059
gen 23060
mp 216 22976 23061
intro 23062
imp 1319 6027
all 23064
imp 211 23065
all 23066
imp 102 89
imp 23068 5167
all 23069
ind 211
mp 102 2703 5195
intro 23072
dne 23073
intro 23074
gen 23075
mp 23070 23071 23076
spec 180 1 2703
spec 179 17 23078
spec 22639 1 2703
= 582 6
imp 23081 89
all 23082
imp 23083 89
imp 655 23084
spec 180 17 2703
spec 23085 1 23086
mp 126 23087 2703
subst 6140 198 5 21087 23088
mp 1736 2703 23089
intro 23090
mp 292 23080 23091
mp 284 23079 23092
subst 22228 198 5 21087 23093
mp 5055 2703 23094
intro 23095
gen 23096
mp 201 5242 23097
intro 23098
dne 23099
mp 6027 2703 23100
intro 23101
spec 102 6 2703
subst 6093 0 1 5229 23103
mp 6027 2703 23104
intro 23105
mp 197 23102 23106
intro 23107
dne 23108
intro 23109
gen 23110
intro 23111
gen 23112
mp 23067 23077 23113
mp 212 23063 23114
intro 23115
imp 22932 89
= 6 198
imp 23118 89
all 23119
imp 23120 89
imp 23117 23121
imp 203 23122
all 23123
imp 737 89
= 0 198
imp 23126 89
all 23127
imp 23128 89
imp 23125 23129
ind 203
mp 737 2703 2964
intro 23132
dne 23133
intro 23134
mp 23130 23131 23135
= 198 198
spec 23119 1 2703
refl 198
law 23139
mp 23137 23138 23140
intro 23141
intro 23142
intro 23143
gen 23144
mp 23124 23136 23145
mp 204 23116 23146
intro 23147
spec 115 1 2703
spec 114 5 23149
subst 3221 5 1 2703 3567
mp 2714 23150 23151
mp 209 15391 23152
mp 7118 15360 23153
intro 23154
intro 23155
gen 23156
gen 23157
mp 195 23148 23158
intro 23159
nz 1
law 23161
= 22930 4501
+ 1 6
= 23164 4493
= 6 0
imp 23165 23166
+ 1 173
= 23168 13
= 173 5
imp 23169 23170
all 23171
spec 46 198 2703
spec 23172 0 23173
spec 23167 5 23174
= 22945 1
= 1 7152
refl 4501
law 23178
subst 23177 4501 5 7361 23179
subst 20295 5 4501 23180 2703
+ 17 4222
= 23182 1
+ 17 236
= 23184 20305
spec 18087 51 18088
spec 23185 1 23186
subst 23183 9591 20292 20303 23187
= 22945 25
subst 23189 198 236 20355 22950
subst 23176 19245 20292 23188 23190
subst 23176 20292 7 20334 23191
subst 23176 7 4501 23181 23192
mp 23163 23175 23193
mp 22932 23162 23194
mp 89 2703 23195
intro 23196
gen 23197
mp 184 2703 23198
intro 23199
dne 23200
intro 23201
gen 23202
mp 187 23160 23203
intro 23204
spec 22509 1 2703
+ 303 5
= 23207 198
subst 4308 25 5 2703 4326
subst 3221 5 25 23209 3567
= 23207 1
+ 51 42
s 25
s 140
= 1 23214
= 23214 1
+ 42 51
+ 5 117
+ 23218 51
= 23219 1
+ 1 20296
spec 19246 17 19248
+ 1 20314
+ 5 18774
= 23224 8
refl 23223
law 23226
subst 23225 20314 20296 20710 23227
+ 23218 1
= 23229 18085
spec 22 17 17806
spec 23230 51 23231
subst 23220 23223 23221 23228 23232
subst 23220 23221 23212 23222 23233
s 42
= 1 23219
+ 42 0
s 23237
+ 23218 0
s 23239
= 23240 198
add0 42
law 23242
refl 23238
law 23244
subst 23241 23237 42 23243 23245
addS 42 0
law 23247
subst 23220 23238 23235 23246 23248
refl 23217
law 23250
subst 23236 23217 23235 23249 23251
= 23214 198
spec 15700 1 15701
refl 23213
law 23255
subst 23253 25 42 23254 23256
subst 23216 23235 23217 23252 23257
subst 23216 23217 23212 23234 23258
subst 23215 23213 23212 23259 23256
+ 18585 5
= 23261 1
+ 51 140
= 23263 236
refl 20305
law 23265
subst 23264 25 42 23254 23266
= 23011 22993
spec 9593 17 9594
spec 23268 1 23269
subst 23262 20305 23212 23267 23270
= 23207 13
refl 174
law 23273
subst 23272 173 20296 20725 23274
subst 23211 20304 23212 23271 23275
subst 23211 23212 23213 23260 23276
subst 23208 25 5 23210 23277
mp 175 23206 23278
intro 23279
mp 22511 2703 23280
intro 23281
gen 23282
mp 112 2703 23283
intro 23284
dne 23285
intro 23286
gen 23287
gen 23288
mp 181 23205 23289
intro 23290
spec 135 1 2703
+ 118 5
= 23293 18
= 10027 118
= 10026 117
imp 23295 23296
= 15408 8
= 15407 5
imp 23298 23299
all 23300
spec 40 118 2703
spec 23301 17 23302
spec 23297 5 23303
+ 10026 17
= 23305 1
+ 1 23218
+ 138 5
= 1 23308
= 23308 1
+ 17 132
+ 23311 5
= 23312 1
+ 5 4299
spec 32 117 18103
+ 17 10026
= 23316 25
refl 18085
law 23318
subst 23317 118 4299 22829 23319
+ 23311 1
+ 17 133
= 23321 23322
spec 17765 117 17766
spec 23323 1 23324
subst 23313 18085 23314 23320 23325
subst 23313 23314 23307 23315 23326
= 23308 13
spec 18232 5 18233
refl 164
law 23330
subst 23328 140 23218 23329 23331
subst 23310 23229 23307 23327 23332
subst 23309 164 23307 23333 23331
+ 4299 5
+ 22751 17
= 23336 1
+ 1 140
+ 5 138
= 23339 8
refl 23338
law 23341
subst 23340 140 23218 23329 23342
+ 22751 1
= 23344 18252
spec 22 117 17806
spec 23345 5 23346
subst 23337 23338 23307 23343 23347
= 23305 42
refl 23293
law 23350
subst 23349 118 4299 22829 23351
subst 23306 23335 23307 23348 23352
subst 23306 23307 164 23334 23353
subst 23306 164 18 2703 23354
mp 23294 23304 23355
mp 119 23292 23356
intro 23357
mp 137 2703 23358
intro 23359
gen 23360
mp 167 2703 23361
intro 23362
dne 23363
intro 23364
gen 23365
gen 23366
gen 23367
mp 172 23291 23368
intro 23369
+ 11027 1
= 23371 151
imp 23372 89
all 23373
imp 23374 89
+ 11029 1
= 23376 11027
imp 23377 89
all 23378
imp 23379 89
+ 10525 3674
+ 11027 23381
= 23382 151
spec 23378 23381 2703
+ 10571 64
+ 11029 23385
= 23386 7543
= 1 3198
refl 495
law 23389
subst 23388 495 132 2703 23390
subst 12561 132 495 23391 12697
* 3198 5
+ 10571 23393
+ 11029 23394
* 3198 1
= 23395 23396
= 1 10026
refl 118
law 23399
subst 23398 118 17 2703 23400
subst 6155 17 118 23401 6157
= 23395 1
+ 10525 10527
+ 11066 23404
+ 64 23405
* 495 118
* 3198 10026
= 1 23408
= 23408 1
+ 5 384
* 23411 4299
+ 17 532
* 23413 22751
= 23414 1
+ 64 10525
+ 11066 10527
+ 23416 23417
+ 7509 10571
+ 8400 10544
+ 23419 23420
= 23421 1
+ 10525 23417
+ 64 23423
+ 10571 23420
+ 7509 23425
= 23426 11290
+ 10571 17737
+ 8400 19757
= 23428 23429
spec 20769 11066 20770
spec 23430 10527 23431
refl 23424
law 23433
subst 23427 23423 23405 23432 23434
+ 23419 1
= 23436 22851
spec 12203 10525 12204
spec 23437 23417 23438
subst 23422 23424 23406 23435 23439
* 5 4299
* 384 4299
+ 23441 23442
* 17 22751
* 532 22751
+ 23444 23445
= 23446 1
+ 23416 23442
+ 23419 23445
= 23449 23436
= 23445 1
+ 11074 11027
+ 8408 11029
= 23453 1
+ 11066 11027
+ 8400 11029
= 23456 17737
refl 23455
law 23458
subst 23457 11027 10527 11032 23459
+ 1 11029
= 23453 23461
refl 23452
law 23463
subst 23462 11074 11066 11079 23464
subst 23454 23455 23417 23460 23465
* 532 8
+ 8408 7492
= 23467 23468
spec 11154 1 11155
spec 23469 117 23470
subst 23451 23452 23417 23466 23471
refl 23448
law 23473
subst 23450 23442 23417 23472 23474
+ 1 23445
= 23446 23476
= 23444 1
+ 59 10525
+ 69 10571
= 23480 20589
refl 23479
law 23482
subst 23481 59 64 11304 23483
spec 72 117 11724
subst 23478 23479 23416 23484 23485
refl 23443
law 23487
subst 23477 23441 23416 23486 23488
subst 23447 23448 23418 23475 23489
* 23413 1
+ 70 7492
= 23491 23492
spec 11338 384 11339
spec 23493 4299 23494
subst 23415 23443 23418 23490 23495
subst 23415 23418 23406 23440 23496
* 23411 118
* 23413 10026
= 23499 23491
refl 23498
law 23501
subst 23500 118 4299 22829 23502
* 1 10026
= 23408 23504
spec 9694 5 9695
refl 23407
law 23507
subst 23505 495 23411 23506 23508
subst 23410 23498 23412 23503 23509
subst 23410 23412 23406 23497 23510
subst 23409 23407 23406 23511 23508
+ 11066 10525
+ 64 23513
+ 10527 23514
+ 8400 10571
+ 7509 23516
+ 10544 23517
= 23518 1
+ 10527 23513
+ 64 23520
+ 10544 23516
+ 7509 23522
= 23523 11290
= 23522 1
+ 10527 10525
+ 11066 23526
+ 10544 10571
+ 8400 23528
= 23529 17737
+ 10544 1
+ 1 10544
= 23531 23532
spec 15 10527 2703
spec 23533 10525 23534
refl 23527
law 23536
subst 23530 23526 23404 23535 23537
+ 10544 17737
+ 8400 23531
= 23539 23540
+ 10565 8
+ 10565 1
+ 5 23543
= 23542 23544
all 23545
spec 34 10527 2703
spec 23546 11066 23547
spec 23541 10525 23548
subst 23525 23527 23405 23538 23549
refl 23521
law 23551
subst 23524 23520 23405 23550 23552
+ 10544 11290
+ 7509 23531
= 23554 23555
spec 23546 64 23547
spec 23556 23513 23557
subst 23519 23521 23406 23553 23558
* 495 1
+ 10525 23560
+ 10527 23561
+ 10544 23394
= 23563 23531
= 23394 1
+ 64 11066
+ 10525 23566
+ 7509 8400
+ 10571 23568
= 23569 1
+ 10525 11066
+ 64 23571
+ 10571 8400
+ 7509 23573
= 23574 11290
spec 20590 11066 20591
refl 23572
law 23577
subst 23575 23571 23513 23576 23578
spec 22852 11066 22853
subst 23570 23572 23514 23579 23580
= 23394 19757
= 23393 1
* 23411 1
* 23413 5
= 23585 1
+ 59 11074
+ 69 8408
= 23588 1
+ 64 11074
+ 7509 8408
= 23591 11290
refl 23590
law 23593
subst 23592 11074 11066 11079 23594
= 23588 11738
refl 23587
law 23597
subst 23596 59 64 11304 23598
subst 23589 23590 23566 23595 23599
spec 23493 1 23494
subst 23586 23587 23566 23600 23601
= 23393 64
refl 23560
law 23604
subst 23603 495 23411 23506 23605
subst 23583 23584 23566 23602 23606
refl 23561
law 23608
subst 23582 23560 23566 23607 23609
subst 23565 23567 23514 23581 23610
refl 23562
law 23612
subst 23564 23561 23514 23611 23613
+ 1 23394
= 23395 23615
+ 11027 23561
refl 23617
law 23618
subst 23616 11027 10527 11032 23619
subst 23403 23562 23515 23614 23620
subst 23403 23515 23406 23559 23621
subst 23403 23406 23407 23512 23622
subst 23397 118 17 23402 23623
subst 23387 495 132 23392 23624
mp 23383 23384 23625
intro 23626
mp 23380 2703 23627
intro 23628
gen 23629
mp 121 2703 23630
intro 23631
dne 23632
mp 23375 2703 23633
intro 23634
gen 23635
mp 136 2703 23636
intro 23637
dne 23638
intro 23639
intro 23640
gen 23641
gen 23642
gen 23643
gen 23644
mp 163 23370 23645
intro 23646
+ 1038 1
= 23648 138
imp 23649 89
all 23650
imp 23651 89
+ 5658 1
= 23653 1038
imp 23654 89
all 23655
imp 23656 89
+ 1038 8
= 23658 138
spec 23655 8 2703
+ 5658 18
= 23661 4299
+ 3198 1
= 23661 23663
= 23661 1
+ 117 384
+ 5 23666
+ 1 23667
+ 495 118
+ 3198 10026
= 1 23670
= 23670 1
+ 23411 4299
+ 23413 22751
= 23674 1
+ 1 23666
+ 5 23676
spec 32 23666 18103
+ 384 4299
+ 5 23679
+ 532 22751
+ 17 23681
= 23682 25
= 23681 1
+ 1 1038
+ 5 5658
= 23686 8
spec 9694 117 9695
refl 23685
law 23689
subst 23687 1038 23666 23688 23690
+ 532 8
+ 5 1109
= 23692 23693
spec 9556 1 9557
spec 23694 117 23695
subst 23684 23685 23676 23691 23696
refl 23680
law 23698
subst 23683 23679 23676 23697 23699
+ 23413 1
+ 17 1109
= 23701 23702
spec 17765 384 17766
spec 23703 4299 23704
subst 23675 23680 23677 23700 23705
subst 23675 23677 23668 23678 23706
+ 23411 118
+ 23413 10026
= 23709 23701
refl 23708
law 23711
subst 23710 118 4299 22829 23712
+ 1 10026
= 23670 23714
refl 23669
law 23716
subst 23715 495 23411 23506 23717
subst 23672 23708 23673 23713 23718
subst 23672 23673 23668 23707 23719
subst 23671 23669 23668 23720 23717
+ 23666 13
+ 132 532
+ 23723 17815
= 23724 1
+ 1 23411
+ 117 23726
+ 5 23413
+ 132 23728
= 23729 1
+ 117 23411
+ 1 23731
+ 132 23413
+ 5 23733
= 23734 8
+ 132 25
= 23736 23322
spec 18244 5 18245
spec 23737 384 23738
refl 23732
law 23740
subst 23735 23731 23667 23739 23741
spec 18253 23411 18254
subst 23730 23732 23668 23742 23743
+ 384 13
+ 117 23745
+ 532 17815
+ 132 23747
= 23748 133
= 23747 1
+ 1 495
+ 5 3198
= 23752 8
refl 23751
law 23754
subst 23753 495 23411 23506 23755
spec 23694 5 23695
subst 23750 23751 23726 23756 23757
refl 23746
law 23759
subst 23749 23745 23726 23758 23760
+ 23723 1
+ 132 1109
= 23762 23763
+ 495 1
= 23765 18241
all 23766
spec 23 117 2703
spec 23767 384 23768
spec 23764 13 23769
subst 23725 23746 23727 23761 23770
subst 23725 23727 23668 23744 23771
+ 23666 8
+ 23723 18
= 23774 23762
refl 23773
law 23776
subst 23775 8 13 18045 23777
+ 1 18
= 23661 23779
refl 23658
law 23781
subst 23780 1038 23666 23688 23782
subst 23665 23773 23722 23778 23783
subst 23665 23722 23668 23772 23784
subst 23665 23668 23669 23721 23785
subst 23664 118 17 23402 23786
subst 23662 495 132 23392 23787
mp 23659 23660 23788
intro 23789
mp 23657 2703 23790
intro 23791
gen 23792
mp 121 2703 23793
intro 23794
dne 23795
mp 23652 2703 23796
intro 23797
gen 23798
mp 136 2703 23799
intro 23800
dne 23801
intro 23802
intro 23803
gen 23804
gen 23805
gen 23806
gen 23807
mp 150 23647 23808
intro 23809
= 10028 17
spec 22424 8 2703
+ 384 18
= 23813 1
= 23813 13
= 1 15407
subst 23816 10026 117 2703 15528
subst 5551 117 10026 23817 5553
+ 1 22751
+ 15407 5
= 1 23820
= 23820 1
+ 15697 5
= 23823 1
+ 5 12674
spec 32 132 18103
+ 17 495
= 23827 25
spec 12183 1 12184
refl 18252
law 23830
subst 23828 133 12674 23829 23831
+ 15697 1
+ 17 2150
= 23833 23834
spec 17765 132 17766
spec 23835 1 23836
subst 23824 18252 23825 23832 23837
subst 23824 23825 23819 23826 23838
= 23820 13
spec 12183 5 12184
refl 10027
law 23842
subst 23840 10026 22751 23841 23843
subst 23822 23344 23819 23839 23844
subst 23821 10027 23819 23845 23843
+ 132 13
+ 384 17815
= 23848 1
+ 5 15407
= 23850 8
refl 23714
law 23852
subst 23851 10026 22751 23841 23853
all 23694
spec 34 132 2703
spec 23855 1 23856
spec 18243 5 23857
subst 23849 23714 23819 23854 23858
= 23813 2150
refl 10028
law 23861
subst 23860 8 13 18045 23862
subst 23814 23847 23819 23859 23863
subst 23814 23819 10027 23846 23864
subst 23815 10026 117 23818 23865
subst 23814 118 17 23402 23866
mp 23811 23812 23867
intro 23868
mp 22426 2703 23869
intro 23870
gen 23871
mp 121 2703 23872
intro 23873
dne 23874
mp 4177 2703 23875
intro 23876
gen 23877
mp 121 2703 23878
intro 23879
dne 23880
intro 23881
intro 23882
gen 23883
gen 23884
gen 23885
mp 131 23810 23886
intro 23887
spec 111 0 2703
= 7152 1
subst 23890 5 1 2703 7361
mp 4502 23889 23891
intro 23892
intro 23893
gen 23894
gen 23895
mp 116 23888 23896
intro 23897
= 15340 198
spec 105 51 2703
= 1 6
subst 23901 198 236 20355 23140
subst 20343 236 198 23902 20341
mp 23899 23900 23903
intro 23904
gen 23905
mp 108 23898 23906
intro 23907
spec 100 1 2703
spec 3 1 2703
mp 3 23909 23910
intro 23911
gen 23912
mp 103 23908 23913
intro 23914
= 4493 1
spec 95 0 2703
mp 23916 23917 4508
intro 23918
gen 23919
mp 98 23915 23920
intro 23921
* 1 0
= 23923 0
spec 90 0 2703
mul0 1
law 23926
mp 23924 23925 23927
intro 23928
gen 23929
mp 93 23922 23930
intro 23931
* 69 198
* 17 226
= 23933 23934
imp 84 23935
all 23936
* 5 23923
= 886 23938
ind 84
* 69 0
= 23941 1
* 5 0
* 17 0
= 23944 70
= 1 23943
refl 23923
law 23947
subst 23946 23923 0 23927 23948
refl 23943
law 23950
subst 23945 0 23923 23949 23951
= 1 23944
mul0 5
law 23954
subst 23953 23943 0 23955 23951
subst 2955 23943 23938 23952 23956
mul0 59
law 23958
subst 23942 0 23938 23957 23959
mp 23939 23940 23960
* 368 6
= 23962 1
+ 82 69
* 368 5
+ 23965 368
= 23966 1
+ 83 69
+ 21010 368
= 23969 1
+ 59 5
* 17 23971
+ 69 17
* 117 23973
= 23974 258
= 1 22725
mulS 5 1
law 23977
refl 226
law 23979
subst 23976 226 23971 23978 23980
refl 23972
law 23982
subst 23975 23971 226 23981 23983
= 1 23974
+ 69 1
* 117 23986
+ 21010 258
= 23987 23988
spec 18644 59 18645
spec 23989 5 23990
subst 23985 23972 23968 23991 23983
subst 23970 23972 23934 23984 23992
= 23966 20101
refl 23964
law 23995
subst 23994 82 83 2703 23996
subst 23967 23968 23934 23993 23997
mulS 69 1
law 23999
subst 23963 23964 23934 23998 24000
intro 24001
gen 24002
mp 23937 23961 24003
gen 24004
gen 24005
mp 87 23932 24006
intro 24007
* 2265 5
= 24009 1
* 1 18
* 5 2265
= 24012 1
+ 11301 64
+ 10525 7509
= 24015 1
+ 70 64
+ 153 7509
+ 153 1
= 24018 24019
spec 66 1 2703
spec 65 5 24021
refl 24017
law 24023
subst 24020 64 59 24022 24024
= 24015 22805
spec 65 17 24021
refl 24014
law 24028
subst 24026 11301 70 24027 24029
subst 24016 24017 77 24025 24030
* 5 118
+ 10525 59
= 24032 24033
spec 73 17 17905
spec 24034 5 24035
subst 24013 24014 77 24031 24036
* 2265 1
* 1 2265
= 24038 24039
spec 66 18 2703
spec 24040 1 24041
subst 24010 24011 77 24037 24042
gen 24043
gen 24044
gen 24045
mp 81 24008 24046
intro 24047
* 17 22930
+ 69 225
= 24049 24050
imp 72 24051
all 24052
* 5 4493
+ 59 23943
= 24054 24055
ind 72
* 17 4501
= 24058 1
= 69 1
+ 59 0
+ 69 0
= 24062 23986
refl 24061
law 24064
subst 24063 0 23943 23956 24065
= 1 24062
add0 59
law 24068
subst 24067 24061 59 24069 24065
subst 24060 24061 24055 24066 24070
= 24058 70
refl 24054
law 24073
subst 24072 4493 1 4508 24074
subst 24059 59 24055 24071 24075
mp 24056 24057 24076
* 117 22945
= 24078 1
* 17 9
* 117 22943
= 24081 1
+ 68 17
* 117 18
+ 24084 117
= 24085 1
+ 71 17
+ 368 153
+ 24088 117
= 24089 1
+ 70 17
+ 69 24091
+ 153 117
+ 368 24093
+ 368 1
= 24094 24095
mulS 17 1
law 24097
subst 22645 225 24091 24098 22647
refl 24092
law 24100
subst 24096 24091 225 24099 24101
+ 24088 1
+ 368 24019
= 24103 24104
+ 3588 5
+ 24106 1
+ 3588 8
= 24107 24108
all 24109
spec 23 69 2703
spec 24110 70 24111
spec 24105 17 24112
subst 24090 24092 24050 24102 24113
= 24085 4299
refl 24083
law 24116
subst 24115 68 71 2703 24117
subst 24086 24087 24050 24114 24118
mulS 17 8
law 24120
subst 24082 24083 24050 24119 24121
= 24078 258
refl 24049
law 24124
subst 24123 22930 9 22948 24125
subst 24079 24080 24050 24122 24126
intro 24127
gen 24128
mp 24053 24077 24129
gen 24130
gen 24131
mp 75 24048 24132
intro 24133
= 226 21869
imp 65 24135
all 24136
= 23923 48
ind 65
= 23943 1
* 0 5
= 1 24141
spec 49 1 2703
refl 48
law 24144
subst 24142 48 0 24143 24145
subst 24140 0 48 24146 23927
mp 24138 24139 24147
= 22725 1
= 23973 1
+ 64 5
= 1 14682
spec 62 1 2703
spec 61 5 24153
refl 21869
law 24155
subst 24152 21869 24151 24154 24156
= 23973 42
refl 23971
law 24159
subst 24158 59 64 2703 24160
subst 24150 24151 21869 24157 24161
subst 24149 23971 21869 24162 23978
intro 24163
gen 24164
mp 24137 24148 24165
gen 24166
mp 67 24134 24167
intro 24168
* 6 198
+ 226 198
= 24170 24171
imp 61 24172
all 24173
+ 23923 0
= 21992 24175
ind 61
= 21996 1
+ 23943 0
= 1 24179
add0 23923
law 24181
refl 24175
law 24183
subst 24180 24175 23923 24182 24184
subst 2955 23923 24175 24185 23949
subst 24178 0 24175 24186 22000
mp 24176 24177 24187
* 173 6
= 24189 1
+ 763 173
= 24191 1
+ 60 6
+ 69 5
+ 24194 173
= 24195 1
+ 60 5
s 24197
+ 24194 17
s 24199
= 24200 1
+ 23971 1
s 24202
+ 23973 5
s 24204
= 24205 1
+ 23971 198
+ 23973 6
= 24208 23164
refl 24207
law 24210
subst 24209 23971 226 23981 24211
= 1 24208
addS 23971 1
law 24214
subst 24213 24207 24203 24215 24211
subst 24206 24207 24171 24212 24216
= 24200 198
+ 24194 1
+ 23986 5
= 24219 24220
+ 465 1
+ 24095 5
= 24222 24223
all 24224
spec 29 59 2703
spec 24225 1 24226
spec 24221 5 24227
refl 24198
law 24229
subst 24218 24197 24202 24228 24230
subst 24201 24203 24171 24217 24231
addS 60 5
law 24233
subst 24196 24198 24171 24232 24234
= 24191 23168
subst 24236 58 60 2703 22116
subst 24192 24193 24171 24235 24237
mulS 6 1
law 24239
subst 24190 22114 24171 24238 24240
intro 24241
gen 24242
mp 24174 24188 24243
gen 24244
mp 63 24169 24245
intro 24246
* 51 198
= 24248 198
imp 56 24249
all 24250
* 51 0
= 24252 0
ind 56
mul0 51
law 24255
mp 24253 24254 24256
* 51 6
= 24258 1
+ 55 51
+ 743 51
= 24261 1
+ 55 0
s 24263
+ 743 0
s 24265
= 24266 1
s 55
= 744 198
refl 24268
law 24270
subst 24269 55 1 2703 24271
= 24266 198
add0 55
law 24274
refl 24264
law 24276
subst 24273 24263 55 24275 24277
subst 24267 24268 198 24272 24278
addS 55 0
law 24280
subst 24262 24264 198 24279 24281
mulS 51 1
law 24283
subst 24259 24260 198 24282 24284
intro 24285
gen 24286
mp 24251 24257 24287
mp 57 24247 24288
intro 24289
= 7366 1
+ 23923 1
+ 23943 5
= 24293 1
= 24293 13
refl 24292
law 24296
subst 24295 23923 0 23927 24297
subst 24294 2 1 23910 24298
mulS 1 0
law 24300
subst 24291 24292 1 24299 24301
gen 24302
mp 54 24290 24303
intro 24304
* 0 198
= 24306 0
imp 49 24307
all 24308
* 0 0
= 24310 0
ind 49
mul0 0
law 24313
mp 24311 24312 24314
* 0 6
= 24316 1
+ 48 0
+ 24141 0
= 24319 1
add0 48
law 24321
subst 24320 48 0 2703 24322
mulS 0 1
law 24324
subst 24317 24318 0 24323 24325
intro 24326
gen 24327
mp 24309 24315 24328
mp 50 24305 24329
intro 24330
= 118 25
imp 24332 6132
= 133 8
imp 24334 22658
all 24335
spec 40 17 2703
spec 24336 5 24337
spec 24333 1 24338
= 140 1
= 23218 1
spec 14 5 20340
subst 24341 13 8 24342 2703
subst 24340 42 8 24343 23254
mp 36 24339 24344
intro 24345
gen 24346
gen 24347
gen 24348
mp 47 24331 24349
intro 24350
+ 17 198
= 24352 22930
imp 24353 37
imp 38 24354
all 24355
= 4501 4493
imp 24357 109
ind 38
subst 23890 4493 1 4508 2703
subst 3638 4501 1 24360 23180
intro 24361
mp 24358 24359 24362
= 23213 9
inj 25 8
law 24365
+ 117 6
= 24367 1
subst 24368 22930 9 22948 2703
= 1 24367
addS 17 1
law 24371
refl 24352
law 24373
subst 24370 24352 23213 24372 24374
subst 23216 24352 9 24369 24375
mp 24364 24366 24376
mp 36 2703 24377
intro 24378
intro 24379
gen 24380
mp 24356 24363 24381
gen 24382
gen 24383
mp 41 24351 24384
intro 24385
+ 117 18
= 24387 1
+ 2265 5
= 24389 1
+ 17815 1
+ 17 117
+ 24392 1
= 24393 18504
spec 17765 17 17766
spec 24394 1 24395
= 24389 13
spec 15700 5 15701
refl 19
law 24399
subst 24397 18 17815 24398 24400
subst 24390 24391 31 24396 24401
= 1 24389
= 4373 18503
spec 10030 5 10031
spec 24404 1 24405
subst 24403 19 20 24406 24400
subst 24388 19 31 24402 24407
gen 24408
gen 24409
gen 24410
mp 35 24386 24411
intro 24412
+ 17 13
+ 140 17
= 1 24415
spec 10030 1 10031
spec 17764 5 24417
refl 26
law 24419
subst 24416 26 24414 24418 24420
= 24387 118
refl 20
law 24423
subst 24422 8 13 18045 24424
subst 24388 24414 26 24421 24425
subst 24390 20 26 24426 24406
gen 24427
gen 24428
gen 24429
mp 30 24413 24430
intro 24431
+ 18 198
+ 17 22930
= 24433 24434
imp 21 24435
all 24436
+ 8 0
+ 5 4493
= 24438 24439
ind 21
+ 18 0
= 24442 1
= 1 4501
refl 4493
law 24445
subst 24444 4493 1 4508 24446
subst 4298 1 4493 24447 6979
add0 8
law 24449
subst 24443 8 24439 24448 24450
mp 24440 24441 24451
+ 2265 6
= 24453 1
s 19
s 24389
= 24456 1
s 20
s 24387
= 24459 1
+ 17 9
+ 117 22943
= 24462 118
refl 24461
law 24464
subst 24463 9 22930 22951 24465
= 1 24462
addS 17 8
law 24468
subst 24467 24461 24458 24469 24465
subst 24460 24461 24434 24466 24470
= 24456 198
refl 24455
law 24473
subst 24472 19 20 2703 24474
subst 24457 24458 24434 24471 24475
addS 18 1
law 24477
subst 24454 24455 24434 24476 24478
intro 24479
gen 24480
mp 24437 24452 24481
gen 24482
gen 24483
mp 24 24432 24484
intro 24485
= 22930 20287
imp 14 24487
all 24488
= 4493 2
ind 14
= 1 13664
refl 2
law 24493
subst 24492 2 1 23910 24494
subst 4502 1 2 24495 4508
mp 24490 24491 24496
s 13
= 1 20290
spec 11 1 2703
spec 10 5 24500
subst 24499 20287 24498 24501 20357
= 22943 198
refl 9
law 24504
subst 24503 8 13 2703 24505
subst 22944 24498 20287 24502 24506
subst 23176 9 20287 24507 22948
intro 24508
gen 24509
mp 24489 24497 24510
gen 24511
mp 16 24486 24512
intro 24513
+ 6 198
s 22930
= 24515 24516
imp 10 24517
all 24518
+ 198 0
= 24520 20344
ind 10
+ 6 0
= 24523 1
subst 23118 1 4493 24447 23140
add0 198
law 24526
subst 24524 198 20344 24525 24527
mp 24521 24522 24528
+ 173 6
= 24530 1
s 7
s 20293
= 24533 1
s 9
s 22943
= 24536 198
refl 24535
law 24538
subst 24537 9 22930 22951 24539
= 24533 198
refl 24532
law 24542
subst 24541 7 9 2703 24543
subst 24534 24535 24516 24540 24544
addS 6 1
law 24546
subst 24531 24532 24516 24545 24547
intro 24548
gen 24549
mp 24519 24529 24550
gen 24551
mp 12 24514 24552
intro 24553
+ 0 198
= 24555 198
imp 3 24556
all 24557
+ 0 0
= 24559 0
ind 3
mp 24560 24561 7053
+ 0 6
= 24563 1
s 2
s 13664
= 24566 198
refl 24565
law 24568
subst 24567 2 1 2703 24569
addS 0 1
law 24571
subst 24564 24565 198 24570 24572
intro 24573
gen 24574
mp 24558 24562 24575
mp 4 24554 24576"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 8 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n0 + n2)) → False)) → False) → (((Nat.succ 0) + n7) = (n0 + n2))) → ((((∀ n8 : Nat, ((((n0 + n2) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n2 + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 + n8) = n7) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n2 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n2) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n2 + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n2 + n7) = n1) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (n4 = 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n1 = 0) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n0 + n2))) → (((Nat.succ 0) + n7) = (n0 + n2))) ∧ ((∃ n8 : Nat, (((n0 + n2) + n8) = (Nat.succ 0))) → (n7 = 0))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n7)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n8) = n7) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))))) ∧ (n4 = (n5 * n6))))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, ((n2 + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n1) + n7) = n2)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n2 + n7) = n1)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n2 + n7) = n1) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n4 = (n5 * n6)))))))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (n4 = 0))))) → (∃ n5 : Nat, ((n3 * n5) = n4)))))))))) :=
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
