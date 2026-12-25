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
= 3 26
imp 82 10
all 83
imp 84 10
v n13
* 1 86
s 87
= 25 88
imp 89 10
all 90
imp 91 10
v n14
* 2 88
+ 94 14
= 93 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 92 100
imp 101 10
v n11
* 1 103
s 104
= 32 105
imp 106 10
all 107
imp 108 10
v n12
* 2 105
+ 111 6
= 110 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 109 117
imp 118 10
+ 6 14
s 120
+ 121 2
s 1
* 123 103
s 124
= 122 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 120
= 110 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
imp 119 138
imp 102 139
imp 85 140
all 141
all 142
all 143
v n9
* 1 145
s 146
= 25 147
imp 148 10
all 149
imp 150 10
v n10
* 2 147
+ 153 14
= 152 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 151 159
imp 160 10
* 1 33
s 162
= 32 163
imp 164 10
all 165
imp 166 10
* 2 163
+ 168 6
= 40 169
imp 170 10
all 171
imp 172 10
imp 173 10
imp 167 174
imp 175 10
* 123 33
s 177
= 122 178
imp 179 10
all 180
imp 181 10
* 2 178
+ 183 120
= 40 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 182 189
imp 190 10
imp 176 191
imp 161 192
imp 85 193
all 194
all 195
all 196
z
s 198
+ 199 2
* 199 40
s 201
= 200 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 198
= 145 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
* 199 4
s 216
= 200 217
imp 218 10
all 219
imp 220 10
v n5
* 2 217
+ 223 198
= 222 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 221 229
imp 230 10
= 32 147
imp 232 10
all 233
imp 234 10
+ 153 6
= 152 236
imp 237 10
all 238
imp 239 10
imp 240 10
imp 235 241
imp 242 10
= 14 4
+ 2 0
= 6 245
imp 244 246
imp 244 10
= 6 2
imp 248 249
imp 250 10
imp 247 251
imp 252 10
imp 243 253
imp 102 254
imp 85 255
all 256
all 257
all 258
+ 0 2
= 260 26
imp 261 10
all 262
imp 263 10
= 25 163
imp 265 10
all 266
imp 267 10
+ 168 14
= 40 269
imp 270 10
all 271
imp 272 10
imp 273 10
imp 268 274
imp 275 10
= 260 222
imp 277 10
all 278
imp 279 10
= 2 6
imp 280 281
s 222
+ 283 2
= 284 0
imp 285 10
all 286
imp 287 10
+ 6 0
= 2 289
imp 288 290
imp 291 10
imp 282 292
imp 293 10
imp 119 294
imp 276 295
imp 264 296
all 297
all 298
all 299
imp 259 300
imp 231 301
imp 215 302
imp 197 303
imp 144 304
all 305
all 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
all 314
all 315
= 3 4
imp 317 10
all 318
imp 319 10
* 1 222
s 321
= 32 322
imp 323 10
all 324
imp 325 10
* 2 322
+ 327 6
= 26 328
imp 329 10
all 330
imp 331 10
imp 332 10
imp 326 333
imp 334 10
* 123 222
s 336
= 122 337
imp 338 10
all 339
imp 340 10
* 2 337
+ 342 120
= 26 343
imp 344 10
all 345
imp 346 10
imp 347 10
imp 341 348
imp 349 10
imp 335 350
imp 276 351
imp 320 352
all 353
all 354
all 355
* 199 14
s 357
= 200 358
imp 359 10
all 360
imp 361 10
* 2 358
+ 363 198
= 0 364
imp 365 10
all 366
imp 367 10
imp 368 10
imp 362 369
imp 370 10
= 32 14
imp 372 10
all 373
imp 374 10
* 31 222
s 376
= 200 377
imp 378 10
all 379
imp 380 10
* 2 377
+ 382 198
= 26 383
imp 384 10
all 385
imp 386 10
imp 387 10
imp 381 388
imp 389 10
imp 375 390
all 391
+ 14 2
= 393 0
imp 394 10
all 395
imp 396 10
* 24 4
s 398
= 32 399
imp 400 10
all 401
imp 402 10
* 2 399
+ 404 6
= 222 405
imp 406 10
all 407
imp 408 10
imp 409 10
imp 403 410
imp 411 10
= 2 198
imp 412 413
imp 397 414
all 415
all 416
imp 392 417
imp 371 418
imp 356 419
all 420
all 421
all 422
all 423
all 424
imp 425 10
imp 316 426
imp 427 10
imp 428 10
imp 81 429
imp 430 10
s 199
+ 432 2
* 199 6
s 434
= 433 435
imp 436 10
all 437
imp 438 10
* 2 435
+ 440 199
= 14 441
imp 442 10
all 443
imp 444 10
imp 445 10
imp 439 446
imp 447 10
= 25 33
imp 449 10
all 450
imp 451 10
* 24 6
s 453
+ 454 2
s 24
* 456 0
s 457
= 455 458
imp 459 10
all 460
imp 461 10
* 2 458
+ 463 453
= 4 464
imp 465 10
all 466
imp 467 10
imp 468 10
imp 462 469
imp 470 10
imp 64 471
imp 452 472
all 473
all 474
+ 5 2
* 283 6
s 477
= 476 478
imp 479 10
all 480
imp 481 10
* 2 478
+ 483 4
= 14 484
imp 485 10
all 486
imp 487 10
imp 488 10
imp 482 489
imp 490 10
imp 491 10
imp 475 492
imp 493 10
imp 494 10
imp 448 495
imp 496 10
imp 497 10
all 498
imp 499 10
imp 500 10
all 501
imp 502 10
s 33
= 25 504
imp 505 10
all 506
imp 507 10
imp 508 472
all 509
all 510
s 283
* 512 6
s 513
= 3 514
imp 515 10
all 516
imp 517 10
* 2 514
+ 519 0
= 14 520
imp 521 10
all 522
imp 523 10
imp 524 10
imp 518 525
imp 526 10
imp 527 10
imp 511 528
imp 529 10
imp 530 10
imp 448 531
imp 532 10
imp 533 10
all 534
imp 535 10
imp 536 10
all 537
imp 538 10
= 2 453
imp 539 540
imp 503 541
all 542
all 543
all 544
imp 545 10
imp 431 546
imp 547 10"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
s 51
+ 717 1
* 51 5
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
= 169 0
imp 734 89
all 735
imp 736 89
* 168 5
s 738
+ 739 1
s 168
* 741 112
s 742
= 740 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 738
= 127 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
imp 325 756
imp 737 757
all 758
all 759
= 665 720
imp 761 89
all 762
imp 763 89
+ 725 112
= 17 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 764 770
imp 771 89
imp 772 89
imp 760 773
imp 774 89
imp 775 89
imp 733 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
= 1 51
imp 784 785
all 786
s 512
= 169 788
imp 789 89
all 790
imp 791 89
imp 792 757
all 793
all 794
s 561
* 796 5
s 797
= 665 798
imp 799 89
all 800
imp 801 89
* 1 798
+ 803 112
= 17 804
imp 805 89
all 806
imp 807 89
imp 808 89
imp 802 809
imp 810 89
imp 811 89
imp 795 812
imp 813 89
imp 814 89
imp 733 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
= 169 519
imp 824 89
all 825
imp 826 89
imp 827 757
all 828
all 829
* 563 5
s 831
= 665 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 112
= 17 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
imp 845 89
imp 830 846
imp 847 89
imp 848 89
imp 733 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
* 168 1
= 5 858
imp 859 89
imp 857 860
imp 861 89
imp 862 89
all 863
imp 864 89
imp 823 865
all 866
all 867
= 562 832
imp 869 89
all 870
imp 871 89
+ 837 127
= 17 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 872 878
imp 879 89
imp 880 89
imp 830 881
imp 882 89
imp 883 89
imp 733 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 857 104
imp 892 893
all 894
all 895
all 896
* 168 690
s 898
= 7 899
imp 900 89
all 901
imp 902 89
v n9
* 1 899
+ 905 5
= 904 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 903 911
imp 912 89
imp 913 528
imp 511 914
all 915
all 916
= 169 112
imp 918 89
all 919
imp 920 89
= 364 643
imp 922 89
all 923
imp 924 89
imp 925 89
imp 641 926
imp 927 89
imp 928 528
imp 921 929
imp 917 930
all 931
all 932
all 933
all 934
all 935
all 936
all 937
imp 683 757
all 939
all 940
imp 679 89
imp 941 942
imp 943 89
imp 944 89
imp 733 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
* 561 112
s 954
+ 955 1
= 956 798
imp 957 89
all 958
imp 959 89
+ 803 954
= 17 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 960 966
imp 967 89
imp 968 89
imp 795 969
imp 970 89
imp 971 89
imp 733 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 953 980
all 981
all 982
s 519
= 169 984
imp 985 89
all 986
imp 987 89
imp 988 757
all 989
all 990
s 563
* 992 5
s 993
= 665 994
imp 995 89
all 996
imp 997 89
* 1 994
+ 999 112
= 17 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 998 1005
imp 1006 89
imp 1007 89
imp 991 1008
imp 1009 89
imp 1010 89
imp 733 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
= 1 738
imp 1019 1020
imp 892 1021
all 1022
all 1023
all 1024
= 665 512
imp 1026 89
all 1027
imp 1028 89
v n13
* 283 1030
s 1031
= 169 1032
imp 1033 89
all 1034
imp 1035 89
v n14
* 1 1032
+ 1038 17
= 1037 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1036 1044
imp 1045 89
v n11
* 283 1047
s 1048
= 7 1049
imp 1050 89
all 1051
imp 1052 89
v n12
* 1 1049
+ 1055 5
= 1054 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1053 1061
imp 1062 89
+ 5 17
s 1064
+ 1065 1
s 283
* 1067 1047
s 1068
= 1066 1069
imp 1070 89
all 1071
imp 1072 89
* 1 1069
+ 1074 1064
= 1054 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1073 1080
imp 1081 89
imp 1063 1082
imp 1046 1083
imp 1029 1084
all 1085
all 1086
all 1087
* 283 904
s 1089
= 169 1090
imp 1091 89
all 1092
imp 1093 89
v n10
* 1 1090
+ 1096 17
= 1095 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1094 1102
imp 1103 89
* 283 519
s 1105
= 7 1106
imp 1107 89
all 1108
imp 1109 89
* 1 1106
+ 1111 5
= 690 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1110 1117
imp 1118 89
* 1067 519
s 1120
= 1066 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 1064
= 690 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1119 1134
imp 1104 1135
imp 1029 1136
all 1137
all 1138
all 1139
* 51 690
s 1141
= 216 1142
imp 1143 89
all 1144
imp 1145 89
* 1 1142
+ 1147 0
= 904 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1146 1153
imp 1154 89
* 51 127
s 1156
= 216 1157
imp 1158 89
all 1159
imp 1160 89
* 1 1157
+ 1162 0
= 364 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1161 1168
imp 1169 89
= 7 1090
imp 1171 89
all 1172
imp 1173 89
+ 1096 5
= 1095 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1174 1180
imp 1181 89
= 17 127
+ 1 112
= 5 1184
imp 1183 1185
imp 1183 89
imp 1187 104
imp 1188 89
imp 1186 1189
imp 1190 89
imp 1182 1191
imp 1046 1192
imp 1029 1193
all 1194
all 1195
all 1196
= 113 512
imp 1198 89
all 1199
imp 1200 89
= 169 1106
imp 1202 89
all 1203
imp 1204 89
+ 1111 17
= 690 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1205 1211
imp 1212 89
= 113 364
imp 1214 89
all 1215
imp 1216 89
= 1 5
imp 1217 1218
+ 563 1
= 1220 112
imp 1221 89
all 1222
imp 1223 89
+ 5 112
= 1 1225
imp 1224 1226
imp 1227 89
imp 1219 1228
imp 1229 89
imp 1063 1230
imp 1213 1231
imp 1201 1232
all 1233
all 1234
all 1235
imp 1197 1236
imp 1170 1237
imp 1155 1238
imp 1140 1239
imp 1088 1240
all 1241
all 1242
all 1243
all 1244
all 1245
all 1246
all 1247
all 1248
all 1249
all 1250
all 1251
= 665 127
imp 1253 89
all 1254
imp 1255 89
= 7 384
imp 1257 89
all 1258
imp 1259 89
* 1 384
+ 1261 5
= 512 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1260 1267
imp 1268 89
* 1067 364
s 1270
= 1066 1271
imp 1272 89
all 1273
imp 1274 89
* 1 1271
+ 1276 1064
= 512 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1275 1282
imp 1283 89
imp 1269 1284
imp 1213 1285
imp 1256 1286
all 1287
all 1288
all 1289
* 51 17
s 1291
= 216 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 0
= 112 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
* 6 364
s 1306
= 216 1307
imp 1308 89
all 1309
imp 1310 89
* 1 1307
+ 1312 0
= 512 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1311 1318
imp 1319 89
imp 379 1320
all 1321
imp 928 191
imp 375 1323
all 1324
all 1325
imp 1322 1326
imp 1305 1327
imp 1290 1328
all 1329
all 1330
all 1331
all 1332
all 1333
imp 1334 89
imp 1252 1335
imp 1336 89
imp 1337 89
imp 716 1338
imp 1339 89
hyp
mp 716 1341 1341
= 169 1121
imp 1343 89
all 1344
imp 1345 89
+ 1126 17
= 690 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1346 1352
imp 1353 89
= 7 1069
imp 1355 89
all 1356
imp 1357 89
+ 1074 5
= 1054 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
= 665 364
imp 1367 89
all 1368
imp 1369 89
imp 1370 1218
= 1220 283
imp 1372 89
all 1373
imp 1374 89
imp 1375 1226
imp 1376 89
imp 1371 1377
imp 1378 89
imp 1366 1379
imp 1354 1380
imp 1029 1381
all 1382
all 1383
imp 1235 1384
all 1385
= 2 364
imp 1387 89
all 1388
imp 1389 89
* 51 512
s 1391
= 169 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 17
= 519 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
* 51 1095
s 1406
= 7 1407
imp 1408 89
all 1409
imp 1410 89
* 1 1407
+ 1412 5
= 1047 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1411 1418
imp 1419 89
= 2 127
imp 1421 89
all 1422
imp 1423 89
imp 1424 1218
= 562 0
imp 1426 89
all 1427
imp 1428 89
= 1 1064
imp 1429 1430
imp 1431 89
imp 1425 1432
imp 1433 89
imp 1420 1434
imp 1405 1435
imp 1390 1436
all 1437
all 1438
ind 1235
= 5 0
= 1 17
refl 5
law 1443
subst 1442 5 0 1341 1444
subst 104 0 5 1445 1341
intro 1446
mp 1425 1341 1447
= 562 127
imp 1449 89
all 1450
imp 1451 89
spec 181 112 1341
= 1220 0
imp 1454 89
all 1455
imp 1456 89
= 1220 5
imp 1458 89
all 1459
imp 1460 89
imp 97 1461
imp 1457 1462
+ 788 1
= 1464 17
imp 1465 89
all 1466
imp 1467 89
= 1464 5
imp 1469 89
all 1470
imp 1471 89
imp 108 1472
imp 1468 1473
all 1474
spec 125 283 1341
spec 1475 0 1476
spec 1463 112 1477
mp 1429 1478 1341
spec 97 112 1341
mp 1424 1479 1480
mp 1452 1453 1481
intro 1482
dne 1483
intro 1484
mp 1431 1448 1485
intro 1486
intro 1487
= 216 1407
imp 1489 89
all 1490
imp 1491 89
+ 1412 0
= 1047 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
* 51 1047
s 1501
= 169 1502
imp 1503 89
all 1504
imp 1505 89
* 1 1502
+ 1507 17
= 1054 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1506 1513
imp 1514 89
= 7 1502
imp 1516 89
all 1517
imp 1518 89
+ 1507 5
= 1054 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1519 1525
imp 1526 89
imp 1527 104
imp 1515 1528
* 51 1054
s 1530
= 169 1531
imp 1532 89
all 1533
imp 1534 89
* 1 1531
+ 1536 17
= 1030 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1535 1542
imp 1543 89
= 7 1531
imp 1545 89
all 1546
imp 1547 89
+ 1536 5
= 1030 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 104
imp 1544 1557
all 1558
= 7 1032
imp 1560 89
all 1561
imp 1562 89
+ 1038 5
= 1037 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1563 1569
imp 1570 89
imp 1571 104
imp 1046 1572
all 1573
all 1574
v n15
= 1576 462
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 460 1581
imp 1582 89
= 1576 617
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 616 1588
imp 1589 89
imp 1590 104
imp 1583 1591
all 1592
all 1593
all 1594
spec 630 1095 1341
spec 1595 904 1596
spec 1575 0 1597
spec 1559 1 1598
spec 1529 0 1599
mp 1420 1600 1341
mp 1500 1601 1341
mp 191 1488 1602
intro 1603
= 216 1392
imp 1605 89
all 1606
imp 1607 89
+ 1397 0
= 519 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
* 51 519
s 1617
= 665 1618
imp 1619 89
all 1620
imp 1621 89
* 1 1618
+ 1623 112
= 690 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1622 1629
imp 1630 89
= 7 1618
imp 1632 89
all 1633
imp 1634 89
+ 1623 5
= 690 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1635 1641
imp 1642 89
= 17 1
imp 1643 1644
imp 1631 1645
= 169 1142
imp 1647 89
all 1648
imp 1649 89
+ 1147 17
= 904 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1650 1656
imp 1657 89
= 7 1142
imp 1659 89
all 1660
imp 1661 89
+ 1147 5
= 904 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
imp 1670 104
imp 1658 1671
all 1672
imp 1182 104
imp 1104 1674
all 1675
all 1676
= 1047 462
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 460 1682
imp 1683 89
= 1047 617
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 616 1689
imp 1690 89
imp 1691 104
imp 1684 1692
all 1693
all 1694
all 1695
spec 630 512 1341
spec 1696 364 1697
spec 1677 0 1698
spec 1673 5 1699
spec 1646 0 1700
mp 1405 1701 1341
mp 1616 1702 1341
mp 1441 1604 1703
intro 1704
intro 1705
intro 1706
gen 1707
gen 1708
mp 1439 1440 1709
* 561 1037
s 1711
= 7 1712
imp 1713 89
all 1714
imp 1715 89
* 1 1712
+ 1717 5
= 1576 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1716 1723
imp 1724 89
imp 1725 89
all 1726
* 168 1576
s 1728
= 7 1729
imp 1730 89
all 1731
imp 1732 89
v n16
* 1 1729
+ 1735 5
= 1734 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1733 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
v n17
= 1747 318
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 307 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
all 1757
spec 335 1030 1341
spec 1758 1054 1759
spec 1746 17 1760
= 562 512
imp 1762 89
all 1763
imp 1764 89
= 5 17
imp 1765 1766
= 1464 561
imp 1768 89
all 1769
imp 1770 89
+ 17 127
= 5 1772
imp 1771 1773
imp 1774 89
imp 1767 1775
imp 1776 89
* 563 1047
s 1778
= 7 1779
imp 1780 89
all 1781
imp 1782 89
* 1 1779
+ 1784 5
= 1054 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1783 1790
imp 1791 89
imp 1792 89
all 1793
* 168 1054
s 1795
= 7 1796
imp 1797 89
all 1798
imp 1799 89
* 1 1796
+ 1801 5
= 1030 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1800 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
= 1037 318
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 307 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
all 1822
spec 335 1095 1341
spec 1823 904 1824
spec 1812 112 1825
= 1220 519
imp 1827 89
all 1828
imp 1829 89
= 17 112
imp 1830 1831
+ 984 1
= 1833 563
imp 1834 89
all 1835
imp 1836 89
+ 112 364
= 17 1838
imp 1837 1839
imp 1840 89
imp 1832 1841
imp 1842 89
* 788 1037
s 1844
= 7 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 5
= 1576 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
imp 1858 89
all 1859
spec 1746 127 1760
= 1464 690
imp 1862 89
all 1863
imp 1864 89
= 112 127
imp 1865 1866
s 690
+ 1868 1
= 1869 788
imp 1870 89
all 1871
imp 1872 89
+ 127 512
= 112 1874
imp 1873 1875
imp 1876 89
imp 1867 1877
imp 1878 89
* 984 1047
s 1880
= 7 1881
imp 1882 89
all 1883
imp 1884 89
* 1 1881
+ 1886 5
= 1054 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1885 1892
imp 1893 89
imp 1894 89
all 1895
spec 1812 364 1825
= 1833 904
imp 1898 89
all 1899
imp 1900 89
= 127 364
imp 1901 1902
s 904
+ 1904 1
= 1905 984
imp 1906 89
all 1907
imp 1908 89
+ 364 519
= 127 1910
imp 1909 1911
imp 1912 89
imp 1903 1913
imp 1914 89
+ 519 1
= 1916 904
imp 1917 89
all 1918
imp 1919 89
imp 1920 104
= 1905 519
imp 1922 89
all 1923
imp 1924 89
+ 1 519
= 5 1926
imp 1925 1927
imp 1928 89
imp 1921 1929
imp 1930 89
= 512 690
+ 17 519
= 112 1933
imp 1932 1934
imp 1932 89
= 112 17
imp 1936 1937
imp 1938 89
imp 1935 1939
imp 1940 89
= 364 42
= 127 1225
= 1 512
= 1 364
refl 127
law 1946
subst 1945 127 1225 1341 1947
= 1772 1
refl 364
law 1950
subst 1944 364 42 1341 1951
+ 1 127
= 1953 1225
subst 1442 5 1 1341 1444
= 8 1225
= 1 127
refl 112
law 1958
subst 1957 112 17 1341 1959
refl 42
law 1961
subst 1956 17 112 1960 1962
subst 1954 1 5 1955 1963
subst 1949 42 364 1952 1964
subst 1944 1225 127 1948 1965
intro 1966
= 1869 5
imp 1968 89
all 1969
imp 1970 89
= 519 1
imp 1972 89
imp 1971 1973
spec 189 512 1341
spec 1974 690 1975
mp 1901 1976 1341
mp 1936 1341 1977
mp 1937 1967 1978
intro 1979
= 1916 984
imp 1981 89
all 1982
imp 1983 89
+ 690 1
= 1985 1868
imp 1986 89
all 1987
imp 1988 89
= 1985 5
imp 1990 89
all 1991
imp 1992 89
imp 1971 1993
imp 1989 1994
+ 904 1
= 1996 17
imp 1997 89
all 1998
imp 1999 89
= 1996 5
imp 2001 89
all 2002
imp 2003 89
imp 108 2004
imp 2000 2005
all 2006
spec 125 512 1341
spec 2007 788 2008
spec 1995 690 2009
spec 102 512 1341
mp 1984 2010 2011
mp 1901 2012 1341
mp 1920 1341 2013
mp 104 1980 2014
intro 2015
mp 1903 1341 2016
+ 512 690
= 1 2018
+ 1 690
= 1772 2020
+ 1225 690
= 1953 2022
subst 1442 5 1926 1341 1444
+ 5 690
+ 2025 1
= 2026 2022
+ 2025 112
= 2028 1
+ 1 1933
+ 42 519
= 1 2022
+ 1225 1
+ 5 113
= 2033 2034
spec 23 1 1341
spec 22 17 2036
spec 2035 519 2037
refl 2031
law 2039
subst 2032 2031 2030 2038 2040
+ 519 17
+ 1 2042
+ 690 112
+ 5 2044
= 2045 8
= 1985 2020
spec 15 519 1341
spec 2047 17 2048
refl 2043
law 2050
subst 2046 2042 1933 2049 2051
+ 5 1985
= 2026 2053
spec 22 519 2036
spec 2054 17 2055
subst 2029 2043 2030 2052 2056
subst 2029 2030 2031 2041 2057
subst 2027 17 112 1960 2058
subst 2023 1926 5 2024 2059
subst 2021 42 364 1952 2060
subst 2019 1225 127 1948 2061
intro 2062
mp 1936 1341 1341
mp 1937 2063 2064
intro 2065
= 690 512
imp 2067 89
= 1996 519
imp 2069 89
all 2070
imp 2071 89
+ 1095 1
= 2073 5
imp 2074 89
all 2075
imp 2076 89
= 904 1
imp 2078 89
s 1095
+ 2080 1
= 2081 5
imp 2082 89
all 2083
imp 2084 89
imp 2079 2085
imp 2077 2086
spec 210 690 1341
spec 2087 512 2088
= 2081 6
imp 2090 89
all 2091
imp 2092 89
imp 2093 2077
spec 252 690 1341
spec 2094 512 2095
mp 1909 2096 1341
mp 2072 2089 2097
= 1 904
refl 690
law 2100
subst 2099 690 512 1341 2101
mp 1932 1341 2102
intro 2103
mp 2068 2098 2104
mp 1925 1341 2105
mp 1927 2066 2106
mp 1911 1341 2107
intro 2108
= 8 2022
subst 1957 112 1933 1341 1959
subst 2110 1933 112 2111 2041
subst 2023 1 5 1955 2112
subst 2021 42 364 1952 2113
subst 2019 1225 127 1948 2114
intro 2115
mp 1932 1341 1341
mp 1934 2116 2117
intro 2118
imp 1972 1993
spec 110 512 1341
spec 2120 690 2121
mp 1932 2122 1341
mp 1920 1341 2123
mp 104 2119 2124
mp 1911 1341 2125
intro 2126
mp 1936 2109 2127
intro 2128
dne 2129
intro 2130
mp 1912 2017 2131
intro 2132
intro 2133
s 1772
+ 2135 1
s 984
* 2137 1576
s 2138
= 2136 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 1772
= 1734 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
= 1220 2139
imp 2153 89
all 2154
imp 2155 89
+ 2144 364
= 1734 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
s 1868
* 2165 1734
s 2166
= 1464 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 512
= 1747 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
= 7 2167
imp 2181 89
all 2182
imp 2183 89
+ 2172 5
= 1747 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
= 364 1
imp 2192 2193
imp 2180 2194
s 1904
* 2196 1747
s 2197
= 169 2198
imp 2199 89
all 2200
imp 2201 89
v n18
* 1 2198
+ 2204 17
= 2203 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2202 2210
imp 2211 89
= 7 2198
imp 2213 89
all 2214
imp 2215 89
+ 2204 5
= 2203 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2216 2222
imp 2223 89
imp 2224 104
imp 2212 2225
all 2226
* 283 2203
s 2228
= 169 2229
imp 2230 89
all 2231
imp 2232 89
v n19
* 1 2229
+ 2235 17
= 2234 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2233 2241
imp 2242 89
= 7 2229
imp 2244 89
all 2245
imp 2246 89
+ 2235 5
= 2234 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2247 2253
imp 2254 89
imp 2255 104
imp 2243 2256
all 2257
all 2258
v n20
= 2260 462
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 460 2265
imp 2266 89
= 2260 617
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 616 2272
imp 2273 89
imp 2274 104
imp 2267 2275
all 2276
all 2277
all 2278
spec 630 1576 1341
spec 2279 1037 2280
spec 2259 788 2281
spec 2227 127 2282
spec 2195 1225 2283
mp 2164 2284 1341
* 984 1576
s 2286
= 169 2287
imp 2288 89
all 2289
imp 2290 89
* 1 2287
+ 2292 17
= 1734 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2291 2298
imp 2299 89
* 984 1747
s 2301
= 562 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 127
= 2203 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
= 1833 1095
imp 2316 89
all 2317
imp 2318 89
= 1869 1047
imp 2320 89
all 2321
imp 2322 89
* 1868 2203
s 2324
= 1220 2325
imp 2326 89
all 2327
imp 2328 89
* 1 2325
+ 2330 364
= 2234 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2329 2336
imp 2337 89
* 1868 1734
s 2339
= 7 2340
imp 2341 89
all 2342
imp 2343 89
* 1 2340
+ 2345 5
= 1747 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2344 2351
imp 2352 89
+ 5 364
s 2354
+ 2355 1
= 2356 2167
imp 2357 89
all 2358
imp 2359 89
+ 2172 2354
= 1747 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2360 2366
imp 2367 89
imp 2353 2368
imp 2338 2369
imp 2323 2370
= 1905 1054
imp 2372 89
all 2373
imp 2374 89
* 1904 2234
s 2376
= 169 2377
imp 2378 89
all 2379
imp 2380 89
* 1 2377
+ 2382 17
= 2260 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2381 2388
imp 2389 89
* 1904 1747
s 2391
= 7 2392
imp 2393 89
all 2394
imp 2395 89
* 1 2392
+ 2397 5
= 2203 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2396 2403
imp 2404 89
= 1066 2198
imp 2406 89
all 2407
imp 2408 89
+ 2204 1064
= 2203 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2409 2415
imp 2416 89
imp 2405 2417
imp 2390 2418
imp 2375 2419
all 2420
= 665 1030
imp 2422 89
all 2423
imp 2424 89
* 283 2260
s 2426
= 169 2427
imp 2428 89
all 2429
imp 2430 89
v n21
* 1 2427
+ 2433 17
= 2432 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2431 2439
imp 2440 89
* 1067 2203
s 2442
= 1066 2443
imp 2444 89
all 2445
imp 2446 89
* 1 2443
+ 2448 1064
= 2234 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2447 2454
imp 2455 89
imp 2255 2456
imp 2441 2457
imp 2425 2458
all 2459
all 2460
spec 2461 512 1341
spec 2421 112 2462
spec 2371 5 2463
mp 2319 2464 1341
mp 2315 2465 1341
mp 2300 2466 1341
mp 2152 2285 2467
mp 1943 2134 2468
intro 2469
s 1225
+ 2471 1
* 2137 1047
s 2473
= 2472 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 1225
= 1054 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
= 1464 2474
imp 2488 89
all 2489
imp 2490 89
+ 2479 512
= 1054 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2491 2497
imp 2498 89
* 2165 1054
s 2500
= 1833 2501
imp 2502 89
all 2503
imp 2504 89
* 1 2501
+ 2506 519
= 1030 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2505 2512
imp 2513 89
= 7 2501
imp 2515 89
all 2516
imp 2517 89
+ 2506 5
= 1030 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2518 2524
imp 2525 89
= 512 1
imp 2526 2527
imp 2514 2528
* 2196 1030
s 2530
= 169 2531
imp 2532 89
all 2533
imp 2534 89
* 1 2531
+ 2536 17
= 1037 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2535 2542
imp 2543 89
= 7 2531
imp 2545 89
all 2546
imp 2547 89
+ 2536 5
= 1037 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2548 2554
imp 2555 89
imp 2556 104
imp 2544 2557
all 2558
* 283 1037
s 2560
= 169 2561
imp 2562 89
all 2563
imp 2564 89
* 1 2561
+ 2566 17
= 1576 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2565 2572
imp 2573 89
= 7 2561
imp 2575 89
all 2576
imp 2577 89
+ 2566 5
= 1576 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2578 2584
imp 2585 89
imp 2586 104
imp 2574 2587
all 2588
all 2589
= 1734 462
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 460 2595
imp 2596 89
= 1734 617
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 616 2602
imp 2603 89
imp 2604 104
imp 2597 2605
all 2606
all 2607
all 2608
spec 630 1047 1341
spec 2609 1095 2610
spec 2590 788 2611
spec 2559 364 2612
spec 2529 42 2613
mp 2499 2614 1341
* 984 1030
s 2616
= 665 2617
imp 2618 89
all 2619
imp 2620 89
* 1 2617
+ 2622 112
= 1037 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2621 2628
imp 2629 89
* 1868 1037
s 2631
= 562 2632
imp 2633 89
all 2634
imp 2635 89
* 1 2632
+ 2637 127
= 1576 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2636 2643
imp 2644 89
* 1868 1054
s 2646
= 7 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 5
= 1030 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
+ 5 127
s 2661
+ 2662 1
= 2663 2501
imp 2664 89
all 2665
imp 2666 89
+ 2506 2661
= 1030 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2667 2673
imp 2674 89
imp 2660 2675
imp 2645 2676
imp 2323 2677
* 1904 1576
s 2679
= 169 2680
imp 2681 89
all 2682
imp 2683 89
* 1 2680
+ 2685 17
= 1734 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2684 2691
imp 2692 89
* 1904 1030
s 2694
= 7 2695
imp 2696 89
all 2697
imp 2698 89
* 1 2695
+ 2700 5
= 1037 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
= 1066 2531
imp 2709 89
all 2710
imp 2711 89
+ 2536 1064
= 1037 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
imp 2708 2720
imp 2693 2721
imp 2375 2722
all 2723
* 283 1734
s 2725
= 169 2726
imp 2727 89
all 2728
imp 2729 89
* 1 2726
+ 2731 17
= 1747 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2730 2737
imp 2738 89
* 1067 1037
s 2740
= 1066 2741
imp 2742 89
all 2743
imp 2744 89
* 1 2741
+ 2746 1064
= 1576 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2745 2752
imp 2753 89
imp 2586 2754
imp 2739 2755
imp 2425 2756
all 2757
all 2758
spec 2759 512 1341
spec 2724 17 2760
spec 2678 1 2761
mp 2319 2762 1341
mp 2630 2763 1341
mp 1894 2764 1341
mp 2487 2615 2765
mp 1942 2470 2766
intro 2767
mp 1938 1341 1341
intro 2769
intro 2770
mp 1940 1341 2771
intro 2772
dne 2773
mp 1938 2768 2774
intro 2775
mp 1935 1341 1341
intro 2777
intro 2778
mp 1940 1341 2779
intro 2780
dne 2781
mp 1935 2776 2782
intro 2783
= 7 2632
imp 2785 89
all 2786
imp 2787 89
+ 2637 5
= 1576 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2788 2794
imp 2795 89
= 519 904
= 127 2020
imp 2797 2798
imp 2797 89
= 127 1
imp 2800 2801
imp 2802 89
imp 2799 2803
imp 2804 89
imp 2796 2805
imp 2338 2806
imp 2323 2807
= 7 2680
imp 2809 89
all 2810
imp 2811 89
+ 2685 5
= 1734 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2812 2818
imp 2819 89
= 690 1095
+ 1 904
= 5 2822
imp 2821 2823
imp 2821 89
imp 2825 104
imp 2826 89
imp 2824 2827
imp 2828 89
imp 2820 2829
imp 2390 2830
imp 2375 2831
all 2832
= 7 2726
imp 2834 89
all 2835
imp 2836 89
+ 2731 5
= 1747 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
= 17 1047
+ 1 1095
= 5 2847
imp 2846 2848
imp 2846 89
imp 2850 104
imp 2851 89
imp 2849 2852
imp 2853 89
imp 2845 2854
imp 2441 2855
imp 2425 2856
all 2857
all 2858
spec 2859 512 1341
spec 2833 112 2860
spec 2808 17 2861
mp 2319 2862 1341
mp 2315 2863 1341
mp 2630 2864 1341
mp 1941 2784 2865
intro 2866
mp 1928 1341 1341
intro 2868
intro 2869
mp 1930 1341 2870
intro 2871
dne 2872
mp 1928 2867 2873
intro 2874
mp 1921 1341 1341
intro 2876
intro 2877
mp 1930 1341 2878
intro 2879
dne 2880
mp 1921 2875 2881
intro 2882
= 1916 1095
imp 2884 89
all 2885
imp 2886 89
= 1985 1047
imp 2888 89
all 2889
imp 2890 89
= 169 2647
imp 2892 89
all 2893
imp 2894 89
+ 2652 17
= 1030 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
= 1985 1095
imp 2904 89
all 2905
imp 2906 89
imp 2907 1218
= 2081 690
imp 2909 89
all 2910
imp 2911 89
= 1 2025
imp 2912 2913
imp 2914 89
imp 2908 2915
imp 2916 89
imp 2353 2917
imp 2903 2918
imp 2891 2919
= 1996 1054
imp 2921 89
all 2922
imp 2923 89
= 169 2695
imp 2925 89
all 2926
imp 2927 89
+ 2700 17
= 1037 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2928 2934
imp 2935 89
= 1996 1047
imp 2937 89
all 2938
imp 2939 89
imp 2940 1218
s 1047
+ 2942 1
= 2943 904
imp 2944 89
all 2945
imp 2946 89
+ 5 904
= 1 2948
imp 2947 2949
imp 2950 89
imp 2941 2951
imp 2952 89
imp 2405 2953
imp 2936 2954
imp 2924 2955
all 2956
spec 2957 1 1341
spec 2920 5 2958
spec 1995 904 2009
mp 1984 2960 2011
mp 2319 2961 1341
mp 2887 2959 2962
mp 1894 2963 1341
mp 2300 2964 1341
mp 1931 2883 2965
mp 1915 1341 2966
intro 2967
gen 2968
mp 1896 1897 2969
intro 2970
dne 2971
mp 1879 1341 2972
intro 2973
gen 2974
mp 1860 1861 2975
intro 2976
dne 2977
mp 1843 1341 2978
intro 2979
gen 2980
mp 1794 1826 2981
intro 2982
dne 2983
mp 1777 1341 2984
intro 2985
gen 2986
mp 1727 1761 2987
intro 2988
dne 2989
intro 2990
intro 2991
intro 2992
gen 2993
gen 2994
intro 2995
gen 2996
mp 1386 1710 2997
intro 2998
intro 2999
intro 3000
intro 3001
intro 3002
gen 3003
gen 3004
gen 3005
gen 3006
gen 3007
gen 3008
gen 3009
gen 3010
gen 3011
gen 3012
gen 3013
mp 1252 1341 3014
* 741 127
s 3016
= 7 3017
imp 3018 89
all 3019
imp 3020 89
* 1 3017
+ 3022 5
= 364 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3021 3028
imp 3029 89
imp 3030 191
imp 921 3031
all 3032
imp 1325 3033
all 3034
= 2 17
imp 3036 89
all 3037
imp 3038 89
* 51 112
s 3040
= 7 3041
imp 3042 89
all 3043
imp 3044 89
* 1 3041
+ 3046 5
= 127 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3045 3052
imp 3053 89
imp 3054 191
imp 3039 3055
all 3056
ind 1325
= 216 3041
imp 3059 89
all 3060
imp 3061 89
+ 3046 0
= 127 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3062 3068
imp 3069 89
= 169 1157
imp 3071 89
all 3072
imp 3073 89
+ 1162 17
= 364 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3074 3080
imp 3081 89
= 7 1157
imp 3083 89
all 3084
imp 3085 89
+ 1162 5
= 364 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 104
imp 3082 3095
* 51 364
s 3097
= 169 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 17
= 512 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
= 7 3098
imp 3112 89
all 3113
imp 3114 89
+ 3103 5
= 512 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3115 3121
imp 3122 89
imp 3123 104
imp 3111 3124
all 3125
* 283 512
s 3127
= 169 3128
imp 3129 89
all 3130
imp 3131 89
* 1 3128
+ 3133 17
= 519 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3132 3139
imp 3140 89
= 7 3128
imp 3142 89
all 3143
imp 3144 89
+ 3133 5
= 519 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 104
imp 3141 3154
all 3155
all 3156
= 690 462
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 460 3162
imp 3163 89
= 690 617
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 616 3169
imp 3170 89
imp 3171 104
imp 3164 3172
all 3173
all 3174
all 3175
spec 630 112 1341
spec 3176 17 3177
spec 3157 0 3178
spec 3126 1 3179
spec 3096 0 3180
mp 3054 3181 1341
mp 3070 3182 1341
intro 3183
intro 3184
gen 3185
mp 3057 3058 3186
imp 1269 89
all 3188
imp 528 89
all 3190
imp 3191 89
= 690 318
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 307 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
all 3202
spec 335 127 1341
spec 3203 112 3204
spec 3192 5 3205
+ 1 0
= 5 3207
subst 1442 5 3207 1341 1444
= 3207 0
refl 1
law 3211
subst 1218 1 0 1341 3212
add0 0
law 3214
subst 3210 0 1 3213 3215
subst 191 3207 5 3209 3216
intro 3217
+ 5 0
s 3219
+ 3220 1
= 3221 1271
imp 3222 89
all 3223
imp 3224 89
+ 1276 3219
= 512 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3225 3231
imp 3232 89
= 169 1271
imp 3234 89
all 3235
imp 3236 89
+ 1276 17
= 512 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3237 3243
imp 3244 89
* 796 512
s 3246
= 665 3247
imp 3248 89
all 3249
imp 3250 89
* 1 3247
+ 3252 112
= 519 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3251 3258
imp 3259 89
= 7 3247
imp 3261 89
all 3262
imp 3263 89
+ 3252 5
= 519 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3264 3270
imp 3271 89
imp 3272 1644
imp 3260 3273
* 992 519
s 3275
= 169 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 17
= 690 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
= 7 3276
imp 3290 89
all 3291
imp 3292 89
+ 3281 5
= 690 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 104
imp 3289 3302
all 3303
* 283 690
s 3305
= 169 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 17
= 904 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
= 7 3306
imp 3320 89
all 3321
imp 3322 89
+ 3311 5
= 904 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
imp 3323 3329
imp 3330 89
imp 3331 104
imp 3319 3332
all 3333
all 3334
= 1095 462
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 460 3340
imp 3341 89
= 1095 617
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 616 3347
imp 3348 89
imp 3349 104
imp 3342 3350
all 3351
all 3352
all 3353
spec 630 364 1341
spec 3354 127 3355
spec 3335 168 3356
spec 3304 5 3357
spec 3274 3207 3358
mp 3245 3359 1341
= 216 1106
imp 3361 89
all 3362
imp 3363 89
+ 1111 0
= 690 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3364 3370
imp 3371 89
= 562 364
imp 3373 89
all 3374
imp 3375 89
* 561 690
s 3377
= 216 3378
imp 3379 89
all 3380
imp 3381 89
* 1 3378
+ 3383 0
= 904 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3382 3389
imp 3390 89
* 561 512
s 3392
= 7 3393
imp 3394 89
all 3395
imp 3396 89
* 1 3393
+ 3398 5
= 519 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3397 3404
imp 3405 89
= 3221 3247
imp 3407 89
all 3408
imp 3409 89
+ 3252 3219
= 519 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3410 3416
imp 3417 89
imp 3406 3418
imp 3391 3419
imp 3376 3420
= 1220 512
imp 3422 89
all 3423
imp 3424 89
* 563 904
s 3426
= 169 3427
imp 3428 89
all 3429
imp 3430 89
* 1 3427
+ 3432 17
= 1095 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3431 3438
imp 3439 89
* 563 519
s 3441
= 7 3442
imp 3443 89
all 3444
imp 3445 89
* 1 3442
+ 3447 5
= 690 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3446 3453
imp 3454 89
= 1066 3276
imp 3456 89
all 3457
imp 3458 89
+ 3281 1064
= 690 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3459 3465
imp 3466 89
imp 3455 3467
imp 3440 3468
imp 3425 3469
all 3470
= 665 519
imp 3472 89
all 3473
imp 3474 89
* 283 1095
s 3476
= 169 3477
imp 3478 89
all 3479
imp 3480 89
* 1 3477
+ 3482 17
= 1047 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3481 3488
imp 3489 89
* 1067 690
s 3491
= 1066 3492
imp 3493 89
all 3494
imp 3495 89
* 1 3492
+ 3497 1064
= 904 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
imp 3331 3505
imp 3490 3506
imp 3475 3507
all 3508
all 3509
spec 3510 17 1341
spec 3471 0 3511
spec 3421 1 3512
mp 1256 3513 1341
= 7 364
imp 3515 89
all 3516
imp 3517 89
* 6 690
s 3519
= 216 3520
imp 3521 89
all 3522
imp 3523 89
* 1 3520
+ 3525 0
= 904 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3524 3531
imp 3532 89
imp 3518 3533
spec 3534 17 1341
mp 1256 3535 1341
mp 3372 3514 3536
mp 1269 3537 1341
mp 3233 3360 3538
mp 3208 3218 3539
intro 3540
= 113 127
imp 3542 89
all 3543
imp 3544 89
= 128 364
imp 3546 89
all 3547
imp 3548 89
imp 3406 191
imp 3549 3550
spec 3551 1 1341
= 113 283
imp 3553 89
all 3554
imp 3555 89
= 128 561
imp 3557 89
all 3558
imp 3559 89
= 562 5
imp 3561 89
all 3562
imp 3563 89
imp 3564 635
imp 3560 3565
+ 364 1
= 3567 17
imp 3568 89
all 3569
imp 3570 89
= 3567 5
imp 3572 89
all 3573
imp 3574 89
imp 108 3575
imp 3571 3576
all 3577
spec 125 17 1341
spec 3578 168 3579
spec 3566 112 3580
spec 102 17 1341
mp 3556 3581 3582
mp 1256 3583 1341
mp 3545 3552 3584
mp 1269 3585 1341
mp 191 3541 3586
mp 1441 1341 3587
intro 3588
gen 3589
mp 3189 3206 3590
intro 3591
dne 3592
intro 3593
intro 3594
gen 3595
intro 3596
gen 3597
mp 3035 3187 3598
intro 3599
intro 3600
intro 3601
gen 3602
gen 3603
gen 3604
gen 3605
gen 3606
mp 1334 3015 3607
intro 3608
mp 1337 1342 3609
intro 3610
mp 1340 1341 3611
mp 1025 3612 1341
intro 3613
intro 3614
* 563 127
s 3616
+ 3617 1
= 3618 994
imp 3619 89
all 3620
imp 3621 89
+ 999 3616
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3622 3628
imp 3629 89
imp 3630 89
imp 991 3631
imp 3632 89
imp 3633 89
imp 733 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
= 169 1868
imp 3643 89
all 3644
imp 3645 89
imp 3646 757
all 3647
all 3648
s 788
* 3650 5
s 3651
= 562 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 127
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
imp 3665 89
imp 3649 3666
imp 3667 89
imp 3668 89
imp 733 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
= 665 3652
imp 3678 89
all 3679
imp 3680 89
+ 3657 112
= 17 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3681 3687
imp 3688 89
imp 3689 89
imp 3649 3690
imp 3691 89
imp 3692 89
imp 733 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 104
imp 3677 3702
= 169 1904
imp 3704 89
all 3705
imp 3706 89
imp 3707 757
all 3708
all 3709
* 2137 5
s 3711
= 562 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 127
= 17 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
imp 3725 89
imp 3710 3726
imp 3727 89
imp 3728 89
imp 733 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
= 665 3712
imp 3738 89
all 3739
imp 3740 89
+ 3717 112
= 17 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3741 3747
imp 3748 89
imp 3749 89
imp 3710 3750
imp 3751 89
imp 3752 89
imp 733 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 104
imp 3737 3762
all 3763
spec 896 168 1341
spec 3764 1 3765
spec 3703 738 3766
mp 1019 3767 1341
= 169 690
imp 3769 89
all 3770
imp 3771 89
imp 3772 757
all 3773
all 3774
* 788 5
s 3776
= 665 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 112
= 17 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
imp 3790 89
imp 3775 3791
imp 3792 89
imp 3793 89
imp 733 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
* 788 112
s 3803
+ 3804 1
= 3805 3652
imp 3806 89
all 3807
imp 3808 89
+ 3657 3803
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 3817 89
imp 3649 3818
imp 3819 89
imp 3820 89
imp 733 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3802 3829
spec 982 17 1341
spec 3830 5 3831
mp 892 3832 1341
mp 3642 3768 3833
intro 3834
intro 3835
gen 3836
gen 3837
gen 3838
mp 1025 3615 3839
intro 3840
* 788 364
s 3842
+ 3843 1
= 3844 3652
imp 3845 89
all 3846
imp 3847 89
+ 3657 3842
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3848 3854
imp 3855 89
imp 3856 89
imp 3649 3857
imp 3858 89
imp 3859 89
imp 733 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
= 7 381
imp 3869 89
all 3870
imp 3871 89
* 1 381
+ 3873 5
= 512 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3872 3879
imp 3880 89
imp 3881 325
imp 3646 3882
all 3883
all 3884
imp 3885 89
imp 3856 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 528 325
imp 3707 3894
all 3895
all 3896
imp 3897 89
imp 3749 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
* 283 17
= 904 692
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 689 3912
imp 3913 89
imp 3914 325
imp 683 3915
all 3916
all 3917
imp 3918 89
imp 679 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
all 3927
all 3928
spec 715 5 1341
spec 3929 1 3930
spec 713 283 3931
spec 3906 3907 3932
* 984 512
s 3934
+ 3935 1
= 3936 3712
imp 3937 89
all 3938
imp 3939 89
+ 3717 3934
= 17 3941
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 3940 3946
imp 3947 89
imp 3948 89
imp 3710 3949
imp 3950 89
imp 3951 89
imp 733 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
= 169 2080
imp 3961 89
all 3962
imp 3963 89
imp 3964 757
all 3965
all 3966
* 1868 519
s 3968
+ 3969 1
* 2165 5
s 3971
= 3970 3972
imp 3973 89
all 3974
imp 3975 89
* 1 3972
+ 3977 3968
= 17 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3976 3983
imp 3984 89
imp 3985 89
imp 3967 3986
imp 3987 89
imp 3988 89
imp 733 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
= 112 726
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 724 4002
imp 4003 89
= 364 318
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 307 4009
imp 4010 89
= 364 749
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 747 4016
imp 4017 89
imp 4011 4018
imp 3707 4019
all 4020
all 4021
= 112 3941
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 3940 4027
imp 4028 89
imp 4029 89
imp 4022 4030
imp 4031 89
imp 4032 89
imp 4004 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
spec 3995 5 1341
spec 4036 1 1341
= 718 3041
imp 4041 89
all 4042
imp 4043 89
+ 3046 51
= 127 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
= 216 788
imp 4053 89
all 4054
imp 4055 89
= 216 984
imp 4057 89
all 4058
imp 4059 89
= 7 1292
imp 4061 89
all 4062
imp 4063 89
+ 1297 5
= 112 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4064 4070
imp 4071 89
imp 3094 4072
imp 4060 4073
spec 3884 0 1341
spec 4074 51 4075
spec 220 364 1341
mp 4056 4076 4077
mp 4052 4078 1341
mp 733 1341 4079
= 5 519
imp 4081 89
* 741 364
s 4083
= 740 4084
imp 4085 89
all 4086
imp 4087 89
* 1 4084
+ 4089 738
= 512 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 4088 4095
imp 4096 89
+ 741 1
= 4098 1868
imp 4099 89
all 4100
imp 4101 89
+ 1067 1
= 4103 1904
imp 4104 89
all 4105
imp 4106 89
* 1067 512
s 4108
= 7 4109
imp 4110 89
all 4111
imp 4112 89
* 1 4109
+ 4114 5
= 519 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4113 4120
imp 4121 89
* 1067 127
s 4123
= 7 4124
imp 4125 89
all 4126
imp 4127 89
* 1 4124
+ 4129 5
= 364 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4128 4135
imp 4136 89
imp 4122 4137
imp 4107 4138
imp 699 3881
imp 3964 4140
all 4141
spec 4142 6 1341
spec 4139 58 4143
= 665 5
imp 4145 89
all 4146
imp 4147 89
= 4103 6
imp 4149 89
all 4150
imp 4151 89
imp 4148 4152
spec 175 6 1341
spec 4153 519 4154
mp 3772 4155 1341
mp 4102 4144 4156
= 665 904
imp 4158 89
all 4159
imp 4160 89
* 283 5
s 4162
+ 4163 1
= 4164 4109
imp 4165 89
all 4166
imp 4167 89
+ 4114 4162
= 519 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 3153 4176
imp 4161 4177
= 169 1095
imp 4179 89
all 4180
imp 4181 89
* 741 519
s 4183
= 740 4184
imp 4185 89
all 4186
imp 4187 89
* 1 4184
+ 4189 738
= 690 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4188 4195
imp 4196 89
imp 699 4197
imp 4182 4198
all 4199
spec 4200 5 1341
spec 4178 1 4201
mp 3772 4202 1341
all 4142
= 169 2942
imp 4205 89
all 4206
imp 4207 89
imp 4208 914
all 4209
all 4210
= 665 1904
imp 4212 89
all 4213
imp 4214 89
imp 624 3153
imp 4215 4216
imp 4211 4217
s 1054
= 169 4219
imp 4220 89
all 4221
imp 4222 89
* 168 904
s 4224
= 7 4225
imp 4226 89
all 4227
imp 4228 89
* 1 4225
+ 4230 5
= 1095 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4229 4236
imp 4237 89
imp 4238 699
imp 4223 4239
all 4240
all 4241
imp 3881 699
imp 3964 4243
imp 4242 4244
all 4245
* 168 1095
s 4247
= 7 4248
imp 4249 89
all 4250
imp 4251 89
* 1 4248
+ 4253 5
= 1047 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4252 4259
imp 4260 89
imp 4261 913
imp 511 4262
all 4263
all 4264
imp 528 913
imp 921 4266
imp 4265 4267
all 4268
all 4269
* 168 1047
s 4271
= 7 4272
imp 4273 89
all 4274
imp 4275 89
* 1 4272
+ 4277 5
= 1054 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4276 4283
imp 4284 89
= 1095 521
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 518 4290
imp 4291 89
imp 4285 4292
imp 511 4293
all 4294
all 4295
= 690 643
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 641 4301
imp 4302 89
imp 4303 4238
imp 921 4304
imp 4296 4305
all 4306
all 4307
all 4308
imp 1809 528
imp 511 4310
all 4311
all 4312
imp 928 4261
imp 921 4314
imp 4313 4315
all 4316
all 4317
all 4318
all 4319
= 1037 906
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 903 4325
imp 4326 89
imp 4327 528
imp 511 4328
all 4329
all 4330
= 1054 521
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 518 4336
imp 4337 89
imp 928 4338
imp 921 4339
imp 4331 4340
all 4341
all 4342
all 4343
all 4344
all 4345
spec 937 364 1341
spec 4346 127 4347
spec 4320 112 4348
spec 4309 17 4349
spec 4270 984 4350
spec 4246 5 4351
spec 4218 1 4352
mp 4204 4353 1341
mp 3646 4354 1341
mp 325 4355 1341
mp 3881 4203 4356
mp 4097 4157 4357
intro 4358
= 25 690
imp 4360 89
all 4361
imp 4362 89
imp 1644 89
imp 4364 4148
imp 121 4365
spec 210 5 1341
spec 4366 519 4367
= 665 6
imp 4369 89
all 4370
imp 4371 89
imp 4372 121
spec 252 5 1341
spec 4373 519 4374
mp 3646 4375 1341
mp 4363 4368 4376
mp 4082 4377 1341
mp 3772 4359 4378
mp 756 1341 4379
intro 4380
* 6 17
s 4382
+ 4383 1
s 6
* 4385 127
s 4386
= 4384 4387
imp 4388 89
all 4389
imp 4390 89
* 1 4387
+ 4392 4382
= 364 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4391 4398
imp 4399 89
subst 1442 5 519 1341 1444
* 1904 5
s 4402
+ 4403 1
* 2196 127
s 4405
= 4404 4406
imp 4407 89
all 4408
imp 4409 89
* 1 4406
+ 4411 4402
= 364 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
* 1868 112
s 4420
= 7 4421
imp 4422 89
all 4423
imp 4424 89
* 1 4421
+ 4426 5
= 127 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4425 4432
imp 4433 89
= 1833 4421
imp 4435 89
all 4436
imp 4437 89
+ 4426 519
= 127 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4438 4444
imp 4445 89
* 1904 127
s 4447
= 1869 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 690
= 364 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
= 7 4448
imp 4462 89
all 4463
imp 4464 89
+ 4453 5
= 364 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4465 4471
imp 4472 89
imp 4473 1972
imp 4461 4474
* 2080 364
s 4476
= 169 4477
imp 4478 89
all 4479
imp 4480 89
* 1 4477
+ 4482 17
= 512 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4481 4488
imp 4489 89
= 7 4477
imp 4491 89
all 4492
imp 4493 89
+ 4482 5
= 512 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4502 104
imp 4490 4503
all 4504
spec 3157 519 3178
spec 4505 512 4506
spec 4475 1 4507
* 1868 364
s 4509
= 1833 4510
imp 4511 89
all 4512
imp 4513 89
* 1 4510
+ 4515 519
= 512 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4514 4521
imp 4522 89
= 1869 1868
imp 4524 89
all 4525
imp 4526 89
= 1905 1904
imp 4528 89
all 4529
imp 4530 89
* 1904 512
s 4532
= 7 4533
imp 4534 89
all 4535
imp 4536 89
* 1 4533
+ 4538 5
= 519 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4537 4544
imp 4545 89
imp 4546 4473
imp 4531 4547
spec 4142 519 1341
spec 4548 512 4549
spec 92 984 1341
mp 4527 4550 4551
mp 4523 4552 1341
mp 4446 4508 4553
= 169 425
imp 4555 89
all 4556
imp 4557 89
* 1 425
+ 4559 17
= 364 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4558 4565
imp 4566 89
subst 4567 5 519 1341 1341
mp 4434 4554 4568
subst 4419 512 1 4569 1341
subst 4400 519 5 4401 4570
mp 756 1341 4571
intro 4572
mp 4082 4381 4573
intro 4574
dne 4575
intro 4576
intro 4577
gen 4578
gen 4579
mp 3649 1341 4580
mp 3856 4581 1341
intro 4582
mp 3859 4080 4583
intro 4584
mp 3862 4040 4585
intro 4586
mp 4038 4039 4587
intro 4588
intro 4589
mp 3885 1341 1341
intro 4591
intro 4592
mp 3887 1341 4593
intro 4594
dne 4595
mp 3885 4590 4596
intro 4597
mp 3856 1341 1341
intro 4599
intro 4600
mp 3887 1341 4601
intro 4602
dne 4603
mp 3856 4598 4604
intro 4605
mp 3888 4606 1341
mp 3997 1341 4607
intro 4608
gen 4609
mp 3890 1341 4610
intro 4611
dne 4612
mp 3960 1341 4613
intro 4614
gen 4615
mp 3893 3933 4616
intro 4617
dne 4618
intro 4619
mp 679 1341 1341
intro 4621
intro 4622
mp 943 1341 4623
intro 4624
dne 4625
mp 679 4620 4626
intro 4627
mp 941 1341 1341
intro 4629
intro 4630
mp 943 1341 4631
intro 4632
dne 4633
mp 941 4628 4634
intro 4635
mp 944 1341 1341
intro 4637
intro 4638
mp 946 1341 4639
intro 4640
dne 4641
mp 944 4636 4642
intro 4643
mp 733 1341 1341
intro 4645
intro 4646
mp 946 1341 4647
intro 4648
dne 4649
mp 733 4644 4650
intro 4651
mp 947 4652 1341
mp 3868 1341 4653
intro 4654
gen 4655
mp 949 1341 4656
intro 4657
dne 4658
mp 3642 1341 4659
intro 4660
gen 4661
mp 952 1341 4662
intro 4663
dne 4664
intro 4665
gen 4666
gen 4667
mp 983 3841 4668
intro 4669
imp 1119 89
all 4671
imp 913 89
all 4673
imp 4674 89
= 1095 318
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 307 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
all 4685
spec 335 512 1341
spec 4686 364 4687
spec 4675 5 4688
= 7 3378
imp 4690 89
all 4691
imp 4692 89
+ 3383 5
= 904 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4693 4699
imp 4700 89
= 169 384
imp 4702 89
all 4703
imp 4704 89
+ 1261 17
= 512 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4705 4711
imp 4712 89
= 169 3393
imp 4714 89
all 4715
imp 4716 89
+ 3398 17
= 519 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4717 4723
imp 4724 89
imp 3406 104
imp 4725 4726
= 169 3442
imp 4728 89
all 4729
imp 4730 89
+ 3447 17
= 690 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4731 4737
imp 4738 89
imp 3455 104
imp 4739 4740
all 4741
spec 3335 17 3356
spec 4742 1 4743
spec 4727 5 4744
imp 4701 3406
imp 3376 4746
imp 683 4239
all 4748
spec 4749 17 1341
spec 4747 1 4750
mp 1256 4751 1341
mp 1119 4752 1341
mp 1269 4745 4753
mp 4713 4754 1341
subst 4701 1 5 4755 1341
mp 1213 1341 4756
intro 4757
gen 4758
mp 4672 4689 4759
intro 4760
dne 4761
intro 4762
intro 4763
intro 4764
gen 4765
gen 4766
gen 4767
gen 4768
gen 4769
gen 4770
gen 4771
mp 938 4670 4772
intro 4773
= 562 994
imp 4775 89
all 4776
imp 4777 89
+ 999 127
= 17 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4778 4784
imp 4785 89
imp 4786 89
imp 991 4787
imp 4788 89
imp 4789 89
imp 733 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 1019 104
imp 4798 4799
all 4800
all 4801
imp 896 4802
all 4803
= 562 720
imp 4805 89
all 4806
imp 4807 89
+ 725 127
= 17 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4808 4814
imp 4815 89
imp 4816 89
imp 760 4817
imp 4818 89
imp 4819 89
imp 733 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 784 104
imp 4828 4829
all 4830
all 4831
ind 896
spec 786 1 1341
mp 784 4834 1341
subst 1218 1 51 4835 3212
spec 786 5 1341
mp 4828 4837 1341
subst 1644 51 1 4836 4838
intro 4839
intro 4840
gen 4841
gen 4842
mp 4832 4833 4843
= 17 288
imp 4845 89
imp 3802 4846
imp 4847 89
imp 4848 89
all 4849
= 169 904
imp 4851 89
all 4852
imp 4853 89
imp 4854 757
all 4855
all 4856
* 984 5
s 4858
= 665 4859
imp 4860 89
all 4861
imp 4862 89
* 1 4859
+ 4864 112
= 17 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4863 4870
imp 4871 89
imp 4872 89
imp 4857 4873
imp 4874 89
imp 4875 89
imp 733 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
= 5 571
imp 4885 89
imp 4884 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 3701 4891
spec 867 17 1341
spec 4892 5 4893
mp 4798 4894 1341
= 17 571
imp 4896 89
imp 4884 4897
imp 4898 89
imp 4899 89
all 4900
imp 4182 757
all 4902
all 4903
* 1868 5
s 4905
= 665 4906
imp 4907 89
all 4908
imp 4909 89
* 1 4906
+ 4911 112
= 17 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
imp 4919 89
imp 4904 4920
imp 4921 89
imp 4922 89
imp 733 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
* 563 1
= 5 4932
imp 4933 89
imp 4931 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 3761 4939
spec 867 112 1341
spec 4940 5 4941
mp 3677 4942 1341
* 563 17
= 4944 1
= 1 112
mp 4896 1341 1341
intro 4947
intro 4948
mp 4898 1341 4949
intro 4950
dne 4951
refl 17
law 4953
subst 4946 17 571 4952 4954
= 4944 4932
= 562 4859
imp 4957 89
all 4958
imp 4959 89
+ 4864 127
= 17 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4960 4966
imp 4967 89
imp 4968 89
imp 4857 4969
imp 4970 89
imp 4971 89
imp 733 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
= 1220 4906
imp 4981 89
all 4982
imp 4983 89
+ 4911 364
= 17 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4984 4990
imp 4991 89
imp 4992 89
imp 4904 4993
imp 4994 89
imp 4995 89
imp 733 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 4931 1644
imp 5004 5005
= 169 1047
imp 5007 89
all 5008
imp 5009 89
imp 5010 757
all 5011
all 5012
= 562 4403
imp 5014 89
all 5015
imp 5016 89
* 1 4403
+ 5018 127
= 17 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5017 5024
imp 5025 89
imp 5026 89
imp 5013 5027
imp 5028 89
imp 5029 89
imp 733 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
= 665 4403
imp 5039 89
all 5040
imp 5041 89
+ 5018 112
= 17 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5042 5048
imp 5049 89
imp 5050 89
imp 5013 5051
imp 5052 89
imp 5053 89
imp 733 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 104
imp 5038 5063
all 5064
spec 5065 5 1341
spec 5006 1 5066
= 112 568
imp 5068 89
imp 4980 5069
mp 4980 1341 1341
intro 5071
intro 5072
mp 5070 1341 5073
intro 5074
dne 5075
mp 4980 5067 5076
mp 4884 1341 1341
intro 5078
intro 5079
mp 4898 1341 5080
intro 5081
dne 5082
mp 4884 5077 5083
refl 568
law 5085
subst 4956 5 1 5084 5086
subst 4945 571 17 4955 5087
mp 5068 1341 1341
intro 5089
intro 5090
mp 5070 1341 5091
intro 5092
dne 5093
subst 2801 568 17 5088 5094
mp 1937 1341 5095
intro 5096
gen 5097
mp 4901 4943 5098
intro 5099
dne 5100
mp 37 1341 5101
intro 5102
gen 5103
mp 4850 4895 5104
intro 5105
dne 5106
intro 5107
intro 5108
gen 5109
gen 5110
intro 5111
gen 5112
mp 4804 4844 5113
mp 897 4774 5114
intro 5115
imp 4850 89
= 112 571
imp 5118 89
imp 4884 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
s 4944
= 7 5125
imp 5126 89
all 5127
imp 5128 89
* 1 5125
+ 5130 5
= 112 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5129 5136
imp 5137 89
imp 5138 89
all 5139
imp 4011 89
all 5141
imp 5142 89
all 5143
spec 335 5 1341
spec 5144 1 5145
spec 333 112 5146
= 127 4932
imp 5148 89
imp 4931 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
spec 5152 1 1341
= 127 726
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 724 5160
imp 5161 89
= 512 318
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 307 5167
imp 5168 89
= 512 749
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 747 5174
imp 5175 89
imp 5169 5176
imp 3772 5177
all 5178
all 5179
= 169 3777
imp 5181 89
all 5182
imp 5183 89
+ 3782 17
= 127 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5184 5190
imp 5191 89
imp 5192 89
imp 5180 5193
imp 5194 89
imp 5195 89
imp 5162 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
spec 4882 17 1341
= 718 1292
imp 5203 89
all 5204
imp 5205 89
+ 1297 51
= 112 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5206 5212
imp 5213 89
= 740 3017
imp 5215 89
all 5216
imp 5217 89
+ 3022 738
= 364 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5218 5224
imp 5225 89
imp 928 5226
imp 827 5227
all 5228
all 5229
imp 5230 5139
imp 5231 89
imp 5232 89
imp 5214 5233
imp 5234 89
spec 5199 5 1341
mp 5214 1341 1341
= 665 1868
imp 5238 89
all 5239
imp 5240 89
= 4164 1271
imp 5242 89
all 5243
imp 5244 89
+ 1276 4162
= 512 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5245 5251
imp 5252 89
imp 1269 5253
imp 5241 5254
* 741 512
s 5256
= 740 5257
imp 5258 89
all 5259
imp 5260 89
* 1 5257
+ 5262 738
= 519 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5261 5268
imp 5269 89
imp 528 5270
imp 3707 5271
all 5272
spec 5273 5 1341
spec 5255 1 5274
= 665 690
imp 5276 89
all 5277
imp 5278 89
imp 1993 4148
imp 5279 5280
= 562 17
imp 5282 89
all 5283
imp 5284 89
imp 108 3564
imp 5285 5286
all 5287
spec 125 6 1341
spec 5288 512 5289
spec 5281 788 5290
mp 827 5291 1341
mp 1984 5292 2011
mp 988 5275 5293
mp 928 5294 1341
intro 5295
intro 5296
gen 5297
gen 5298
mp 5230 1341 5299
mp 5138 5300 1341
intro 5301
mp 5232 5237 5302
intro 5303
mp 5235 5236 5304
intro 5305
mp 5201 5202 5306
intro 5307
mp 4884 1341 5308
+ 832 1
* 992 17
s 5311
= 5310 5312
imp 5313 89
all 5314
imp 5315 89
* 1 5312
+ 5317 831
= 112 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5316 5323
imp 5324 89
= 562 5312
imp 5326 89
all 5327
imp 5328 89
+ 5317 127
= 112 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5329 5335
imp 5336 89
* 3650 112
s 5338
= 1220 5339
imp 5340 89
all 5341
imp 5342 89
* 1 5339
+ 5344 364
= 127 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5343 5350
imp 5351 89
= 7 5339
imp 5353 89
all 5354
imp 5355 89
+ 5344 5
= 127 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
imp 5364 2801
imp 5352 5365
* 2137 127
s 5367
= 169 5368
imp 5369 89
all 5370
imp 5371 89
* 1 5368
+ 5373 17
= 364 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5372 5379
imp 5380 89
= 7 5368
imp 5382 89
all 5383
imp 5384 89
+ 5373 5
= 364 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5385 5391
imp 5392 89
imp 5393 104
imp 5381 5394
all 5395
imp 1269 104
imp 4713 5397
all 5398
all 5399
= 519 462
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 460 5405
imp 5406 89
= 519 617
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 616 5412
imp 5413 89
imp 5414 104
imp 5407 5415
all 5416
all 5417
all 5418
spec 630 17 1341
spec 5419 5 5420
spec 5400 561 5421
spec 5396 112 5422
spec 5366 571 5423
mp 5337 5424 1341
= 1220 563
imp 5426 89
all 5427
imp 5428 89
= 1464 788
imp 5430 89
all 5431
imp 5432 89
= 7 3804
imp 5434 89
all 5435
imp 5436 89
* 1 3804
+ 5438 5
= 127 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5437 5444
imp 5445 89
+ 3777 1
= 5447 5339
imp 5448 89
all 5449
imp 5450 89
+ 5344 3776
= 127 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5451 5457
imp 5458 89
imp 5446 5459
imp 5433 5460
imp 988 5227
all 5462
spec 5463 127 1341
spec 5461 1 5464
spec 92 561 1341
mp 5429 5465 5466
mp 5138 5467 1341
mp 5325 5425 5468
mp 5118 5309 5469
intro 5470
mp 5121 5155 5471
intro 5472
mp 5154 1341 5473
intro 5474
gen 5475
mp 5140 5147 5476
intro 5477
dne 5478
intro 5479
mp 811 1341 1341
intro 5481
intro 5482
mp 813 1341 5483
intro 5484
dne 5485
mp 811 5480 5486
intro 5487
mp 795 1341 1341
intro 5489
intro 5490
mp 813 1341 5491
intro 5492
dne 5493
mp 795 5488 5494
intro 5495
mp 814 1341 1341
intro 5497
intro 5498
mp 816 1341 5499
intro 5500
dne 5501
mp 814 5496 5502
intro 5503
mp 816 1341 4647
intro 5505
dne 5506
mp 733 5504 5507
intro 5508
mp 817 5509 1341
mp 5124 1341 5510
intro 5511
gen 5512
mp 819 1341 5513
intro 5514
dne 5515
mp 5117 1341 5516
intro 5517
gen 5518
mp 822 1341 5519
intro 5520
dne 5521
intro 5522
gen 5523
gen 5524
mp 868 5116 5525
intro 5526
= 5 51
= 17 51
= 562 1292
imp 5530 89
all 5531
imp 5532 89
+ 1297 127
= 112 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5533 5539
imp 5540 89
= 112 1
imp 4072 5542
imp 5541 5543
= 169 3041
imp 5545 89
all 5546
imp 5547 89
+ 3046 17
= 127 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5548 5554
imp 5555 89
imp 3054 104
imp 5556 5557
all 5558
= 512 462
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 460 5564
imp 5565 89
= 512 617
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 616 5571
imp 5572 89
imp 5573 104
imp 5566 5574
all 5575
all 5576
all 5577
spec 630 5 1341
spec 5578 1 5579
spec 628 0 5580
spec 5559 17 5581
spec 5544 51 5582
mp 772 5583 1341
mp 733 5584 1341
intro 5585
mp 772 1341 1341
intro 5587
intro 5588
mp 774 1341 5589
intro 5590
dne 5591
mp 772 5586 5592
intro 5593
mp 760 1341 1341
intro 5595
intro 5596
mp 774 1341 5597
intro 5598
dne 5599
mp 760 5594 5600
intro 5601
mp 775 1341 1341
intro 5603
intro 5604
mp 777 1341 5605
intro 5606
dne 5607
mp 775 5602 5608
intro 5609
mp 777 1341 4647
intro 5611
dne 5612
mp 733 5610 5613
intro 5614
mp 778 5615 1341
mp 5529 1341 5616
intro 5617
gen 5618
mp 780 1341 5619
intro 5620
dne 5621
mp 5528 1341 5622
intro 5623
gen 5624
mp 783 1341 5625
intro 5626
dne 5627
intro 5628
gen 5629
mp 787 5527 5630
intro 5631
imp 363 268
imp 229 5633
all 5634
+ 364 17
+ 5636 1
= 5637 5
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5635 5642
imp 5643 89
imp 5644 89
imp 229 5645
imp 5646 89
imp 5647 89
all 5648
+ 512 112
+ 5650 1
= 5651 5
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 271 5656
imp 5657 89
imp 5658 89
imp 229 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
spec 281 113 1341
spec 5664 5 5665
imp 913 325
imp 827 5667
all 5668
all 5669
imp 5670 89
imp 880 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 699 650
imp 683 5680
all 5681
all 5682
imp 5683 89
all 5684
= 8 364
imp 5686 89
all 5687
imp 5688 89
imp 5689 268
imp 229 5690
all 5691
+ 512 1
= 5693 5
imp 5694 89
all 5695
imp 5696 89
imp 913 650
imp 827 5698
all 5699
all 5700
imp 5701 89
all 5702
imp 5703 89
imp 5697 5704
imp 5692 5705
imp 229 5706
= 1916 5
imp 5708 89
all 5709
imp 5710 89
imp 4238 650
imp 511 5712
all 5713
all 5714
imp 5715 89
all 5716
imp 5717 89
imp 5711 5718
imp 271 5719
imp 229 5720
all 5721
= 1047 521
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 518 5727
imp 5728 89
imp 5729 650
imp 511 5730
all 5731
all 5732
imp 5733 89
all 5734
imp 5735 89
imp 1993 5736
imp 271 5737
imp 229 5738
all 5739
all 5740
spec 663 127 1341
spec 5741 112 5742
spec 5722 17 5743
spec 5707 1 5744
mp 229 5745 1341
mp 5635 5746 1341
= 3567 5636
imp 5748 89
all 5749
imp 5750 89
= 5693 5650
imp 5752 89
all 5753
imp 5754 89
imp 5655 5697
imp 5755 5756
= 1916 17
imp 5758 89
all 5759
imp 5760 89
imp 108 5711
imp 5761 5762
all 5763
+ 127 5
spec 125 127 1341
spec 5764 5765 5766
spec 5757 1 5767
= 5765 5765
spec 5749 5 1341
refl 5765
law 5771
mp 5769 5770 5772
intro 5773
mp 5751 5768 5774
mp 5641 5775 1341
mp 3575 5747 5776
= 1220 3777
imp 5778 89
all 5779
imp 5780 89
+ 3782 364
= 17 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5781 5787
imp 5788 89
imp 4238 325
imp 3772 5790
all 5791
all 5792
imp 5793 89
imp 5789 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
* 563 112
s 5803
= 562 5804
imp 5805 89
all 5806
imp 5807 89
* 1 5804
+ 5809 127
= 5 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
= 127 3874
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 3872 5822
imp 5823 89
= 112 3874
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 3872 5829
imp 5830 89
imp 5824 5831
imp 827 5832
all 5833
all 5834
imp 5835 89
imp 5817 5836
imp 5837 89
imp 5838 89
all 5839
imp 5689 416
imp 229 5841
all 5842
= 8 512
imp 5844 89
all 5845
imp 5846 89
imp 5847 497
imp 229 5848
all 5849
* 788 127
s 5851
= 169 5852
imp 5853 89
all 5854
imp 5855 89
* 1 5852
+ 5857 17
= 5 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
= 364 521
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 518 5870
imp 5871 89
imp 5872 535
imp 3772 5873
all 5874
all 5875
imp 5876 89
imp 5865 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 264 5882
imp 5850 5883
imp 493 5884
imp 264 368
imp 229 5886
all 5887
= 5 4706
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 4705 5893
imp 5894 89
= 512 692
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 689 5900
imp 5901 89
= 112 692
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 689 5907
imp 5908 89
imp 5902 5909
imp 511 5910
all 5911
all 5912
imp 5913 89
imp 5895 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 363 5919
imp 5888 5920
imp 359 5921
all 5922
spec 551 1 1341
spec 550 5 5924
spec 5923 112 5925
spec 5885 17 5926
mp 225 5927 1341
mp 5843 5928 1341
= 5651 17
imp 5930 89
all 5931
imp 5932 89
= 113 5650
imp 5934 89
all 5935
imp 5936 89
+ 519 127
= 128 5938
imp 5939 89
all 5940
imp 5941 89
+ 5938 1
= 5943 5
imp 5944 89
all 5945
imp 5946 89
imp 5947 635
imp 5942 5948
spec 3578 5636 3579
spec 5949 5 5950
+ 17 364
= 5952 5636
spec 5935 364 1341
= 113 1184
spec 15 17 1341
spec 5955 364 5956
mp 5953 5954 5957
intro 5958
mp 5937 5951 5959
mp 5933 5960 1341
mp 117 5929 5961
= 1464 4859
imp 5963 89
all 5964
imp 5965 89
+ 4864 512
= 17 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5966 5972
imp 5973 89
imp 4261 325
imp 4854 5975
all 5976
all 5977
imp 5978 89
imp 5974 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
spec 5985 1 1341
imp 913 5831
imp 827 5989
all 5990
all 5991
imp 5992 89
imp 5817 5993
imp 5994 89
spec 5797 17 1341
mp 5817 1341 1341
= 364 3146
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 3145 6002
imp 6003 89
= 127 3146
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 3145 6009
imp 6010 89
imp 6004 6011
imp 5279 6012
= 364 692
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 689 6018
imp 6019 89
imp 5902 6020
imp 4854 6021
all 6022
spec 6023 5 1341
spec 6013 1 6024
mp 827 6025 1341
imp 1182 6004
imp 5279 6027
imp 4261 5902
imp 4854 6029
all 6030
spec 6031 5 1341
spec 6028 1 6032
mp 827 6033 1341
mp 913 6034 1341
mp 5824 6026 6035
intro 6036
intro 6037
gen 6038
gen 6039
mp 5992 5997 6040
intro 6041
mp 5995 5996 6042
intro 6043
mp 5799 5988 6044
intro 6045
intro 6046
mp 5835 1341 1341
intro 6048
intro 6049
mp 5837 1341 6050
intro 6051
dne 6052
mp 5835 6047 6053
intro 6054
intro 5997
intro 6056
mp 5837 1341 6057
intro 6058
dne 6059
mp 5817 6055 6060
intro 6061
mp 5838 6062 1341
mp 5987 1341 6063
intro 6064
gen 6065
mp 5840 5962 6066
intro 6067
dne 6068
mp 5802 1341 6069
intro 6070
gen 6071
mp 5685 5777 6072
intro 6073
dne 6074
intro 6075
mp 5641 1341 1341
intro 6077
intro 6078
mp 5643 1341 6079
intro 6080
dne 6081
mp 5641 6076 6082
intro 6083
mp 5635 1341 1341
intro 6085
intro 6086
mp 5643 1341 6087
intro 6088
dne 6089
mp 5635 6084 6090
intro 6091
mp 5644 1341 1341
intro 6093
intro 6094
mp 5646 1341 6095
intro 6096
dne 6097
mp 5644 6092 6098
intro 6099
mp 229 1341 1341
intro 6101
intro 6102
mp 5646 1341 6103
intro 6104
dne 6105
mp 229 6100 6106
intro 6107
mp 5647 6108 1341
mp 5679 1341 6109
intro 6110
gen 6111
mp 5649 5666 6112
intro 6113
dne 6114
gen 6115
gen 6116
gen 6117
gen 6118
mp 716 5632 6119
intro 6120
= 169 127
imp 6122 89
all 6123
imp 6124 89
imp 699 5831
imp 6125 6126
all 6127
all 6128
imp 6129 89
all 6130
imp 6131 89
imp 264 6132
all 6133
= 25 17
imp 6135 89
all 6136
imp 6137 89
spec 6133 5 1341
spec 92 5 1341
mp 6138 6139 6140
intro 6141
= 169 561
imp 6143 89
all 6144
imp 6145 89
imp 6146 6126
all 6147
all 6148
imp 6149 89
all 6150
imp 6151 89
imp 423 6152
imp 6133 6153
all 6154
imp 737 651
all 6156
all 6157
imp 6158 89
all 6159
imp 6160 89
imp 3039 6161
ind 6133
= 0 318
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 307 6168
imp 6169 89
imp 3881 6170
imp 737 6171
all 6172
all 6173
spec 6159 0 1341
= 169 17
imp 6176 89
all 6177
imp 6178 89
spec 181 5 1341
= 665 0
imp 6181 89
all 6182
imp 6183 89
imp 97 4148
imp 6184 6185
spec 5288 0 5289
spec 6186 5 6187
mp 737 6188 1341
spec 97 5 1341
mp 3039 6189 6190
mp 6179 6180 6191
intro 6192
dne 6193
intro 6194
intro 6195
gen 6196
gen 6197
mp 6174 6175 6198
intro 6199
intro 6200
mp 6162 6163 6201
mp 264 1341 1341
= 169 563
imp 6204 89
all 6205
imp 6206 89
imp 913 535
imp 6207 6208
all 6209
all 6210
imp 6211 89
all 6212
imp 6213 89
imp 3153 89
all 6215
imp 699 89
all 6217
imp 6218 89
= 904 318
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 307 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
all 6229
spec 335 364 1341
spec 6230 127 6231
spec 6219 5 6232
imp 4238 5909
imp 792 6234
all 6235
all 6236
imp 6237 89
all 6238
imp 6239 89
* 561 364
s 6241
= 169 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 17
= 5 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
imp 6020 5909
imp 683 6256
all 6257
all 6258
imp 6259 89
imp 6255 6260
imp 6261 89
imp 6262 89
all 6263
= 216 364
imp 6265 89
all 6266
imp 6267 89
= 59 512
imp 6269 89
all 6270
imp 6271 89
imp 5689 6272
imp 229 6273
all 6274
* 563 512
s 6276
= 169 6277
imp 6278 89
all 6279
imp 6280 89
* 1 6277
+ 6282 17
= 5 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6281 6288
imp 6289 89
= 512 906
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 903 6295
imp 6296 89
= 112 906
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 903 6302
imp 6303 89
imp 6297 6304
imp 827 6305
all 6306
all 6307
imp 6308 89
imp 6290 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 5689 6314
imp 6275 6315
imp 6268 6316
= 216 512
imp 6318 89
all 6319
imp 6320 89
= 59 519
imp 6322 89
all 6323
imp 6324 89
imp 264 6325
imp 229 6326
all 6327
= 5 1206
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 1205 6333
imp 6334 89
= 519 4231
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 4229 6340
imp 6341 89
= 112 4231
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 4229 6347
imp 6348 89
imp 6342 6349
imp 511 6350
all 6351
all 6352
imp 6353 89
imp 6335 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 5847 6359
imp 6328 6360
imp 6321 6361
all 6362
= 690 521
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 518 6368
imp 6369 89
imp 6370 535
imp 511 6371
all 6372
all 6373
imp 6374 89
imp 507 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 264 6380
imp 500 6381
imp 493 6382
all 6383
all 6384
spec 551 5 1341
spec 6385 112 6386
spec 6363 17 6387
spec 6317 1 6388
mp 359 6389 1341
= 8 519
imp 6391 89
all 6392
imp 6393 89
imp 6394 6272
imp 229 6395
spec 6396 1 1341
mp 229 6397 1341
= 128 512
imp 6399 89
all 6400
imp 6401 89
= 25 364
imp 6403 89
all 6404
imp 6405 89
imp 3575 108
imp 6406 6407
spec 125 1 1341
spec 124 112 6409
spec 6408 364 6410
mp 363 6411 1341
mp 6402 6412 1341
mp 5847 6398 6413
intro 6414
intro 6415
gen 6416
mp 371 6390 6417
= 1916 127
imp 6419 89
all 6420
imp 6421 89
imp 1993 108
imp 4363 6423
spec 124 512 6409
spec 6424 112 6425
* 561 519
s 6427
= 7 6428
imp 6429 89
all 6430
imp 6431 89
* 1 6428
+ 6433 5
= 690 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6432 6439
imp 6440 89
= 8 690
imp 6442 89
all 6443
imp 6444 89
imp 6441 6445
= 8 904
imp 6447 89
all 6448
imp 6449 89
imp 913 6450
all 6451
= 8 1095
imp 6453 89
all 6454
imp 6455 89
imp 4682 6456
all 6457
all 6458
spec 556 512 1341
spec 6459 364 6460
spec 6452 17 6461
spec 6446 1 6462
mp 3153 6463 1341
mp 6394 6426 6464
mp 6422 6465 1341
mp 363 6418 6466
imp 4261 6304
imp 988 6468
all 6469
all 6470
imp 6471 89
all 6472
imp 6473 89
spec 6472 1 1341
= 5 364
imp 6476 89
= 512 3324
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 3323 6482
imp 6483 89
= 127 3324
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 3323 6489
imp 6490 89
imp 6484 6491
imp 3475 6492
= 364 4231
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 4229 6498
imp 6499 89
imp 6342 6500
imp 3772 6501
all 6502
spec 6503 5 1341
spec 6493 1 6504
mp 683 6505 1341
= 7 3477
imp 6507 89
all 6508
imp 6509 89
+ 3482 5
= 1047 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 6510 6516
imp 6517 89
imp 6518 6484
imp 3475 6519
imp 4285 6342
imp 3772 6521
all 6522
spec 6523 5 1341
spec 6520 1 6524
mp 683 6525 1341
mp 4238 6526 1341
mp 6020 6506 6527
intro 6528
= 25 512
imp 6530 89
all 6531
imp 6532 89
spec 4366 364 4367
spec 4373 364 4374
mp 792 6535 1341
mp 6533 6534 6536
mp 6477 6537 1341
mp 683 6529 6538
mp 5909 1341 6539
intro 6540
= 169 3520
imp 6542 89
all 6543
imp 6544 89
+ 3525 17
= 127 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6545 6551
imp 6552 89
subst 1442 5 364 1341 1444
* 788 904
s 6555
= 7 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 5
= 1095 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
* 984 690
s 6570
= 7 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 5
= 127 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
= 562 6556
imp 6585 89
all 6586
imp 6587 89
+ 6561 127
= 1095 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6588 6594
imp 6595 89
* 984 1095
s 6597
= 1220 6598
imp 6599 89
all 6600
imp 6601 89
* 1 6598
+ 6603 364
= 1047 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6602 6609
imp 6610 89
= 7 6598
imp 6612 89
all 6613
imp 6614 89
+ 6603 5
= 1047 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
imp 6623 2801
imp 6611 6624
* 1868 1047
s 6626
= 169 6627
imp 6628 89
all 6629
imp 6630 89
* 1 6627
+ 6632 17
= 1054 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6631 6638
imp 6639 89
= 7 6627
imp 6641 89
all 6642
imp 6643 89
+ 6632 5
= 1054 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6644 6650
imp 6651 89
imp 6652 104
imp 6640 6653
all 6654
* 283 1054
s 6656
= 169 6657
imp 6658 89
all 6659
imp 6660 89
* 1 6657
+ 6662 17
= 1030 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6661 6668
imp 6669 89
= 7 6657
imp 6671 89
all 6672
imp 6673 89
+ 6662 5
= 1030 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6674 6680
imp 6681 89
imp 6682 104
imp 6670 6683
all 6684
all 6685
= 1037 462
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 460 6691
imp 6692 89
= 1037 617
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 616 6698
imp 6699 89
imp 6700 104
imp 6693 6701
all 6702
all 6703
all 6704
spec 630 904 1341
spec 6705 690 6706
spec 6686 364 6707
spec 6655 112 6708
spec 6625 1 6709
mp 6596 6710 1341
mp 6569 6711 1341
subst 6584 112 1 6712 1341
intro 6713
* 6 1095
s 6715
= 169 6716
imp 6717 89
all 6718
imp 6719 89
* 1 6716
+ 6721 17
= 1047 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6720 6727
imp 6728 89
subst 1944 364 5 6554 1951
subst 6729 5 364 6730 1341
mp 6569 6714 6731
subst 6553 364 5 6554 6732
mp 5909 1341 6733
intro 6734
mp 6477 6541 6735
intro 6736
dne 6737
intro 6738
intro 6739
gen 6740
gen 6741
mp 6237 6475 6742
intro 6743
intro 6744
mp 6259 1341 1341
intro 6746
intro 6747
mp 6261 1341 6748
intro 6749
dne 6750
mp 6259 6745 6751
intro 6752
mp 6255 1341 1341
intro 6754
intro 6755
mp 6261 1341 6756
intro 6757
dne 6758
mp 6255 6753 6759
intro 6760
mp 6262 6761 1341
mp 6474 1341 6762
intro 6763
gen 6764
mp 6264 6467 6765
intro 6766
dne 6767
mp 6240 1341 6768
intro 6769
gen 6770
mp 6216 6233 6771
intro 6772
dne 6773
mp 6214 1341 6774
intro 6775
gen 6776
mp 6131 6203 6777
intro 6778
dne 6779
intro 6780
= 25 168
imp 6782 89
all 6783
imp 6784 89
imp 186 108
imp 6785 6786
spec 124 193 6409
spec 6787 17 6788
spec 102 1 1341
mp 102 6789 6790
mp 423 6791 1341
mp 264 6781 6792
intro 6793
intro 6794
gen 6795
mp 6155 6202 6796
mp 6134 6142 6797
intro 6798
intro 6799
intro 6800
gen 6801
gen 6802
gen 6803
gen 6804
mp 664 6121 6805
intro 6806
+ 470 5
= 6808 364
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 616 6813
imp 6814 89
+ 470 17
= 6816 364
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 460 6821
imp 6822 89
= 665 6242
imp 6824 89
all 6825
imp 6826 89
* 6242 1
+ 6828 112
= 6829 512
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6827 6834
imp 6835 89
= 7 6242
imp 6837 89
all 6838
imp 6839 89
+ 6828 5
= 6841 512
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6840 6846
imp 6847 89
imp 6848 1644
imp 6836 6849
* 6277 1
+ 6851 17
= 6852 519
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6281 6857
imp 6858 89
= 7 6277
imp 6860 89
all 6861
imp 6862 89
+ 6851 5
= 6864 519
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6863 6869
imp 6870 89
imp 6871 104
imp 6859 6872
all 6873
= 587 690
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 586 6879
imp 6880 89
= 289 690
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 287 6886
imp 6887 89
imp 6888 104
imp 6881 6889
all 6890
all 6891
spec 606 127 1341
spec 6892 302 6893
spec 6874 5 6894
spec 6850 1 6895
+ 6247 5
= 512 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6840 6902
imp 6903 89
imp 6904 6848
* 514 1
+ 6906 5
= 6907 519
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 518 6912
imp 6913 89
imp 528 6914
all 6915
= 309 690
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 307 6921
imp 6922 89
imp 3199 6923
all 6924
all 6925
spec 611 127 1341
spec 6926 112 6927
spec 6916 17 6928
spec 6905 5 6929
mp 469 6930 1341
mp 6823 6896 6931
spec 6905 1 6929
mp 624 6933 1341
mp 6815 6932 6934
intro 6935
intro 6936
gen 6937
gen 6938
gen 6939
gen 6940
gen 6941
mp 631 6807 6942
intro 6943
mp 307 1341 1341
intro 6945
intro 6946
mp 324 1341 6947
intro 6948
dne 6949
mp 307 1341 6950
mp 322 1341 1341
intro 6952
intro 6953
mp 324 1341 6954
intro 6955
dne 6956
spec 6818 1 1341
* 428 5
+ 6959 17
= 6960 1
subst 1945 127 318 1341 1947
= 6960 42
= 470 461
spec 66 303 1341
spec 6964 1 6965
refl 309
law 6967
subst 6963 308 317 6966 6968
subst 6961 318 127 6962 6969
mp 310 6958 6970
intro 6971
mp 6820 1341 6972
intro 6973
gen 6974
mp 321 6957 6975
intro 6976
dne 6977
mp 313 6951 6978
intro 6979
intro 6980
gen 6981
gen 6982
gen 6983
gen 6984
mp 612 6944 6985
intro 6986
imp 573 89
all 6988
+ 568 17
= 569 6990
= 1953 1184
= 127 112
imp 6992 6993
+ 1 364
= 6995 13
= 364 5
imp 6996 6997
all 6998
spec 46 112 1341
spec 6999 17 7000
spec 6994 568 7001
+ 4944 127
= 7003 1
+ 4932 112
+ 4944 112
= 7005 7006
imp 264 1644
imp 121 7008
spec 214 5 1341
spec 7009 1 7010
= 665 563
imp 7012 89
all 7013
imp 7014 89
= 562 788
imp 7016 89
all 7017
imp 7018 89
+ 831 112
= 7020 512
+ 4932 127
= 7022 512
imp 7023 204
imp 7021 7024
imp 7019 7025
= 1220 984
imp 7027 89
all 7028
imp 7029 89
+ 3776 127
= 7031 519
* 788 1
+ 7033 364
= 7034 519
imp 7035 204
imp 7032 7036
imp 7030 7037
all 7038
= 1464 1868
imp 7040 89
all 7041
imp 7042 89
+ 4858 364
= 7044 690
* 984 1
+ 7046 17
= 7047 690
imp 7048 204
imp 7045 7049
imp 7043 7050
all 7051
all 7052
= 562 1904
imp 7054 89
all 7055
imp 7056 89
+ 4905 112
= 7058 904
* 1868 1
+ 7060 17
= 7061 904
imp 7062 204
imp 7059 7063
imp 7057 7064
all 7065
all 7066
all 7067
= 569 1095
= 572 1095
imp 7070 204
imp 7069 7071
imp 567 7072
all 7073
all 7074
all 7075
all 7076
spec 581 364 1341
spec 7077 127 7078
spec 7068 17 7079
spec 7053 112 7080
spec 7039 1 7081
spec 7026 5 7082
mp 7015 7083 1341
mp 573 7084 1341
mp 570 7085 1341
mp 108 7011 7086
= 1220 788
imp 7088 89
all 7089
imp 7090 89
= 7003 512
= 7005 512
imp 7093 264
imp 7092 7094
imp 7091 7095
= 1464 984
imp 7097 89
all 7098
imp 7099 89
+ 3776 364
= 7101 519
+ 7033 127
= 7103 519
imp 7104 204
imp 7102 7105
imp 7100 7106
all 7107
= 1833 1868
imp 7109 89
all 7110
imp 7111 89
+ 4858 512
= 7113 690
imp 7114 7049
imp 7112 7115
all 7116
all 7117
spec 7068 112 7079
spec 7118 17 7119
spec 7108 5 7120
spec 7096 1 7121
mp 567 7122 1341
mp 570 7123 1341
mp 573 7124 1341
mp 204 7087 7125
subst 1442 5 1 7126 1444
subst 1218 1 5 7127 3212
refl 6990
law 7129
subst 7007 5 1 7128 7130
= 1 7020
refl 572
law 7133
subst 7132 572 364 1341 7134
subst 2527 572 6990 7131 7135
subst 7004 364 6990 7136 1341
mp 6991 7002 7137
mp 1937 1341 7138
intro 7139
gen 7140
mp 6989 1341 7141
intro 7142
dne 7143
mp 37 1341 7144
intro 7145
gen 7146
mp 590 1341 7147
intro 7148
dne 7149
intro 7150
mp 598 1341 1341
intro 7152
intro 7153
mp 600 1341 7154
intro 7155
dne 7156
mp 598 7151 7157
intro 7158
mp 287 1341 1341
intro 7160
intro 7161
mp 600 1341 7162
intro 7163
dne 7164
mp 287 7159 7165
intro 7166
mp 601 7167 1341
intro 7168
mp 591 1341 1341
intro 7170
intro 7171
mp 593 1341 7172
intro 7173
dne 7174
mp 591 7169 7175
intro 7176
mp 586 1341 1341
intro 7178
intro 7179
mp 593 1341 7180
intro 7181
dne 7182
mp 586 7177 7183
intro 7184
mp 594 7185 1341
intro 7186
intro 7187
gen 7188
gen 7189
gen 7190
gen 7191
mp 607 6987 7192
intro 7193
s 7003
+ 7195 1
= 7196 7003
imp 7197 89
all 7198
imp 7199 89
spec 181 569 1341
+ 7020 1
= 7202 7003
imp 7203 89
all 7204
imp 7205 89
= 7196 7020
imp 7207 89
all 7208
imp 7209 89
+ 3803 364
s 7211
+ 7212 1
* 788 17
+ 7214 127
= 7213 7215
imp 7216 89
all 7217
imp 7218 89
+ 7215 1
= 7220 5
imp 7221 89
all 7222
imp 7223 89
= 7213 5
imp 7225 89
all 7226
imp 7227 89
imp 7224 7228
imp 7219 7229
* 984 127
+ 7231 512
s 7232
+ 7233 1
= 7234 17
imp 7235 89
all 7236
imp 7237 89
= 7234 5
imp 7239 89
all 7240
imp 7241 89
imp 108 7242
imp 7238 7243
all 7244
s 569
spec 125 7246 1341
spec 7245 572 7247
spec 7230 569 7248
+ 4944 563
+ 7250 1
= 7251 7020
imp 7252 89
all 7253
imp 7254 89
= 7196 7250
imp 7256 89
all 7257
imp 7258 89
+ 3803 788
= 7213 7260
imp 7261 89
all 7262
imp 7263 89
+ 7260 1
= 7265 5
imp 7266 89
all 7267
imp 7268 89
imp 7269 7228
imp 7264 7270
+ 568 561
spec 7245 7272 7247
spec 7271 572 7273
+ 4944 561
+ 7275 1
= 7276 7250
imp 7277 89
all 7278
imp 7279 89
= 7196 7275
imp 7281 89
all 7282
imp 7283 89
+ 3803 563
= 7213 7285
imp 7286 89
all 7287
imp 7288 89
+ 7285 1
= 7290 5
imp 7291 89
all 7292
imp 7293 89
imp 7294 7228
imp 7289 7295
+ 568 283
spec 7245 7297 7247
spec 7296 7272 7298
= 7246 7297
= 7195 1
imp 7301 7228
spec 110 7246 1341
spec 7302 7297 7303
= 1 7275
addS 568 112
law 7306
refl 7297
law 7308
subst 7305 7297 7246 7307 7309
mp 7300 7304 7310
mp 7284 7299 7311
+ 4944 1
= 7313 4944
imp 7314 89
all 7315
imp 7316 89
+ 3803 1
= 7318 3803
imp 7319 89
all 7320
imp 7321 89
+ 3803 5
= 7290 7323
imp 7324 89
all 7325
imp 7326 89
imp 1461 7327
imp 7322 7328
+ 7231 1
= 7330 7231
imp 7331 89
all 7332
imp 7333 89
+ 7231 17
+ 7335 1
+ 7231 5
= 7336 7337
imp 7338 89
all 7339
imp 7340 89
imp 108 7341
imp 7334 7342
all 7343
+ 4509 1
= 7345 112
imp 7346 89
all 7347
imp 7348 89
+ 4509 17
+ 7350 1
= 7351 135
imp 7352 89
all 7353
imp 7354 89
imp 108 7355
imp 7349 7356
all 7357
all 7358
spec 144 568 1341
spec 7359 568 7360
spec 7344 283 7361
spec 7329 561 7362
spec 92 568 1341
mp 7317 7363 7364
mp 567 7365 1341
mp 7280 7312 7366
mp 7259 7274 7367
+ 831 1
= 7369 7020
imp 7370 89
all 7371
imp 7372 89
= 7251 831
imp 7374 89
all 7375
imp 7376 89
= 7265 7214
imp 7378 89
all 7379
imp 7380 89
+ 7214 1
= 7382 5
imp 7383 89
all 7384
imp 7385 89
imp 7386 7269
imp 7381 7387
+ 7231 984
+ 7389 1
= 7390 17
imp 7391 89
all 7392
imp 7393 89
= 7390 5
imp 7395 89
all 7396
imp 7397 89
imp 108 7398
imp 7394 7399
all 7400
spec 125 7272 1341
spec 7401 571 7402
spec 7388 572 7403
* 563 168
+ 7405 1
= 7406 831
imp 7407 89
all 7408
imp 7409 89
= 7251 7405
imp 7411 89
all 7412
imp 7413 89
* 788 283
= 7265 7415
imp 7416 89
all 7417
imp 7418 89
+ 7415 1
= 7420 5
imp 7421 89
all 7422
imp 7423 89
imp 7424 7269
imp 7419 7425
* 561 6
spec 7401 7427 7402
spec 7426 571 7428
= 7272 7427
= 7250 1
imp 7431 7269
spec 110 7272 1341
spec 7432 7427 7433
= 1 7405
mulS 561 5
law 7436
refl 7427
law 7438
subst 7435 7427 7272 7437 7439
mp 7430 7434 7440
mp 7414 7429 7441
= 7420 3776
imp 7443 89
all 7444
imp 7445 89
imp 4148 7446
imp 5433 7447
= 1833 984
imp 7449 89
all 7450
imp 7451 89
* 984 17
+ 7453 1
= 7454 4858
imp 7455 89
all 7456
imp 7457 89
imp 108 7458
imp 7452 7459
all 7460
= 1869 112
imp 7462 89
all 7463
imp 7464 89
* 1868 17
+ 7466 1
= 7467 148
imp 7468 89
all 7469
imp 7470 89
imp 108 7471
imp 7465 7472
all 7473
all 7474
spec 157 561 1341
spec 7475 561 7476
spec 7461 6 7477
spec 7448 1 7478
mp 5429 7479 5466
mp 186 7480 1341
mp 7410 7442 7481
mp 7377 7404 7482
= 572 572
spec 7371 17 1341
mp 7484 7485 7134
intro 7486
mp 7373 7483 7487
mp 7255 7368 7488
mp 7210 7249 7489
= 572 569
= 7020 1
imp 7492 7224
spec 110 572 1341
spec 7493 569 7494
= 1 7003
refl 569
law 7497
subst 7496 569 364 1341 7498
subst 7492 364 569 7499 1341
mp 7491 7495 7500
mp 7206 7490 7501
mp 7200 7201 7502
intro 7503
imp 204 89
spec 559 1 1341
spec 558 5 7506
mp 7505 7507 1341
mp 186 7504 7508
intro 7509
dne 7510
intro 7511
intro 7512
intro 7513
gen 7514
gen 7515
gen 7516
gen 7517
gen 7518
gen 7519
mp 582 7194 7520
intro 7521
imp 1218 89
spec 210 1 1341
spec 209 5 7524
imp 272 264
spec 206 5 1341
spec 7526 1 7527
mp 200 7528 1341
mp 204 7525 7529
imp 1644 121
spec 110 5 1341
spec 7531 1 7532
subst 1218 1 5 1341 3212
mp 104 7533 7534
mp 108 1341 7535
intro 7536
mp 7523 7530 7537
intro 7538
gen 7539
gen 7540
mp 560 7522 7541
intro 7542
+ 5 317
= 7544 127
spec 6404 317 1341
* 5 428
+ 17 7547
= 7548 1
= 25 42
spec 15 5 1341
spec 7550 317 7551
subst 7549 318 127 6962 7552
mp 7545 7546 7553
intro 7554
mp 6406 1341 7555
intro 7556
gen 7557
mp 321 6957 7558
intro 7559
dne 7560
intro 7561
gen 7562
gen 7563
gen 7564
gen 7565
mp 557 7543 7566
intro 7567
= 7 127
imp 7569 89
all 7570
imp 7571 89
* 1307 1
* 6242 17
s 7574
= 7573 7575
imp 7576 89
all 7577
imp 7578 89
imp 7572 7579
all 7580
imp 7581 89
all 7582
imp 204 368
imp 229 7584
all 7585
* 6 512
s 7587
* 7588 1
* 3128 17
s 7590
= 7589 7591
imp 7592 89
all 7593
imp 7594 89
imp 423 7595
all 7596
imp 7597 89
all 7598
imp 7599 89
imp 7586 7600
imp 359 7601
spec 442 17 1341
spec 7602 5 7603
mp 493 7604 1341
mp 500 7605 1341
+ 6247 112
= 5 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 6827 7612
imp 7613 89
imp 699 5909
imp 683 7615
all 7616
all 7617
imp 7618 89
imp 7614 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
s 6959
* 427 364
+ 7626 17
* 7625 7627
+ 364 7628
= 7629 462
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 460 7634
imp 7635 89
* 6277 112
s 7637
* 6276 519
+ 7639 127
* 7638 7640
+ 519 7641
= 7642 521
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 518 7647
imp 7648 89
imp 528 7649
imp 511 7650
all 7651
all 7652
imp 7653 89
imp 7636 7654
imp 7655 89
s 308
* 302 127
+ 7658 5
* 7657 7659
+ 127 7660
spec 7622 7661 1341
= 25 427
imp 7663 89
all 7664
imp 7665 89
imp 121 4372
spec 175 5 1341
spec 7667 302 7668
= 128 427
imp 7670 89
all 7671
imp 7672 89
= 25 127
imp 7674 89
all 7675
imp 7676 89
imp 3575 121
imp 1217 7678
= 128 17
imp 7680 89
all 7681
imp 7682 89
imp 108 635
imp 7683 7684
all 7685
spec 125 5 1341
spec 7686 112 7687
spec 7679 302 7688
mp 7677 7689 1341
+ 1156 1
= 7691 427
imp 7692 89
all 7693
imp 7694 89
= 128 1156
imp 7696 89
all 7697
imp 7698 89
= 3567 3097
imp 7700 89
all 7701
imp 7702 89
+ 3097 1
= 7704 5
imp 7705 89
all 7706
imp 7707 89
imp 7708 3575
imp 7703 7709
= 5693 17
imp 7711 89
all 7712
imp 7713 89
imp 108 5697
imp 7714 7715
all 7716
spec 125 112 1341
spec 7717 3040 7718
spec 7710 302 7719
= 112 3040
imp 2801 3575
spec 110 112 1341
spec 7722 3040 7723
= 1 1156
spec 56 112 1341
refl 3040
law 7727
subst 7725 3040 112 7726 7728
mp 7721 7724 7729
mp 7699 7720 7730
= 128 127
imp 7732 89
all 7733
imp 7734 89
= 216 283
imp 7736 89
all 7737
imp 7738 89
= 216 561
imp 7740 89
all 7741
imp 7742 89
= 7704 568
imp 7744 89
all 7745
imp 7746 89
imp 3575 7747
imp 7743 7748
= 216 563
imp 7750 89
all 7751
imp 7752 89
+ 1291 1
= 7754 831
imp 7755 89
all 7756
imp 7757 89
imp 108 7758
imp 7753 7759
all 7760
= 7754 148
imp 7762 89
all 7763
imp 7764 89
imp 108 7765
imp 493 7766
all 7767
all 7768
spec 157 51 1341
spec 7769 168 7770
spec 7761 112 7771
spec 7749 112 7772
spec 220 17 1341
mp 7739 7773 7774
spec 92 112 1341
mp 7735 7775 7776
mp 7695 7731 7777
mp 7673 7690 7778
mp 7666 7669 7779
mp 460 1341 7780
* 1 7659
+ 7782 127
* 7783 303
+ 7784 5
= 7661 7785
spec 7631 7783 1341
s 470
* 7788 7627
+ 364 7789
* 1 7627
+ 7791 364
* 7792 428
+ 7793 17
= 7790 7794
s 6828
* 6241 512
+ 7797 5
* 7796 7798
+ 512 7799
* 1 7798
+ 7801 512
* 7802 6242
+ 7803 5
= 7800 7804
all 7805
s 6851
* 6276 17
+ 7808 5
* 7807 7809
+ 17 7810
* 1 7809
+ 7812 17
* 7813 6277
+ 7814 5
= 7811 7815
all 7816
all 7817
spec 455 302 1341
spec 7818 127 7819
spec 7806 5 7820
spec 7795 1 7821
mp 7786 7787 7822
intro 7823
mp 7633 7781 7824
intro 7825
mp 7636 1341 7826
= 6906 7641
imp 7828 89
all 7829
imp 7830 89
* 1106 1
= 7832 5
imp 7833 89
all 7834
imp 7835 89
+ 690 5
= 7837 1206
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 1205 7842
imp 7843 89
imp 7836 7844
imp 1213 7845
+ 7797 112
* 7575 7847
= 169 3378
imp 7849 89
all 7850
imp 7851 89
+ 3383 17
= 904 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7852 7858
imp 7859 89
* 3378 1
= 7861 5
imp 7862 89
all 7863
imp 7864 89
+ 904 5
= 7866 7853
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7852 7871
imp 7872 89
imp 7865 7873
imp 7860 7874
all 7875
* 1090 1
= 7877 5
imp 7878 89
all 7879
imp 7880 89
+ 1095 5
= 7882 1097
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 1094 7887
imp 7888 89
imp 7881 7889
imp 1104 7890
all 7891
all 7892
+ 1047 5
= 7894 462
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 460 7899
imp 7900 89
imp 474 7901
imp 1684 7902
all 7903
all 7904
all 7905
spec 488 512 1341
spec 7906 364 7907
spec 7893 5 7908
spec 7876 1 7909
spec 7846 7848 7910
mp 528 7911 1341
= 6906 7638
imp 7913 89
all 7914
imp 7915 89
* 788 519
s 7917
* 7918 127
s 7919
= 7832 7920
imp 7921 89
all 7922
imp 7923 89
* 7920 5
= 7832 7925
imp 7926 89
all 7927
imp 7928 89
imp 7924 7929
= 7861 17
imp 7931 89
all 7932
imp 7933 89
= 7861 69
imp 7935 89
all 7936
imp 7937 89
imp 7934 7938
all 7939
spec 249 1307 1341
spec 7940 7575 7941
spec 7930 7847 7942
= 7 512
imp 7944 89
all 7945
imp 7946 89
* 6 519
s 7948
* 7949 1
= 7950 7920
imp 7951 89
all 7952
imp 7953 89
imp 7947 7954
spec 7955 5 1341
mp 511 7956 1341
mp 7916 7943 7957
mp 7831 7912 7958
intro 7959
intro 7960
gen 7961
gen 7962
mp 7653 7827 7963
intro 7964
mp 7656 7662 7965
intro 7966
mp 7624 1341 7967
intro 7968
gen 7969
mp 7583 7606 7970
intro 7971
dne 7972
intro 7973
intro 7974
intro 7975
gen 7976
gen 7977
gen 7978
gen 7979
mp 552 7568 7980
intro 7981
mp 460 1341 1341
intro 7983
intro 7984
mp 468 1341 7985
intro 7986
dne 7987
mp 460 1341 7988
mp 466 1341 1341
intro 7990
intro 7991
mp 468 1341 7992
intro 7993
dne 7994
+ 512 17
= 7996 7607
imp 7997 89
all 7998
imp 7999 89
= 6828 17
imp 8001 89
all 8002
+ 519 112
+ 6282 127
= 8004 8005
imp 8006 89
all 8007
imp 8008 89
* 8 6242
+ 8010 112
= 7996 8011
spec 8007 8 1341
* 18 6277
+ 8014 127
= 1184 8015
* 5 6242
+ 8017 112
= 1 519
refl 512
law 8020
subst 8019 512 8018 1341 8021
* 17 6277
+ 8023 127
+ 8024 1
= 8025 8015
* 6277 5
= 1 8027
refl 6828
law 8029
subst 8028 6828 17 1341 8030
subst 4946 17 6828 8031 4954
+ 8024 8027
= 8033 1
* 127 364
* 1 8035
* 1 364
* 5 8035
* 5 364
+ 8039 112
+ 8038 8040
+ 5 8041
+ 8037 8042
+ 8036 8043
+ 1 8044
= 1 8015
= 8015 1
+ 8038 8039
+ 5 8048
+ 8037 8049
+ 8036 8050
+ 1 8051
+ 8052 112
* 364 512
* 5 8054
* 5 512
* 17 8054
* 17 512
+ 8057 8058
+ 17 8059
+ 8056 8060
+ 8055 8061
+ 5 8062
+ 8063 127
= 8064 1
+ 8051 112
+ 1 8066
+ 8062 127
+ 5 8068
= 8069 8
= 8068 1
+ 8050 112
+ 8036 8072
+ 8061 127
+ 8055 8074
+ 8055 1
= 8075 8076
= 8074 1
+ 8049 112
+ 8037 8079
+ 8060 127
+ 8056 8081
+ 8056 1
= 8082 8083
= 8081 1
+ 8048 112
+ 5 8086
+ 8059 127
+ 17 8088
= 8089 25
+ 8059 1
+ 8058 1
+ 8057 8092
= 8091 8093
* 512 519
* 112 8095
+ 8096 5
+ 8097 1
+ 8096 8
= 8098 8099
all 8100
spec 23 8038 1341
spec 8101 8039 8102
spec 8094 112 8103
refl 8087
law 8105
subst 8090 8086 8041 8104 8106
+ 8060 1
+ 17 8091
= 8108 8109
+ 112 8
= 159 8111
all 8112
spec 23 5 1341
spec 8113 8048 8114
spec 8110 112 8115
subst 8085 8087 8042 8107 8116
refl 8080
law 8118
subst 8084 8079 8042 8117 8119
+ 8061 1
+ 8056 8108
= 8121 8122
* 17 519
+ 8124 5
+ 8125 1
+ 8124 8
= 8126 8127
all 8128
spec 23 8037 1341
spec 8129 8049 8130
spec 8123 112 8131
subst 8078 8080 8043 8120 8132
refl 8073
law 8134
subst 8077 8072 8043 8133 8135
+ 8062 1
+ 8055 8121
= 8137 8138
* 17 8095
+ 8140 5
+ 8141 1
+ 8140 8
= 8142 8143
all 8144
spec 23 8036 1341
spec 8145 8050 8146
spec 8139 112 8147
subst 8071 8073 8044 8136 8148
refl 8067
law 8150
subst 8070 8066 8044 8149 8151
+ 8063 1
+ 5 8137
= 8153 8154
spec 22 8051 2036
spec 8155 112 8156
subst 8065 8067 8045 8152 8157
= 8015 1953
= 8014 1
+ 8035 364
+ 51 8161
* 13 8162
+ 8054 512
+ 51 8164
* 1064 8165
= 8166 1
+ 8036 8037
+ 1 8168
+ 8169 8049
+ 8055 8056
+ 5 8171
+ 8172 8060
= 8173 1
+ 8168 8049
+ 1 8175
+ 8171 8060
+ 5 8177
= 8178 8
+ 8171 1
+ 8055 8083
= 8180 8181
spec 8145 8037 8146
spec 8182 8049 8183
refl 8176
law 8185
subst 8179 8175 8051 8184 8186
+ 8172 1
+ 5 8180
= 8188 8189
spec 22 8168 2036
spec 8190 8049 8191
subst 8174 8176 8052 8187 8192
* 1 8162
* 5 8162
+ 8194 8195
* 5 8165
* 17 8165
+ 8197 8198
= 8199 1
+ 8169 8195
+ 8172 8198
= 8202 8188
= 8198 1
* 5 51
* 5 8161
+ 8205 8206
* 17 51
* 17 8164
+ 8208 8209
= 8210 1
+ 5 8206
+ 17 8209
= 8213 25
+ 8054 1
* 17 8215
+ 8057 70
= 8216 8217
* 112 8
+ 148 238
= 8219 8220
all 8221
spec 74 5 1341
spec 8222 8035 8223
spec 8218 364 8224
refl 8212
law 8226
subst 8214 8206 8048 8225 8227
+ 1 8209
= 8210 8229
spec 53 5 1341
refl 8207
law 8232
subst 8230 8205 5 8231 8233
subst 8211 8212 8049 8228 8234
* 17 216
+ 8208 70
= 8236 8237
spec 8222 51 8223
spec 8238 8161 8239
subst 8204 8207 8049 8235 8240
refl 8201
law 8242
subst 8203 8195 8049 8241 8243
+ 1 8198
= 8199 8245
= 8197 1
* 1 8161
+ 52 8248
* 5 8164
+ 8205 8250
= 8251 1
+ 1 8248
+ 5 8250
= 8254 8
* 5 8215
+ 8055 59
= 8256 8257
spec 74 1 1341
spec 73 8035 8259
spec 8258 364 8260
refl 8253
law 8262
subst 8255 8248 8168 8261 8263
+ 1 8250
= 8251 8265
spec 53 1 1341
refl 8249
law 8268
subst 8266 52 1 8267 8269
subst 8252 8253 8169 8264 8270
* 5 216
+ 8205 59
= 8272 8273
spec 73 51 8259
spec 8274 8161 8275
subst 8247 8249 8169 8271 8276
refl 8196
law 8278
subst 8246 8194 8169 8277 8279
subst 8200 8201 8170 8244 8280
* 1064 1
+ 59 70
= 8282 8283
spec 80 1 1341
spec 79 5 8285
spec 8284 8162 8286
subst 8167 8196 8170 8281 8287
subst 8167 8170 8052 8193 8288
* 13 6242
* 1064 6277
= 8291 8282
= 6277 1
+ 8161 51
+ 8164 51
= 8295 1
+ 51 364
+ 8035 8297
+ 8054 216
+ 51 8215
= 8299 8300
+ 8095 8
+ 8095 1
+ 5 8303
= 8302 8304
all 8305
spec 34 8035 1341
spec 8306 51 8307
spec 8301 364 8308
+ 364 51
+ 8035 8310
+ 512 51
+ 8054 8312
= 8313 8215
+ 1 512
= 5693 8315
spec 15 364 1341
spec 8316 51 8317
refl 8311
law 8319
subst 8314 8310 8297 8318 8320
+ 8164 1
+ 8054 5693
= 8322 8323
+ 8095 5
+ 8325 1
= 8326 8302
all 8327
spec 23 8035 1341
spec 8328 364 8329
spec 8324 51 8330
subst 8296 8311 8298 8321 8331
subst 8296 8298 8162 8309 8332
s 8161
= 1 8295
+ 8161 0
s 8336
+ 8164 0
s 8338
= 8339 193
add0 8161
law 8341
refl 8337
law 8343
subst 8340 8336 8161 8342 8344
addS 8161 0
law 8346
subst 8296 8337 8334 8345 8347
refl 8294
law 8349
subst 8335 8294 8334 8348 8350
= 6277 193
= 6276 1
+ 51 127
* 8354 364
* 8297 512
= 8356 1
+ 364 8035
spec 8316 8035 8317
+ 3097 8035
+ 1391 8054
+ 1 8054
= 8361 8362
spec 56 364 1341
refl 8360
law 8365
subst 8363 3097 364 8364 8366
* 8297 1
* 364 1
+ 55 8369
= 8368 8370
+ 51 5
* 8372 1
+ 55 59
= 8373 8374
all 8375
spec 80 51 1341
spec 8376 127 8377
spec 8371 364 8378
subst 8357 8360 8358 8367 8379
subst 8357 8358 8161 8359 8380
* 1 512
= 6276 8382
= 563 1
+ 127 51
= 3567 6995
spec 15 127 1341
spec 8386 51 8387
= 1 8310
= 8310 1
+ 127 0
s 8391
+ 364 0
s 8393
= 8394 193
add0 127
law 8396
refl 8392
law 8398
subst 8395 8391 127 8397 8399
addS 127 0
law 8401
subst 8390 8392 561 8400 8402
refl 8385
law 8404
subst 8389 8385 561 8403 8405
subst 8384 8385 8354 8388 8406
refl 6241
law 8408
subst 8383 561 8354 8407 8409
subst 8353 8355 8161 8381 8410
refl 6242
law 8412
subst 8352 6241 8161 8411 8413
subst 8293 8334 8294 8351 8414
subst 8293 8294 8162 8333 8415
refl 8290
law 8417
subst 8292 6242 8162 8416 8418
= 8014 6282
spec 7550 1 7551
refl 8010
law 8422
subst 8420 8 13 8421 8423
subst 8160 8290 8163 8419 8424
subst 8160 8163 8052 8289 8425
refl 8011
law 8427
subst 8159 8010 8052 8426 8428
subst 8047 8053 8045 8158 8429
subst 8046 8011 8045 8430 8428
+ 8042 8169
+ 8058 127
+ 8057 8433
+ 17 8434
+ 8435 8172
= 8436 1
+ 8037 8041
+ 8036 8438
+ 1 8439
+ 5 8440
+ 8056 8434
+ 8055 8442
+ 5 8443
+ 17 8444
= 8445 1
+ 5 8439
+ 1 8447
+ 17 8443
+ 5 8449
= 8450 8
= 8449 1
+ 5 8438
+ 8036 8453
+ 17 8442
+ 8055 8455
= 8456 8076
+ 17 8083
+ 8056 25
= 8458 8459
= 8111 2034
all 8461
spec 34 5 1341
spec 8462 8037 8463
spec 8460 8041 8464
refl 8454
law 8466
subst 8457 8453 8043 8465 8467
+ 17 8076
+ 8055 25
= 8469 8470
spec 8462 8036 8463
spec 8471 8438 8472
subst 8452 8454 8044 8468 8473
refl 8448
law 8475
subst 8451 8447 8044 8474 8476
spec 8462 1 8463
spec 32 8439 8478
subst 8446 8448 8045 8477 8479
+ 8041 8169
+ 5 8481
+ 8434 8172
+ 17 8483
= 8484 25
= 8483 1
+ 8037 8040
+ 8036 8487
+ 1 8488
+ 8038 8489
+ 8056 8433
+ 8055 8491
+ 5 8492
+ 8057 8493
= 8494 1
+ 8038 8488
+ 1 8496
+ 8057 8492
+ 5 8498
= 8499 8
= 8498 1
+ 8038 8487
+ 8036 8502
+ 8057 8491
+ 8055 8504
= 8505 8076
+ 8057 8083
+ 8057 1
+ 8056 8508
= 8507 8509
+ 8096 1
+ 5 8511
= 8099 8512
all 8513
spec 34 8038 1341
spec 8514 8037 8515
spec 8510 8040 8516
refl 8503
law 8518
subst 8506 8502 8438 8517 8519
+ 8057 8076
+ 8055 8508
= 8521 8522
spec 8514 8036 8515
spec 8523 8487 8524
subst 8501 8503 8439 8520 8525
refl 8497
law 8527
subst 8500 8496 8439 8526 8528
+ 8057 8
+ 5 8508
= 8530 8531
spec 8514 1 8515
spec 8532 8488 8533
subst 8495 8497 8440 8529 8534
+ 8040 8169
+ 8038 8536
+ 8433 8172
+ 8057 8538
= 8539 8508
= 8538 1
+ 8037 112
+ 8036 8542
+ 1 8543
+ 8039 8544
+ 8056 127
+ 8055 8546
+ 5 8547
+ 8058 8548
= 8549 1
+ 8039 8543
+ 1 8551
+ 8058 8547
+ 5 8553
= 8554 8
= 8553 1
+ 8039 8542
+ 8036 8557
+ 8058 8546
+ 8055 8559
= 8560 8076
+ 8058 8083
+ 8056 8092
= 8562 8563
* 112 519
+ 8565 8
+ 8565 1
+ 5 8567
= 8566 8568
all 8569
spec 34 8039 1341
spec 8570 8037 8571
spec 8564 112 8572
refl 8558
law 8574
subst 8561 8557 8487 8573 8575
+ 8058 8076
+ 8055 8092
= 8577 8578
spec 8570 8036 8571
spec 8579 8542 8580
subst 8556 8558 8488 8576 8581
refl 8552
law 8583
subst 8555 8551 8488 8582 8584
+ 8058 8
+ 5 8092
= 8586 8587
spec 8570 1 8571
spec 8588 8543 8589
subst 8550 8552 8489 8585 8590
+ 112 8169
+ 8039 8592
+ 127 8172
+ 8058 8594
= 8595 8092
= 8594 1
+ 112 8168
+ 1 8598
+ 127 8171
+ 5 8600
= 8601 8
= 8600 1
+ 112 8037
+ 8036 8604
+ 127 8056
+ 8055 8606
= 8607 8076
= 128 1953
spec 15 112 1341
spec 8609 8037 8610
refl 8605
law 8612
subst 8608 8604 8542 8611 8613
+ 127 8076
+ 8055 128
= 8615 8616
+ 364 8
+ 5 3567
= 8618 8619
all 8620
spec 34 112 1341
spec 8621 8036 8622
spec 8617 8037 8623
subst 8603 8605 8543 8614 8624
refl 8599
law 8626
subst 8602 8598 8543 8625 8627
+ 127 8
+ 5 128
= 8629 8630
spec 8621 1 8622
spec 8631 8168 8632
subst 8597 8599 8544 8628 8633
refl 8593
law 8635
subst 8596 8592 8544 8634 8636
+ 8433 1
+ 8058 128
= 8638 8639
+ 8565 5
+ 8641 1
= 8642 8566
all 8643
spec 23 8039 1341
spec 8644 112 8645
spec 8640 8169 8646
subst 8541 8593 8545 8637 8647
subst 8541 8545 8489 8591 8648
refl 8537
law 8650
subst 8540 8536 8489 8649 8651
+ 8434 1
+ 8057 8638
= 8653 8654
spec 8101 8040 8102
spec 8655 8169 8656
subst 8486 8537 8490 8652 8657
subst 8486 8490 8440 8535 8658
refl 8482
law 8660
subst 8485 8481 8440 8659 8661
+ 8435 1
+ 17 8653
= 8663 8664
spec 8113 8041 8114
spec 8665 8169 8666
subst 8437 8482 8441 8662 8667
subst 8437 8441 8045 8480 8668
+ 8042 6828
+ 8435 8027
= 8671 8663
= 8027 1
* 8162 1
* 8165 5
= 8675 1
* 8161 1
+ 55 8677
* 8164 5
+ 719 8679
= 8680 1
+ 1 8677
+ 5 8679
= 8683 8
= 8679 1
* 8035 1
+ 8686 8369
* 8054 5
* 512 5
+ 8688 8689
= 8690 1
+ 8036 8369
+ 8055 8689
= 8693 8076
* 512 1
= 8695 8382
spec 66 364 1341
spec 8696 1 8697
refl 8692
law 8699
subst 8694 8369 8037 8698 8700
+ 1 8689
= 8690 8702
= 8688 1
* 127 8037
* 364 8056
= 8706 1
* 1 127
* 8708 364
* 8039 1
* 5 8369
= 8710 8711
spec 86 1 1341
spec 85 127 8713
spec 8712 364 8714
* 127 1
* 8716 364
* 364 5
* 8718 512
= 8719 8382
= 8369 8037
spec 66 127 1341
spec 8721 1 8722
refl 8717
law 8724
subst 8720 8716 8708 8723 8725
= 1 8719
* 8718 1
* 364 59
= 8728 8729
* 8689 1
* 512 59
= 8731 8732
all 8733
spec 86 127 1341
spec 8734 1 8735
spec 8730 364 8736
subst 8727 8717 8705 8737 8725
subst 8707 8717 8709 8726 8738
subst 8707 8709 8036 8715 8739
* 127 8369
* 364 8689
= 8742 8369
refl 8741
law 8744
subst 8743 8369 8037 8698 8745
* 8054 1
* 364 8695
= 8747 8748
spec 8734 364 8735
spec 8749 1 8750
subst 8704 8741 8705 8746 8751
subst 8704 8705 8036 8740 8752
refl 8687
law 8754
subst 8703 8686 8036 8753 8755
subst 8691 8692 8168 8701 8756
* 8164 1
+ 8747 8695
= 8758 8759
* 8325 1
* 8095 1
+ 8762 59
= 8761 8763
all 8764
spec 80 8035 1341
spec 8765 364 8766
spec 8760 1 8767
subst 8685 8687 8168 8757 8768
refl 8682
law 8770
subst 8684 8677 8168 8769 8771
+ 1 8679
= 8680 8773
spec 56 1 1341
refl 8678
law 8776
subst 8774 55 1 8775 8777
subst 8681 8682 8169 8772 8778
* 8165 1
+ 55 8758
= 8780 8781
spec 8376 8161 8377
spec 8782 1 8783
subst 8676 8678 8169 8779 8784
= 8027 64
subst 8786 6242 8162 8416 8030
subst 8673 8674 8169 8785 8787
refl 8670
law 8789
subst 8672 6828 8169 8788 8790
+ 1 8027
= 8033 8792
= 8024 1
= 8024 1953
= 8023 1
= 8023 70
refl 8017
law 8798
subst 8797 6242 8162 8416 8799
subst 8796 8195 8049 8241 8800
refl 8018
law 8802
subst 8795 8017 8049 8801 8803
subst 8794 8079 8042 8117 8804
+ 8018 6828
refl 8806
law 8807
subst 8793 8018 8042 8805 8808
subst 8034 8670 8432 8791 8809
subst 8034 8432 8045 8669 8810
subst 8034 8045 8011 8431 8811
subst 8026 6828 17 8032 8812
subst 8016 8018 512 8022 8813
mp 8012 8013 8814
intro 8815
mp 8009 1341 8816
intro 8817
gen 8818
mp 8003 1341 8819
intro 8820
dne 8821
mp 8000 1341 8822
intro 8823
gen 8824
mp 465 7995 8825
intro 8826
dne 8827
mp 479 7989 8828
intro 8829
intro 8830
intro 8831
gen 8832
gen 8833
gen 8834
gen 8835
gen 8836
mp 489 7982 8837
intro 8838
* 127 112
+ 8840 17
* 666 8841
+ 112 8842
= 8843 1
* 5 112
* 1 8845
* 17 112
* 1 8847
* 112 112
* 17 8849
* 1 8850
+ 17 8847
+ 5 8852
+ 8851 8853
+ 8848 8854
+ 8846 8855
+ 64 8856
* 5 8841
+ 8858 112
* 8859 561
+ 8860 17
= 1 8861
= 8861 1
+ 8851 8852
+ 8848 8864
+ 8846 8865
+ 64 8866
+ 8867 5
* 5 17
* 17 127
* 5 8870
* 112 127
* 5 8872
* 127 127
* 112 8874
* 5 8875
+ 112 8872
+ 8876 8877
+ 8873 8878
+ 8871 8879
+ 8869 8880
+ 8881 17
= 8882 1
+ 8866 5
+ 64 8884
+ 8880 17
+ 8869 8886
+ 8869 1
= 8887 8888
= 8886 1
+ 8865 5
+ 8846 8891
+ 8879 17
+ 8871 8893
+ 8871 1
= 8894 8895
= 8893 1
+ 8864 5
+ 8848 8898
+ 8878 17
+ 8873 8900
+ 8873 1
= 8901 8902
= 8900 1
+ 8852 5
+ 8851 8905
+ 8877 17
+ 8876 8907
+ 8876 1
= 8908 8909
= 8907 1
+ 5 8847
+ 17 8912
+ 112 25
+ 17 113
= 8914 8915
all 8631
spec 34 17 1341
spec 8917 5 8918
spec 8916 8847 8919
+ 8847 5
+ 17 8921
+ 8872 17
+ 112 8923
= 8924 113
+ 8872 1
+ 1 8872
= 8926 8927
spec 15 8847 1341
spec 8928 5 8929
refl 8922
law 8931
subst 8925 8921 8912 8930 8932
+ 8877 1
+ 112 8926
= 8934 8935
+ 5765 1
= 8937 8629
all 8938
spec 23 17 1341
spec 8939 8847 8940
spec 8936 5 8941
subst 8911 8922 8913 8933 8942
subst 8911 8913 8853 8920 8943
refl 8906
law 8945
subst 8910 8905 8853 8944 8946
+ 8878 1
+ 8876 8934
= 8948 8949
* 364 364
* 127 8951
* 17 8952
+ 8953 5
+ 8954 1
+ 8953 8
= 8955 8956
all 8957
spec 23 8851 1341
spec 8958 8852 8959
spec 8950 5 8960
subst 8904 8906 8854 8947 8961
refl 8899
law 8963
subst 8903 8898 8854 8962 8964
+ 8879 1
+ 8873 8948
= 8966 8967
* 17 8035
+ 8969 5
+ 8970 1
+ 8969 8
= 8971 8972
all 8973
spec 23 8848 1341
spec 8974 8864 8975
spec 8968 5 8976
subst 8897 8899 8855 8965 8977
refl 8892
law 8979
subst 8896 8891 8855 8978 8980
+ 8880 1
+ 8871 8966
= 8982 8983
* 112 364
* 17 8985
+ 8986 5
+ 8987 1
+ 8986 8
= 8988 8989
all 8990
spec 23 8846 1341
spec 8991 8865 8992
spec 8984 5 8993
subst 8890 8892 8856 8981 8994
refl 8885
law 8996
subst 8889 8884 8856 8995 8997
+ 8881 1
+ 8869 8982
= 8999 9000
+ 8921 1
+ 8847 8
= 9002 9003
all 9004
spec 23 64 1341
spec 9005 8866 9006
spec 9001 5 9007
subst 8883 8885 8857 8998 9008
= 8861 42
= 8860 1
+ 8848 17
+ 64 9012
+ 51 112
* 9013 9014
+ 8873 112
+ 8869 9016
* 9017 8354
= 9018 1
+ 64 8846
+ 9020 8865
+ 8869 8871
+ 9022 1
+ 8869 8895
= 9023 9024
spec 9005 8846 9006
spec 9025 8865 9026
* 64 9014
* 9012 9014
+ 9028 9029
* 8869 8354
* 9016 8354
+ 9031 9032
= 9033 1
+ 9020 9029
+ 9022 9032
= 9036 9023
= 9032 1
+ 8848 8851
+ 9039 8852
+ 8873 8876
+ 9041 1
+ 8873 8909
= 9042 9043
spec 8974 8851 8975
spec 9044 8852 9045
* 8848 9014
* 17 9014
+ 9047 9048
* 8873 8354
* 112 8354
+ 9050 9051
= 9052 1
+ 9039 9048
+ 9041 9051
= 9055 9042
= 9051 1
+ 8208 8847
* 112 51
+ 9059 8872
= 9060 8927
spec 53 17 1341
refl 9058
law 9063
subst 9061 8208 17 9062 9064
* 112 216
+ 9059 238
= 9066 9067
* 127 8
* 127 5
+ 9070 8716
= 9069 9071
all 9072
spec 74 17 1341
spec 9073 51 9074
spec 9068 112 9075
subst 9057 9058 8852 9065 9076
refl 9054
law 9078
subst 9056 9048 8852 9077 9079
+ 1 9051
= 9052 9081
= 9050 1
* 8848 51
* 8848 112
+ 9084 9085
* 8873 51
* 8873 127
+ 9087 9088
= 9089 1
+ 8848 9085
+ 8873 9088
= 9092 8902
= 9088 1
* 8847 112
* 1 9095
* 8872 127
* 5 9097
= 9098 59
* 8872 1
* 112 8716
= 9100 9101
* 9070 1
* 127 59
= 9103 9104
all 9105
spec 86 17 1341
spec 9106 112 9107
spec 9102 112 9108
refl 9096
law 9110
subst 9099 9095 8850 9109 9111
* 8873 1
* 5 9100
= 9113 9114
spec 85 8847 8713
spec 9115 112 9116
subst 9094 9096 8851 9112 9117
refl 9091
law 9119
subst 9093 9085 8851 9118 9120
+ 1 9088
= 9089 9122
spec 53 8848 1341
refl 9086
law 9125
subst 9123 9084 8848 9124 9126
subst 9090 9091 9039 9121 9127
* 8873 216
+ 9087 9113
= 9129 9130
* 8969 8
* 8969 5
* 8969 1
+ 9133 9134
= 9132 9135
all 9136
spec 74 8848 1341
spec 9137 51 9138
spec 9131 112 9139
subst 9083 9086 9039 9128 9140
refl 9049
law 9142
subst 9082 9047 9039 9141 9143
subst 9053 9054 9040 9080 9144
* 9016 1
+ 9113 238
= 9146 9147
* 8970 1
+ 9134 59
= 9149 9150
all 9151
spec 80 8848 1341
spec 9152 17 9153
spec 9148 9014 9154
subst 9038 9049 9040 9145 9155
subst 9038 9040 8865 9046 9156
refl 9035
law 9158
subst 9037 9029 8865 9157 9159
+ 1 9032
= 9033 9161
= 9031 1
* 64 51
* 64 112
+ 9164 9165
* 8869 51
* 8869 127
+ 9167 9168
= 9169 1
+ 64 9165
+ 8869 9168
= 9172 8888
* 8869 1
* 5 70
= 9174 9175
spec 85 5 8713
spec 9176 112 9177
refl 9171
law 9179
subst 9173 9165 8846 9178 9180
+ 1 9168
= 9169 9182
spec 53 64 1341
refl 9166
law 9185
subst 9183 9164 64 9184 9186
subst 9170 9171 9020 9181 9187
* 8869 216
+ 9167 9174
= 9189 9190
* 8847 8
* 8847 5
* 8847 1
+ 9193 9194
= 9192 9195
all 9196
spec 74 64 1341
spec 9197 51 9198
spec 9191 112 9199
subst 9163 9166 9020 9188 9200
refl 9030
law 9202
subst 9162 9028 9020 9201 9203
subst 9034 9035 9021 9160 9204
* 9017 1
+ 9174 9146
= 9206 9207
* 8921 1
+ 9194 59
= 9209 9210
all 9211
spec 80 64 1341
spec 9212 9012 9213
spec 9208 9014 9214
subst 9019 9030 9021 9205 9215
subst 9019 9021 8867 9027 9216
* 9013 283
* 9017 561
= 9219 9206
= 561 1
+ 112 51
spec 8609 51 8610
= 1 8385
= 8385 1
+ 112 0
s 9226
= 8392 193
add0 112
law 9229
refl 9227
law 9231
subst 9228 9226 112 9230 9232
addS 112 0
law 9234
subst 9225 9227 283 9233 9235
refl 9222
law 9237
subst 9224 9222 283 9236 9238
subst 9221 9222 9014 9223 9239
refl 9218
law 9241
subst 9220 283 9014 9240 9242
* 1 561
= 8860 9244
= 8859 1
+ 64 8848
+ 9247 17
+ 8869 8873
+ 9249 1
+ 8869 8902
= 9250 9251
spec 9005 8848 9006
spec 9252 17 9253
= 8859 1184
= 8858 1
* 1 8912
* 5 25
+ 8869 59
= 9258 9259
spec 73 5 8259
spec 9260 8847 9261
= 8858 59
= 8841 1
= 8841 42
= 8716 8708
spec 66 112 1341
spec 9266 17 9267
refl 445
law 9269
subst 9265 348 8847 9268 9270
subst 9264 8921 8912 8930 9271
refl 448
law 9273
subst 9263 445 8912 9272 9274
subst 9256 9257 9247 9262 9275
refl 449
law 9277
subst 9255 448 9247 9276 9278
subst 9246 9248 9013 9254 9279
refl 450
law 9281
subst 9245 449 9013 9280 9282
subst 9011 9218 9015 9243 9283
subst 9011 9015 8867 9217 9284
refl 451
law 9286
subst 9010 450 8867 9285 9287
subst 8863 8868 8857 9009 9288
subst 8862 451 8857 9289 9287
+ 8851 8912
+ 8848 9291
+ 8846 9292
+ 64 9293
+ 17 9294
+ 17 8872
+ 8876 9296
+ 8873 9297
+ 8871 9298
+ 8869 9299
+ 112 9300
= 9301 1
+ 17 9293
+ 64 9303
+ 112 9299
+ 8869 9305
= 9306 8888
= 9305 1
+ 17 9292
+ 8846 9309
+ 112 9298
+ 8871 9311
= 9312 8895
= 9311 1
+ 17 9291
+ 8848 9315
+ 112 9297
+ 8873 9317
= 9318 8902
= 9317 1
+ 8851 8913
+ 112 9296
+ 8876 9322
= 9323 8909
refl 9321
law 9325
subst 9324 8913 8853 8920 9326
+ 112 8909
+ 8876 113
= 9328 9329
spec 8917 8851 8918
spec 9330 8912 9331
subst 9320 9321 8854 9327 9332
refl 9316
law 9334
subst 9319 9315 8854 9333 9335
+ 112 8902
+ 8873 113
= 9337 9338
spec 8917 8848 8918
spec 9339 9291 9340
subst 9314 9316 8855 9336 9341
refl 9310
law 9343
subst 9313 9309 8855 9342 9344
+ 112 8895
+ 8871 113
= 9346 9347
spec 8917 8846 8918
spec 9348 9292 9349
subst 9308 9310 8856 9345 9350
refl 9304
law 9352
subst 9307 9303 8856 9351 9353
+ 112 8888
+ 8869 113
= 9355 9356
spec 8917 64 8918
spec 9357 9293 9358
subst 9302 9304 8857 9354 9359
= 8843 113
= 8842 1
* 1 112
+ 1 9363
+ 51 9364
* 9365 8912
* 5 127
+ 5 9367
+ 51 9368
* 9369 9296
= 9370 1
+ 8846 9039
+ 64 9372
+ 8912 9373
+ 8871 9041
+ 8869 9375
+ 9296 9376
= 9377 1
+ 8851 8847
+ 8848 9379
+ 8846 9380
+ 64 9381
+ 5 9382
+ 8876 8872
+ 8873 9384
+ 8871 9385
+ 8869 9386
+ 17 9387
= 9388 1
+ 5 9381
+ 64 9390
+ 17 9386
+ 8869 9392
= 9393 8888
= 9392 1
+ 5 9380
+ 8846 9396
+ 17 9385
+ 8871 9398
= 9399 8895
= 9398 1
+ 5 9379
+ 8848 9402
+ 17 9384
+ 8873 9404
= 9405 8902
+ 17 8909
+ 8876 25
= 9407 9408
spec 8462 8851 8463
spec 9409 8847 9410
refl 9403
law 9412
subst 9406 9402 9291 9411 9413
+ 17 8902
+ 8873 25
= 9415 9416
spec 8462 8848 8463
spec 9417 9379 9418
subst 9401 9403 9292 9414 9419
refl 9397
law 9421
subst 9400 9396 9292 9420 9422
+ 17 8895
+ 8871 25
= 9424 9425
spec 8462 8846 8463
spec 9426 9380 9427
subst 9395 9397 9293 9423 9428
refl 9391
law 9430
subst 9394 9390 9293 9429 9431
+ 17 8888
+ 8869 25
= 9433 9434
spec 8462 64 8463
spec 9435 9381 9436
subst 9389 9391 9294 9432 9437
+ 8847 9373
+ 5 9439
+ 8872 9376
+ 17 9441
= 9442 25
= 9441 1
+ 8847 9372
+ 64 9445
+ 8872 9375
+ 8869 9447
= 9448 8888
= 9447 1
+ 8847 9039
+ 8846 9451
+ 8872 9041
+ 8871 9453
= 9454 8895
= 9453 1
+ 8847 8851
+ 8848 9457
+ 8872 8876
+ 8873 9459
= 9460 8902
spec 8928 8851 8929
refl 9458
law 9463
subst 9461 9457 9379 9462 9464
+ 8872 8902
+ 8873 8926
= 9466 9467
+ 8035 8
+ 8035 1
+ 5 9470
= 9469 9471
all 9472
spec 34 8847 1341
spec 9473 8848 9474
spec 9468 8851 9475
subst 9456 9458 9380 9465 9476
refl 9452
law 9478
subst 9455 9451 9380 9477 9479
+ 8872 8895
+ 8871 8926
= 9481 9482
spec 9473 8846 9474
spec 9483 9039 9484
subst 9450 9452 9381 9480 9485
refl 9446
law 9487
subst 9449 9445 9381 9486 9488
+ 8872 8888
+ 8869 8926
= 9490 9491
spec 9473 64 9474
spec 9492 9372 9493
subst 9444 9446 9382 9489 9494
refl 9440
law 9496
subst 9443 9439 9382 9495 9497
+ 9296 1
+ 17 8926
= 9499 9500
spec 8113 8847 8114
spec 9501 9373 9502
subst 9378 9440 9383 9498 9503
subst 9378 9383 9294 9438 9504
* 51 8912
* 9364 8912
+ 9506 9507
* 51 9296
* 9368 9296
+ 9509 9510
= 9511 1
+ 8912 9507
+ 9296 9510
= 9514 9499
= 9510 1
+ 8846 8851
+ 9247 9517
+ 8871 8876
+ 9249 9519
= 9520 1
+ 8848 9517
+ 64 9522
+ 8873 9519
+ 8869 9524
= 9525 8888
+ 8873 8895
+ 8871 8902
= 9527 9528
+ 8969 1
+ 5 9530
= 8972 9531
all 9532
spec 34 8848 1341
spec 9533 8846 9534
spec 9529 8851 9535
refl 9523
law 9537
subst 9526 9522 9372 9536 9538
spec 9252 9517 9253
subst 9521 9523 9373 9539 9540
* 9363 8912
+ 9257 9542
* 5 9296
* 9367 9296
+ 9544 9545
= 9546 1
+ 9247 9542
+ 9249 9545
= 9549 9250
= 9545 1
* 9363 5
* 9363 8847
+ 9552 9553
* 9367 17
* 9367 8872
+ 9555 9556
= 9557 1
+ 8846 9553
+ 8871 9556
= 9560 8895
= 9556 1
* 112 8847
* 1 9563
* 127 8872
* 5 9565
= 9566 59
= 9565 1
* 348 112
* 8840 127
= 9570 8708
refl 9569
law 9572
subst 9571 348 8847 9268 9573
= 1 9570
* 8840 1
* 127 238
= 9576 9577
all 8730
spec 86 112 1341
spec 9579 17 9580
spec 9578 112 9581
subst 9575 9569 9563 9582 9573
subst 9568 9569 9095 9574 9583
subst 9568 9095 8850 9109 9584
refl 9564
law 9586
subst 9567 9563 8850 9585 9587
* 9367 1
* 5 8716
= 9589 9590
spec 85 112 8713
spec 9591 8847 9592
subst 9562 9564 8851 9588 9593
refl 9559
law 9595
subst 9561 9553 8851 9594 9596
+ 1 9556
= 9557 9598
= 9555 1
* 1 148
* 5 146
= 9602 59
spec 9266 5 9267
refl 9601
law 9605
subst 9603 148 8845 9604 9606
spec 9591 5 9592
subst 9600 9601 8846 9607 9608
refl 9554
law 9610
subst 9599 9552 8846 9609 9611
subst 9558 9559 9517 9597 9612
* 9367 25
+ 9555 9589
= 9614 9615
* 17 364
* 9617 8
* 9617 5
* 9617 1
+ 9619 9620
= 9618 9621
all 9622
spec 74 9363 1341
spec 9623 5 9624
spec 9616 8847 9625
subst 9551 9554 9517 9613 9626
refl 9548
law 9628
subst 9550 9542 9517 9627 9629
+ 1 9545
= 9546 9631
refl 9543
law 9633
subst 9632 9257 9247 9262 9634
subst 9547 9548 9518 9630 9635
* 9368 1
+ 59 9589
= 9637 9638
spec 79 9363 8285
spec 9639 8912 9640
subst 9516 9543 9518 9636 9641
subst 9516 9518 9373 9541 9642
refl 9513
law 9644
subst 9515 9507 9373 9643 9645
+ 1 9510
= 9511 9647
= 9509 1
* 51 8847
+ 719 9650
* 51 8872
+ 1291 9652
= 9653 1
+ 5 9650
+ 17 9652
= 9656 25
spec 56 8847 1341
refl 9655
law 9659
subst 9657 9650 8847 9658 9660
+ 1 9652
= 9653 9662
spec 56 5 1341
refl 9651
law 9665
subst 9663 719 5 9664 9666
subst 9654 9655 8912 9661 9667
* 51 25
+ 1291 55
= 9669 9670
* 51 8
+ 719 55
= 9672 9673
all 9674
spec 74 51 1341
spec 9675 5 9676
spec 9671 8847 9677
subst 9649 9651 8912 9668 9678
refl 9508
law 9680
subst 9648 9506 8912 9679 9681
subst 9512 9513 9374 9646 9682
* 9369 1
+ 55 9637
= 9684 9685
spec 8376 9364 8377
spec 9686 8912 9687
subst 9371 9508 9374 9683 9688
subst 9371 9374 9294 9505 9689
* 9365 445
* 9369 8841
= 9692 9684
refl 9691
law 9694
subst 9693 445 8912 9272 9695
* 1 8841
= 8842 9697
= 666 1
+ 9364 51
+ 9368 51
= 9701 1
+ 51 9363
+ 1 9703
+ 5 216
+ 51 8
= 9705 9706
spec 34 1 1341
spec 33 51 9708
spec 9707 9363 9709
+ 9363 51
+ 1 9711
+ 9367 51
+ 5 9713
= 9714 8
+ 9367 1
+ 1 9367
= 9716 9717
spec 15 9363 1341
spec 9718 51 9719
refl 9712
law 9721
subst 9715 9711 9703 9720 9722
+ 9368 1
+ 5 9716
= 9724 9725
spec 22 9363 2036
spec 9726 51 9727
subst 9702 9712 9704 9723 9728
subst 9702 9704 9365 9710 9729
s 9364
= 1 9701
+ 9364 0
s 9733
+ 9368 0
s 9735
= 9736 193
add0 9364
law 9738
refl 9734
law 9740
subst 9737 9733 9364 9739 9741
addS 9364 0
law 9743
subst 9702 9734 9731 9742 9744
refl 9700
law 9746
subst 9732 9700 9731 9745 9747
= 666 193
= 568 1
* 9014 1
* 8354 5
= 9752 1
+ 55 238
+ 719 9070
= 9755 1
+ 1 238
+ 5 9070
= 9758 8
spec 9266 1 9267
refl 9757
law 9761
subst 9759 238 9363 9760 9762
+ 1 9070
= 9755 9764
refl 9754
law 9766
subst 9765 55 1 8775 9767
subst 9756 9757 9364 9763 9768
* 8354 1
+ 55 8716
= 9770 9771
spec 8376 112 8377
spec 9772 1 9773
subst 9753 9754 9364 9769 9774
= 568 64
refl 288
law 9777
subst 9776 283 9014 9240 9778
subst 9750 9751 9364 9775 9779
refl 444
law 9781
subst 9749 288 9364 9780 9782
subst 9699 9731 9700 9748 9783
subst 9699 9700 9365 9730 9784
refl 446
law 9786
subst 9698 444 9365 9785 9787
subst 9362 9691 9366 9696 9788
subst 9362 9366 9294 9690 9789
refl 447
law 9791
subst 9361 446 9294 9790 9792
subst 8844 9295 8857 9360 9793
subst 8844 8857 451 9290 9794
gen 9795
gen 9796
gen 9797
gen 9798
mp 456 8839 9799
intro 9800
imp 423 7579
all 9802
imp 9803 89
all 9804
imp 9805 89
imp 204 9806
all 9807
spec 9807 1 1341
spec 92 1 1341
mp 92 9809 9810
intro 9811
imp 287 7579
all 9813
imp 9814 89
all 9815
imp 9816 89
imp 379 9817
imp 9807 9818
all 9819
= 7 0
imp 9821 89
all 9822
imp 9823 89
imp 9824 434
all 9825
imp 9826 89
all 9827
imp 9828 89
imp 97 9829
ind 9807
* 6 112
s 9832
* 9833 1
* 303 0
s 9835
= 9834 9836
imp 9837 89
all 9838
imp 9839 89
imp 9824 9840
all 9841
spec 9827 0 1341
spec 181 1 1341
imp 97 186
imp 737 9845
= 665 17
imp 9847 89
all 9848
imp 9849 89
imp 108 4148
imp 9850 9851
all 9852
spec 125 193 1341
spec 9853 0 9854
spec 9846 1 9855
mp 9824 9856 1341
spec 97 1 1341
mp 97 9857 9858
mp 180 9844 9859
intro 9860
dne 9861
intro 9862
gen 9863
mp 9842 9843 9864
intro 9865
intro 9866
mp 9830 9831 9867
spec 6787 5 6788
mp 102 9869 6790
mp 379 9870 1341
mp 204 1341 9871
= 7 561
imp 9873 89
all 9874
imp 9875 89
* 6277 17
s 9877
= 7589 9878
imp 9879 89
all 9880
imp 9881 89
imp 9876 9882
all 9883
imp 9884 89
all 9885
imp 9886 89
* 384 5
= 9888 7796
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
= 113 112
imp 9895 89
all 9896
imp 9897 89
* 514 5
= 9899 7807
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 7572 9906
imp 7735 9907
imp 6275 9908
imp 6268 9909
imp 5847 6325
imp 229 9911
all 9912
* 685 5
s 7832
= 9914 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 379 9922
imp 6406 9923
imp 9913 9924
imp 6321 9925
all 9926
= 216 519
imp 9928 89
all 9929
imp 9930 89
= 59 690
imp 9932 89
all 9933
imp 9934 89
imp 363 9935
imp 229 9936
all 9937
* 899 5
* 3306 1
s 9940
= 9939 9941
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 379 9948
imp 375 9949
imp 9938 9950
imp 9931 9951
all 9952
all 9953
spec 400 112 1341
spec 9954 17 9955
spec 9927 17 9956
spec 9910 5 9957
mp 359 9958 1341
mp 371 9959 1341
spec 92 17 1341
mp 9898 9960 9961
mp 921 9962 1341
= 7 563
imp 9964 89
all 9965
imp 9966 89
* 7918 17
s 9968
= 7950 9969
imp 9970 89
all 9971
imp 9972 89
imp 9967 9973
all 9974
imp 9975 89
all 9976
imp 9977 89
= 7 788
imp 9979 89
all 9980
imp 9981 89
* 3520 1
* 6571 17
s 9984
= 9983 9985
imp 9986 89
all 9987
imp 9988 89
imp 9982 9989
all 9990
imp 9991 89
all 9992
imp 9993 89
* 127 9969
+ 9995 17
* 7918 9996
s 9997
= 7950 9998
imp 9999 89
all 10000
imp 10001 89
imp 9967 10002
all 10003
* 17 7796
+ 10005 1
spec 9992 10006 1341
* 899 1
= 10008 5
imp 10009 89
all 10010
imp 10011 89
s 8027
* 7638 10013
* 112 10013
+ 10015 5
* 6277 10016
s 10017
= 1 9998
* 7918 1
s 10020
* 127 10021
+ 10022 1
* 7918 10023
s 10024
* 7920 10021
= 10025 10026
* 6571 1
s 10028
* 5 10029
+ 10030 1
* 6571 10031
s 10032
* 6571 5
s 10034
* 10035 10029
= 10033 10036
all 10037
spec 411 6277 1341
spec 10038 112 10039
spec 10027 5 10040
refl 10018
law 10042
subst 10019 10018 10014 10041 10043
imp 1957 89
* 7920 9969
= 7950 10046
imp 10047 89
all 10048
imp 10049 89
* 6571 364
s 10051
= 10008 10052
imp 10053 89
all 10054
imp 10055 89
* 10052 5
= 10008 10057
imp 10058 89
all 10059
imp 10060 89
imp 10056 10061
= 7877 17
imp 10063 89
all 10064
imp 10065 89
= 7877 69
imp 10067 89
all 10068
imp 10069 89
imp 10066 10070
all 10071
* 193 512
s 10073
spec 249 10074 1341
spec 10072 7638 10075
spec 10062 10013 10076
= 9983 10052
imp 10078 89
all 10079
imp 10080 89
imp 7947 10081
spec 10082 1 1341
spec 209 127 7524
spec 252 1 1341
spec 251 127 10085
mp 9967 10086 1341
mp 5689 10084 10087
mp 10045 10088 1341
mp 3518 10083 10089
mp 7954 10077 10090
mp 10050 1341 10091
intro 10092
* 6571 112
s 10094
* 10052 10095
= 9983 10096
imp 10097 89
all 10098
imp 10099 89
subst 1218 1 127 1341 3212
* 788 690
s 10102
* 10103 1
= 10104 5
imp 10105 89
all 10106
imp 10107 89
* 10013 7638
= 1 10046
* 7920 1
* 1 7920
= 10111 10112
spec 66 7638 1341
spec 10113 10013 10114
refl 10014
law 10116
subst 10110 10014 10109 10115 10117
* 3442 1
= 10119 9969
imp 10120 89
all 10121
imp 10122 89
= 10104 10095
imp 10124 89
all 10125
imp 10126 89
* 10095 5
= 10104 10128
imp 10129 89
all 10130
imp 10131 89
imp 10127 10132
* 984 904
s 10134
* 10135 1
= 10136 17
imp 10137 89
all 10138
imp 10139 89
= 10136 69
imp 10141 89
all 10142
imp 10143 89
imp 10140 10144
all 10145
spec 249 3393 1341
spec 10146 10013 10147
spec 10133 7638 10148
* 3393 17
= 10150 10013
spec 10121 17 1341
mp 10151 10152 1341
intro 10153
mp 10123 10149 10154
subst 10108 10109 10014 10118 10155
subst 10100 127 1 10101 10156
mp 10050 1341 10157
intro 10158
mp 10045 10093 10159
intro 10160
dne 10161
subst 10012 10014 10018 10044 10162
intro 10163
gen 10164
mp 10004 10007 10165
intro 10166
mp 9994 1341 10167
intro 10168
gen 10169
mp 9891 1341 10170
intro 10171
dne 10172
mp 9978 1341 10173
intro 10174
gen 10175
mp 9894 9963 10176
intro 10177
dne 10178
mp 9887 1341 10179
intro 10180
gen 10181
mp 9805 9872 10182
intro 10183
dne 10184
intro 10185
intro 10186
gen 10187
mp 9820 9868 10188
mp 9808 9812 10189
intro 10190
intro 10191
gen 10192
gen 10193
mp 443 9801 10194
intro 10195
s 148
* 17 10197
+ 10198 5
* 112 10199
s 10200
= 10201 1
* 17 17
* 5 10203
* 1 10204
* 1 17
+ 10206 8869
+ 10205 10207
+ 51 10208
s 348
* 10210 10197
= 1 10211
= 10211 1
+ 51 8869
+ 51 10206
* 10214 10215
+ 51 8847
+ 51 8845
* 10217 10218
= 10219 1
+ 10205 8869
+ 10215 10221
* 5 8850
+ 10223 8847
+ 10218 10224
= 10225 1
+ 10206 10221
+ 51 10227
+ 8845 10224
+ 51 10229
= 10230 216
+ 10223 1
+ 8845 10232
+ 8845 1
+ 10223 10234
= 10233 10235
+ 8870 8
+ 8870 1
+ 5 10238
= 10237 10239
all 10240
spec 34 10206 1341
spec 10241 10205 10242
spec 10236 8869 10243
refl 10228
law 10245
subst 10231 10227 10208 10244 10246
+ 10218 1
+ 51 10234
= 10248 10249
+ 8372 1
= 10251 9706
all 10252
spec 23 51 1341
spec 10253 10206 10254
spec 10250 10221 10255
subst 10226 10228 10209 10247 10256
* 51 10215
* 8869 10215
+ 10258 10259
* 51 10218
* 8847 10218
+ 10261 10262
= 10263 1
+ 10215 10259
+ 10218 10262
= 10266 10248
= 10262 1
+ 8869 10205
+ 8847 1
+ 1 8847
= 10270 10271
spec 15 8869 1341
spec 10272 10205 10273
* 8869 10206
+ 9167 10275
* 8847 51
* 8847 8845
+ 10277 10278
= 10279 1
+ 8869 10275
+ 8847 10278
= 10282 10270
= 10278 1
* 1 10203
* 5 10285
* 5 8849
* 17 10287
= 10288 1
* 64 10203
spec 9176 10203 9177
* 59 10203
* 69 8849
* 1 8849
= 10293 10294
= 70 10206
spec 66 5 1341
spec 10296 1 10297
refl 10292
law 10299
subst 10295 59 64 10298 10300
= 1 10293
* 148 1
* 112 59
= 10303 10304
all 10305
spec 86 5 1341
spec 10306 1 10307
spec 84 10203 10308
subst 10302 10292 10286 10309 10300
subst 10289 10292 10290 10301 10310
subst 10289 10290 10205 10291 10311
* 17 10206
* 5 10313
* 112 8845
* 17 10315
= 10316 70
= 10315 1
* 10206 17
* 8845 1
* 5 238
= 10320 10321
spec 85 17 8713
spec 10322 17 10323
* 70 17
* 148 112
= 10326 9363
= 238 9363
spec 66 17 1341
spec 10328 1 10329
refl 10325
law 10331
subst 10327 70 10206 10330 10332
= 1 10326
spec 9106 1 9107
spec 10305 17 10335
subst 10334 10325 10313 10336 10332
subst 10318 10325 10319 10333 10337
subst 10318 10319 10285 10324 10338
refl 10314
law 10340
subst 10317 10313 10285 10339 10341
* 17 238
= 9194 10343
spec 10306 17 10307
spec 10344 10206 10345
subst 10284 10314 10286 10342 10346
subst 10284 10286 10205 10312 10347
refl 10281
law 10349
subst 10283 10275 10205 10348 10350
+ 1 10278
= 10279 10352
spec 53 8869 1341
refl 10276
law 10355
subst 10353 9167 8869 10354 10356
subst 10280 10281 10269 10351 10357
* 8847 216
+ 10277 9194
= 10359 10360
* 8872 8
* 8872 5
+ 10363 9100
= 10362 10364
all 10365
spec 74 8869 1341
spec 10366 51 10367
spec 10361 10206 10368
subst 10268 10276 10269 10358 10369
subst 10268 10269 10221 10274 10370
refl 10265
law 10372
subst 10267 10259 10221 10371 10373
+ 1 10262
= 10263 10375
= 10261 1
* 51 51
* 51 10206
+ 10378 10379
* 51 8845
+ 10378 10381
= 10382 1
+ 51 10379
+ 51 10381
= 10385 216
spec 56 10206 1341
refl 10384
law 10388
subst 10386 10379 10206 10387 10389
+ 1 10381
= 10382 10391
spec 56 51 1341
refl 10380
law 10394
subst 10392 10378 51 10393 10395
subst 10383 10384 10215 10390 10396
* 51 216
+ 10378 55
= 10398 10399
spec 9675 51 9676
spec 10400 10206 10401
subst 10377 10380 10215 10397 10402
refl 10260
law 10404
subst 10376 10258 10215 10403 10405
subst 10264 10265 10222 10374 10406
* 10217 1
+ 55 9194
= 10408 10409
spec 8376 8869 8377
spec 10410 10215 10411
subst 10220 10260 10222 10407 10412
subst 10220 10222 10209 10257 10413
* 10214 402
* 10217 10197
= 10416 10408
= 10197 1
+ 10206 51
+ 1 8845
= 10234 10420
spec 15 10206 1341
spec 10421 51 10422
s 10206
+ 8845 51
= 1 10425
= 10425 1
+ 10206 0
s 10428
+ 8845 0
s 10430
= 10431 193
add0 10206
law 10433
refl 10429
law 10435
subst 10432 10428 10206 10434 10436
addS 10206 0
law 10438
subst 10427 10429 10424 10437 10439
refl 10419
law 10441
subst 10426 10419 10424 10440 10442
= 10197 193
refl 402
law 10445
subst 10444 70 10206 10330 10446
subst 10418 10424 10419 10443 10447
subst 10418 10419 10215 10423 10448
refl 10415
law 10450
subst 10417 402 10215 10449 10451
* 1 10197
= 10211 10453
= 10210 1
+ 8869 51
spec 10272 51 10273
s 8869
+ 8847 51
= 1 10459
= 10459 1
+ 8869 0
s 10462
+ 8847 0
s 10464
= 10465 193
add0 8869
law 10467
refl 10463
law 10469
subst 10466 10462 8869 10468 10470
addS 8869 0
law 10472
subst 10461 10463 10458 10471 10473
refl 10456
law 10475
subst 10460 10456 10458 10474 10476
= 10210 193
spec 10328 5 10329
refl 407
law 10480
subst 10478 69 8869 10479 10481
subst 10455 10458 10456 10477 10482
subst 10455 10456 10214 10457 10483
refl 408
law 10485
subst 10454 407 10214 10484 10486
subst 10213 10415 10216 10452 10487
subst 10213 10216 10209 10414 10488
subst 10212 408 10209 10489 10486
+ 10208 51
+ 8845 8847
+ 10223 10492
+ 10493 51
= 10494 1
+ 51 10207
+ 10205 10496
+ 10223 216
+ 51 10232
= 10498 10499
* 17 8875
+ 10501 8
+ 10501 1
+ 5 10503
= 10502 10504
all 10505
spec 34 10205 1341
spec 10506 51 10507
spec 10500 10207 10508
+ 10207 51
+ 10205 10510
+ 10492 51
+ 10223 10512
= 10513 10232
= 10512 1
+ 10206 10214
+ 8845 216
= 10517 10249
spec 10241 51 10242
spec 10518 8869 10519
+ 10206 10456
+ 8845 10459
= 10522 10234
refl 10521
law 10524
subst 10523 10456 10214 10457 10525
+ 10492 1
+ 8845 10270
= 10527 10528
+ 8870 5
+ 10530 1
= 10531 10237
all 10532
spec 23 10206 1341
spec 10533 8869 10534
spec 10529 51 10535
subst 10515 10521 10516 10526 10536
subst 10515 10516 10496 10520 10537
refl 10511
law 10539
subst 10514 10510 10496 10538 10540
+ 10493 1
+ 10223 10527
= 10542 10543
+ 10501 5
+ 10545 1
= 10546 10502
all 10547
spec 23 10205 1341
spec 10548 10207 10549
spec 10544 51 10550
subst 10495 10511 10497 10541 10551
subst 10495 10497 10209 10509 10552
s 10208
= 1 10494
+ 10208 0
s 10556
+ 10493 0
s 10558
= 10559 193
add0 10208
law 10561
refl 10557
law 10563
subst 10560 10556 10208 10562 10564
addS 10208 0
law 10566
subst 10495 10557 10554 10565 10567
refl 10491
law 10569
subst 10555 10491 10554 10568 10570
= 10201 193
= 10200 1
* 1 8869
+ 10574 5
+ 1 10575
* 17 10576
* 5 8847
+ 10578 17
+ 5 10579
* 112 10580
= 10581 1
* 17 10575
+ 70 10583
* 112 10579
+ 148 10585
= 10586 1
+ 10206 10583
+ 8845 10585
= 10589 10234
= 10585 1
* 17 10574
+ 10592 69
* 112 10578
+ 10594 348
= 10595 1
+ 10205 69
+ 10223 348
= 10598 10232
refl 10597
law 10600
subst 10599 69 8869 10479 10601
+ 1 348
= 10595 10603
= 10594 1
* 17 8869
* 1 10606
* 5 9563
= 10608 59
= 9563 1
* 8869 17
spec 10344 17 10345
* 69 17
= 9569 9363
refl 10613
law 10615
subst 10614 69 8869 10479 10616
= 1 9569
* 348 1
* 112 70
= 10619 10620
spec 9106 5 9107
spec 10621 17 10622
subst 10618 10613 10606 10623 10616
subst 10610 10613 10611 10617 10624
subst 10610 10611 10204 10612 10625
refl 10607
law 10627
subst 10609 10606 10204 10626 10628
* 10206 8869
spec 10322 8869 10323
* 70 8869
* 148 8847
= 10633 8848
refl 10632
law 10635
subst 10634 70 10206 10330 10636
= 1 10633
spec 10305 8869 10335
subst 10638 10632 10592 10639 10636
subst 10605 10632 10630 10637 10640
subst 10605 10630 10607 10631 10641
subst 10605 10607 10205 10629 10642
refl 10593
law 10644
subst 10604 10592 10205 10643 10645
subst 10596 10597 10221 10602 10646
+ 10578 1
* 112 10648
+ 10594 238
= 10649 10650
spec 9073 10574 9074
spec 10651 5 10652
subst 10591 10593 10221 10647 10653
refl 10588
law 10655
subst 10590 10583 10221 10654 10656
+ 1 10585
= 10586 10658
refl 10584
law 10660
subst 10659 70 10206 10330 10661
subst 10587 10588 10227 10657 10662
spec 9073 1 9074
spec 8221 10575 10664
subst 10582 10584 10227 10663 10665
subst 10582 10227 10208 10244 10666
= 10200 238
= 10199 1
+ 10575 1
+ 10579 5
= 10671 1
+ 10574 13
+ 10578 8
+ 5 10648
= 10674 10675
* 17 8872
+ 10677 8
+ 10677 1
+ 5 10679
= 10678 10680
all 10681
spec 34 10574 1341
spec 10682 1 10683
spec 10676 5 10684
+ 10574 8
+ 10578 18
= 10687 10648
refl 10686
law 10689
subst 10688 8 13 8421 10690
+ 10579 1
+ 10578 25
= 10692 10693
+ 10677 5
+ 10695 1
= 10696 10678
all 10697
spec 23 10574 1341
spec 10698 5 10699
spec 10694 1 10700
subst 10672 10686 10673 10691 10701
subst 10672 10673 10576 10685 10702
= 10199 13
= 10198 1
* 5 10215
* 17 10218
= 10707 1
+ 5 10574
spec 7550 10574 7551
* 5 10206
+ 8205 10711
* 17 8845
+ 8208 10713
= 10714 1
+ 5 10711
+ 17 10713
= 10717 25
= 10713 1
* 64 17
spec 9176 17 9177
* 59 17
* 69 112
= 10723 9363
refl 10722
law 10725
subst 10724 59 64 10298 10726
= 1 10723
spec 84 17 10308
subst 10728 10722 10711 10729 10726
subst 10719 10722 10720 10727 10730
subst 10719 10720 10574 10721 10731
refl 10716
law 10733
subst 10718 10711 10574 10732 10734
+ 1 10713
= 10714 10736
refl 10712
law 10738
subst 10737 8205 5 8231 10739
subst 10715 10716 10709 10735 10740
spec 8238 10206 8239
subst 10708 10712 10709 10741 10742
subst 10708 10709 10575 10710 10743
= 10198 70
refl 403
law 10746
subst 10745 402 10215 10449 10747
subst 10705 10706 10575 10744 10748
refl 404
law 10750
subst 10704 403 10575 10749 10751
subst 10669 10670 10576 10703 10752
refl 405
law 10754
subst 10668 404 10576 10753 10755
subst 10573 10577 10208 10667 10756
refl 406
law 10758
subst 10572 405 10208 10757 10759
subst 10202 10554 10491 10571 10760
subst 10202 10491 10209 10553 10761
subst 10202 10209 408 10490 10762
gen 10763
gen 10764
gen 10765
mp 412 10196 10766
intro 10767
* 3128 5
* 3393 1
s 10770
= 10769 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
= 58 364
imp 10779 89
all 10780
spec 6274 193 1341
spec 220 1 1341
mp 220 10782 10783
imp 635 186
imp 6125 10785
spec 9853 17 9854
spec 10786 112 10787
+ 193 5
= 10789 17
spec 421 5 1341
+ 6 17
= 10792 1
+ 51 13
+ 168 5
= 1 10795
= 10795 1
+ 51 17
+ 10798 5
= 10799 1
+ 51 18
= 10801 216
refl 9706
law 10803
subst 10802 8 13 8421 10804
+ 10798 1
+ 51 25
= 10806 10807
spec 10253 5 10254
spec 10808 1 10809
subst 10800 9706 10794 10805 10810
= 10795 13
= 168 1
+ 5 51
spec 7550 51 7551
+ 17 51
= 1 10816
= 10816 1
+ 17 0
s 10819
= 10820 193
add0 5
law 10822
refl 3220
law 10824
subst 10821 3219 5 10823 10825
addS 5 0
law 10827
subst 10818 3220 6 10826 10828
refl 10814
law 10830
subst 10817 10814 6 10829 10831
subst 10813 10814 8372 10815 10832
refl 7
law 10834
subst 10812 6 8372 10833 10835
subst 10797 10251 10794 10811 10836
subst 10796 7 10794 10837 10835
+ 216 5
spec 10253 1 10254
spec 10252 5 10840
= 10792 42
= 6 1
+ 1 51
spec 15 1 1341
spec 14 51 10845
= 1 10814
= 10814 1
s 3207
= 3220 193
add0 1
law 10851
refl 10849
law 10853
subst 10850 3207 1 10852 10854
addS 1 0
law 10856
subst 10848 10849 193 10855 10857
refl 10844
law 10859
subst 10847 10844 193 10858 10860
subst 10843 10844 216 10846 10861
refl 10789
law 10863
subst 10842 193 216 10862 10864
subst 10793 10839 10794 10841 10865
subst 10793 10794 7 10838 10866
subst 10793 7 17 1341 10867
mp 10790 10791 10868
intro 10869
mp 423 10788 10870
mp 3545 10871 1341
mp 7572 10784 10872
* 6428 5
s 10119
= 10874 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
* 3128 1
* 3127 3127
* 3127 10884
s 10885
= 10883 10886
imp 10887 89
all 10888
= 216 3127
imp 10890 89
all 10891
imp 10892 89
spec 346 380 1341
= 216 568
imp 10895 89
all 10896
imp 10897 89
imp 229 10898
imp 7743 10899
spec 236 168 1341
spec 10900 364 10901
mp 7739 10902 7774
mp 6321 10903 1341
mp 10893 10894 10904
* 563 690
s 10906
* 10907 5
s 10104
= 10908 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
* 561 17
* 561 6427
* 10917 10918
+ 10919 5
* 6428 10920
= 10921 10875
imp 10922 89
all 10923
imp 10924 89
* 283 3127
* 4162 10926
+ 10927 1
spec 10914 10928 1341
* 3128 10928
* 3393 10927
s 10931
= 10930 10932
spec 10923 10927 1341
= 10921 1
* 3128 10927
+ 10936 10883
* 6428 10919
+ 10938 10874
= 10939 1
+ 10936 10886
* 6427 6427
* 6427 10942
s 10943
+ 10938 10944
= 10945 1
* 513 10927
s 10947
+ 10936 10948
* 1105 10919
s 10950
+ 10938 10951
= 10952 1
+ 3128 513
* 10954 10927
s 10955
+ 6428 1105
* 10957 10919
s 10958
* 1 10919
s 10960
= 10959 10961
= 1 3442
= 3442 1
+ 283 168
* 10965 512
s 10966
+ 561 283
* 10968 519
s 10969
= 10970 1
+ 3127 513
s 10972
= 1 10957
+ 6428 1
+ 6427 1
s 10976
= 10975 10977
spec 11 3127 1341
spec 10978 513 10979
refl 10954
law 10981
subst 10974 10954 10973 10980 10982
= 10970 193
* 10968 1
+ 571 288
= 10985 10986
+ 563 5
* 10988 1
+ 4932 59
= 10989 10990
all 10991
spec 80 283 1341
spec 10992 168 10993
spec 10987 512 10994
refl 10967
law 10996
subst 10984 10966 10972 10995 10997
subst 10971 10973 10954 10983 10998
* 1 519
s 11000
= 3442 11001
+ 283 17
s 11003
= 1 10968
addS 283 17
law 11006
refl 10965
law 11008
subst 11005 10965 11004 11007 11009
= 563 193
+ 561 112
= 1 11012
refl 11003
law 11014
subst 11013 11003 127 1341 11015
refl 561
law 11017
subst 11011 127 11003 11016 11018
subst 8384 11004 10965 11010 11019
refl 3393
law 11021
subst 11002 561 10965 11020 11022
subst 10964 10967 10954 10999 11023
subst 10963 3393 10954 11024 11022
refl 10956
law 11026
subst 10962 10954 3393 11025 11027
+ 10936 10947
s 11029
+ 10938 10950
s 11031
= 11032 193
= 1 10958
* 10957 1
* 6428 1
* 1105 1
+ 11036 11037
= 11035 11038
+ 10907 5
* 11040 1
* 10907 1
+ 11042 59
= 11041 11043
all 11044
spec 80 3128 1341
spec 11045 513 11046
spec 11039 10927 11047
refl 10955
law 11049
subst 11034 10955 11029 11048 11050
refl 11030
law 11052
subst 11033 11029 10955 11051 11053
addS 10936 10947
law 11055
subst 10953 11030 10956 11054 11056
subst 10953 10956 10932 11028 11057
+ 10938 193
= 10945 11059
= 1 10950
= 10950 1
* 168 4162
* 512 10926
* 11063 11064
* 519 10918
* 1 11066
= 11067 10943
* 283 10917
= 1 11069
= 11069 1
* 283 738
* 561 3907
= 11073 571
refl 11072
law 11075
subst 11074 738 512 1341 11076
+ 10578 8845
+ 8869 11078
+ 5 11079
= 1 11073
= 11073 1
+ 5 8869
* 9014 11083
* 8354 8852
= 11085 1
+ 11083 11078
+ 8852 1
+ 17 10270
= 11088 11089
spec 8113 8869 8114
spec 11090 11078 11091
* 51 11083
* 112 11083
+ 11093 11094
* 51 8852
* 127 8852
+ 11096 11097
= 11098 1
+ 11083 11094
+ 8852 11097
= 11101 11088
= 11097 1
+ 8845 10578
+ 1 8870
= 10238 11105
spec 15 8845 1341
spec 11106 10578 11107
* 112 8869
+ 148 11109
* 127 8847
+ 146 11111
= 11112 1
+ 8845 11109
+ 8870 11111
= 11115 10238
= 11111 1
* 5 348
* 17 8840
= 11119 70
refl 11118
law 11121
subst 11120 348 8847 9268 11122
* 8845 17
* 8870 1
* 17 8716
= 11125 11126
spec 10306 112 10307
spec 11127 17 11128
* 148 17
* 146 112
= 11131 9363
refl 11130
law 11133
subst 11132 148 8845 9604 11134
= 1 11131
* 146 1
* 127 70
= 11137 11138
spec 9579 5 9580
spec 11139 17 11140
subst 11136 11130 11109 11141 11134
subst 11117 11130 11124 11135 11142
subst 11117 11124 11118 11129 11143
subst 11117 11118 10578 11123 11144
refl 11114
law 11146
subst 11116 11109 10578 11145 11147
+ 1 11111
= 11112 11149
refl 11110
law 11151
subst 11150 148 8845 9604 11152
subst 11113 11114 11104 11148 11153
* 127 25
+ 146 8716
= 11155 11156
* 364 8
+ 8718 8369
= 11158 11159
all 11160
spec 74 112 1341
spec 11161 5 11162
spec 11157 8869 11163
subst 11103 11110 11104 11154 11164
subst 11103 11104 11078 11108 11165
refl 11100
law 11167
subst 11102 11094 11078 11166 11168
+ 1 11097
= 11098 11170
= 11096 1
* 51 8869
+ 719 11173
+ 1291 9650
= 11175 1
+ 5 11173
+ 17 9650
= 11178 25
spec 56 8869 1341
refl 11177
law 11181
subst 11179 11173 8869 11180 11182
+ 1 9650
= 11175 11184
refl 11174
law 11186
subst 11185 719 5 9664 11187
subst 11176 11177 11083 11183 11188
spec 9671 8869 9677
subst 11172 11174 11083 11189 11190
refl 11095
law 11192
subst 11171 11093 11083 11191 11193
subst 11099 11100 11087 11169 11194
spec 9772 11083 9773
subst 11086 11095 11087 11195 11196
subst 11086 11087 11080 11092 11197
* 9014 738
* 8354 3907
= 11200 9770
= 3907 1
* 10798 5
* 9014 17
= 11204 1
+ 719 69
+ 1291 348
= 11207 1
+ 5 69
+ 17 348
= 11210 25
refl 11209
law 11212
subst 11211 69 8869 10479 11213
= 11207 10603
refl 11206
law 11216
subst 11215 719 5 9664 11217
subst 11208 11209 11083 11214 11218
= 9751 9754
spec 8376 17 8377
spec 11220 5 11221
subst 11205 11206 11083 11219 11222
= 3907 10206
= 283 1
spec 5955 51 5956
= 1 9222
= 9222 1
= 9227 193
add0 17
law 11230
refl 10820
law 11232
subst 11229 10819 17 11231 11233
addS 17 0
law 11235
subst 11228 10820 168 11234 11236
refl 10816
law 11238
subst 11227 10816 168 11237 11239
subst 11225 10816 10798 11226 11240
refl 738
law 11242
subst 11224 168 10798 11241 11243
subst 11202 11203 11083 11223 11244
refl 11199
law 11246
subst 11201 738 11083 11245 11247
* 1 3907
= 11073 11249
subst 11250 283 9014 9240 11076
subst 11082 11199 11084 11248 11251
subst 11082 11084 11080 11198 11252
subst 11081 11072 11080 11253 11076
+ 5 8845
* 10798 11255
+ 17 8870
* 9014 11257
= 11258 1
+ 8869 10578
+ 11255 11260
+ 8847 10677
+ 11257 11262
= 11263 1
+ 8845 11260
+ 5 11265
+ 8870 11262
+ 17 11267
= 11268 25
= 11267 1
+ 8869 11104
+ 8870 10677
+ 8847 11272
= 11273 10270
refl 11271
law 11275
subst 11274 11104 11078 11108 11276
+ 8870 10270
+ 8847 10238
= 11278 11279
+ 8985 8
+ 8985 1
+ 5 11282
= 11281 11283
all 11284
spec 34 8845 1341
spec 11285 8869 11286
spec 11280 10578 11287
subst 11270 11271 11079 11277 11288
refl 11266
law 11290
subst 11269 11265 11079 11289 11291
+ 11257 1
+ 17 10238
= 11293 11294
spec 8113 8845 8114
spec 11295 11260 11296
subst 11264 11266 11080 11292 11297
* 51 11255
* 17 11255
+ 11299 11300
* 51 11257
* 112 11257
+ 11302 11303
= 11304 1
+ 11255 11300
+ 11257 11303
= 11307 11293
= 11303 1
+ 69 10713
* 112 8870
+ 348 11311
= 11312 1
+ 8869 10713
+ 8847 11311
= 11315 10270
= 11311 1
* 8869 112
spec 10344 112 10345
* 348 127
= 11320 8708
refl 10723
law 11322
subst 11321 69 8869 10479 11323
= 1 11320
spec 10621 112 10622
subst 11325 10723 10713 11326 11323
subst 11317 10723 11318 11324 11327
subst 11317 11318 10578 11319 11328
refl 11314
law 11330
subst 11316 10713 10578 11329 11331
+ 1 11311
= 11312 11333
refl 11310
law 11335
subst 11334 69 8869 10479 11336
subst 11313 11314 11260 11332 11337
* 112 25
+ 348 238
= 11339 11340
spec 9073 5 9074
spec 11341 8845 11342
subst 11309 11310 11260 11338 11343
refl 11306
law 11345
subst 11308 11300 11260 11344 11346
+ 1 11303
= 11304 11348
= 11302 1
+ 719 10381
* 51 8870
+ 1291 11352
= 11353 1
+ 5 10381
+ 17 11352
= 11356 25
spec 56 8845 1341
refl 11355
law 11359
subst 11357 10381 8845 11358 11360
+ 1 11352
= 11353 11362
refl 11351
law 11364
subst 11363 719 5 9664 11365
subst 11354 11355 11255 11361 11366
spec 9671 8845 9677
subst 11350 11351 11255 11367 11368
refl 11301
law 11370
subst 11349 11299 11255 11369 11371
subst 11305 11306 11261 11347 11372
spec 11220 11255 11221
subst 11259 11301 11261 11373 11374
subst 11259 11261 11080 11298 11375
* 10798 4162
* 9014 10917
= 11378 9751
= 10917 1
* 9014 5
* 8354 17
= 11382 1
+ 719 148
+ 1291 146
= 11385 1
+ 5 148
+ 17 146
= 11388 25
refl 11387
law 11390
subst 11389 148 8845 9604 11391
+ 1 146
= 11385 11393
refl 11384
law 11395
subst 11394 719 5 9664 11396
subst 11386 11387 11255 11392 11397
spec 9772 5 9773
subst 11383 11384 11255 11398 11399
= 10917 10206
refl 4162
law 11402
subst 11401 283 9014 9240 11403
subst 11380 11381 11255 11400 11404
refl 11377
law 11406
subst 11379 4162 11255 11405 11407
* 1 10917
= 11069 11409
refl 11063
law 11411
subst 11410 168 10798 11241 11412
subst 11071 11377 11256 11408 11413
subst 11071 11256 11080 11376 11414
subst 11071 11080 11072 11254 11415
subst 11071 11072 3127 11077 11416
subst 11070 11063 3127 11417 11412
* 6427 1
= 11419 10943
= 1 11066
= 11066 1
* 512 283
* 11423 3127
* 519 561
* 11425 6427
* 1 6427
= 11426 11427
* 519 1
= 11429 11000
spec 66 512 1341
spec 11430 283 11431
refl 11424
law 11433
subst 11428 11423 3127 11432 11434
= 1 11426
* 11425 1
* 519 571
= 11437 11438
* 690 5
* 11440 1
* 690 59
= 11441 11442
all 11443
spec 86 512 1341
spec 11444 283 11445
spec 11439 3127 11446
subst 11436 11424 11064 11447 11434
subst 11422 11424 10884 11435 11448
refl 11064
law 11450
subst 11421 11064 10884 11449 11451
refl 10885
law 11453
subst 11420 10884 11064 11452 11454
subst 11068 3127 11063 11418 11455
* 10917 1
* 1105 11457
* 11069 11429
= 11458 11459
* 3377 59
* 690 1
* 568 11462
= 11461 11463
all 11464
* 4944 59
* 831 70
= 11466 11467
all 11468
all 11469
spec 354 168 1341
spec 11470 512 11471
spec 11465 4162 11472
spec 11460 10926 11473
subst 11062 11065 10885 11456 11474
refl 10947
law 11476
subst 11061 10947 10885 11475 11477
refl 10941
law 11479
subst 11060 10885 10947 11478 11480
subst 10946 10949 10932 11058 11481
+ 10938 1
= 10939 11483
refl 10937
law 11485
subst 11484 10883 10886 1341 11486
subst 10940 10941 10932 11482 11487
+ 10919 1
* 6428 11489
+ 10938 11036
= 11490 11491
* 10907 8
+ 10908 11042
= 11493 11494
all 11495
spec 74 3128 1341
spec 11496 10927 11497
spec 11492 1 11498
subst 10935 10937 10932 11488 11499
mp 10933 10934 11500
intro 11501
mp 10925 10929 11502
intro 11503
mp 10916 1341 11504
intro 11505
gen 11506
mp 10889 10905 11507
intro 11508
dne 11509
mp 10882 1341 11510
intro 11511
gen 11512
mp 10781 10873 11513
intro 11514
dne 11515
mp 10778 1341 11516
intro 11517
gen 11518
mp 378 1341 11519
intro 11520
dne 11521
intro 11522
intro 11523
intro 11524
intro 11525
gen 11526
gen 11527
gen 11528
gen 11529
mp 401 10768 11530
intro 11531
* 8840 69
= 11533 1
* 112 83
* 112 69
* 127 11536
= 11537 1
* 112 9175
* 146 148
= 1 11540
spec 11139 70 11140
refl 350
law 11543
subst 11541 350 11539 11542 11544
= 11537 8716
= 11536 1
* 17 148
= 1 11548
= 11548 1
= 11548 70
refl 9175
law 11552
subst 11551 70 10206 10330 11553
subst 11550 10711 10574 10732 11554
subst 11549 9175 10574 11555 11553
* 17 64
= 11109 1
* 1 69
= 11118 59
refl 11559
law 11561
subst 11560 69 8869 10479 11562
* 10206 5
spec 10322 5 10323
* 70 5
= 11130 10206
refl 11566
law 11568
subst 11567 70 10206 10330 11569
= 1 11130
spec 10305 5 10335
subst 11571 11566 11557 11572 11569
subst 11558 11566 11564 11570 11573
subst 11558 11564 11559 11565 11574
subst 11558 11559 10574 11563 11575
= 11536 238
refl 83
law 11578
subst 11577 59 64 10298 11579
subst 11547 11557 10574 11576 11580
subst 11547 10574 9175 11556 11581
refl 11535
law 11583
subst 11546 83 9175 11582 11584
subst 11538 11539 350 11545 11585
spec 9578 59 9581
subst 11534 11535 350 11586 11587
gen 11588
gen 11589
gen 11590
gen 11591
mp 355 11532 11592
intro 11593
spec 337 1 1341
mp 229 11595 1341
* 17 10203
s 11597
= 858 11598
imp 11599 89
all 11600
imp 11601 89
s 59
* 6 11603
= 11604 341
spec 11600 11603 1341
s 64
* 193 11607
* 1 1
* 1 11609
s 11610
= 11608 11611
subst 1442 5 193 1341 1444
* 6 5
s 11614
* 4385 11615
= 11616 1
+ 11609 11610
+ 11609 11618
+ 11609 11619
+ 1 11620
+ 1 11621
+ 1 11622
+ 51 11623
+ 51 11624
* 193 193
* 193 11626
s 11627
* 6 6
* 6 11629
s 11630
= 1 11631
= 11631 1
+ 11624 51
+ 339 340
+ 339 11635
+ 339 11636
+ 5 11637
+ 5 11638
+ 5 11639
+ 51 11640
+ 11641 51
= 11642 1
+ 11623 51
+ 51 11644
+ 11640 51
+ 51 11646
= 11647 216
= 11646 1
+ 51 11622
+ 1 11650
spec 9707 11622 9709
+ 11622 51
+ 1 11653
+ 11639 51
+ 5 11655
= 11656 8
= 11655 1
+ 51 11621
+ 1 11659
spec 9707 11621 9709
+ 11621 51
+ 1 11662
+ 11638 51
+ 5 11664
= 11665 8
= 11664 1
+ 51 11620
+ 1 11668
spec 9707 11620 9709
+ 11620 51
+ 1 11671
+ 11637 51
+ 5 11673
= 11674 8
= 11673 1
+ 51 11619
+ 11609 11677
+ 339 216
+ 339 1
+ 51 11680
= 11679 11681
+ 10203 8
+ 10203 1
+ 5 11684
= 11683 11685
all 11686
spec 34 11609 1341
spec 11687 51 11688
spec 11682 11619 11689
+ 11619 51
+ 11609 11691
+ 11636 51
+ 339 11693
= 11694 11680
= 11693 1
+ 51 11618
+ 11609 11697
spec 11682 11618 11689
+ 11618 51
+ 11609 11700
+ 11635 51
+ 339 11702
= 11703 11680
= 11702 1
+ 51 11610
+ 11609 11706
spec 11682 11610 11689
+ 11610 51
+ 11609 11709
+ 340 51
+ 339 11711
= 11712 11680
+ 340 1
+ 1 340
= 11714 11715
spec 15 11610 1341
spec 11716 51 11717
refl 11710
law 11719
subst 11713 11709 11706 11718 11720
+ 11635 1
+ 339 11714
= 11722 11723
+ 10203 5
+ 11725 1
= 11726 11683
all 11727
spec 23 11609 1341
spec 11728 11610 11729
spec 11724 51 11730
subst 11705 11710 11707 11721 11731
subst 11705 11707 11697 11708 11732
refl 11701
law 11734
subst 11704 11700 11697 11733 11735
+ 11636 1
+ 339 11722
= 11737 11738
spec 11728 11618 11729
spec 11739 51 11740
subst 11696 11701 11698 11736 11741
subst 11696 11698 11677 11699 11742
refl 11692
law 11744
subst 11695 11691 11677 11743 11745
+ 11637 1
+ 339 11737
= 11747 11748
spec 11728 11619 11729
spec 11749 51 11750
subst 11676 11692 11678 11746 11751
subst 11676 11678 11668 11690 11752
refl 11672
law 11754
subst 11675 11671 11668 11753 11755
+ 11638 1
+ 5 11747
= 11757 11758
spec 22 11620 2036
spec 11759 51 11760
subst 11667 11672 11669 11756 11761
subst 11667 11669 11659 11670 11762
refl 11663
law 11764
subst 11666 11662 11659 11763 11765
+ 11639 1
+ 5 11757
= 11767 11768
spec 22 11621 2036
spec 11769 51 11770
subst 11658 11663 11660 11766 11771
subst 11658 11660 11650 11661 11772
refl 11654
law 11774
subst 11657 11653 11650 11773 11775
+ 11640 1
+ 5 11767
= 11777 11778
spec 22 11622 2036
spec 11779 51 11780
subst 11649 11654 11651 11776 11781
subst 11649 11651 11624 11652 11782
refl 11645
law 11784
subst 11648 11644 11624 11783 11785
+ 11641 1
+ 51 11777
= 11787 11788
spec 10253 11623 10254
spec 11789 51 11790
subst 11643 11645 11625 11786 11791
s 11624
= 1 11642
+ 11624 0
s 11795
+ 11641 0
s 11797
= 11798 193
add0 11624
law 11800
refl 11796
law 11802
subst 11799 11795 11624 11801 11803
addS 11624 0
law 11805
subst 11643 11796 11793 11804 11806
refl 11634
law 11808
subst 11794 11634 11793 11807 11809
= 11631 193
= 11630 1
+ 1 11609
+ 1 11813
+ 51 11814
* 216 11815
+ 5 339
+ 5 11817
+ 51 11818
* 8372 11819
= 11820 1
+ 1 11619
+ 11815 11822
+ 5 11636
+ 11819 11824
= 11825 1
+ 11814 11822
+ 51 11827
+ 11818 11824
+ 51 11829
= 11830 216
= 11829 1
+ 11813 11822
+ 1 11833
+ 11817 11824
+ 5 11835
= 11836 8
= 11835 1
+ 11609 11822
+ 1 11839
+ 339 11824
+ 5 11841
= 11842 8
+ 339 8
+ 5 11680
= 11844 11845
spec 11687 1 11688
spec 11846 11619 11847
refl 11840
law 11849
subst 11843 11839 11621 11848 11850
+ 11817 1
= 11852 11845
spec 22 11609 2036
spec 11853 11822 11854
subst 11838 11840 11622 11851 11855
refl 11834
law 11857
subst 11837 11833 11622 11856 11858
+ 11818 1
+ 5 11852
= 11860 11861
spec 22 11813 2036
spec 11862 11822 11863
subst 11832 11834 11623 11859 11864
refl 11828
law 11866
subst 11831 11827 11623 11865 11867
+ 11819 1
+ 51 11860
= 11869 11870
spec 10253 11814 10254
spec 11871 11822 11872
subst 11826 11828 11624 11868 11873
* 51 11815
* 1 11815
+ 11875 11876
* 51 11819
* 5 11819
+ 11878 11879
= 11880 1
+ 11815 11876
+ 11819 11879
= 11883 11869
= 11879 1
* 1 11814
+ 52 11886
* 5 11818
+ 8205 11888
= 11889 1
+ 1 11886
+ 5 11888
= 11892 8
= 11888 1
* 1 11813
+ 11609 11895
* 5 11817
+ 339 11897
= 11898 11680
* 5 8
+ 339 59
= 11900 11901
spec 73 1 8259
spec 11902 11609 11903
refl 11896
law 11905
subst 11899 11895 11618 11904 11906
spec 11902 11813 11903
subst 11894 11896 11619 11907 11908
refl 11891
law 11910
subst 11893 11886 11619 11909 11911
+ 1 11888
= 11889 11913
refl 11887
law 11915
subst 11914 52 1 8267 11916
subst 11890 11891 11822 11912 11917
spec 8274 11814 8275
subst 11885 11887 11822 11918 11919
refl 11882
law 11921
subst 11884 11876 11822 11920 11922
+ 1 11879
= 11880 11924
= 11878 1
* 51 11814
+ 10378 11927
* 51 11818
+ 10378 11929
= 11930 1
+ 51 11927
+ 51 11929
= 11933 216
= 11929 1
* 51 11813
+ 55 11936
* 51 11817
+ 719 11938
= 11939 1
+ 1 11936
+ 5 11938
= 11942 8
= 11938 1
* 51 11609
+ 55 11945
* 51 339
+ 719 11947
= 11948 1
+ 1 11945
+ 5 11947
= 11951 8
spec 56 11609 1341
refl 11950
law 11954
subst 11952 11945 11609 11953 11955
+ 1 11947
= 11948 11957
refl 11946
law 11959
subst 11958 55 1 8775 11960
subst 11949 11950 11813 11956 11961
spec 9675 1 9676
spec 9674 11609 11963
subst 11944 11946 11813 11962 11964
refl 11941
law 11966
subst 11943 11936 11813 11965 11967
+ 1 11938
= 11939 11969
refl 11937
law 11971
subst 11970 55 1 8775 11972
subst 11940 11941 11814 11968 11973
spec 9674 11813 11963
subst 11935 11937 11814 11974 11975
refl 11932
law 11977
subst 11934 11927 11814 11976 11978
+ 1 11929
= 11930 11980
refl 11928
law 11982
subst 11981 10378 51 10393 11983
subst 11931 11932 11815 11979 11984
spec 10400 11814 10401
subst 11926 11928 11815 11985 11986
refl 11877
law 11988
subst 11925 11875 11815 11987 11989
subst 11881 11882 11823 11923 11990
spec 8376 1 8377
spec 8375 11815 11992
subst 11821 11877 11823 11991 11993
subst 11821 11823 11624 11874 11994
* 216 11626
* 8372 11629
= 11997 8373
= 11629 1
* 216 216
* 8372 8372
= 12001 1
+ 216 11813
spec 10252 11813 10840
* 1 216
+ 10398 12005
* 51 8372
* 5 8372
+ 12007 12008
= 12009 1
+ 216 12005
+ 8372 12008
= 12012 10251
= 12008 1
+ 52 11609
+ 8205 339
+ 1 339
= 12016 12017
refl 12015
law 12019
subst 12018 52 1 8267 12020
spec 8274 1 8275
subst 12014 12015 11813 12021 12022
refl 12011
law 12024
subst 12013 12005 11813 12023 12025
+ 1 12008
= 12009 12027
= 12007 1
+ 10378 719
= 12030 1
+ 51 55
+ 51 719
= 12033 216
refl 12032
law 12035
subst 12034 55 1 8775 12036
+ 1 719
= 12030 12038
refl 10399
law 12040
subst 12039 10378 51 10393 12041
subst 12031 12032 216 12037 12042
spec 10400 1 10401
subst 12029 10399 216 12043 12044
refl 12006
law 12046
subst 12028 10398 216 12045 12047
subst 12010 12011 12003 12026 12048
spec 8375 216 11992
subst 12002 12006 12003 12049 12050
subst 12002 12003 11815 12004 12051
* 216 193
* 8372 6
= 12054 8373
refl 12053
law 12056
subst 12055 193 216 10862 12057
* 1 6
= 11629 12059
refl 11626
law 12061
subst 12060 193 216 10862 12062
subst 11999 12053 12000 12058 12063
subst 11999 12000 11815 12052 12064
refl 11996
law 12066
subst 11998 11626 11815 12065 12067
* 1 11629
= 11630 12069
refl 11627
law 12071
subst 12070 193 216 10862 12072
subst 11812 11996 11816 12068 12073
subst 11812 11816 11624 11995 12074
refl 11628
law 12076
subst 11811 11627 11624 12075 12077
subst 11633 11793 11634 11810 12078
subst 11633 11634 11625 11792 12079
subst 11632 11628 11625 12080 12077
+ 51 216
+ 51 11813
* 12082 12083
+ 51 8372
+ 51 11817
* 12085 12086
= 12087 1
+ 1 11822
+ 51 12089
+ 12083 12090
+ 5 11824
+ 51 12092
+ 12086 12093
= 12094 1
+ 11813 12090
+ 51 12096
+ 11817 12093
+ 51 12098
= 12099 216
= 12098 1
+ 11609 12090
+ 1 12102
+ 339 12093
+ 5 12104
= 12105 8
= 12104 1
+ 11609 12089
+ 51 12108
+ 339 12092
+ 51 12110
= 12111 216
= 12110 1
spec 11846 11822 11847
subst 12113 11840 11622 11851 12114
refl 12109
law 12116
subst 12112 12108 11622 12115 12117
spec 11682 12089 11689
subst 12107 12109 11650 12118 12119
refl 12103
law 12121
subst 12106 12102 11650 12120 12122
spec 11853 12090 11854
subst 12101 12103 11651 12123 12124
subst 12101 11651 11624 11652 12125
refl 12097
law 12127
subst 12100 12096 11624 12126 12128
+ 12086 1
+ 51 11852
= 12130 12131
spec 10253 11813 10254
spec 12132 12090 12133
subst 12095 12097 11625 12129 12134
* 51 12083
* 216 12083
+ 12136 12137
* 51 12086
* 8372 12086
+ 12139 12140
= 12141 1
+ 12083 12137
+ 12086 12140
= 12144 12130
= 12140 1
+ 1 11618
+ 12083 12147
+ 5 11635
+ 12086 12149
= 12150 1
+ 11813 12147
+ 51 12152
+ 11817 12149
+ 51 12154
= 12155 216
= 12154 1
+ 11609 12147
+ 1 12158
+ 339 12149
+ 5 12160
= 12161 8
spec 11846 11618 11847
refl 12159
law 12164
subst 12162 12158 11822 12163 12165
spec 11853 12147 11854
subst 12157 12159 12089 12166 12167
refl 12153
law 12169
subst 12156 12152 12089 12168 12170
spec 12132 12147 12133
subst 12151 12153 12090 12171 12172
* 1 12083
+ 12136 12174
* 5 12086
+ 12139 12176
= 12177 1
+ 12083 12174
+ 12086 12176
= 12180 12130
= 12176 1
+ 52 11895
+ 8205 11897
= 12184 1
+ 1 11895
+ 5 11897
= 12187 8
refl 12186
law 12189
subst 12188 11895 11618 11904 12190
+ 1 11897
= 12184 12192
refl 12183
law 12194
subst 12193 52 1 8267 12195
subst 12185 12186 12147 12191 12196
spec 8274 11813 8275
subst 12182 12183 12147 12197 12198
refl 12179
law 12200
subst 12181 12174 12147 12199 12201
+ 1 12176
= 12177 12203
= 12139 1
+ 10378 11936
+ 10378 11938
= 12207 1
+ 51 11936
+ 51 11938
= 12210 216
refl 12209
law 12212
subst 12211 11936 11813 11965 12213
= 12207 11969
refl 12206
law 12216
subst 12215 10378 51 10393 12217
subst 12208 12209 12083 12214 12218
spec 10400 11813 10401
subst 12205 12206 12083 12219 12220
refl 12175
law 12222
subst 12204 12136 12083 12221 12223
subst 12178 12179 12148 12202 12224
spec 8375 12083 11992
subst 12146 12175 12148 12225 12226
subst 12146 12148 12090 12173 12227
refl 12143
law 12229
subst 12145 12137 12090 12228 12230
+ 1 12140
= 12141 12232
refl 12138
law 12234
subst 12233 12136 12083 12221 12235
subst 12142 12143 12091 12231 12236
* 12085 1
+ 55 8373
= 12238 12239
spec 8376 216 8377
spec 12240 12083 12241
subst 12088 12138 12091 12237 12242
subst 12088 12091 11625 12135 12243
* 193 1
s 12245
* 12082 12246
* 12085 11615
= 12248 12238
= 11615 1
+ 11813 51
+ 11817 51
= 12252 1
+ 51 11609
+ 1 12254
spec 9707 11609 9709
+ 11609 51
+ 1 12257
+ 339 51
+ 5 12259
= 12260 8
= 11680 12017
spec 15 11609 1341
spec 12262 51 12263
refl 12258
law 12265
subst 12261 12257 12254 12264 12266
spec 11853 51 11854
subst 12253 12258 12255 12267 12268
subst 12253 12255 12083 12256 12269
s 11813
= 1 12252
+ 11813 0
s 12273
+ 11817 0
s 12275
= 12276 193
add0 11813
law 12278
refl 12274
law 12280
subst 12277 12273 11813 12279 12281
addS 11813 0
law 12283
subst 12253 12274 12271 12282 12284
refl 12251
law 12286
subst 12272 12251 12271 12285 12287
= 11615 193
= 11614 1
* 216 1
* 8372 5
= 12292 1
+ 55 11609
+ 719 339
= 12295 12017
refl 12294
law 12297
subst 12296 55 1 8775 12298
spec 8375 1 11992
subst 12293 12294 11813 12299 12300
= 11614 64
refl 12245
law 12303
subst 12302 193 216 10862 12304
subst 12290 12291 11813 12301 12305
refl 12246
law 12307
subst 12289 12245 11813 12306 12308
subst 12250 12271 12251 12288 12309
subst 12250 12251 12083 12270 12310
refl 12247
law 12312
subst 12249 12246 12083 12311 12313
* 1 11615
= 11616 12315
s 193
= 4385 1
+ 216 51
+ 8372 51
= 12320 1
+ 51 10844
+ 51 10814
= 12323 216
refl 12322
law 12325
subst 12324 10844 216 10846 12326
spec 10252 51 10840
subst 12321 12322 12082 12327 12328
s 216
= 1 12320
+ 216 0
s 12332
+ 8372 0
s 12334
= 12335 193
add0 216
law 12337
refl 12333
law 12339
subst 12336 12332 216 12338 12340
addS 216 0
law 12342
subst 12321 12333 12330 12341 12343
refl 12319
law 12345
subst 12331 12319 12330 12344 12346
= 4385 193
refl 12317
law 12349
subst 12348 193 216 10862 12350
subst 12318 12330 12319 12347 12351
subst 12318 12319 12082 12329 12352
* 12317 12246
refl 12354
law 12355
subst 12316 12317 12082 12353 12356
subst 11617 12247 12084 12314 12357
subst 11617 12084 11625 12244 12358
subst 11617 11625 11628 12081 12359
subst 11612 193 5 11613 12360
mp 11605 11606 12361
intro 12362
mp 11602 1341 12363
intro 12364
gen 12365
mp 196 11596 12366
intro 12367
dne 12368
intro 12369
gen 12370
mp 347 11594 12371
intro 12372
spec 198 1 1341
= 0 1
imp 12375 89
imp 229 12376
spec 189 0 1341
spec 12377 1 12378
mp 229 12379 1341
mp 12375 12380 3213
intro 12381
mp 192 12374 12382
intro 12383
gen 12384
mp 338 12373 12385
intro 12386
imp 316 89
all 12388
= 6808 17
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 616 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
* 193 5
spec 300 12400 1341
spec 12399 17 12401
imp 624 89
all 12403
imp 12404 89
spec 12403 1 1341
imp 6815 624
* 381 1
+ 12408 5
= 12409 512
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
imp 3872 12414
imp 12415 89
imp 12416 3881
all 12417
= 309 519
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 307 12423
imp 12424 89
= 519 318
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 307 12430
imp 12431 89
imp 12425 12432
all 12433
all 12434
spec 329 112 1341
spec 12435 17 12436
spec 12418 5 12437
spec 12407 1 12438
mp 316 12439 1341
mp 325 12406 12440
intro 12441
mp 12405 1341 12442
intro 12443
gen 12444
mp 12389 12402 12445
intro 12446
dne 12447
gen 12448
gen 12449
gen 12450
mp 336 12387 12451
intro 12452
mp 315 1341 6947
intro 12454
dne 12455
mp 307 1341 12456
mp 313 1341 1341
intro 12458
intro 12459
mp 315 1341 12460
intro 12461
dne 12462
spec 464 1 1341
= 1 6960
subst 12465 309 127 1341 6968
subst 2193 309 318 6969 12466
mp 319 12464 12467
intro 12468
mp 466 1341 12469
intro 12470
gen 12471
mp 312 12463 12472
intro 12473
dne 12474
mp 322 12457 12475
intro 12476
intro 12477
gen 12478
gen 12479
gen 12480
gen 12481
mp 330 12453 12482
intro 12483
= 289 168
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 287 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 299 12494
all 12495
= 7 168
imp 12497 89
all 12498
imp 12499 89
+ 858 5
= 12501 0
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 12500 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
ind 299
+ 58 0
= 12513 0
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 220 12518
imp 12519 89
spec 12509 0 1341
mp 220 1341 10783
* 193 0
+ 12523 0
= 12524 0
spec 12515 0 1341
* 6 0
+ 12527 0
= 12528 1
mul0 193
law 12530
add0 12523
law 12532
subst 12529 12523 0 12531 12533
mp 12525 12526 12534
intro 12535
mp 12517 12522 12536
intro 12537
mp 12520 12521 12538
intro 12539
mp 12511 12512 12540
+ 571 5
= 12542 283
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 9876 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
mp 293 1341 1341
intro 12553
intro 12554
mp 295 1341 12555
intro 12556
dne 12557
+ 4932 5
= 12559 561
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 9967 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
= 6 283
imp 12570 89
= 4098 561
imp 12572 89
all 12573
imp 12574 89
+ 571 168
= 12576 283
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
imp 12575 12581
imp 12582 89
spec 12567 6 1341
imp 10813 89
= 4103 5
imp 12586 89
all 12587
imp 12588 89
imp 12585 12589
imp 4148 12590
spec 210 6 1341
spec 12591 283 12592
mp 6146 12593 1341
mp 12571 12594 1341
mp 12575 1341 12595
+ 288 6
= 12597 168
spec 12578 1 1341
+ 568 168
= 12600 1
s 289
s 6990
= 12603 193
refl 12602
law 12605
subst 12604 289 17 1341 12606
addS 288 5
law 12608
subst 12601 12602 168 12607 12609
mp 12598 12599 12610
intro 12611
mp 12580 12596 12612
intro 12613
mp 12583 12584 12614
intro 12615
mp 12569 1341 12616
intro 12617
+ 571 0
= 12619 283
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
imp 7743 12624
imp 12625 89
spec 12567 0 1341
spec 220 112 1341
mp 7743 1341 12628
* 283 193
+ 12630 0
= 12631 168
spec 12621 193 1341
+ 7427 0
= 12634 1
+ 288 283
= 7272 1
+ 64 1
+ 64 168
= 12638 12639
= 1 561
= 1 168
refl 6
law 12643
subst 12642 6 283 1341 12644
refl 283
law 12646
subst 12641 283 6 12645 12647
+ 58 6
refl 12649
law 12650
subst 12640 6 283 12648 12651
subst 12637 12597 168 12610 12652
mulS 283 1
law 12654
add0 12630
law 12656
subst 12635 12630 12636 12655 12657
subst 12635 12636 168 12653 12658
mp 12632 12633 12659
intro 12660
mp 12623 12629 12661
intro 12662
mp 12626 12627 12663
intro 12664
mp 12569 1341 12665
intro 12666
mp 12571 12618 12667
intro 12668
dne 12669
mp 12569 1341 12670
intro 12671
gen 12672
mp 292 12558 12673
intro 12674
dne 12675
intro 12676
mp 295 1341 7162
intro 12678
dne 12679
mp 287 12677 12680
mp 12552 1341 12681
intro 12682
gen 12683
mp 298 1341 12684
intro 12685
dne 12686
intro 12687
gen 12688
mp 12496 12541 12689
gen 12690
mp 301 12484 12691
intro 12692
= 8 283
imp 12694 89
all 12695
imp 12696 89
imp 12697 268
imp 229 12698
all 12699
imp 12700 272
imp 12701 89
imp 12702 89
imp 229 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 280 12708
all 12709
= 8 0
imp 12711 89
all 12712
imp 12713 89
imp 12714 268
imp 229 12715
all 12716
imp 12717 200
imp 12718 89
imp 12719 89
imp 229 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
ind 280
= 59 168
imp 12727 89
all 12728
imp 12729 89
imp 12714 12730
imp 229 12731
all 12732
imp 102 89
imp 12733 12734
imp 12735 89
imp 12736 89
imp 220 12737
imp 12738 89
spec 12723 193 1341
= 216 0
imp 12741 89
all 12742
imp 12743 89
spec 181 0 1341
imp 108 229
imp 225 12746
all 12747
spec 125 51 1341
spec 12748 1 12749
spec 12747 0 12750
mp 229 12751 1341
mp 12714 12752 1341
mp 12744 12745 12753
intro 12754
dne 12755
intro 12756
intro 12757
gen 12758
mp 12733 1341 12759
mp 102 12760 6790
intro 12761
mp 12736 12522 12762
intro 12763
mp 12739 12740 12764
intro 12765
mp 12725 12726 12766
= 8 561
imp 12768 89
all 12769
imp 12770 89
imp 12771 268
imp 229 12772
all 12773
imp 635 89
imp 12774 12775
imp 12776 89
imp 12777 89
imp 229 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
* 5 168
= 216 12784
imp 12785 89
all 12786
imp 12787 89
* 17 283
= 59 12789
imp 12790 89
all 12791
imp 12792 89
imp 12697 12793
imp 229 12794
all 12795
= 113 12784
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 12796 12801
imp 12802 89
imp 12803 89
imp 12788 12804
imp 12805 89
spec 12781 12059 1341
= 216 168
imp 12808 89
all 12809
imp 12810 89
spec 236 1 1341
spec 235 6 12812
mp 229 12813 1341
spec 220 5 1341
mp 12811 12814 12815
mp 12788 1341 12816
imp 12642 89
= 70 112
imp 12819 89
all 12820
imp 12821 89
= 70 148
imp 12823 89
all 12824
imp 12825 89
imp 12822 12826
spec 249 1 1341
spec 248 5 12828
spec 12827 168 12829
imp 363 416
imp 229 12831
spec 12832 1 1341
mp 229 12833 1341
spec 251 17 10085
spec 209 168 7524
mp 12697 12836 1341
mp 12818 12837 1341
mp 287 12835 12838
mp 264 12834 12839
mp 268 12830 12840
mp 12793 1341 12841
intro 12842
= 64 12784
spec 12791 5 1341
= 10206 12789
subst 1218 1 168 1341 3212
* 1 283
= 288 12848
spec 66 168 1341
spec 12849 5 12850
subst 12846 168 1 12847 12851
mp 12844 12845 12852
intro 12853
mp 12793 1341 12854
intro 12855
mp 12818 12843 12856
intro 12857
dne 12858
intro 12859
intro 12860
gen 12861
mp 12796 1341 12862
= 8 12784
imp 12864 89
all 12865
imp 12866 89
spec 3578 1 3579
spec 7685 12059 12868
mp 121 12869 1341
spec 259 1 1341
spec 258 6 12871
mp 12811 12872 12815
mp 12867 12870 12873
mp 12800 12863 12874
intro 12875
mp 12803 12817 12876
intro 12877
mp 12806 12807 12878
intro 12879
intro 12880
mp 121 1341 1341
intro 12882
intro 12883
mp 273 1341 12884
intro 12885
dne 12886
mp 121 12881 12887
intro 12888
mp 271 1341 1341
intro 12890
intro 12891
mp 273 1341 12892
intro 12893
dne 12894
mp 271 12889 12895
intro 12896
mp 274 1341 1341
intro 12898
intro 12899
mp 276 1341 12900
intro 12901
dne 12902
mp 274 12897 12903
intro 12904
mp 276 1341 6103
intro 12906
dne 12907
mp 229 12905 12908
intro 12909
mp 277 12910 1341
mp 12783 1341 12911
intro 12912
gen 12913
mp 279 1341 12914
intro 12915
dne 12916
intro 12917
gen 12918
mp 12710 12767 12919
gen 12920
mp 282 12693 12921
intro 12922
+ 8208 1
= 12924 69
imp 12925 89
all 12926
imp 12927 89
= 25 8208
imp 12929 89
all 12930
imp 12931 89
= 113 9059
imp 12933 89
all 12934
imp 12935 89
+ 9059 1
= 12937 5
imp 12938 89
all 12939
imp 12940 89
imp 12941 121
imp 12936 12942
spec 7686 8205 7687
spec 12943 59 12944
= 5 8205
spec 7531 8205 7532
= 1 8208
refl 8205
law 12949
subst 12948 8205 5 8231 12950
mp 12946 12947 12951
mp 12932 12945 12952
= 12937 148
imp 12954 89
all 12955
imp 12956 89
imp 229 12957
imp 9898 12958
= 147 9070
imp 12960 89
all 12961
imp 12962 89
imp 108 12963
imp 7735 12964
all 12965
= 3567 112
imp 12967 89
all 12968
imp 12969 89
* 364 17
+ 12971 1
= 12972 148
imp 12973 89
all 12974
imp 12975 89
imp 108 12976
imp 12970 12977
all 12978
all 12979
spec 157 5 1341
spec 12980 5 12981
spec 12966 51 12982
spec 12959 1 12983
mp 6138 12984 6140
mp 229 12985 1341
mp 12928 12953 12986
intro 12987
gen 12988
gen 12989
mp 260 12923 12990
intro 12991
+ 10816 1
= 12993 10814
imp 12994 89
all 12995
imp 12996 89
= 8937 18
imp 12998 89
all 12999
imp 13000 89
imp 13001 7683
all 13002
spec 166 5 1341
spec 13003 1 13004
spec 164 51 13005
= 169 10814
imp 13007 89
all 13008
imp 13009 89
= 12993 168
imp 13011 89
all 13012
imp 13013 89
+ 9222 1
= 13015 283
imp 13016 89
all 13017
imp 13018 89
= 13015 5
imp 13020 89
all 13021
imp 13022 89
imp 4148 13023
imp 13019 13024
+ 8385 1
= 13026 17
imp 13027 89
all 13028
imp 13029 89
= 13026 5
imp 13031 89
all 13032
imp 13033 89
imp 108 13034
imp 13030 13035
all 13036
spec 125 10814 1341
spec 13037 6 13038
spec 13025 10844 13039
= 10814 6
imp 10818 13023
spec 110 10814 1341
spec 13042 6 13043
subst 12642 6 8372 10833 12644
subst 10818 8372 6 13045 10815
mp 13041 13044 13046
mp 13014 13040 13047
= 7 10814
imp 13049 89
all 13050
imp 13051 89
= 665 168
imp 13053 89
all 13054
imp 13055 89
imp 186 4148
imp 13056 13057
spec 5288 193 5289
spec 13058 10844 13059
mp 173 13060 1341
= 193 10844
imp 10843 186
spec 110 193 1341
spec 13063 10844 13064
subst 10847 10844 216 10846 10860
subst 10843 216 10844 13066 10862
mp 13062 13065 13067
mp 13052 13061 13068
mp 13010 13048 13069
mp 12997 13006 13070
intro 13071
gen 13072
gen 13073
mp 253 12992 13074
intro 13075
= 8716 348
imp 13077 89
all 13078
imp 13079 89
* 112 64
= 13081 69
spec 13078 64 1341
* 127 8869
= 13084 1
* 238 5
* 9070 17
= 13087 10206
refl 13086
law 13089
subst 13088 238 17 1341 13090
= 1 13087
spec 9579 1 9580
spec 9105 5 13093
subst 13092 13086 13081 13094 13090
subst 13085 13086 69 13091 13095
mp 13082 13083 13096
intro 13097
mp 13080 1341 13098
intro 13099
gen 13100
mp 241 1341 13101
intro 13102
dne 13103
intro 13104
gen 13105
gen 13106
gen 13107
mp 250 13076 13108
intro 13109
+ 10378 1
= 13111 69
imp 13112 89
all 13113
imp 13114 89
= 216 10378
imp 13116 89
all 13117
imp 13118 89
= 13111 5
imp 13120 89
all 13121
imp 13122 89
imp 13123 229
imp 13119 13124
spec 12748 10378 12749
spec 13125 59 13126
= 51 10378
= 51 1
imp 13129 229
spec 110 51 1341
spec 13130 10378 13131
= 1 10378
refl 10378
law 13134
subst 13133 10378 51 10393 13135
mp 13128 13132 13136
mp 13119 13127 13137
= 13111 148
imp 13139 89
all 13140
imp 13141 89
imp 229 13142
imp 493 13143
= 7754 9070
imp 13145 89
all 13146
imp 13147 89
imp 108 13148
imp 359 13149
all 13150
spec 7769 5 7770
spec 13151 51 13152
spec 13144 1 13153
mp 225 13154 1341
mp 229 13155 1341
mp 13115 13138 13156
intro 13157
intro 13158
gen 13159
gen 13160
mp 237 13110 13161
intro 13162
imp 97 220
spec 175 0 1341
spec 13164 1 13165
mp 97 13166 9858
gen 13167
mp 221 13163 13168
intro 13169
spec 5288 1 5289
spec 9852 5 13171
spec 4366 1 4367
mp 108 13173 1341
mp 187 13174 1341
mp 186 13172 13175
mp 204 13176 1341
mp 6179 6180 13177
intro 13178
dne 13179
intro 13180
intro 13181
gen 13182
gen 13183
mp 215 13170 13184
intro 13185
mp 192 12374 1341
= 562 112
imp 13188 89
all 13189
imp 13190 89
spec 13189 1 1341
+ 561 5
= 13193 1
= 1 133
refl 135
law 13196
subst 13195 135 17 1341 13197
subst 4946 17 135 13198 4954
= 13193 128
+ 51 1184
+ 112 193
+ 127 6
= 1 13203
= 13203 1
+ 112 216
+ 127 8372
= 13207 1
+ 51 113
+ 51 5765
= 13210 216
spec 8609 1 8610
refl 13209
law 13213
subst 13211 113 1184 13212 13214
+ 127 216
+ 51 128
= 13216 13217
spec 8621 51 8622
spec 13218 1 13219
subst 13208 13209 13201 13215 13220
= 13203 128
refl 13202
law 13223
subst 13222 193 216 10862 13224
subst 13205 13206 13201 13221 13225
subst 13204 13202 13201 13226 13224
+ 9014 1
+ 8354 5
= 13229 1
+ 8354 1
= 13231 13217
spec 10253 112 10254
spec 13232 1 13233
subst 13230 13209 13201 13215 13234
= 13193 13
refl 665
law 13237
subst 13236 283 9014 9240 13238
subst 13194 13228 13201 13235 13239
subst 13194 13201 13202 13227 13240
subst 13200 193 5 11613 13241
subst 13194 135 17 13199 13242
mp 9847 13192 13243
intro 13244
mp 13191 1341 13245
intro 13246
gen 13247
mp 196 13187 13248
intro 13249
dne 13250
mp 9850 1341 13251
intro 13252
= 112 113
= 1 9226
refl 10819
law 13256
subst 13255 10819 17 11231 13257
subst 13254 0 1 3213 13258
subst 5542 25 5 1341 13259
mp 37 1341 13260
intro 13261
dne 13262
mp 9850 1341 13263
intro 13264
mp 192 13253 13265
intro 13266
dne 13267
mp 9850 1341 13268
intro 13269
gen 13270
mp 107 1341 13271
intro 13272
dne 13273
intro 13274
intro 13275
gen 13276
gen 13277
mp 211 13186 13278
intro 13279
imp 186 89
= 8 168
imp 13282 89
all 13283
imp 13284 89
imp 13281 13285
all 13286
imp 206 13287
all 13288
imp 97 89
imp 13290 12714
all 13291
ind 206
mp 97 1341 9858
intro 13294
dne 13295
intro 13296
gen 13297
mp 13292 13293 13298
= 25 283
imp 13300 89
all 13301
imp 13302 89
spec 175 1 1341
spec 174 17 13304
imp 12775 363
spec 13306 1 1341
= 562 6
imp 13308 89
all 13309
imp 13310 89
imp 635 13311
spec 175 17 1341
spec 13312 1 13313
mp 121 13314 1341
subst 3564 193 5 11613 13315
mp 9850 1341 13316
intro 13317
mp 272 13307 13318
mp 264 13305 13319
subst 12771 193 5 11613 13320
mp 13303 1341 13321
intro 13322
gen 13323
mp 196 13187 13324
intro 13325
dne 13326
mp 13285 1341 13327
intro 13328
spec 97 6 1341
subst 12697 0 1 3213 13330
mp 13285 1341 13331
intro 13332
mp 192 13329 13333
intro 13334
dne 13335
intro 13336
gen 13337
intro 13338
gen 13339
mp 13289 13299 13340
mp 207 13280 13341
intro 13342
= 193 0
imp 13344 89
= 6 193
imp 13346 89
all 13347
imp 13348 89
imp 13345 13349
imp 198 13350
all 13351
= 0 0
imp 13353 89
= 0 193
imp 13355 89
all 13356
imp 13357 89
imp 13354 13358
ind 198
refl 0
law 13361
mp 13353 1341 13362
intro 13363
dne 13364
intro 13365
mp 13359 13360 13366
= 193 193
spec 13347 1 1341
refl 193
law 13370
mp 13368 13369 13371
intro 13372
intro 13373
intro 13374
gen 13375
mp 13352 13367 13376
mp 199 13343 13377
intro 13378
mp 186 13172 1341
spec 110 1 1341
spec 109 5 13381
mp 1218 13382 1955
mp 204 13380 13383
mp 6179 6180 13384
intro 13385
intro 13386
gen 13387
gen 13388
mp 190 13379 13389
intro 13390
nz 1
law 13392
+ 5 193
= 13394 3219
+ 1 6
= 13396 3207
= 6 0
imp 13397 13398
+ 1 168
= 13400 13
= 168 5
imp 13401 13402
all 13403
spec 46 193 1341
spec 13404 0 13405
spec 13399 5 13406
+ 17 6
= 13408 1
= 1 10819
refl 3219
law 13411
subst 13410 3219 5 10823 13412
subst 10797 5 3219 13413 1341
+ 17 8372
= 13415 1
+ 17 216
= 13417 10807
spec 8462 51 8463
spec 13418 1 13419
subst 13416 9706 10794 10805 13420
= 13408 25
refl 13394
law 13423
subst 13422 193 216 10862 13424
subst 13409 9705 10794 13421 13425
subst 13409 10794 7 10838 13426
subst 13409 7 3219 13414 13427
mp 13395 13407 13428
mp 13344 13393 13429
mp 89 1341 13430
intro 13431
gen 13432
mp 179 1341 13433
intro 13434
dne 13435
intro 13436
gen 13437
mp 182 13391 13438
intro 13439
spec 13054 1 1341
+ 283 5
= 13442 193
= 1 135
refl 25
law 13445
subst 13444 25 5 1341 13446
subst 1442 5 25 13447 1444
= 13442 1
+ 51 42
s 25
s 135
= 1 13452
= 13452 1
+ 42 51
+ 1225 51
= 13456 1
+ 1 10798
spec 9707 17 9709
+ 1 10816
+ 5 9222
= 13461 8
refl 13460
law 13463
subst 13462 10816 10798 11226 13464
spec 2035 51 2037
subst 13457 13460 13458 13465 13466
subst 13457 13458 13450 13459 13467
s 42
= 1 13456
+ 42 0
s 13471
+ 1225 0
s 13473
= 13474 193
add0 42
law 13476
refl 13472
law 13478
subst 13475 13471 42 13477 13479
addS 42 0
law 13481
subst 13457 13472 13469 13480 13482
refl 13455
law 13484
subst 13470 13455 13469 13483 13485
= 13452 193
spec 5955 1 5956
refl 13451
law 13489
subst 13487 25 42 13488 13490
subst 13454 13469 13455 13486 13491
subst 13454 13455 13450 13468 13492
subst 13453 13451 13450 13493 13490
+ 9014 5
= 13495 1
+ 51 135
= 13497 216
refl 10807
law 13499
subst 13498 25 42 13488 13500
= 13228 13209
spec 10253 17 10254
spec 13502 1 13503
subst 13496 10807 13450 13501 13504
= 13442 13
refl 169
law 13507
subst 13506 168 10798 11241 13508
subst 13449 10806 13450 13505 13509
subst 13449 13450 13451 13494 13510
subst 13443 25 5 13448 13511
mp 170 13441 13512
intro 13513
mp 13056 1341 13514
intro 13515
gen 13516
mp 107 1341 13517
intro 13518
dne 13519
intro 13520
gen 13521
gen 13522
mp 176 13440 13523
intro 13524
spec 130 1 1341
+ 113 5
= 13527 18
= 8937 113
= 5765 112
imp 13529 13530
= 5637 8
= 5636 5
imp 13532 13533
all 13534
spec 40 113 1341
spec 13535 17 13536
spec 13531 5 13537
+ 5765 17
= 13539 1
+ 1 1225
+ 133 5
= 1 13542
= 13542 1
+ 1772 5
= 13545 1
+ 5 1184
spec 32 112 8478
+ 17 5765
= 13549 25
refl 2034
law 13551
subst 13550 113 1184 13212 13552
+ 1772 1
+ 17 128
= 13554 13555
spec 8113 112 8114
spec 13556 1 13557
subst 13546 2034 13547 13553 13558
subst 13546 13547 13541 13548 13559
= 13542 13
spec 8609 5 8610
refl 159
law 13563
subst 13561 135 1225 13562 13564
subst 13544 2033 13541 13560 13565
subst 13543 159 13541 13566 13564
+ 1184 5
+ 2661 17
= 13569 1
+ 1 135
+ 5 133
= 13572 8
refl 13571
law 13574
subst 13573 135 1225 13562 13575
+ 2661 1
= 13577 8630
spec 22 112 2036
spec 13578 5 13579
subst 13570 13571 13541 13576 13580
= 13539 42
refl 13527
law 13583
subst 13582 113 1184 13212 13584
subst 13540 13568 13541 13581 13585
subst 13540 13541 159 13567 13586
subst 13540 159 18 1341 13587
mp 13528 13538 13588
mp 114 13526 13589
intro 13590
mp 132 1341 13591
intro 13592
gen 13593
mp 162 1341 13594
intro 13595
dne 13596
intro 13597
gen 13598
gen 13599
gen 13600
mp 167 13525 13601
intro 13602
* 364 112
+ 13604 1
= 13605 146
imp 13606 89
all 13607
imp 13608 89
* 512 127
+ 13610 1
= 13611 13604
imp 13612 89
all 13613
imp 13614 89
+ 8845 8716
+ 13604 13616
= 13617 146
spec 13613 13616 1341
+ 8870 64
+ 13610 13620
= 13621 9363
= 1 7996
refl 475
law 13624
subst 13623 475 127 1341 13625
subst 1945 127 475 13626 1947
* 7996 5
+ 8870 13628
+ 13610 13629
* 7996 1
= 13630 13631
= 1 5765
refl 113
law 13634
subst 13633 113 17 1341 13635
subst 4946 17 113 13636 4954
= 13630 1
+ 8845 8985
+ 8037 13639
+ 64 13640
* 475 113
* 7996 5765
= 1 13643
= 13643 1
* 2354 1184
+ 17 512
* 13647 2661
= 13648 1
+ 64 8845
+ 8037 8985
+ 13650 13651
+ 8869 8870
* 127 512
+ 8056 13654
+ 13653 13655
= 13656 1
+ 8845 13651
+ 64 13658
+ 8870 13655
+ 8869 13660
= 13661 8888
+ 8870 8083
+ 8056 10238
= 13663 13664
spec 11285 8037 11286
spec 13665 8985 13666
refl 13659
law 13668
subst 13662 13658 13640 13667 13669
+ 13653 1
+ 8869 10238
= 13671 13672
spec 9005 8845 9006
spec 13673 13651 13674
subst 13657 13659 13641 13670 13675
* 5 1184
* 364 1184
+ 13677 13678
* 17 2661
* 512 2661
+ 13680 13681
= 13682 1
+ 13650 13678
+ 13653 13681
= 13685 13671
= 13681 1
+ 8369 13604
+ 8689 13610
= 13689 1
+ 8037 13604
+ 8056 13610
= 13692 8083
spec 8696 112 8697
refl 13691
law 13695
subst 13693 13604 8985 13694 13696
+ 1 13610
= 13689 13698
refl 13688
law 13700
subst 13699 8369 8037 8698 13701
subst 13690 13691 13651 13697 13702
* 512 8
+ 8689 8695
= 13704 13705
* 519 8
* 519 5
+ 13708 11429
= 13707 13709
all 13710
spec 74 364 1341
spec 13711 1 13712
spec 13706 112 13713
subst 13687 13688 13651 13703 13714
refl 13684
law 13716
subst 13686 13678 13651 13715 13717
+ 1 13681
= 13682 13719
= 13680 1
+ 59 8845
+ 69 8870
= 13723 11105
refl 13722
law 13725
subst 13724 59 64 10298 13726
spec 8222 1 8223
spec 72 112 13728
subst 13721 13722 13650 13727 13729
refl 13679
law 13731
subst 13720 13677 13650 13730 13732
subst 13683 13684 13652 13718 13733
* 13647 1
+ 70 8695
= 13735 13736
* 135 1
+ 238 59
= 13738 13739
all 13740
spec 80 5 1341
spec 13741 364 13742
spec 13737 1184 13743
subst 13649 13679 13652 13734 13744
subst 13649 13652 13641 13676 13745
* 2354 113
* 13647 5765
= 13748 13735
refl 13747
law 13750
subst 13749 113 1184 13212 13751
* 1 5765
= 13643 13753
spec 8316 5 8317
refl 13642
law 13756
subst 13754 475 2354 13755 13757
subst 13645 13747 13646 13752 13758
subst 13645 13646 13641 13746 13759
subst 13644 13642 13641 13760 13757
+ 8037 8845
+ 64 13762
+ 8985 13763
+ 8056 8870
+ 8869 13765
+ 13654 13766
= 13767 1
+ 8985 13762
+ 64 13769
+ 13654 13765
+ 8869 13771
= 13772 8888
= 13771 1
+ 8985 8845
+ 8037 13775
+ 13654 8870
+ 8056 13777
= 13778 8083
+ 13654 1
+ 1 13654
= 13780 13781
spec 15 8985 1341
spec 13782 8845 13783
refl 13776
law 13785
subst 13779 13775 13639 13784 13786
+ 13654 8083
+ 8056 13780
= 13788 13789
* 364 519
+ 13791 8
+ 13791 1
+ 5 13793
= 13792 13794
all 13795
spec 34 8985 1341
spec 13796 8037 13797
spec 13790 8845 13798
subst 13774 13776 13640 13787 13799
refl 13770
law 13801
subst 13773 13769 13640 13800 13802
+ 13654 8888
+ 8869 13780
= 13804 13805
spec 13796 64 13797
spec 13806 13762 13807
subst 13768 13770 13641 13803 13808
* 475 1
+ 8845 13810
+ 8985 13811
+ 13654 13629
= 13813 13780
= 13629 1
+ 64 8037
+ 8845 13816
+ 8869 8056
+ 8870 13818
= 13819 1
+ 8845 8037
+ 64 13821
+ 8870 8056
+ 8869 13823
= 13824 8888
spec 11106 8037 11107
refl 13822
law 13827
subst 13825 13821 13762 13826 13828
+ 8870 8888
= 13830 13672
spec 11285 64 11286
spec 13831 8037 13832
subst 13820 13822 13763 13829 13833
= 13629 10238
= 13628 1
* 2354 1
* 13647 5
= 13838 1
+ 59 8369
+ 69 8689
= 13841 1
+ 64 8369
+ 8869 8689
= 13844 8888
refl 13843
law 13846
subst 13845 8369 8037 8698 13847
= 13841 8702
refl 13840
law 13850
subst 13849 59 64 10298 13851
subst 13842 13843 13816 13848 13852
spec 13737 1 13743
subst 13839 13840 13816 13853 13854
= 13628 64
refl 13810
law 13857
subst 13856 475 2354 13755 13858
subst 13836 13837 13816 13855 13859
refl 13811
law 13861
subst 13835 13810 13816 13860 13862
subst 13815 13817 13763 13834 13863
refl 13812
law 13865
subst 13814 13811 13763 13864 13866
+ 1 13629
= 13630 13868
+ 13604 13811
refl 13870
law 13871
subst 13869 13604 8985 13694 13872
subst 13638 13812 13764 13867 13873
subst 13638 13764 13641 13809 13874
subst 13638 13641 13642 13761 13875
subst 13632 113 17 13637 13876
subst 13622 475 127 13627 13877
mp 13618 13619 13878
intro 13879
mp 13615 1341 13880
intro 13881
gen 13882
mp 116 1341 13883
intro 13884
dne 13885
mp 13609 1341 13886
intro 13887
gen 13888
mp 131 1341 13889
intro 13890
dne 13891
intro 13892
intro 13893
gen 13894
gen 13895
gen 13896
gen 13897
mp 158 13603 13898
intro 13899
+ 364 112
+ 13901 1
= 13902 133
imp 13903 89
all 13904
imp 13905 89
+ 512 127
+ 13907 1
= 13908 13901
imp 13909 89
all 13910
imp 13911 89
+ 13901 8
= 13913 133
spec 13910 8 1341
+ 13907 18
= 13916 1184
+ 7996 1
= 13916 13918
= 13916 1
+ 5 1838
+ 1 13921
+ 475 113
+ 7996 5765
= 1 13924
= 13924 1
+ 2354 1184
+ 13647 2661
= 13928 1
+ 1 1838
+ 5 13930
spec 32 1838 8478
+ 364 1184
+ 5 13933
+ 512 2661
+ 17 13935
= 13936 25
= 13935 1
+ 1 13901
+ 5 13907
= 13940 8
spec 8316 112 8317
refl 13939
law 13943
subst 13941 13901 1838 13942 13944
+ 512 8
+ 5 5693
= 13946 13947
+ 519 8
+ 5 1916
= 13949 13950
all 13951
spec 34 364 1341
spec 13952 1 13953
spec 13948 112 13954
subst 13938 13939 13930 13945 13955
refl 13934
law 13957
subst 13937 13933 13930 13956 13958
+ 13647 1
+ 17 5693
= 13960 13961
spec 8113 364 8114
spec 13962 1184 13963
subst 13929 13934 13931 13959 13964
subst 13929 13931 13922 13932 13965
+ 2354 113
+ 13647 5765
= 13968 13960
refl 13967
law 13970
subst 13969 113 1184 13212 13971
+ 1 5765
= 13924 13973
refl 13923
law 13975
subst 13974 475 2354 13755 13976
subst 13926 13967 13927 13972 13977
subst 13926 13927 13922 13966 13978
subst 13925 13923 13922 13979 13976
+ 1838 13
+ 1874 1064
= 13982 1
+ 1 2354
+ 112 13984
+ 5 13647
+ 127 13986
= 13987 1
+ 112 2354
+ 1 13989
+ 127 13647
+ 5 13991
= 13992 8
+ 127 25
= 13994 13555
spec 8621 5 8622
spec 13995 364 13996
refl 13990
law 13998
subst 13993 13989 13921 13997 13999
spec 8631 2354 8632
subst 13988 13990 13922 14000 14001
+ 364 13
+ 112 14003
+ 512 1064
+ 127 14005
= 14006 128
= 14005 1
+ 1 475
+ 5 7996
= 14010 8
refl 14009
law 14012
subst 14011 475 2354 13755 14013
spec 13948 5 13954
subst 14008 14009 13984 14014 14015
refl 14004
law 14017
subst 14007 14003 13984 14016 14018
+ 1874 1
+ 127 5693
= 14020 14021
+ 475 1
= 14023 8618
all 14024
spec 23 112 1341
spec 14025 364 14026
spec 14022 13 14027
subst 13983 14004 13985 14019 14028
subst 13983 13985 13922 14002 14029
+ 1838 8
+ 1874 18
= 14032 14020
refl 14031
law 14034
subst 14033 8 13 8421 14035
+ 1 18
= 13916 14037
refl 13913
law 14039
subst 14038 13901 1838 13942 14040
subst 13920 14031 13981 14036 14041
subst 13920 13981 13922 14030 14042
subst 13920 13922 13923 13980 14043
subst 13919 113 17 13637 14044
subst 13917 475 127 13627 14045
mp 13914 13915 14046
intro 14047
mp 13912 1341 14048
intro 14049
gen 14050
mp 116 1341 14051
intro 14052
dne 14053
mp 13906 1341 14054
intro 14055
gen 14056
mp 131 1341 14057
intro 14058
dne 14059
intro 14060
intro 14061
gen 14062
gen 14063
gen 14064
gen 14065
mp 145 13900 14066
intro 14067
= 8629 17
spec 12968 8 1341
+ 364 18
= 14071 1
= 14071 13
= 1 5636
subst 14074 5765 112 1341 5772
subst 1957 112 5765 14075 1959
+ 1 2661
+ 5636 5
= 1 14078
= 14078 1
+ 5952 5
= 14081 1
+ 5 1953
spec 32 127 8478
+ 17 475
= 14085 25
spec 8386 1 8387
refl 8630
law 14088
subst 14086 128 1953 14087 14089
+ 5952 1
+ 17 3567
= 14091 14092
spec 8113 127 8114
spec 14093 1 14094
subst 14082 8630 14083 14090 14095
subst 14082 14083 14077 14084 14096
= 14078 13
spec 8386 5 8387
refl 8937
law 14100
subst 14098 5765 2661 14099 14101
subst 14080 13577 14077 14097 14102
subst 14079 8937 14077 14103 14101
+ 127 13
+ 364 1064
= 14106 1
+ 5 5636
= 14108 8
refl 13973
law 14110
subst 14109 5765 2661 14099 14111
all 13948
spec 34 127 1341
spec 14113 1 14114
spec 8620 5 14115
subst 14107 13973 14077 14112 14116
= 14071 3567
refl 8629
law 14119
subst 14118 8 13 8421 14120
subst 14072 14105 14077 14117 14121
subst 14072 14077 8937 14104 14122
subst 14073 5765 112 14076 14123
subst 14072 113 17 13637 14124
mp 14069 14070 14125
intro 14126
mp 12970 1341 14127
intro 14128
gen 14129
mp 116 1341 14130
intro 14131
dne 14132
mp 7683 1341 14133
intro 14134
gen 14135
mp 116 1341 14136
intro 14137
dne 14138
intro 14139
intro 14140
gen 14141
gen 14142
gen 14143
mp 126 14068 14144
intro 14145
= 3219 1
spec 106 0 1341
= 10819 1
subst 14149 5 1 1341 10823
mp 14147 14148 14150
intro 14151
intro 14152
gen 14153
gen 14154
mp 111 14146 14155
intro 14156
= 10844 193
spec 100 51 1341
= 1 6
subst 14160 193 216 10862 13371
subst 10848 216 193 14161 10846
mp 14158 14159 14162
intro 14163
gen 14164
mp 103 14157 14165
intro 14166
spec 95 1 1341
spec 3 1 1341
mp 3 14168 14169
intro 14170
gen 14171
mp 98 14167 14172
intro 14173
= 3207 1
spec 90 0 1341
mp 14175 14176 10852
intro 14177
gen 14178
mp 93 14174 14179
intro 14180
* 69 193
* 5 193
* 17 14183
= 14182 14184
imp 84 14185
all 14186
* 59 0
* 1 0
* 5 14189
= 14188 14190
ind 84
* 69 0
= 14193 1
* 5 0
* 17 0
= 14196 70
= 1 14195
mul0 1
law 14199
refl 14189
law 14201
subst 14198 14189 0 14200 14202
refl 14195
law 14204
subst 14197 0 14189 14203 14205
= 1 14196
mul0 5
law 14208
subst 14207 14195 0 14209 14205
subst 12375 14195 14190 14206 14210
mul0 59
law 14212
subst 14194 0 14190 14211 14213
mp 14191 14192 14214
* 348 6
= 14216 1
+ 82 69
* 348 5
+ 14219 348
= 14220 1
+ 83 69
+ 11536 348
= 14223 1
+ 59 5
* 17 14225
+ 69 17
* 112 14227
= 14228 238
* 17 6
= 1 14230
mulS 5 1
law 14232
refl 14183
law 14234
subst 14231 14183 14225 14233 14235
refl 14226
law 14237
subst 14229 14225 14183 14236 14238
= 1 14228
+ 69 1
* 112 14241
+ 11536 238
= 14242 14243
spec 9073 59 9074
spec 14244 5 14245
subst 14240 14226 14222 14246 14238
subst 14224 14226 14184 14239 14247
= 14220 10603
refl 14218
law 14250
subst 14249 82 83 1341 14251
subst 14221 14222 14184 14248 14252
mulS 69 1
law 14254
subst 14217 14218 14184 14253 14255
intro 14256
gen 14257
mp 14187 14215 14258
gen 14259
gen 14260
mp 87 14181 14261
intro 14262
+ 112 17
* 14264 5
= 14265 1
* 1 18
* 5 14264
= 14268 1
+ 10206 64
+ 8845 8869
= 14271 1
+ 70 64
+ 148 8869
+ 148 1
= 14274 14275
spec 66 1 1341
spec 65 5 14277
refl 14273
law 14279
subst 14276 64 59 14278 14280
+ 1 8869
= 14271 14282
spec 65 17 14277
refl 14270
law 14285
subst 14283 10206 70 14284 14286
subst 14272 14273 77 14281 14287
* 5 113
+ 8845 59
= 14289 14290
spec 73 17 8259
spec 14291 5 14292
subst 14269 14270 77 14288 14293
* 14264 1
* 1 14264
= 14295 14296
spec 66 18 1341
spec 14297 1 14298
subst 14266 14267 77 14294 14299
gen 14300
gen 14301
gen 14302
mp 81 14263 14303
intro 14304
* 17 13394
* 17 193
+ 69 14307
= 14306 14308
imp 72 14309
all 14310
* 5 3207
+ 59 14195
= 14312 14313
ind 72
* 17 3219
= 14316 1
= 69 1
+ 59 0
+ 69 0
= 14320 14241
refl 14319
law 14322
subst 14321 0 14195 14210 14323
= 1 14320
add0 59
law 14326
subst 14325 14319 59 14327 14323
subst 14318 14319 14313 14324 14328
= 14316 70
refl 14312
law 14331
subst 14330 3207 1 10852 14332
subst 14317 59 14313 14329 14333
mp 14314 14315 14334
* 112 13408
= 14336 1
* 17 9
s 18
* 112 14339
= 14340 1
+ 68 17
* 112 18
+ 14343 112
= 14344 1
+ 71 17
+ 348 148
+ 14347 112
= 14348 1
+ 70 17
+ 69 14350
+ 148 112
+ 348 14352
+ 348 1
= 14353 14354
* 112 6
= 1 14356
mulS 17 1
law 14358
refl 14307
law 14360
subst 14357 14307 14350 14359 14361
refl 14351
law 14363
subst 14355 14350 14307 14362 14364
+ 14347 1
+ 348 14275
= 14366 14367
+ 8840 5
+ 14369 1
+ 8840 8
= 14370 14371
all 14372
spec 23 69 1341
spec 14373 70 14374
spec 14368 17 14375
subst 14349 14351 14308 14365 14376
= 14344 1184
refl 14342
law 14379
subst 14378 68 71 1341 14380
subst 14345 14346 14308 14377 14381
mulS 17 8
law 14383
subst 14341 14342 14308 14382 14384
= 14336 238
addS 5 1
law 14387
refl 14306
law 14389
subst 14386 13394 9 14388 14390
subst 14337 14338 14308 14385 14391
intro 14392
gen 14393
mp 14311 14335 14394
gen 14395
gen 14396
mp 75 14305 14397
intro 14398
= 14183 12400
imp 65 14400
all 14401
= 14189 48
ind 65
= 14195 1
* 0 5
= 1 14406
spec 49 1 1341
refl 48
law 14409
subst 14407 48 0 14408 14410
subst 14405 0 48 14411 14200
mp 14403 14404 14412
= 14230 1
= 14227 1
+ 64 5
= 1 4382
spec 62 1 1341
spec 61 5 14418
refl 12400
law 14420
subst 14417 12400 14416 14419 14421
= 14227 42
refl 14225
law 14424
subst 14423 59 64 1341 14425
subst 14415 14416 12400 14422 14426
subst 14414 14225 12400 14427 14233
intro 14428
gen 14429
mp 14402 14413 14430
gen 14431
mp 67 14399 14432
intro 14433
* 6 193
+ 14183 193
= 14435 14436
imp 61 14437
all 14438
+ 14189 0
= 12523 14440
ind 61
= 12527 1
+ 14195 0
= 1 14444
add0 14189
law 14446
refl 14440
law 14448
subst 14445 14440 14189 14447 14449
subst 12375 14189 14440 14450 14203
subst 14443 0 14440 14451 12531
mp 14441 14442 14452
* 168 6
= 14454 1
+ 738 168
= 14456 1
+ 60 6
+ 69 5
+ 14459 168
= 14460 1
+ 60 5
s 14462
+ 14459 17
s 14464
= 14465 1
+ 14225 1
s 14467
+ 14227 5
s 14469
= 14470 1
+ 14225 193
+ 14227 6
= 14473 13396
refl 14472
law 14475
subst 14474 14225 14183 14236 14476
= 1 14473
addS 14225 1
law 14479
subst 14478 14472 14468 14480 14476
subst 14471 14472 14436 14477 14481
= 14465 193
+ 14459 1
+ 14241 5
= 14484 14485
+ 445 1
+ 14354 5
= 14487 14488
all 14489
spec 29 59 1341
spec 14490 1 14491
spec 14486 5 14492
refl 14463
law 14494
subst 14483 14462 14467 14493 14495
subst 14466 14468 14436 14482 14496
addS 60 5
law 14498
subst 14461 14463 14436 14497 14499
= 14456 13400
subst 14501 58 60 1341 12651
subst 14457 14458 14436 14500 14502
mulS 6 1
law 14504
subst 14455 12649 14436 14503 14505
intro 14506
gen 14507
mp 14439 14453 14508
gen 14509
mp 63 14434 14510
intro 14511
* 51 193
= 14513 193
imp 56 14514
all 14515
* 51 0
= 14517 0
ind 56
mul0 51
law 14520
mp 14518 14519 14521
* 51 6
= 14523 1
+ 55 51
+ 719 51
= 14526 1
+ 55 0
s 14528
+ 719 0
s 14530
= 14531 1
s 55
= 720 193
refl 14533
law 14535
subst 14534 55 1 1341 14536
= 14531 193
add0 55
law 14539
refl 14529
law 14541
subst 14538 14528 55 14540 14542
subst 14532 14533 193 14537 14543
addS 55 0
law 14545
subst 14527 14529 193 14544 14546
mulS 51 1
law 14548
subst 14524 14525 193 14547 14549
intro 14550
gen 14551
mp 14516 14522 14552
mp 57 14512 14553
intro 14554
= 8205 1
+ 14189 1
+ 14195 5
= 14558 1
= 14558 13
refl 14557
law 14561
subst 14560 14189 0 14200 14562
subst 14559 2 1 14169 14563
mulS 1 0
law 14565
subst 14556 14557 1 14564 14566
gen 14567
mp 54 14555 14568
intro 14569
* 0 193
= 14571 0
imp 49 14572
all 14573
* 0 0
= 14575 0
ind 49
mul0 0
law 14578
mp 14576 14577 14579
* 0 6
= 14581 1
+ 48 0
+ 14406 0
= 14584 1
add0 48
law 14586
subst 14585 48 0 1341 14587
mulS 0 1
law 14589
subst 14582 14583 0 14588 14590
intro 14591
gen 14592
mp 14574 14580 14593
mp 50 14570 14594
intro 14595
= 113 25
imp 14597 1937
= 128 8
= 127 5
imp 14599 14600
all 14601
spec 40 17 1341
spec 14602 5 14603
spec 14598 1 14604
= 135 1
= 1225 1
spec 14 5 10845
subst 14607 13 8 14608 1341
subst 14606 42 8 14609 13488
mp 36 14605 14610
intro 14611
gen 14612
gen 14613
gen 14614
mp 47 14596 14615
intro 14616
+ 17 193
= 14618 13394
imp 14619 37
imp 38 14620
all 14621
= 3219 3207
imp 14623 104
ind 38
subst 14149 3207 1 10852 1341
subst 1644 3219 1 14626 13413
intro 14627
mp 14624 14625 14628
= 13451 9
inj 25 8
law 14631
+ 112 6
= 14633 1
subst 14634 13394 9 14388 1341
= 1 14633
addS 17 1
law 14637
refl 14618
law 14639
subst 14636 14618 13451 14638 14640
subst 13454 14618 9 14635 14641
mp 14630 14632 14642
mp 36 1341 14643
intro 14644
intro 14645
gen 14646
mp 14622 14629 14647
gen 14648
gen 14649
mp 41 14617 14650
intro 14651
+ 112 18
= 14653 1
+ 14264 5
= 14655 1
+ 1064 1
+ 17 112
+ 14658 1
= 14659 8915
spec 8113 17 8114
spec 14660 1 14661
= 14655 13
spec 5955 5 5956
refl 19
law 14665
subst 14663 18 1064 14664 14666
subst 14656 14657 31 14662 14667
= 1 14655
+ 14264 1
= 14670 8914
spec 8939 5 8940
spec 14671 1 14672
subst 14669 19 20 14673 14666
subst 14654 19 31 14668 14674
gen 14675
gen 14676
gen 14677
mp 35 14652 14678
intro 14679
+ 17 13
+ 135 17
= 1 14682
spec 8939 1 8940
spec 8112 5 14684
refl 26
law 14686
subst 14683 26 14681 14685 14687
= 14653 113
refl 20
law 14690
subst 14689 8 13 8421 14691
subst 14654 14681 26 14688 14692
subst 14656 20 26 14693 14673
gen 14694
gen 14695
gen 14696
mp 30 14680 14697
intro 14698
+ 18 193
+ 17 13394
= 14700 14701
imp 21 14702
all 14703
+ 8 0
+ 5 3207
= 14705 14706
ind 21
+ 18 0
= 14709 1
= 18 25
= 1 3219
refl 3207
law 14713
subst 14712 3207 1 10852 14714
refl 8
law 14716
subst 14711 1 3207 14715 14717
add0 8
law 14719
subst 14710 8 14706 14718 14720
mp 14707 14708 14721
+ 14264 6
= 14723 1
s 19
s 14655
= 14726 1
s 20
s 14653
= 14729 1
+ 17 9
+ 112 14339
= 14732 113
= 1 13408
subst 14734 13394 9 14388 13424
refl 14731
law 14736
subst 14733 9 13394 14735 14737
= 1 14732
addS 17 8
law 14740
subst 14739 14731 14728 14741 14737
subst 14730 14731 14701 14738 14742
= 14726 193
refl 14725
law 14745
subst 14744 19 20 1341 14746
subst 14727 14728 14701 14743 14747
addS 18 1
law 14749
subst 14724 14725 14701 14748 14750
intro 14751
gen 14752
mp 14704 14722 14753
gen 14754
gen 14755
mp 24 14699 14756
intro 14757
= 13394 10789
imp 14 14759
all 14760
= 3207 2
ind 14
+ 0 5
= 1 14764
refl 2
law 14766
subst 14765 2 1 14169 14767
subst 14147 1 2 14768 10852
mp 14762 14763 14769
= 14339 1
s 13
= 1 10792
spec 11 1 1341
spec 10 5 14774
subst 14773 10789 14772 14775 10864
= 14339 193
refl 9
law 14778
subst 14777 8 13 1341 14779
subst 14771 14772 10789 14776 14780
subst 13409 9 10789 14781 14388
intro 14782
gen 14783
mp 14761 14770 14784
gen 14785
mp 16 14758 14786
intro 14787
+ 6 193
s 13394
= 14789 14790
imp 10 14791
all 14792
+ 193 0
= 14794 10849
ind 10
+ 6 0
= 14797 1
subst 13346 1 3207 14715 13371
add0 193
law 14800
subst 14798 193 10849 14799 14801
mp 14795 14796 14802
+ 168 6
= 14804 1
s 7
s 10795
= 14807 1
s 9
s 14339
= 14810 193
refl 14809
law 14812
subst 14811 9 13394 14735 14813
= 14807 193
refl 14806
law 14816
subst 14815 7 9 1341 14817
subst 14808 14809 14790 14814 14818
addS 6 1
law 14820
subst 14805 14806 14790 14819 14821
intro 14822
gen 14823
mp 14793 14803 14824
gen 14825
mp 12 14788 14826
intro 14827
+ 0 193
= 14829 193
imp 3 14830
all 14831
+ 0 0
= 14833 0
ind 3
mp 14834 14835 3215
+ 0 6
= 14837 1
s 2
s 14764
= 14840 193
refl 14839
law 14842
subst 14841 2 1 1341 14843
addS 0 1
law 14845
subst 14838 14839 193 14844 14846
intro 14847
gen 14848
mp 14832 14836 14849
mp 4 14828 14850"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)) → False)) → False) → False)) → False) → ((((n11 = n9) → (n12 = (n13 + n10))) → ((((n11 = n9) → False) → (n12 = n13)) → False)) → False))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((n11 + n14) = n9) → False)) → False) → (n13 = n12)) → ((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n11) → False)) → False) → (n13 = (n12 + n10))) → False)) → False))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n6 = 0))))))))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = ((Nat.succ n0) * n1))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))))))))))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)))) → (((n11 = n9) → (n12 = (n13 + n10))) ∧ (((n11 = n9) → False) → (n12 = n13))))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n11 + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n14 : Nat, ((n11 + n14) = n9)) → (n13 = n12)) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n11)) → (n13 = (n12 + n10)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n6 = 0))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)))))))) → (n2 = ((Nat.succ n0) * n1)))))))) :=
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
