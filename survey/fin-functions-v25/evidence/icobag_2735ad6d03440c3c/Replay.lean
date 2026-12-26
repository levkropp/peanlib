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
  peanis_table% "v n6
v n0
+ 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 3 9
v n4
= 10 11
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 9 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
= 14 11
imp 25 5
all 26
imp 27 5
v n1
+ 11 29
v n3
= 30 31
imp 28 32
+ 11 1
= 34 3
imp 35 5
all 36
imp 37 5
= 29 19
imp 38 39
imp 40 5
imp 33 41
imp 42 5
s 29
+ 44 1
= 45 11
imp 46 5
all 47
imp 48 5
= 29 2
imp 50 5
imp 49 51
imp 52 5
imp 53 5
all 54
imp 55 5
= 45 31
imp 57 5
all 58
imp 59 5
= 29 14
imp 61 5
imp 60 62
imp 63 5
imp 64 5
all 65
imp 66 5
imp 67 5
imp 56 68
imp 43 69
imp 24 70
all 71
all 72
all 73
all 74
all 75
all 76"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 11 9
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 20
+ 135 0
= 136 9
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 10 8
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 0 1
imp 150 83
s 0
= 8 152
imp 153 83
all 154
imp 155 83
imp 151 156
all 157
imp 97 83
= 11 20
imp 160 83
all 161
imp 162 83
imp 159 163
all 164
all 165
imp 93 83
= 136 8
imp 168 83
all 169
imp 170 83
imp 167 171
imp 97 172
all 173
all 174
= 10 20
imp 176 83
all 177
imp 178 83
imp 159 179
all 180
all 181
imp 171 83
imp 183 163
all 184
all 185
= 101 8
= 20 0
+ 101 20
= 189 11
imp 188 190
imp 187 191
all 192
all 193
all 194
all 195
+ 54 0
= 152 197
all 198
* 1 20
+ 200 0
= 8 201
imp 93 202
all 203
all 204
all 205
v n6
v n5
+ 207 208
= 209 20
+ 116 101
= 211 8
* 207 0
+ 213 116
* 208 0
+ 215 101
+ 214 216
+ 70 8
= 217 218
imp 212 219
imp 210 220
all 221
all 222
all 223
all 224
all 225
all 226
all 227
= 28 101
imp 229 83
all 230
imp 231 83
imp 232 160
imp 106 150
imp 234 83
imp 233 235
imp 236 83
imp 237 233
all 238
all 239
all 240
imp 237 234
all 242
all 243
all 244
= 28 21
imp 246 83
all 247
imp 248 83
all 249
all 250
s 189
+ 252 0
= 253 124
imp 254 83
all 255
imp 256 83
imp 171 257
all 258
all 259
all 260
= 124 20
imp 121 262
= 102 116
imp 264 83
all 265
imp 266 83
= 8 1
imp 267 268
imp 269 83
imp 263 270
imp 271 83
= 10 101
imp 273 83
all 274
imp 275 83
= 8 117
imp 277 83
imp 276 278
imp 279 83
imp 280 83
all 281
imp 282 83
= 117 8
imp 284 83
all 285
imp 286 83
imp 276 83
imp 287 288
imp 289 83
imp 283 290
imp 272 291
all 292
all 293
all 294
all 295
+ 207 0
= 297 8
imp 298 83
all 299
imp 300 83
= 10 208
imp 302 83
all 303
imp 304 83
imp 305 83
imp 301 306
imp 307 83
hyp
spec 148 0 309
+ 208 0
= 311 8
imp 312 83
all 313
imp 314 83
= 136 207
imp 316 83
all 317
imp 318 83
imp 301 171
imp 319 320
s 101
+ 322 0
= 323 20
imp 324 83
all 325
imp 326 83
= 323 8
imp 328 83
all 329
imp 330 83
imp 97 331
imp 327 332
all 333
spec 114 152 309
spec 334 116 335
spec 321 0 336
mp 305 337 309
= 10 116
imp 339 83
all 340
imp 341 83
imp 342 83
imp 315 343
= 8 311
imp 345 83
imp 276 346
imp 347 83
imp 348 83
all 349
imp 350 83
= 311 116
imp 352 83
all 353
imp 354 83
+ 116 8
= 356 101
imp 355 357
= 117 208
imp 359 83
all 360
imp 361 83
imp 362 268
imp 363 83
imp 358 364
imp 365 83
= 297 208
imp 367 83
all 368
imp 369 83
+ 208 20
= 371 116
imp 370 372
= 311 207
imp 374 83
all 375
imp 376 83
= 20 1
imp 377 378
imp 379 83
imp 373 380
imp 381 83
= 8 297
imp 383 83
imp 342 384
imp 385 83
imp 386 83
all 387
imp 388 83
imp 389 308
imp 382 390
v n7
+ 392 0
= 393 207
imp 394 83
all 395
imp 396 83
+ 207 8
= 398 208
imp 397 399
= 297 392
imp 401 83
all 402
imp 403 83
imp 404 268
imp 405 83
imp 400 406
imp 407 83
= 8 393
imp 409 83
imp 276 410
imp 411 83
imp 412 83
all 413
imp 414 83
= 393 8
imp 416 83
all 417
imp 418 83
= 10 207
imp 420 83
all 421
imp 422 83
imp 423 83
imp 419 424
imp 425 83
imp 415 426
imp 408 427
all 428
v n8
+ 430 0
= 431 101
imp 432 83
all 433
imp 434 83
+ 392 8
= 436 20
imp 435 437
= 102 430
imp 439 83
all 440
imp 441 83
imp 442 268
imp 443 83
imp 438 444
imp 445 83
= 8 431
imp 447 83
imp 276 448
imp 449 83
imp 450 83
all 451
imp 452 83
= 431 8
imp 454 83
all 455
imp 456 83
imp 457 288
imp 458 83
imp 453 459
imp 446 460
all 461
all 462
spec 295 116 309
spec 463 101 464
spec 429 8 465
spec 391 0 466
mp 366 467 309
mp 351 468 309
mp 315 309 309
intro 470
intro 471
mp 344 469 472
intro 473
dne 474
mp 315 338 475
mp 147 310 476
intro 477
mp 305 309 309
intro 479
intro 480
mp 307 309 481
intro 482
dne 483
mp 305 478 484
intro 485
mp 301 309 309
intro 487
intro 488
mp 307 309 489
intro 490
dne 491
mp 301 486 492
intro 493
+ 207 101
= 495 208
imp 397 496
= 101 1
imp 404 498
imp 499 83
imp 497 500
imp 501 83
imp 305 410
imp 503 83
imp 504 83
all 505
imp 506 83
imp 507 426
imp 502 508
= 431 392
imp 510 83
all 511
imp 512 83
= 436 207
imp 513 514
= 393 430
imp 516 83
all 517
imp 518 83
imp 519 268
imp 520 83
imp 515 521
imp 522 83
= 10 392
imp 524 83
all 525
imp 526 83
imp 527 83
imp 457 528
imp 529 83
imp 453 530
imp 523 531
all 532
v n9
+ 534 0
= 535 101
imp 536 83
all 537
imp 538 83
+ 430 8
= 540 20
imp 539 541
= 102 534
imp 543 83
all 544
imp 545 83
imp 546 268
imp 547 83
imp 542 548
imp 549 83
= 8 535
imp 551 83
imp 276 552
imp 553 83
imp 554 83
all 555
imp 556 83
= 535 8
imp 558 83
all 559
imp 560 83
imp 561 288
imp 562 83
imp 557 563
imp 550 564
all 565
all 566
spec 295 208 309
spec 567 116 568
spec 533 20 569
spec 509 0 570
mp 382 571 309
mp 389 572 309
mp 308 494 573
intro 574
intro 575
intro 576
intro 577
gen 578
gen 579
gen 580
gen 581
gen 582
gen 583
intro 584
= 311 20
imp 586 83
all 587
imp 588 83
= 136 116
imp 590 83
all 591
imp 592 83
imp 593 83
imp 589 594
imp 595 83
imp 362 83
= 122 101
= 0 20
refl 8
law 600
subst 599 8 117 309 601
= 297 398
imp 603 83
all 604
imp 605 83
spec 250 116 309
spec 606 0 607
subst 301 117 8 602 608
mp 589 309 609
+ 207 116
= 10 611
imp 612 83
all 613
imp 614 83
+ 207 20
s 616
+ 617 0
= 618 398
imp 619 83
all 620
imp 621 83
imp 171 622
+ 392 20
s 624
+ 625 0
= 626 436
imp 627 83
all 628
imp 629 83
imp 171 630
all 631
spec 260 116 309
spec 632 0 633
spec 623 20 634
mp 276 635 309
subst 615 117 8 602 636
subst 331 122 101 309 637
mp 593 610 638
intro 639
intro 640
imp 355 598
imp 362 378
imp 643 83
imp 642 644
imp 645 83
imp 370 352
imp 377 150
imp 648 83
imp 647 649
imp 650 83
imp 651 647
= 28 207
imp 653 83
all 654
imp 655 83
= 11 208
imp 656 657
= 297 20
imp 659 83
all 660
imp 661 83
imp 662 150
imp 663 83
imp 658 664
imp 665 83
imp 666 658
all 667
spec 240 101 309
spec 668 116 669
spec 652 20 670
mp 646 671 309
s 208
+ 673 0
= 674 116
imp 675 83
all 676
imp 677 83
= 311 673
imp 679 83
all 680
imp 681 83
s 207
= 297 683
imp 684 83
all 685
imp 686 83
+ 683 0
= 688 8
imp 689 83
all 690
imp 691 83
imp 692 301
imp 687 693
= 393 20
imp 695 83
all 696
imp 697 83
imp 97 419
imp 698 699
all 700
s 116
spec 114 116 309
spec 701 702 703
spec 694 101 704
spec 91 116 309
mp 682 705 706
imp 315 83
imp 708 305
spec 181 101 309
spec 709 116 710
mp 597 711 309
mp 678 707 712
mp 355 672 713
mp 598 641 714
mp 596 309 715
intro 716
= 10 1
imp 718 83
all 719
imp 720 83
= 136 1
imp 722 83
all 723
imp 724 83
imp 86 171
imp 725 726
spec 334 1 335
spec 727 0 728
imp 651 648
imp 666 663
all 731
spec 244 101 309
spec 732 116 733
spec 730 20 734
mp 646 735 309
mp 362 736 309
subst 171 20 1 737 309
mp 721 729 738
spec 86 0 309
mp 86 739 740
mp 147 310 741
intro 742
dne 743
mp 596 309 744
intro 745
mp 597 717 746
intro 747
dne 748
intro 749
mp 277 309 309
intro 751
intro 752
mp 279 309 753
intro 754
dne 755
mp 277 750 756
intro 757
mp 276 309 309
intro 759
intro 760
mp 279 309 761
intro 762
dne 763
mp 276 758 764
mp 596 309 765
intro 766
gen 767
mp 282 309 768
intro 769
dne 770
intro 771
intro 772
gen 773
gen 774
gen 775
gen 776
mp 296 585 777
intro 778
+ 124 0
= 780 189
imp 781 83
all 782
imp 783 83
imp 784 83
= 123 8
imp 786 83
all 787
imp 788 83
imp 789 83
= 10 122
imp 791 83
all 792
imp 793 83
imp 790 794
spec 181 28 309
spec 795 21 796
+ 8 189
s 798
+ 799 0
= 800 798
imp 801 83
all 802
imp 803 83
+ 0 21
spec 148 805 309
+ 135 124
+ 807 0
= 808 798
imp 809 83
all 810
imp 811 83
= 800 807
imp 813 83
all 814
imp 815 83
+ 20 211
s 817
+ 818 0
+ 322 122
= 819 820
imp 821 83
all 822
imp 823 83
+ 820 0
= 825 8
imp 826 83
all 827
imp 828 83
= 819 8
imp 830 83
all 831
imp 832 83
imp 829 833
imp 824 834
+ 208 116
+ 101 836
s 837
+ 838 0
= 839 20
imp 840 83
all 841
imp 842 83
= 839 8
imp 844 83
all 845
imp 846 83
imp 97 847
imp 843 848
all 849
+ 9 28
s 805
spec 114 852 309
spec 850 851 853
spec 835 805 854
+ 852 1
= 856 851
spec 814 1 309
+ 799 1
= 859 0
* 54 8
* 54 20
+ 862 54
+ 861 863
+ 55 864
= 0 807
= 807 0
+ 200 54
+ 861 868
+ 51 869
* 1 8
+ 862 1
+ 871 872
+ 55 873
+ 870 874
+ 869 873
= 876 864
+ 1 54
= 878 54
* 1 101
+ 880 54
+ 862 881
* 54 101
+ 883 1
+ 200 884
+ 882 885
+ 883 54
+ 862 887
= 886 888
+ 51 882
+ 55 885
+ 890 891
+ 55 888
= 892 893
imp 889 894
imp 879 895
* 1 116
+ 897 54
+ 883 898
* 54 116
+ 900 1
+ 880 901
+ 899 902
= 903 8
+ 51 899
+ 55 902
+ 905 906
+ 55 8
= 907 908
imp 904 909
imp 879 910
all 911
= 878 20
* 1 208
+ 914 54
+ 900 915
* 54 208
+ 917 1
+ 897 918
+ 916 919
= 920 8
+ 51 916
+ 55 919
+ 922 923
= 924 218
imp 921 925
imp 913 926
all 927
all 928
* 1 207
+ 930 54
+ 917 931
+ 932 101
= 933 8
+ 51 932
+ 55 101
+ 935 936
= 937 218
imp 934 938
imp 913 939
all 940
all 941
all 942
+ 51 116
+ 944 936
= 945 218
imp 212 946
imp 913 947
all 948
all 949
all 950
all 951
+ 1 208
= 953 20
+ 944 216
= 955 218
imp 212 956
imp 954 957
all 958
all 959
all 960
all 961
all 962
spec 227 1 309
spec 963 54 964
spec 952 869 965
spec 943 873 966
spec 929 54 967
spec 912 864 968
spec 896 0 969
spec 6 54 309
mp 879 970 971
+ 868 872
= 973 863
+ 54 1
= 975 54
+ 881 884
= 977 887
+ 55 881
+ 51 884
+ 979 980
+ 55 887
= 981 982
imp 978 983
imp 976 984
+ 898 901
= 986 8
+ 55 898
+ 51 901
+ 988 989
= 990 908
imp 987 991
imp 976 992
all 993
= 975 20
+ 915 918
= 996 8
+ 55 915
+ 51 918
+ 998 999
= 1000 218
imp 997 1001
imp 995 1002
all 1003
all 1004
+ 931 101
= 1006 8
+ 55 931
+ 51 101
+ 1008 1009
= 1010 218
imp 1007 1011
imp 995 1012
all 1013
all 1014
all 1015
+ 55 116
+ 1017 1009
= 1018 218
imp 212 1019
imp 995 1020
all 1021
all 1022
all 1023
all 1024
+ 54 208
= 1026 20
+ 1017 216
= 1028 218
imp 212 1029
imp 1027 1030
all 1031
all 1032
all 1033
all 1034
all 1035
spec 227 54 309
spec 1036 1 1037
spec 1025 868 1038
spec 1016 872 1039
spec 1005 54 1040
spec 994 863 1041
spec 985 8 1042
spec 3 54 309
mp 976 1043 1044
+ 51 54
+ 55 1
+ 1046 1047
+ 55 54
= 1048 1049
imp 976 1050
imp 879 1051
= 975 8
= 1048 908
imp 1053 1054
imp 879 1055
all 1056
= 1048 218
imp 1053 1058
imp 913 1059
all 1060
all 1061
+ 54 101
= 1063 8
+ 1046 936
= 1065 218
imp 1064 1066
imp 913 1067
all 1068
all 1069
all 1070
spec 952 54 965
spec 1071 1 1072
spec 1062 54 1073
spec 1057 54 1074
spec 1052 20 1075
mp 879 1076 971
mp 976 1077 1044
mp 974 1045 1078
mp 877 972 1079
= 28 874
= 9 870
+ 871 882
= 135 1083
= 124 0
+ 1083 0
= 807 1086
imp 1085 1087
imp 1084 1088
= 322 8
= 122 0
= 820 11
imp 1091 1092
imp 1090 1093
all 1094
= 702 8
+ 702 20
= 1097 11
imp 188 1098
imp 1096 1099
all 1100
all 1101
spec 195 9 309
spec 1102 28 1103
spec 1095 870 1104
spec 1089 874 1105
= 135 0
+ 54 8
+ 54 20
= 1109 0
+ 871 868
+ 51 1111
+ 200 1
+ 861 1113
+ 51 1114
+ 1112 1115
+ 1111 1114
= 1117 869
+ 1 1
= 1119 1
+ 200 881
+ 880 1
+ 862 1122
+ 1121 1123
= 1124 882
+ 51 1121
+ 51 1123
+ 1126 1127
= 1128 890
imp 1125 1129
imp 1120 1130
+ 880 898
+ 897 1
+ 883 1133
+ 1132 1134
= 1135 8
+ 51 1132
+ 51 1134
+ 1137 1138
+ 51 8
= 1139 1140
imp 1136 1141
imp 1120 1142
all 1143
= 1119 20
+ 897 915
+ 914 1
+ 900 1147
+ 1146 1148
= 1149 8
+ 51 1146
+ 51 1148
+ 1151 1152
= 1153 218
imp 1150 1154
imp 1145 1155
all 1156
all 1157
+ 914 931
+ 1159 101
= 1160 8
+ 51 1159
+ 1162 1009
= 1163 218
imp 1161 1164
imp 1145 1165
all 1166
all 1167
all 1168
+ 944 1009
= 1170 218
imp 212 1171
imp 1145 1172
all 1173
all 1174
all 1175
all 1176
spec 963 1 964
spec 1177 1111 1178
spec 1169 1114 1179
spec 1158 1 1180
spec 1144 869 1181
spec 1131 0 1182
spec 3 1 309
mp 1120 1183 1184
+ 868 1113
= 1186 868
+ 881 1122
= 1188 881
+ 51 881
+ 55 1122
+ 1190 1191
= 1192 979
imp 1189 1193
imp 879 1194
+ 898 1133
= 1196 8
+ 51 898
+ 55 1133
+ 1198 1199
= 1200 908
imp 1197 1201
imp 879 1202
all 1203
+ 915 1147
= 1205 8
+ 51 915
+ 55 1147
+ 1207 1208
= 1209 218
imp 1206 1210
imp 913 1211
all 1212
all 1213
+ 51 931
+ 1215 936
= 1216 218
imp 1007 1217
imp 913 1218
all 1219
all 1220
all 1221
spec 952 868 965
spec 1222 1113 1223
spec 1214 54 1224
spec 1204 868 1225
spec 1195 8 1226
mp 879 1227 971
+ 51 1
+ 1046 1229
= 1230 1046
imp 976 1231
imp 1120 1232
= 1230 1140
imp 1053 1234
imp 1120 1235
all 1236
= 1230 218
imp 1053 1238
imp 1145 1239
all 1240
all 1241
+ 1046 1009
= 1243 218
imp 1064 1244
imp 1145 1245
all 1246
all 1247
all 1248
spec 1177 54 1178
spec 1249 1 1250
spec 1242 1 1251
spec 1237 54 1252
spec 1233 20 1253
mp 1120 1254 1184
mp 976 1255 1044
mp 1187 1228 1256
mp 1118 1185 1257
= 8 1115
= 54 1112
+ 871 1121
= 54 1261
+ 1261 0
= 1109 1263
imp 188 1264
imp 1262 1265
= 54 8
= 101 0
= 1063 11
imp 1268 1269
imp 1267 1270
all 1271
= 1109 11
imp 188 1273
imp 1267 1274
all 1275
all 1276
spec 195 54 309
spec 1277 8 1278
spec 1272 1112 1279
spec 1266 1115 1280
= 54 1111
= 54 0
+ 871 0
= 54 1284
imp 1283 1285
spec 205 0 309
spec 204 54 1287
spec 1286 1111 1288
= 54 868
= 54 201
imp 1283 1291
+ 880 0
= 8 1293
imp 93 1294
all 1295
spec 205 8 309
spec 1296 54 1297
spec 1292 868 1298
= 54 54
= 54 1293
imp 1283 1301
+ 897 0
= 8 1303
imp 93 1304
all 1305
spec 205 20 309
spec 1306 54 1307
spec 1302 54 1308
refl 54
law 1310
mp 1300 1309 1311
mp 1290 1299 1312
mp 1282 1289 1313
mp 1260 1281 1314
+ 871 1123
= 0 1316
= 1316 0
+ 1 8
spec 6 8 309
+ 1 1114
+ 1 1123
= 1322 5
= 1123 0
+ 8 1
add0 8
law 1326
+ 8 1113
+ 20 1122
= 1329 28
= 1122 0
add0 1
law 1332
= 1122 2
spec 52 20 309
refl 1113
law 1336
subst 1334 200 1 1335 1337
subst 1331 1119 1 1333 1338
refl 1328
law 1340
subst 1330 1113 1 1339 1341
+ 0 1122
= 1123 1343
spec 56 8 309
refl 1114
law 1346
subst 1344 861 8 1345 1347
subst 1324 1328 1325 1342 1348
subst 1324 1325 8 1327 1349
refl 1321
law 1351
subst 1323 1114 8 1350 1352
+ 0 1123
= 1316 1354
spec 52 0 309
refl 1115
law 1357
subst 1355 51 1 1356 1358
subst 1318 1321 1319 1353 1359
subst 1318 1319 8 1320 1360
subst 1317 1115 8 1361 1358
mp 1259 1315 1362
subst 1110 1116 870 1258 1363
spec 198 8 309
subst 1107 1108 870 1364 1365
mp 1082 1106 1366
+ 51 873
+ 871 1113
+ 55 1369
+ 1368 1370
+ 873 1369
= 1372 873
+ 200 1122
+ 885 1374
= 1375 885
+ 51 885
+ 55 1374
+ 1377 1378
= 1379 891
imp 1376 1380
imp 879 1381
+ 880 1133
+ 902 1383
= 1384 8
+ 51 902
+ 55 1383
+ 1386 1387
= 1388 908
imp 1385 1389
imp 879 1390
all 1391
+ 897 1147
+ 919 1393
= 1394 8
+ 51 919
+ 55 1393
+ 1396 1397
= 1398 218
imp 1395 1399
imp 913 1400
all 1401
all 1402
* 54 207
+ 1404 1
+ 914 1405
+ 1406 101
= 1407 8
+ 51 1406
+ 1409 936
= 1410 218
imp 1408 1411
imp 913 1412
all 1413
all 1414
all 1415
spec 952 873 965
spec 1416 1369 1417
spec 1403 54 1418
spec 1392 873 1419
spec 1382 0 1420
mp 879 1421 971
+ 872 1113
= 1423 872
+ 884 1122
= 1425 884
+ 51 1122
+ 980 1427
= 1428 980
imp 1426 1429
imp 1120 1430
+ 901 1133
= 1432 8
+ 51 1133
+ 989 1434
= 1435 1140
imp 1433 1436
imp 1120 1437
all 1438
+ 918 1147
= 1440 8
+ 51 1147
+ 999 1442
= 1443 218
imp 1441 1444
imp 1145 1445
all 1446
all 1447
+ 1405 101
= 1449 8
+ 51 1405
+ 1451 1009
= 1452 218
imp 1450 1453
imp 1145 1454
all 1455
all 1456
all 1457
spec 1177 872 1178
spec 1458 1113 1459
spec 1448 1 1460
spec 1439 872 1461
spec 1431 8 1462
mp 1120 1463 1184
+ 1047 1229
= 1465 1047
imp 1120 1466
imp 976 1467
= 1119 8
= 1465 908
imp 1469 1470
imp 976 1471
all 1472
= 1465 218
imp 1469 1474
imp 995 1475
all 1476
all 1477
+ 1 101
= 1479 8
+ 1047 1009
= 1481 218
imp 1480 1482
imp 995 1483
all 1484
all 1485
all 1486
spec 1025 1 1038
spec 1487 1 1488
spec 1478 54 1489
spec 1473 1 1490
spec 1468 20 1491
mp 976 1492 1044
mp 1120 1493 1184
mp 1424 1464 1494
mp 1373 1422 1495
= 0 1370
= 20 1368
+ 871 885
= 101 1499
+ 1499 0
= 124 1501
imp 93 1502
imp 1500 1503
= 116 8
= 122 11
imp 188 1506
imp 1505 1507
all 1508
= 208 8
= 371 11
imp 188 1511
imp 1510 1512
all 1513
all 1514
spec 195 20 309
spec 1515 0 1516
spec 1509 1368 1517
spec 1504 1370 1518
= 0 1499
= 1499 0
+ 1 20
spec 6 20 309
+ 1 873
+ 1 885
= 1525 5
= 885 0
+ 1 872
+ 1 884
= 1529 5
= 884 0
+ 20 1
add0 20
law 1533
= 884 2
spec 56 20 309
refl 872
law 1537
subst 1535 862 20 1536 1538
subst 1531 1532 20 1534 1539
refl 1528
law 1541
subst 1530 872 20 1540 1542
+ 0 884
= 885 1544
spec 52 8 309
refl 873
law 1547
subst 1545 871 1 1546 1548
subst 1527 1528 1522 1543 1549
subst 1527 1522 20 1523 1550
refl 1524
law 1552
subst 1526 873 20 1551 1553
+ 0 885
= 1499 1555
refl 1368
law 1557
subst 1556 51 1 1356 1558
subst 1521 1524 1522 1554 1559
subst 1521 1522 20 1523 1560
subst 1520 1368 20 1561 1558
mp 1498 1519 1562
+ 861 1374
= 0 1564
= 1564 0
add0 0
law 1567
+ 0 1369
+ 8 1374
= 1570 11
= 1374 0
+ 1 1113
+ 1 1122
= 1574 5
refl 1573
law 1576
subst 1575 1113 1 1339 1577
= 1374 1343
refl 1369
law 1580
subst 1579 871 1 1546 1581
subst 1572 1573 1119 1578 1582
subst 1572 1119 1 1333 1583
refl 1569
law 1585
subst 1571 1369 1 1584 1586
+ 0 1374
= 1564 1588
spec 56 0 309
refl 1370
law 1591
subst 1589 55 0 1590 1592
subst 1566 1569 2 1587 1593
subst 1566 2 0 1568 1594
subst 1565 1370 0 1595 1592
mp 1497 1563 1596
subst 1085 1371 874 1496 1597
mp 1081 1367 1598
subst 867 875 865 1080 1599
refl 851
law 1601
subst 866 851 865 1600 1602
+ 51 1369
+ 865 1604
+ 864 1369
= 1606 864
+ 888 1374
= 1608 888
+ 51 1374
+ 893 1610
= 1611 893
imp 1609 1612
imp 976 1613
+ 900 54
+ 883 1615
+ 1616 1383
= 1617 8
+ 55 1616
+ 51 1383
+ 1619 1620
= 1621 908
imp 1618 1622
imp 976 1623
all 1624
+ 917 54
+ 900 1626
+ 1627 1393
= 1628 8
+ 55 1627
+ 51 1393
+ 1630 1631
= 1632 218
imp 1629 1633
imp 995 1634
all 1635
all 1636
+ 1404 54
+ 917 1638
+ 1639 101
= 1640 8
+ 55 1639
+ 1642 1009
= 1643 218
imp 1641 1644
imp 995 1645
all 1646
all 1647
all 1648
spec 1025 864 1038
spec 1649 1369 1650
spec 1637 54 1651
spec 1625 864 1652
spec 1614 0 1653
mp 976 1654 1044
+ 863 1113
= 1656 863
+ 887 1122
= 1658 887
+ 982 1427
= 1660 982
imp 1659 1661
imp 976 1662
+ 1615 1133
= 1664 8
+ 55 1615
+ 1666 1434
= 1667 908
imp 1665 1668
imp 976 1669
all 1670
+ 1626 1147
= 1672 8
+ 55 1626
+ 1674 1442
= 1675 218
imp 1673 1676
imp 995 1677
all 1678
all 1679
+ 1638 101
= 1681 8
+ 55 1638
+ 1683 1009
= 1684 218
imp 1682 1685
imp 995 1686
all 1687
all 1688
all 1689
spec 1025 863 1038
spec 1690 1113 1691
spec 1680 54 1692
spec 1671 863 1693
spec 1663 8 1694
mp 976 1695 1044
+ 1049 1229
= 1697 1049
imp 976 1698
imp 976 1699
= 1697 908
imp 1053 1701
imp 976 1702
all 1703
= 1697 218
imp 1053 1705
imp 995 1706
all 1707
all 1708
+ 1049 1009
= 1710 218
imp 1064 1711
imp 995 1712
all 1713
all 1714
all 1715
spec 1025 54 1038
spec 1716 1 1717
spec 1709 54 1718
spec 1704 54 1719
spec 1700 20 1720
mp 976 1721 1044
mp 976 1722 1044
mp 1657 1696 1723
mp 1607 1655 1724
= 1 1604
= 852 865
+ 861 888
= 799 1728
= 1 0
+ 1728 0
= 859 1731
imp 1730 1732
imp 1729 1733
= 818 8
+ 818 1
= 1736 11
imp 1730 1737
imp 1735 1738
all 1739
= 838 8
+ 838 20
= 1742 11
imp 188 1743
imp 1741 1744
all 1745
all 1746
spec 195 852 309
spec 1747 1 1748
spec 1740 865 1749
spec 1734 1604 1750
= 799 0
+ 54 805
+ 54 798
= 1754 0
+ 861 872
+ 55 1756
+ 1112 1757
+ 1111 1756
= 1759 864
+ 862 884
+ 1121 1761
= 1762 888
+ 55 1761
+ 1126 1764
= 1765 893
imp 1763 1766
imp 879 1767
+ 883 901
+ 1132 1769
= 1770 8
+ 55 1769
+ 1137 1772
= 1773 908
imp 1771 1774
imp 879 1775
all 1776
+ 900 918
+ 1146 1778
= 1779 8
+ 55 1778
+ 1151 1781
= 1782 218
imp 1780 1783
imp 913 1784
all 1785
all 1786
+ 1162 936
= 1788 218
imp 1161 1789
imp 913 1790
all 1791
all 1792
all 1793
spec 952 1111 965
spec 1794 1756 1795
spec 1787 54 1796
spec 1777 864 1797
spec 1768 0 1798
mp 879 1799 971
+ 55 884
+ 1190 1801
= 1802 982
imp 978 1803
imp 879 1804
+ 55 901
+ 1198 1806
= 1807 908
imp 987 1808
imp 879 1809
all 1810
+ 55 918
+ 1207 1812
= 1813 218
imp 997 1814
imp 913 1815
all 1816
all 1817
spec 1222 872 1223
spec 1818 54 1819
spec 1811 863 1820
spec 1805 8 1821
mp 879 1822 971
mp 974 1823 1078
mp 1760 1800 1824
= 805 1757
= 798 0
= 1754 1263
imp 1827 1828
imp 1262 1829
= 817 0
+ 54 817
= 1832 11
imp 1831 1833
imp 1267 1834
all 1835
spec 1277 805 1278
spec 1836 1112 1837
spec 1830 1757 1838
mp 1260 1839 1314
+ 51 1756
+ 1370 1841
+ 1369 1756
= 1843 1756
+ 1374 1761
= 1845 1761
+ 51 1761
+ 1378 1847
= 1848 1764
imp 1846 1849
imp 976 1850
+ 1383 1769
= 1852 8
+ 51 1769
+ 1387 1854
= 1855 908
imp 1853 1856
imp 976 1857
all 1858
+ 1393 1778
= 1860 8
+ 51 1778
+ 1397 1862
= 1863 218
imp 1861 1864
imp 995 1865
all 1866
all 1867
+ 930 1
+ 914 1869
+ 1870 101
= 1871 8
+ 55 1870
+ 1873 1009
= 1874 218
imp 1872 1875
imp 995 1876
all 1877
all 1878
all 1879
spec 1025 1369 1038
spec 1880 1756 1881
spec 1868 54 1882
spec 1859 1756 1883
spec 1851 0 1884
mp 976 1885 1044
+ 1113 872
= 1887 872
+ 1122 884
= 1889 884
+ 1427 1801
= 1891 1801
imp 1890 1892
imp 879 1893
+ 1133 901
= 1895 8
+ 1434 1806
= 1897 908
imp 1896 1898
imp 879 1899
all 1900
+ 1147 918
= 1902 8
+ 1442 1812
= 1904 218
imp 1903 1905
imp 913 1906
all 1907
all 1908
+ 1869 101
= 1910 8
+ 51 1869
+ 1912 936
= 1913 218
imp 1911 1914
imp 913 1915
all 1916
all 1917
all 1918
spec 952 1113 965
spec 1919 872 1920
spec 1909 54 1921
spec 1901 872 1922
spec 1894 8 1923
mp 879 1924 971
+ 1229 1047
= 1926 1047
imp 1120 1927
imp 879 1928
= 1926 908
imp 1469 1930
imp 879 1931
all 1932
= 1926 218
imp 1469 1934
imp 913 1935
all 1936
all 1937
+ 1229 936
= 1939 218
imp 1480 1940
imp 913 1941
all 1942
all 1943
all 1944
spec 952 1 965
spec 1945 1 1946
spec 1938 54 1947
spec 1933 1 1948
spec 1929 20 1949
mp 879 1950 971
mp 1120 1951 1184
mp 1888 1925 1952
mp 1844 1886 1953
= 21 1841
= 8 1564
= 189 0
+ 1564 0
= 798 1958
imp 1957 1959
imp 1956 1960
= 211 0
= 817 11
imp 1962 1963
imp 40 1964
all 1965
spec 195 0 309
spec 194 21 1967
spec 1966 1370 1968
spec 1961 1841 1969
mp 1497 1970 1596
+ 1368 1115
+ 873 1114
= 1973 1756
+ 885 1123
= 1975 1761
+ 1377 1127
= 1977 1847
imp 1976 1978
imp 1120 1979
+ 902 1134
= 1981 8
+ 1386 1138
= 1983 1140
imp 1982 1984
imp 1120 1985
all 1986
+ 919 1148
= 1988 8
+ 1396 1152
= 1990 218
imp 1989 1991
imp 1145 1992
all 1993
all 1994
+ 1409 1009
= 1996 218
imp 1408 1997
imp 1145 1998
all 1999
all 2000
all 2001
spec 1177 873 1178
spec 2002 1114 2003
spec 1995 1 2004
spec 1987 1756 2005
spec 1980 0 2006
mp 1120 2007 1184
+ 980 1191
= 2009 1801
imp 1426 2010
imp 879 2011
+ 989 1199
= 2013 908
imp 1433 2014
imp 879 2015
all 2016
+ 999 1208
= 2018 218
imp 1441 2019
imp 913 2020
all 2021
all 2022
+ 1451 936
= 2024 218
imp 1450 2025
imp 913 2026
all 2027
all 2028
all 2029
spec 952 872 965
spec 2030 1113 2031
spec 2023 54 2032
spec 2017 872 2033
spec 2012 8 2034
mp 879 2035 971
mp 1424 2036 1494
mp 1974 2008 2037
= 189 1501
imp 188 2039
imp 1500 2040
= 211 11
imp 1268 2042
imp 1505 2043
all 2044
spec 1515 8 1516
spec 2045 1368 2046
spec 2041 1115 2047
mp 1498 2048 1562
mp 1259 2049 1362
subst 1957 1972 1841 2038 2050
mp 1955 1971 2051
subst 1827 1842 1757 1954 2052
mp 1826 1840 2053
subst 1755 1758 865 1825 2054
spec 198 805 309
subst 1752 1753 865 2055 2056
mp 1727 1751 2057
= 1 1369
= 1 1284
imp 1730 2060
spec 204 1 1287
spec 2061 1369 2062
= 1 1113
= 1 201
imp 1730 2065
spec 1296 1 1297
spec 2066 1113 2067
= 1 1
= 1 1293
imp 1730 2070
spec 1306 1 1307
spec 2071 1 2072
refl 1
law 2074
mp 2069 2073 2075
mp 2064 2068 2076
mp 2059 2063 2077
mp 1726 2058 2078
subst 860 1605 865 1725 2079
subst 860 865 851 1603 2080
mp 857 858 2081
intro 2082
mp 816 855 2083
= 825 21
imp 2085 83
all 2086
imp 2087 83
imp 789 2088
imp 327 2089
+ 702 0
= 2091 101
imp 2092 83
all 2093
imp 2094 83
+ 1097 0
= 2096 124
imp 2097 83
all 2098
imp 2099 83
imp 97 2100
imp 2095 2101
all 2102
= 674 101
imp 2104 83
all 2105
imp 2106 83
+ 673 20
+ 2108 0
= 2109 124
imp 2110 83
all 2111
imp 2112 83
imp 97 2113
imp 2107 2114
all 2115
all 2116
spec 133 9 309
spec 2117 0 2118
spec 2103 28 2119
spec 2090 21 2120
mp 171 2121 309
mp 784 2122 309
mp 812 2084 2123
mp 804 806 2124
intro 2125
mp 785 797 2126
intro 2127
gen 2128
gen 2129
gen 2130
mp 261 779 2131
intro 2132
s 21
+ 2134 0
= 2135 20
imp 2136 83
all 2137
imp 2138 83
imp 2139 83
= 253 8
imp 2141 83
all 2142
imp 2143 83
imp 2144 83
= 11 189
imp 2146 83
all 2147
imp 2148 83
imp 2145 2149
spec 185 11 309
spec 2150 8 2151
= 136 20
imp 2153 83
all 2154
imp 2155 83
spec 148 8 309
= 136 2134
imp 2158 83
all 2159
imp 2160 83
= 323 252
imp 2162 83
all 2163
imp 2164 83
imp 2144 331
imp 2165 2166
= 2091 20
imp 2168 83
all 2169
imp 2170 83
= 2091 8
imp 2172 83
all 2173
imp 2174 83
imp 97 2175
imp 2171 2176
all 2177
spec 114 9 309
spec 2178 12 2179
spec 2167 8 2180
spec 2159 0 309
+ 135 8
= 2183 0
+ 861 54
+ 55 2185
= 0 2134
= 2134 0
+ 54 11
+ 54 21
= 2190 0
+ 871 54
+ 51 2192
+ 861 1
+ 55 2194
+ 2193 2195
+ 2192 2194
= 2197 2185
+ 51 868
+ 55 872
+ 2199 2200
+ 55 863
= 2201 2202
imp 974 2203
imp 879 2204
= 977 8
= 1802 908
imp 2206 2207
imp 879 2208
all 2209
= 1807 218
imp 987 2211
imp 913 2212
all 2213
all 2214
+ 915 101
= 2216 8
+ 1207 936
= 2218 218
imp 2217 2219
imp 913 2220
all 2221
all 2222
all 2223
spec 952 2192 965
spec 2224 2194 2225
spec 2215 54 2226
spec 2210 2185 2227
spec 2205 0 2228
mp 879 2229 971
spec 1052 8 1075
mp 879 2231 971
mp 976 2232 1044
mp 2198 2230 2233
= 11 2195
= 54 2193
= 21 0
+ 1111 0
= 2190 2238
imp 2237 2239
imp 1282 2240
+ 54 189
= 2242 11
imp 1957 2243
imp 1267 2244
all 2245
spec 1277 11 1278
spec 2246 2193 2247
spec 2241 2195 2248
= 54 2192
spec 1286 2192 1288
spec 1292 54 1298
mp 1300 2252 1311
mp 2250 2251 2253
mp 2236 2249 2254
+ 51 2194
+ 871 1
+ 55 2257
+ 2256 2258
+ 2194 2257
= 2260 2194
+ 51 872
+ 55 1113
+ 2262 2263
= 2264 2200
imp 1424 2265
imp 879 2266
= 1425 8
= 2009 908
imp 2268 2269
imp 879 2270
all 2271
= 2013 218
imp 1433 2273
imp 913 2274
all 2275
all 2276
+ 918 101
= 2278 8
+ 999 936
= 2280 218
imp 2279 2281
imp 913 2282
all 2283
all 2284
all 2285
spec 952 2194 965
spec 2286 2257 2287
spec 2277 54 2288
spec 2272 2194 2289
spec 2267 0 2290
mp 879 2291 971
spec 1468 8 1491
mp 976 2293 1044
mp 1120 2294 1184
mp 2261 2292 2295
= 0 2258
= 8 2256
= 20 873
+ 873 0
= 21 2300
imp 93 2301
imp 2299 2302
all 1509
spec 195 8 309
spec 2304 0 2305
spec 193 2256 2306
spec 2303 2258 2307
= 0 873
= 873 0
+ 1 2194
= 1528 5
= 872 0
= 872 2
refl 2194
law 2315
subst 2314 861 8 1345 2316
subst 2313 1325 8 1327 2317
refl 2311
law 2319
subst 2312 2194 8 2318 2320
+ 0 872
= 873 2322
refl 2256
law 2324
subst 2323 51 1 1356 2325
subst 2310 2311 1319 2321 2326
subst 2310 1319 8 1320 2327
subst 2309 2256 8 2328 2325
mp 2298 2308 2329
= 0 1114
= 1114 0
+ 0 2257
= 1328 11
= 1113 0
= 1113 2
refl 2257
law 2337
subst 2336 871 1 1546 2338
subst 2335 1119 1 1333 2339
refl 2333
law 2341
subst 2334 2257 1 2340 2342
+ 0 1113
= 1114 2344
refl 2258
law 2346
subst 2345 55 0 1590 2347
subst 2332 2333 2 2343 2348
subst 2332 2 0 1568 2349
subst 2331 2258 0 2350 2347
mp 2297 2330 2351
subst 2237 2259 2195 2296 2352
mp 2235 2255 2353
subst 2191 2196 2186 2234 2354
spec 198 11 309
subst 2188 2189 2186 2355 2356
refl 12
law 2358
subst 2187 12 2186 2357 2359
+ 51 2185
+ 2361 2258
+ 2185 2257
= 2363 2185
+ 51 863
+ 2365 2263
= 2366 2202
imp 1657 2367
imp 879 2368
= 1658 8
+ 51 887
+ 2371 1191
= 2372 908
imp 2370 2373
imp 879 2374
all 2375
+ 51 1615
+ 2377 1199
= 2378 218
imp 1665 2379
imp 913 2380
all 2381
all 2382
+ 1626 101
= 2384 8
+ 51 1626
+ 2386 936
= 2387 218
imp 2385 2388
imp 913 2389
all 2390
all 2391
all 2392
spec 952 2185 965
spec 2393 2257 2394
spec 2383 54 2395
spec 2376 2185 2396
spec 2369 0 2397
mp 879 2398 971
spec 1700 8 1720
mp 976 2400 1044
mp 976 2401 1044
mp 2364 2399 2402
= 9 2361
+ 871 863
= 135 2405
+ 2405 0
= 2183 2407
imp 93 2408
imp 2406 2409
+ 322 20
= 2411 11
imp 188 2412
imp 1090 2413
all 2414
spec 1102 0 1103
spec 2415 2361 2416
spec 2410 2258 2417
+ 2193 2256
+ 2199 2262
= 2420 2365
imp 974 2421
imp 1120 2422
+ 1190 980
= 2424 1140
imp 2206 2425
imp 1120 2426
all 2427
+ 1198 989
= 2429 218
imp 987 2430
imp 1145 2431
all 2432
all 2433
+ 1207 1009
= 2435 218
imp 2217 2436
imp 1145 2437
all 2438
all 2439
all 2440
spec 1177 2192 1178
spec 2441 2194 2442
spec 2434 1 2443
spec 2428 2185 2444
spec 2423 0 2445
mp 1120 2446 1184
mp 2198 2447 2233
= 1109 2238
imp 188 2449
imp 1282 2450
spec 1272 2193 1279
spec 2451 2256 2452
mp 2236 2453 2254
mp 2298 2454 2329
subst 1110 2419 2361 2448 2455
subst 1107 1108 2361 2456 1365
mp 2404 2418 2457
mp 2297 2458 2351
subst 2184 2362 2186 2403 2459
subst 2184 2186 12 2360 2460
mp 13 2182 2461
intro 2462
mp 2161 2181 2463
mp 2139 2464 309
mp 2156 2157 2465
intro 2466
mp 2140 2152 2467
gen 2468
gen 2469
mp 251 2133 2470
intro 2471
mp 234 309 309
intro 2473
intro 2474
mp 236 309 2475
intro 2476
dne 2477
mp 106 2478 309
intro 2479
intro 2480
gen 2481
gen 2482
gen 2483
mp 245 2472 2484
intro 2485
mp 233 309 309
intro 2487
intro 2488
mp 236 309 2489
intro 2490
dne 2491
mp 232 2492 309
intro 2493
intro 2494
gen 2495
gen 2496
gen 2497
mp 241 2486 2498
intro 2499
* 392 8
+ 2501 208
* 207 8
+ 2503 116
+ 2502 2504
= 2505 0
* 209 0
+ 2507 211
+ 392 207
* 2509 8
+ 2510 836
= 2511 0
+ 70 211
* 101 8
+ 2514 836
+ 2514 0
= 2515 2516
refl 2513
law 2518
subst 2517 211 8 309 2519
+ 64 836
= 2511 2521
refl 2508
law 2523
subst 2522 209 20 309 2524
subst 2512 2513 218 2520 2525
* 0 208
* 0 207
+ 101 116
+ 2528 2529
+ 2527 2530
= 0 2511
+ 2527 2528
+ 2533 2529
* 8 207
* 8 392
+ 2535 2536
+ 2537 0
+ 2536 0
+ 2535 2539
= 2538 2540
* 20 392
+ 2542 8
+ 2543 0
+ 2542 11
= 2544 2545
all 2546
spec 26 2527 309
spec 2547 2528 2548
spec 2541 2529 2549
+ 2533 211
+ 2537 836
= 2552 2538
+ 0 208
= 311 2554
spec 18 116 309
spec 2555 101 2556
refl 2551
law 2558
subst 2553 211 2529 2557 2559
+ 0 836
= 2511 2561
= 2510 0
+ 208 207
* 2564 0
+ 207 392
* 2566 8
= 2567 0
+ 215 213
+ 2503 2501
= 2570 0
+ 2527 213
+ 2535 2501
+ 2535 0
= 2573 2574
* 392 0
* 0 392
= 2576 2577
spec 66 207 309
spec 2578 0 2579
refl 2572
law 2581
subst 2575 213 2528 2580 2582
+ 0 2501
= 2570 2584
= 213 2528
spec 66 208 309
spec 2586 0 2587
refl 2569
law 2589
subst 2585 215 2527 2588 2590
subst 2571 2572 2533 2583 2591
* 2566 0
+ 213 2576
= 2593 2594
* 436 0
+ 2576 59
= 2596 2597
all 2598
spec 80 208 309
spec 2599 207 2600
spec 2595 0 2601
subst 2568 2569 2533 2592 2602
= 2510 64
+ 0 392
= 393 2605
spec 18 207 309
spec 2606 208 2607
refl 2507
law 2609
subst 2604 209 2564 2608 2610
subst 2563 2565 2533 2603 2611
subst 2562 2507 2533 2612 2524
subst 2512 2551 2534 2560 2613
subst 2512 2534 2531 2550 2614
subst 2532 2508 2531 2615 2524
+ 2528 116
+ 2527 101
+ 2617 2618
+ 2536 208
+ 2535 116
+ 2620 2621
= 2622 0
+ 2527 2529
+ 2528 2624
+ 2536 2574
= 2626 2540
* 20 430
+ 2628 11
+ 2628 0
+ 8 2630
= 2629 2631
all 2632
spec 37 2528 309
spec 2633 2527 2634
spec 2627 2529 2635
+ 116 2618
+ 2528 2637
+ 208 2621
+ 2536 2639
= 2640 2539
= 2639 0
+ 2527 211
+ 2535 836
= 2644 2574
refl 2643
law 2646
subst 2645 211 2529 2557 2647
+ 208 2574
+ 2535 311
= 2649 2650
+ 207 11
+ 8 297
= 2652 2653
all 2654
spec 37 116 309
spec 2655 2527 2656
spec 2651 101 2657
subst 2642 2643 2624 2648 2658
refl 2638
law 2660
subst 2641 2637 2624 2659 2661
+ 2620 0
+ 2536 311
= 2663 2664
+ 2628 8
+ 2666 0
= 2667 2629
all 2668
spec 26 2528 309
spec 2669 116 2670
spec 2665 2618 2671
subst 2623 2638 2625 2662 2672
subst 2623 2625 2531 2636 2673
+ 2617 216
+ 2620 2504
= 2676 2663
+ 0 116
= 2504 2678
refl 216
law 2680
subst 2679 215 2527 2588 2681
refl 2675
law 2683
subst 2677 216 2618 2682 2684
+ 0 2504
= 2505 2686
= 2502 2554
refl 214
law 2689
subst 2688 213 2528 2580 2690
refl 217
law 2692
subst 2687 214 2617 2691 2693
subst 2506 2675 2619 2685 2694
subst 2506 2619 2531 2674 2695
subst 2506 2531 2508 2616 2696
subst 2506 2508 218 2526 2697
intro 2698
intro 2699
gen 2700
gen 2701
gen 2702
gen 2703
gen 2704
gen 2705
gen 2706
mp 228 2500 2707
intro 2708
+ 880 8
= 0 2710
= 2710 0
spec 6 0 309
= 2710 16
refl 201
law 2715
subst 2714 200 1 1335 2716
subst 2712 5 0 2713 2717
subst 2711 201 0 2718 2716
subst 188 0 201 2719 309
intro 2720
gen 2721
gen 2722
gen 2723
mp 206 2709 2724
intro 2725
= 9 0
+ 0 54
spec 18 0 309
spec 17 54 2729
+ 8 54
= 0 2731
= 2731 0
s 2
s 1325
= 2735 152
refl 2734
law 2737
subst 2736 2 0 1568 2738
addS 0 1
law 2740
subst 2733 2734 152 2739 2741
refl 2728
law 2743
subst 2732 2728 152 2742 2744
subst 2727 2728 197 2730 2745
gen 2746
mp 199 2726 2747
intro 2748
+ 8 20
+ 20 101
= 2751 28
refl 2750
law 2753
subst 2752 20 0 309 2754
+ 0 101
= 211 2756
refl 189
law 2758
subst 2757 101 8 309 2759
subst 1962 2750 11 2755 2760
intro 2761
intro 2762
gen 2763
gen 2764
gen 2765
gen 2766
mp 196 2749 2767
intro 2768
imp 163 83
spec 181 0 309
spec 180 8 2771
mp 2770 2772 309
mp 171 309 2773
intro 2774
dne 2775
intro 2776
gen 2777
gen 2778
mp 186 2769 2779
intro 2780
= 0 8
imp 2782 83
spec 174 0 309
spec 173 8 2784
imp 110 83
= 11 101
imp 2787 83
all 2788
imp 2789 83
imp 2786 2790
spec 165 8 309
spec 2791 0 2792
mp 159 2793 309
mp 163 2785 2794
imp 188 110
spec 99 8 309
spec 2796 0 2797
refl 0
law 2799
subst 2782 0 8 309 2800
mp 93 2798 2801
mp 97 309 2802
intro 2803
mp 2783 2795 2804
intro 2805
gen 2806
gen 2807
mp 182 2781 2808
intro 2809
spec 157 0 309
mp 151 2811 309
spec 2093 0 309
+ 702 8
= 2814 0
= 0 101
= 0 122
refl 124
law 2818
subst 2817 124 20 309 2819
refl 20
law 2821
subst 2816 20 124 2820 2822
= 2814 117
subst 599 8 152 309 601
+ 54 2756
+ 101 152
+ 116 9
= 0 2828
= 2828 0
+ 101 197
+ 116 1108
= 2832 0
+ 54 102
+ 54 356
= 2835 197
= 117 2678
spec 18 101 309
spec 2837 0 2838
refl 2834
law 2840
subst 2836 102 2756 2839 2841
+ 116 197
+ 54 117
= 2843 2844
+ 208 11
+ 8 311
= 2846 2847
all 2848
spec 37 101 309
spec 2849 54 2850
spec 2845 0 2851
subst 2833 2834 2826 2842 2852
= 2828 117
refl 2827
law 2855
subst 2854 152 197 2746 2856
subst 2830 2831 2826 2853 2857
subst 2829 2827 2826 2858 2856
+ 1063 0
+ 54 116
+ 2861 8
= 2862 0
+ 2861 0
= 2864 2844
+ 1108 0
= 2866 2189
all 2867
spec 26 54 309
spec 2868 101 2869
spec 2865 0 2870
subst 2863 2834 2826 2842 2871
= 2814 16
= 702 0
+ 101 54
spec 2837 54 2838
+ 116 54
= 0 2877
= 2877 0
+ 101 1
s 2880
+ 116 1
s 2882
= 2883 152
add0 101
law 2885
refl 2881
law 2887
subst 2884 2880 101 2886 2888
addS 101 1
law 2890
subst 2879 2881 322 2889 2891
refl 2875
law 2893
subst 2878 2875 322 2892 2894
subst 2874 2875 1063 2876 2895
refl 323
law 2897
subst 2873 322 1063 2896 2898
subst 2815 2860 2826 2872 2899
subst 2815 2826 2827 2859 2900
subst 2824 152 8 2825 2901
subst 2815 124 20 2823 2902
mp 324 2813 2903
intro 2904
mp 2095 309 2905
intro 2906
gen 2907
mp 155 2812 2908
intro 2909
dne 2910
mp 327 309 2911
intro 2912
= 101 102
subst 2782 0 1 309 2800
= 0 2880
refl 1532
law 2917
subst 2916 1532 20 1534 2918
subst 2914 1 0 2915 2919
subst 1268 28 8 309 2920
mp 40 309 2921
intro 2922
dne 2923
mp 327 309 2924
intro 2925
mp 151 2913 2926
intro 2927
dne 2928
mp 327 309 2929
intro 2930
gen 2931
mp 96 309 2932
intro 2933
dne 2934
intro 2935
intro 2936
gen 2937
gen 2938
mp 175 2810 2939
intro 2940
= 11 135
imp 2942 83
all 2943
imp 2944 83
imp 183 2945
all 2946
imp 165 2947
all 2948
imp 86 83
= 11 1
imp 2951 83
all 2952
imp 2953 83
imp 2950 2954
all 2955
ind 165
mp 86 309 740
intro 2958
dne 2959
intro 2960
gen 2961
mp 2956 2957 2962
= 28 322
imp 2964 83
all 2965
imp 2966 83
= 11 702
imp 2968 83
all 2969
imp 2970 83
spec 142 0 309
spec 141 20 2972
imp 287 83
= 11 116
imp 2975 83
all 2976
imp 2977 83
imp 2974 2978
spec 2979 0 309
= 2091 9
imp 2981 83
all 2982
imp 2983 83
imp 287 2984
spec 142 20 309
spec 2985 0 2986
mp 110 2987 309
subst 2175 152 8 2825 2988
mp 327 309 2989
intro 2990
mp 2786 2980 2991
mp 2790 2973 2992
subst 2971 152 8 2825 2993
mp 2967 309 2994
intro 2995
gen 2996
mp 155 2812 2997
intro 2998
dne 2999
mp 2945 309 3000
intro 3001
= 11 322
imp 3003 83
all 3004
imp 3005 83
spec 86 9 309
subst 3006 1 0 2915 3007
mp 2945 309 3008
intro 3009
mp 151 3002 3010
intro 3011
dne 3012
intro 3013
gen 3014
intro 3015
gen 3016
mp 2949 2963 3017
mp 166 2941 3018
intro 3019
= 152 1
imp 3021 83
= 9 152
imp 3023 83
all 3024
imp 3025 83
imp 3022 3026
imp 157 3027
all 3028
imp 2069 83
= 1 152
imp 3031 83
all 3032
imp 3033 83
imp 3030 3034
ind 157
mp 2069 309 2075
intro 3037
dne 3038
intro 3039
mp 3035 3036 3040
= 152 152
spec 3024 0 309
refl 152
law 3044
mp 3042 3043 3045
intro 3046
intro 3047
intro 3048
gen 3049
mp 3029 3041 3050
mp 158 3020 3051
intro 3052
nz 0
law 3054
+ 8 152
= 3056 1325
+ 0 9
= 3058 2
= 9 1
imp 3059 3060
+ 0 135
= 3062 16
= 135 8
imp 3063 3064
all 3065
spec 49 152 309
spec 3066 1 3067
spec 3061 8 3068
+ 20 9
= 3070 0
= 0 1532
refl 1325
law 3073
subst 3072 1325 8 1327 3074
subst 2184 8 1325 3075 309
+ 54 16
= 0 2183
+ 1109 8
= 3079 0
= 2190 197
= 28 45
spec 18 8 309
spec 3082 0 3083
refl 2189
law 3085
subst 3081 11 16 3084 3086
+ 1109 0
+ 54 28
= 3088 3089
spec 2868 8 2869
spec 3090 0 3091
subst 3080 2189 3077 3087 3092
= 2183 16
spec 3082 54 3083
+ 20 54
= 0 3096
= 3096 0
s 1532
= 3099 152
refl 2735
law 3101
subst 3100 1325 8 1327 3102
addS 8 1
law 3104
subst 3098 2735 9 3103 3105
refl 2731
law 3107
subst 3097 2731 9 3106 3108
subst 1107 2731 1108 3095 3109
refl 10
law 3111
subst 3094 9 1108 3110 3112
subst 2184 2866 3077 3093 3113
subst 3078 10 3077 3114 3112
+ 8 197
+ 20 1108
= 3117 0
+ 20 197
= 3119 3089
+ 101 11
+ 8 102
= 3121 3122
all 3123
spec 37 8 309
spec 3124 54 3125
spec 3120 0 3126
subst 3118 2189 3077 3087 3127
= 3070 28
refl 3056
law 3130
subst 3129 152 197 2746 3131
subst 3071 3116 3077 3128 3132
subst 3071 3077 10 3115 3133
subst 3071 10 1325 3076 3134
mp 3057 3069 3135
mp 3021 3055 3136
mp 83 309 3137
intro 3138
gen 3139
mp 146 309 3140
intro 3141
dne 3142
intro 3143
gen 3144
mp 149 3053 3145
intro 3146
= 323 135
imp 3148 83
all 3149
imp 3150 83
spec 3149 0 309
+ 322 8
= 3153 152
= 0 124
refl 28
law 3156
subst 3155 28 8 309 3157
subst 599 8 28 3158 601
= 3153 0
+ 54 45
s 28
s 124
= 0 3163
= 3163 0
+ 45 54
+ 8 101
+ 3167 54
= 3168 0
+ 0 1109
= 3116 2189
spec 37 0 309
spec 36 54 3172
spec 3171 20 3173
+ 0 3096
+ 8 2875
= 3176 11
= 102 2756
spec 18 20 309
spec 3178 54 3179
refl 3175
law 3181
subst 3177 3096 1109 3180 3182
+ 3167 0
= 3184 3122
spec 26 0 309
spec 25 20 3186
spec 3185 54 3187
subst 3169 3175 3170 3183 3188
subst 3169 3170 3161 3174 3189
s 45
= 0 3168
+ 45 1
s 3193
+ 3167 1
s 3195
= 3196 152
add0 45
law 3198
refl 3194
law 3200
subst 3197 3193 45 3199 3201
addS 45 1
law 3203
subst 3169 3194 3191 3202 3204
refl 3166
law 3206
subst 3192 3166 3191 3205 3207
= 3163 152
spec 3178 0 3179
refl 3162
law 3211
subst 3209 28 45 3210 3212
subst 3165 3191 3166 3208 3213
subst 3165 3166 3161 3190 3214
subst 3164 3162 3161 3215 3212
+ 1063 8
= 3217 0
+ 54 124
= 3219 197
refl 3089
law 3221
subst 3220 28 45 3210 3222
= 2860 2834
spec 2868 20 2869
spec 3224 0 3225
subst 3218 3089 3161 3223 3226
= 3153 16
= 322 0
= 0 2875
= 2875 0
= 2881 152
refl 3099
law 3233
subst 3232 1532 20 1534 3234
addS 20 1
law 3236
subst 3231 3099 135 3235 3237
refl 3096
law 3239
subst 3230 3096 135 3238 3240
subst 3229 3096 1109 3180 3241
refl 136
law 3243
subst 3228 135 1109 3242 3244
subst 3160 3088 3161 3227 3245
subst 3160 3161 3162 3216 3246
subst 3154 28 8 3159 3247
mp 137 3152 3248
intro 3249
mp 3151 309 3250
intro 3251
gen 3252
mp 96 309 3253
intro 3254
dne 3255
intro 3256
gen 3257
gen 3258
mp 143 3147 3259
intro 3260
+ 208 101
+ 3262 0
= 3263 122
imp 3264 83
all 3265
imp 3266 83
+ 611 0
= 3268 3262
imp 3269 83
all 3270
imp 3271 83
+ 3262 11
= 3273 122
spec 3270 11 309
+ 611 21
= 3276 2756
+ 208 8
= 0 208
= 0 616
refl 3278
law 3281
subst 3280 3278 116 309 3282
refl 116
law 3284
subst 3279 116 3278 3283 3285
+ 616 0
= 3276 3287
= 0 356
refl 102
law 3290
subst 3289 102 20 309 3291
subst 2816 20 102 3292 2822
= 3276 0
+ 101 208
+ 8 3295
+ 0 3296
+ 3278 102
+ 616 356
= 0 3299
= 3299 0
+ 8 208
+ 3302 2756
+ 20 207
+ 8 116
+ 3304 3305
= 3306 0
+ 0 3295
+ 8 3308
spec 3124 0 3125
spec 35 3295 3310
+ 208 2756
+ 8 3312
+ 207 3305
+ 20 3314
= 3315 28
= 3314 0
+ 0 3262
+ 8 611
= 3319 11
+ 0 207
= 297 3321
spec 18 208 309
spec 3322 101 3323
refl 3318
law 3325
subst 3320 3262 3295 3324 3326
+ 392 11
+ 8 393
= 3328 3329
all 3330
spec 37 208 309
spec 3331 0 3332
spec 2654 101 3333
subst 3317 3318 3308 3327 3334
refl 3313
law 3336
subst 3316 3312 3308 3335 3337
+ 3304 0
+ 20 297
= 3339 3340
= 780 3121
all 3342
spec 26 8 309
spec 3343 208 3344
spec 3341 2756 3345
subst 3307 3313 3309 3338 3346
subst 3307 3309 3297 3311 3347
+ 3302 102
+ 3304 356
= 3350 3339
refl 3349
law 3352
subst 3351 102 2756 2839 3353
+ 0 356
= 3299 3355
spec 3322 8 3323
refl 3298
law 3358
subst 3356 3278 3302 3357 3359
subst 3301 3349 3303 3354 3360
subst 3301 3303 3297 3348 3361
subst 3300 3298 3297 3362 3359
+ 3295 16
+ 116 207
+ 3365 2750
= 3366 0
+ 0 3302
+ 101 3368
+ 8 3304
+ 116 3370
= 3371 0
+ 101 3302
+ 0 3373
+ 116 3304
+ 8 3375
= 3376 11
+ 116 28
+ 20 117
= 3378 3379
spec 2849 8 2850
spec 3380 208 3381
refl 3374
law 3383
subst 3377 3373 3296 3382 3384
+ 116 11
+ 8 117
= 3386 3387
spec 2849 0 2850
spec 3388 3302 3389
subst 3372 3374 3297 3385 3390
+ 208 16
+ 101 3392
+ 207 2750
+ 116 3394
= 3395 117
= 3394 0
+ 0 3278
+ 8 616
= 3399 11
refl 3398
law 3401
subst 3400 3278 3302 3357 3402
spec 2654 8 3333
subst 3397 3398 3368 3403 3404
refl 3393
law 3406
subst 3396 3392 3368 3405 3407
+ 3365 0
+ 116 297
= 3409 3410
+ 3278 0
= 3412 2846
all 3413
spec 26 101 309
spec 3414 208 3415
spec 3411 16 3416
subst 3367 3393 3369 3408 3417
subst 3367 3369 3297 3391 3418
+ 3295 11
+ 3365 21
= 3421 3409
refl 3420
law 3423
subst 3422 11 16 3084 3424
= 3276 805
refl 3273
law 3427
subst 3426 3262 3295 3324 3428
subst 3294 3420 3364 3425 3429
subst 3294 3364 3297 3419 3430
subst 3294 3297 3298 3363 3431
subst 3288 102 20 3293 3432
subst 3277 3278 116 3286 3433
mp 3274 3275 3434
intro 3435
mp 3272 309 3436
intro 3437
gen 3438
mp 105 309 3439
intro 3440
dne 3441
mp 3267 309 3442
intro 3443
gen 3444
mp 120 309 3445
intro 3446
dne 3447
intro 3448
intro 3449
gen 3450
gen 3451
gen 3452
gen 3453
mp 134 3261 3454
intro 3455
= 117 20
imp 3457 83
all 3458
imp 3459 83
= 311 101
imp 3461 83
all 3462
imp 3463 83
= 3386 20
spec 3462 11 309
+ 208 21
= 3467 0
= 3467 16
= 0 116
= 0 371
refl 356
law 3472
subst 3471 356 101 309 3473
refl 101
law 3475
subst 3470 101 356 3474 3476
+ 0 3305
+ 356 0
+ 371 8
= 0 3480
= 3480 0
+ 3305 0
+ 20 208
+ 3484 8
= 3485 0
+ 8 2678
spec 35 116 3310
+ 20 3278
= 3489 28
spec 2555 0 2556
refl 3387
law 3492
subst 3490 117 2678 3491 3493
+ 3484 0
+ 20 311
= 3495 3496
spec 3343 116 3344
spec 3497 0 3498
subst 3486 3387 3487 3494 3499
subst 3486 3487 3478 3488 3500
= 3480 16
spec 2555 8 2556
refl 3479
law 3504
subst 3502 356 3305 3503 3505
subst 3482 3483 3478 3501 3506
subst 3481 3479 3478 3507 3505
+ 116 16
+ 208 2750
= 3510 0
+ 8 371
= 3512 11
refl 3355
law 3514
subst 3513 356 3305 3503 3515
spec 2655 0 2656
spec 2848 8 3517
subst 3511 3355 3478 3516 3518
= 3467 311
refl 3386
law 3521
subst 3520 11 16 3084 3522
subst 3468 3509 3478 3519 3523
subst 3468 3478 3479 3508 3524
subst 3469 356 101 3477 3525
subst 3468 102 20 3293 3526
mp 3465 3466 3527
intro 3528
mp 3464 309 3529
intro 3530
gen 3531
mp 105 309 3532
intro 3533
dne 3534
mp 3460 309 3535
intro 3536
gen 3537
mp 105 309 3538
intro 3539
dne 3540
intro 3541
intro 3542
gen 3543
gen 3544
gen 3545
mp 115 3456 3546
intro 3547
= 1325 0
spec 95 1 309
= 1532 0
subst 3551 8 0 309 1327
mp 3549 3550 3552
intro 3553
intro 3554
gen 3555
gen 3556
mp 100 3548 3557
intro 3558
= 2728 152
spec 89 54 309
= 0 9
subst 3562 152 197 2746 3045
subst 2733 197 152 3563 2730
mp 3560 3561 3564
intro 3565
gen 3566
mp 92 3559 3567
intro 3568
spec 84 0 309
mp 6 3570 2713
intro 3571
gen 3572
mp 87 3569 3573
intro 3574
* 189 8
= 3576 0
* 0 21
* 8 189
= 3579 0
* 0 20
+ 3581 64
* 8 101
* 8 20
+ 3583 3584
= 3585 0
+ 70 64
+ 2514 3584
= 3588 2516
spec 66 0 309
spec 65 8 3590
refl 3587
law 3592
subst 3589 64 59 3591 3593
+ 0 3584
= 3585 3595
spec 65 20 3590
refl 3582
law 3598
subst 3596 3581 70 3597 3599
subst 3586 3587 77 3594 3600
* 8 102
+ 3583 59
= 3602 3603
spec 74 0 309
spec 73 20 3605
spec 3604 8 3606
subst 3580 3582 77 3601 3607
* 189 0
* 0 189
= 3609 3610
spec 66 21 309
spec 3611 0 3612
subst 3577 3578 77 3608 3613
gen 3614
gen 3615
gen 3616
mp 81 3575 3617
intro 3618
* 20 3056
* 20 152
+ 69 3621
= 3620 3622
imp 72 3623
all 3624
* 8 2
* 8 1
+ 59 3627
= 3626 3628
ind 72
* 20 1325
= 3631 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3635 3636
* 20 1
= 0 3638
mul0 8
law 3640
refl 3627
law 3642
subst 3639 3627 1 3641 3643
refl 3634
law 3645
subst 3637 1 3627 3644 3646
= 0 3635
add0 59
law 3649
subst 3648 3634 59 3650 3646
subst 3633 3634 3628 3647 3651
= 3631 70
refl 3626
law 3654
subst 3653 2 0 1568 3655
subst 3632 59 3628 3652 3656
mp 3629 3630 3657
* 101 3070
= 3659 0
* 20 12
* 101 2134
= 3662 0
+ 68 20
* 101 21
+ 3665 101
= 3666 0
+ 71 20
* 101 20
+ 3669 2514
+ 3670 101
= 3671 0
+ 70 20
+ 69 3673
+ 2514 101
+ 3669 3675
+ 3669 0
= 3676 3677
* 101 9
= 0 3679
mulS 20 0
law 3681
refl 3621
law 3683
subst 3680 3621 3673 3682 3684
refl 3674
law 3686
subst 3678 3673 3621 3685 3687
+ 3670 0
+ 3669 2516
= 3689 3690
* 116 101
+ 3692 8
+ 3693 0
+ 3692 11
= 3694 3695
all 3696
spec 26 69 309
spec 3697 70 3698
spec 3691 20 3699
subst 3672 3674 3622 3688 3700
= 3666 2756
refl 3664
law 3703
subst 3702 68 71 309 3704
subst 3667 3668 3622 3701 3705
mulS 20 11
law 3707
subst 3663 3664 3622 3706 3708
* 101 0
= 3659 3710
addS 8 0
law 3712
refl 3620
law 3714
subst 3711 3056 12 3713 3715
subst 3660 3661 3622 3709 3716
intro 3717
gen 3718
mp 3625 3658 3719
gen 3720
gen 3721
mp 75 3619 3722
intro 3723
* 8 152
* 152 8
= 3725 3726
imp 65 3727
all 3728
* 0 1
= 3730 51
ind 65
= 3627 0
= 0 871
refl 51
law 3735
subst 3734 51 1 1356 3736
mul0 0
law 3738
subst 3733 1 51 3737 3739
mp 3731 3732 3740
* 20 9
= 3742 0
+ 59 8
+ 69 20
= 3745 0
+ 64 8
* 9 20
= 0 3748
spec 62 0 309
spec 61 8 3750
refl 3726
law 3752
subst 3749 3726 3747 3751 3753
= 3745 45
refl 3744
law 3756
subst 3755 59 64 309 3757
subst 3746 3747 3726 3754 3758
mulS 8 0
law 3760
subst 3743 3744 3726 3759 3761
intro 3762
gen 3763
mp 3729 3741 3764
gen 3765
mp 67 3724 3766
intro 3767
* 9 152
+ 3725 152
= 3769 3770
imp 61 3771
all 3772
* 152 1
+ 3730 1
= 3774 3775
ind 61
* 9 1
= 3778 0
+ 3627 1
= 0 3780
add0 3730
law 3782
refl 3775
law 3784
subst 3781 3775 3730 3783 3785
= 0 3627
refl 3730
law 3788
subst 3787 3730 1 3739 3789
subst 1730 3730 3775 3786 3790
mul0 152
law 3792
subst 3779 1 3775 3791 3793
mp 3776 3777 3794
* 135 9
= 3796 0
+ 58 9
* 135 8
+ 3799 135
= 3800 0
+ 60 9
+ 69 8
+ 3803 135
= 3804 0
+ 60 8
s 3806
+ 3803 20
s 3808
= 3809 0
+ 3744 0
s 3811
+ 3745 8
s 3813
= 3814 0
+ 3744 152
+ 3745 9
= 3817 3058
= 0 3742
refl 3725
law 3820
subst 3819 3725 3744 3761 3821
refl 3816
law 3823
subst 3818 3744 3725 3822 3824
= 0 3817
addS 3744 0
law 3827
subst 3826 3816 3812 3828 3824
subst 3815 3816 3770 3825 3829
= 3809 152
+ 3803 0
+ 3636 8
= 3832 3833
+ 3669 8
+ 3835 0
+ 3677 8
= 3836 3837
all 3838
spec 32 59 309
spec 3839 0 3840
spec 3834 8 3841
refl 3807
law 3843
subst 3831 3806 3811 3842 3844
subst 3810 3812 3770 3830 3845
addS 60 8
law 3847
subst 3805 3807 3770 3846 3848
= 3800 3062
refl 3798
law 3851
subst 3850 58 60 309 3852
subst 3801 3802 3770 3849 3853
mulS 9 0
law 3855
subst 3797 3798 3770 3854 3856
intro 3857
gen 3858
mp 3773 3795 3859
gen 3860
mp 63 3768 3861
intro 3862
* 54 152
= 3864 152
imp 56 3865
all 3866
* 54 1
= 3868 1
ind 56
mul0 54
law 3871
mp 3869 3870 3872
* 54 9
= 3874 0
= 2185 0
s 1047
s 2194
= 3878 0
s 55
s 861
= 3881 152
refl 3880
law 3883
subst 3882 55 0 309 3884
= 3878 152
add0 55
law 3887
refl 3877
law 3889
subst 3886 1047 55 3888 3890
subst 3879 3880 152 3885 3891
addS 55 1
law 3893
subst 3876 3877 152 3892 3894
mulS 54 0
law 3896
subst 3875 1049 152 3895 3897
intro 3898
gen 3899
mp 3867 3873 3900
mp 57 3863 3901
intro 3902
* 1 152
= 3904 1
imp 52 3905
all 3906
* 1 1
= 3908 1
ind 52
mul0 1
law 3911
mp 3909 3910 3912
* 1 9
= 3914 0
= 2257 0
add0 51
law 3917
subst 3916 51 1 309 3918
mulS 1 0
law 3920
subst 3915 1229 1 3919 3921
intro 3922
gen 3923
mp 3907 3913 3924
mp 53 3903 3925
intro 3926
= 102 28
= 101 20
imp 3928 3929
= 117 11
imp 3931 1505
all 3932
spec 43 20 309
spec 3933 8 3934
spec 3930 0 3935
= 3167 0
spec 17 8 2729
subst 3937 16 11 3938 309
subst 1085 45 11 3939 3210
mp 39 3936 3940
intro 3941
gen 3942
gen 3943
gen 3944
mp 50 3927 3945
intro 3946
+ 20 152
= 3948 3056
imp 3949 40
imp 41 3950
all 3951
= 1325 2
imp 3953 93
ind 41
subst 3551 2 0 1568 309
subst 188 1325 0 3956 3075
intro 3957
mp 3954 3955 3958
= 3162 12
inj 28 11
law 3961
+ 101 9
= 3963 0
subst 3964 3056 12 3713 309
= 0 3963
addS 20 0
law 3967
refl 3948
law 3969
subst 3966 3948 3162 3968 3970
subst 3165 3948 12 3965 3971
mp 3960 3962 3972
mp 39 309 3973
intro 3974
intro 3975
gen 3976
mp 3952 3959 3977
gen 3978
gen 3979
mp 44 3947 3980
intro 3981
+ 101 21
= 3983 0
+ 189 8
= 3985 0
+ 2750 0
+ 2751 0
+ 20 102
= 3988 3989
spec 3343 20 3344
spec 3990 0 3991
= 3985 16
spec 3178 8 3179
refl 22
law 3995
subst 3993 21 2750 3994 3996
subst 3986 3987 34 3992 3997
= 0 3985
+ 189 0
+ 101 28
= 4000 4001
= 3479 3386
all 4003
spec 26 20 309
spec 4004 8 4005
spec 4002 0 4006
subst 3999 22 23 4007 3996
subst 3984 22 34 3998 4008
gen 4009
gen 4010
gen 4011
mp 38 3982 4012
intro 4013
+ 20 16
+ 124 20
= 0 4016
spec 4004 0 4005
spec 3342 8 4018
refl 29
law 4020
subst 4017 29 4015 4019 4021
= 3983 102
refl 23
law 4024
subst 4023 11 16 3084 4025
subst 3984 4015 29 4022 4026
subst 3986 23 29 4027 4007
gen 4028
gen 4029
gen 4030
mp 33 4014 4031
intro 4032
+ 21 152
+ 20 3056
= 4034 4035
imp 24 4036
all 4037
+ 11 1
+ 8 2
= 4039 4040
ind 24
+ 21 1
= 4043 0
= 21 28
= 0 1325
refl 2
law 4047
subst 4046 2 0 1568 4048
refl 11
law 4050
subst 4045 0 2 4049 4051
add0 11
law 4053
subst 4044 11 4040 4052 4054
mp 4041 4042 4055
+ 189 9
= 4057 0
s 22
s 3985
= 4060 0
s 23
s 3983
= 4063 0
+ 20 12
+ 101 2134
= 4066 102
= 0 3070
subst 4068 3056 12 3713 3131
refl 4065
law 4070
subst 4067 12 3056 4069 4071
= 0 4066
addS 20 11
law 4074
subst 4073 4065 4062 4075 4071
subst 4064 4065 4035 4072 4076
= 4060 152
refl 4059
law 4079
subst 4078 22 23 309 4080
subst 4061 4062 4035 4077 4081
addS 21 0
law 4083
subst 4058 4059 4035 4082 4084
intro 4085
gen 4086
mp 4038 4056 4087
gen 4088
gen 4089
mp 27 4033 4090
intro 4091
+ 152 8
= 3056 4093
imp 17 4094
all 4095
= 2 5
ind 17
= 0 1319
refl 5
law 4100
subst 4099 5 0 2713 4101
subst 3549 0 5 4102 1568
mp 4097 4098 4103
s 16
+ 9 20
= 0 4106
spec 14 0 309
spec 13 8 4108
refl 4093
law 4110
subst 4107 4093 4105 4109 4111
= 2134 152
subst 4113 11 16 309 2359
subst 2188 4105 4093 4112 4114
subst 3071 12 4093 4115 3713
intro 4116
gen 4117
mp 4096 4104 4118
gen 4119
mp 19 4092 4120
intro 4121
+ 9 152
s 3056
= 4123 4124
imp 13 4125
all 4126
+ 152 1
= 4128 2734
ind 13
+ 9 1
= 4131 0
subst 3023 0 2 4049 3045
add0 152
law 4134
subst 4132 152 2734 4133 4135
mp 4129 4130 4136
+ 135 9
= 4138 0
s 10
s 2183
= 4141 0
s 12
s 2134
= 4144 152
refl 4143
law 4146
subst 4145 12 3056 4069 4147
= 4141 152
refl 4140
law 4150
subst 4149 10 12 309 4151
subst 4142 4143 4124 4148 4152
addS 9 0
law 4154
subst 4139 4140 4124 4153 4155
intro 4156
gen 4157
mp 4127 4137 4158
gen 4159
mp 15 4122 4160
intro 4161
+ 1 152
= 4163 152
imp 6 4164
all 4165
ind 6
mp 1120 4167 1333
+ 1 9
= 4169 0
s 5
s 1319
= 4172 152
refl 4171
law 4174
subst 4173 5 0 309 4175
addS 1 0
law 4177
subst 4170 4171 152 4176 4178
intro 4179
gen 4180
mp 4166 4168 4181
mp 7 4162 4182
intro 4183
gen 1568
mp 4 4184 4185"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((n1 + n4) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((n5 = (n0 + n6)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((n5 = (n1 + n6)) → False)) → False) → False)) → False) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (n3 = 0))) → ((((∃ n6 : Nat, ((n1 + n6) = n2)) → ((n1 + n4) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (n4 = 0))) → ((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (n5 = (n0 + n6)))) → ((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (n5 = (n1 + n6)))) → False)))))))))) :=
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
