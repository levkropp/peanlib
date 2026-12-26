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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
+ 4 10
= 3 11
imp 12 6
all 13
imp 14 6
imp 9 15
all 16
all 17
all 18
+ 10 2
+ 10 0
= 20 21
imp 22 6
all 23
imp 24 6
all 25
all 26
= 3 10
imp 28 6
all 29
imp 30 6
+ 4 0
s 32
+ 33 2
= 34 11
imp 35 6
all 36
imp 37 6
imp 31 38
all 39
all 40
all 41
+ 4 2
= 43 11
imp 44 6
all 45
imp 46 6
imp 47 22
+ 11 2
= 49 4
imp 50 6
all 51
imp 52 6
z
= 2 54
imp 53 55
imp 56 6
imp 48 57
imp 58 6
= 2 0
imp 59 60
all 61
all 62
all 63
s 10
+ 65 2
= 66 0
imp 67 6
all 68
imp 69 6
imp 70 6
+ 0 2
= 72 10
imp 73 6
all 74
imp 75 6
imp 71 76
all 77
all 78
= 20 0
imp 80 6
all 81
imp 82 6
imp 31 6
imp 83 84
all 85
all 86
= 0 2
imp 88 6
imp 70 89
all 90
all 91
+ 65 0
v n4
+ 94 4
= 93 95
= 66 4
+ 94 2
= 0 98
imp 97 99
imp 96 100
all 101
all 102
all 103
all 104
all 105
+ 94 10
= 107 4
s 4
+ 109 0
v n5
+ 111 94
= 110 112
= 66 111
imp 114 88
imp 113 115
imp 108 116
all 117
all 118
all 119
all 120
all 121
all 122
= 43 0
= 66 95
imp 125 6
all 126
imp 127 6
imp 128 9
imp 124 129
all 130
all 131
all 132
all 133
= 3 65
imp 135 6
all 136
imp 137 6
imp 138 60
imp 83 139
all 140
all 141
imp 142 6
imp 134 143
imp 144 6
imp 145 6
imp 123 146
imp 147 6
imp 148 6
imp 106 149
imp 150 6
imp 151 6
imp 92 152
imp 153 6
imp 154 6
imp 87 155
imp 156 6
imp 157 6
imp 79 158
imp 159 6
imp 160 6
imp 64 161
imp 162 6
imp 163 6
imp 42 164
imp 165 6
imp 166 6
imp 27 167
imp 168 6
imp 169 6
imp 19 170
imp 171 6
v n6
s 173
+ 174 94
v n7
s 176
= 175 177
s 111
+ 179 4
= 180 176
+ 174 2
= 182 176
imp 183 6
all 184
imp 185 6
= 10 111
imp 186 187
+ 176 2
= 189 173
imp 190 6
all 191
imp 192 6
= 10 179
imp 193 194
imp 195 6
imp 188 196
imp 197 6
= 93 177
s 94
+ 200 2
= 201 111
imp 202 6
all 203
imp 204 6
= 2 4
imp 205 206
+ 111 2
= 208 94
imp 209 6
all 210
imp 211 6
= 2 109
imp 212 213
imp 214 6
imp 207 215
imp 216 6
imp 217 88
imp 199 218
imp 198 219
imp 181 220
imp 178 221
all 222
all 223
all 224
all 225
all 226
all 227
all 228
all 229
imp 230 6
imp 172 231
imp 232 6"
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
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
= 96 8
= 20 0
+ 96 20
= 184 11
imp 183 185
imp 182 186
all 187
all 188
all 189
all 190
+ 54 0
= 147 192
all 193
* 1 20
+ 195 0
= 8 196
imp 88 197
all 198
all 199
all 200
v n6
v n5
+ 202 203
= 204 20
+ 111 96
= 206 8
* 202 0
+ 208 111
* 203 0
+ 210 96
+ 209 211
+ 70 8
= 212 213
imp 207 214
imp 205 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
imp 166 83
imp 224 158
all 225
all 226
= 97 184
imp 228 83
all 229
imp 230 83
= 28 21
imp 231 232
+ 184 0
= 234 96
imp 235 83
all 236
imp 237 83
imp 238 145
imp 239 83
imp 233 240
imp 241 83
= 0 8
imp 242 243
all 244
all 245
all 246
s 202
+ 248 111
v n7
s 250
= 249 251
s 203
+ 253 96
= 254 250
+ 248 0
= 256 250
imp 257 83
all 258
imp 259 83
= 20 203
imp 260 261
+ 250 0
= 263 202
imp 264 83
all 265
imp 266 83
= 20 253
imp 267 268
imp 269 83
imp 262 270
imp 271 83
+ 130 8
= 273 251
s 111
+ 275 0
= 276 203
imp 277 83
all 278
imp 279 83
= 0 96
imp 280 281
+ 203 0
= 283 111
imp 284 83
all 285
imp 286 83
s 96
= 0 288
imp 287 289
imp 290 83
imp 282 291
imp 292 83
imp 293 88
imp 274 294
imp 272 295
imp 255 296
imp 252 297
all 298
all 299
all 300
all 301
all 302
all 303
all 304
all 305
= 10 96
imp 307 83
all 308
imp 309 83
= 10 184
imp 311 83
all 312
imp 313 83
imp 310 314
all 315
all 316
all 317
imp 232 83
all 319
imp 320 83
all 321
all 322
s 119
+ 324 0
= 325 184
imp 326 83
all 327
imp 328 83
imp 178 329
all 330
all 331
all 332
imp 178 83
imp 92 334
all 335
all 336
imp 166 162
all 338
all 339
= 273 206
= 131 96
= 8 112
imp 342 343
imp 341 344
all 345
all 346
all 347
all 348
all 349
= 117 96
+ 288 8
+ 203 111
= 352 353
= 131 203
imp 355 88
imp 354 356
imp 351 357
all 358
all 359
all 360
all 361
all 362
all 363
= 131 206
imp 365 83
all 366
imp 367 83
imp 368 310
imp 102 369
all 370
all 371
all 372
all 373
= 10 130
imp 375 83
all 376
imp 377 83
imp 378 243
imp 92 379
all 380
all 381
imp 382 83
imp 374 383
imp 384 83
imp 385 83
imp 364 386
imp 387 83
imp 388 83
imp 350 389
imp 390 83
imp 391 83
imp 340 392
imp 393 83
imp 394 83
imp 337 395
imp 396 83
imp 397 83
imp 227 398
imp 399 83
imp 400 83
imp 247 401
imp 402 83
imp 403 83
imp 333 404
imp 405 83
imp 406 83
imp 323 407
imp 408 83
imp 409 83
imp 318 410
imp 411 83
hyp
= 234 8
imp 414 83
all 415
imp 416 83
imp 417 83
+ 206 0
= 419 8
imp 420 83
all 421
imp 422 83
imp 423 83
= 10 206
imp 425 83
all 426
imp 427 83
imp 424 428
spec 180 21 413
spec 429 0 430
= 325 119
imp 432 83
all 433
imp 434 83
spec 143 28 413
+ 9 184
+ 437 0
= 438 119
imp 439 83
all 440
imp 441 83
= 325 437
imp 443 83
all 444
imp 445 83
s 117
+ 447 0
+ 130 206
= 448 449
imp 450 83
all 451
imp 452 83
+ 449 0
= 454 8
imp 455 83
all 456
imp 457 83
= 448 8
imp 459 83
all 460
imp 461 83
imp 458 462
imp 453 463
+ 203 96
s 465
+ 466 0
= 467 20
imp 468 83
all 469
imp 470 83
= 467 8
imp 472 83
all 473
imp 474 83
imp 92 475
imp 471 476
all 477
+ 147 21
s 28
spec 109 480 413
spec 478 479 481
spec 464 28 482
+ 480 8
= 484 479
spec 444 8 413
+ 324 20
= 487 0
* 54 8
* 54 20
+ 490 54
+ 489 491
+ 55 492
= 0 437
= 437 0
* 1 8
+ 195 54
+ 496 497
+ 55 498
+ 490 1
+ 489 500
+ 51 501
+ 499 502
+ 498 501
= 504 492
+ 54 1
= 506 54
* 1 96
+ 508 54
+ 195 509
* 54 96
+ 511 1
+ 490 512
+ 510 513
+ 511 54
+ 490 515
= 514 516
+ 55 510
+ 51 513
+ 518 519
+ 55 516
= 520 521
imp 517 522
imp 507 523
* 1 111
+ 525 54
+ 508 526
* 54 111
+ 528 1
+ 511 529
+ 527 530
= 531 8
+ 55 527
+ 51 530
+ 533 534
+ 55 8
= 535 536
imp 532 537
imp 507 538
all 539
= 506 20
* 1 203
+ 542 54
+ 525 543
* 54 203
+ 545 1
+ 528 546
+ 544 547
= 548 8
+ 55 544
+ 51 547
+ 550 551
= 552 213
imp 549 553
imp 541 554
all 555
all 556
* 1 202
+ 558 54
+ 542 559
+ 560 96
= 561 8
+ 55 560
+ 51 96
+ 563 564
= 565 213
imp 562 566
imp 541 567
all 568
all 569
all 570
+ 55 111
+ 572 564
= 573 213
imp 207 574
imp 541 575
all 576
all 577
all 578
all 579
+ 54 203
= 581 20
+ 572 211
= 583 213
imp 207 584
imp 582 585
all 586
all 587
all 588
all 589
all 590
spec 222 54 413
spec 591 1 592
spec 580 498 593
spec 571 501 594
spec 557 54 595
spec 540 492 596
spec 524 0 597
spec 3 54 413
mp 507 598 599
+ 497 500
= 601 491
+ 1 54
= 603 54
+ 509 512
= 605 515
+ 51 509
+ 55 512
+ 607 608
+ 55 515
= 609 610
imp 606 611
imp 604 612
+ 526 529
= 614 8
+ 51 526
+ 55 529
+ 616 617
= 618 536
imp 615 619
imp 604 620
all 621
= 603 20
+ 543 546
= 624 8
+ 51 543
+ 55 546
+ 626 627
= 628 213
imp 625 629
imp 623 630
all 631
all 632
+ 559 96
= 634 8
+ 51 559
+ 55 96
+ 636 637
= 638 213
imp 635 639
imp 623 640
all 641
all 642
all 643
+ 51 111
+ 645 637
= 646 213
imp 207 647
imp 623 648
all 649
all 650
all 651
all 652
+ 1 203
= 654 20
+ 645 211
= 656 213
imp 207 657
imp 655 658
all 659
all 660
all 661
all 662
all 663
spec 222 1 413
spec 664 54 665
spec 653 497 666
spec 644 500 667
spec 633 54 668
spec 622 491 669
spec 613 8 670
spec 6 54 413
mp 604 671 672
+ 51 54
+ 55 1
+ 674 675
+ 55 54
= 676 677
imp 507 678
imp 604 679
= 506 8
= 676 536
imp 681 682
imp 604 683
all 684
= 676 213
imp 681 686
imp 623 687
all 688
all 689
+ 54 96
= 691 8
+ 674 637
= 693 213
imp 692 694
imp 623 695
all 696
all 697
all 698
spec 653 54 666
spec 699 1 700
spec 690 54 701
spec 685 54 702
spec 680 20 703
mp 604 704 672
mp 507 705 599
mp 602 673 706
mp 505 600 707
= 21 502
= 147 499
+ 489 510
= 9 711
= 184 0
+ 711 0
= 437 714
imp 713 715
imp 712 716
= 130 8
= 206 0
= 449 11
imp 719 720
imp 718 721
all 722
= 288 8
+ 288 20
= 725 11
imp 183 726
imp 724 727
all 728
all 729
spec 190 147 413
spec 730 21 731
spec 723 499 732
spec 717 502 733
= 9 0
+ 54 8
= 736 0
+ 51 498
+ 195 1
+ 496 739
+ 55 740
+ 738 741
+ 498 740
= 743 498
+ 508 1
+ 195 745
+ 510 746
= 747 510
+ 51 510
+ 55 746
+ 749 750
= 751 518
imp 748 752
imp 604 753
+ 525 1
+ 508 755
+ 527 756
= 757 8
+ 51 527
+ 55 756
+ 759 760
= 761 536
imp 758 762
imp 604 763
all 764
+ 542 1
+ 525 766
+ 544 767
= 768 8
+ 51 544
+ 55 767
+ 770 771
= 772 213
imp 769 773
imp 623 774
all 775
all 776
+ 51 560
+ 778 637
= 779 213
imp 562 780
imp 623 781
all 782
all 783
all 784
spec 653 498 666
spec 785 740 786
spec 777 54 787
spec 765 498 788
spec 754 0 789
mp 604 790 672
+ 497 739
= 792 497
+ 1 1
= 794 1
+ 509 745
= 796 509
+ 51 745
+ 607 798
= 799 607
imp 797 800
imp 795 801
+ 526 755
= 803 8
+ 51 755
+ 616 805
+ 51 8
= 806 807
imp 804 808
imp 795 809
all 810
= 794 20
+ 543 766
= 813 8
+ 51 766
+ 626 815
= 816 213
imp 814 817
imp 812 818
all 819
all 820
+ 636 564
= 822 213
imp 635 823
imp 812 824
all 825
all 826
all 827
+ 645 564
= 829 213
imp 207 830
imp 812 831
all 832
all 833
all 834
all 835
spec 664 1 665
spec 836 497 837
spec 828 739 838
spec 821 1 839
spec 811 497 840
spec 802 8 841
spec 3 1 413
mp 795 842 843
+ 51 1
+ 674 845
= 846 674
imp 507 847
imp 795 848
= 846 807
imp 681 850
imp 795 851
all 852
= 846 213
imp 681 854
imp 812 855
all 856
all 857
+ 674 564
= 859 213
imp 692 860
imp 812 861
all 862
all 863
all 864
spec 836 54 837
spec 865 1 866
spec 858 1 867
spec 853 54 868
spec 849 20 869
mp 795 870 843
mp 507 871 599
mp 793 844 872
mp 744 791 873
= 0 741
= 54 738
+ 496 510
= 54 877
+ 877 0
= 736 879
imp 88 880
imp 878 881
= 54 8
+ 54 20
= 884 11
imp 183 885
imp 883 886
all 887
all 888
spec 190 54 413
spec 889 0 890
spec 888 738 891
spec 882 741 892
= 54 498
= 54 0
+ 496 0
= 54 896
imp 895 897
spec 200 0 413
spec 199 54 899
spec 898 498 900
= 54 497
= 54 196
imp 895 903
+ 508 0
= 8 905
imp 88 906
all 907
spec 200 8 413
spec 908 54 909
spec 904 497 910
= 54 54
= 54 905
imp 895 913
+ 525 0
= 8 915
imp 88 916
all 917
spec 200 20 413
spec 918 54 919
spec 914 54 920
refl 54
law 922
mp 912 921 923
mp 902 911 924
mp 894 901 925
mp 876 893 926
+ 489 746
= 0 928
= 928 0
add0 0
law 931
+ 0 740
+ 8 746
= 934 11
= 746 0
add0 1
law 937
+ 1 739
+ 1 745
= 940 5
= 745 0
= 745 2
spec 52 20 413
refl 739
law 945
subst 943 195 1 944 946
subst 942 794 1 938 947
refl 939
law 949
subst 941 739 1 948 950
+ 0 745
= 746 952
spec 52 8 413
refl 740
law 955
subst 953 496 1 954 956
subst 936 939 794 951 957
subst 936 794 1 938 958
refl 933
law 960
subst 935 740 1 959 961
+ 0 746
= 928 963
spec 56 0 413
refl 741
law 966
subst 964 55 0 965 967
subst 930 933 2 962 968
subst 930 2 0 932 969
subst 929 741 0 970 967
mp 875 927 971
subst 737 742 499 874 972
spec 193 0 413
subst 735 192 499 973 974
mp 710 734 975
+ 496 500
+ 51 977
+ 489 739
+ 51 979
+ 978 980
+ 977 979
= 982 501
+ 195 512
+ 490 745
+ 984 985
= 986 513
+ 51 984
+ 51 985
+ 988 989
= 990 519
imp 987 991
imp 795 992
+ 508 529
+ 511 755
+ 994 995
= 996 8
+ 51 994
+ 51 995
+ 998 999
= 1000 807
imp 997 1001
imp 795 1002
all 1003
+ 525 546
+ 528 766
+ 1005 1006
= 1007 8
+ 51 1005
+ 51 1006
+ 1009 1010
= 1011 213
imp 1008 1012
imp 812 1013
all 1014
all 1015
* 54 202
+ 1017 1
+ 542 1018
+ 1019 96
= 1020 8
+ 51 1019
+ 1022 564
= 1023 213
imp 1021 1024
imp 812 1025
all 1026
all 1027
all 1028
spec 836 977 837
spec 1029 979 1030
spec 1016 1 1031
spec 1004 501 1032
spec 993 0 1033
mp 795 1034 843
+ 500 739
= 1036 500
+ 512 745
= 1038 512
+ 51 512
+ 55 745
+ 1040 1041
= 1042 608
imp 1039 1043
imp 604 1044
+ 529 755
= 1046 8
+ 51 529
+ 55 755
+ 1048 1049
= 1050 536
imp 1047 1051
imp 604 1052
all 1053
+ 546 766
= 1055 8
+ 51 546
+ 55 766
+ 1057 1058
= 1059 213
imp 1056 1060
imp 623 1061
all 1062
all 1063
+ 1018 96
= 1065 8
+ 51 1018
+ 1067 637
= 1068 213
imp 1066 1069
imp 623 1070
all 1071
all 1072
all 1073
spec 653 500 666
spec 1074 739 1075
spec 1064 54 1076
spec 1054 500 1077
spec 1045 8 1078
mp 604 1079 672
+ 675 845
= 1081 675
imp 795 1082
imp 507 1083
= 794 8
= 1081 536
imp 1085 1086
imp 507 1087
all 1088
= 1081 213
imp 1085 1090
imp 541 1091
all 1092
all 1093
+ 1 96
= 1095 8
+ 675 564
= 1097 213
imp 1096 1098
imp 541 1099
all 1100
all 1101
all 1102
spec 580 1 593
spec 1103 1 1104
spec 1094 54 1105
spec 1089 1 1106
spec 1084 20 1107
mp 507 1108 599
mp 795 1109 843
mp 1037 1080 1110
mp 983 1035 1111
= 8 980
= 20 978
+ 496 984
= 96 1115
+ 1115 0
= 184 1117
imp 183 1118
imp 1116 1119
= 111 8
= 96 0
= 206 11
imp 1122 1123
imp 1121 1124
all 1125
= 203 8
+ 203 20
= 1128 11
imp 183 1129
imp 1127 1130
all 1131
all 1132
spec 190 20 413
spec 1133 8 1134
spec 1126 978 1135
spec 1120 980 1136
= 0 1115
= 1115 0
+ 1 20
spec 6 20 413
+ 1 977
+ 1 984
= 1143 5
= 984 0
+ 1 500
+ 1 512
= 1147 5
= 512 0
+ 20 1
add0 20
law 1151
= 512 2
spec 56 20 413
refl 500
law 1155
subst 1153 490 20 1154 1156
subst 1149 1150 20 1152 1157
refl 1146
law 1159
subst 1148 500 20 1158 1160
+ 0 512
= 984 1162
refl 977
law 1164
subst 1163 496 1 954 1165
subst 1145 1146 1140 1161 1166
subst 1145 1140 20 1141 1167
refl 1142
law 1169
subst 1144 977 20 1168 1170
+ 0 984
= 1115 1172
spec 52 0 413
refl 978
law 1175
subst 1173 51 1 1174 1176
subst 1139 1142 1140 1171 1177
subst 1139 1140 20 1141 1178
subst 1138 978 20 1179 1176
mp 1114 1137 1180
+ 496 985
= 0 1182
= 1182 0
+ 1 8
spec 6 8 413
+ 1 979
+ 1 985
= 1188 5
= 985 0
+ 8 1
add0 8
law 1192
+ 8 739
+ 20 745
= 1195 28
refl 1194
law 1197
subst 1196 739 1 948 1198
= 985 952
spec 56 8 413
refl 979
law 1202
subst 1200 489 8 1201 1203
subst 1190 1194 1191 1199 1204
subst 1190 1191 8 1193 1205
refl 1187
law 1207
subst 1189 979 8 1206 1208
+ 0 985
= 1182 1210
refl 980
law 1212
subst 1211 51 1 1174 1213
subst 1184 1187 1185 1209 1214
subst 1184 1185 8 1186 1215
subst 1183 980 8 1216 1213
mp 1113 1181 1217
subst 713 981 502 1112 1218
mp 709 976 1219
subst 495 503 493 708 1220
refl 479
law 1222
subst 494 479 493 1221 1223
+ 496 491
+ 55 1225
+ 1226 980
+ 1225 979
= 1228 492
+ 195 515
+ 1230 985
= 1231 516
+ 55 1230
+ 1233 989
= 1234 521
imp 1232 1235
imp 507 1236
+ 528 54
+ 508 1238
+ 1239 995
= 1240 8
+ 55 1239
+ 1242 999
= 1243 536
imp 1241 1244
imp 507 1245
all 1246
+ 545 54
+ 525 1248
+ 1249 1006
= 1250 8
+ 55 1249
+ 1252 1010
= 1253 213
imp 1251 1254
imp 541 1255
all 1256
all 1257
+ 1017 54
+ 542 1259
+ 1260 96
= 1261 8
+ 55 1260
+ 1263 564
= 1264 213
imp 1262 1265
imp 541 1266
all 1267
all 1268
all 1269
spec 580 1225 593
spec 1270 979 1271
spec 1258 54 1272
spec 1247 492 1273
spec 1237 0 1274
mp 507 1275 599
+ 491 739
= 1277 491
+ 515 745
= 1279 515
+ 51 515
+ 1281 1041
= 1282 610
imp 1280 1283
imp 604 1284
+ 1238 755
= 1286 8
+ 51 1238
+ 1288 1049
= 1289 536
imp 1287 1290
imp 604 1291
all 1292
+ 1248 766
= 1294 8
+ 51 1248
+ 1296 1058
= 1297 213
imp 1295 1298
imp 623 1299
all 1300
all 1301
+ 1259 96
= 1303 8
+ 51 1259
+ 1305 637
= 1306 213
imp 1304 1307
imp 623 1308
all 1309
all 1310
all 1311
spec 653 491 666
spec 1312 739 1313
spec 1302 54 1314
spec 1293 491 1315
spec 1285 8 1316
mp 604 1317 672
+ 677 845
= 1319 677
imp 507 1320
imp 507 1321
= 1319 536
imp 681 1323
imp 507 1324
all 1325
= 1319 213
imp 681 1327
imp 541 1328
all 1329
all 1330
+ 677 564
= 1332 213
imp 692 1333
imp 541 1334
all 1335
all 1336
all 1337
spec 580 54 593
spec 1338 1 1339
spec 1331 54 1340
spec 1326 54 1341
spec 1322 20 1342
mp 507 1343 599
mp 507 1344 599
mp 1278 1318 1345
mp 1229 1276 1346
= 480 1226
+ 489 1230
= 324 1349
+ 1349 0
= 487 1351
imp 183 1352
imp 1350 1353
= 447 8
+ 447 96
= 1356 11
imp 1122 1357
imp 1355 1358
all 1359
= 466 8
+ 466 20
= 1362 11
imp 183 1363
imp 1361 1364
all 1365
all 1366
spec 190 480 413
spec 1367 8 1368
spec 1360 1226 1369
spec 1354 980 1370
= 324 0
+ 54 28
+ 54 119
= 1374 0
+ 55 977
+ 738 1376
+ 498 977
= 1378 1225
+ 510 984
= 1380 1230
+ 55 984
+ 749 1382
= 1383 1233
imp 1381 1384
imp 604 1385
+ 527 994
= 1387 8
+ 55 994
+ 759 1389
= 1390 536
imp 1388 1391
imp 604 1392
all 1393
+ 544 1005
= 1395 8
+ 55 1005
+ 770 1397
= 1398 213
imp 1396 1399
imp 623 1400
all 1401
all 1402
spec 785 977 786
spec 1403 54 1404
spec 1394 1225 1405
spec 1386 0 1406
mp 604 1407 672
+ 607 1040
= 1409 1281
imp 606 1410
imp 795 1411
+ 616 1048
= 1413 807
imp 615 1414
imp 795 1415
all 1416
+ 626 1057
= 1418 213
imp 625 1419
imp 812 1420
all 1421
all 1422
spec 828 500 838
spec 1423 1 1424
spec 1417 491 1425
spec 1412 8 1426
mp 795 1427 843
mp 602 1428 706
mp 1379 1408 1429
= 28 1376
= 119 0
= 1374 879
imp 1432 1433
imp 878 1434
= 117 0
+ 54 117
= 1437 11
imp 1436 1438
imp 883 1439
all 1440
spec 889 28 890
spec 1441 738 1442
spec 1435 1376 1443
mp 876 1444 926
+ 978 741
+ 977 740
= 1447 977
+ 984 746
= 1449 984
+ 988 750
= 1451 1382
imp 1450 1452
imp 604 1453
+ 994 756
= 1455 8
+ 998 760
= 1457 536
imp 1456 1458
imp 604 1459
all 1460
+ 1005 767
= 1462 8
+ 1009 771
= 1464 213
imp 1463 1465
imp 623 1466
all 1467
all 1468
+ 1022 637
= 1470 213
imp 1021 1471
imp 623 1472
all 1473
all 1474
all 1475
spec 653 977 666
spec 1476 740 1477
spec 1469 54 1478
spec 1461 977 1479
spec 1454 0 1480
mp 604 1481 672
+ 1040 798
= 1483 1040
imp 1039 1484
imp 795 1485
+ 1048 805
= 1487 807
imp 1047 1488
imp 795 1489
all 1490
+ 1057 815
= 1492 213
imp 1056 1493
imp 812 1494
all 1495
all 1496
+ 1067 564
= 1498 213
imp 1066 1499
imp 812 1500
all 1501
all 1502
all 1503
spec 836 500 837
spec 1504 739 1505
spec 1497 1 1506
spec 1491 500 1507
spec 1486 8 1508
mp 795 1509 843
mp 1037 1510 1110
mp 1448 1482 1511
= 119 1117
imp 88 1513
imp 1116 1514
= 117 11
imp 183 1516
imp 1121 1517
all 1518
spec 1133 0 1134
spec 1519 978 1520
spec 1515 741 1521
mp 1114 1522 1180
mp 875 1523 971
subst 1432 1446 1376 1512 1524
mp 1431 1445 1525
subst 1375 1377 1226 1430 1526
spec 193 28 413
subst 1372 1373 1226 1527 1528
mp 1348 1371 1529
mp 1113 1530 1217
subst 488 1227 493 1347 1531
subst 488 493 479 1224 1532
mp 485 486 1533
intro 1534
mp 446 483 1535
= 131 111
imp 1537 83
all 1538
imp 1539 83
+ 111 8
= 454 1541
imp 1542 83
all 1543
imp 1544 83
imp 423 1545
imp 1540 1546
+ 288 0
= 1548 203
imp 1549 83
all 1550
imp 1551 83
+ 725 0
+ 203 8
= 1553 1554
imp 1555 83
all 1556
imp 1557 83
imp 92 1558
imp 1552 1559
all 1560
= 276 96
imp 1562 83
all 1563
imp 1564 83
+ 275 20
+ 1566 0
= 1567 119
imp 1568 83
all 1569
imp 1570 83
imp 92 1571
imp 1565 1572
all 1573
all 1574
spec 128 147 413
spec 1575 20 1576
spec 1561 21 1577
spec 1547 0 1578
mp 310 1579 413
mp 417 1580 413
mp 442 1536 1581
mp 435 436 1582
intro 1583
mp 418 431 1584
intro 1585
gen 1586
gen 1587
gen 1588
mp 318 413 1589
s 21
+ 1591 0
= 1592 20
imp 1593 83
all 1594
imp 1595 83
imp 1596 83
s 184
+ 1598 0
= 1599 8
imp 1600 83
all 1601
imp 1602 83
imp 1603 83
= 11 184
imp 1605 83
all 1606
imp 1607 83
imp 1604 1608
spec 226 11 413
spec 1609 8 1610
= 131 20
imp 1612 83
all 1613
imp 1614 83
spec 143 8 413
= 131 1591
imp 1617 83
all 1618
imp 1619 83
= 1548 1598
imp 1621 83
all 1622
imp 1623 83
= 1548 8
imp 1625 83
all 1626
imp 1627 83
imp 1603 1628
imp 1624 1629
= 276 20
imp 1631 83
all 1632
imp 1633 83
= 276 8
imp 1635 83
all 1636
imp 1637 83
imp 92 1638
imp 1634 1639
all 1640
spec 109 9 413
spec 1641 12 1642
spec 1630 8 1643
spec 1618 0 413
= 273 0
+ 489 54
+ 55 1647
= 0 1591
= 1591 0
+ 54 11
+ 54 21
= 1652 0
+ 496 54
+ 51 1654
+ 489 1
+ 55 1656
+ 1655 1657
+ 1654 1656
= 1659 1647
+ 51 497
+ 55 500
+ 1661 1662
+ 55 491
= 1663 1664
imp 602 1665
imp 604 1666
= 605 8
= 609 536
imp 1668 1669
imp 604 1670
all 1671
= 618 213
imp 615 1673
imp 623 1674
all 1675
all 1676
+ 543 96
= 1678 8
+ 626 637
= 1680 213
imp 1679 1681
imp 623 1682
all 1683
all 1684
all 1685
spec 653 1654 666
spec 1686 1656 1687
spec 1677 54 1688
spec 1672 1647 1689
spec 1667 0 1690
mp 604 1691 672
spec 680 8 703
mp 604 1693 672
mp 507 1694 599
mp 1660 1692 1695
= 11 1657
= 54 1655
= 21 0
+ 498 0
= 1652 1700
imp 1699 1701
imp 894 1702
+ 54 184
= 1704 11
imp 713 1705
imp 883 1706
all 1707
spec 889 11 890
spec 1708 1655 1709
spec 1703 1657 1710
= 54 1654
spec 898 1654 900
spec 904 54 910
mp 912 1714 923
mp 1712 1713 1715
mp 1698 1711 1716
+ 51 1656
+ 496 1
+ 55 1719
+ 1718 1720
+ 1656 1719
= 1722 1656
+ 51 500
+ 55 739
+ 1724 1725
= 1726 1662
imp 1037 1727
imp 604 1728
= 1038 8
= 1042 536
imp 1730 1731
imp 604 1732
all 1733
= 1050 213
imp 1047 1735
imp 623 1736
all 1737
all 1738
+ 546 96
= 1740 8
+ 1057 637
= 1742 213
imp 1741 1743
imp 623 1744
all 1745
all 1746
all 1747
spec 653 1656 666
spec 1748 1719 1749
spec 1739 54 1750
spec 1734 1656 1751
spec 1729 0 1752
mp 604 1753 672
spec 1084 8 1107
mp 507 1755 599
mp 795 1756 843
mp 1723 1754 1757
= 0 1720
= 8 1718
= 20 977
+ 977 0
= 21 1762
imp 88 1763
imp 1761 1764
all 1519
spec 190 8 413
spec 1766 0 1767
spec 188 1718 1768
spec 1765 1720 1769
= 0 977
= 977 0
+ 1 1656
= 1146 5
= 500 0
= 500 2
refl 1656
law 1777
subst 1776 489 8 1201 1778
subst 1775 1191 8 1193 1779
refl 1773
law 1781
subst 1774 1656 8 1780 1782
+ 0 500
= 977 1784
refl 1718
law 1786
subst 1785 51 1 1174 1787
subst 1772 1773 1185 1783 1788
subst 1772 1185 8 1186 1789
subst 1771 1718 8 1790 1787
mp 1760 1770 1791
= 0 979
= 979 0
+ 0 1719
= 1194 11
= 739 0
= 739 2
refl 1719
law 1799
subst 1798 496 1 954 1800
subst 1797 794 1 938 1801
refl 1795
law 1803
subst 1796 1719 1 1802 1804
+ 0 739
= 979 1806
refl 1720
law 1808
subst 1807 55 0 965 1809
subst 1794 1795 2 1805 1810
subst 1794 2 0 932 1811
subst 1793 1720 0 1812 1809
mp 1759 1792 1813
subst 1699 1721 1657 1758 1814
mp 1697 1717 1815
subst 1653 1658 1648 1696 1816
spec 193 11 413
subst 1650 1651 1648 1817 1818
refl 12
law 1820
subst 1649 12 1648 1819 1821
+ 51 1647
+ 1823 1720
+ 1647 1719
= 1825 1647
+ 51 491
+ 1827 1725
= 1828 1664
imp 1278 1829
imp 604 1830
= 1279 8
= 1282 536
imp 1832 1833
imp 604 1834
all 1835
= 1289 213
imp 1287 1837
imp 623 1838
all 1839
all 1840
+ 1248 96
= 1842 8
+ 1296 637
= 1844 213
imp 1843 1845
imp 623 1846
all 1847
all 1848
all 1849
spec 653 1647 666
spec 1850 1719 1851
spec 1841 54 1852
spec 1836 1647 1853
spec 1831 0 1854
mp 604 1855 672
spec 1322 8 1342
mp 507 1857 599
mp 507 1858 599
mp 1826 1856 1859
= 9 1823
= 130 1225
+ 1225 0
= 273 1863
imp 88 1864
imp 1862 1865
= 275 8
= 1566 11
imp 183 1868
imp 1867 1869
all 1870
all 1871
spec 190 9 413
spec 1872 0 1873
spec 729 1823 1874
spec 1866 1720 1875
= 130 0
= 884 0
+ 1655 1718
+ 1661 1724
= 1880 1827
imp 602 1881
imp 795 1882
= 1409 807
imp 1668 1884
imp 795 1885
all 1886
= 1413 213
imp 615 1888
imp 812 1889
all 1890
all 1891
+ 626 564
= 1893 213
imp 1679 1894
imp 812 1895
all 1896
all 1897
all 1898
spec 836 1654 837
spec 1899 1656 1900
spec 1892 1 1901
spec 1887 1647 1902
spec 1883 0 1903
mp 795 1904 843
mp 1660 1905 1695
= 884 1700
imp 183 1907
imp 894 1908
= 691 11
imp 1122 1910
imp 883 1911
all 1912
spec 889 8 890
spec 1913 1655 1914
spec 1909 1718 1915
mp 1698 1916 1716
mp 1760 1917 1791
subst 1878 1879 1823 1906 1918
spec 193 8 413
subst 1877 736 1823 1919 1920
mp 1861 1876 1921
mp 1759 1922 1813
subst 1646 1824 1648 1860 1923
subst 1646 1648 12 1822 1924
mp 13 1645 1925
intro 1926
mp 1620 1644 1927
mp 1596 1928 413
mp 1615 1616 1929
intro 1930
mp 1597 1611 1931
gen 1932
gen 1933
mp 323 413 1934
= 234 119
imp 1936 83
all 1937
imp 1938 83
imp 1939 83
spec 429 28 430
+ 20 119
s 1942
+ 1943 0
= 1944 1942
imp 1945 83
all 1946
imp 1947 83
spec 143 34 413
= 438 1942
imp 1950 83
all 1951
imp 1952 83
= 1944 437
imp 1954 83
all 1955
imp 1956 83
+ 96 117
s 1958
+ 1959 0
= 1960 449
imp 1961 83
all 1962
imp 1963 83
= 1960 8
imp 1965 83
all 1966
imp 1967 83
imp 458 1968
imp 1964 1969
+ 111 465
s 1971
+ 1972 0
= 1973 20
imp 1974 83
all 1975
imp 1976 83
= 1973 8
imp 1978 83
all 1979
imp 1980 83
imp 92 1981
imp 1977 1982
all 1983
s 34
spec 109 1985 413
spec 1984 479 1986
spec 1970 34 1987
+ 1985 1
= 1989 479
spec 1955 1 413
+ 1943 1
= 1992 0
+ 51 740
+ 493 1994
+ 492 740
= 1996 492
+ 516 746
= 1998 516
+ 51 746
+ 521 2000
= 2001 521
imp 1999 2002
imp 507 2003
+ 511 1238
+ 2005 756
= 2006 8
+ 55 2005
+ 51 756
+ 2008 2009
= 2010 536
imp 2007 2011
imp 507 2012
all 2013
+ 528 1248
+ 2015 767
= 2016 8
+ 55 2015
+ 51 767
+ 2018 2019
= 2020 213
imp 2017 2021
imp 541 2022
all 2023
all 2024
+ 545 1259
+ 2026 96
= 2027 8
+ 55 2026
+ 2029 564
= 2030 213
imp 2028 2031
imp 541 2032
all 2033
all 2034
all 2035
spec 580 492 593
spec 2036 740 2037
spec 2025 54 2038
spec 2014 492 2039
spec 2004 0 2040
mp 507 2041 599
+ 610 798
= 2043 610
imp 1280 2044
imp 507 2045
+ 55 1238
+ 2047 805
= 2048 536
imp 1287 2049
imp 507 2050
all 2051
+ 55 1248
+ 2053 815
= 2054 213
imp 1295 2055
imp 541 2056
all 2057
all 2058
+ 55 1259
+ 2060 564
= 2061 213
imp 1304 2062
imp 541 2063
all 2064
all 2065
all 2066
spec 580 491 593
spec 2067 739 2068
spec 2059 54 2069
spec 2052 491 2070
spec 2046 8 2071
mp 507 2072 599
mp 1278 2073 1345
mp 1997 2042 2074
= 1 1994
= 1985 493
+ 489 516
= 1943 2078
= 1 0
+ 2078 0
= 1992 2081
imp 2080 2082
imp 2079 2083
= 1959 8
+ 1959 1
= 2086 11
imp 2080 2087
imp 2085 2088
all 2089
= 1972 8
+ 1972 20
= 2092 11
imp 183 2093
imp 2091 2094
all 2095
all 2096
spec 190 1985 413
spec 2097 1 2098
spec 2090 493 2099
spec 2084 1994 2100
= 1943 0
+ 54 34
+ 54 1942
= 2104 0
+ 55 501
+ 738 2106
+ 55 513
+ 749 2108
= 2109 521
imp 517 2110
imp 604 2111
+ 55 530
+ 759 2113
= 2114 536
imp 532 2115
imp 604 2116
all 2117
+ 55 547
+ 770 2119
= 2120 213
imp 549 2121
imp 623 2122
all 2123
all 2124
spec 785 501 786
spec 2125 54 2126
spec 2118 492 2127
spec 2112 0 2128
mp 604 2129 672
mp 505 2130 707
= 34 2106
= 1942 0
= 2104 879
imp 2133 2134
imp 878 2135
= 1958 0
+ 54 1958
= 2138 11
imp 2137 2139
imp 883 2140
all 2141
spec 889 34 890
spec 2142 738 2143
spec 2136 2106 2144
mp 876 2145 926
+ 980 1376
+ 979 977
= 2148 501
+ 985 984
= 2150 513
+ 989 1382
= 2152 2108
imp 2151 2153
imp 604 2154
+ 995 994
= 2156 8
+ 999 1389
= 2158 536
imp 2157 2159
imp 604 2160
all 2161
+ 1006 1005
= 2163 8
+ 1010 1397
= 2165 213
imp 2164 2166
imp 623 2167
all 2168
all 2169
+ 558 1
+ 545 2171
+ 2172 96
= 2173 8
+ 51 2172
+ 2175 637
= 2176 213
imp 2174 2177
imp 623 2178
all 2179
all 2180
all 2181
spec 653 979 666
spec 2182 977 2183
spec 2170 54 2184
spec 2162 501 2185
spec 2155 0 2186
mp 604 2187 672
+ 739 500
= 2189 500
+ 745 512
= 2191 512
+ 1041 1040
= 2193 608
imp 2192 2194
imp 507 2195
+ 755 529
= 2197 8
+ 1049 1048
= 2199 536
imp 2198 2200
imp 507 2201
all 2202
+ 766 546
= 2204 8
+ 1058 1057
= 2206 213
imp 2205 2207
imp 541 2208
all 2209
all 2210
+ 2171 96
= 2212 8
+ 55 2171
+ 2214 564
= 2215 213
imp 2213 2216
imp 541 2217
all 2218
all 2219
all 2220
spec 580 739 593
spec 2221 500 2222
spec 2211 54 2223
spec 2203 500 2224
spec 2196 8 2225
mp 507 2226 599
+ 845 675
= 2228 675
imp 795 2229
imp 604 2230
= 2228 536
imp 1085 2232
imp 604 2233
all 2234
= 2228 213
imp 1085 2236
imp 623 2237
all 2238
all 2239
+ 845 637
= 2241 213
imp 1096 2242
imp 623 2243
all 2244
all 2245
all 2246
spec 653 1 666
spec 2247 1 2248
spec 2240 54 2249
spec 2235 1 2250
spec 2231 20 2251
mp 604 2252 672
mp 795 2253 843
mp 2190 2227 2254
mp 2149 2188 2255
= 20 1182
+ 1182 0
= 1942 2258
imp 1432 2259
imp 2257 2260
= 1958 11
imp 1436 2262
imp 182 2263
all 2264
spec 1766 28 1767
spec 2265 980 2266
spec 2261 1376 2267
mp 1113 2268 1217
mp 1431 2269 1525
subst 2133 2147 2106 2256 2270
mp 2132 2146 2271
subst 2105 2107 493 2131 2272
spec 193 34 413
subst 2102 2103 493 2273 2274
mp 2077 2101 2275
= 1 740
= 1 896
imp 2080 2278
spec 199 1 899
spec 2279 740 2280
= 1 739
= 1 196
imp 2080 2283
spec 908 1 909
spec 2284 739 2285
= 1 1
= 1 905
imp 2080 2288
spec 918 1 919
spec 2289 1 2290
refl 1
law 2292
mp 2287 2291 2293
mp 2282 2286 2294
mp 2277 2281 2295
mp 2076 2276 2296
subst 1993 1995 493 2075 2297
subst 1993 493 479 1224 2298
mp 1990 1991 2299
intro 2300
mp 1957 1988 2301
imp 342 83
all 2303
imp 2304 83
= 454 119
imp 2306 83
all 2307
imp 2308 83
imp 423 2309
imp 2305 2310
= 1548 111
imp 2312 83
all 2313
imp 2314 83
= 1553 1541
imp 2316 83
all 2317
imp 2318 83
imp 92 2319
imp 2315 2320
all 2321
spec 1575 8 1576
spec 2322 21 2323
spec 2311 28 2324
mp 178 2325 413
mp 1939 2326 413
mp 1953 2302 2327
mp 1948 1949 2328
intro 2329
mp 1940 1941 2330
intro 2331
gen 2332
gen 2333
gen 2334
mp 333 413 2335
mp 247 413 413
mp 227 413 413
+ 8 20
s 2339
+ 2340 0
= 2341 2339
imp 2342 83
all 2343
imp 2344 83
spec 143 16 413
+ 20 9
+ 2347 0
= 2348 2339
imp 2349 83
all 2350
imp 2351 83
= 2341 2347
imp 2353 83
all 2354
imp 2355 83
+ 20 96
s 2357
+ 2358 0
+ 96 130
= 2359 2360
imp 2361 83
all 2362
imp 2363 83
+ 2360 0
= 2365 8
imp 2366 83
all 2367
imp 2368 83
= 2359 8
imp 2370 83
all 2371
imp 2372 83
imp 2369 2373
imp 2364 2374
+ 96 111
s 2376
+ 2377 0
= 2378 20
imp 2379 83
all 2380
imp 2381 83
= 2378 8
imp 2383 83
all 2384
imp 2385 83
imp 92 2386
imp 2382 2387
all 2388
+ 8 147
s 16
spec 109 2391 413
spec 2389 2390 2392
spec 2375 16 2393
+ 2391 1
= 2395 2390
spec 2354 1 413
+ 2340 1
= 2398 0
= 0 2347
= 2347 0
+ 55 1654
+ 1718 2402
+ 1656 1654
= 2404 1647
+ 500 497
= 2406 491
+ 55 497
+ 1724 2408
= 2409 1664
imp 2407 2410
imp 604 2411
+ 512 509
= 2413 8
+ 55 509
+ 1040 2415
= 2416 536
imp 2414 2417
imp 604 2418
all 2419
+ 529 526
= 2421 8
+ 55 526
+ 1048 2423
= 2424 213
imp 2422 2425
imp 623 2426
all 2427
all 2428
spec 1748 1654 1749
spec 2429 54 2430
spec 2420 1647 2431
spec 2412 0 2432
mp 604 2433 672
+ 675 674
= 2435 677
imp 604 2436
imp 507 2437
= 603 8
= 2435 536
imp 2439 2440
imp 507 2441
all 2442
= 2435 213
imp 2439 2444
imp 541 2445
all 2446
all 2447
spec 1103 54 1104
spec 2448 54 2449
spec 2443 54 2450
spec 2438 8 2451
mp 507 2452 599
mp 604 2453 672
mp 2405 2434 2454
= 147 2402
= 2347 1762
imp 735 2457
imp 1761 2458
= 2360 11
imp 1877 2460
imp 182 2461
all 2462
spec 1766 147 1767
spec 2463 1718 2464
spec 2459 2402 2465
mp 1760 2466 1791
+ 1655 1720
+ 1654 1719
= 2469 1654
+ 1661 1725
= 2471 2408
imp 793 2472
imp 604 2473
= 796 8
+ 607 1041
= 2476 536
imp 2475 2477
imp 604 2478
all 2479
+ 616 1049
= 2481 213
imp 804 2482
imp 623 2483
all 2484
all 2485
spec 1686 1719 1687
spec 2486 54 2487
spec 2480 1654 2488
spec 2474 0 2489
mp 604 2490 672
spec 849 8 869
mp 795 2492 843
mp 507 2493 599
mp 2470 2491 2494
= 736 1700
imp 88 2496
imp 894 2497
spec 888 1655 891
spec 2498 1720 2499
mp 1698 2500 1716
mp 1759 2501 1813
subst 737 2468 2402 2495 2502
subst 735 192 2402 2503 974
mp 2456 2467 2504
subst 2401 2403 1648 2455 2505
refl 2390
law 2507
subst 2400 2390 1648 2506 2508
+ 51 1719
+ 1648 2510
+ 51 739
+ 1664 2512
= 2513 1664
imp 1278 2514
imp 507 2515
= 2043 536
imp 1832 2517
imp 507 2518
all 2519
= 2048 213
imp 1287 2521
imp 541 2522
all 2523
all 2524
+ 2053 564
= 2526 213
imp 1843 2527
imp 541 2528
all 2529
all 2530
all 2531
spec 580 1647 593
spec 2532 1719 2533
spec 2525 54 2534
spec 2520 1647 2535
spec 2516 0 2536
mp 507 2537 599
mp 1826 2538 1859
= 1 2510
= 2391 1648
= 2340 492
+ 492 0
= 2398 2543
imp 2080 2544
imp 2542 2545
= 2358 8
+ 2358 1
= 2548 11
imp 2080 2549
imp 2547 2550
all 2551
= 2377 8
+ 2377 20
= 2554 11
imp 183 2555
imp 2553 2556
all 2557
all 2558
spec 190 2391 413
spec 2559 1 2560
spec 2552 1648 2561
spec 2546 2510 2562
= 2340 0
+ 54 16
+ 54 2339
= 2566 0
= 16 1657
= 2339 0
= 2566 1700
imp 2569 2570
imp 894 2571
= 2357 0
+ 54 2357
= 2574 11
imp 2573 2575
imp 883 2576
all 2577
spec 889 16 890
spec 2578 1655 2579
spec 2572 1657 2580
mp 1698 2581 1716
+ 1720 1718
+ 1719 1656
= 2584 1656
+ 1725 1724
= 2586 1662
imp 2190 2587
imp 507 2588
= 2191 8
= 2193 536
imp 2590 2591
imp 507 2592
all 2593
= 2199 213
imp 2198 2595
imp 541 2596
all 2597
all 2598
+ 766 96
= 2600 8
+ 1058 564
= 2602 213
imp 2601 2603
imp 541 2604
all 2605
all 2606
all 2607
spec 580 1719 593
spec 2608 1656 2609
spec 2599 54 2610
spec 2594 1656 2611
spec 2589 0 2612
mp 507 2613 599
spec 2231 8 2251
mp 604 2615 672
mp 795 2616 843
mp 2585 2614 2617
= 8 979
+ 979 0
= 2339 2620
imp 183 2621
imp 2619 2622
= 2357 11
imp 1122 2624
imp 40 2625
all 2626
spec 190 0 413
spec 189 8 2628
spec 2627 1720 2629
spec 2623 1718 2630
mp 1759 2631 1813
mp 1760 2632 1791
subst 2569 2583 1657 2618 2633
mp 2568 2582 2634
subst 2567 1658 1648 1696 2635
spec 193 16 413
subst 2564 2565 1648 2636 2637
mp 2541 2563 2638
= 1 1719
spec 2279 1719 2280
spec 2284 1 2285
mp 2287 2642 2293
mp 2640 2641 2643
mp 2540 2639 2644
subst 2399 2511 1648 2539 2645
subst 2399 1648 2390 2509 2646
mp 2396 2397 2647
intro 2648
mp 2356 2394 2649
= 2365 21
imp 2651 83
all 2652
imp 2653 83
imp 166 2654
imp 101 2655
= 283 96
imp 2657 83
all 2658
imp 2659 83
+ 1128 0
= 2661 119
imp 2662 83
all 2663
imp 2664 83
imp 92 2665
imp 2660 2666
all 2667
all 2668
spec 128 8 413
spec 2669 0 2670
spec 126 147 2671
spec 2656 8 2672
mp 92 2673 413
mp 178 2674 413
mp 2352 2650 2675
mp 2345 2346 2676
intro 2677
intro 2678
gen 2679
gen 2680
mp 337 413 2681
+ 273 0
= 2683 2339
imp 2684 83
all 2685
imp 2686 83
= 2341 273
imp 2688 83
all 2689
imp 2690 83
= 2359 725
imp 2692 83
all 2693
imp 2694 83
= 1553 8
imp 2696 83
all 2697
imp 2698 83
imp 2699 2373
imp 2695 2700
spec 2389 10 2392
spec 2701 16 2702
= 2395 10
spec 2689 1 413
= 0 273
refl 10
law 2707
subst 2706 10 1648 1924 2708
subst 2399 1648 10 2709 2646
mp 2704 2705 2710
intro 2711
mp 2691 2703 2712
= 1548 20
imp 2714 83
all 2715
imp 2716 83
= 1553 21
imp 2718 83
all 2719
imp 2720 83
imp 92 2721
imp 2717 2722
+ 253 0
= 2724 96
imp 2725 83
all 2726
imp 2727 83
+ 253 20
+ 2729 0
= 2730 119
imp 2731 83
all 2732
imp 2733 83
imp 92 2734
imp 2728 2735
all 2736
all 2737
spec 128 9 413
spec 2738 0 2739
spec 1574 0 2740
spec 2723 8 2741
mp 166 2742 413
spec 94 0 413
spec 93 8 2744
= 0 20
refl 8
law 2747
subst 2746 8 0 413 2748
mp 243 2745 2749
mp 158 2743 2750
mp 2687 2713 2751
mp 2345 2346 2752
intro 2753
intro 2754
gen 2755
gen 2756
mp 340 413 2757
+ 1554 0
= 2759 20
imp 2760 83
all 2761
imp 2762 83
= 28 1554
imp 2764 83
all 2765
imp 2766 83
= 11 96
imp 2768 83
all 2769
imp 2770 83
imp 2771 183
imp 105 2772
spec 173 8 413
spec 2773 112 2774
s 1554
+ 2776 0
= 2777 20
imp 2778 83
all 2779
imp 2780 83
imp 2781 83
+ 202 20
s 2783
+ 2784 0
= 2785 8
imp 2786 83
all 2787
imp 2788 83
imp 2789 83
= 11 2783
imp 2791 83
all 2792
imp 2793 83
imp 2790 2794
spec 226 112 413
spec 2795 8 2796
+ 353 352
+ 2798 20
s 2799
+ 2800 0
= 2801 2799
imp 2802 83
all 2803
imp 2804 83
+ 206 131
+ 2806 8
spec 143 2807 413
+ 725 111
+ 2809 2776
+ 2810 0
= 2811 2799
imp 2812 83
all 2813
imp 2814 83
= 2801 2810
imp 2816 83
all 2817
imp 2818 83
+ 204 1566
+ 2820 96
s 2821
+ 2822 0
+ 275 96
+ 2824 203
+ 2825 2784
= 2823 2826
imp 2827 83
all 2828
imp 2829 83
+ 2826 0
= 2831 8
imp 2832 83
all 2833
imp 2834 83
= 2823 8
imp 2836 83
all 2837
imp 2838 83
imp 2835 2839
imp 2830 2840
+ 250 202
+ 2842 254
+ 2843 111
s 2844
+ 2845 0
= 2846 20
imp 2847 83
all 2848
imp 2849 83
= 2846 8
imp 2851 83
all 2852
imp 2853 83
imp 92 2854
imp 2850 2855
all 2856
+ 273 96
s 112
+ 2858 2859
s 2807
spec 109 2861 413
spec 2857 2860 2862
spec 2841 2807 2863
+ 2861 1
= 2865 2860
spec 2817 1 413
+ 2800 1
= 2868 0
s 54
+ 528 2870
+ 511 2871
+ 490 2872
+ 489 2873
+ 55 2874
= 0 2810
= 2810 0
+ 511 526
+ 490 2878
+ 489 2879
+ 51 2880
+ 195 1239
+ 496 2882
+ 55 2883
+ 2881 2884
+ 2880 2883
= 2886 2874
+ 528 543
+ 511 2888
+ 490 2889
+ 508 1249
+ 195 2891
+ 2890 2892
+ 545 2870
+ 528 2894
+ 511 2895
+ 490 2896
= 2893 2897
+ 51 2890
+ 55 2892
+ 2899 2900
+ 55 2897
= 2901 2902
imp 2898 2903
imp 604 2904
+ 545 559
+ 528 2906
+ 511 2907
+ 525 1260
+ 508 2909
+ 2908 2910
= 2911 8
+ 51 2908
+ 55 2910
+ 2913 2914
= 2915 536
imp 2912 2916
imp 604 2917
all 2918
* 1 250
+ 2920 54
+ 1017 2921
+ 545 2922
+ 528 2923
* 54 250
+ 2925 54
+ 558 2926
+ 542 2927
+ 525 2928
+ 2924 2929
= 2930 8
+ 51 2924
+ 55 2929
+ 2932 2933
= 2934 213
imp 2931 2935
imp 623 2936
all 2937
all 2938
v n8
* 1 2940
+ 2941 54
+ 2925 2942
+ 1017 2943
+ 545 2944
+ 2945 96
= 2946 8
+ 51 2945
+ 2948 637
= 2949 213
imp 2947 2950
imp 623 2951
all 2952
all 2953
all 2954
spec 653 2880 666
spec 2955 2883 2956
spec 2939 54 2957
spec 2919 2874 2958
spec 2905 0 2959
mp 604 2960 672
+ 2879 2882
= 2962 2873
+ 2889 2891
= 2964 2896
+ 55 2889
+ 51 2891
+ 2966 2967
+ 55 2896
= 2968 2969
imp 2965 2970
imp 507 2971
+ 2907 2909
= 2973 8
+ 55 2907
+ 51 2909
+ 2975 2976
= 2977 536
imp 2974 2978
imp 507 2979
all 2980
+ 2923 2928
= 2982 8
+ 55 2923
+ 51 2928
+ 2984 2985
= 2986 213
imp 2983 2987
imp 541 2988
all 2989
all 2990
+ 2944 96
= 2992 8
+ 55 2944
+ 2994 564
= 2995 213
imp 2993 2996
imp 541 2997
all 2998
all 2999
all 3000
spec 580 2879 593
spec 3001 2882 3002
spec 2991 54 3003
spec 2981 2873 3004
spec 2972 8 3005
mp 507 3006 599
+ 2878 1239
= 3008 2872
+ 2888 1249
= 3010 2895
+ 55 2888
+ 51 1249
+ 3012 3013
+ 55 2895
= 3014 3015
imp 3011 3016
imp 507 3017
+ 2906 1260
= 3019 8
+ 55 2906
+ 51 1260
+ 3021 3022
= 3023 536
imp 3020 3024
imp 507 3025
all 3026
+ 2922 2927
= 3028 8
+ 55 2922
+ 51 2927
+ 3030 3031
= 3032 213
imp 3029 3033
imp 541 3034
all 3035
all 3036
+ 2943 96
= 3038 8
+ 55 2943
+ 3040 564
= 3041 213
imp 3039 3042
imp 541 3043
all 3044
all 3045
all 3046
spec 580 2878 593
spec 3047 1239 3048
spec 3037 54 3049
spec 3027 2872 3050
spec 3018 20 3051
mp 507 3052 599
+ 526 1238
= 3054 2871
+ 543 1248
= 3056 2894
+ 55 543
+ 3058 1296
+ 55 2894
= 3059 3060
imp 3057 3061
imp 507 3062
+ 559 1259
= 3064 8
+ 55 559
+ 3066 1305
= 3067 536
imp 3065 3068
imp 507 3069
all 3070
+ 2921 2926
= 3072 8
+ 55 2921
+ 51 2926
+ 3074 3075
= 3076 213
imp 3073 3077
imp 541 3078
all 3079
all 3080
+ 2942 96
= 3082 8
+ 55 2942
+ 3084 564
= 3085 213
imp 3083 3086
imp 541 3087
all 3088
all 3089
all 3090
spec 580 526 593
spec 3091 1238 3092
spec 3081 54 3093
spec 3071 2871 3094
spec 3063 96 3095
mp 507 3096 599
+ 54 54
= 3098 2870
+ 674 677
+ 55 2870
= 3100 3101
imp 3099 3102
imp 604 3103
= 3098 8
= 3100 536
imp 3105 3106
imp 604 3107
all 3108
= 3100 213
imp 3105 3110
imp 623 3111
all 3112
all 3113
spec 699 54 700
spec 3114 54 3115
spec 3109 2870 3116
spec 3104 111 3117
mp 604 3118 672
= 3098 0
s 506
= 3121 147
refl 3121
law 3123
subst 3122 506 54 599 3124
addS 54 1
law 3126
subst 3120 3121 2870 3125 3127
mp 3099 3119 3128
mp 3055 3097 3129
mp 3009 3053 3130
mp 2963 3007 3131
mp 2887 2961 3132
= 2859 2884
= 2858 2881
+ 496 2890
= 2809 3136
= 2776 0
+ 3136 0
= 2810 3139
imp 3138 3140
imp 3137 3141
= 2825 8
= 2784 0
= 2826 11
imp 3144 3145
imp 3143 3146
all 3147
+ 253 111
+ 3149 202
= 3150 8
+ 3150 20
= 3152 11
imp 183 3153
imp 3151 3154
all 3155
all 3156
spec 190 2858 413
spec 3157 2859 3158
spec 3148 2881 3159
spec 3142 2884 3160
= 2809 0
+ 490 527
+ 489 3163
+ 51 3164
+ 195 995
+ 496 3166
+ 51 3167
+ 3165 3168
+ 3164 3167
= 3170 2880
+ 511 544
+ 490 3172
+ 508 1006
+ 195 3174
+ 3173 3175
= 3176 2890
+ 51 3173
+ 51 3175
+ 3178 3179
= 3180 2899
imp 3177 3181
imp 795 3182
+ 528 560
+ 511 3184
+ 525 2172
+ 508 3186
+ 3185 3187
= 3188 8
+ 51 3185
+ 51 3187
+ 3190 3191
= 3192 807
imp 3189 3193
imp 795 3194
all 3195
+ 558 2921
+ 545 3197
+ 528 3198
+ 2920 1
+ 1017 3200
+ 542 3201
+ 525 3202
+ 3199 3203
= 3204 8
+ 51 3199
+ 51 3203
+ 3206 3207
= 3208 213
imp 3205 3209
imp 812 3210
all 3211
all 3212
+ 2920 2942
+ 1017 3214
+ 545 3215
+ 3216 96
= 3217 8
+ 51 3216
+ 3219 564
= 3220 213
imp 3218 3221
imp 812 3222
all 3223
all 3224
all 3225
spec 836 3164 837
spec 3226 3167 3227
spec 3213 1 3228
spec 3196 2880 3229
spec 3183 0 3230
mp 795 3231 843
+ 3163 3166
= 3233 2879
+ 3172 3174
= 3235 2889
+ 55 3172
+ 51 3174
+ 3237 3238
= 3239 2966
imp 3236 3240
imp 507 3241
+ 3184 3186
= 3243 8
+ 55 3184
+ 51 3186
+ 3245 3246
= 3247 536
imp 3244 3248
imp 507 3249
all 3250
+ 3198 3202
= 3252 8
+ 55 3198
+ 51 3202
+ 3254 3255
= 3256 213
imp 3253 3257
imp 541 3258
all 3259
all 3260
+ 3215 96
= 3262 8
+ 55 3215
+ 3264 564
= 3265 213
imp 3263 3266
imp 541 3267
all 3268
all 3269
all 3270
spec 580 3163 593
spec 3271 3166 3272
spec 3261 54 3273
spec 3251 2879 3274
spec 3242 8 3275
mp 507 3276 599
+ 527 995
= 3278 2878
+ 544 1006
= 3280 2888
+ 550 1010
= 3282 3012
imp 3281 3283
imp 507 3284
+ 560 2172
= 3286 8
+ 563 2175
= 3288 536
imp 3287 3289
imp 507 3290
all 3291
+ 3197 3201
= 3293 8
+ 55 3197
+ 51 3201
+ 3295 3296
= 3297 213
imp 3294 3298
imp 541 3299
all 3300
all 3301
+ 3214 96
= 3303 8
+ 55 3214
+ 3305 564
= 3306 213
imp 3304 3307
imp 541 3308
all 3309
all 3310
all 3311
spec 580 527 593
spec 3312 995 3313
spec 3302 54 3314
spec 3292 2878 3315
spec 3285 20 3316
mp 507 3317 599
= 803 526
= 813 543
+ 626 1058
= 3321 3058
imp 3320 3322
imp 604 3323
+ 559 2171
= 3325 8
+ 636 2214
= 3327 536
imp 3326 3328
imp 604 3329
all 3330
+ 2921 3200
= 3332 8
+ 51 2921
+ 55 3200
+ 3334 3335
= 3336 213
imp 3333 3337
imp 623 3338
all 3339
all 3340
+ 51 2942
+ 3342 637
= 3343 213
imp 3083 3344
imp 623 3345
all 3346
all 3347
all 3348
spec 653 526 666
spec 3349 755 3350
spec 3341 54 3351
spec 3331 526 3352
spec 3324 96 3353
mp 604 3354 672
spec 849 111 869
mp 795 3356 843
mp 507 3357 599
mp 3319 3355 3358
mp 3279 3318 3359
mp 3234 3277 3360
mp 3171 3232 3361
= 96 3168
= 273 3165
+ 496 3173
= 725 3365
= 111 0
+ 3365 0
= 2809 3368
imp 3367 3369
imp 3366 3370
= 2824 8
= 203 0
= 2825 11
imp 3373 3374
imp 3372 3375
all 3376
= 3149 8
+ 3149 20
= 3379 11
imp 183 3380
imp 3378 3381
all 3382
all 3383
spec 190 273 413
spec 3384 96 3385
spec 3377 3165 3386
spec 3371 3168 3387
= 725 0
+ 496 3163
+ 51 3390
+ 195 756
+ 489 3392
+ 51 3393
+ 3391 3394
+ 3390 3393
= 3396 3164
+ 195 3172
+ 508 767
+ 490 3399
+ 3398 3400
= 3401 3173
+ 51 3398
+ 51 3400
+ 3403 3404
= 3405 3178
imp 3402 3406
imp 795 3407
+ 508 3184
+ 542 2171
+ 525 3410
+ 511 3411
+ 3409 3412
= 3413 8
+ 51 3409
+ 51 3412
+ 3415 3416
= 3417 807
imp 3414 3418
imp 795 3419
all 3420
+ 525 3198
+ 558 3200
+ 542 3423
+ 528 3424
+ 3422 3425
= 3426 8
+ 51 3422
+ 51 3425
+ 3428 3429
= 3430 213
imp 3427 3431
imp 812 3432
all 3433
all 3434
+ 542 3215
+ 3436 96
= 3437 8
+ 51 3436
+ 3439 564
= 3440 213
imp 3438 3441
imp 812 3442
all 3443
all 3444
all 3445
spec 836 3390 837
spec 3446 3393 3447
spec 3435 1 3448
spec 3421 3164 3449
spec 3408 0 3450
mp 795 3451 843
+ 3163 3392
= 3453 3163
+ 3172 3399
= 3455 3172
+ 51 3172
+ 55 3399
+ 3457 3458
= 3459 3237
imp 3456 3460
imp 604 3461
+ 3184 3411
= 3463 8
+ 51 3184
+ 55 3411
+ 3465 3466
= 3467 536
imp 3464 3468
imp 604 3469
all 3470
+ 3198 3424
= 3472 8
+ 51 3198
+ 55 3424
+ 3474 3475
= 3476 213
imp 3473 3477
imp 623 3478
all 3479
all 3480
+ 51 3215
+ 3482 637
= 3483 213
imp 3263 3484
imp 623 3485
all 3486
all 3487
all 3488
spec 653 3163 666
spec 3489 3392 3490
spec 3481 54 3491
spec 3471 3163 3492
spec 3462 8 3493
mp 604 3494 672
= 757 527
= 768 544
+ 550 2019
= 3498 550
imp 3497 3499
imp 507 3500
+ 560 3410
= 3502 8
+ 51 3410
+ 563 3504
= 3505 536
imp 3503 3506
imp 507 3507
all 3508
+ 3197 3423
= 3510 8
+ 51 3423
+ 3295 3512
= 3513 213
imp 3511 3514
imp 541 3515
all 3516
all 3517
spec 3312 756 3313
spec 3518 54 3519
spec 3509 527 3520
spec 3501 20 3521
mp 507 3522 599
= 816 626
imp 3320 3524
imp 795 3525
+ 51 2171
+ 636 3527
= 3528 807
imp 3326 3529
imp 795 3530
all 3531
+ 51 3200
+ 3334 3533
= 3534 213
imp 3333 3535
imp 812 3536
all 3537
all 3538
+ 3342 564
= 3540 213
imp 3083 3541
imp 812 3542
all 3543
all 3544
all 3545
spec 836 526 837
spec 3546 755 3547
spec 3539 1 3548
spec 3532 526 3549
spec 3526 96 3550
mp 795 3551 843
mp 3319 3552 3358
mp 3496 3523 3553
mp 3454 3495 3554
mp 3397 3452 3555
= 8 3394
= 130 3391
+ 496 3398
= 288 3559
+ 3559 0
= 725 3561
imp 183 3562
imp 3560 3563
= 2824 11
imp 1122 3565
imp 1867 3566
all 3567
= 253 8
= 2729 11
imp 183 3570
imp 3569 3571
all 3572
all 3573
spec 190 130 413
spec 3574 8 3575
spec 3568 3391 3576
spec 3564 3394 3577
= 288 0
= 691 0
+ 195 527
+ 496 3581
+ 51 3582
+ 490 756
+ 496 3584
+ 51 3585
+ 3583 3586
+ 3582 3585
= 3588 3390
+ 508 544
+ 195 3590
+ 511 767
+ 195 3592
+ 3591 3593
= 3594 3398
+ 51 3591
+ 51 3593
+ 3596 3597
= 3598 3403
imp 3595 3599
imp 795 3600
+ 525 560
+ 508 3602
+ 528 3410
+ 508 3604
+ 3603 3605
= 3606 8
+ 51 3603
+ 51 3605
+ 3608 3609
= 3610 807
imp 3607 3611
imp 795 3612
all 3613
+ 542 3197
+ 525 3615
+ 545 3423
+ 525 3617
+ 3616 3618
= 3619 8
+ 51 3616
+ 51 3618
+ 3621 3622
= 3623 213
imp 3620 3624
imp 812 3625
all 3626
all 3627
+ 558 3214
+ 542 3629
+ 3630 96
= 3631 8
+ 51 3630
+ 3633 564
= 3634 213
imp 3632 3635
imp 812 3636
all 3637
all 3638
all 3639
spec 836 3582 837
spec 3640 3585 3641
spec 3628 1 3642
spec 3614 3390 3643
spec 3601 0 3644
mp 795 3645 843
+ 3581 3584
= 3647 3163
+ 3590 3592
= 3649 3172
+ 51 3590
+ 51 3592
+ 3651 3652
= 3653 3457
imp 3650 3654
imp 795 3655
+ 3602 3604
= 3657 8
+ 51 3602
+ 51 3604
+ 3659 3660
= 3661 807
imp 3658 3662
imp 795 3663
all 3664
+ 3615 3617
= 3666 8
+ 51 3615
+ 51 3617
+ 3668 3669
= 3670 213
imp 3667 3671
imp 812 3672
all 3673
all 3674
+ 3629 96
= 3676 8
+ 51 3629
+ 3678 564
= 3679 213
imp 3677 3680
imp 812 3681
all 3682
all 3683
all 3684
spec 836 3581 837
spec 3685 3584 3686
spec 3675 1 3687
spec 3665 3163 3688
spec 3656 8 3689
mp 795 3690 843
= 772 550
imp 3497 3692
imp 604 3693
+ 55 3410
+ 778 3695
= 3696 536
imp 3503 3697
imp 604 3698
all 3699
+ 51 3197
+ 55 3423
+ 3701 3702
= 3703 213
imp 3511 3704
imp 623 3705
all 3706
all 3707
+ 51 3214
+ 3709 637
= 3710 213
imp 3304 3711
imp 623 3712
all 3713
all 3714
all 3715
spec 653 527 666
spec 3716 756 3717
spec 3708 54 3718
spec 3700 527 3719
spec 3694 20 3720
mp 604 3721 672
mp 3496 3722 3553
mp 3648 3691 3723
mp 3589 3646 3724
= 20 3586
= 54 3583
+ 496 3591
= 54 3728
+ 3728 0
= 691 3730
imp 1122 3731
imp 3729 3732
+ 54 111
= 3734 11
imp 3367 3735
imp 883 3736
all 3737
spec 889 20 890
spec 3738 3583 3739
spec 3733 3586 3740
= 54 3582
spec 898 3582 900
= 54 3581
spec 904 3581 910
= 54 527
spec 914 527 920
= 54 526
= 54 915
imp 895 3749
+ 542 0
= 8 3751
imp 88 3752
all 3753
spec 200 96 413
spec 3754 54 3755
spec 3750 526 3756
= 54 3751
imp 895 3758
+ 558 0
= 8 3760
imp 88 3761
all 3762
spec 200 111 413
spec 3763 54 3764
spec 3759 54 3765
mp 912 3766 923
mp 3748 3757 3767
mp 3746 3747 3768
mp 3744 3745 3769
mp 3742 3743 3770
mp 3727 3741 3771
+ 496 3593
= 0 3773
= 3773 0
+ 1 3585
+ 1 3593
= 3777 5
= 3593 0
+ 1 3584
+ 1 3592
= 3781 5
= 3592 0
+ 20 756
+ 96 767
= 3785 97
= 767 0
+ 1 755
+ 1 766
= 3789 5
= 766 0
= 766 2
spec 52 111 413
refl 755
law 3794
subst 3792 525 1 3793 3795
subst 3791 794 1 938 3796
refl 3788
law 3798
subst 3790 755 1 3797 3799
+ 0 766
= 767 3801
spec 52 96 413
refl 756
law 3804
subst 3802 508 1 3803 3805
subst 3787 3788 794 3800 3806
subst 3787 794 1 938 3807
refl 3784
law 3809
subst 3786 756 1 3808 3810
+ 0 767
= 3592 3812
refl 3584
law 3814
subst 3813 490 20 1154 3815
subst 3783 3784 1150 3811 3816
subst 3783 1150 20 1152 3817
refl 3780
law 3819
subst 3782 3584 20 3818 3820
+ 0 3592
= 3593 3822
refl 3585
law 3824
subst 3823 496 1 954 3825
subst 3779 3780 1140 3821 3826
subst 3779 1140 20 1141 3827
refl 3776
law 3829
subst 3778 3585 20 3828 3830
+ 0 3593
= 3773 3832
refl 3586
law 3834
subst 3833 51 1 1174 3835
subst 3775 3776 1140 3831 3836
subst 3775 1140 20 1141 3837
subst 3774 3586 20 3838 3835
mp 3726 3772 3839
subst 3580 3587 3391 3725 3840
spec 193 20 413
subst 3579 884 3391 3841 3842
mp 3558 3578 3843
+ 496 3400
= 0 3845
= 3845 0
+ 1 3393
+ 1 3400
= 3849 5
= 3400 0
+ 8 3392
+ 20 3399
= 3853 28
= 3399 0
+ 1 756
+ 1 767
= 3857 5
refl 3856
law 3859
subst 3858 756 1 3808 3860
= 3399 3812
refl 3392
law 3863
subst 3862 195 1 944 3864
subst 3855 3856 794 3861 3865
subst 3855 794 1 938 3866
refl 3852
law 3868
subst 3854 3392 1 3867 3869
+ 0 3399
= 3400 3871
refl 3393
law 3873
subst 3872 489 8 1201 3874
subst 3851 3852 1191 3870 3875
subst 3851 1191 8 1193 3876
refl 3848
law 3878
subst 3850 3393 8 3877 3879
+ 0 3400
= 3845 3881
refl 3394
law 3883
subst 3882 51 1 1174 3884
subst 3847 3848 1185 3880 3885
subst 3847 1185 8 1186 3886
subst 3846 3394 8 3887 3884
mp 3557 3844 3888
subst 3389 3395 3165 3556 3889
mp 3364 3388 3890
+ 496 3175
= 0 3892
= 3892 0
spec 6 96 413
+ 1 3167
+ 1 3175
= 3897 5
= 3175 0
+ 1 3166
+ 1 3174
= 3901 5
= 3174 0
+ 1 995
+ 1 1006
= 3905 5
= 1006 0
+ 96 1
add0 96
law 3909
+ 96 755
+ 111 766
= 3912 112
refl 3911
law 3914
subst 3913 755 1 3797 3915
= 1006 3801
spec 56 96 413
refl 995
law 3919
subst 3917 511 96 3918 3920
subst 3907 3911 3908 3916 3921
subst 3907 3908 96 3910 3922
refl 3904
law 3924
subst 3906 995 96 3923 3925
+ 0 1006
= 3174 3927
refl 3166
law 3929
subst 3928 195 1 944 3930
subst 3903 3904 1095 3926 3931
subst 3903 1095 96 3895 3932
refl 3900
law 3934
subst 3902 3166 96 3933 3935
+ 0 3174
= 3175 3937
refl 3167
law 3939
subst 3938 496 1 954 3940
subst 3899 3900 1095 3936 3941
subst 3899 1095 96 3895 3942
refl 3896
law 3944
subst 3898 3167 96 3943 3945
+ 0 3175
= 3892 3947
refl 3168
law 3949
subst 3948 51 1 1174 3950
subst 3894 3896 1095 3946 3951
subst 3894 1095 96 3895 3952
subst 3893 3168 96 3953 3950
mp 3363 3891 3954
subst 3162 3169 2881 3362 3955
mp 3135 3161 3956
+ 54 112
+ 54 1554
= 3959 0
+ 195 994
+ 496 3961
+ 55 3962
+ 3583 3963
+ 3582 3962
= 3965 2883
+ 508 1005
+ 195 3967
+ 3591 3968
= 3969 2892
+ 55 3968
+ 3596 3971
= 3972 2900
imp 3970 3973
imp 604 3974
+ 525 1019
+ 508 3976
+ 3603 3977
= 3978 8
+ 55 3977
+ 3608 3980
= 3981 536
imp 3979 3982
imp 604 3983
all 3984
+ 2925 1
+ 558 3986
+ 542 3987
+ 525 3988
+ 3616 3989
= 3990 8
+ 55 3989
+ 3621 3992
= 3993 213
imp 3991 3994
imp 623 3995
all 3996
all 3997
+ 3633 637
= 3999 213
imp 3632 4000
imp 623 4001
all 4002
all 4003
all 4004
spec 653 3582 666
spec 4005 3962 4006
spec 3998 54 4007
spec 3985 2883 4008
spec 3975 0 4009
mp 604 4010 672
+ 3581 3961
= 4012 2882
+ 3590 3967
= 4014 2891
+ 51 3967
+ 3651 4016
= 4017 2967
imp 4015 4018
imp 795 4019
+ 3602 3976
= 4021 8
+ 51 3976
+ 3659 4023
= 4024 807
imp 4022 4025
imp 795 4026
all 4027
+ 3615 3988
= 4029 8
+ 51 3988
+ 3668 4031
= 4032 213
imp 4030 4033
imp 812 4034
all 4035
all 4036
spec 3685 3961 3686
spec 4037 1 4038
spec 4028 2882 4039
spec 4020 8 4040
mp 795 4041 843
= 1387 1239
= 1395 1249
+ 770 1009
= 4045 3013
imp 4044 4046
imp 795 4047
+ 560 1019
= 4049 8
+ 778 1022
= 4051 807
imp 4050 4052
imp 795 4053
all 4054
+ 3197 3987
= 4056 8
+ 51 3987
+ 3701 4058
= 4059 213
imp 4057 4060
imp 812 4061
all 4062
all 4063
+ 3709 564
= 4065 213
imp 3304 4066
imp 812 4067
all 4068
all 4069
all 4070
spec 836 527 837
spec 4071 994 4072
spec 4064 1 4073
spec 4055 1239 4074
spec 4048 20 4075
mp 795 4076 843
= 614 1238
= 624 1248
= 1418 1296
imp 4079 4080
imp 795 4081
+ 559 1018
= 4083 8
+ 636 1067
= 4085 807
imp 4084 4086
imp 795 4087
all 4088
+ 2921 3986
= 4090 8
+ 51 3986
+ 3334 4092
= 4093 213
imp 4091 4094
imp 812 4095
all 4096
all 4097
spec 3546 529 3547
spec 4098 1 4099
spec 4089 1238 4100
spec 4082 96 4101
mp 795 4102 843
spec 680 111 703
mp 604 4104 672
mp 507 4105 599
mp 4078 4103 4106
mp 4043 4077 4107
mp 4013 4042 4108
mp 3966 4011 4109
= 112 3963
= 1554 0
= 3959 3730
imp 4112 4113
imp 3729 4114
= 2783 0
+ 54 2783
= 4117 11
imp 4116 4118
imp 883 4119
all 4120
spec 889 112 890
spec 4121 3583 4122
spec 4115 3963 4123
mp 3727 4124 3771
+ 51 3962
+ 496 3392
+ 55 4127
+ 4126 4128
+ 3962 4127
= 4130 3962
+ 195 3399
+ 3968 4132
= 4133 3968
+ 51 3968
+ 55 4132
+ 4135 4136
= 4137 3971
imp 4134 4138
imp 604 4139
+ 508 3411
+ 3977 4141
= 4142 8
+ 51 3977
+ 55 4141
+ 4144 4145
= 4146 536
imp 4143 4147
imp 604 4148
all 4149
+ 525 3424
+ 3989 4151
= 4152 8
+ 51 3989
+ 55 4151
+ 4154 4155
= 4156 213
imp 4153 4157
imp 623 4158
all 4159
all 4160
* 54 2940
+ 4162 1
+ 2920 4163
+ 558 4164
+ 542 4165
+ 4166 96
= 4167 8
+ 51 4166
+ 4169 637
= 4170 213
imp 4168 4171
imp 623 4172
all 4173
all 4174
all 4175
spec 653 3962 666
spec 4176 4127 4177
spec 4161 54 4178
spec 4150 3962 4179
spec 4140 0 4180
mp 604 4181 672
+ 3961 3392
= 4183 3961
+ 3967 3399
= 4185 3967
+ 51 3399
+ 4016 4187
= 4188 4016
imp 4186 4189
imp 795 4190
+ 3976 3411
= 4192 8
+ 51 3411
+ 4023 4194
= 4195 807
imp 4193 4196
imp 795 4197
all 4198
+ 3988 3424
= 4200 8
+ 51 3424
+ 4031 4202
= 4203 213
imp 4201 4204
imp 812 4205
all 4206
all 4207
+ 4165 96
= 4209 8
+ 51 4165
+ 4211 564
= 4212 213
imp 4210 4213
imp 812 4214
all 4215
all 4216
all 4217
spec 836 3961 837
spec 4218 3392 4219
spec 4208 1 4220
spec 4199 3961 4221
spec 4191 8 4222
mp 795 4223 843
= 1455 994
= 1462 1005
+ 1009 2019
= 4227 1009
imp 4226 4228
imp 795 4229
+ 1019 3410
= 4231 8
+ 1022 3504
= 4233 807
imp 4232 4234
imp 795 4235
all 4236
+ 3987 3423
= 4238 8
+ 4058 3512
= 4240 213
imp 4239 4241
imp 812 4242
all 4243
all 4244
+ 4164 96
= 4246 8
+ 51 4164
+ 4248 564
= 4249 213
imp 4247 4250
imp 812 4251
all 4252
all 4253
all 4254
spec 836 994 837
spec 4255 756 4256
spec 4245 1 4257
spec 4237 994 4258
spec 4230 20 4259
mp 795 4260 843
= 1046 529
= 1055 546
= 1492 1057
imp 4263 4264
imp 795 4265
+ 1018 2171
= 4267 8
+ 1067 3527
= 4269 807
imp 4268 4270
imp 795 4271
all 4272
+ 3986 3200
= 4274 8
+ 4092 3533
= 4276 213
imp 4275 4277
imp 812 4278
all 4279
all 4280
+ 4163 96
= 4282 8
+ 51 4163
+ 4284 564
= 4285 213
imp 4283 4286
imp 812 4287
all 4288
all 4289
all 4290
spec 836 529 837
spec 4291 755 4292
spec 4281 1 4293
spec 4273 529 4294
spec 4266 96 4295
mp 795 4296 843
spec 1084 111 1107
mp 507 4298 599
mp 795 4299 843
mp 4262 4297 4300
mp 4225 4261 4301
mp 4184 4224 4302
mp 4131 4182 4303
= 0 4128
= 111 4126
+ 496 3968
= 203 4307
+ 4307 0
= 1554 4309
imp 88 4310
imp 4308 4311
= 202 8
= 2783 11
imp 183 4314
imp 4313 4315
all 4316
= 250 8
+ 250 20
= 4319 11
imp 183 4320
imp 4318 4321
all 4322
all 4323
spec 190 111 413
spec 4324 0 4325
spec 4317 4126 4326
spec 4312 4128 4327
= 0 4307
= 4307 0
+ 1 111
spec 6 111 413
+ 1 3962
+ 1 3968
= 4334 5
= 3968 0
+ 1 3961
+ 1 3967
= 4338 5
= 3967 0
+ 1 994
+ 1 1005
= 4342 5
= 1005 0
+ 1 529
+ 1 546
= 4346 5
= 546 0
+ 111 1
add0 111
law 4350
= 546 2
spec 56 111 413
refl 529
law 4354
subst 4352 528 111 4353 4355
subst 4348 4349 111 4351 4356
refl 4345
law 4358
subst 4347 529 111 4357 4359
+ 0 546
= 1005 4361
refl 994
law 4363
subst 4362 508 1 3803 4364
subst 4344 4345 4331 4360 4365
subst 4344 4331 111 4332 4366
refl 4341
law 4368
subst 4343 994 111 4367 4369
+ 0 1005
= 3967 4371
refl 3961
law 4373
subst 4372 195 1 944 4374
subst 4340 4341 4331 4370 4375
subst 4340 4331 111 4332 4376
refl 4337
law 4378
subst 4339 3961 111 4377 4379
+ 0 3967
= 3968 4381
refl 3962
law 4383
subst 4382 496 1 954 4384
subst 4336 4337 4331 4380 4385
subst 4336 4331 111 4332 4386
refl 4333
law 4388
subst 4335 3962 111 4387 4389
+ 0 3968
= 4307 4391
refl 4126
law 4393
subst 4392 51 1 1174 4394
subst 4330 4333 4331 4390 4395
subst 4330 4331 111 4332 4396
subst 4329 4126 111 4397 4394
mp 4306 4328 4398
+ 489 4132
= 0 4400
= 4400 0
+ 0 4127
+ 8 4132
= 4404 11
= 4132 0
+ 1 3392
+ 1 3399
= 4408 5
refl 4407
law 4410
subst 4409 3392 1 3867 4411
= 4132 3871
refl 4127
law 4414
subst 4413 496 1 954 4415
subst 4406 4407 794 4412 4416
subst 4406 794 1 938 4417
refl 4403
law 4419
subst 4405 4127 1 4418 4420
+ 0 4132
= 4400 4422
refl 4128
law 4424
subst 4423 55 0 965 4425
subst 4402 4403 2 4421 4426
subst 4402 2 0 932 4427
subst 4401 4128 0 4428 4425
mp 4305 4399 4429
subst 4112 4129 3963 4304 4430
mp 4111 4125 4431
subst 3960 3964 2884 4110 4432
spec 193 112 413
subst 3138 3958 2884 4433 4434
mp 3134 3957 4435
subst 2877 2885 2875 3133 4436
refl 2860
law 4438
subst 2876 2860 2875 4437 4439
+ 51 4127
+ 2875 4441
+ 2874 4127
= 4443 2874
+ 2897 4132
= 4445 2897
+ 51 4132
+ 2902 4447
= 4448 2902
imp 4446 4449
imp 507 4450
+ 1017 2870
+ 545 4452
+ 528 4453
+ 511 4454
+ 4455 4141
= 4456 8
+ 55 4455
+ 51 4141
+ 4458 4459
= 4460 536
imp 4457 4461
imp 507 4462
all 4463
+ 2925 2870
+ 1017 4465
+ 545 4466
+ 528 4467
+ 4468 4151
= 4469 8
+ 55 4468
+ 51 4151
+ 4471 4472
= 4473 213
imp 4470 4474
imp 541 4475
all 4476
all 4477
+ 4162 2870
+ 2925 4479
+ 1017 4480
+ 545 4481
+ 4482 96
= 4483 8
+ 55 4482
+ 4485 564
= 4486 213
imp 4484 4487
imp 541 4488
all 4489
all 4490
all 4491
spec 580 2874 593
spec 4492 4127 4493
spec 4478 54 4494
spec 4464 2874 4495
spec 4451 0 4496
mp 507 4497 599
+ 2873 3392
= 4499 2873
+ 2896 3399
= 4501 2896
+ 2969 4187
= 4503 2969
imp 4502 4504
imp 507 4505
+ 4454 3411
= 4507 8
+ 55 4454
+ 4509 4194
= 4510 536
imp 4508 4511
imp 507 4512
all 4513
+ 4467 3424
= 4515 8
+ 55 4467
+ 4517 4202
= 4518 213
imp 4516 4519
imp 541 4520
all 4521
all 4522
+ 4481 96
= 4524 8
+ 55 4481
+ 4526 564
= 4527 213
imp 4525 4528
imp 541 4529
all 4530
all 4531
all 4532
spec 580 2873 593
spec 4533 3392 4534
spec 4523 54 4535
spec 4514 2873 4536
spec 4506 8 4537
mp 507 4538 599
+ 2872 756
= 4540 2872
+ 2895 767
= 4542 2895
+ 3015 2019
= 4544 3015
imp 4543 4545
imp 507 4546
+ 4453 3410
= 4548 8
+ 55 4453
+ 4550 3504
= 4551 536
imp 4549 4552
imp 507 4553
all 4554
+ 4466 3423
= 4556 8
+ 55 4466
+ 4558 3512
= 4559 213
imp 4557 4560
imp 541 4561
all 4562
all 4563
+ 4480 96
= 4565 8
+ 55 4480
+ 4567 564
= 4568 213
imp 4566 4569
imp 541 4570
all 4571
all 4572
all 4573
spec 580 2872 593
spec 4574 756 4575
spec 4564 54 4576
spec 4555 2872 4577
spec 4547 20 4578
mp 507 4579 599
+ 2871 755
= 4581 2871
+ 2894 766
= 4583 2894
+ 3060 815
= 4585 3060
imp 4584 4586
imp 507 4587
+ 4452 2171
= 4589 8
+ 55 4452
+ 4591 3527
= 4592 536
imp 4590 4593
imp 507 4594
all 4595
+ 4465 3200
= 4597 8
+ 55 4465
+ 4599 3533
= 4600 213
imp 4598 4601
imp 541 4602
all 4603
all 4604
+ 4479 96
= 4606 8
+ 55 4479
+ 4608 564
= 4609 213
imp 4607 4610
imp 541 4611
all 4612
all 4613
all 4614
spec 580 2871 593
spec 4615 755 4616
spec 4605 54 4617
spec 4596 2871 4618
spec 4588 96 4619
mp 507 4620 599
+ 2870 1
= 4622 2870
+ 3101 845
= 4624 3101
imp 4623 4625
imp 507 4626
= 4622 8
= 4624 536
imp 4628 4629
imp 507 4630
all 4631
= 4624 213
imp 4628 4633
imp 541 4634
all 4635
all 4636
+ 2870 96
= 4638 8
+ 3101 564
= 4640 213
imp 4639 4641
imp 541 4642
all 4643
all 4644
all 4645
spec 580 2870 593
spec 4646 1 4647
spec 4637 54 4648
spec 4632 2870 4649
spec 4627 111 4650
mp 507 4651 599
spec 3 2870 413
mp 4623 4652 4653
mp 4582 4621 4654
mp 4541 4580 4655
mp 4500 4539 4656
mp 4444 4498 4657
= 1 4441
= 2861 2875
+ 489 2897
= 2800 4661
+ 4661 0
= 2868 4663
imp 2080 4664
imp 4662 4665
= 2822 8
+ 2822 1
= 4668 11
imp 2080 4669
imp 4667 4670
all 4671
= 2845 8
+ 2845 20
= 4674 11
imp 183 4675
imp 4673 4676
all 4677
all 4678
spec 190 2861 413
spec 4679 1 4680
spec 4672 2875 4681
spec 4666 4441 4682
= 2800 0
+ 54 2807
+ 54 2799
= 4686 0
+ 490 2005
+ 489 4688
+ 55 4689
+ 3583 4690
+ 3582 4689
= 4692 2874
+ 511 2015
+ 490 4694
+ 3591 4695
= 4696 2897
+ 55 4695
+ 3596 4698
= 4699 2902
imp 4697 4700
imp 604 4701
+ 528 2026
+ 511 4703
+ 3603 4704
= 4705 8
+ 55 4704
+ 3608 4707
= 4708 536
imp 4706 4709
imp 604 4710
all 4711
+ 1017 2926
+ 545 4713
+ 528 4714
+ 3616 4715
= 4716 8
+ 55 4715
+ 3621 4718
= 4719 213
imp 4717 4720
imp 623 4721
all 4722
all 4723
spec 4005 4689 4006
spec 4724 54 4725
spec 4712 2874 4726
spec 4702 0 4727
mp 604 4728 672
+ 3581 4688
= 4730 2873
+ 3590 4694
= 4732 2896
+ 55 4694
+ 3651 4734
= 4735 2969
imp 4733 4736
imp 604 4737
+ 3602 4703
= 4739 8
+ 55 4703
+ 3659 4741
= 4742 536
imp 4740 4743
imp 604 4744
all 4745
+ 3615 4714
= 4747 8
+ 55 4714
+ 3668 4749
= 4750 213
imp 4748 4751
imp 623 4752
all 4753
all 4754
+ 3678 637
= 4756 213
imp 3677 4757
imp 623 4758
all 4759
all 4760
all 4761
spec 653 3581 666
spec 4762 4688 4763
spec 4755 54 4764
spec 4746 2873 4765
spec 4738 8 4766
mp 604 4767 672
+ 527 2005
= 4769 2872
+ 544 2015
= 4771 2895
+ 770 2018
= 4773 3015
imp 4772 4774
imp 604 4775
+ 560 2026
= 4777 8
+ 778 2029
= 4779 536
imp 4778 4780
imp 604 4781
all 4782
+ 3197 4713
= 4784 8
+ 55 4713
+ 3701 4786
= 4787 213
imp 4785 4788
imp 623 4789
all 4790
all 4791
spec 3716 2005 3717
spec 4792 54 4793
spec 4783 2872 4794
spec 4776 20 4795
mp 604 4796 672
+ 626 2053
= 4798 3060
imp 3057 4799
imp 604 4800
+ 636 2060
= 4802 536
imp 3065 4803
imp 604 4804
all 4805
+ 55 2926
+ 3334 4807
= 4808 213
imp 3073 4809
imp 623 4810
all 4811
all 4812
spec 3349 1238 3350
spec 4813 54 4814
spec 4806 2871 4815
spec 4801 96 4816
mp 604 4817 672
mp 3055 4818 3129
mp 4770 4797 4819
mp 4731 4768 4820
mp 4693 4729 4821
= 2807 4690
= 2799 0
= 4686 3730
imp 4824 4825
imp 3729 4826
= 2821 0
+ 54 2821
= 4829 11
imp 4828 4830
imp 883 4831
all 4832
spec 889 2807 890
spec 4833 3583 4834
spec 4827 4690 4835
mp 3727 4836 3771
+ 496 4688
+ 55 4838
+ 4839 3394
+ 4838 3393
= 4841 4689
+ 195 4694
+ 4843 3400
= 4844 4695
+ 55 4843
+ 4846 3404
= 4847 4698
imp 4845 4848
imp 507 4849
+ 508 4703
+ 4851 3412
= 4852 8
+ 55 4851
+ 4854 3416
= 4855 536
imp 4853 4856
imp 507 4857
all 4858
+ 525 4714
+ 4860 3425
= 4861 8
+ 55 4860
+ 4863 3429
= 4864 213
imp 4862 4865
imp 541 4866
all 4867
all 4868
+ 4162 54
+ 2925 4870
+ 1017 4871
+ 542 4872
+ 4873 96
= 4874 8
+ 55 4873
+ 4876 564
= 4877 213
imp 4875 4878
imp 541 4879
all 4880
all 4881
all 4882
spec 580 4838 593
spec 4883 3393 4884
spec 4869 54 4885
spec 4859 4689 4886
spec 4850 0 4887
mp 507 4888 599
+ 4688 3392
= 4890 4688
+ 4694 3399
= 4892 4694
+ 51 4694
+ 4894 3458
= 4895 4734
imp 4893 4896
imp 604 4897
+ 4703 3411
= 4899 8
+ 51 4703
+ 4901 3466
= 4902 536
imp 4900 4903
imp 604 4904
all 4905
+ 4714 3424
= 4907 8
+ 51 4714
+ 4909 3475
= 4910 213
imp 4908 4911
imp 623 4912
all 4913
all 4914
+ 4872 96
= 4916 8
+ 51 4872
+ 4918 637
= 4919 213
imp 4917 4920
imp 623 4921
all 4922
all 4923
all 4924
spec 653 4688 666
spec 4925 3392 4926
spec 4915 54 4927
spec 4906 4688 4928
spec 4898 8 4929
mp 604 4930 672
= 2006 2005
= 2016 2015
= 2020 2018
imp 4933 4934
imp 507 4935
+ 2026 3410
= 4937 8
+ 2029 3504
= 4939 536
imp 4938 4940
imp 507 4941
all 4942
+ 4713 3423
= 4944 8
+ 4786 3512
= 4946 213
imp 4945 4947
imp 541 4948
all 4949
all 4950
+ 4871 96
= 4952 8
+ 55 4871
+ 4954 564
= 4955 213
imp 4953 4956
imp 541 4957
all 4958
all 4959
all 4960
spec 580 2005 593
spec 4961 756 4962
spec 4951 54 4963
spec 4943 2005 4964
spec 4936 20 4965
mp 507 4966 599
= 1286 1238
= 1294 1248
= 2054 2053
imp 4969 4970
imp 507 4971
+ 1259 2171
= 4973 8
+ 2060 3527
= 4975 536
imp 4974 4976
imp 507 4977
all 4978
+ 2926 3200
= 4980 8
+ 4807 3533
= 4982 213
imp 4981 4983
imp 541 4984
all 4985
all 4986
+ 4870 96
= 4988 8
+ 55 4870
+ 4990 564
= 4991 213
imp 4989 4992
imp 541 4993
all 4994
all 4995
all 4996
spec 580 1238 593
spec 4997 755 4998
spec 4987 54 4999
spec 4979 1238 5000
spec 4972 96 5001
mp 507 5002 599
spec 1322 111 1342
mp 507 5004 599
mp 507 5005 599
mp 4968 5003 5006
mp 4932 4967 5007
mp 4891 4931 5008
mp 4842 4889 5009
= 2806 4839
+ 489 4843
= 2798 5012
+ 5012 0
= 2799 5014
imp 183 5015
imp 5013 5016
= 2820 8
= 2821 11
imp 1122 5019
imp 5018 5020
all 5021
= 2843 8
+ 2843 20
= 5024 11
imp 183 5025
imp 5023 5026
all 5027
all 5028
spec 190 2806 413
spec 5029 8 5030
spec 5022 4839 5031
spec 5017 3394 5032
= 2798 0
+ 195 530
+ 496 5035
+ 51 5036
+ 55 3390
+ 5037 5038
+ 5036 3390
= 5040 4838
+ 508 547
+ 195 5042
+ 5043 3398
= 5044 4843
+ 51 5043
+ 55 3398
+ 5046 5047
= 5048 4846
imp 5045 5049
imp 604 5050
+ 545 1018
+ 525 5052
+ 508 5053
+ 5054 3409
= 5055 8
+ 51 5054
+ 55 3409
+ 5057 5058
= 5059 536
imp 5056 5060
imp 604 5061
all 5062
+ 1017 3986
+ 542 5064
+ 525 5065
+ 5066 3422
= 5067 8
+ 51 5066
+ 55 3422
+ 5069 5070
= 5071 213
imp 5068 5072
imp 623 5073
all 5074
all 5075
+ 2925 4163
+ 558 5077
+ 542 5078
+ 5079 96
= 5080 8
+ 51 5079
+ 5082 637
= 5083 213
imp 5081 5084
imp 623 5085
all 5086
all 5087
all 5088
spec 653 5036 666
spec 5089 3390 5090
spec 5076 54 5091
spec 5063 4838 5092
spec 5051 0 5093
mp 604 5094 672
+ 5035 3163
= 5096 4688
+ 5042 3172
= 5098 4694
+ 51 5042
+ 5100 3457
= 5101 4894
imp 5099 5102
imp 795 5103
+ 5053 3184
= 5105 8
+ 51 5053
+ 5107 3465
= 5108 807
imp 5106 5109
imp 795 5110
all 5111
+ 5065 3198
= 5113 8
+ 51 5065
+ 5115 3474
= 5116 213
imp 5114 5117
imp 812 5118
all 5119
all 5120
+ 5078 96
= 5122 8
+ 51 5078
+ 5124 564
= 5125 213
imp 5123 5126
imp 812 5127
all 5128
all 5129
all 5130
spec 836 5035 837
spec 5131 3163 5132
spec 5121 1 5133
spec 5112 4688 5134
spec 5104 8 5135
mp 795 5136 843
+ 530 527
= 5138 2005
+ 547 544
= 5140 2015
+ 551 550
= 5142 2018
imp 5141 5143
imp 604 5144
+ 5052 560
= 5146 8
+ 51 5052
+ 5148 563
= 5149 536
imp 5147 5150
imp 604 5151
all 5152
+ 5064 3197
= 5154 8
+ 51 5064
+ 5156 3295
= 5157 213
imp 5155 5158
imp 623 5159
all 5160
all 5161
+ 5077 96
= 5163 8
+ 51 5077
+ 5165 637
= 5166 213
imp 5164 5167
imp 623 5168
all 5169
all 5170
all 5171
spec 653 530 666
spec 5172 527 5173
spec 5162 54 5174
spec 5153 2005 5175
spec 5145 20 5176
mp 604 5177 672
= 2421 1238
+ 546 543
= 5180 1248
+ 627 626
= 5182 2053
imp 5181 5183
imp 507 5184
+ 1018 559
= 5186 8
+ 55 1018
+ 5188 636
= 5189 536
imp 5187 5190
imp 507 5191
all 5192
+ 3986 2921
= 5194 8
+ 55 3986
+ 5196 3334
= 5197 213
imp 5195 5198
imp 541 5199
all 5200
all 5201
+ 55 4163
+ 5203 564
= 5204 213
imp 4283 5205
imp 541 5206
all 5207
all 5208
all 5209
spec 580 529 593
spec 5210 526 5211
spec 5202 54 5212
spec 5193 1238 5213
spec 5185 96 5214
mp 507 5215 599
spec 2438 111 2451
mp 507 5217 599
mp 604 5218 672
mp 5179 5216 5219
mp 5139 5178 5220
mp 5097 5137 5221
mp 5041 5095 5222
= 131 5038
= 206 5037
+ 496 5043
= 353 5226
= 352 0
+ 5226 0
= 2798 5229
imp 5228 5230
imp 5227 5231
= 204 8
= 1566 0
= 2820 11
imp 5234 5235
imp 5233 5236
all 5237
= 2842 8
+ 2842 20
= 5240 11
imp 183 5241
imp 5239 5242
all 5243
all 5244
spec 190 206 413
spec 5245 131 5246
spec 5238 5037 5247
spec 5232 5038 5248
= 353 0
+ 4126 3168
+ 3962 3167
= 5252 5036
+ 3968 3175
= 5254 5043
+ 4135 3179
= 5256 5046
imp 5255 5257
imp 795 5258
+ 3977 3187
= 5260 8
+ 4144 3191
= 5262 807
imp 5261 5263
imp 795 5264
all 5265
+ 3989 3203
= 5267 8
+ 4154 3207
= 5269 213
imp 5268 5270
imp 812 5271
all 5272
all 5273
+ 4169 564
= 5275 213
imp 4168 5276
imp 812 5277
all 5278
all 5279
all 5280
spec 836 3962 837
spec 5281 3167 5282
spec 5274 1 5283
spec 5266 5036 5284
spec 5259 0 5285
mp 795 5286 843
+ 3961 3166
= 5288 5035
+ 3967 3174
= 5290 5042
+ 4016 3238
= 5292 5100
imp 5291 5293
imp 795 5294
+ 3976 3186
= 5296 8
+ 4023 3246
= 5298 807
imp 5297 5299
imp 795 5300
all 5301
+ 3988 3202
= 5303 8
+ 4031 3255
= 5305 213
imp 5304 5306
imp 812 5307
all 5308
all 5309
spec 4218 3166 4219
spec 5310 1 5311
spec 5302 5035 5312
spec 5295 8 5313
mp 795 5314 843
= 996 530
= 1007 547
= 1011 551
imp 5317 5318
imp 795 5319
+ 1019 2172
= 5321 8
+ 1022 2175
= 5323 807
imp 5322 5324
imp 795 5325
all 5326
+ 3987 3201
= 5328 8
+ 4058 3296
= 5330 213
imp 5329 5331
imp 812 5332
all 5333
all 5334
spec 4255 995 4256
spec 5335 1 5336
spec 5327 530 5337
spec 5320 20 5338
mp 795 5339 843
= 1059 627
imp 4263 5341
imp 604 5342
+ 1067 2214
= 5344 536
imp 4268 5345
imp 604 5346
all 5347
+ 4092 3335
= 5349 213
imp 4275 5350
imp 623 5351
all 5352
all 5353
+ 4284 637
= 5355 213
imp 4283 5356
imp 623 5357
all 5358
all 5359
all 5360
spec 653 529 666
spec 5361 755 5362
spec 5354 54 5363
spec 5348 529 5364
spec 5343 96 5365
mp 604 5366 672
mp 4262 5367 4300
mp 5316 5340 5368
mp 5289 5315 5369
mp 5253 5287 5370
= 353 4309
imp 3367 5372
imp 4308 5373
= 204 11
imp 3373 5375
imp 4313 5376
all 5377
spec 4324 96 4325
spec 5378 4126 5379
spec 5374 3168 5380
mp 4306 5381 4398
mp 3363 5382 3954
subst 5250 5251 5037 5371 5383
mp 5225 5249 5384
+ 3391 4128
+ 3390 4127
= 5387 3390
+ 3398 4132
= 5389 3398
+ 3403 4136
= 5391 5047
imp 5390 5392
imp 604 5393
+ 3409 4141
= 5395 8
+ 3415 4145
= 5397 536
imp 5396 5398
imp 604 5399
all 5400
+ 3422 4151
= 5402 8
+ 3428 4155
= 5404 213
imp 5403 5405
imp 623 5406
all 5407
all 5408
+ 3439 637
= 5410 213
imp 3438 5411
imp 623 5412
all 5413
all 5414
all 5415
spec 653 3390 666
spec 5416 4127 5417
spec 5409 54 5418
spec 5401 3390 5419
spec 5394 0 5420
mp 604 5421 672
+ 3457 4187
= 5423 3457
imp 3456 5424
imp 795 5425
+ 3465 4194
= 5427 807
imp 3464 5428
imp 795 5429
all 5430
+ 3474 4202
= 5432 213
imp 3473 5433
imp 812 5434
all 5435
all 5436
+ 3482 564
= 5438 213
imp 3263 5439
imp 812 5440
all 5441
all 5442
all 5443
spec 836 3163 837
spec 5444 3392 5445
spec 5437 1 5446
spec 5431 3163 5447
spec 5426 8 5448
mp 795 5449 843
mp 3454 5450 3554
mp 5388 5422 5451
= 352 3561
imp 88 5453
imp 3560 5454
spec 3574 0 3575
spec 1871 3391 5456
spec 5455 4128 5457
mp 3558 5458 3843
mp 4305 5459 4429
subst 5228 5386 5038 5452 5460
mp 5224 5385 5461
subst 5034 5039 4839 5223 5462
mp 5011 5033 5463
mp 3557 5464 3888
subst 4824 4840 4690 5010 5465
mp 4823 4837 5466
subst 4687 4691 2875 4822 5467
spec 193 2807 413
subst 4684 4685 2875 5468 5469
mp 4660 4683 5470
= 1 4127
spec 2279 4127 2280
= 1 3392
spec 2284 3392 2285
= 1 756
spec 2289 756 2290
= 1 755
= 1 915
imp 2080 5479
spec 3754 1 3755
spec 5480 755 5481
= 1 3751
imp 2080 5483
spec 3763 1 3764
spec 5484 1 5485
mp 2287 5486 2293
mp 5478 5482 5487
mp 5476 5477 5488
mp 5474 5475 5489
mp 5472 5473 5490
mp 4659 5471 5491
subst 2869 4442 2875 4658 5492
subst 2869 2875 2860 4440 5493
mp 2866 2867 5494
intro 5495
mp 2819 2864 5496
+ 2809 0
= 5498 2798
imp 5499 83
all 5500
imp 5501 83
+ 2825 0
= 5503 2820
imp 5504 83
all 5505
imp 5506 83
+ 2820 8
= 2831 5508
imp 5509 83
all 5510
imp 5511 83
imp 2789 5512
imp 5507 5513
+ 3150 0
= 5515 2843
imp 5516 83
all 5517
imp 5518 83
+ 3152 0
+ 2843 8
= 5520 5521
imp 5522 83
all 5523
imp 5524 83
imp 92 5525
imp 5519 5526
all 5527
+ 248 203
+ 5529 250
+ 5530 0
= 5531 96
imp 5532 83
all 5533
imp 5534 83
+ 5530 20
+ 5536 0
= 5537 119
imp 5538 83
all 5539
imp 5540 83
imp 92 5541
imp 5535 5542
all 5543
all 5544
spec 128 2858 413
spec 5545 2806 5546
spec 5528 2859 5547
spec 5514 8 5548
= 112 352
imp 5550 83
all 5551
imp 5552 83
= 1553 353
imp 5554 83
all 5555
imp 5556 83
+ 2824 0
= 5558 204
imp 5559 83
all 5560
imp 5561 83
= 283 8
imp 5563 83
all 5564
imp 5565 83
+ 204 8
= 5503 5567
imp 5568 83
all 5569
imp 5570 83
imp 5566 5571
imp 5562 5572
+ 3149 0
= 5574 2842
imp 5575 83
all 5576
imp 5577 83
+ 3379 0
+ 2842 8
= 5579 5580
imp 5581 83
all 5582
imp 5583 83
imp 92 5584
imp 5578 5585
all 5586
+ 5529 0
= 5588 96
imp 5589 83
all 5590
imp 5591 83
+ 5529 20
+ 5593 0
= 5594 119
imp 5595 83
all 5596
imp 5597 83
imp 92 5598
imp 5592 5599
all 5600
all 5601
spec 128 273 413
spec 5602 206 5603
spec 5587 96 5604
spec 5573 131 5605
= 5558 8
imp 5607 83
all 5608
imp 5609 83
imp 3389 5610
spec 94 273 413
spec 5611 206 5612
mp 341 5613 413
mp 5557 5606 5614
= 96 131
imp 3367 5566
spec 94 96 413
spec 5617 131 5618
= 0 352
refl 131
law 5621
subst 5620 131 96 413 5622
mp 5616 5619 5623
mp 5553 5615 5624
mp 5502 5549 5625
mp 2781 5626 413
mp 2815 5497 5627
mp 2805 2808 5628
intro 5629
mp 2782 2797 5630
mp 2767 2775 5631
= 131 1554
imp 5633 83
all 5634
imp 5635 83
imp 5636 83
imp 1628 83
imp 5638 2771
spec 226 8 413
spec 5639 112 5640
+ 2809 1554
s 5642
+ 5643 0
= 5644 5642
imp 5645 83
all 5646
imp 5647 83
+ 2858 112
spec 143 5649 413
+ 2798 130
+ 5651 0
= 5652 5642
imp 5653 83
all 5654
imp 5655 83
= 5644 5651
imp 5657 83
all 5658
imp 5659 83
+ 2825 2783
s 5661
+ 5662 0
+ 2820 288
= 5663 5664
imp 5665 83
all 5666
imp 5667 83
+ 5664 0
= 5669 8
imp 5670 83
all 5671
imp 5672 83
= 5663 8
imp 5674 83
all 5675
imp 5676 83
imp 5673 5677
imp 5668 5678
+ 250 96
+ 3150 5680
s 5681
+ 5682 0
= 5683 20
imp 5684 83
all 5685
imp 5686 83
= 5683 8
imp 5688 83
all 5689
imp 5690 83
imp 92 5691
imp 5687 5692
all 5693
+ 2806 9
s 5649
spec 109 5696 413
spec 5694 5695 5697
spec 5679 5649 5698
+ 5696 1
= 5700 5695
spec 5658 1 413
+ 5643 1
= 5703 0
= 0 5651
= 5651 0
+ 489 3581
+ 51 5707
+ 4839 5708
+ 4838 5707
= 5710 2874
+ 490 3590
+ 4843 5712
= 5713 2897
+ 51 5712
+ 4846 5715
= 5716 2902
imp 5714 5717
imp 507 5718
+ 511 3602
+ 4851 5720
= 5721 8
+ 51 5720
+ 4854 5723
= 5724 536
imp 5722 5725
imp 507 5726
all 5727
+ 528 3615
+ 4860 5729
= 5730 8
+ 51 5729
+ 4863 5732
= 5733 213
imp 5731 5734
imp 541 5735
all 5736
all 5737
spec 4883 5707 4884
spec 5738 54 5739
spec 5728 2874 5740
spec 5719 0 5741
mp 507 5742 599
+ 4688 3581
= 5744 2873
+ 4694 3590
= 5746 2896
+ 55 3590
+ 4894 5748
= 5749 2969
imp 5747 5750
imp 604 5751
+ 4703 3602
= 5753 8
+ 55 3602
+ 4901 5755
= 5756 536
imp 5754 5757
imp 604 5758
all 5759
+ 4714 3615
= 5761 8
+ 55 3615
+ 4909 5763
= 5764 213
imp 5762 5765
imp 623 5766
all 5767
all 5768
spec 4925 3581 4926
spec 5769 54 5770
spec 5760 2873 5771
spec 5752 8 5772
mp 604 5773 672
+ 2005 527
= 5775 2872
+ 2015 544
= 5777 2895
+ 2018 770
= 5779 3015
imp 5778 5780
imp 507 5781
+ 2026 560
= 5783 8
+ 2029 778
= 5785 536
imp 5784 5786
imp 507 5787
all 5788
+ 4713 3197
= 5790 8
+ 4786 3701
= 5792 213
imp 5791 5793
imp 541 5794
all 5795
all 5796
spec 4961 527 4962
spec 5797 54 5798
spec 5789 2872 5799
spec 5782 20 5800
mp 507 5801 599
+ 1238 526
= 5803 2871
+ 1248 543
= 5805 2894
+ 2053 626
= 5807 3060
imp 5806 5808
imp 507 5809
+ 1259 559
= 5811 8
+ 2060 636
= 5813 536
imp 5812 5814
imp 507 5815
all 5816
+ 2926 2921
= 5818 8
+ 4807 3334
= 5820 213
imp 5819 5821
imp 541 5822
all 5823
all 5824
spec 4997 526 4998
spec 5825 54 5826
spec 5817 2871 5827
spec 5810 96 5828
mp 507 5829 599
+ 677 674
= 5831 3101
imp 3099 5832
imp 507 5833
= 5831 536
imp 3105 5835
imp 507 5836
all 5837
= 5831 213
imp 3105 5839
imp 541 5840
all 5841
all 5842
spec 1338 54 1339
spec 5843 54 5844
spec 5838 2870 5845
spec 5834 111 5846
mp 507 5847 599
mp 3099 5848 3128
mp 5804 5830 5849
mp 5776 5802 5850
mp 5745 5774 5851
mp 5711 5743 5852
= 9 5708
= 5651 5014
imp 1877 5855
imp 5013 5856
= 5664 11
imp 3579 5858
imp 5018 5859
all 5860
spec 5029 9 5030
spec 5861 4839 5862
spec 5857 5708 5863
mp 5011 5864 5463
+ 3583 3394
+ 3582 3393
= 5867 5707
+ 3591 3400
= 5869 5712
+ 3596 3404
= 5871 5715
imp 5870 5872
imp 795 5873
+ 3603 3412
= 5875 8
+ 3608 3416
= 5877 807
imp 5876 5878
imp 795 5879
all 5880
+ 3616 3425
= 5882 8
+ 3621 3429
= 5884 213
imp 5883 5885
imp 812 5886
all 5887
all 5888
spec 3640 3393 3641
spec 5889 1 5890
spec 5881 5707 5891
spec 5874 0 5892
mp 795 5893 843
+ 3581 3392
= 5895 3581
+ 3590 3399
= 5897 3590
+ 3651 3458
= 5899 5748
imp 5898 5900
imp 604 5901
+ 3602 3411
= 5903 8
+ 3659 3466
= 5905 536
imp 5904 5906
imp 604 5907
all 5908
+ 3615 3424
= 5910 8
+ 3668 3475
= 5912 213
imp 5911 5913
imp 623 5914
all 5915
all 5916
spec 4762 3392 4763
spec 5917 54 5918
spec 5909 3581 5919
spec 5902 8 5920
mp 604 5921 672
+ 770 2019
= 5923 770
imp 3497 5924
imp 795 5925
+ 778 3504
= 5927 807
imp 3503 5928
imp 795 5929
all 5930
+ 3701 3512
= 5932 213
imp 3511 5933
imp 812 5934
all 5935
all 5936
spec 4071 756 4072
spec 5937 1 5938
spec 5931 527 5939
spec 5926 20 5940
mp 795 5941 843
mp 3496 5942 3553
mp 5896 5922 5943
mp 5868 5894 5944
= 884 3730
imp 183 5946
imp 3729 5947
spec 1913 3583 1914
spec 5948 3394 5949
mp 3727 5950 3771
mp 3557 5951 3888
subst 1878 5866 5708 5945 5952
subst 1877 736 5708 5953 1920
mp 5854 5865 5954
subst 5706 5709 2875 5853 5955
refl 5695
law 5957
subst 5705 5695 2875 5956 5958
= 5696 2875
= 5643 4661
= 5703 4663
imp 2080 5962
imp 5961 5963
= 5662 8
+ 5662 1
= 5966 11
imp 2080 5967
imp 5965 5968
all 5969
= 5682 8
+ 5682 20
= 5972 11
imp 183 5973
imp 5971 5974
all 5975
all 5976
spec 190 5696 413
spec 5977 1 5978
spec 5970 2875 5979
spec 5964 4441 5980
= 5643 0
+ 54 5649
+ 54 5642
= 5984 0
= 5649 4690
= 5642 0
= 5984 3730
imp 5987 5988
imp 3729 5989
= 5661 0
+ 54 5661
= 5992 11
imp 5991 5993
imp 883 5994
all 5995
spec 889 5649 890
spec 5996 3583 5997
spec 5990 4690 5998
mp 3727 5999 3771
+ 2881 3963
+ 2880 3962
= 6002 4689
+ 2890 3968
= 6004 4695
+ 2899 3971
= 6006 4698
imp 6005 6007
imp 604 6008
+ 2908 3977
= 6010 8
+ 2913 3980
= 6012 536
imp 6011 6013
imp 604 6014
all 6015
+ 2924 3989
= 6017 8
+ 2932 3992
= 6019 213
imp 6018 6020
imp 623 6021
all 6022
all 6023
spec 2955 3962 2956
spec 6024 54 6025
spec 6016 4689 6026
spec 6009 0 6027
mp 604 6028 672
+ 2879 3961
= 6030 4688
+ 2889 3967
= 6032 4694
+ 2966 4016
= 6034 4734
imp 6033 6035
imp 507 6036
+ 2907 3976
= 6038 8
+ 2975 4023
= 6040 536
imp 6039 6041
imp 507 6042
all 6043
+ 2923 3988
= 6045 8
+ 2984 4031
= 6047 213
imp 6046 6048
imp 541 6049
all 6050
all 6051
spec 3001 3961 3002
spec 6052 54 6053
spec 6044 4688 6054
spec 6037 8 6055
mp 507 6056 599
+ 2878 994
= 6058 2005
+ 2888 1005
= 6060 2015
+ 3012 1009
= 6062 2018
imp 6061 6063
imp 507 6064
+ 2906 1019
= 6066 8
+ 3021 1022
= 6068 536
imp 6067 6069
imp 507 6070
all 6071
+ 2922 3987
= 6073 8
+ 3030 4058
= 6075 213
imp 6074 6076
imp 541 6077
all 6078
all 6079
spec 3047 994 3048
spec 6080 54 6081
spec 6072 2005 6082
spec 6065 20 6083
mp 507 6084 599
+ 3058 1057
= 6086 2053
imp 4079 6087
imp 507 6088
+ 3066 1067
= 6090 536
imp 4084 6091
imp 507 6092
all 6093
+ 3074 4092
= 6095 213
imp 4091 6096
imp 541 6097
all 6098
all 6099
spec 3091 529 3092
spec 6100 54 6101
spec 6094 1238 6102
spec 6089 96 6103
mp 507 6104 599
mp 4078 6105 4106
mp 6059 6085 6106
mp 6031 6057 6107
mp 6003 6029 6108
= 5642 3139
imp 4112 6110
imp 3137 6111
= 5661 11
imp 4116 6113
imp 3143 6114
all 6115
spec 3157 112 3158
spec 6116 2881 6117
spec 6112 3963 6118
mp 3135 6119 3956
mp 4111 6120 4431
subst 5987 6001 4690 6109 6121
mp 5986 6000 6122
subst 5985 4691 2875 4822 6123
spec 193 5649 413
subst 5982 5983 2875 6124 6125
mp 5960 5981 6126
mp 4659 6127 5491
subst 5704 4442 2875 4658 6128
subst 5704 2875 5695 5959 6129
mp 5701 5702 6130
intro 6131
mp 5660 5699 6132
+ 2798 0
= 6134 2809
imp 6135 83
all 6136
imp 6137 83
+ 2820 0
= 6139 2825
imp 6140 83
all 6141
imp 6142 83
+ 2825 8
= 5669 6144
imp 6145 83
all 6146
imp 6147 83
imp 1628 6148
imp 6143 6149
+ 2843 0
= 6151 3150
imp 6152 83
all 6153
imp 6154 83
+ 5024 0
+ 3150 8
= 6156 6157
imp 6158 83
all 6159
imp 6160 83
imp 92 6161
imp 6155 6162
all 6163
+ 2940 250
+ 6165 249
+ 6166 0
= 6167 96
imp 6168 83
all 6169
imp 6170 83
+ 6166 20
+ 6172 0
= 6173 119
imp 6174 83
all 6175
imp 6176 83
imp 92 6177
imp 6171 6178
all 6179
all 6180
spec 128 2806 413
spec 6181 2858 6182
spec 6164 9 6183
spec 6150 112 6184
+ 352 0
= 6186 111
imp 6187 83
all 6188
imp 6189 83
+ 353 0
= 6191 725
imp 6192 83
all 6193
imp 6194 83
+ 204 0
= 6196 2824
imp 6197 83
all 6198
imp 6199 83
= 1567 8
imp 6201 83
all 6202
imp 6203 83
+ 2824 8
= 6139 6205
imp 6206 83
all 6207
imp 6208 83
imp 6204 6209
imp 6200 6210
+ 2842 0
= 6212 3149
imp 6213 83
all 6214
imp 6215 83
+ 5240 0
+ 3149 8
= 6217 6218
imp 6219 83
all 6220
imp 6221 83
imp 92 6222
imp 6216 6223
all 6224
+ 6165 0
= 6226 96
imp 6227 83
all 6228
imp 6229 83
+ 6165 20
+ 6231 0
= 6232 119
imp 6233 83
all 6234
imp 6235 83
imp 92 6236
imp 6230 6237
all 6238
all 6239
spec 128 206 413
spec 6240 273 6241
spec 6225 131 6242
spec 6211 96 6243
= 206 273
= 6196 8
imp 6246 83
all 6247
imp 6248 83
imp 5250 6249
spec 94 206 413
spec 6250 273 6251
= 0 725
refl 273
law 6254
subst 6253 273 206 413 6255
mp 6245 6252 6256
mp 6195 6244 6257
imp 5228 6204
spec 94 131 413
spec 6259 96 6260
mp 342 6261 413
mp 6190 6258 6262
mp 6138 6185 6263
mp 5636 6264 413
mp 5656 6133 6265
mp 5648 5650 6266
intro 6267
mp 5637 5641 6268
mp 2763 5632 6269
intro 6270
intro 6271
gen 6272
gen 6273
gen 6274
gen 6275
gen 6276
mp 350 413 6277
spec 2773 0 2774
spec 226 0 413
spec 225 8 6280
+ 111 204
+ 6282 352
+ 6283 20
s 6284
+ 6285 0
= 6286 6284
imp 6287 83
all 6288
imp 6289 83
+ 96 353
+ 6291 131
+ 6292 8
spec 143 6293 413
+ 465 1566
+ 6295 202
+ 6296 9
+ 6297 0
= 6298 6284
imp 6299 83
all 6300
imp 6301 83
= 6286 6297
imp 6303 83
all 6304
imp 6305 83
+ 203 2842
+ 6307 1566
+ 6308 96
s 6309
+ 6310 0
+ 202 111
+ 6312 254
+ 6313 250
+ 6314 130
= 6311 6315
imp 6316 83
all 6317
imp 6318 83
+ 6315 0
= 6320 8
imp 6321 83
all 6322
imp 6323 83
= 6311 8
imp 6325 83
all 6326
imp 6327 83
imp 6324 6328
imp 6319 6329
+ 202 6165
+ 6331 254
+ 6332 111
s 6333
+ 6334 0
= 6335 20
imp 6336 83
all 6337
imp 6338 83
= 6335 8
imp 6340 83
all 6341
imp 6342 83
imp 92 6343
imp 6339 6344
all 6345
+ 117 352
+ 6347 203
+ 6348 147
s 6293
spec 109 6350 413
spec 6346 6349 6351
spec 6330 6293 6352
+ 6350 1
= 6354 6349
spec 6304 1 413
+ 6285 1
= 6357 0
+ 55 4661
= 0 6297
= 6297 0
+ 489 4695
+ 51 6362
+ 55 3728
+ 6363 6364
+ 6362 3728
= 6366 4661
+ 490 4704
+ 195 3603
+ 6368 6369
+ 490 4455
= 6370 6371
+ 51 6368
+ 55 6369
+ 6373 6374
+ 55 6371
= 6375 6376
imp 6372 6377
imp 604 6378
+ 511 4715
+ 508 3616
+ 6380 6381
= 6382 8
+ 51 6380
+ 55 6381
+ 6384 6385
= 6386 536
imp 6383 6387
imp 604 6388
all 6389
+ 545 4872
+ 528 6391
+ 525 3630
+ 6392 6393
= 6394 8
+ 51 6392
+ 55 6393
+ 6396 6397
= 6398 213
imp 6395 6399
imp 623 6400
all 6401
all 6402
v n9
* 54 6404
+ 6405 54
+ 4162 6406
+ 2925 6407
+ 1017 6408
+ 545 6409
+ 6410 96
= 6411 8
+ 51 6410
+ 6413 637
= 6414 213
imp 6412 6415
imp 623 6416
all 6417
all 6418
all 6419
spec 653 6362 666
spec 6420 3728 6421
spec 6403 54 6422
spec 6390 4661 6423
spec 6379 0 6424
mp 604 6425 672
+ 4695 3591
= 6427 2897
+ 4704 3603
= 6429 4455
+ 4707 3608
= 6431 4458
imp 6430 6432
imp 507 6433
+ 4715 3616
= 6435 8
+ 4718 3621
= 6437 536
imp 6436 6438
imp 507 6439
all 6440
+ 6391 3630
= 6442 8
+ 55 6391
+ 6444 3633
= 6445 213
imp 6443 6446
imp 541 6447
all 6448
all 6449
+ 6409 96
= 6451 8
+ 55 6409
+ 6453 564
= 6454 213
imp 6452 6455
imp 541 6456
all 6457
all 6458
all 6459
spec 580 4695 593
spec 6460 3591 6461
spec 6450 54 6462
spec 6441 2897 6463
spec 6434 8 6464
mp 507 6465 599
= 5753 4454
+ 4741 3659
= 6468 4509
imp 6467 6469
imp 507 6470
+ 4749 3668
= 6472 536
imp 5762 6473
imp 507 6474
all 6475
+ 4872 3629
= 6477 8
+ 55 4872
+ 6479 3678
= 6480 213
imp 6478 6481
imp 541 6482
all 6483
all 6484
+ 6408 96
= 6486 8
+ 55 6408
+ 6488 564
= 6489 213
imp 6487 6490
imp 541 6491
all 6492
all 6493
all 6494
spec 580 4694 593
spec 6495 3590 6496
spec 6485 54 6497
spec 6476 2896 6498
spec 6471 20 6499
mp 507 6500 599
= 5783 4453
= 5785 4550
imp 6502 6503
imp 507 6504
= 5792 536
imp 5791 6506
imp 507 6507
all 6508
+ 4871 3214
= 6510 8
+ 4954 3709
= 6512 213
imp 6511 6513
imp 541 6514
all 6515
all 6516
+ 6407 96
= 6518 8
+ 55 6407
+ 6520 564
= 6521 213
imp 6519 6522
imp 541 6523
all 6524
all 6525
all 6526
spec 580 2015 593
spec 6527 544 6528
spec 6517 54 6529
spec 6509 2895 6530
spec 6505 96 6531
mp 507 6532 599
= 5811 4452
= 5813 4591
imp 6534 6535
imp 507 6536
= 5820 536
imp 5819 6538
imp 507 6539
all 6540
+ 4870 2942
= 6542 8
+ 4990 3342
= 6544 213
imp 6543 6545
imp 541 6546
all 6547
all 6548
+ 6406 96
= 6550 8
+ 55 6406
+ 6552 564
= 6553 213
imp 6551 6554
imp 541 6555
all 6556
all 6557
all 6558
spec 580 1248 593
spec 6559 543 6560
spec 6549 54 6561
spec 6541 2894 6562
spec 6537 111 6563
mp 507 6564 599
spec 5834 203 5846
mp 507 6566 599
mp 3099 6567 3128
mp 5806 6565 6568
mp 5778 6533 6569
mp 5747 6501 6570
mp 6428 6466 6571
mp 6367 6426 6572
= 147 6364
= 6348 6363
+ 496 6368
= 6296 6576
+ 6576 0
= 6297 6578
imp 735 6579
imp 6577 6580
= 6314 8
= 6315 11
imp 1877 6583
imp 6582 6584
all 6585
+ 250 203
+ 6587 249
+ 6588 2940
= 6589 8
+ 6589 20
= 6591 11
imp 183 6592
imp 6590 6593
all 6594
all 6595
spec 190 6348 413
spec 6596 147 6597
spec 6586 6363 6598
spec 6581 6364 6599
= 6296 0
+ 489 2890
+ 51 6602
+ 51 4307
+ 6603 6604
+ 6602 4307
= 6606 6362
+ 490 2908
+ 195 3977
+ 6608 6609
= 6610 6368
+ 51 6608
+ 51 6609
+ 6612 6613
= 6614 6373
imp 6611 6615
imp 795 6616
+ 511 2924
+ 508 3989
+ 6618 6619
= 6620 8
+ 51 6618
+ 51 6619
+ 6622 6623
= 6624 807
imp 6621 6625
imp 795 6626
all 6627
+ 528 2945
+ 525 4166
+ 6629 6630
= 6631 8
+ 51 6629
+ 51 6630
+ 6633 6634
= 6635 213
imp 6632 6636
imp 812 6637
all 6638
all 6639
* 1 6404
+ 6641 54
+ 4162 6642
+ 2925 6643
+ 1017 6644
+ 545 6645
+ 6646 96
= 6647 8
+ 51 6646
+ 6649 564
= 6650 213
imp 6648 6651
imp 812 6652
all 6653
all 6654
all 6655
spec 836 6602 837
spec 6656 4307 6657
spec 6640 1 6658
spec 6628 6362 6659
spec 6617 0 6660
mp 795 6661 843
= 6010 4704
+ 55 2908
+ 6664 4144
= 6665 4707
imp 6663 6666
imp 507 6667
+ 55 2924
+ 6669 4154
= 6670 536
imp 6018 6671
imp 507 6672
all 6673
+ 2945 4166
= 6675 8
+ 55 2945
+ 6677 4169
= 6678 213
imp 6676 6679
imp 541 6680
all 6681
all 6682
+ 6645 96
= 6684 8
+ 55 6645
+ 6686 564
= 6687 213
imp 6685 6688
imp 541 6689
all 6690
all 6691
all 6692
spec 580 2890 593
spec 6693 3968 6694
spec 6683 54 6695
spec 6674 4695 6696
spec 6668 8 6697
mp 507 6698 599
= 6038 4703
= 6040 4741
imp 6700 6701
imp 507 6702
= 6047 536
imp 6046 6704
imp 507 6705
all 6706
+ 2944 4165
= 6708 8
+ 2994 4211
= 6710 213
imp 6709 6711
imp 541 6712
all 6713
all 6714
+ 6644 96
= 6716 8
+ 55 6644
+ 6718 564
= 6719 213
imp 6717 6720
imp 541 6721
all 6722
all 6723
all 6724
spec 580 2889 593
spec 6725 3967 6726
spec 6715 54 6727
spec 6707 4694 6728
spec 6703 20 6729
mp 507 6730 599
= 6066 2026
= 6068 2029
imp 6732 6733
imp 507 6734
= 6075 536
imp 6074 6736
imp 507 6737
all 6738
+ 2943 4164
= 6740 8
+ 3040 4248
= 6742 213
imp 6741 6743
imp 541 6744
all 6745
all 6746
+ 6643 96
= 6748 8
+ 55 6643
+ 6750 564
= 6751 213
imp 6749 6752
imp 541 6753
all 6754
all 6755
all 6756
spec 580 2888 593
spec 6757 1005 6758
spec 6747 54 6759
spec 6739 2015 6760
spec 6735 96 6761
mp 507 6762 599
= 4083 1259
= 6090 2060
imp 6764 6765
imp 507 6766
= 6095 536
imp 4091 6768
imp 507 6769
all 6770
+ 2942 4163
= 6772 8
+ 3084 4284
= 6774 213
imp 6773 6775
imp 541 6776
all 6777
all 6778
+ 6642 96
= 6780 8
+ 55 6642
+ 6782 564
= 6783 213
imp 6781 6784
imp 541 6785
all 6786
all 6787
all 6788
spec 580 543 593
spec 6789 546 6790
spec 6779 54 6791
spec 6771 1248 6792
spec 6767 111 6793
mp 507 6794 599
spec 680 203 703
mp 604 6796 672
mp 507 6797 599
mp 4079 6795 6798
mp 6061 6763 6799
mp 6033 6731 6800
mp 6005 6699 6801
mp 6607 6662 6802
= 203 6604
= 6347 6603
+ 496 6608
= 6295 6806
= 202 0
+ 6806 0
= 6296 6809
imp 6808 6810
imp 6807 6811
= 6313 8
= 250 0
= 6314 11
imp 6814 6815
imp 6813 6816
all 6817
= 6588 8
+ 6588 20
= 6820 11
imp 183 6821
imp 6819 6822
all 6823
all 6824
spec 190 6347 413
spec 6825 203 6826
spec 6818 6603 6827
spec 6812 6604 6828
= 6295 0
+ 490 3174
+ 496 6831
+ 51 6832
+ 489 3398
+ 51 6834
+ 6833 6835
+ 6832 6834
= 6837 6602
+ 511 3186
+ 195 6839
+ 490 3409
+ 6840 6841
= 6842 6608
+ 51 6840
+ 51 6841
+ 6844 6845
= 6846 6612
imp 6843 6847
imp 795 6848
+ 528 3202
+ 508 6850
+ 511 3422
+ 6851 6852
= 6853 8
+ 51 6851
+ 51 6852
+ 6855 6856
= 6857 807
imp 6854 6858
imp 795 6859
all 6860
+ 2941 1
+ 2925 6862
+ 558 6863
+ 545 6864
+ 525 6865
+ 528 3436
+ 6866 6867
= 6868 8
+ 51 6866
+ 51 6867
+ 6870 6871
= 6872 213
imp 6869 6873
imp 812 6874
all 6875
all 6876
+ 6641 1
+ 4162 6878
+ 2920 6879
+ 1017 6880
+ 542 6881
+ 6882 96
= 6883 8
+ 51 6882
+ 6885 564
= 6886 213
imp 6884 6887
imp 812 6888
all 6889
all 6890
all 6891
spec 836 6832 837
spec 6892 6834 6893
spec 6877 1 6894
spec 6861 6602 6895
spec 6849 0 6896
mp 795 6897 843
+ 6831 3398
= 6899 2890
+ 6839 3409
= 6901 2908
+ 51 6839
+ 6903 5058
= 6904 6664
imp 6902 6905
imp 604 6906
+ 6850 3422
= 6908 8
+ 51 6850
+ 6910 5070
= 6911 536
imp 6909 6912
imp 604 6913
all 6914
+ 6865 3436
= 6916 8
+ 51 6865
+ 55 3436
+ 6918 6919
= 6920 213
imp 6917 6921
imp 623 6922
all 6923
all 6924
+ 6881 96
= 6926 8
+ 51 6881
+ 6928 637
= 6929 213
imp 6927 6930
imp 623 6931
all 6932
all 6933
all 6934
spec 653 6831 666
spec 6935 3398 6936
spec 6925 54 6937
spec 6915 2890 6938
spec 6907 8 6939
mp 604 6940 672
+ 3174 3172
= 6942 2889
+ 3186 3184
= 6944 2907
+ 55 3186
+ 6946 3465
= 6947 2975
imp 6945 6948
imp 507 6949
+ 3202 3198
= 6951 8
+ 55 3202
+ 6953 3474
= 6954 536
imp 6952 6955
imp 507 6956
all 6957
+ 6864 3215
= 6959 8
+ 55 6864
+ 6961 3482
= 6962 213
imp 6960 6963
imp 541 6964
all 6965
all 6966
+ 6880 96
= 6968 8
+ 55 6880
+ 6970 564
= 6971 213
imp 6969 6972
imp 541 6973
all 6974
all 6975
all 6976
spec 580 3174 593
spec 6977 3172 6978
spec 6967 54 6979
spec 6958 2889 6980
spec 6950 20 6981
mp 507 6982 599
+ 1006 544
= 6984 2888
+ 2172 560
= 6986 2906
+ 2175 563
= 6988 3021
imp 6987 6989
imp 604 6990
+ 3201 3197
= 6992 8
+ 3296 3295
= 6994 536
imp 6993 6995
imp 604 6996
all 6997
+ 6863 3214
= 6999 8
+ 51 6863
+ 7001 3305
= 7002 213
imp 7000 7003
imp 623 7004
all 7005
all 7006
+ 6879 96
= 7008 8
+ 51 6879
+ 7010 637
= 7011 213
imp 7009 7012
imp 623 7013
all 7014
all 7015
all 7016
spec 653 1006 666
spec 7017 544 7018
spec 7007 54 7019
spec 6998 2888 7020
spec 6991 96 7021
mp 604 7022 672
+ 766 543
= 7024 543
+ 2171 559
= 7026 559
+ 2214 636
= 7028 3066
imp 7027 7029
imp 507 7030
+ 3200 2921
= 7032 8
+ 3335 3334
= 7034 536
imp 7033 7035
imp 507 7036
all 7037
+ 6862 2942
= 7039 8
+ 55 6862
+ 7041 3342
= 7042 213
imp 7040 7043
imp 541 7044
all 7045
all 7046
+ 6878 96
= 7048 8
+ 55 6878
+ 7050 564
= 7051 213
imp 7049 7052
imp 541 7053
all 7054
all 7055
all 7056
spec 580 766 593
spec 7057 543 7058
spec 7047 54 7059
spec 7038 543 7060
spec 7031 111 7061
mp 507 7062 599
+ 845 674
= 7064 674
imp 604 7065
imp 795 7066
= 7064 807
imp 2439 7068
imp 795 7069
all 7070
= 7064 213
imp 2439 7072
imp 812 7073
all 7074
all 7075
+ 845 564
= 7077 213
imp 1096 7078
imp 812 7079
all 7080
all 7081
all 7082
spec 836 1 837
spec 7083 54 7084
spec 7076 1 7085
spec 7071 54 7086
spec 7067 203 7087
mp 795 7088 843
mp 604 7089 672
mp 7025 7063 7090
mp 6985 7023 7091
mp 6943 6983 7092
mp 6900 6941 7093
mp 6838 6898 7094
= 352 6835
= 117 6833
+ 496 6840
= 465 7098
+ 7098 0
= 6295 7100
imp 5234 7101
imp 7099 7102
= 6312 8
= 254 0
= 6313 11
imp 7105 7106
imp 7104 7107
all 7108
= 6587 8
+ 6587 20
= 7111 11
imp 183 7112
imp 7110 7113
all 7114
all 7115
spec 190 117 413
spec 7116 352 7117
spec 7109 6833 7118
spec 7103 6835 7119
= 465 0
+ 51 3892
+ 51 3845
+ 7122 7123
+ 3892 3845
= 7125 6832
+ 195 3187
+ 195 3412
+ 7127 7128
= 7129 6840
+ 51 7127
+ 51 7128
+ 7131 7132
= 7133 6844
imp 7130 7134
imp 795 7135
+ 508 3203
+ 508 3425
+ 7137 7138
= 7139 8
+ 51 7137
+ 51 7138
+ 7141 7142
= 7143 807
imp 7140 7144
imp 795 7145
all 7146
+ 542 6864
+ 525 7148
+ 2920 6862
+ 558 7150
+ 545 7151
+ 525 7152
+ 7149 7153
= 7154 8
+ 51 7149
+ 51 7153
+ 7156 7157
= 7158 213
imp 7155 7159
imp 812 7160
all 7161
all 7162
+ 558 6880
+ 542 7164
+ 7165 96
= 7166 8
+ 51 7165
+ 7168 564
= 7169 213
imp 7167 7170
imp 812 7171
all 7172
all 7173
all 7174
spec 836 3892 837
spec 7175 3845 7176
spec 7163 1 7177
spec 7147 6832 7178
spec 7136 0 7179
mp 795 7180 843
+ 3175 3400
= 7182 6831
+ 3187 3412
= 7184 6839
+ 3191 3416
= 7186 6903
imp 7185 7187
imp 795 7188
+ 3203 3425
= 7190 8
+ 3207 3429
= 7192 807
imp 7191 7193
imp 795 7194
all 7195
+ 7148 7152
= 7197 8
+ 51 7148
+ 51 7152
+ 7199 7200
= 7201 213
imp 7198 7202
imp 812 7203
all 7204
all 7205
+ 7164 96
= 7207 8
+ 51 7164
+ 7209 564
= 7210 213
imp 7208 7211
imp 812 7212
all 7213
all 7214
all 7215
spec 836 3175 837
spec 7216 3400 7217
spec 7206 1 7218
spec 7196 6831 7219
spec 7189 8 7220
mp 795 7221 843
+ 3174 3399
= 7223 3174
+ 3186 3411
= 7225 3186
+ 3246 3466
= 7227 6946
imp 7226 7228
imp 604 7229
+ 3202 3424
= 7231 8
+ 3255 3475
= 7233 536
imp 7232 7234
imp 604 7235
all 7236
+ 6864 7151
= 7238 8
+ 51 6864
+ 55 7151
+ 7240 7241
= 7242 213
imp 7239 7243
imp 623 7244
all 7245
all 7246
+ 51 6880
+ 7248 637
= 7249 213
imp 6969 7250
imp 623 7251
all 7252
all 7253
all 7254
spec 653 3174 666
spec 7255 3399 7256
spec 7247 54 7257
spec 7237 3174 7258
spec 7230 20 7259
mp 604 7260 672
+ 1006 767
= 7262 1006
+ 2172 3410
= 7264 2172
+ 2175 3504
= 7266 2175
imp 7265 7267
imp 795 7268
+ 3201 3423
= 7270 8
+ 3296 3512
= 7272 807
imp 7271 7273
imp 795 7274
all 7275
+ 6863 7150
= 7277 8
+ 51 7150
+ 7001 7279
= 7280 213
imp 7278 7281
imp 812 7282
all 7283
all 7284
+ 7010 564
= 7286 213
imp 7009 7287
imp 812 7288
all 7289
all 7290
all 7291
spec 836 1006 837
spec 7292 767 7293
spec 7285 1 7294
spec 7276 1006 7295
spec 7269 96 7296
mp 795 7297 843
+ 766 766
= 7299 766
+ 2171 2171
= 7301 2171
+ 2214 3527
= 7303 2214
imp 7302 7304
imp 507 7305
+ 3200 3200
= 7307 8
+ 3335 3533
= 7309 536
imp 7308 7310
imp 507 7311
all 7312
+ 6862 6862
= 7314 8
+ 51 6862
+ 7041 7316
= 7317 213
imp 7315 7318
imp 541 7319
all 7320
all 7321
spec 7057 766 7058
spec 7322 54 7323
spec 7313 766 7324
spec 7306 111 7325
mp 507 7326 599
+ 845 845
= 7328 845
imp 795 7329
imp 795 7330
= 7328 807
imp 1085 7332
imp 795 7333
all 7334
= 7328 213
imp 1085 7336
imp 812 7337
all 7338
all 7339
spec 7083 1 7084
spec 7340 1 7341
spec 7335 1 7342
spec 7331 203 7343
mp 795 7344 843
mp 795 7345 843
mp 7300 7327 7346
mp 7263 7298 7347
mp 7224 7261 7348
mp 7183 7222 7349
mp 7126 7181 7350
= 20 7123
= 111 7122
+ 496 7127
= 203 7354
+ 7354 0
= 465 7356
imp 1122 7357
imp 7355 7358
= 6312 11
imp 3367 7360
imp 4313 7361
all 7362
spec 4324 20 4325
spec 7363 7122 7364
spec 7359 7123 7365
= 0 7354
= 7354 0
+ 1 3892
+ 1 7127
= 7370 5
= 7127 0
+ 1 3187
= 7373 5
= 3187 0
+ 1 3186
= 7376 5
= 3186 0
+ 1 2172
= 7379 5
= 2172 0
+ 203 2171
= 7382 283
= 2171 0
= 2171 2
spec 52 203 413
refl 766
law 7387
subst 7385 542 1 7386 7388
subst 7384 794 1 938 7389
refl 3912
law 7391
subst 7383 766 1 7390 7392
+ 0 2171
= 2172 7394
refl 1006
law 7396
subst 7395 528 111 4353 7397
subst 7381 3912 4349 7393 7398
subst 7381 4349 111 4351 7399
refl 3905
law 7401
subst 7380 1006 111 7400 7402
+ 0 2172
= 3186 7404
refl 3174
law 7406
subst 7405 508 1 3803 7407
subst 7378 3905 4331 7403 7408
subst 7378 4331 111 4332 7409
refl 3901
law 7411
subst 7377 3174 111 7410 7412
+ 0 3186
= 3187 7414
refl 3175
law 7416
subst 7415 195 1 944 7417
subst 7375 3901 4331 7413 7418
subst 7375 4331 111 4332 7419
refl 3897
law 7421
subst 7374 3175 111 7420 7422
+ 0 3187
= 7127 7424
refl 3892
law 7426
subst 7425 496 1 954 7427
subst 7372 3897 4331 7423 7428
subst 7372 4331 111 4332 7429
refl 7369
law 7431
subst 7371 3892 111 7430 7432
+ 0 7127
= 7354 7434
refl 7122
law 7436
subst 7435 51 1 1174 7437
subst 7368 7369 4331 7433 7438
subst 7368 4331 111 4332 7439
subst 7367 7122 111 7440 7437
mp 7353 7366 7441
+ 496 7128
= 0 7443
= 7443 0
+ 1 3845
+ 1 7128
= 7447 5
= 7128 0
+ 1 3412
= 7450 5
= 3412 0
+ 96 3411
= 7453 97
= 3411 0
+ 1 3410
= 7456 5
= 3410 0
+ 1 2171
= 7459 5
refl 3789
law 7461
subst 7460 766 1 7390 7462
= 3410 7394
refl 767
law 7465
subst 7464 525 1 3793 7466
subst 7458 3789 794 7463 7467
subst 7458 794 1 938 7468
refl 3857
law 7470
subst 7457 767 1 7469 7471
+ 0 3410
= 3411 7473
refl 3399
law 7475
subst 7474 508 1 3803 7476
subst 7455 3857 794 7472 7477
subst 7455 794 1 938 7478
refl 3853
law 7480
subst 7454 3399 1 7479 7481
+ 0 3411
= 3412 7483
refl 3400
law 7485
subst 7484 490 20 1154 7486
subst 7452 3853 1150 7482 7487
subst 7452 1150 20 1152 7488
refl 3849
law 7490
subst 7451 3400 20 7489 7491
+ 0 3412
= 7128 7493
refl 3845
law 7495
subst 7494 496 1 954 7496
subst 7449 3849 1140 7492 7497
subst 7449 1140 20 1141 7498
refl 7446
law 7500
subst 7448 3845 20 7499 7501
+ 0 7128
= 7443 7503
refl 7123
law 7505
subst 7504 51 1 1174 7506
subst 7445 7446 1140 7502 7507
subst 7445 1140 20 1141 7508
subst 7444 7123 20 7509 7506
mp 7352 7442 7510
subst 7121 7124 6833 7351 7511
mp 7097 7120 7512
+ 51 3559
+ 51 4400
+ 7514 7515
+ 3559 4400
= 7517 6834
+ 195 3409
+ 490 4141
+ 7519 7520
= 7521 6841
+ 51 7519
+ 51 7520
+ 7523 7524
= 7525 6845
imp 7522 7526
imp 795 7527
+ 508 3422
+ 511 4151
+ 7529 7530
= 7531 8
+ 51 7529
+ 51 7530
+ 7533 7534
= 7535 807
imp 7532 7536
imp 795 7537
all 7538
+ 525 3436
+ 542 7151
+ 528 7541
+ 7540 7542
= 7543 8
+ 51 7540
+ 51 7542
+ 7545 7546
= 7547 213
imp 7544 7548
imp 812 7549
all 7550
all 7551
+ 2941 6642
+ 2925 7553
+ 558 7554
+ 542 7555
+ 7556 96
= 7557 8
+ 51 7556
+ 7559 564
= 7560 213
imp 7558 7561
imp 812 7562
all 7563
all 7564
all 7565
spec 836 3559 837
spec 7566 4400 7567
spec 7552 1 7568
spec 7539 6834 7569
spec 7528 0 7570
mp 795 7571 843
= 5395 3409
= 5397 5058
imp 7573 7574
imp 604 7575
= 5404 536
imp 5403 7577
imp 604 7578
all 7579
+ 3436 7541
= 7581 8
+ 55 7541
+ 3439 7583
= 7584 213
imp 7582 7585
imp 623 7586
all 7587
all 7588
+ 7555 96
= 7590 8
+ 51 7555
+ 7592 637
= 7593 213
imp 7591 7594
imp 623 7595
all 7596
all 7597
all 7598
spec 653 3398 666
spec 7599 4132 7600
spec 7589 54 7601
spec 7580 3398 7602
spec 7576 8 7603
mp 604 7604 672
= 3463 3184
= 5427 3465
imp 7606 7607
imp 795 7608
= 5432 807
imp 3473 7610
imp 795 7611
all 7612
+ 3215 7151
= 7614 8
+ 51 7151
+ 3482 7616
= 7617 213
imp 7615 7618
imp 812 7619
all 7620
all 7621
+ 7554 96
= 7623 8
+ 51 7554
+ 7625 564
= 7626 213
imp 7624 7627
imp 812 7628
all 7629
all 7630
all 7631
spec 836 3172 837
spec 7632 3399 7633
spec 7622 1 7634
spec 7613 3172 7635
spec 7609 20 7636
mp 795 7637 843
= 3502 560
= 3505 563
imp 7639 7640
imp 507 7641
= 3513 536
imp 3511 7643
imp 507 7644
all 7645
+ 3214 7150
= 7647 8
+ 3305 7279
= 7649 213
imp 7648 7650
imp 541 7651
all 7652
all 7653
+ 7553 96
= 7655 8
+ 55 7553
+ 7657 564
= 7658 213
imp 7656 7659
imp 541 7660
all 7661
all 7662
all 7663
spec 580 544 593
spec 7664 767 7665
spec 7654 54 7666
spec 7646 544 7667
spec 7642 96 7668
mp 507 7669 599
= 3325 559
= 3528 636
imp 7671 7672
imp 795 7673
= 3534 807
imp 3333 7675
imp 795 7676
all 7677
+ 2942 6862
= 7679 8
+ 3342 7316
= 7681 213
imp 7680 7682
imp 812 7683
all 7684
all 7685
+ 51 6642
+ 7687 564
= 7688 213
imp 6781 7689
imp 812 7690
all 7691
all 7692
all 7693
spec 836 543 837
spec 7694 766 7695
spec 7686 1 7696
spec 7678 543 7697
spec 7674 111 7698
mp 795 7699 843
spec 849 203 869
mp 795 7701 843
mp 507 7702 599
mp 3320 7700 7703
mp 3497 7670 7704
mp 3456 7638 7705
mp 5390 7605 7706
mp 7518 7572 7707
= 8 7515
= 288 7514
+ 496 7519
= 275 7711
+ 7711 0
= 1566 7713
imp 183 7714
imp 7712 7715
= 254 11
imp 1122 7717
imp 3569 7718
all 7719
= 248 8
+ 248 20
= 7722 11
imp 183 7723
imp 7721 7724
all 7725
all 7726
spec 190 288 413
spec 7727 8 7728
spec 7720 7514 7729
spec 7716 7515 7730
= 275 0
= 3734 0
+ 51 3728
+ 51 3773
+ 7734 7735
+ 3728 3773
= 7737 3559
+ 195 3605
+ 6369 7739
= 7740 7519
+ 51 6369
+ 51 7739
+ 7742 7743
= 7744 7523
imp 7741 7745
imp 795 7746
+ 508 3618
+ 6381 7748
= 7749 8
+ 51 6381
+ 51 7748
+ 7751 7752
= 7753 807
imp 7750 7754
imp 795 7755
all 7756
+ 1017 7150
+ 542 7758
+ 525 7759
+ 6393 7760
= 7761 8
+ 51 6393
+ 51 7760
+ 7763 7764
= 7765 213
imp 7762 7766
imp 812 7767
all 7768
all 7769
+ 2920 7553
+ 558 7771
+ 542 7772
+ 7773 96
= 7774 8
+ 51 7773
+ 7776 564
= 7777 213
imp 7775 7778
imp 812 7779
all 7780
all 7781
all 7782
spec 836 3728 837
spec 7783 3773 7784
spec 7770 1 7785
spec 7757 3559 7786
spec 7747 0 7787
mp 795 7788 843
= 3606 3409
= 3610 3415
imp 7790 7791
imp 795 7792
= 3623 807
imp 3620 7794
imp 795 7795
all 7796
+ 3630 7759
= 7798 8
+ 51 7759
+ 3633 7800
= 7801 213
imp 7799 7802
imp 812 7803
all 7804
all 7805
+ 7772 96
= 7807 8
+ 51 7772
+ 7809 564
= 7810 213
imp 7808 7811
imp 812 7812
all 7813
all 7814
all 7815
spec 836 3591 837
spec 7816 3593 7817
spec 7806 1 7818
spec 7797 3398 7819
spec 7793 8 7820
mp 795 7821 843
= 3657 3184
= 3661 3465
imp 7823 7824
imp 795 7825
= 3670 807
imp 3667 7827
imp 795 7828
all 7829
+ 3629 7758
= 7831 8
+ 51 7758
+ 3678 7833
= 7834 213
imp 7832 7835
imp 812 7836
all 7837
all 7838
+ 7771 96
= 7840 8
+ 51 7771
+ 7842 564
= 7843 213
imp 7841 7844
imp 812 7845
all 7846
all 7847
all 7848
spec 836 3590 837
spec 7849 3592 7850
spec 7839 1 7851
spec 7830 3172 7852
spec 7826 20 7853
mp 795 7854 843
= 3696 563
imp 7639 7856
imp 604 7857
= 3703 536
imp 3511 7859
imp 604 7860
all 7861
+ 55 7150
+ 3709 7863
= 7864 213
imp 7648 7865
imp 623 7866
all 7867
all 7868
+ 51 7553
+ 7870 637
= 7871 213
imp 7656 7872
imp 623 7873
all 7874
all 7875
all 7876
spec 653 544 666
spec 7877 767 7878
spec 7869 54 7879
spec 7862 544 7880
spec 7858 96 7881
mp 604 7882 672
mp 3497 7883 7704
mp 3650 7855 7884
mp 3595 7822 7885
mp 7738 7789 7886
= 96 7735
= 54 7734
+ 496 6369
= 54 7890
+ 7890 0
= 3734 7892
imp 3367 7893
imp 7891 7894
= 581 11
imp 3373 7896
imp 883 7897
all 7898
spec 889 96 890
spec 7899 7734 7900
spec 7895 7735 7901
spec 898 3728 900
= 54 3591
spec 904 3591 910
= 54 3590
spec 914 3590 920
= 54 544
spec 3750 544 3756
= 54 543
spec 3759 543 3765
= 54 3760
imp 895 7912
+ 2920 0
= 8 7914
imp 88 7915
all 7916
spec 200 203 413
spec 7917 54 7918
spec 7913 54 7919
mp 912 7920 923
mp 7910 7911 7921
mp 7908 7909 7922
mp 7906 7907 7923
mp 7904 7905 7924
mp 3729 7903 7925
mp 7889 7902 7926
+ 496 7739
= 0 7928
= 7928 0
+ 1 3773
+ 1 7739
= 7932 5
= 7739 0
+ 1 3605
= 7935 5
= 3605 0
+ 1 3604
= 7938 5
= 3604 0
+ 111 3410
= 7941 112
refl 3785
law 7943
subst 7942 767 1 7469 7944
= 3604 7473
refl 3592
law 7947
subst 7946 511 96 3918 7948
subst 7940 3785 3908 7945 7949
subst 7940 3908 96 3910 7950
refl 3781
law 7952
subst 7939 3592 96 7951 7953
+ 0 3604
= 3605 7955
refl 3593
law 7957
subst 7956 195 1 944 7958
subst 7937 3781 1095 7954 7959
subst 7937 1095 96 3895 7960
refl 3777
law 7962
subst 7936 3593 96 7961 7963
+ 0 3605
= 7739 7965
refl 3773
law 7967
subst 7966 496 1 954 7968
subst 7934 3777 1095 7964 7969
subst 7934 1095 96 3895 7970
refl 7931
law 7972
subst 7933 3773 96 7971 7973
+ 0 7739
= 7928 7975
refl 7735
law 7977
subst 7976 51 1 1174 7978
subst 7930 7931 1095 7974 7979
subst 7930 1095 96 3895 7980
subst 7929 7735 96 7981 7978
mp 7888 7927 7982
subst 7733 7736 7514 7887 7983
spec 193 96 413
subst 7732 691 7514 7984 7985
mp 7710 7731 7986
+ 496 7520
= 0 7988
= 7988 0
+ 1 4400
+ 1 7520
= 7992 5
= 7520 0
+ 20 4141
= 7995 28
= 4141 0
+ 1 3411
= 7998 5
refl 4408
law 8000
subst 7999 3399 1 7479 8001
= 4141 7483
refl 4132
law 8004
subst 8003 195 1 944 8005
subst 7997 4408 794 8002 8006
subst 7997 794 1 938 8007
refl 4404
law 8009
subst 7996 4132 1 8008 8010
+ 0 4141
= 7520 8012
refl 4400
law 8014
subst 8013 489 8 1201 8015
subst 7994 4404 1191 8011 8016
subst 7994 1191 8 1193 8017
refl 7991
law 8019
subst 7993 4400 8 8018 8020
+ 0 7520
= 7988 8022
refl 7515
law 8024
subst 8023 51 1 1174 8025
subst 7990 7991 1185 8021 8026
subst 7990 1185 8 1186 8027
subst 7989 7515 8 8028 8025
mp 7709 7987 8029
subst 5234 7516 6835 7708 8030
mp 7096 7513 8031
subst 6830 6836 6603 7095 8032
mp 6805 6829 8033
+ 496 6609
= 0 8035
= 8035 0
spec 6 203 413
+ 1 4307
+ 1 6609
= 8040 5
= 6609 0
+ 1 3977
= 8043 5
= 3977 0
+ 1 3976
= 8046 5
= 3976 0
+ 1 1019
= 8049 5
= 1019 0
+ 1 1018
= 8052 5
= 1018 0
+ 203 1
add0 203
law 8056
= 1018 2
spec 56 203 413
refl 546
law 8060
subst 8058 545 203 8059 8061
subst 8054 8055 203 8057 8062
refl 4346
law 8064
subst 8053 546 203 8063 8065
+ 0 1018
= 1019 8067
refl 1005
law 8069
subst 8068 525 1 3793 8070
subst 8051 4346 654 8066 8071
subst 8051 654 203 8038 8072
refl 4342
law 8074
subst 8050 1005 203 8073 8075
+ 0 1019
= 3976 8077
refl 3967
law 8079
subst 8078 508 1 3803 8080
subst 8048 4342 654 8076 8081
subst 8048 654 203 8038 8082
refl 4338
law 8084
subst 8047 3967 203 8083 8085
+ 0 3976
= 3977 8087
refl 3968
law 8089
subst 8088 195 1 944 8090
subst 8045 4338 654 8086 8091
subst 8045 654 203 8038 8092
refl 4334
law 8094
subst 8044 3968 203 8093 8095
+ 0 3977
= 6609 8097
refl 4307
law 8099
subst 8098 496 1 954 8100
subst 8042 4334 654 8096 8101
subst 8042 654 203 8038 8102
refl 8039
law 8104
subst 8041 4307 203 8103 8105
+ 0 6609
= 8035 8107
refl 6604
law 8109
subst 8108 51 1 1174 8110
subst 8037 8039 654 8106 8111
subst 8037 654 203 8038 8112
subst 8036 6604 203 8113 8110
mp 6804 8034 8114
subst 6601 6605 6363 6803 8115
mp 6575 6600 8116
+ 496 4132
+ 55 8118
+ 7734 8119
+ 3728 8118
= 8121 3728
+ 195 4141
+ 6369 8123
= 8124 6369
+ 55 8123
+ 7742 8126
= 8127 6374
imp 8125 8128
imp 604 8129
+ 508 4151
+ 6381 8131
= 8132 8
+ 55 8131
+ 7751 8134
= 8135 536
imp 8133 8136
imp 604 8137
all 8138
+ 525 7541
+ 6393 8140
= 8141 8
+ 55 8140
+ 7763 8143
= 8144 213
imp 8142 8145
imp 623 8146
all 8147
all 8148
+ 7776 637
= 8150 213
imp 7775 8151
imp 623 8152
all 8153
all 8154
all 8155
spec 653 3728 666
spec 8156 8118 8157
spec 8149 54 8158
spec 8139 3728 8159
spec 8130 0 8160
mp 604 8161 672
+ 3591 4132
= 8163 3591
+ 3603 4141
= 8165 3603
+ 3608 4459
= 8167 3608
imp 8166 8168
imp 795 8169
+ 3616 4151
= 8171 8
+ 3621 4472
= 8173 807
imp 8172 8174
imp 795 8175
all 8176
+ 3630 7541
= 8178 8
+ 51 7541
+ 3633 8180
= 8181 213
imp 8179 8182
imp 812 8183
all 8184
all 8185
spec 7816 4132 7817
spec 8186 1 8187
spec 8177 3591 8188
spec 8170 8 8189
mp 795 8190 843
= 5903 3602
+ 3659 4194
= 8193 3659
imp 8192 8194
imp 795 8195
+ 3668 4202
= 8197 807
imp 5911 8198
imp 795 8199
all 8200
+ 3629 7151
= 8202 8
+ 3678 7616
= 8204 213
imp 8203 8205
imp 812 8206
all 8207
all 8208
spec 7849 3399 7850
spec 8209 1 8210
spec 8201 3590 8211
spec 8196 20 8212
mp 795 8213 843
= 5927 778
imp 7639 8215
imp 795 8216
= 5932 807
imp 3511 8218
imp 795 8219
all 8220
+ 3709 7279
= 8222 213
imp 7648 8223
imp 812 8224
all 8225
all 8226
+ 7870 564
= 8228 213
imp 7656 8229
imp 812 8230
all 8231
all 8232
all 8233
spec 836 544 837
spec 8234 767 8235
spec 8227 1 8236
spec 8221 544 8237
spec 8217 96 8238
mp 795 8239 843
mp 3497 8240 7704
mp 5898 8214 8241
mp 8164 8191 8242
mp 8122 8162 8243
= 0 8119
= 736 7892
imp 88 8246
imp 7891 8247
spec 888 7734 891
spec 8248 8119 8249
mp 7889 8250 7926
+ 489 8123
= 0 8252
= 8252 0
+ 0 8118
+ 8 8123
= 8256 11
= 8123 0
+ 1 4132
+ 1 4141
= 8260 5
refl 8259
law 8262
subst 8261 4132 1 8008 8263
= 8123 8012
refl 8118
law 8266
subst 8265 496 1 954 8267
subst 8258 8259 794 8264 8268
subst 8258 794 1 938 8269
refl 8255
law 8271
subst 8257 8118 1 8270 8272
+ 0 8123
= 8252 8274
refl 8119
law 8276
subst 8275 55 0 965 8277
subst 8254 8255 2 8273 8278
subst 8254 2 0 932 8279
subst 8253 8119 0 8280 8277
mp 8245 8251 8281
subst 737 8120 6364 8244 8282
subst 735 192 6364 8283 974
mp 6574 8117 8284
subst 6361 6365 6359 6573 8285
refl 6349
law 8287
subst 6360 6349 6359 8286 8288
+ 51 8118
+ 6359 8290
+ 4661 8118
= 8292 4661
+ 6371 8123
= 8294 6371
+ 51 8123
+ 6376 8296
= 8297 6376
imp 8295 8298
imp 507 8299
+ 511 4468
+ 8301 8131
= 8302 8
+ 55 8301
+ 51 8131
+ 8304 8305
= 8306 536
imp 8303 8307
imp 507 8308
all 8309
+ 528 4482
+ 8311 8140
= 8312 8
+ 55 8311
+ 51 8140
+ 8314 8315
= 8316 213
imp 8313 8317
imp 541 8318
all 8319
all 8320
+ 6405 2870
+ 4162 8322
+ 2925 8323
+ 1017 8324
+ 545 8325
+ 8326 96
= 8327 8
+ 55 8326
+ 8329 564
= 8330 213
imp 8328 8331
imp 541 8332
all 8333
all 8334
all 8335
spec 580 4661 593
spec 8336 8118 8337
spec 8321 54 8338
spec 8310 4661 8339
spec 8300 0 8340
mp 507 8341 599
= 4456 4455
= 4460 4458
imp 8343 8344
imp 507 8345
= 4473 536
imp 4470 8347
imp 507 8348
all 8349
+ 4482 7541
= 8351 8
+ 4485 8180
= 8353 213
imp 8352 8354
imp 541 8355
all 8356
all 8357
+ 8325 96
= 8359 8
+ 55 8325
+ 8361 564
= 8362 213
imp 8360 8363
imp 541 8364
all 8365
all 8366
all 8367
spec 580 2897 593
spec 8368 4132 8369
spec 8358 54 8370
spec 8350 2897 8371
spec 8346 8 8372
mp 507 8373 599
= 4507 4454
= 4510 4509
imp 8375 8376
imp 507 8377
= 4518 536
imp 4516 8379
imp 507 8380
all 8381
+ 4481 7151
= 8383 8
+ 4526 7616
= 8385 213
imp 8384 8386
imp 541 8387
all 8388
all 8389
+ 8324 96
= 8391 8
+ 55 8324
+ 8393 564
= 8394 213
imp 8392 8395
imp 541 8396
all 8397
all 8398
all 8399
spec 580 2896 593
spec 8400 3399 8401
spec 8390 54 8402
spec 8382 2896 8403
spec 8378 20 8404
mp 507 8405 599
= 4548 4453
= 4551 4550
imp 8407 8408
imp 507 8409
= 4559 536
imp 4557 8411
imp 507 8412
all 8413
+ 4480 7150
= 8415 8
+ 4567 7279
= 8417 213
imp 8416 8418
imp 541 8419
all 8420
all 8421
+ 8323 96
= 8423 8
+ 55 8323
+ 8425 564
= 8426 213
imp 8424 8427
imp 541 8428
all 8429
all 8430
all 8431
spec 580 2895 593
spec 8432 767 8433
spec 8422 54 8434
spec 8414 2895 8435
spec 8410 96 8436
mp 507 8437 599
= 4589 4452
= 4592 4591
imp 8439 8440
imp 507 8441
= 4600 536
imp 4598 8443
imp 507 8444
all 8445
+ 4479 6862
= 8447 8
+ 4608 7316
= 8449 213
imp 8448 8450
imp 541 8451
all 8452
all 8453
+ 8322 96
= 8455 8
+ 55 8322
+ 8457 564
= 8458 213
imp 8456 8459
imp 541 8460
all 8461
all 8462
all 8463
spec 580 2894 593
spec 8464 766 8465
spec 8454 54 8466
spec 8446 2894 8467
spec 8442 111 8468
mp 507 8469 599
spec 4627 203 4650
mp 507 8471 599
mp 4623 8472 4653
mp 4584 8470 8473
mp 4543 8438 8474
mp 4502 8406 8475
mp 4446 8374 8476
mp 8293 8342 8477
= 1 8290
= 6350 6359
+ 489 6371
= 6285 8481
+ 8481 0
= 6357 8483
imp 2080 8484
imp 8482 8485
= 6310 8
+ 6310 1
= 8488 11
imp 2080 8489
imp 8487 8490
all 8491
= 6334 8
+ 6334 20
= 8494 11
imp 183 8495
imp 8493 8496
all 8497
all 8498
spec 190 6350 413
spec 8499 1 8500
spec 8492 6359 8501
spec 8486 8290 8502
= 6285 0
+ 54 6293
+ 54 6284
= 8506 0
+ 55 6362
+ 7734 8508
+ 3728 6362
= 8510 4661
+ 6369 6368
= 8512 6371
+ 55 6368
+ 7742 8514
= 8515 6376
imp 8513 8516
imp 604 8517
+ 6381 6380
= 8519 8
+ 55 6380
+ 7751 8521
= 8522 536
imp 8520 8523
imp 604 8524
all 8525
+ 6393 6392
= 8527 8
+ 55 6392
+ 7763 8529
= 8530 213
imp 8528 8531
imp 623 8532
all 8533
all 8534
spec 8156 6362 8157
spec 8535 54 8536
spec 8526 4661 8537
spec 8518 0 8538
mp 604 8539 672
= 4705 4455
= 4708 4458
imp 8541 8542
imp 604 8543
= 4719 536
imp 4717 8545
imp 604 8546
all 8547
+ 3630 6391
= 8549 8
+ 3633 6444
= 8551 213
imp 8550 8552
imp 623 8553
all 8554
all 8555
+ 7809 637
= 8557 213
imp 7808 8558
imp 623 8559
all 8560
all 8561
all 8562
spec 653 3591 666
spec 8563 4695 8564
spec 8556 54 8565
spec 8548 2897 8566
spec 8544 8 8567
mp 604 8568 672
= 4739 4454
= 4742 4509
imp 8570 8571
imp 604 8572
= 4750 536
imp 4748 8574
imp 604 8575
all 8576
+ 3629 4872
= 8578 8
+ 3678 6479
= 8580 213
imp 8579 8581
imp 623 8582
all 8583
all 8584
+ 7842 637
= 8586 213
imp 7841 8587
imp 623 8588
all 8589
all 8590
all 8591
spec 653 3590 666
spec 8592 4694 8593
spec 8585 54 8594
spec 8577 2896 8595
spec 8573 20 8596
mp 604 8597 672
= 4777 4453
= 4779 4550
imp 8599 8600
imp 604 8601
= 4787 536
imp 4785 8603
imp 604 8604
all 8605
+ 3214 4871
= 8607 8
+ 3709 4954
= 8609 213
imp 8608 8610
imp 623 8611
all 8612
all 8613
spec 7877 2015 7878
spec 8614 54 8615
spec 8606 2895 8616
spec 8602 96 8617
mp 604 8618 672
= 3064 4452
= 4802 4591
imp 8620 8621
imp 604 8622
= 4808 536
imp 3073 8624
imp 604 8625
all 8626
+ 2942 4870
= 8628 8
+ 3342 4990
= 8630 213
imp 8629 8631
imp 623 8632
all 8633
all 8634
+ 7687 637
= 8636 213
imp 6781 8637
imp 623 8638
all 8639
all 8640
all 8641
spec 653 543 666
spec 8642 1248 8643
spec 8635 54 8644
spec 8627 2894 8645
spec 8623 111 8646
mp 604 8647 672
spec 3104 203 3117
mp 604 8649 672
mp 3099 8650 3128
mp 3057 8648 8651
mp 4772 8619 8652
mp 4733 8598 8653
mp 4697 8569 8654
mp 8511 8540 8655
= 6293 8508
= 6284 0
= 8506 7892
imp 8658 8659
imp 7891 8660
= 6309 0
+ 54 6309
= 8663 11
imp 8662 8664
imp 883 8665
all 8666
spec 889 6293 890
spec 8667 7734 8668
spec 8661 8508 8669
mp 7889 8670 7926
+ 496 4695
+ 55 8672
+ 8673 7515
+ 8672 4400
= 8675 6362
+ 195 4704
+ 8677 7520
= 8678 6368
+ 55 8677
+ 8680 7524
= 8681 8514
imp 8679 8682
imp 507 8683
+ 508 4715
+ 8685 7530
= 8686 8
+ 55 8685
+ 8688 7534
= 8689 536
imp 8687 8690
imp 507 8691
all 8692
+ 525 6391
+ 8694 7542
= 8695 8
+ 55 8694
+ 8697 7546
= 8698 213
imp 8696 8699
imp 541 8700
all 8701
all 8702
+ 542 6409
+ 8704 96
= 8705 8
+ 55 8704
+ 8707 564
= 8708 213
imp 8706 8709
imp 541 8710
all 8711
all 8712
all 8713
spec 580 8672 593
spec 8714 4400 8715
spec 8703 54 8716
spec 8693 6362 8717
spec 8684 0 8718
mp 507 8719 599
+ 4695 4132
= 8721 4695
+ 4704 4141
= 8723 4704
+ 51 4704
+ 8725 4145
= 8726 4707
imp 8724 8727
imp 604 8728
+ 4715 4151
= 8730 8
+ 51 4715
+ 8732 4155
= 8733 536
imp 8731 8734
imp 604 8735
all 8736
+ 6391 7541
= 8738 8
+ 51 6391
+ 8740 7583
= 8741 213
imp 8739 8742
imp 623 8743
all 8744
all 8745
+ 51 6409
+ 8747 637
= 8748 213
imp 6452 8749
imp 623 8750
all 8751
all 8752
all 8753
spec 653 4695 666
spec 8754 4132 8755
spec 8746 54 8756
spec 8737 4695 8757
spec 8729 8 8758
mp 604 8759 672
= 4899 4703
+ 4741 4194
= 8762 4741
imp 8761 8763
imp 507 8764
+ 4749 4202
= 8766 536
imp 4908 8767
imp 507 8768
all 8769
+ 4872 7151
= 8771 8
+ 6479 7616
= 8773 213
imp 8772 8774
imp 541 8775
all 8776
all 8777
spec 6495 3399 6496
spec 8778 54 8779
spec 8770 4694 8780
spec 8765 20 8781
mp 507 8782 599
= 4937 2026
= 4939 2029
imp 8784 8785
imp 507 8786
= 4946 536
imp 4945 8788
imp 507 8789
all 8790
+ 4871 7150
= 8792 8
+ 4954 7279
= 8794 213
imp 8793 8795
imp 541 8796
all 8797
all 8798
spec 6527 767 6528
spec 8799 54 8800
spec 8791 2015 8801
spec 8787 96 8802
mp 507 8803 599
= 4973 1259
= 4975 2060
imp 8805 8806
imp 507 8807
= 4982 536
imp 4981 8809
imp 507 8810
all 8811
+ 4870 6862
= 8813 8
+ 4990 7316
= 8815 213
imp 8814 8816
imp 541 8817
all 8818
all 8819
spec 6559 766 6560
spec 8820 54 8821
spec 8812 1248 8822
spec 8808 111 8823
mp 507 8824 599
spec 1322 203 1342
mp 507 8826 599
mp 507 8827 599
mp 4969 8825 8828
mp 4933 8804 8829
mp 4893 8783 8830
mp 8722 8760 8831
mp 8676 8720 8832
= 6292 8673
+ 489 8677
= 6283 8835
+ 8835 0
= 6284 8837
imp 183 8838
imp 8836 8839
= 6308 8
= 6309 11
imp 1122 8842
imp 8841 8843
all 8844
= 6332 8
+ 6332 20
= 8847 11
imp 183 8848
imp 8846 8849
all 8850
all 8851
spec 190 6292 413
spec 8852 8 8853
spec 8845 8673 8854
spec 8840 7515 8855
= 6283 0
+ 511 547
+ 195 8858
+ 496 8859
+ 51 8860
+ 496 5712
+ 55 8862
+ 8861 8863
+ 8860 8862
= 8865 8672
+ 528 5052
+ 508 8867
+ 195 8868
+ 195 5720
+ 8869 8870
= 8871 8677
+ 51 8869
+ 55 8870
+ 8873 8874
= 8875 8680
imp 8872 8876
imp 604 8877
+ 545 5064
+ 525 8879
+ 508 8880
+ 508 5729
+ 8881 8882
= 8883 8
+ 51 8881
+ 55 8882
+ 8885 8886
= 8887 536
imp 8884 8888
imp 604 8889
all 8890
+ 1017 5077
+ 542 8892
+ 525 8893
+ 545 3629
+ 525 8895
+ 8894 8896
= 8897 8
+ 51 8894
+ 55 8896
+ 8899 8900
= 8901 213
imp 8898 8902
imp 623 8903
all 8904
all 8905
+ 6405 1
+ 4162 8907
+ 2925 8908
+ 558 8909
+ 542 8910
+ 8911 96
= 8912 8
+ 51 8911
+ 8914 637
= 8915 213
imp 8913 8916
imp 623 8917
all 8918
all 8919
all 8920
spec 653 8860 666
spec 8921 8862 8922
spec 8906 54 8923
spec 8891 8672 8924
spec 8878 0 8925
mp 604 8926 672
+ 8859 5712
= 8928 4695
+ 8868 5720
= 8930 4704
+ 51 8868
+ 8932 5723
= 8933 8725
imp 8931 8934
imp 795 8935
+ 8880 5729
= 8937 8
+ 51 8880
+ 8939 5732
= 8940 807
imp 8938 8941
imp 795 8942
all 8943
+ 8893 8895
= 8945 8
+ 51 8893
+ 51 8895
+ 8947 8948
= 8949 213
imp 8946 8950
imp 812 8951
all 8952
all 8953
+ 8910 96
= 8955 8
+ 51 8910
+ 8957 564
= 8958 213
imp 8956 8959
imp 812 8960
all 8961
all 8962
all 8963
spec 836 8859 837
spec 8964 5712 8965
spec 8954 1 8966
spec 8944 4695 8967
spec 8936 8 8968
mp 795 8969 843
+ 8858 3590
= 8971 4694
+ 8867 3602
= 8973 4703
+ 51 8867
+ 8975 5755
= 8976 4741
imp 8974 8977
imp 604 8978
+ 8879 3615
= 8980 8
+ 51 8879
+ 8982 5763
= 8983 536
imp 8981 8984
imp 604 8985
all 8986
+ 8892 3629
= 8988 8
+ 51 8892
+ 55 3629
+ 8990 8991
= 8992 213
imp 8989 8993
imp 623 8994
all 8995
all 8996
+ 8909 96
= 8998 8
+ 51 8909
+ 9000 637
= 9001 213
imp 8999 9002
imp 623 9003
all 9004
all 9005
all 9006
spec 653 8858 666
spec 9007 3590 9008
spec 8997 54 9009
spec 8987 4694 9010
spec 8979 20 9011
mp 604 9012 672
= 5146 2026
+ 55 5052
+ 9015 778
= 9016 2029
imp 9014 9017
imp 507 9018
+ 55 5064
+ 9020 3701
= 9021 536
imp 5155 9022
imp 507 9023
all 9024
+ 5077 3214
= 9026 8
+ 55 5077
+ 9028 3709
= 9029 213
imp 9027 9030
imp 541 9031
all 9032
all 9033
+ 8908 96
= 9035 8
+ 55 8908
+ 9037 564
= 9038 213
imp 9036 9039
imp 541 9040
all 9041
all 9042
all 9043
spec 580 547 593
spec 9044 544 9045
spec 9034 54 9046
spec 9025 2015 9047
spec 9019 96 9048
mp 507 9049 599
= 5186 1259
= 5189 2060
imp 9051 9052
imp 507 9053
= 5197 536
imp 5195 9055
imp 507 9056
all 9057
+ 4163 2942
= 9059 8
+ 5203 3342
= 9061 213
imp 9060 9062
imp 541 9063
all 9064
all 9065
+ 8907 96
= 9067 8
+ 55 8907
+ 9069 564
= 9070 213
imp 9068 9071
imp 541 9072
all 9073
all 9074
all 9075
spec 580 546 593
spec 9076 543 9077
spec 9066 54 9078
spec 9058 1248 9079
spec 9054 111 9080
mp 507 9081 599
spec 2438 203 2451
mp 507 9083 599
mp 604 9084 672
mp 5181 9082 9085
mp 5141 9050 9086
mp 8972 9013 9087
mp 8929 8970 9088
mp 8866 8927 9089
= 131 8863
= 6291 8861
+ 496 8869
= 6282 9093
+ 9093 0
= 6283 9095
imp 5228 9096
imp 9094 9097
= 6307 8
= 6308 11
imp 5234 9100
imp 9099 9101
all 9102
= 6331 8
+ 6331 20
= 9105 11
imp 183 9106
imp 9104 9107
all 9108
all 9109
spec 190 6291 413
spec 9110 131 9111
spec 9103 8861 9112
spec 9098 8863 9113
= 6282 0
+ 51 5226
+ 7735 9116
+ 3773 5226
= 9118 8860
+ 195 5054
+ 7739 9120
= 9121 8869
+ 51 9120
+ 7743 9123
= 9124 8873
imp 9122 9125
imp 795 9126
+ 508 5066
+ 7748 9128
= 9129 8
+ 51 9128
+ 7752 9131
= 9132 807
imp 9130 9133
imp 795 9134
all 9135
+ 525 5079
+ 7760 9137
= 9138 8
+ 51 9137
+ 7764 9140
= 9141 213
imp 9139 9142
imp 812 9143
all 9144
all 9145
+ 2941 6878
+ 2925 9147
+ 558 9148
+ 542 9149
+ 9150 96
= 9151 8
+ 51 9150
+ 9153 564
= 9154 213
imp 9152 9155
imp 812 9156
all 9157
all 9158
all 9159
spec 836 3773 837
spec 9160 5226 9161
spec 9146 1 9162
spec 9136 8860 9163
spec 9127 0 9164
mp 795 9165 843
+ 3593 5043
= 9167 8859
+ 3605 5054
= 9169 8868
+ 3609 5057
= 9171 8932
imp 9170 9172
imp 795 9173
+ 3618 5066
= 9175 8
+ 3622 5069
= 9177 807
imp 9176 9178
imp 795 9179
all 9180
+ 7759 5079
= 9182 8
+ 7800 5082
= 9184 213
imp 9183 9185
imp 812 9186
all 9187
all 9188
+ 9149 96
= 9190 8
+ 51 9149
+ 9192 564
= 9193 213
imp 9191 9194
imp 812 9195
all 9196
all 9197
all 9198
spec 836 3593 837
spec 9199 5043 9200
spec 9189 1 9201
spec 9181 8859 9202
spec 9174 8 9203
mp 795 9204 843
+ 3592 5042
= 9206 8858
+ 3604 5053
= 9208 8867
+ 3660 5107
= 9210 8975
imp 9209 9211
imp 795 9212
+ 3617 5065
= 9214 8
+ 3669 5115
= 9216 807
imp 9215 9217
imp 795 9218
all 9219
+ 7758 5078
= 9221 8
+ 7833 5124
= 9223 213
imp 9222 9224
imp 812 9225
all 9226
all 9227
+ 9148 96
= 9229 8
+ 51 9148
+ 9231 564
= 9232 213
imp 9230 9233
imp 812 9234
all 9235
all 9236
all 9237
spec 836 3592 837
spec 9238 5042 9239
spec 9228 1 9240
spec 9220 8858 9241
spec 9213 20 9242
mp 795 9243 843
+ 767 547
= 9245 547
+ 3410 5052
= 9247 5052
+ 3695 5148
= 9249 9015
imp 9248 9250
imp 507 9251
+ 3423 5064
= 9253 8
+ 3702 5156
= 9255 536
imp 9254 9256
imp 507 9257
all 9258
+ 7150 5077
= 9260 8
+ 7863 5165
= 9262 213
imp 9261 9263
imp 541 9264
all 9265
all 9266
+ 9147 96
= 9268 8
+ 55 9147
+ 9270 564
= 9271 213
imp 9269 9272
imp 541 9273
all 9274
all 9275
all 9276
spec 580 767 593
spec 9277 547 9278
spec 9267 54 9279
spec 9259 547 9280
spec 9252 96 9281
mp 507 9282 599
= 2204 546
+ 2171 1018
= 9285 1018
+ 3527 5188
= 9287 5188
imp 9286 9288
imp 604 9289
+ 3200 3986
= 9291 8
+ 3533 5196
= 9293 536
imp 9292 9294
imp 604 9295
all 9296
+ 6862 4163
= 9298 8
+ 7316 5203
= 9300 213
imp 9299 9301
imp 623 9302
all 9303
all 9304
+ 51 6878
+ 9306 637
= 9307 213
imp 7049 9308
imp 623 9309
all 9310
all 9311
all 9312
spec 653 766 666
spec 9313 546 9314
spec 9305 54 9315
spec 9297 546 9316
spec 9290 111 9317
mp 604 9318 672
spec 2231 203 2251
mp 604 9320 672
mp 795 9321 843
mp 9284 9319 9322
mp 9246 9283 9323
mp 9207 9244 9324
mp 9168 9205 9325
mp 9119 9166 9326
= 353 9116
= 111 7928
= 204 0
+ 7928 0
= 6282 9331
imp 9330 9332
imp 9329 9333
= 2842 0
= 6307 11
imp 9335 9336
imp 1127 9337
all 9338
all 4317
spec 190 96 413
spec 9340 353 9341
spec 9339 7735 9342
spec 9334 9116 9343
mp 7888 9344 7982
+ 6604 7122
+ 4307 3892
= 9347 5226
+ 6609 7127
= 9349 9120
+ 6613 7131
= 9351 9123
imp 9350 9352
imp 795 9353
+ 6619 7137
= 9355 8
+ 6623 7141
= 9357 807
imp 9356 9358
imp 795 9359
all 9360
+ 6630 7149
= 9362 8
+ 6634 7156
= 9364 213
imp 9363 9365
imp 812 9366
all 9367
all 9368
+ 2941 8907
+ 2920 9370
+ 558 9371
+ 542 9372
+ 9373 96
= 9374 8
+ 51 9373
+ 9376 564
= 9377 213
imp 9375 9378
imp 812 9379
all 9380
all 9381
all 9382
spec 836 4307 837
spec 9383 3892 9384
spec 9369 1 9385
spec 9361 5226 9386
spec 9354 0 9387
mp 795 9388 843
= 5260 5054
= 5262 5057
imp 9390 9391
imp 795 9392
= 5269 807
imp 5268 9394
imp 795 9395
all 9396
+ 4166 7148
= 9398 8
+ 4169 7199
= 9400 213
imp 9399 9401
imp 812 9402
all 9403
all 9404
+ 9372 96
= 9406 8
+ 51 9372
+ 9408 564
= 9409 213
imp 9407 9410
imp 812 9411
all 9412
all 9413
all 9414
spec 836 3968 837
spec 9415 3175 9416
spec 9405 1 9417
spec 9397 5043 9418
spec 9393 8 9419
mp 795 9420 843
= 5296 5053
= 5298 5107
imp 9422 9423
imp 795 9424
= 5305 807
imp 5304 9426
imp 795 9427
all 9428
+ 4165 6864
= 9430 8
+ 4211 7240
= 9432 213
imp 9431 9433
imp 812 9434
all 9435
all 9436
+ 9371 96
= 9438 8
+ 51 9371
+ 9440 564
= 9441 213
imp 9439 9442
imp 812 9443
all 9444
all 9445
all 9446
spec 836 3967 837
spec 9447 3174 9448
spec 9437 1 9449
spec 9429 5042 9450
spec 9425 20 9451
mp 795 9452 843
= 5321 5052
= 5323 5148
imp 9454 9455
imp 795 9456
= 5330 807
imp 5329 9458
imp 795 9459
all 9460
+ 4164 6863
= 9462 8
+ 4248 7001
= 9464 213
imp 9463 9465
imp 812 9466
all 9467
all 9468
+ 9370 96
= 9470 8
+ 51 9370
+ 9472 564
= 9473 213
imp 9471 9474
imp 812 9475
all 9476
all 9477
all 9478
spec 836 1005 837
spec 9479 1006 9480
spec 9469 1 9481
spec 9461 547 9482
spec 9457 96 9483
mp 795 9484 843
= 4267 1018
= 5344 5188
imp 9486 9487
imp 604 9488
= 5349 536
imp 4275 9490
imp 604 9491
all 9492
+ 4163 6862
= 9494 8
+ 4284 7041
= 9496 213
imp 9495 9497
imp 623 9498
all 9499
all 9500
+ 51 8907
+ 9502 637
= 9503 213
imp 9068 9504
imp 623 9505
all 9506
all 9507
all 9508
spec 653 546 666
spec 9509 766 9510
spec 9501 54 9511
spec 9493 546 9512
spec 9489 111 9513
mp 604 9514 672
spec 1084 203 1107
mp 507 9516 599
mp 795 9517 843
mp 4263 9515 9518
mp 5317 9485 9519
mp 5291 9453 9520
mp 5255 9421 9521
mp 9348 9389 9522
= 202 8035
+ 8035 0
= 204 9525
imp 3373 9526
imp 9524 9527
= 2842 11
imp 6808 9529
imp 4318 9530
all 9531
= 2940 8
+ 2940 20
= 9534 11
imp 183 9535
imp 9533 9536
all 9537
all 9538
spec 190 203 413
spec 9539 111 9540
spec 9532 6604 9541
spec 9528 7122 9542
mp 6804 9543 8114
mp 7353 9544 7441
subst 9330 9346 9116 9523 9545
mp 9328 9345 9546
subst 9115 9117 8861 9327 9547
mp 9092 9114 9548
+ 51 8862
+ 9550 8119
+ 8862 8118
= 9552 8862
+ 8870 8123
= 9554 8870
+ 51 8870
+ 9556 8126
= 9557 8874
imp 9555 9558
imp 604 9559
+ 8882 8131
= 9561 8
+ 51 8882
+ 9563 8134
= 9564 536
imp 9562 9565
imp 604 9566
all 9567
+ 8896 8140
= 9569 8
+ 51 8896
+ 9571 8143
= 9572 213
imp 9570 9573
imp 623 9574
all 9575
all 9576
+ 1017 7771
+ 542 9578
+ 9579 96
= 9580 8
+ 51 9579
+ 9582 637
= 9583 213
imp 9581 9584
imp 623 9585
all 9586
all 9587
all 9588
spec 653 8862 666
spec 9589 8118 9590
spec 9577 54 9591
spec 9568 8862 9592
spec 9560 0 9593
mp 604 9594 672
+ 5712 4132
= 9596 5712
+ 5720 4141
= 9598 5720
+ 5723 4459
= 9600 5723
imp 9599 9601
imp 795 9602
+ 5729 4151
= 9604 8
+ 5732 4472
= 9606 807
imp 9605 9607
imp 795 9608
all 9609
+ 8895 7541
= 9611 8
+ 8948 8180
= 9613 213
imp 9612 9614
imp 812 9615
all 9616
all 9617
+ 9578 96
= 9619 8
+ 51 9578
+ 9621 564
= 9622 213
imp 9620 9623
imp 812 9624
all 9625
all 9626
all 9627
spec 836 5712 837
spec 9628 4132 9629
spec 9618 1 9630
spec 9610 5712 9631
spec 9603 8 9632
mp 795 9633 843
+ 5755 4194
= 9635 5755
imp 8192 9636
imp 507 9637
+ 5763 4202
= 9639 536
imp 5911 9640
imp 507 9641
all 9642
+ 8991 7616
= 9644 213
imp 8203 9645
imp 541 9646
all 9647
all 9648
+ 55 7771
+ 9650 564
= 9651 213
imp 7841 9652
imp 541 9653
all 9654
all 9655
all 9656
spec 580 3590 593
spec 9657 3399 9658
spec 9649 54 9659
spec 9643 3590 9660
spec 9638 20 9661
mp 507 9662 599
mp 5898 9663 8241
mp 9597 9634 9664
mp 9553 9595 9665
= 130 9550
+ 496 8870
= 288 9668
+ 9668 0
= 352 9670
imp 88 9671
imp 9669 9672
spec 1871 9550 5456
spec 9673 8119 9674
+ 7734 7123
+ 3728 3845
= 9677 8862
+ 6369 7128
= 9679 8870
+ 7742 7132
= 9681 9556
imp 9680 9682
imp 795 9683
+ 6381 7138
= 9685 8
+ 7751 7142
= 9687 807
imp 9686 9688
imp 795 9689
all 9690
+ 6393 7153
= 9692 8
+ 7763 7157
= 9694 213
imp 9693 9695
imp 812 9696
all 9697
all 9698
spec 7783 3845 7784
spec 9699 1 9700
spec 9691 8862 9701
spec 9684 0 9702
mp 795 9703 843
= 5875 5720
= 5877 5723
imp 9705 9706
imp 795 9707
= 5884 807
imp 5883 9709
imp 795 9710
all 9711
+ 3630 7152
= 9713 8
+ 3633 7200
= 9715 213
imp 9714 9716
imp 812 9717
all 9718
all 9719
spec 7816 3400 7817
spec 9720 1 9721
spec 9712 5712 9722
spec 9708 8 9723
mp 795 9724 843
= 5905 5755
imp 8192 9726
imp 604 9727
= 5912 536
imp 5911 9729
imp 604 9730
all 9731
+ 3678 7241
= 9733 213
imp 8203 9734
imp 623 9735
all 9736
all 9737
spec 8592 3399 8593
spec 9738 54 9739
spec 9732 3590 9740
spec 9728 20 9741
mp 604 9742 672
mp 5898 9743 8241
mp 5870 9725 9744
mp 9678 9704 9745
= 691 7892
imp 1122 9747
imp 7891 9748
spec 3738 7734 3739
spec 9749 7123 9750
mp 7889 9751 7926
mp 7352 9752 7510
subst 3580 9676 9550 9746 9753
subst 3579 884 9550 9754 3842
mp 9667 9675 9755
mp 8245 9756 8281
subst 5228 9551 8863 9666 9757
mp 9091 9549 9758
subst 8857 8864 8673 9090 9759
mp 8834 8856 9760
mp 7709 9761 8029
subst 8658 8674 8508 8833 9762
mp 8657 8671 9763
subst 8507 8509 6359 8656 9764
spec 193 6293 413
subst 8504 8505 6359 9765 9766
mp 8480 8503 9767
= 1 8118
spec 2279 8118 2280
= 1 4132
spec 2284 4132 2285
= 1 3399
spec 2289 3399 2290
= 1 767
spec 5480 767 5481
= 1 766
spec 5484 766 5485
= 1 3760
imp 2080 9779
spec 7917 1 7918
spec 9780 1 9781
mp 2287 9782 2293
mp 9777 9778 9783
mp 9775 9776 9784
mp 9773 9774 9785
mp 9771 9772 9786
mp 9769 9770 9787
mp 8479 9768 9788
subst 6358 8291 6359 8478 9789
subst 6358 6359 6349 8289 9790
mp 6355 6356 9791
intro 9792
mp 6306 6353 9793
+ 6296 0
= 9795 6283
imp 9796 83
all 9797
imp 9798 83
+ 6314 0
= 9800 6308
imp 9801 83
all 9802
imp 9803 83
+ 6308 8
= 6320 9805
imp 9806 83
all 9807
imp 9808 83
imp 166 9809
imp 9804 9810
+ 6589 0
= 9812 6332
imp 9813 83
all 9814
imp 9815 83
+ 6591 0
+ 6332 8
= 9817 9818
imp 9819 83
all 9820
imp 9821 83
imp 92 9822
imp 9816 9823
all 9824
+ 2940 202
+ 251 203
+ 9826 9827
+ 9828 6404
+ 9829 0
= 9830 96
imp 9831 83
all 9832
imp 9833 83
+ 9829 20
+ 9835 0
= 9836 119
imp 9837 83
all 9838
imp 9839 83
imp 92 9840
imp 9834 9841
all 9842
all 9843
spec 128 6348 413
spec 9844 6292 9845
spec 9825 147 9846
spec 9811 8 9847
+ 202 0
= 9849 352
imp 9850 83
all 9851
imp 9852 83
+ 6295 0
= 9854 6282
imp 9855 83
all 9856
imp 9857 83
+ 6313 0
= 9859 6307
imp 9860 83
all 9861
imp 9862 83
= 263 8
imp 9864 83
all 9865
imp 9866 83
+ 6307 8
= 9800 9868
imp 9869 83
all 9870
imp 9871 83
imp 9867 9872
imp 9863 9873
+ 6588 0
= 9875 6331
imp 9876 83
all 9877
imp 9878 83
+ 6820 0
+ 6331 8
= 9880 9881
imp 9882 83
all 9883
imp 9884 83
imp 92 9885
imp 9879 9886
all 9887
+ 9828 0
= 9889 96
imp 9890 83
all 9891
imp 9892 83
+ 9828 20
+ 9894 0
= 9895 119
imp 9896 83
all 9897
imp 9898 83
imp 92 9899
imp 9893 9900
all 9901
all 9902
spec 128 6347 413
spec 9903 6291 9904
spec 9888 203 9905
spec 9874 131 9906
= 1567 204
imp 9908 83
all 9909
imp 9910 83
+ 465 0
= 9912 111
imp 9913 83
all 9914
imp 9915 83
+ 6312 0
= 9917 203
imp 9918 83
all 9919
imp 9920 83
+ 254 0
= 9922 8
imp 9923 83
all 9924
imp 9925 83
= 9859 1554
imp 9927 83
all 9928
imp 9929 83
imp 9926 9930
imp 9921 9931
+ 6587 0
= 9933 202
imp 9934 83
all 9935
imp 9936 83
+ 7111 0
+ 202 8
= 9938 9939
imp 9940 83
all 9941
imp 9942 83
imp 92 9943
imp 9937 9944
all 9945
+ 9826 0
= 9947 96
imp 9948 83
all 9949
imp 9950 83
+ 9826 20
+ 9952 0
= 9953 119
imp 9954 83
all 9955
imp 9956 83
imp 92 9957
imp 9951 9958
all 9959
all 9960
spec 128 117 413
spec 9961 96 9962
spec 9946 352 9963
spec 9932 353 9964
= 9917 8
imp 9966 83
all 9967
imp 9968 83
imp 7121 9969
spec 94 117 413
spec 9970 96 9971
mp 351 9972 413
mp 9916 9965 9973
imp 5234 9926
spec 94 352 413
spec 9975 353 9976
mp 354 9977 413
mp 9911 9974 9978
mp 9858 9907 9979
= 203 131
imp 6808 9867
spec 94 203 413
spec 9982 131 9983
subst 5620 131 203 413 5622
mp 9981 9984 9985
mp 9853 9980 9986
mp 9799 9848 9987
mp 178 9988 413
mp 6302 9794 9989
mp 6290 6294 9990
intro 9991
mp 334 6281 9992
mp 92 6279 9993
spec 5639 0 5640
+ 6296 8
s 9996
+ 9997 0
= 9998 9996
imp 9999 83
all 10000
imp 10001 83
+ 6348 0
spec 143 10003 413
+ 6283 130
+ 10005 0
= 10006 9996
imp 10007 83
all 10008
imp 10009 83
= 9998 10005
imp 10011 83
all 10012
imp 10013 83
+ 6314 20
s 10015
+ 10016 0
+ 6308 288
= 10017 10018
imp 10019 83
all 10020
imp 10021 83
+ 10018 0
= 10023 8
imp 10024 83
all 10025
imp 10026 83
= 10017 8
imp 10028 83
all 10029
imp 10030 83
imp 10027 10031
imp 10022 10032
+ 6589 96
s 10034
+ 10035 0
= 10036 20
imp 10037 83
all 10038
imp 10039 83
= 10036 8
imp 10041 83
all 10042
imp 10043 83
imp 92 10044
imp 10040 10045
all 10046
+ 6292 9
s 10003
spec 109 10049 413
spec 10047 10048 10050
spec 10033 10003 10051
+ 10049 1
= 10053 10048
spec 10012 1 413
+ 9997 1
= 10056 0
= 0 10005
= 10005 0
+ 489 3591
+ 51 10060
+ 8673 10061
+ 8672 10060
= 10063 4661
+ 490 3603
+ 8677 10065
= 10066 6371
+ 51 10065
+ 8680 10068
= 10069 6376
imp 10067 10070
imp 507 10071
+ 511 3616
+ 8685 10073
= 10074 8
+ 51 10073
+ 8688 10076
= 10077 536
imp 10075 10078
imp 507 10079
all 10080
+ 528 3630
+ 8694 10082
= 10083 8
+ 51 10082
+ 8697 10085
= 10086 213
imp 10084 10087
imp 541 10088
all 10089
all 10090
spec 8714 10060 8715
spec 10091 54 10092
spec 10081 4661 10093
spec 10072 0 10094
mp 507 10095 599
+ 55 3603
+ 8725 10097
= 10098 4458
imp 6430 10099
imp 604 10100
+ 55 3616
+ 8732 10102
= 10103 536
imp 6436 10104
imp 604 10105
all 10106
+ 55 3630
+ 8740 10108
= 10109 213
imp 6443 10110
imp 623 10111
all 10112
all 10113
spec 8754 3591 8755
spec 10114 54 10115
spec 10107 2897 10116
spec 10101 8 10117
mp 604 10118 672
mp 6428 10119 6571
mp 10064 10096 10120
= 9 10061
= 10005 8837
imp 1877 10123
imp 8836 10124
= 10018 11
imp 3579 10126
imp 8841 10127
all 10128
spec 8852 9 8853
spec 10129 8673 10130
spec 10125 10061 10131
mp 8834 10132 9760
+ 7734 7515
+ 3728 4400
= 10135 10060
+ 6369 7520
= 10137 10065
+ 7742 7524
= 10139 10068
imp 10138 10140
imp 795 10141
+ 6381 7530
= 10143 8
+ 7751 7534
= 10145 807
imp 10144 10146
imp 795 10147
all 10148
+ 6393 7542
= 10150 8
+ 7763 7546
= 10152 213
imp 10151 10153
imp 812 10154
all 10155
all 10156
spec 7783 4400 7784
spec 10157 1 10158
spec 10149 10060 10159
spec 10142 0 10160
mp 795 10161 843
+ 3608 4145
= 10163 10097
imp 8166 10164
imp 604 10165
+ 3621 4155
= 10167 536
imp 8172 10168
imp 604 10169
all 10170
+ 3633 7583
= 10172 213
imp 8179 10173
imp 623 10174
all 10175
all 10176
spec 8563 4132 8564
spec 10177 54 10178
spec 10171 3591 10179
spec 10166 8 10180
mp 604 10181 672
mp 8164 10182 8242
mp 10136 10162 10183
= 884 7892
imp 183 10185
imp 7891 10186
spec 1913 7734 1914
spec 10187 7515 10188
mp 7889 10189 7926
mp 7709 10190 8029
subst 1878 10134 10061 10184 10191
subst 1877 736 10061 10192 1920
mp 10122 10133 10193
subst 10059 10062 6359 10121 10194
refl 10048
law 10196
subst 10058 10048 6359 10195 10197
= 10049 6359
= 9997 8481
= 10056 8483
imp 2080 10201
imp 10200 10202
= 10016 8
+ 10016 1
= 10205 11
imp 2080 10206
imp 10204 10207
all 10208
= 10035 8
+ 10035 20
= 10211 11
imp 183 10212
imp 10210 10213
all 10214
all 10215
spec 190 10049 413
spec 10216 1 10217
spec 10209 6359 10218
spec 10203 8290 10219
= 9997 0
+ 54 10003
+ 54 9996
= 10223 0
= 10003 8508
= 9996 0
= 10223 7892
imp 10226 10227
imp 7891 10228
= 10015 0
+ 54 10015
= 10231 11
imp 10230 10232
imp 883 10233
all 10234
spec 889 10003 890
spec 10235 7734 10236
spec 10229 8508 10237
mp 7889 10238 7926
+ 6363 8119
+ 6362 8118
= 10241 6362
+ 6368 8123
= 10243 6368
+ 6373 8126
= 10245 8514
imp 10244 10246
imp 604 10247
+ 6380 8131
= 10249 8
+ 6384 8134
= 10251 536
imp 10250 10252
imp 604 10253
all 10254
+ 6392 8140
= 10256 8
+ 6396 8143
= 10258 213
imp 10257 10259
imp 623 10260
all 10261
all 10262
spec 6420 8118 6421
spec 10263 54 10264
spec 10255 6362 10265
spec 10248 0 10266
mp 604 10267 672
+ 4707 4459
= 10269 4707
imp 8724 10270
imp 507 10271
+ 4718 4472
= 10273 536
imp 8731 10274
imp 507 10275
all 10276
+ 6444 8180
= 10278 213
imp 8739 10279
imp 541 10280
all 10281
all 10282
spec 6460 4132 6461
spec 10283 54 10284
spec 10277 4695 10285
spec 10272 8 10286
mp 507 10287 599
mp 8722 10288 8831
mp 10242 10268 10289
= 9996 6578
imp 88 10291
imp 6577 10292
= 10015 11
imp 183 10294
imp 6582 10295
all 10296
spec 6596 0 6597
spec 10297 6363 10298
spec 10293 8119 10299
mp 6575 10300 8116
mp 8245 10301 8281
subst 10226 10240 8508 10290 10302
mp 10225 10239 10303
subst 10224 8509 6359 8656 10304
spec 193 10003 413
subst 10221 10222 6359 10305 10306
mp 10199 10220 10307
mp 8479 10308 9788
subst 10057 8291 6359 8478 10309
subst 10057 6359 10048 10198 10310
mp 10054 10055 10311
intro 10312
mp 10014 10052 10313
+ 6283 0
= 10315 6296
imp 10316 83
all 10317
imp 10318 83
+ 6308 0
= 10320 6314
imp 10321 83
all 10322
imp 10323 83
+ 6314 8
= 10023 10325
imp 10326 83
all 10327
imp 10328 83
imp 1628 10329
imp 10324 10330
+ 6332 0
= 10332 6589
imp 10333 83
all 10334
imp 10335 83
+ 8847 0
+ 6589 8
= 10337 10338
imp 10339 83
all 10340
imp 10341 83
imp 92 10342
imp 10336 10343
all 10344
+ 6404 2940
+ 250 10346
+ 10347 249
+ 10348 0
= 10349 96
imp 10350 83
all 10351
imp 10352 83
+ 10348 20
+ 10354 0
= 10355 119
imp 10356 83
all 10357
imp 10358 83
imp 92 10359
imp 10353 10360
all 10361
all 10362
spec 128 6292 413
spec 10363 6348 10364
spec 10345 9 10365
spec 10331 0 10366
= 6186 202
imp 10368 83
all 10369
imp 10370 83
+ 6282 0
= 10372 6295
imp 10373 83
all 10374
imp 10375 83
+ 6307 0
= 10377 6313
imp 10378 83
all 10379
imp 10380 83
+ 6313 8
= 10320 10382
imp 10383 83
all 10384
imp 10385 83
imp 6204 10386
imp 10381 10387
+ 6331 0
= 10389 6588
imp 10390 83
all 10391
imp 10392 83
+ 9105 0
+ 6588 8
= 10394 10395
imp 10396 83
all 10397
imp 10398 83
imp 92 10399
imp 10393 10400
all 10401
+ 10347 0
= 10403 96
imp 10404 83
all 10405
imp 10406 83
+ 10347 20
+ 10408 0
= 10409 119
imp 10410 83
all 10411
imp 10412 83
imp 92 10413
imp 10407 10414
all 10415
all 10416
spec 128 6291 413
spec 10417 6347 10418
spec 10402 131 10419
spec 10388 203 10420
= 6196 1566
imp 10422 83
all 10423
imp 10424 83
= 112 465
imp 10426 83
all 10427
imp 10428 83
= 283 6312
imp 10430 83
all 10431
imp 10432 83
= 6212 8
imp 10434 83
all 10435
imp 10436 83
+ 6312 8
= 10377 10438
imp 10439 83
all 10440
imp 10441 83
imp 10437 10442
imp 10433 10443
= 9849 6587
imp 10445 83
all 10446
imp 10447 83
+ 2783 0
+ 6587 8
= 10449 10450
imp 10451 83
all 10452
imp 10453 83
imp 92 10454
imp 10448 10455
all 10456
= 263 96
imp 10458 83
all 10459
imp 10460 83
+ 4319 0
= 10462 119
imp 10463 83
all 10464
imp 10465 83
imp 92 10466
imp 10461 10467
all 10468
all 10469
spec 128 96 413
spec 10470 117 10471
spec 10457 353 10472
spec 10444 352 10473
= 96 117
spec 5617 117 5618
= 0 465
refl 117
law 10478
subst 10477 117 96 413 10479
mp 10475 10476 10480
mp 10429 10474 10481
= 353 352
imp 9330 10437
spec 94 353 413
spec 10484 352 10485
= 0 1566
refl 352
law 10488
subst 10487 352 353 413 10489
mp 10483 10486 10490
mp 10425 10482 10491
mp 10376 10421 10492
spec 6259 203 6260
mp 355 10494 413
mp 10371 10493 10495
mp 10319 10367 10496
mp 166 10497 413
mp 10010 10314 10498
mp 10002 10004 10499
intro 10500
mp 224 9995 10501
mp 158 9994 10502
intro 10503
intro 10504
intro 10505
gen 10506
gen 10507
gen 10508
gen 10509
gen 10510
gen 10511
mp 364 413 10512
imp 105 83
= 112 8
imp 10515 83
all 10516
imp 10517 83
imp 10518 83
= 10 111
imp 10520 83
all 10521
imp 10522 83
imp 10519 10523
spec 180 20 413
spec 10524 0 10525
+ 20 206
+ 10527 8
s 10528
+ 10529 0
= 10530 10528
imp 10531 83
all 10532
imp 10533 83
+ 8 184
+ 10535 0
spec 143 10536 413
+ 1541 130
+ 10538 96
+ 10539 0
= 10540 10528
imp 10541 83
all 10542
imp 10543 83
= 10530 10539
imp 10545 83
all 10546
imp 10547 83
+ 6291 20
s 10549
+ 10550 0
+ 1128 288
+ 10552 111
= 10551 10553
imp 10554 83
all 10555
imp 10556 83
+ 10553 0
= 10558 8
imp 10559 83
all 10560
imp 10561 83
= 10551 8
imp 10563 83
all 10564
imp 10565 83
imp 10562 10566
imp 10557 10567
+ 6282 96
s 10569
+ 10570 0
= 10571 20
imp 10572 83
all 10573
imp 10574 83
= 10571 8
imp 10576 83
all 10577
imp 10578 83
imp 92 10579
imp 10575 10580
all 10581
+ 97 9
+ 10583 20
s 10536
spec 109 10585 413
spec 10582 10584 10586
spec 10568 10536 10587
+ 10585 1
= 10589 10584
spec 10546 1 413
+ 10529 1
= 10592 0
+ 55 2078
= 0 10539
= 10539 0
+ 55 1349
+ 51 1182
+ 10597 10598
+ 1349 1182
= 10600 2078
+ 490 1239
+ 10602 3166
= 10603 4688
+ 55 10602
+ 51 3166
+ 10605 10606
+ 55 4688
= 10607 10608
imp 10604 10609
imp 507 10610
+ 511 1249
+ 10612 3174
= 10613 8
+ 55 10612
+ 10615 3238
= 10616 536
imp 10614 10617
imp 507 10618
all 10619
+ 528 1260
+ 10621 3186
= 10622 8
+ 55 10621
+ 10624 3246
= 10625 213
imp 10623 10626
imp 541 10627
all 10628
all 10629
+ 545 2927
+ 10631 96
= 10632 8
+ 55 10631
+ 10634 564
= 10635 213
imp 10633 10636
imp 541 10637
all 10638
all 10639
all 10640
spec 580 1349 593
spec 10641 1182 10642
spec 10630 54 10643
spec 10620 2078 10644
spec 10611 0 10645
mp 507 10646 599
= 1240 2005
= 1243 2008
imp 10648 10649
imp 507 10650
= 1253 536
imp 1251 10652
imp 507 10653
all 10654
+ 1260 2172
= 10656 8
+ 1263 2175
= 10658 213
imp 10657 10659
imp 541 10660
all 10661
all 10662
+ 2927 96
= 10664 8
+ 55 2927
+ 10666 564
= 10667 213
imp 10665 10668
imp 541 10669
all 10670
all 10671
all 10672
spec 580 1230 593
spec 10673 985 10674
spec 10663 54 10675
spec 10655 516 10676
spec 10651 8 10677
mp 507 10678 599
= 1289 2047
imp 4968 10680
imp 604 10681
= 1297 536
imp 1295 10683
imp 604 10684
all 10685
+ 1305 2214
= 10687 213
imp 4974 10688
imp 623 10689
all 10690
all 10691
+ 2926 96
= 10693 8
+ 3075 637
= 10695 213
imp 10694 10696
imp 623 10697
all 10698
all 10699
all 10700
spec 653 515 666
spec 10701 745 10702
spec 10692 54 10703
spec 10686 515 10704
spec 10682 20 10705
mp 604 10706 672
spec 1322 96 1342
mp 507 10708 599
mp 507 10709 599
mp 1280 10707 10710
mp 1232 10679 10711
mp 10601 10647 10712
= 20 10598
= 10583 10597
+ 489 10602
= 10538 10716
+ 10716 0
= 10539 10718
imp 1122 10719
imp 10717 10720
= 10552 8
= 10553 11
imp 3367 10723
imp 10722 10724
all 10725
+ 202 96
+ 10727 275
= 10728 8
+ 10728 20
= 10730 11
imp 183 10731
imp 10729 10732
all 10733
all 10734
spec 190 10583 413
spec 10735 20 10736
spec 10726 10597 10737
spec 10721 10598 10738
= 10538 0
+ 55 1115
+ 51 711
+ 10741 10742
+ 1115 711
= 10744 1349
+ 3961 3163
= 10746 10602
+ 55 3961
+ 51 3163
+ 10748 10749
= 10750 10605
imp 10747 10751
imp 507 10752
+ 3967 3172
= 10754 8
+ 55 3967
+ 10756 3457
= 10757 536
imp 10755 10758
imp 507 10759
all 10760
+ 3976 3184
= 10762 8
+ 55 3976
+ 10764 3465
= 10765 213
imp 10763 10766
imp 541 10767
all 10768
all 10769
+ 3988 96
= 10771 8
+ 55 3988
+ 10773 564
= 10774 213
imp 10772 10775
imp 541 10776
all 10777
all 10778
all 10779
spec 580 1115 593
spec 10780 711 10781
spec 10770 54 10782
spec 10761 1349 10783
spec 10753 0 10784
mp 507 10785 599
+ 984 510
= 10787 1230
+ 994 527
= 10789 1239
+ 998 533
= 10791 1242
imp 10790 10792
imp 604 10793
+ 1005 544
= 10795 8
+ 1009 550
= 10797 536
imp 10796 10798
imp 604 10799
all 10800
+ 1019 560
= 10802 8
+ 1022 563
= 10804 213
imp 10803 10805
imp 623 10806
all 10807
all 10808
+ 3987 96
= 10810 8
+ 4058 637
= 10812 213
imp 10811 10813
imp 623 10814
all 10815
all 10816
all 10817
spec 653 984 666
spec 10818 510 10819
spec 10809 54 10820
spec 10801 1230 10821
spec 10794 8 10822
mp 604 10823 672
= 2413 515
+ 1048 616
= 10826 1288
imp 5179 10827
imp 795 10828
= 5180 8
+ 1057 626
= 10831 807
imp 10830 10832
imp 795 10833
all 10834
+ 1067 636
= 10836 213
imp 5187 10837
imp 812 10838
all 10839
all 10840
+ 3986 96
= 10842 8
+ 4092 564
= 10844 213
imp 10843 10845
imp 812 10846
all 10847
all 10848
all 10849
spec 836 512 837
spec 10850 509 10851
spec 10841 1 10852
spec 10835 515 10853
spec 10829 20 10854
mp 795 10855 843
spec 2438 96 2451
mp 507 10857 599
mp 604 10858 672
mp 10825 10856 10859
mp 10788 10824 10860
mp 10745 10786 10861
= 9 10742
= 97 10741
+ 489 3961
= 1541 10865
+ 10865 0
= 10538 10867
imp 1877 10868
imp 10866 10869
= 1128 8
= 10552 11
imp 3579 10872
imp 10871 10873
all 10874
= 10727 8
+ 10727 20
= 10877 11
imp 183 10878
imp 10876 10879
all 10880
all 10881
spec 190 97 413
spec 10882 9 10883
spec 10875 10741 10884
spec 10870 10742 10885
= 1541 0
+ 51 1115
+ 496 746
+ 55 10889
+ 10888 10890
+ 1115 10889
= 10892 1115
+ 51 3961
+ 55 3392
+ 10894 10895
= 10896 10748
imp 4184 10897
imp 604 10898
= 4185 8
+ 4016 3458
= 10901 536
imp 10900 10902
imp 604 10903
all 10904
+ 4023 3466
= 10906 213
imp 4193 10907
imp 623 10908
all 10909
all 10910
+ 4031 637
= 10912 213
imp 10772 10913
imp 623 10914
all 10915
all 10916
all 10917
spec 653 1115 666
spec 10918 10889 10919
spec 10911 54 10920
spec 10905 1115 10921
spec 10899 0 10922
mp 604 10923 672
+ 998 2009
= 10925 998
imp 4225 10926
imp 795 10927
= 4227 807
imp 1463 10929
imp 795 10930
all 10931
= 4233 213
imp 4232 10933
imp 812 10934
all 10935
all 10936
+ 4058 564
= 10938 213
imp 10811 10939
imp 812 10940
all 10941
all 10942
all 10943
spec 836 984 837
spec 10944 746 10945
spec 10937 1 10946
spec 10932 984 10947
spec 10928 8 10948
mp 795 10949 843
= 1487 1048
imp 4262 10951
imp 795 10952
= 1492 807
imp 1056 10954
imp 795 10955
all 10956
= 4269 213
imp 4268 10958
imp 812 10959
all 10960
all 10961
spec 10850 745 10851
spec 10962 1 10963
spec 10957 512 10964
spec 10953 20 10965
mp 795 10966 843
spec 1084 96 1107
mp 507 10968 599
mp 795 10969 843
mp 1039 10967 10970
mp 1450 10950 10971
mp 10893 10924 10972
= 0 10890
= 96 10888
= 111 3962
+ 3962 0
= 1541 10977
imp 88 10978
imp 10976 10979
spec 9340 0 9341
spec 1132 10888 10981
spec 10980 10890 10982
= 0 3962
= 3962 0
+ 1 1115
= 4337 5
= 3961 0
= 4341 5
= 994 0
= 4345 5
= 529 0
= 529 2
refl 512
law 10994
subst 10993 511 96 3918 10995
subst 10992 3908 96 3910 10996
refl 1147
law 10998
subst 10991 512 96 10997 10999
+ 0 529
= 994 11001
refl 984
law 11003
subst 11002 195 1 944 11004
subst 10990 1147 1095 11000 11005
subst 10990 1095 96 3895 11006
refl 1143
law 11008
subst 10989 984 96 11007 11009
+ 0 994
= 3961 11011
refl 1115
law 11013
subst 11012 496 1 954 11014
subst 10988 1143 1095 11010 11015
subst 10988 1095 96 3895 11016
refl 10986
law 11018
subst 10987 1115 96 11017 11019
+ 0 3961
= 3962 11021
refl 10888
law 11023
subst 11022 51 1 1174 11024
subst 10985 10986 1095 11020 11025
subst 10985 1095 96 3895 11026
subst 10984 10888 96 11027 11024
mp 10975 10983 11028
= 0 3393
= 3393 0
+ 0 10889
= 3852 11
= 3392 0
+ 1 746
= 3856 5
= 756 0
= 3788 5
= 755 0
= 755 2
refl 745
law 11041
subst 11040 508 1 3803 11042
subst 11039 794 1 938 11043
refl 940
law 11045
subst 11038 745 1 11044 11046
+ 0 755
= 756 11048
refl 746
law 11050
subst 11049 195 1 944 11051
subst 11037 940 794 11047 11052
subst 11037 794 1 938 11053
refl 11035
law 11055
subst 11036 746 1 11054 11056
+ 0 756
= 3392 11058
refl 10889
law 11060
subst 11059 496 1 954 11061
subst 11034 11035 794 11057 11062
subst 11034 794 1 938 11063
refl 11032
law 11065
subst 11033 10889 1 11064 11066
+ 0 3392
= 3393 11068
refl 10890
law 11070
subst 11069 55 0 965 11071
subst 11031 11032 2 11067 11072
subst 11031 2 0 932 11073
subst 11030 10890 0 11074 11071
mp 10974 11029 11075
subst 10887 10891 10741 10973 11076
mp 10864 10886 11077
+ 51 877
+ 51 928
+ 11079 11080
+ 877 928
= 11082 711
+ 51 3581
+ 51 3584
+ 11084 11085
= 11086 10749
imp 3648 11087
imp 795 11088
= 3649 8
= 3653 807
imp 11090 11091
imp 795 11092
all 11093
= 3661 213
imp 3658 11095
imp 812 11096
all 11097
all 11098
+ 3615 96
= 11100 8
+ 3668 564
= 11102 213
imp 11101 11103
imp 812 11104
all 11105
all 11106
all 11107
spec 836 877 837
spec 11108 928 11109
spec 11099 1 11110
spec 11094 711 11111
spec 11089 0 11112
mp 795 11113 843
= 761 533
imp 3496 11115
imp 604 11116
= 772 536
imp 769 11118
imp 604 11119
all 11120
= 3696 213
imp 3503 11122
imp 623 11123
all 11124
all 11125
+ 3197 96
= 11127 8
+ 3701 637
= 11129 213
imp 11128 11130
imp 623 11131
all 11132
all 11133
all 11134
spec 653 510 666
spec 11135 746 11136
spec 11126 54 11137
spec 11121 510 11138
spec 11117 8 11139
mp 604 11140 672
= 806 616
imp 3319 11142
imp 795 11143
= 816 807
imp 814 11145
imp 795 11146
all 11147
= 3528 213
imp 3326 11149
imp 812 11150
all 11151
all 11152
+ 2921 96
= 11154 8
+ 3334 564
= 11156 213
imp 11155 11157
imp 812 11158
all 11159
all 11160
all 11161
spec 836 509 837
spec 11162 745 11163
spec 11153 1 11164
spec 11148 509 11165
spec 11144 20 11166
mp 795 11167 843
spec 849 96 869
mp 795 11169 843
mp 507 11170 599
mp 797 11168 11171
mp 748 11141 11172
mp 11083 11114 11173
= 8 11080
= 54 11079
+ 3582 0
= 884 11177
imp 183 11178
imp 3742 11179
spec 1913 11079 1914
spec 11180 11080 11181
spec 898 877 900
= 54 510
spec 904 510 910
= 54 509
spec 914 509 920
spec 3750 54 3756
mp 912 11188 923
mp 11186 11187 11189
mp 11184 11185 11190
mp 878 11183 11191
mp 11176 11182 11192
= 0 3585
= 3585 0
+ 1 928
= 3780 5
= 3584 0
= 3784 28
refl 934
law 11200
subst 11199 746 1 11054 11201
= 3584 11058
refl 928
law 11204
subst 11203 489 8 1201 11205
subst 11198 934 1191 11202 11206
subst 11198 1191 8 1193 11207
refl 11196
law 11209
subst 11197 928 8 11208 11210
+ 0 3584
= 3585 11212
refl 11080
law 11214
subst 11213 51 1 1174 11215
subst 11195 11196 1185 11211 11216
subst 11195 1185 8 1186 11217
subst 11194 11080 8 11218 11215
mp 11175 11193 11219
subst 1878 11081 10742 11174 11220
subst 1877 736 10742 11221 1920
mp 10863 11078 11222
subst 10740 10743 10597 10862 11223
mp 10715 10739 11224
= 0 3167
= 3167 0
+ 1 1182
= 3900 5
= 3166 0
= 3904 5
= 995 0
= 3911 97
refl 1195
law 11234
subst 11233 745 1 11044 11235
= 995 11048
refl 985
law 11238
subst 11237 490 20 1154 11239
subst 11232 1195 1150 11236 11240
subst 11232 1150 20 1152 11241
refl 1188
law 11243
subst 11231 985 20 11242 11244
+ 0 995
= 3166 11246
refl 1182
law 11248
subst 11247 496 1 954 11249
subst 11230 1188 1140 11245 11250
subst 11230 1140 20 1141 11251
refl 11228
law 11253
subst 11229 1182 20 11252 11254
+ 0 3166
= 3167 11256
refl 10598
law 11258
subst 11257 51 1 1174 11259
subst 11227 11228 1140 11255 11260
subst 11227 1140 20 1141 11261
subst 11226 10598 20 11262 11259
mp 10714 11225 11263
subst 10596 10599 10594 10713 11264
refl 10584
law 11266
subst 10595 10584 10594 11265 11267
+ 51 10889
+ 10594 11269
+ 2078 10889
= 11271 2078
+ 51 3392
+ 10608 11273
= 11274 10608
imp 4891 11275
imp 507 11276
= 4892 8
+ 4734 4187
= 11279 536
imp 11278 11280
imp 507 11281
all 11282
= 8762 213
imp 4900 11284
imp 541 11285
all 11286
all 11287
+ 4714 96
= 11289 8
+ 4749 564
= 11291 213
imp 11290 11292
imp 541 11293
all 11294
all 11295
all 11296
spec 580 2078 593
spec 11297 10889 11298
spec 11288 54 11299
spec 11283 2078 11300
spec 11277 0 11301
mp 507 11302 599
= 2010 2008
imp 4932 11304
imp 507 11305
= 2020 536
imp 2017 11307
imp 507 11308
all 11309
= 4939 213
imp 4938 11311
imp 541 11312
all 11313
all 11314
+ 4713 96
= 11316 8
+ 4786 564
= 11318 213
imp 11317 11319
imp 541 11320
all 11321
all 11322
all 11323
spec 580 516 593
spec 11324 746 11325
spec 11315 54 11326
spec 11310 516 11327
spec 11306 8 11328
mp 507 11329 599
= 2048 2047
imp 4968 11331
imp 507 11332
= 2054 536
imp 1295 11334
imp 507 11335
all 11336
= 4975 213
imp 4974 11338
imp 541 11339
all 11340
all 11341
+ 4807 564
= 11343 213
imp 10694 11344
imp 541 11345
all 11346
all 11347
all 11348
spec 580 515 593
spec 11349 745 11350
spec 11342 54 11351
spec 11337 515 11352
spec 11333 20 11353
mp 507 11354 599
mp 1280 11355 10710
mp 1999 11330 11356
mp 11272 11303 11357
= 1 11269
= 10585 10594
= 10529 4689
+ 4689 0
= 10592 11362
imp 2080 11363
imp 11361 11364
= 10550 8
+ 10550 1
= 11367 11
imp 2080 11368
imp 11366 11369
all 11370
= 10570 8
+ 10570 20
= 11373 11
imp 183 11374
imp 11372 11375
all 11376
all 11377
spec 190 10585 413
spec 11378 1 11379
spec 11371 10594 11380
spec 11365 11269 11381
= 10529 0
+ 54 10536
+ 54 10528
= 11385 0
+ 489 513
+ 55 11387
+ 11079 11388
+ 877 11387
= 11390 2078
+ 490 530
+ 3581 11392
= 11393 4688
+ 55 11392
+ 11084 11395
= 11396 10608
imp 11394 11397
imp 604 11398
+ 3590 8858
= 11400 8
+ 55 8858
+ 3651 11402
= 11403 536
imp 11401 11404
imp 604 11405
all 11406
+ 3602 8867
= 11408 8
+ 55 8867
+ 3659 11410
= 11411 213
imp 11409 11412
imp 623 11413
all 11414
all 11415
+ 3668 637
= 11417 213
imp 11101 11418
imp 623 11419
all 11420
all 11421
all 11422
spec 653 877 666
spec 11423 11387 11424
spec 11416 54 11425
spec 11407 2078 11426
spec 11399 0 11427
mp 604 11428 672
= 531 2005
= 2114 2008
imp 11430 11431
imp 604 11432
= 2120 536
imp 549 11434
imp 604 11435
all 11436
+ 560 5052
= 11438 8
+ 778 9015
= 11440 213
imp 11439 11441
imp 623 11442
all 11443
all 11444
spec 11135 513 11136
spec 11445 54 11446
spec 11437 516 11447
spec 11433 8 11448
mp 604 11449 672
= 618 2047
imp 4078 11451
imp 604 11452
= 628 536
imp 625 11454
imp 604 11455
all 11456
+ 636 5188
= 11458 213
imp 4084 11459
imp 623 11460
all 11461
all 11462
+ 3334 637
= 11464 213
imp 11155 11465
imp 623 11466
all 11467
all 11468
all 11469
spec 653 509 666
spec 11470 512 11471
spec 11463 54 11472
spec 11457 515 11473
spec 11453 20 11474
mp 604 11475 672
spec 680 96 703
mp 604 11477 672
mp 507 11478 599
mp 606 11476 11479
mp 517 11450 11480
mp 11391 11429 11481
= 10536 11388
= 10528 0
= 11385 11177
imp 11484 11485
imp 3742 11486
= 10549 0
+ 54 10549
= 11489 11
imp 11488 11490
imp 883 11491
all 11492
spec 889 10536 890
spec 11493 11079 11494
spec 11487 11388 11495
mp 11176 11496 11192
+ 51 11387
+ 11498 10890
+ 11387 10889
= 11500 11387
+ 11392 3392
= 11502 11392
+ 51 11392
+ 11504 10895
= 11505 11395
imp 11503 11506
imp 604 11507
+ 8858 3399
= 11509 8
+ 51 8858
+ 11511 3458
= 11512 536
imp 11510 11513
imp 604 11514
all 11515
+ 8867 3411
= 11517 8
+ 8975 3466
= 11519 213
imp 11518 11520
imp 623 11521
all 11522
all 11523
+ 8879 96
= 11525 8
+ 8982 637
= 11527 213
imp 11526 11528
imp 623 11529
all 11530
all 11531
all 11532
spec 653 11387 666
spec 11533 10889 11534
spec 11524 54 11535
spec 11516 11387 11536
spec 11508 0 11537
mp 604 11538 672
+ 513 746
= 11540 513
+ 530 756
= 11542 530
+ 2113 2009
= 11544 2113
imp 11543 11545
imp 507 11546
+ 547 767
= 11548 8
+ 2119 2019
= 11550 536
imp 11549 11551
imp 507 11552
all 11553
+ 5052 3410
= 11555 8
+ 9015 3504
= 11557 213
imp 11556 11558
imp 541 11559
all 11560
all 11561
+ 5064 96
= 11563 8
+ 9020 564
= 11565 213
imp 11564 11566
imp 541 11567
all 11568
all 11569
all 11570
spec 580 513 593
spec 11571 746 11572
spec 11562 54 11573
spec 11554 513 11574
spec 11547 8 11575
mp 507 11576 599
+ 617 805
= 11578 617
imp 4262 11579
imp 507 11580
+ 627 815
= 11582 536
imp 1056 11583
imp 507 11584
all 11585
+ 5188 3527
= 11587 213
imp 4268 11588
imp 541 11589
all 11590
all 11591
+ 5196 564
= 11593 213
imp 10843 11594
imp 541 11595
all 11596
all 11597
all 11598
spec 580 512 593
spec 11599 745 11600
spec 11592 54 11601
spec 11586 512 11602
spec 11581 20 11603
mp 507 11604 599
mp 1039 11605 10970
mp 11541 11577 11606
mp 11501 11539 11607
= 10535 11498
+ 496 11392
= 10527 11610
+ 11610 0
= 10528 11612
imp 88 11613
imp 11611 11614
= 6291 8
= 10549 11
imp 183 11617
imp 11616 11618
all 11619
= 6282 8
+ 6282 20
= 11622 11
imp 183 11623
imp 11621 11624
all 11625
all 11626
spec 190 10535 413
spec 11627 0 11628
spec 11620 11498 11629
spec 11615 10890 11630
= 10527 0
+ 496 513
+ 51 11633
+ 11080 11634
+ 928 11633
= 11636 11387
+ 3584 5035
= 11638 11392
+ 51 5035
+ 11085 11640
= 11641 11504
imp 11639 11642
imp 795 11643
= 9206 8
+ 3652 5100
= 11646 807
imp 11645 11647
imp 795 11648
all 11649
= 9208 8
= 9210 213
imp 11651 11652
imp 812 11653
all 11654
all 11655
+ 3617 96
= 11657 8
+ 3669 564
= 11659 213
imp 11658 11660
imp 812 11661
all 11662
all 11663
all 11664
spec 836 928 837
spec 11665 11633 11666
spec 11656 1 11667
spec 11650 11387 11668
spec 11644 0 11669
mp 795 11670 843
+ 746 513
= 11672 513
+ 756 530
= 11674 530
+ 760 534
= 11676 2113
imp 11675 11677
imp 507 11678
= 9245 8
+ 771 551
= 11681 536
imp 11680 11682
imp 507 11683
all 11684
= 9247 8
= 9249 213
imp 11686 11687
imp 541 11688
all 11689
all 11690
+ 3423 96
= 11692 8
+ 3702 564
= 11694 213
imp 11693 11695
imp 541 11696
all 11697
all 11698
all 11699
spec 580 746 593
spec 11700 513 11701
spec 11691 54 11702
spec 11685 513 11703
spec 11679 8 11704
mp 507 11705 599
= 2197 529
+ 805 617
= 11708 617
imp 11707 11709
imp 604 11710
+ 815 627
= 11712 536
imp 2205 11713
imp 604 11714
all 11715
= 9285 8
= 9287 213
imp 11717 11718
imp 623 11719
all 11720
all 11721
+ 3200 96
= 11723 8
+ 3533 637
= 11725 213
imp 11724 11726
imp 623 11727
all 11728
all 11729
all 11730
spec 653 745 666
spec 11731 512 11732
spec 11722 54 11733
spec 11716 512 11734
spec 11711 20 11735
mp 604 11736 672
spec 2231 96 2251
mp 604 11738 672
mp 795 11739 843
mp 2192 11737 11740
mp 11673 11706 11741
mp 11637 11671 11742
= 184 11634
= 20 3585
+ 3585 0
= 10527 11746
imp 719 11747
imp 11745 11748
= 6291 11
imp 5250 11750
imp 182 11751
all 11752
spec 1766 184 1767
spec 11753 11080 11754
spec 11749 11634 11755
mp 11175 11756 11219
+ 10888 10598
+ 1115 1182
= 11759 11633
+ 10894 10606
= 11761 11640
imp 5289 11762
imp 795 11763
= 5290 8
= 5292 807
imp 11765 11766
imp 795 11767
all 11768
= 5298 213
imp 5297 11770
imp 812 11771
all 11772
all 11773
+ 4031 564
= 11775 213
imp 10772 11776
imp 812 11777
all 11778
all 11779
all 11780
spec 836 1115 837
spec 11781 1182 11782
spec 11774 1 11783
spec 11769 11633 11784
spec 11764 0 11785
mp 795 11786 843
= 1000 534
imp 5316 11788
imp 795 11789
= 1011 807
imp 1008 11791
imp 795 11792
all 11793
= 5323 213
imp 5322 11795
imp 812 11796
all 11797
all 11798
spec 10944 985 10945
spec 11799 1 11800
spec 11794 513 11801
spec 11790 8 11802
mp 795 11803 843
= 1050 617
imp 4262 11805
imp 604 11806
= 1059 536
imp 1056 11808
imp 604 11809
all 11810
= 5344 213
imp 4268 11812
imp 623 11813
all 11814
all 11815
+ 4092 637
= 11817 213
imp 10843 11818
imp 623 11819
all 11820
all 11821
all 11822
spec 653 512 666
spec 11823 745 11824
spec 11816 54 11825
spec 11811 512 11826
spec 11807 20 11827
mp 604 11828 672
mp 1039 11829 10970
mp 987 11804 11830
mp 11760 11787 11831
= 206 10977
imp 1122 11833
imp 10976 11834
= 353 11
imp 3367 11836
imp 1127 11837
all 11838
spec 9340 20 9341
spec 11839 10888 11840
spec 11835 10598 11841
mp 10975 11842 11028
mp 10714 11843 11263
subst 719 11758 11634 11832 11844
mp 11744 11757 11845
subst 11632 11635 11498 11743 11846
mp 11609 11631 11847
mp 10974 11848 11075
subst 11484 11499 11388 11608 11849
mp 11483 11497 11850
subst 11386 11389 10594 11482 11851
spec 193 10536 413
subst 11383 11384 10594 11852 11853
mp 11360 11382 11854
= 1 10889
spec 2279 10889 2280
= 1 746
spec 2284 746 2285
= 1 745
spec 2289 745 2290
spec 5480 1 5481
mp 2287 11862 2293
mp 11860 11861 11863
mp 11858 11859 11864
mp 11856 11857 11865
mp 11359 11855 11866
subst 10593 11270 10594 11358 11867
subst 10593 10594 10584 11268 11868
mp 10590 10591 11869
intro 11870
mp 10548 10588 11871
+ 10538 0
= 11873 10527
imp 11874 83
all 11875
imp 11876 83
+ 10552 0
= 11878 6291
imp 11879 83
all 11880
imp 11881 83
+ 6291 8
= 10558 11883
imp 11884 83
all 11885
imp 11886 83
imp 10518 11887
imp 11882 11888
+ 10728 0
= 11890 6282
imp 11891 83
all 11892
imp 11893 83
+ 10730 0
+ 6282 8
= 11895 11896
imp 11897 83
all 11898
imp 11899 83
imp 92 11900
imp 11894 11901
all 11902
+ 250 111
+ 11904 253
+ 11905 0
= 11906 96
imp 11907 83
all 11908
imp 11909 83
+ 11905 20
+ 11911 0
= 11912 119
imp 11913 83
all 11914
imp 11915 83
imp 92 11916
imp 11910 11917
all 11918
all 11919
spec 128 10583 413
spec 11920 10535 11921
spec 11903 20 11922
spec 11889 0 11923
+ 1541 0
= 11925 20
imp 11926 83
all 11927
imp 11928 83
= 2661 96
imp 11930 83
all 11931
imp 11932 83
= 11878 119
imp 11934 83
all 11935
imp 11936 83
imp 1628 11937
imp 11933 11938
+ 10727 0
= 11940 111
imp 11941 83
all 11942
imp 11943 83
+ 10877 0
= 11945 1541
imp 11946 83
all 11947
imp 11948 83
imp 92 11949
imp 11944 11950
all 11951
+ 11904 0
= 11953 96
imp 11954 83
all 11955
imp 11956 83
+ 11904 20
+ 11958 0
= 11959 119
imp 11960 83
all 11961
imp 11962 83
imp 92 11963
imp 11957 11964
all 11965
all 11966
spec 128 97 413
spec 11967 8 11968
spec 11952 9 11969
spec 11939 184 11970
= 2661 8
imp 11972 83
all 11973
imp 11974 83
imp 10887 11975
spec 94 97 413
spec 11976 8 11977
mp 102 11978 413
mp 11929 11971 11979
mp 368 11980 413
mp 11877 11924 11981
mp 105 11982 413
mp 10544 11872 11983
mp 10534 10537 11984
intro 11985
mp 10514 10526 11986
intro 11987
intro 11988
gen 11989
gen 11990
gen 11991
gen 11992
mp 374 413 11993
spec 173 0 413
spec 172 8 11995
s 273
+ 11997 0
= 11998 273
imp 11999 83
all 12000
imp 12001 83
spec 143 10 413
+ 9 130
+ 12004 0
= 12005 273
imp 12006 83
all 12007
imp 12008 83
= 11998 12004
imp 12010 83
all 12011
imp 12012 83
s 725
+ 12014 0
+ 130 288
= 12015 12016
imp 12017 83
all 12018
imp 12019 83
+ 12016 0
= 12021 8
imp 12022 83
all 12023
imp 12024 83
= 12015 8
imp 12026 83
all 12027
imp 12028 83
imp 12025 12029
imp 12020 12030
s 2824
+ 12032 0
= 12033 20
imp 12034 83
all 12035
imp 12036 83
= 12033 8
imp 12038 83
all 12039
imp 12040 83
imp 92 12041
imp 12037 12042
all 12043
+ 147 9
s 10
spec 109 12046 413
spec 12044 12045 12047
spec 12031 10 12048
+ 12046 1
= 12050 12045
spec 12011 1 413
+ 11997 1
= 12053 0
+ 489 2870
+ 55 12055
= 0 12004
= 12004 0
+ 2402 1823
+ 1654 1647
= 12060 12055
+ 497 491
+ 490 2870
= 12062 12063
+ 2408 1827
+ 55 12063
= 12065 12066
imp 12064 12067
imp 507 12068
+ 509 515
= 12070 8
+ 2415 1281
= 12072 536
imp 12071 12073
imp 507 12074
all 12075
= 3054 8
+ 2423 1288
= 12078 213
imp 12077 12079
imp 541 12080
all 12081
all 12082
+ 3058 564
= 12084 213
imp 1679 12085
imp 541 12086
all 12087
all 12088
all 12089
spec 580 1654 593
spec 12090 1647 12091
spec 12083 54 12092
spec 12076 12055 12093
spec 12069 0 12094
mp 507 12095 599
spec 3104 8 3117
mp 604 12097 672
mp 3099 12098 3128
mp 12061 12096 12099
+ 489 497
= 9 12101
+ 12101 0
= 12004 12103
imp 1877 12104
imp 12102 12105
= 12016 11
imp 3579 12107
imp 718 12108
all 12109
spec 730 9 731
spec 12110 2402 12111
spec 12106 1823 12112
mp 2456 12113 2504
mp 1861 12114 1921
subst 12058 12059 12056 12100 12115
refl 12045
law 12117
subst 12057 12045 12056 12116 12118
+ 12056 2510
+ 12055 1719
= 12121 12055
+ 12063 739
= 12123 12063
+ 12066 2512
= 12125 12066
imp 12124 12126
imp 507 12127
+ 511 2870
+ 12129 745
= 12130 8
+ 55 12129
+ 12132 798
= 12133 536
imp 12131 12134
imp 507 12135
all 12136
= 4581 8
+ 55 2871
+ 12139 805
= 12140 213
imp 12138 12141
imp 541 12142
all 12143
all 12144
+ 2894 96
= 12146 8
+ 3060 564
= 12148 213
imp 12147 12149
imp 541 12150
all 12151
all 12152
all 12153
spec 580 12055 593
spec 12154 1719 12155
spec 12145 54 12156
spec 12137 12055 12157
spec 12128 0 12158
mp 507 12159 599
spec 4627 8 4650
mp 507 12161 599
mp 4623 12162 4653
mp 12122 12160 12163
= 12046 12056
+ 489 12063
= 11997 12166
+ 12166 0
= 12053 12168
imp 2080 12169
imp 12167 12170
= 12014 8
+ 12014 1
= 12173 11
imp 2080 12174
imp 12172 12175
all 12176
= 12032 8
+ 12032 20
= 12179 11
imp 183 12180
imp 12178 12181
all 12182
all 12183
spec 190 12046 413
spec 12184 1 12185
spec 12177 12056 12186
spec 12171 2510 12187
= 11997 0
+ 54 10
+ 54 273
= 12191 0
+ 1655 1648
+ 1661 1664
= 12194 12066
imp 12064 12195
imp 604 12196
+ 607 610
= 12198 536
imp 12071 12199
imp 604 12200
all 12201
+ 616 2047
= 12203 213
imp 12077 12204
imp 623 12205
all 12206
all 12207
spec 1686 1647 1687
spec 12208 54 12209
spec 12202 12055 12210
spec 12197 0 12211
mp 604 12212 672
mp 12061 12213 12099
= 10 1648
= 12191 1700
imp 1646 12216
imp 894 12217
+ 54 725
= 12219 11
imp 3389 12220
imp 883 12221
all 12222
spec 889 10 890
spec 12223 1655 12224
spec 12218 1648 12225
mp 1698 12226 1716
mp 12215 12227 1924
subst 12192 12193 12056 12214 12228
spec 193 10 413
subst 12189 12190 12056 12229 12230
mp 12165 12188 12231
mp 2540 12232 2644
subst 12054 12120 12056 12164 12233
subst 12054 12056 12045 12119 12234
mp 12051 12052 12235
intro 12236
mp 12013 12049 12237
= 131 288
imp 12239 83
all 12240
imp 12241 83
= 12021 352
imp 12243 83
all 12244
imp 12245 83
imp 1628 12246
imp 12242 12247
= 1548 275
imp 12249 83
all 12250
imp 12251 83
+ 275 8
= 1553 12253
imp 12254 83
all 12255
imp 12256 83
imp 92 12257
imp 12252 12258
all 12259
spec 1575 9 1576
spec 12260 9 12261
spec 12248 0 12262
mp 378 12263 413
mp 166 12264 413
mp 12009 12238 12265
mp 12002 12003 12266
intro 12267
mp 224 9995 12268
mp 158 11996 12269
mp 334 6281 2678
mp 92 12270 12271
intro 12272
intro 12273
gen 12274
gen 12275
mp 382 11994 12276
intro 12277
mp 385 10513 12278
intro 12279
mp 388 6278 12280
intro 12281
mp 391 2758 12282
intro 12283
mp 394 2682 12284
intro 12285
mp 397 2338 12286
intro 12287
mp 400 2337 12288
intro 12289
mp 403 2336 12290
intro 12291
mp 406 1935 12292
intro 12293
mp 409 1590 12294
intro 12295
mp 412 413 12296
imp 260 83
= 249 2940
s 2940
= 725 12300
= 96 248
= 0 111
imp 12303 183
imp 12302 12304
imp 12301 12305
imp 12299 12306
= 9827 6404
s 6404
= 12253 12309
= 111 251
= 0 203
imp 12312 88
imp 12311 12313
imp 12310 12314
imp 12308 12315
all 12316
+ 12300 202
v n10
= 12318 12319
s 12319
= 273 12321
= 20 12300
= 0 202
imp 12324 88
imp 12323 12325
imp 12322 12326
imp 12320 12327
all 12328
all 12329
+ 12309 96
v n11
= 12331 12332
s 12332
= 273 12334
= 20 12309
imp 281 88
imp 12336 12337
imp 12335 12338
imp 12333 12339
all 12340
all 12341
all 12342
v n12
= 2824 12344
s 12344
= 273 12346
= 20 275
imp 12348 12337
imp 12347 12349
imp 12345 12350
all 12351
all 12352
all 12353
all 12354
= 2824 203
= 273 253
imp 12357 12349
imp 12356 12358
all 12359
all 12360
all 12361
all 12362
all 12363
+ 3149 248
+ 12365 96
+ 12366 8
+ 12367 20
s 12368
+ 12369 0
= 12370 12368
imp 12371 83
all 12372
imp 12373 83
+ 2824 253
+ 12375 20
+ 12376 0
+ 12377 8
spec 143 12378 413
+ 202 725
+ 12380 253
+ 12381 111
+ 12382 9
+ 12383 0
= 12384 12368
imp 12385 83
all 12386
imp 12387 83
= 12370 12383
imp 12389 83
all 12390
imp 12391 83
+ 5529 251
+ 12393 111
+ 12394 20
+ 12395 96
s 12396
+ 12397 0
+ 250 2824
+ 12399 248
+ 12400 203
+ 12401 130
= 12398 12402
imp 12403 83
all 12404
imp 12405 83
+ 12402 0
= 12407 8
imp 12408 83
all 12409
imp 12410 83
= 12398 8
imp 12412 83
all 12413
imp 12414 83
imp 12411 12415
imp 12406 12416
+ 251 202
+ 12418 12300
+ 12419 203
+ 12420 96
+ 12421 111
s 12422
+ 12423 0
= 12424 20
imp 12425 83
all 12426
imp 12427 83
= 12424 8
imp 12429 83
all 12430
imp 12431 83
imp 92 12432
imp 12428 12433
all 12434
+ 203 273
+ 12436 275
+ 12437 96
+ 12438 147
s 12378
spec 109 12440 413
spec 12435 12439 12441
spec 12417 12378 12442
+ 12440 1
= 12444 12439
spec 12390 1 413
+ 12369 1
= 12447 0
s 2870
+ 545 12449
+ 528 12450
+ 511 12451
+ 490 12452
+ 489 12453
+ 55 12454
= 0 12383
= 12383 0
+ 51 4661
+ 12458 6364
+ 4661 3728
= 12460 12454
+ 6371 6369
+ 1017 12449
+ 545 12463
+ 528 12464
+ 511 12465
+ 490 12466
= 12462 12467
+ 51 6371
+ 12469 6374
+ 55 12467
= 12470 12471
imp 12468 12472
imp 604 12473
+ 8301 6381
= 12475 8
+ 51 8301
+ 12477 6385
= 12478 536
imp 12476 12479
imp 604 12480
all 12481
+ 8311 6393
= 12483 8
+ 51 8311
+ 12485 6397
= 12486 213
imp 12484 12487
imp 623 12488
all 12489
all 12490
+ 51 8326
+ 12492 637
= 12493 213
imp 8328 12494
imp 623 12495
all 12496
all 12497
all 12498
spec 653 4661 666
spec 12499 3728 12500
spec 12491 54 12501
spec 12482 12454 12502
spec 12474 0 12503
mp 604 12504 672
+ 2897 3591
= 12506 12453
+ 4455 3603
= 12508 12466
+ 4458 3608
+ 55 12466
= 12510 12511
imp 12509 12512
imp 507 12513
+ 4468 3616
= 12515 8
+ 4471 3621
= 12517 536
imp 12516 12518
imp 507 12519
all 12520
+ 4482 3630
= 12522 8
+ 4485 3633
= 12524 213
imp 12523 12525
imp 541 12526
all 12527
all 12528
spec 8368 3591 8369
spec 12529 54 12530
spec 12521 12453 12531
spec 12514 8 12532
mp 507 12533 599
+ 2896 3590
= 12535 12452
+ 4454 3602
= 12537 12465
+ 4509 3659
+ 55 12465
= 12539 12540
imp 12538 12541
imp 507 12542
+ 4467 3615
= 12544 8
+ 4517 3668
= 12546 536
imp 12545 12547
imp 507 12548
all 12549
+ 4481 3629
= 12551 8
+ 4526 3678
= 12553 213
imp 12552 12554
imp 541 12555
all 12556
all 12557
spec 8400 3590 8401
spec 12558 54 12559
spec 12550 12452 12560
spec 12543 20 12561
mp 507 12562 599
+ 2895 544
= 12564 12451
+ 4453 560
= 12566 12464
+ 4550 778
+ 55 12464
= 12568 12569
imp 12567 12570
imp 507 12571
+ 4466 3197
= 12573 8
+ 4558 3701
= 12575 536
imp 12574 12576
imp 507 12577
all 12578
+ 4480 3214
= 12580 8
+ 4567 3709
= 12582 213
imp 12581 12583
imp 541 12584
all 12585
all 12586
spec 8432 544 8433
spec 12587 54 12588
spec 12579 12451 12589
spec 12572 96 12590
mp 507 12591 599
+ 2894 543
= 12593 12450
+ 4452 559
= 12595 12463
+ 4591 636
+ 55 12463
= 12597 12598
imp 12596 12599
imp 507 12600
+ 4465 2921
= 12602 8
+ 4599 3334
= 12604 536
imp 12603 12605
imp 507 12606
all 12607
+ 4479 2942
= 12609 8
+ 4608 3342
= 12611 213
imp 12610 12612
imp 541 12613
all 12614
all 12615
spec 8464 543 8465
spec 12616 54 12617
spec 12608 12450 12618
spec 12601 111 12619
mp 507 12620 599
+ 2870 54
= 12622 12449
+ 3101 674
+ 55 12449
= 12624 12625
imp 12623 12626
imp 507 12627
= 12622 8
= 12624 536
imp 12629 12630
imp 507 12631
all 12632
= 12624 213
imp 12629 12634
imp 541 12635
all 12636
all 12637
spec 4646 54 4647
spec 12638 54 12639
spec 12633 12449 12640
spec 12628 203 12641
mp 507 12642 599
= 12622 0
s 4622
= 12645 147
refl 12645
law 12647
subst 12646 4622 2870 4653 12648
addS 2870 1
law 12650
subst 12644 12645 12449 12649 12651
mp 12623 12643 12652
mp 12594 12621 12653
mp 12565 12592 12654
mp 12536 12563 12655
mp 12507 12534 12656
mp 12461 12505 12657
= 12438 12458
+ 496 6371
= 12382 12660
+ 12660 0
= 12383 12662
imp 735 12663
imp 12661 12664
= 12401 8
= 12402 11
imp 1877 12667
imp 12666 12668
all 12669
+ 2940 3149
+ 12671 251
+ 12672 202
= 12673 8
+ 12673 20
= 12675 11
imp 183 12676
imp 12674 12677
all 12678
all 12679
spec 190 12438 413
spec 12680 147 12681
spec 12670 12458 12682
spec 12665 6364 12683
= 12382 0
+ 508 2895
+ 490 12686
+ 489 12687
+ 51 12688
+ 12689 7735
+ 12688 3773
= 12691 4661
+ 525 4453
+ 511 12693
+ 490 12694
+ 12695 7739
= 12696 6371
+ 51 12695
+ 12698 7743
= 12699 12469
imp 12697 12700
imp 795 12701
+ 542 4466
+ 528 12703
+ 511 12704
+ 12705 7748
= 12706 8
+ 51 12705
+ 12708 7752
= 12709 807
imp 12707 12710
imp 795 12711
all 12712
+ 558 4480
+ 545 12714
+ 528 12715
+ 12716 7760
= 12717 8
+ 51 12716
+ 12719 7764
= 12720 213
imp 12718 12721
imp 812 12722
all 12723
all 12724
+ 2920 8323
+ 1017 12726
+ 545 12727
+ 12728 96
= 12729 8
+ 51 12728
+ 12731 564
= 12732 213
imp 12730 12733
imp 812 12734
all 12735
all 12736
all 12737
spec 836 12688 837
spec 12738 3773 12739
spec 12725 1 12740
spec 12713 4661 12741
spec 12702 0 12742
mp 795 12743 843
+ 12687 3593
= 12745 2897
+ 12694 3605
= 12747 4455
+ 55 12694
+ 12749 3609
= 12750 4458
imp 12748 12751
imp 507 12752
+ 12704 3618
= 12754 8
+ 55 12704
+ 12756 3622
= 12757 536
imp 12755 12758
imp 507 12759
all 12760
+ 12715 7759
= 12762 8
+ 55 12715
+ 12764 7800
= 12765 213
imp 12763 12766
imp 541 12767
all 12768
all 12769
+ 12727 96
= 12771 8
+ 55 12727
+ 12773 564
= 12774 213
imp 12772 12775
imp 541 12776
all 12777
all 12778
all 12779
spec 580 12687 593
spec 12780 3593 12781
spec 12770 54 12782
spec 12761 2897 12783
spec 12753 8 12784
mp 507 12785 599
+ 12686 3592
= 12787 2896
+ 12693 3604
= 12789 4454
+ 55 12693
+ 12791 3660
= 12792 4509
imp 12790 12793
imp 507 12794
+ 12703 3617
= 12796 8
+ 55 12703
+ 12798 3669
= 12799 536
imp 12797 12800
imp 507 12801
all 12802
+ 12714 7758
= 12804 8
+ 55 12714
+ 12806 7833
= 12807 213
imp 12805 12808
imp 541 12809
all 12810
all 12811
+ 12726 96
= 12813 8
+ 55 12726
+ 12815 564
= 12816 213
imp 12814 12817
imp 541 12818
all 12819
all 12820
all 12821
spec 580 12686 593
spec 12822 3592 12823
spec 12812 54 12824
spec 12803 2896 12825
spec 12795 20 12826
mp 507 12827 599
+ 51 4453
+ 12829 3695
= 12830 4550
imp 8407 12831
imp 604 12832
+ 51 4466
+ 12834 3702
= 12835 536
imp 4557 12836
imp 604 12837
all 12838
+ 51 4480
+ 12840 7863
= 12841 213
imp 8416 12842
imp 623 12843
all 12844
all 12845
+ 51 8323
+ 12847 637
= 12848 213
imp 8424 12849
imp 623 12850
all 12851
all 12852
all 12853
spec 653 2895 666
spec 12854 767 12855
spec 12846 54 12856
spec 12839 2895 12857
spec 12833 96 12858
mp 604 12859 672
mp 4543 12860 8474
mp 12788 12828 12861
mp 12746 12786 12862
mp 12692 12744 12863
= 12437 12689
+ 496 12695
= 12381 12866
+ 12866 0
= 12382 12868
imp 3367 12869
imp 12867 12870
= 12400 8
= 12401 11
imp 3373 12873
imp 12872 12874
all 12875
= 12672 8
+ 12672 20
= 12878 11
imp 183 12879
imp 12877 12880
all 12881
all 12882
spec 190 12437 413
spec 12883 96 12884
spec 12876 12689 12885
spec 12871 7735 12886
= 12381 0
+ 490 2891
+ 489 12889
+ 51 12890
+ 508 2888
+ 195 12892
+ 496 12893
+ 51 12894
+ 12891 12895
+ 12890 12894
= 12897 12688
+ 511 2909
+ 490 12899
+ 525 2906
+ 508 12901
+ 195 12902
+ 12900 12903
= 12904 12695
+ 51 12900
+ 51 12903
+ 12906 12907
= 12908 12698
imp 12905 12909
imp 795 12910
+ 528 2928
+ 511 12912
+ 542 2922
+ 525 12914
+ 508 12915
+ 12913 12916
= 12917 8
+ 51 12913
+ 51 12916
+ 12919 12920
= 12921 807
imp 12918 12922
imp 795 12923
all 12924
+ 2920 4870
+ 558 12926
+ 545 12927
+ 528 12928
+ 558 2943
+ 542 12930
+ 525 12931
+ 12929 12932
= 12933 8
+ 51 12929
+ 51 12932
+ 12935 12936
= 12937 213
imp 12934 12938
imp 812 12939
all 12940
all 12941
+ 2941 6406
+ 2920 12943
+ 1017 12944
+ 545 12945
+ 12946 96
= 12947 8
+ 51 12946
+ 12949 564
= 12950 213
imp 12948 12951
imp 812 12952
all 12953
all 12954
all 12955
spec 836 12890 837
spec 12956 12894 12957
spec 12942 1 12958
spec 12925 12688 12959
spec 12911 0 12960
mp 795 12961 843
+ 12889 12893
= 12963 12687
+ 12899 12902
= 12965 12694
+ 55 12899
+ 51 12902
+ 12967 12968
= 12969 12749
imp 12966 12970
imp 507 12971
+ 12912 12915
= 12973 8
+ 55 12912
+ 51 12915
+ 12975 12976
= 12977 536
imp 12974 12978
imp 507 12979
all 12980
+ 12928 12931
= 12982 8
+ 55 12928
+ 51 12931
+ 12984 12985
= 12986 213
imp 12983 12987
imp 541 12988
all 12989
all 12990
+ 12945 96
= 12992 8
+ 55 12945
+ 12994 564
= 12995 213
imp 12993 12996
imp 541 12997
all 12998
all 12999
all 13000
spec 580 12889 593
spec 13001 12893 13002
spec 12991 54 13003
spec 12981 12687 13004
spec 12972 8 13005
mp 507 13006 599
+ 2891 12892
= 13008 12686
+ 2909 12901
= 13010 12693
+ 55 2909
+ 51 12901
+ 13012 13013
= 13014 12791
imp 13011 13015
imp 507 13016
+ 2928 12914
= 13018 8
+ 55 2928
+ 51 12914
+ 13020 13021
= 13022 536
imp 13019 13023
imp 507 13024
all 13025
+ 12927 12930
= 13027 8
+ 55 12927
+ 51 12930
+ 13029 13030
= 13031 213
imp 13028 13032
imp 541 13033
all 13034
all 13035
+ 12944 96
= 13037 8
+ 55 12944
+ 13039 564
= 13040 213
imp 13038 13041
imp 541 13042
all 13043
all 13044
all 13045
spec 580 2891 593
spec 13046 12892 13047
spec 13036 54 13048
spec 13026 12686 13049
spec 13017 20 13050
mp 507 13051 599
+ 1249 2888
= 13053 2895
+ 1260 2906
= 13055 4453
+ 51 2906
+ 3022 13057
= 13058 12829
imp 13056 13059
imp 795 13060
+ 2927 2922
= 13062 8
+ 51 2922
+ 3031 13064
= 13065 807
imp 13063 13066
imp 795 13067
all 13068
+ 12926 2943
= 13070 8
+ 51 12926
+ 51 2943
+ 13072 13073
= 13074 213
imp 13071 13075
imp 812 13076
all 13077
all 13078
+ 12943 96
= 13080 8
+ 51 12943
+ 13082 564
= 13083 213
imp 13081 13084
imp 812 13085
all 13086
all 13087
all 13088
spec 836 1249 837
spec 13089 2888 13090
spec 13079 1 13091
spec 13069 2895 13092
spec 13061 96 13093
mp 795 13094 843
+ 1305 3066
= 13096 4591
imp 6534 13097
imp 604 13098
+ 3075 3074
= 13100 536
imp 5819 13101
imp 604 13102
all 13103
+ 51 4870
+ 13105 3084
= 13106 213
imp 6543 13107
imp 623 13108
all 13109
all 13110
+ 51 6406
+ 13112 637
= 13113 213
imp 6551 13114
imp 623 13115
all 13116
all 13117
all 13118
spec 653 1248 666
spec 13119 543 13120
spec 13111 54 13121
spec 13104 2894 13122
spec 13099 111 13123
mp 604 13124 672
mp 5806 13125 6568
mp 13054 13095 13126
mp 13009 13052 13127
mp 12964 13007 13128
mp 12898 12962 13129
= 275 12895
= 12436 12891
+ 496 12900
= 12380 13133
= 253 0
+ 13133 0
= 12381 13136
imp 13135 13137
imp 13134 13138
= 12399 8
= 248 0
= 12400 11
imp 13141 13142
imp 13140 13143
all 13144
= 12671 8
+ 12671 20
= 13147 11
imp 183 13148
imp 13146 13149
all 13150
all 13151
spec 190 12436 413
spec 13152 275 13153
spec 13145 12891 13154
spec 13139 12895 13155
= 12380 0
+ 489 5712
+ 51 13158
+ 6604 13159
+ 4307 13158
= 13161 12890
+ 490 5720
+ 6609 13163
= 13164 12900
+ 51 13163
+ 6613 13166
= 13167 12906
imp 13165 13168
imp 795 13169
+ 511 5729
+ 6619 13171
= 13172 8
+ 51 13171
+ 6623 13174
= 13175 807
imp 13173 13176
imp 795 13177
all 13178
+ 528 8895
+ 6630 13180
= 13181 8
+ 51 13180
+ 6634 13183
= 13184 213
imp 13182 13185
imp 812 13186
all 13187
all 13188
spec 9383 13158 9384
spec 13189 1 13190
spec 13179 12890 13191
spec 13170 0 13192
mp 795 13193 843
+ 3968 5712
= 13195 12889
+ 3977 5720
= 13197 12899
+ 55 5720
+ 4144 13199
= 13200 12967
imp 13198 13201
imp 604 13202
+ 3989 5729
= 13204 8
+ 55 5729
+ 4154 13206
= 13207 536
imp 13205 13208
imp 604 13209
all 13210
+ 4166 8895
= 13212 8
+ 55 8895
+ 4169 13214
= 13215 213
imp 13213 13216
imp 623 13217
all 13218
all 13219
+ 9408 637
= 13221 213
imp 9407 13222
imp 623 13223
all 13224
all 13225
all 13226
spec 653 3968 666
spec 13227 5712 13228
spec 13220 54 13229
spec 13211 12889 13230
spec 13203 8 13231
mp 604 13232 672
+ 3967 3590
= 13234 2891
+ 3976 3602
= 13236 2909
+ 4023 5755
= 13238 13012
imp 13237 13239
imp 604 13240
+ 3988 3615
= 13242 8
+ 4031 5763
= 13244 536
imp 13243 13245
imp 604 13246
all 13247
+ 4165 3629
= 13249 8
+ 4211 8991
= 13251 213
imp 13250 13252
imp 623 13253
all 13254
all 13255
+ 9440 637
= 13257 213
imp 9439 13258
imp 623 13259
all 13260
all 13261
all 13262
spec 653 3967 666
spec 13263 3590 13264
spec 13256 54 13265
spec 13248 2891 13266
spec 13241 20 13267
mp 604 13268 672
= 10795 1249
= 10802 1260
+ 1022 778
= 13272 3022
imp 13271 13273
imp 795 13274
+ 3987 3197
= 13276 8
+ 4058 3701
= 13278 807
imp 13277 13279
imp 795 13280
all 13281
+ 4164 3214
= 13283 8
+ 4248 3709
= 13285 213
imp 13284 13286
imp 812 13287
all 13288
all 13289
spec 9479 544 9480
spec 13290 1 13291
spec 13282 1249 13292
spec 13275 96 13293
mp 795 13294 843
= 10836 1305
imp 9051 13296
imp 795 13297
+ 4092 3334
= 13299 807
imp 5195 13300
imp 795 13301
all 13302
+ 4284 3342
= 13304 213
imp 9060 13305
imp 812 13306
all 13307
all 13308
+ 9502 564
= 13310 213
imp 9068 13311
imp 812 13312
all 13313
all 13314
all 13315
spec 836 546 837
spec 13316 543 13317
spec 13309 1 13318
spec 13303 1248 13319
spec 13298 111 13320
mp 795 13321 843
mp 5181 13322 9085
mp 13270 13295 13323
mp 13235 13269 13324
mp 13196 13233 13325
mp 13162 13194 13326
= 273 13159
= 12380 9525
imp 3389 13329
imp 9524 13330
= 2824 0
= 12399 11
imp 13332 13333
imp 4318 13334
all 13335
spec 9539 273 9540
spec 13336 6604 13337
spec 13331 13159 13338
mp 6804 13339 8114
+ 9550 7515
+ 8862 4400
= 13342 13158
+ 8870 7520
= 13344 13163
+ 9556 7524
= 13346 13166
imp 13345 13347
imp 795 13348
+ 8882 7530
= 13350 8
+ 9563 7534
= 13352 807
imp 13351 13353
imp 795 13354
all 13355
+ 8896 7542
= 13357 8
+ 9571 7546
= 13359 213
imp 13358 13360
imp 812 13361
all 13362
all 13363
+ 9582 564
= 13365 213
imp 9581 13366
imp 812 13367
all 13368
all 13369
all 13370
spec 836 8862 837
spec 13371 4400 13372
spec 13364 1 13373
spec 13356 13158 13374
spec 13349 0 13375
mp 795 13376 843
+ 5723 4145
= 13378 13199
imp 9599 13379
imp 604 13380
+ 5732 4155
= 13382 536
imp 9605 13383
imp 604 13384
all 13385
+ 8948 7583
= 13387 213
imp 9612 13388
imp 623 13389
all 13390
all 13391
+ 9621 637
= 13393 213
imp 9620 13394
imp 623 13395
all 13396
all 13397
all 13398
spec 653 5712 666
spec 13399 4132 13400
spec 13392 54 13401
spec 13386 5712 13402
spec 13381 8 13403
mp 604 13404 672
mp 9597 13405 9664
mp 13343 13377 13406
= 725 9670
imp 183 13408
imp 9669 13409
spec 3568 9550 3576
spec 13410 7515 13411
mp 9667 13412 9755
mp 7709 13413 8029
subst 3389 13341 13159 13407 13414
mp 13328 13340 13415
subst 13157 13160 12891 13327 13416
mp 13132 13156 13417
= 581 0
+ 7734 7122
+ 3728 3892
= 13421 12894
+ 6369 7127
= 13423 12903
+ 7742 7131
= 13425 12907
imp 13424 13426
imp 795 13427
+ 6381 7137
= 13429 8
+ 7751 7141
= 13431 807
imp 13430 13432
imp 795 13433
all 13434
+ 6393 7149
= 13436 8
+ 7763 7156
= 13438 213
imp 13437 13439
imp 812 13440
all 13441
all 13442
spec 7783 3892 7784
spec 13443 1 13444
spec 13435 12894 13445
spec 13428 0 13446
mp 795 13447 843
+ 3591 3175
= 13449 12893
+ 3603 3187
= 13451 12902
+ 3608 3191
= 13453 12968
imp 13452 13454
imp 795 13455
+ 3616 3203
= 13457 8
+ 3621 3207
= 13459 807
imp 13458 13460
imp 795 13461
all 13462
+ 3630 7148
= 13464 8
+ 3633 7199
= 13466 213
imp 13465 13467
imp 812 13468
all 13469
all 13470
spec 7816 3175 7817
spec 13471 1 13472
spec 13463 12893 13473
spec 13456 8 13474
mp 795 13475 843
+ 3590 3174
= 13477 12892
+ 3602 3186
= 13479 12901
+ 3659 3246
= 13481 13013
imp 13480 13482
imp 795 13483
+ 3615 3202
= 13485 8
+ 3668 3255
= 13487 807
imp 13486 13488
imp 795 13489
all 13490
+ 3629 6864
= 13492 8
+ 3678 7240
= 13494 213
imp 13493 13495
imp 812 13496
all 13497
all 13498
spec 7849 3174 7850
spec 13499 1 13500
spec 13491 12892 13501
spec 13484 20 13502
mp 795 13503 843
= 3286 2906
+ 778 2175
= 13506 13057
imp 13505 13507
imp 795 13508
+ 3701 3296
= 13510 807
imp 3294 13511
imp 795 13512
all 13513
+ 3214 6863
= 13515 8
+ 3709 7001
= 13517 213
imp 13516 13518
imp 812 13519
all 13520
all 13521
spec 8234 1006 8235
spec 13522 1 13523
spec 13514 2888 13524
spec 13509 96 13525
mp 795 13526 843
= 3327 3066
imp 7671 13528
imp 604 13529
= 3336 536
imp 3333 13531
imp 604 13532
all 13533
+ 3342 7041
= 13535 213
imp 7680 13536
imp 623 13537
all 13538
all 13539
spec 8642 766 8643
spec 13540 54 13541
spec 13534 543 13542
spec 13530 111 13543
mp 604 13544 672
mp 3320 13545 7703
mp 3281 13527 13546
mp 13478 13504 13547
mp 13450 13476 13548
mp 13422 13448 13549
= 581 7892
imp 3373 13551
imp 7891 13552
+ 54 202
= 13554 11
imp 6808 13555
imp 883 13556
all 13557
spec 889 111 890
spec 13558 7734 13559
spec 13553 7122 13560
mp 7889 13561 7926
mp 7353 13562 7441
subst 13419 13420 12895 13550 13563
spec 193 111 413
subst 13135 3734 12895 13564 13565
mp 13131 13418 13566
subst 12888 12896 12689 13130 13567
mp 12865 12887 13568
mp 7888 13569 7982
subst 12685 12690 12458 12864 13570
mp 12659 12684 13571
mp 6574 13572 8284
subst 12457 12459 12455 12658 13573
refl 12439
law 13575
subst 12456 12439 12455 13574 13576
+ 12455 8290
+ 12454 8118
= 13579 12454
+ 12467 8123
= 13581 12467
+ 12471 8296
= 13583 12471
imp 13582 13584
imp 507 13585
+ 2925 12449
+ 1017 13587
+ 545 13588
+ 528 13589
+ 511 13590
+ 13591 8131
= 13592 8
+ 55 13591
+ 13594 8305
= 13595 536
imp 13593 13596
imp 507 13597
all 13598
+ 4162 12449
+ 2925 13600
+ 1017 13601
+ 545 13602
+ 528 13603
+ 13604 8140
= 13605 8
+ 55 13604
+ 13607 8315
= 13608 213
imp 13606 13609
imp 541 13610
all 13611
all 13612
+ 6405 12449
+ 4162 13614
+ 2925 13615
+ 1017 13616
+ 545 13617
+ 13618 96
= 13619 8
+ 55 13618
+ 13621 564
= 13622 213
imp 13620 13623
imp 541 13624
all 13625
all 13626
all 13627
spec 580 12454 593
spec 13628 8118 13629
spec 13613 54 13630
spec 13599 12454 13631
spec 13586 0 13632
mp 507 13633 599
+ 12453 4132
= 13635 12453
+ 12466 4141
= 13637 12466
+ 12511 4459
= 13639 12511
imp 13638 13640
imp 507 13641
+ 13590 4151
= 13643 8
+ 55 13590
+ 13645 4472
= 13646 536
imp 13644 13647
imp 507 13648
all 13649
+ 13603 7541
= 13651 8
+ 55 13603
+ 13653 8180
= 13654 213
imp 13652 13655
imp 541 13656
all 13657
all 13658
+ 13617 96
= 13660 8
+ 55 13617
+ 13662 564
= 13663 213
imp 13661 13664
imp 541 13665
all 13666
all 13667
all 13668
spec 580 12453 593
spec 13669 4132 13670
spec 13659 54 13671
spec 13650 12453 13672
spec 13642 8 13673
mp 507 13674 599
+ 12452 3399
= 13676 12452
+ 12465 3411
= 13678 12465
+ 12540 4194
= 13680 12540
imp 13679 13681
imp 507 13682
+ 13589 3424
= 13684 8
+ 55 13589
+ 13686 4202
= 13687 536
imp 13685 13688
imp 507 13689
all 13690
+ 13602 7151
= 13692 8
+ 55 13602
+ 13694 7616
= 13695 213
imp 13693 13696
imp 541 13697
all 13698
all 13699
+ 13616 96
= 13701 8
+ 55 13616
+ 13703 564
= 13704 213
imp 13702 13705
imp 541 13706
all 13707
all 13708
all 13709
spec 580 12452 593
spec 13710 3399 13711
spec 13700 54 13712
spec 13691 12452 13713
spec 13683 20 13714
mp 507 13715 599
+ 12451 767
= 13717 12451
+ 12464 3410
= 13719 12464
+ 12569 3504
= 13721 12569
imp 13720 13722
imp 507 13723
+ 13588 3423
= 13725 8
+ 55 13588
+ 13727 3512
= 13728 536
imp 13726 13729
imp 507 13730
all 13731
+ 13601 7150
= 13733 8
+ 55 13601
+ 13735 7279
= 13736 213
imp 13734 13737
imp 541 13738
all 13739
all 13740
+ 13615 96
= 13742 8
+ 55 13615
+ 13744 564
= 13745 213
imp 13743 13746
imp 541 13747
all 13748
all 13749
all 13750
spec 580 12451 593
spec 13751 767 13752
spec 13741 54 13753
spec 13732 12451 13754
spec 13724 96 13755
mp 507 13756 599
+ 12450 766
= 13758 12450
+ 12463 2171
= 13760 12463
+ 12598 3527
= 13762 12598
imp 13761 13763
imp 507 13764
+ 13587 3200
= 13766 8
+ 55 13587
+ 13768 3533
= 13769 536
imp 13767 13770
imp 507 13771
all 13772
+ 13600 6862
= 13774 8
+ 55 13600
+ 13776 7316
= 13777 213
imp 13775 13778
imp 541 13779
all 13780
all 13781
+ 13614 96
= 13783 8
+ 55 13614
+ 13785 564
= 13786 213
imp 13784 13787
imp 541 13788
all 13789
all 13790
all 13791
spec 580 12450 593
spec 13792 766 13793
spec 13782 54 13794
spec 13773 12450 13795
spec 13765 111 13796
mp 507 13797 599
+ 12449 1
= 13799 12449
+ 12625 845
= 13801 12625
imp 13800 13802
imp 507 13803
= 13799 8
= 13801 536
imp 13805 13806
imp 507 13807
all 13808
= 13801 213
imp 13805 13810
imp 541 13811
all 13812
all 13813
+ 12449 96
= 13815 8
+ 12625 564
= 13817 213
imp 13816 13818
imp 541 13819
all 13820
all 13821
all 13822
spec 580 12449 593
spec 13823 1 13824
spec 13814 54 13825
spec 13809 12449 13826
spec 13804 203 13827
mp 507 13828 599
spec 3 12449 413
mp 13800 13829 13830
mp 13759 13798 13831
mp 13718 13757 13832
mp 13677 13716 13833
mp 13636 13675 13834
mp 13580 13634 13835
= 12440 12455
+ 489 12467
= 12369 13838
+ 13838 0
= 12447 13840
imp 2080 13841
imp 13839 13842
= 12397 8
+ 12397 1
= 13845 11
imp 2080 13846
imp 13844 13847
all 13848
= 12423 8
+ 12423 20
= 13851 11
imp 183 13852
imp 13850 13853
all 13854
all 13855
spec 190 12440 413
spec 13856 1 13857
spec 13849 12455 13858
spec 13843 8290 13859
= 12369 0
+ 54 12378
+ 54 12368
= 13863 0
+ 7734 6359
+ 3728 4661
= 13866 12454
+ 6369 6371
= 13868 12467
+ 7742 6376
= 13870 12471
imp 13869 13871
imp 604 13872
+ 6381 8301
= 13874 8
+ 7751 8304
= 13876 536
imp 13875 13877
imp 604 13878
all 13879
+ 6393 8311
= 13881 8
+ 7763 8314
= 13883 213
imp 13882 13884
imp 623 13885
all 13886
all 13887
spec 8156 4661 8157
spec 13888 54 13889
spec 13880 12454 13890
spec 13873 0 13891
mp 604 13892 672
+ 3591 2897
= 13894 12453
+ 3603 4455
= 13896 12466
+ 3608 4458
= 13898 12511
imp 13897 13899
imp 604 13900
+ 3616 4468
= 13902 8
+ 3621 4471
= 13904 536
imp 13903 13905
imp 604 13906
all 13907
+ 3630 4482
= 13909 8
+ 3633 4485
= 13911 213
imp 13910 13912
imp 623 13913
all 13914
all 13915
spec 8563 2897 8564
spec 13916 54 13917
spec 13908 12453 13918
spec 13901 8 13919
mp 604 13920 672
+ 3590 2896
= 13922 12452
+ 3602 4454
= 13924 12465
+ 3659 4509
= 13926 12540
imp 13925 13927
imp 604 13928
+ 3615 4467
= 13930 8
+ 3668 4517
= 13932 536
imp 13931 13933
imp 604 13934
all 13935
+ 3629 4481
= 13937 8
+ 3678 4526
= 13939 213
imp 13938 13940
imp 623 13941
all 13942
all 13943
spec 8592 2896 8593
spec 13944 54 13945
spec 13936 12452 13946
spec 13929 20 13947
mp 604 13948 672
+ 544 2895
= 13950 12451
+ 560 4453
= 13952 12464
+ 778 4550
= 13954 12569
imp 13953 13955
imp 604 13956
+ 3197 4466
= 13958 8
+ 3701 4558
= 13960 536
imp 13959 13961
imp 604 13962
all 13963
+ 3214 4480
= 13965 8
+ 3709 4567
= 13967 213
imp 13966 13968
imp 623 13969
all 13970
all 13971
spec 7877 2895 7878
spec 13972 54 13973
spec 13964 12451 13974
spec 13957 96 13975
mp 604 13976 672
+ 543 2894
= 13978 12450
+ 559 4452
= 13980 12463
+ 636 4591
= 13982 12598
imp 13981 13983
imp 604 13984
+ 2921 4465
= 13986 8
+ 3334 4599
= 13988 536
imp 13987 13989
imp 604 13990
all 13991
+ 2942 4479
= 13993 8
+ 3342 4608
= 13995 213
imp 13994 13996
imp 623 13997
all 13998
all 13999
spec 8642 2894 8643
spec 14000 54 14001
spec 13992 12450 14002
spec 13985 111 14003
mp 604 14004 672
+ 54 2870
= 14006 12449
+ 674 3101
= 14008 12625
imp 14007 14009
imp 604 14010
= 14006 8
= 14008 536
imp 14012 14013
imp 604 14014
all 14015
= 14008 213
imp 14012 14017
imp 623 14018
all 14019
all 14020
spec 699 2870 700
spec 14021 54 14022
spec 14016 12449 14023
spec 14011 203 14024
mp 604 14025 672
= 14006 0
+ 0 54
= 192 14028
spec 18 54 413
spec 14029 2870 14030
subst 14027 12622 12449 12652 14031
mp 14007 14026 14032
mp 13979 14005 14033
mp 13951 13977 14034
mp 13923 13949 14035
mp 13895 13921 14036
mp 13867 13893 14037
= 12378 6359
= 12368 0
= 13863 7892
imp 14040 14041
imp 7891 14042
= 12396 0
+ 54 12396
= 14045 11
imp 14044 14046
imp 883 14047
all 14048
spec 889 12378 890
spec 14049 7734 14050
spec 14043 6359 14051
mp 7889 14052 7926
+ 496 2897
+ 55 14054
+ 14055 7515
+ 14054 4400
= 14057 4661
+ 195 4455
+ 14059 7520
= 14060 6371
+ 55 14059
+ 14062 7524
= 14063 6376
imp 14061 14064
imp 507 14065
+ 508 4468
+ 14067 7530
= 14068 8
+ 55 14067
+ 14070 7534
= 14071 536
imp 14069 14072
imp 507 14073
all 14074
+ 525 4482
+ 14076 7542
= 14077 8
+ 55 14076
+ 14079 7546
= 14080 213
imp 14078 14081
imp 541 14082
all 14083
all 14084
+ 542 8325
+ 14086 96
= 14087 8
+ 55 14086
+ 14089 564
= 14090 213
imp 14088 14091
imp 541 14092
all 14093
all 14094
all 14095
spec 580 14054 593
spec 14096 4400 14097
spec 14085 54 14098
spec 14075 4661 14099
spec 14066 0 14100
mp 507 14101 599
+ 51 4455
+ 14103 4145
= 14104 4458
imp 8343 14105
imp 604 14106
+ 51 4468
+ 14108 4155
= 14109 536
imp 4470 14110
imp 604 14111
all 14112
+ 51 4482
+ 14114 7583
= 14115 213
imp 8352 14116
imp 623 14117
all 14118
all 14119
+ 51 8325
+ 14121 637
= 14122 213
imp 8360 14123
imp 623 14124
all 14125
all 14126
all 14127
spec 653 2897 666
spec 14128 4132 14129
spec 14120 54 14130
spec 14113 2897 14131
spec 14107 8 14132
mp 604 14133 672
mp 4446 14134 8476
mp 14058 14102 14135
= 12377 14055
+ 489 14059
= 12367 14138
+ 14138 0
= 12368 14140
imp 183 14141
imp 14139 14142
= 12395 8
= 12396 11
imp 1122 14145
imp 14144 14146
all 14147
= 12421 8
+ 12421 20
= 14150 11
imp 183 14151
imp 14149 14152
all 14153
all 14154
spec 190 12377 413
spec 14155 8 14156
spec 14148 14055 14157
spec 14143 7515 14158
= 12367 0
+ 51 14054
+ 14161 8119
+ 14054 8118
= 14163 14054
+ 14059 8123
= 14165 14059
+ 51 14059
+ 14167 8126
= 14168 14062
imp 14166 14169
imp 604 14170
+ 14067 8131
= 14172 8
+ 51 14067
+ 14174 8134
= 14175 536
imp 14173 14176
imp 604 14177
all 14178
+ 14076 8140
= 14180 8
+ 51 14076
+ 14182 8143
= 14183 213
imp 14181 14184
imp 623 14185
all 14186
all 14187
+ 51 14086
+ 14189 637
= 14190 213
imp 14088 14191
imp 623 14192
all 14193
all 14194
all 14195
spec 653 14054 666
spec 14196 8118 14197
spec 14188 54 14198
spec 14179 14054 14199
spec 14171 0 14200
mp 604 14201 672
+ 14103 4459
= 14203 14103
imp 8343 14204
imp 795 14205
+ 14108 4472
= 14207 807
imp 4470 14208
imp 795 14209
all 14210
+ 14114 8180
= 14212 213
imp 8352 14213
imp 812 14214
all 14215
all 14216
+ 14121 564
= 14218 213
imp 8360 14219
imp 812 14220
all 14221
all 14222
all 14223
spec 836 2897 837
spec 14224 4132 14225
spec 14217 1 14226
spec 14211 2897 14227
spec 14206 8 14228
mp 795 14229 843
mp 4446 14230 8476
mp 14164 14202 14231
= 12376 14161
+ 496 14059
= 12366 14234
+ 14234 0
= 12367 14236
imp 88 14237
imp 14235 14238
= 12394 8
= 12395 11
imp 183 14241
imp 14240 14242
all 14243
= 12420 8
+ 12420 20
= 14246 11
imp 183 14247
imp 14245 14248
all 14249
all 14250
spec 190 12376 413
spec 14251 0 14252
spec 14244 14161 14253
spec 14239 8119 14254
= 12366 0
+ 195 2896
+ 496 14257
+ 51 14258
+ 14259 7123
+ 14258 3845
= 14261 14054
+ 508 4454
+ 195 14263
+ 14264 7128
= 14265 14059
+ 51 14264
+ 14267 7132
= 14268 14167
imp 14266 14269
imp 795 14270
+ 525 4467
+ 508 14272
+ 14273 7138
= 14274 8
+ 51 14273
+ 14276 7142
= 14277 807
imp 14275 14278
imp 795 14279
all 14280
+ 542 4481
+ 525 14282
+ 14283 7153
= 14284 8
+ 51 14283
+ 14286 7157
= 14287 213
imp 14285 14288
imp 812 14289
all 14290
all 14291
+ 558 8324
+ 542 14293
+ 14294 96
= 14295 8
+ 51 14294
+ 14297 564
= 14298 213
imp 14296 14299
imp 812 14300
all 14301
all 14302
all 14303
spec 836 14258 837
spec 14304 3845 14305
spec 14292 1 14306
spec 14281 14054 14307
spec 14271 0 14308
mp 795 14309 843
+ 14257 3400
= 14311 2897
+ 14263 3412
= 14313 4455
+ 51 14263
+ 14315 3416
= 14316 14103
imp 14314 14317
imp 795 14318
+ 14272 3425
= 14320 8
+ 51 14272
+ 14322 3429
= 14323 807
imp 14321 14324
imp 795 14325
all 14326
+ 14282 7152
= 14328 8
+ 51 14282
+ 14330 7200
= 14331 213
imp 14329 14332
imp 812 14333
all 14334
all 14335
+ 14293 96
= 14337 8
+ 51 14293
+ 14339 564
= 14340 213
imp 14338 14341
imp 812 14342
all 14343
all 14344
all 14345
spec 836 14257 837
spec 14346 3400 14347
spec 14336 1 14348
spec 14327 2897 14349
spec 14319 8 14350
mp 795 14351 843
+ 51 4454
+ 14353 3466
= 14354 4509
imp 8375 14355
imp 604 14356
+ 51 4467
+ 14358 3475
= 14359 536
imp 4516 14360
imp 604 14361
all 14362
+ 51 4481
+ 14364 7241
= 14365 213
imp 8384 14366
imp 623 14367
all 14368
all 14369
+ 51 8324
+ 14371 637
= 14372 213
imp 8392 14373
imp 623 14374
all 14375
all 14376
all 14377
spec 653 2896 666
spec 14378 3399 14379
spec 14370 54 14380
spec 14363 2896 14381
spec 14357 20 14382
mp 604 14383 672
mp 4502 14384 8475
mp 14312 14352 14385
mp 14262 14310 14386
= 12375 14259
+ 496 14264
= 12365 14389
+ 14389 0
= 12366 14391
imp 1122 14392
imp 14390 14393
= 12393 8
= 12394 11
imp 3367 14396
imp 14395 14397
all 14398
= 12419 8
+ 12419 20
= 14401 11
imp 183 14402
imp 14400 14403
all 14404
all 14405
spec 190 12375 413
spec 14406 20 14407
spec 14399 14259 14408
spec 14394 7123 14409
= 12365 0
+ 195 2889
+ 496 14412
+ 51 14413
+ 496 2892
+ 51 14415
+ 14414 14416
+ 14413 14415
= 14418 14258
+ 508 2907
+ 195 14420
+ 195 2910
+ 14421 14422
= 14423 14264
+ 51 14421
+ 51 14422
+ 14425 14426
= 14427 14267
imp 14424 14428
imp 795 14429
+ 525 2923
+ 508 14431
+ 508 2929
+ 14432 14433
= 14434 8
+ 51 14432
+ 51 14433
+ 14436 14437
= 14438 807
imp 14435 14439
imp 795 14440
all 14441
+ 542 2944
+ 525 14443
+ 542 12927
+ 525 14445
+ 14444 14446
= 14447 8
+ 51 14444
+ 51 14446
+ 14449 14450
= 14451 213
imp 14448 14452
imp 812 14453
all 14454
all 14455
+ 558 6644
+ 542 14457
+ 14458 96
= 14459 8
+ 51 14458
+ 14461 564
= 14462 213
imp 14460 14463
imp 812 14464
all 14465
all 14466
all 14467
spec 836 14413 837
spec 14468 14415 14469
spec 14456 1 14470
spec 14442 14258 14471
spec 14430 0 14472
mp 795 14473 843
+ 14412 2892
= 14475 14257
+ 14420 2910
= 14477 14263
+ 51 14420
+ 51 2910
+ 14479 14480
= 14481 14315
imp 14478 14482
imp 795 14483
+ 14431 2929
= 14485 8
+ 51 14431
+ 51 2929
+ 14487 14488
= 14489 807
imp 14486 14490
imp 795 14491
all 14492
+ 14443 14445
= 14494 8
+ 51 14443
+ 51 14445
+ 14496 14497
= 14498 213
imp 14495 14499
imp 812 14500
all 14501
all 14502
+ 14457 96
= 14504 8
+ 51 14457
+ 14506 564
= 14507 213
imp 14505 14508
imp 812 14509
all 14510
all 14511
all 14512
spec 836 14412 837
spec 14513 2892 14514
spec 14503 1 14515
spec 14493 14257 14516
spec 14484 8 14517
mp 795 14518 843
= 2973 4454
+ 51 2907
+ 14521 2976
= 14522 14353
imp 14520 14523
imp 795 14524
+ 51 2923
+ 14526 2985
= 14527 807
imp 2983 14528
imp 795 14529
all 14530
+ 2944 12927
= 14532 8
+ 51 2944
+ 51 12927
+ 14534 14535
= 14536 213
imp 14533 14537
imp 812 14538
all 14539
all 14540
+ 51 6644
+ 14542 564
= 14543 213
imp 6717 14544
imp 812 14545
all 14546
all 14547
all 14548
spec 836 2889 837
spec 14549 2891 14550
spec 14541 1 14551
spec 14531 2896 14552
spec 14525 20 14553
mp 795 14554 843
= 3019 4453
= 3023 4550
imp 14556 14557
imp 507 14558
= 3032 536
imp 3029 14560
imp 507 14561
all 14562
+ 2943 12926
= 14564 8
+ 3040 13072
= 14566 213
imp 14565 14567
imp 541 14568
all 14569
all 14570
spec 6757 1249 6758
spec 14571 54 14572
spec 14563 2895 14573
spec 14559 96 14574
mp 507 14575 599
= 3067 4591
imp 8620 14577
imp 507 14578
= 3076 536
imp 3073 14580
imp 507 14581
all 14582
+ 3084 13105
= 14584 213
imp 8629 14585
imp 541 14586
all 14587
all 14588
spec 6789 1248 6790
spec 14589 54 14590
spec 14583 2894 14591
spec 14579 111 14592
mp 507 14593 599
mp 3057 14594 8651
mp 3011 14576 14595
mp 2965 14555 14596
mp 14476 14519 14597
mp 14419 14474 14598
= 253 14416
= 2824 14414
+ 496 14421
= 3149 14602
+ 14602 0
= 12365 14604
imp 13141 14605
imp 14603 14606
= 5529 8
= 251 0
= 12393 11
imp 14609 14610
imp 14608 14611
all 14612
= 12418 8
+ 12418 20
= 14615 11
imp 183 14616
imp 14614 14617
all 14618
all 14619
spec 190 2824 413
spec 14620 253 14621
spec 14613 14414 14622
spec 14607 14416 14623
= 3149 0
+ 12895 7735
+ 12894 3773
= 14627 14413
+ 12903 7739
= 14629 14421
+ 12907 7743
= 14631 14425
imp 14630 14632
imp 795 14633
+ 12916 7748
= 14635 8
+ 12920 7752
= 14637 807
imp 14636 14638
imp 795 14639
all 14640
+ 12932 7760
= 14642 8
+ 12936 7764
= 14644 213
imp 14643 14645
imp 812 14646
all 14647
all 14648
+ 2920 6643
+ 558 14650
+ 542 14651
+ 14652 96
= 14653 8
+ 51 14652
+ 14655 564
= 14656 213
imp 14654 14657
imp 812 14658
all 14659
all 14660
all 14661
spec 836 12894 837
spec 14662 3773 14663
spec 14649 1 14664
spec 14641 14413 14665
spec 14634 0 14666
mp 795 14667 843
+ 12893 3593
= 14669 14412
+ 12902 3605
= 14671 14420
+ 12968 3609
= 14673 14479
imp 14672 14674
imp 795 14675
+ 12915 3618
= 14677 8
+ 12976 3622
= 14679 807
imp 14678 14680
imp 795 14681
all 14682
+ 12931 7759
= 14684 8
+ 12985 7800
= 14686 213
imp 14685 14687
imp 812 14688
all 14689
all 14690
+ 14651 96
= 14692 8
+ 51 14651
+ 14694 564
= 14695 213
imp 14693 14696
imp 812 14697
all 14698
all 14699
all 14700
spec 836 12893 837
spec 14701 3593 14702
spec 14691 1 14703
spec 14683 14412 14704
spec 14676 8 14705
mp 795 14706 843
+ 12892 3592
= 14708 2889
+ 12901 3604
= 14710 2907
+ 13013 3660
= 14712 14521
imp 14711 14713
imp 795 14714
+ 12914 3617
= 14716 8
+ 13021 3669
= 14718 807
imp 14717 14719
imp 795 14720
all 14721
+ 12930 7758
= 14723 8
+ 13030 7833
= 14725 213
imp 14724 14726
imp 812 14727
all 14728
all 14729
+ 14650 96
= 14731 8
+ 51 14650
+ 14733 564
= 14734 213
imp 14732 14735
imp 812 14736
all 14737
all 14738
all 14739
spec 836 12892 837
spec 14740 3592 14741
spec 14730 1 14742
spec 14722 2889 14743
spec 14715 20 14744
mp 795 14745 843
+ 2888 767
= 14747 2888
+ 2906 3410
= 14749 2906
+ 13057 3695
= 14751 3021
imp 14750 14752
imp 604 14753
+ 2922 3423
= 14755 8
+ 13064 3702
= 14757 536
imp 14756 14758
imp 604 14759
all 14760
+ 2943 7150
= 14762 8
+ 13073 7863
= 14764 213
imp 14763 14765
imp 623 14766
all 14767
all 14768
+ 51 6643
+ 14770 637
= 14771 213
imp 6749 14772
imp 623 14773
all 14774
all 14775
all 14776
spec 653 2888 666
spec 14777 767 14778
spec 14769 54 14779
spec 14761 2888 14780
spec 14754 96 14781
mp 604 14782 672
+ 3066 3527
= 14784 3066
imp 7671 14785
imp 507 14786
+ 3074 3533
= 14788 536
imp 3333 14789
imp 507 14790
all 14791
+ 3084 7316
= 14793 213
imp 7680 14794
imp 541 14795
all 14796
all 14797
spec 6789 766 6790
spec 14798 54 14799
spec 14792 543 14800
spec 14787 111 14801
mp 507 14802 599
mp 3320 14803 7703
mp 14748 14783 14804
mp 14709 14746 14805
mp 14670 14707 14806
mp 14628 14668 14807
+ 496 12903
= 253 14809
+ 14809 0
= 3149 14811
imp 3367 14812
imp 14810 14813
= 5529 11
imp 3373 14815
imp 7721 14816
all 14817
= 251 8
+ 251 20
= 14820 11
imp 183 14821
imp 14819 14822
all 14823
all 14824
spec 190 275 413
spec 14825 96 14826
spec 14818 12895 14827
spec 14814 7735 14828
mp 13131 14829 13566
mp 7888 14830 7982
subst 14625 14626 14414 14808 14831
mp 14601 14624 14832
= 13554 0
+ 7734 6604
+ 3728 4307
= 14836 14415
+ 6369 6609
= 14838 14422
+ 7742 6613
= 14840 14426
imp 14839 14841
imp 795 14842
+ 6381 6619
= 14844 8
+ 7751 6623
= 14846 807
imp 14845 14847
imp 795 14848
all 14849
+ 6393 6630
= 14851 8
+ 7763 6634
= 14853 213
imp 14852 14854
imp 812 14855
all 14856
all 14857
spec 7783 4307 7784
spec 14858 1 14859
spec 14850 14415 14860
spec 14843 0 14861
mp 795 14862 843
= 3978 2910
+ 3608 4144
= 14865 14480
imp 14864 14866
imp 795 14867
+ 3621 4154
= 14869 807
imp 3991 14870
imp 795 14871
all 14872
+ 3630 4166
= 14874 8
+ 3633 4169
= 14876 213
imp 14875 14877
imp 812 14878
all 14879
all 14880
spec 7816 3968 7817
spec 14881 1 14882
spec 14873 2892 14883
spec 14868 8 14884
mp 795 14885 843
= 4021 2909
= 4024 2976
imp 14887 14888
imp 795 14889
= 4032 807
imp 4030 14891
imp 795 14892
all 14893
+ 3629 4165
= 14895 8
+ 3678 4211
= 14897 213
imp 14896 14898
imp 812 14899
all 14900
all 14901
spec 7849 3967 7850
spec 14902 1 14903
spec 14894 2891 14904
spec 14890 20 14905
mp 795 14906 843
= 4049 1260
= 4051 3022
imp 14908 14909
imp 795 14910
= 4059 807
imp 4057 14912
imp 795 14913
all 14914
+ 3214 4164
= 14916 8
+ 3709 4248
= 14918 213
imp 14917 14919
imp 812 14920
all 14921
all 14922
spec 8234 1005 8235
spec 14923 1 14924
spec 14915 1249 14925
spec 14911 96 14926
mp 795 14927 843
= 4085 1305
imp 6764 14929
imp 795 14930
= 4093 807
imp 4091 14932
imp 795 14933
all 14934
+ 3342 4284
= 14936 213
imp 6773 14937
imp 812 14938
all 14939
all 14940
spec 7694 546 7695
spec 14941 1 14942
spec 14935 1248 14943
spec 14931 111 14944
mp 795 14945 843
mp 4079 14946 6798
mp 4044 14928 14947
mp 4015 14907 14948
mp 3970 14886 14949
mp 14837 14863 14950
= 13554 7892
imp 6808 14952
imp 7891 14953
+ 54 250
= 14955 11
imp 6814 14956
imp 883 14957
all 14958
spec 889 203 890
spec 14959 7734 14960
spec 14954 6604 14961
mp 7889 14962 7926
mp 6804 14963 8114
subst 14834 14835 14416 14951 14964
spec 193 203 413
subst 13141 581 14416 14965 14966
mp 14600 14833 14967
subst 14411 14417 14259 14599 14968
mp 14388 14410 14969
mp 7352 14970 7510
subst 14256 14260 14161 14387 14971
mp 14233 14255 14972
mp 8245 14973 8281
subst 14160 14162 14055 14232 14974
mp 14137 14159 14975
mp 7709 14976 8029
subst 14040 14056 6359 14136 14977
mp 14039 14053 14978
subst 13864 13865 12455 14038 14979
spec 193 12378 413
subst 13861 13862 12455 14980 14981
mp 13837 13860 14982
mp 8479 14983 9788
subst 12448 13578 12455 13836 14984
subst 12448 12455 12439 13577 14985
mp 12445 12446 14986
intro 14987
mp 12392 12443 14988
+ 12382 0
= 14990 12367
imp 14991 83
all 14992
imp 14993 83
+ 12401 0
= 14995 12395
imp 14996 83
all 14997
imp 14998 83
+ 12395 8
= 12407 15000
imp 15001 83
all 15002
imp 15003 83
imp 166 15004
imp 14999 15005
+ 12673 0
= 15007 12421
imp 15008 83
all 15009
imp 15010 83
+ 12675 0
+ 12421 8
= 15012 15013
imp 15014 83
all 15015
imp 15016 83
imp 92 15017
imp 15011 15018
all 15019
+ 6404 5529
+ 15021 12300
+ 15022 250
+ 15023 0
= 15024 96
imp 15025 83
all 15026
imp 15027 83
+ 15023 20
+ 15029 0
= 15030 119
imp 15031 83
all 15032
imp 15033 83
imp 92 15034
imp 15028 15035
all 15036
all 15037
spec 128 12438 413
spec 15038 12377 15039
spec 15020 147 15040
spec 15006 8 15041
+ 12381 0
= 15043 12366
imp 15044 83
all 15045
imp 15046 83
+ 12400 0
= 15048 12394
imp 15049 83
all 15050
imp 15051 83
+ 12394 8
= 14995 15053
imp 15054 83
all 15055
imp 15056 83
imp 5566 15057
imp 15052 15058
+ 12672 0
= 15060 12420
imp 15061 83
all 15062
imp 15063 83
+ 12878 0
+ 12420 8
= 15065 15066
imp 15067 83
all 15068
imp 15069 83
imp 92 15070
imp 15064 15071
all 15072
+ 15022 0
= 15074 96
imp 15075 83
all 15076
imp 15077 83
+ 15022 20
+ 15079 0
= 15080 119
imp 15081 83
all 15082
imp 15083 83
imp 92 15084
imp 15078 15085
all 15086
all 15087
spec 128 12437 413
spec 15088 12376 15089
spec 15073 96 15090
spec 15059 0 15091
+ 12380 0
= 15093 12365
imp 15094 83
all 15095
imp 15096 83
+ 12399 0
= 15098 12393
imp 15099 83
all 15100
imp 15101 83
= 256 8
imp 15103 83
all 15104
imp 15105 83
+ 12393 8
= 15048 15107
imp 15108 83
all 15109
imp 15110 83
imp 15106 15111
imp 15102 15112
+ 12671 0
= 15114 12419
imp 15115 83
all 15116
imp 15117 83
+ 13147 0
+ 12419 8
= 15119 15120
imp 15121 83
all 15122
imp 15123 83
imp 92 15124
imp 15118 15125
all 15126
+ 15021 0
= 15128 96
imp 15129 83
all 15130
imp 15131 83
+ 15021 20
+ 15133 0
= 15134 119
imp 15135 83
all 15136
imp 15137 83
imp 92 15138
imp 15132 15139
all 15140
all 15141
spec 128 12436 413
spec 15142 12375 15143
spec 15127 275 15144
spec 15113 20 15145
= 1553 248
imp 15147 83
all 15148
imp 15149 83
= 9849 3149
imp 15151 83
all 15152
imp 15153 83
= 263 5529
imp 15155 83
all 15156
imp 15157 83
+ 5529 8
= 15098 15159
imp 15160 83
all 15161
imp 15162 83
imp 5610 15163
imp 15158 15164
+ 2940 0
= 15166 12418
imp 15167 83
all 15168
imp 15169 83
+ 9534 0
+ 12418 8
= 15171 15172
imp 15173 83
all 15174
imp 15175 83
imp 92 15176
imp 15170 15177
all 15178
+ 6404 0
= 15180 96
imp 15181 83
all 15182
imp 15183 83
+ 6404 20
+ 15185 0
= 15186 119
imp 15187 83
all 15188
imp 15189 83
imp 92 15190
imp 15184 15191
all 15192
all 15193
spec 128 203 413
spec 15194 2824 15195
spec 15179 273 15196
spec 15165 253 15197
= 203 2824
spec 9982 2824 9983
= 0 3149
refl 2824
law 15202
subst 15201 2824 203 413 15203
mp 15199 15200 15204
mp 15154 15198 15205
spec 5611 253 5612
mp 12357 15207 413
mp 15150 15206 15208
mp 15097 15146 15209
= 275 20
imp 13135 15106
spec 94 275 413
spec 15212 20 15213
refl 20
law 15215
subst 281 20 275 413 15216
mp 15211 15214 15217
mp 2728 15210 15218
mp 15047 15092 15219
spec 5617 0 5618
refl 0
law 15222
subst 243 0 96 413 15223
mp 1122 15221 15224
mp 10518 15220 15225
mp 14994 15042 15226
mp 178 15227 413
mp 12388 14989 15228
mp 12374 12379 15229
intro 15230
mp 334 6281 15231
mp 92 6279 15232
+ 12382 8
s 15234
+ 15235 0
= 15236 15234
imp 15237 83
all 15238
imp 15239 83
+ 12438 0
spec 143 15241 413
+ 12367 130
+ 15243 0
= 15244 15234
imp 15245 83
all 15246
imp 15247 83
= 15236 15243
imp 15249 83
all 15250
imp 15251 83
+ 12401 20
s 15253
+ 15254 0
+ 12395 288
= 15255 15256
imp 15257 83
all 15258
imp 15259 83
+ 15256 0
= 15261 8
imp 15262 83
all 15263
imp 15264 83
= 15255 8
imp 15266 83
all 15267
imp 15268 83
imp 15265 15269
imp 15260 15270
+ 12673 96
s 15272
+ 15273 0
= 15274 20
imp 15275 83
all 15276
imp 15277 83
= 15274 8
imp 15279 83
all 15280
imp 15281 83
imp 92 15282
imp 15278 15283
all 15284
+ 12377 9
s 15241
spec 109 15287 413
spec 15285 15286 15288
spec 15271 15241 15289
+ 15287 1
= 15291 15286
spec 15250 1 413
+ 15235 1
= 15294 0
= 0 15243
= 15243 0
+ 14055 10061
+ 14054 10060
= 15299 12454
+ 14059 10065
= 15301 12467
+ 14062 10068
= 15303 12471
imp 15302 15304
imp 507 15305
+ 14067 10073
= 15307 8
+ 14070 10076
= 15309 536
imp 15308 15310
imp 507 15311
all 15312
+ 14076 10082
= 15314 8
+ 14079 10085
= 15316 213
imp 15315 15317
imp 541 15318
all 15319
all 15320
spec 14096 10060 14097
spec 15321 54 15322
spec 15313 12454 15323
spec 15306 0 15324
mp 507 15325 599
+ 14103 10097
= 15327 12511
imp 12509 15328
imp 604 15329
+ 14108 10102
= 15331 536
imp 12516 15332
imp 604 15333
all 15334
+ 14114 10108
= 15336 213
imp 12523 15337
imp 623 15338
all 15339
all 15340
spec 14128 3591 14129
spec 15341 54 15342
spec 15335 12453 15343
spec 15330 8 15344
mp 604 15345 672
mp 12507 15346 12656
mp 15300 15326 15347
= 15243 14140
imp 1877 15349
imp 14139 15350
= 15256 11
imp 3579 15352
imp 14144 15353
all 15354
spec 14155 9 14156
spec 15355 14055 15356
spec 15351 10061 15357
mp 14137 15358 14975
mp 10122 15359 10193
subst 15297 15298 12455 15348 15360
refl 15286
law 15362
subst 15296 15286 12455 15361 15363
= 15287 12455
= 15235 13838
= 15294 13840
imp 2080 15367
imp 15366 15368
= 15254 8
+ 15254 1
= 15371 11
imp 2080 15372
imp 15370 15373
all 15374
= 15273 8
+ 15273 20
= 15377 11
imp 183 15378
imp 15376 15379
all 15380
all 15381
spec 190 15287 413
spec 15382 1 15383
spec 15375 12455 15384
spec 15369 8290 15385
= 15235 0
+ 54 15241
+ 54 15234
= 15389 0
= 15241 6359
= 15234 0
= 15389 7892
imp 15392 15393
imp 7891 15394
= 15253 0
+ 54 15253
= 15397 11
imp 15396 15398
imp 883 15399
all 15400
spec 889 15241 890
spec 15401 7734 15402
spec 15395 6359 15403
mp 7889 15404 7926
+ 12458 8119
+ 12469 8126
= 15407 6376
imp 8295 15408
imp 604 15409
+ 12477 8134
= 15411 536
imp 8303 15412
imp 604 15413
all 15414
+ 12485 8143
= 15416 213
imp 8313 15417
imp 623 15418
all 15419
all 15420
spec 12499 8118 12500
spec 15421 54 15422
spec 15415 4661 15423
spec 15410 0 15424
mp 604 15425 672
mp 8293 15426 8477
= 15234 12662
imp 88 15428
imp 12661 15429
= 15253 11
imp 183 15431
imp 12666 15432
all 15433
spec 12680 0 12681
spec 15434 12458 15435
spec 15430 8119 15436
mp 12659 15437 13571
mp 8245 15438 8281
subst 15392 15406 6359 15427 15439
mp 15391 15405 15440
subst 15390 13865 12455 14038 15441
spec 193 15241 413
subst 15387 15388 12455 15442 15443
mp 15365 15386 15444
mp 8479 15445 9788
subst 15295 13578 12455 13836 15446
subst 15295 12455 15286 15364 15447
mp 15292 15293 15448
intro 15449
mp 15252 15290 15450
+ 12367 0
= 15452 12382
imp 15453 83
all 15454
imp 15455 83
+ 12395 0
= 15457 12401
imp 15458 83
all 15459
imp 15460 83
+ 12401 8
= 15261 15462
imp 15463 83
all 15464
imp 15465 83
imp 1628 15466
imp 15461 15467
+ 12421 0
= 15469 12673
imp 15470 83
all 15471
imp 15472 83
+ 14150 0
+ 12673 8
= 15474 15475
imp 15476 83
all 15477
imp 15478 83
imp 92 15479
imp 15473 15480
all 15481
+ 12300 250
+ 15483 12309
+ 15484 202
+ 15485 111
+ 15486 0
= 15487 96
imp 15488 83
all 15489
imp 15490 83
+ 15486 20
+ 15492 0
= 15493 119
imp 15494 83
all 15495
imp 15496 83
imp 92 15497
imp 15491 15498
all 15499
all 15500
spec 128 12377 413
spec 15501 12438 15502
spec 15482 9 15503
spec 15468 0 15504
= 11 111
imp 15506 83
all 15507
imp 15508 83
+ 12366 0
= 15510 12381
imp 15511 83
all 15512
imp 15513 83
+ 12394 0
= 15515 12400
imp 15516 83
all 15517
imp 15518 83
+ 12400 8
= 15457 15520
imp 15521 83
all 15522
imp 15523 83
imp 92 15524
imp 15519 15525
+ 12420 0
= 15527 12672
imp 15528 83
all 15529
imp 15530 83
+ 14246 0
+ 12672 8
= 15532 15533
imp 15534 83
all 15535
imp 15536 83
imp 92 15537
imp 15531 15538
all 15539
+ 15485 0
= 15541 96
imp 15542 83
all 15543
imp 15544 83
+ 15485 20
+ 15546 0
= 15547 119
imp 15548 83
all 15549
imp 15550 83
imp 92 15551
imp 15545 15552
all 15553
all 15554
spec 128 12376 413
spec 15555 12437 15556
spec 15540 0 15557
spec 15526 96 15558
= 97 253
imp 15560 83
all 15561
imp 15562 83
+ 12365 0
= 15564 12380
imp 15565 83
all 15566
imp 15567 83
+ 12393 0
= 15569 12399
imp 15570 83
all 15571
imp 15572 83
+ 12399 8
= 15515 15574
imp 15575 83
all 15576
imp 15577 83
imp 10518 15578
imp 15573 15579
+ 12419 0
= 15581 12671
imp 15582 83
all 15583
imp 15584 83
+ 14401 0
+ 12671 8
= 15586 15587
imp 15588 83
all 15589
imp 15590 83
imp 92 15591
imp 15585 15592
all 15593
+ 15484 0
= 15595 96
imp 15596 83
all 15597
imp 15598 83
+ 15484 20
+ 15600 0
= 15601 119
imp 15602 83
all 15603
imp 15604 83
imp 92 15605
imp 15599 15606
all 15607
all 15608
spec 128 12375 413
spec 15609 12436 15610
spec 15594 20 15611
spec 15580 275 15612
= 256 725
imp 15614 83
all 15615
imp 15616 83
= 5574 202
imp 15618 83
all 15619
imp 15620 83
= 5588 250
imp 15622 83
all 15623
imp 15624 83
+ 251 0
= 15626 8
imp 15627 83
all 15628
imp 15629 83
+ 250 8
= 15569 15631
imp 15632 83
all 15633
imp 15634 83
imp 15630 15635
imp 15625 15636
+ 12418 0
= 15638 2940
imp 15639 83
all 15640
imp 15641 83
+ 14615 0
+ 2940 8
= 15643 15644
imp 15645 83
all 15646
imp 15647 83
imp 92 15648
imp 15642 15649
all 15650
+ 15483 0
= 15652 96
imp 15653 83
all 15654
imp 15655 83
+ 15483 20
+ 15657 0
= 15658 119
imp 15659 83
all 15660
imp 15661 83
imp 92 15662
imp 15656 15663
all 15664
all 15665
spec 128 2824 413
spec 15666 203 15667
spec 15651 253 15668
spec 15637 273 15669
= 5588 8
imp 15671 83
all 15672
imp 15673 83
imp 14625 15674
spec 94 2824 413
spec 15675 203 15676
mp 12356 15677 413
mp 15621 15670 15678
= 253 273
imp 13141 15630
spec 94 253 413
spec 15681 273 15682
subst 6253 273 253 413 6255
mp 15680 15683 15684
mp 15617 15679 15685
mp 15568 15613 15686
imp 1122 10518
spec 94 20 413
spec 15688 275 15689
mp 12348 15690 413
mp 15563 15687 15691
mp 15514 15559 15692
spec 93 96 2744
mp 281 15694 413
mp 15509 15693 15695
mp 15456 15505 15696
mp 166 15697 413
mp 15248 15451 15698
mp 15240 15242 15699
intro 15700
mp 224 9995 15701
mp 158 15233 15702
intro 15703
intro 15704
intro 15705
intro 15706
gen 15707
gen 15708
gen 15709
gen 15710
gen 15711
gen 15712
spec 12364 250 15713
spec 12355 203 15714
spec 12343 96 15715
spec 12330 20 15716
spec 12317 8 15717
spec 12307 0 15718
mp 255 15719 413
mp 274 15720 413
mp 268 15721 413
mp 281 15722 413
intro 15723
= 9827 12300
= 256 2940
= 15166 250
imp 15727 83
all 15728
imp 15729 83
= 10 202
imp 15731 83
all 15732
imp 15733 83
imp 15730 15734
imp 15726 15735
imp 15725 15736
+ 12300 8
= 15738 12309
= 15626 6404
= 15180 2940
imp 15741 83
all 15742
imp 15743 83
imp 15744 178
imp 15740 15745
imp 15739 15746
all 15747
+ 12309 8
= 15749 12321
= 131 12319
+ 12319 0
= 15752 96
imp 15753 83
all 15754
imp 15755 83
imp 15756 178
imp 15751 15757
imp 15750 15758
all 15759
all 15760
= 352 12334
= 131 12332
imp 116 178
imp 15763 15764
imp 15762 15765
all 15766
all 15767
all 15768
= 352 275
imp 1537 15764
imp 15770 15771
all 15772
all 15773
all 15774
all 15775
imp 10514 310
spec 180 8 413
spec 15777 0 15778
+ 1566 203
+ 15780 96
+ 15781 8
s 15782
+ 15783 0
= 15784 15782
imp 15785 83
all 15786
imp 15787 83
+ 352 111
+ 15789 20
+ 15790 0
spec 143 15791 413
+ 253 352
+ 15793 111
+ 15794 20
+ 15795 0
= 15796 15782
imp 15797 83
all 15798
imp 15799 83
= 15784 15795
imp 15801 83
all 15802
imp 15803 83
+ 254 202
+ 15805 111
+ 15806 20
s 15807
+ 15808 0
+ 248 1566
+ 15810 203
+ 15811 96
= 15809 15812
imp 15813 83
all 15814
imp 15815 83
+ 15812 0
= 15817 8
imp 15818 83
all 15819
imp 15820 83
= 15809 8
imp 15822 83
all 15823
imp 15824 83
imp 15821 15825
imp 15816 15826
+ 249 250
+ 15828 203
+ 15829 96
s 15830
+ 15831 0
= 15832 20
imp 15833 83
all 15834
imp 15835 83
= 15832 8
imp 15837 83
all 15838
imp 15839 83
imp 92 15840
imp 15836 15841
all 15842
+ 275 131
+ 15844 96
+ 15845 8
s 15791
spec 109 15847 413
spec 15843 15846 15848
spec 15827 15791 15849
+ 15847 1
= 15851 15846
spec 15802 1 413
+ 15783 1
= 15854 0
= 0 15795
= 15795 0
+ 496 2873
+ 55 15858
+ 15859 3394
+ 15858 3393
= 15861 2874
+ 55 14257
+ 15863 3404
= 15864 2902
imp 14312 15865
imp 507 15866
= 14313 8
+ 55 14263
+ 15869 3416
= 15870 536
imp 15868 15871
imp 507 15872
all 15873
+ 55 14272
+ 15875 3429
= 15876 213
imp 14321 15877
imp 541 15878
all 15879
all 15880
+ 14282 96
= 15882 8
+ 55 14282
+ 15884 564
= 15885 213
imp 15883 15886
imp 541 15887
all 15888
all 15889
all 15890
spec 580 15858 593
spec 15891 3393 15892
spec 15881 54 15893
spec 15874 2874 15894
spec 15867 0 15895
mp 507 15896 599
+ 51 2896
+ 15898 3458
= 15899 2969
imp 4502 15900
imp 604 15901
= 14354 536
imp 4508 15903
imp 604 15904
all 15905
= 14359 213
imp 4516 15907
imp 623 15908
all 15909
all 15910
+ 14364 637
= 15912 213
imp 4525 15913
imp 623 15914
all 15915
all 15916
all 15917
spec 653 2873 666
spec 15918 3392 15919
spec 15911 54 15920
spec 15906 2873 15921
spec 15902 8 15922
mp 604 15923 672
mp 4500 15924 4656
mp 15862 15897 15925
= 15845 15859
+ 489 14257
= 15794 15928
+ 15928 0
= 15795 15930
imp 183 15931
imp 15929 15932
= 15811 8
= 15812 11
imp 1122 15935
imp 15934 15936
all 15937
+ 251 254
+ 15939 202
= 15940 8
+ 15940 20
= 15942 11
imp 183 15943
imp 15941 15944
all 15945
all 15946
spec 190 15845 413
spec 15947 8 15948
spec 15938 15859 15949
spec 15933 3394 15950
= 15794 0
+ 508 2871
+ 490 15953
+ 496 15954
+ 55 15955
+ 15956 3168
+ 15955 3167
= 15958 15858
+ 525 2894
+ 511 15960
+ 195 15961
+ 15962 3175
= 15963 14257
+ 55 15962
+ 15965 3179
= 15966 15863
imp 15964 15967
imp 507 15968
+ 542 4452
+ 528 15970
+ 508 15971
+ 15972 3187
= 15973 8
+ 55 15972
+ 15975 3191
= 15976 536
imp 15974 15977
imp 507 15978
all 15979
+ 558 4465
+ 545 15981
+ 525 15982
+ 15983 3203
= 15984 8
+ 55 15983
+ 15986 3207
= 15987 213
imp 15985 15988
imp 541 15989
all 15990
all 15991
+ 2920 4479
+ 1017 15993
+ 542 15994
+ 15995 96
= 15996 8
+ 55 15995
+ 15998 564
= 15999 213
imp 15997 16000
imp 541 16001
all 16002
all 16003
all 16004
spec 580 15955 593
spec 16005 3167 16006
spec 15992 54 16007
spec 15980 15858 16008
spec 15969 0 16009
mp 507 16010 599
+ 15954 3166
= 16012 2873
+ 15961 3174
= 16014 2896
+ 51 15961
+ 16016 3238
= 16017 15898
imp 16015 16018
imp 795 16019
+ 15971 3186
= 16021 8
+ 51 15971
+ 16023 3246
= 16024 807
imp 16022 16025
imp 795 16026
all 16027
+ 15982 3202
= 16029 8
+ 51 15982
+ 16031 3255
= 16032 213
imp 16030 16033
imp 812 16034
all 16035
all 16036
+ 15994 96
= 16038 8
+ 51 15994
+ 16040 564
= 16041 213
imp 16039 16042
imp 812 16043
all 16044
all 16045
all 16046
spec 836 15954 837
spec 16047 3166 16048
spec 16037 1 16049
spec 16028 2873 16050
spec 16020 8 16051
mp 795 16052 843
+ 15953 995
= 16054 2872
+ 15960 1006
= 16056 2895
+ 55 15960
+ 16058 1010
= 16059 3015
imp 16057 16060
imp 507 16061
+ 15970 2172
= 16063 8
+ 55 15970
+ 16065 2175
= 16066 536
imp 16064 16067
imp 507 16068
all 16069
+ 15981 3201
= 16071 8
+ 55 15981
+ 16073 3296
= 16074 213
imp 16072 16075
imp 541 16076
all 16077
all 16078
+ 15993 96
= 16080 8
+ 55 15993
+ 16082 564
= 16083 213
imp 16081 16084
imp 541 16085
all 16086
all 16087
all 16088
spec 580 15953 593
spec 16089 995 16090
spec 16079 54 16091
spec 16070 2872 16092
spec 16062 20 16093
mp 507 16094 599
+ 51 2894
+ 16096 1058
= 16097 3060
imp 4584 16098
imp 604 16099
+ 51 4452
+ 16101 2214
= 16102 536
imp 4590 16103
imp 604 16104
all 16105
+ 51 4465
+ 16107 3335
= 16108 213
imp 4598 16109
imp 623 16110
all 16111
all 16112
+ 51 4479
+ 16114 637
= 16115 213
imp 4607 16116
imp 623 16117
all 16118
all 16119
all 16120
spec 653 2871 666
spec 16121 755 16122
spec 16113 54 16123
spec 16106 2871 16124
spec 16100 96 16125
mp 604 16126 672
mp 4582 16127 4654
mp 16055 16095 16128
mp 16013 16053 16129
mp 15959 16011 16130
= 15844 15956
+ 489 15962
= 15793 16133
+ 16133 0
= 15794 16135
imp 3367 16136
imp 16134 16137
= 15810 8
= 15811 11
imp 3373 16140
imp 16139 16141
all 16142
= 15939 8
+ 15939 20
= 16145 11
imp 183 16146
imp 16144 16147
all 16148
all 16149
spec 190 15844 413
spec 16150 96 16151
spec 16143 15956 16152
spec 16138 3168 16153
= 15793 0
+ 51 2883
+ 16156 5038
+ 2883 3390
= 16158 15955
+ 2892 3398
= 16160 15962
+ 51 2892
+ 16162 5047
= 16163 15965
imp 16161 16164
imp 604 16165
+ 2910 3409
= 16167 8
+ 14480 5058
= 16169 536
imp 16168 16170
imp 604 16171
all 16172
+ 2929 3422
= 16174 8
+ 14488 5070
= 16176 213
imp 16175 16177
imp 623 16178
all 16179
all 16180
+ 14445 96
= 16182 8
+ 14497 637
= 16184 213
imp 16183 16185
imp 623 16186
all 16187
all 16188
all 16189
spec 653 2883 666
spec 16190 3390 16191
spec 16181 54 16192
spec 16173 15955 16193
spec 16166 0 16194
mp 604 16195 672
+ 2882 3163
= 16197 15954
+ 2891 3172
= 16199 15961
+ 2967 3457
= 16201 16016
imp 16200 16202
imp 795 16203
+ 2909 3184
= 16205 8
+ 2976 3465
= 16207 807
imp 16206 16208
imp 795 16209
all 16210
+ 2928 3198
= 16212 8
+ 2985 3474
= 16214 213
imp 16213 16215
imp 812 16216
all 16217
all 16218
+ 12927 96
= 16220 8
+ 14535 564
= 16222 213
imp 16221 16223
imp 812 16224
all 16225
all 16226
all 16227
spec 836 2882 837
spec 16228 3163 16229
spec 16219 1 16230
spec 16211 15954 16231
spec 16204 8 16232
mp 795 16233 843
+ 1239 527
= 16235 15953
+ 1249 544
= 16237 15960
+ 3013 550
= 16239 16058
imp 16238 16240
imp 604 16241
+ 1260 560
= 16243 8
+ 3022 563
= 16245 536
imp 16244 16246
imp 604 16247
all 16248
+ 2927 3197
= 16250 8
+ 3031 3295
= 16252 213
imp 16251 16253
imp 623 16254
all 16255
all 16256
+ 12926 96
= 16258 8
+ 13072 637
= 16260 213
imp 16259 16261
imp 623 16262
all 16263
all 16264
all 16265
spec 653 1239 666
spec 16266 527 16267
spec 16257 54 16268
spec 16249 15953 16269
spec 16242 20 16270
mp 604 16271 672
+ 1296 626
= 16273 16096
imp 5806 16274
imp 795 16275
+ 1305 636
= 16277 807
imp 5812 16278
imp 795 16279
all 16280
+ 3075 3334
= 16282 213
imp 5819 16283
imp 812 16284
all 16285
all 16286
+ 13105 564
= 16288 213
imp 4989 16289
imp 812 16290
all 16291
all 16292
all 16293
spec 836 1238 837
spec 16294 526 16295
spec 16287 1 16296
spec 16281 2871 16297
spec 16276 96 16298
mp 795 16299 843
mp 5804 16300 5849
mp 16236 16272 16301
mp 16198 16234 16302
mp 16159 16196 16303
= 275 16156
= 253 14415
+ 14415 0
= 15793 16307
imp 5228 16308
imp 16306 16309
= 15810 11
imp 5234 16311
imp 7721 16312
all 16313
spec 14825 131 14826
spec 16314 16156 16315
spec 16310 5038 16316
+ 3583 4126
+ 3596 4135
= 16319 16162
imp 3970 16320
imp 795 16321
= 14865 807
imp 3979 16323
imp 795 16324
all 16325
= 14869 213
imp 3991 16327
imp 812 16328
all 16329
all 16330
spec 3640 3962 3641
spec 16331 1 16332
spec 16326 2883 16333
spec 16322 0 16334
mp 795 16335 843
mp 3966 16336 4109
= 581 3730
imp 3373 16338
imp 3729 16339
spec 13558 3583 13559
spec 16340 4126 16341
mp 3727 16342 3771
mp 4306 16343 4398
subst 13419 16318 16156 16337 16344
subst 13135 3734 16156 16345 13565
mp 16305 16317 16346
mp 5224 16347 5461
subst 16155 16157 15956 16304 16348
mp 16132 16154 16349
mp 3363 16350 3954
subst 15952 15957 15859 16131 16351
mp 15927 15951 16352
mp 3557 16353 3888
subst 15857 15860 2875 15926 16354
refl 15846
law 16356
subst 15856 15846 2875 16355 16357
= 15847 2875
= 15783 4661
= 15854 4663
imp 2080 16361
imp 16360 16362
= 15808 8
+ 15808 1
= 16365 11
imp 2080 16366
imp 16364 16367
all 16368
= 15831 8
+ 15831 20
= 16371 11
imp 183 16372
imp 16370 16373
all 16374
all 16375
spec 190 15847 413
spec 16376 1 16377
spec 16369 2875 16378
spec 16363 4441 16379
= 15783 0
+ 54 15791
+ 54 15782
= 16383 0
= 15791 4690
= 15782 0
= 16383 3730
imp 16386 16387
imp 3729 16388
= 15807 0
+ 54 15807
= 16391 11
imp 16390 16392
imp 883 16393
all 16394
spec 889 15791 890
spec 16395 3583 16396
spec 16389 4690 16397
mp 3727 16398 3771
+ 51 4689
+ 16400 4128
+ 4689 4127
= 16402 4689
+ 51 4695
+ 16404 4136
= 16405 4698
imp 8722 16406
imp 604 16407
= 8723 8
= 8726 536
imp 16409 16410
imp 604 16411
all 16412
= 8733 213
imp 8731 16414
imp 623 16415
all 16416
all 16417
+ 6391 96
= 16419 8
+ 8740 637
= 16421 213
imp 16420 16422
imp 623 16423
all 16424
all 16425
all 16426
spec 653 4689 666
spec 16427 4127 16428
spec 16418 54 16429
spec 16413 4689 16430
spec 16408 0 16431
mp 604 16432 672
= 11279 4734
imp 4893 16434
imp 507 16435
= 8762 536
imp 4900 16437
imp 507 16438
all 16439
= 8766 213
imp 4908 16441
imp 541 16442
all 16443
all 16444
+ 6479 564
= 16446 213
imp 4917 16447
imp 541 16448
all 16449
all 16450
all 16451
spec 580 4688 593
spec 16452 3392 16453
spec 16445 54 16454
spec 16440 4688 16455
spec 16436 8 16456
mp 507 16457 599
mp 4891 16458 5008
mp 16403 16433 16459
= 15790 16400
= 15781 8672
+ 8672 0
= 15782 16463
imp 88 16464
imp 16462 16465
= 15806 8
= 15807 11
imp 183 16468
imp 16467 16469
all 16470
= 15829 8
+ 15829 20
= 16473 11
imp 183 16474
imp 16472 16475
all 16476
all 16477
spec 190 15790 413
spec 16478 0 16479
spec 16471 16400 16480
spec 16466 4128 16481
= 15781 0
+ 195 2005
+ 489 16484
+ 51 16485
+ 16486 3586
+ 16485 3585
= 16488 4689
+ 508 2015
+ 490 16490
+ 16491 3593
= 16492 4695
+ 51 16491
+ 16494 3597
= 16495 16404
imp 16493 16496
imp 795 16497
+ 525 2026
+ 511 16499
+ 16500 3605
= 16501 8
+ 51 16500
+ 16503 3609
= 16504 807
imp 16502 16505
imp 795 16506
all 16507
+ 542 4713
+ 528 16509
+ 16510 3618
= 16511 8
+ 51 16510
+ 16513 3622
= 16514 213
imp 16512 16515
imp 812 16516
all 16517
all 16518
+ 558 4871
+ 545 16520
+ 16521 96
= 16522 8
+ 51 16521
+ 16524 564
= 16525 213
imp 16523 16526
imp 812 16527
all 16528
all 16529
all 16530
spec 836 16485 837
spec 16531 3585 16532
spec 16519 1 16533
spec 16508 4689 16534
spec 16498 0 16535
mp 795 16536 843
+ 16484 3584
= 16538 4688
+ 16490 3592
= 16540 4694
+ 55 16490
+ 16542 3652
= 16543 4734
imp 16541 16544
imp 507 16545
+ 16499 3604
= 16547 8
+ 55 16499
+ 16549 3660
= 16550 536
imp 16548 16551
imp 507 16552
all 16553
+ 16509 3617
= 16555 8
+ 55 16509
+ 16557 3669
= 16558 213
imp 16556 16559
imp 541 16560
all 16561
all 16562
+ 16520 96
= 16564 8
+ 55 16520
+ 16566 564
= 16567 213
imp 16565 16568
imp 541 16569
all 16570
all 16571
all 16572
spec 580 16484 593
spec 16573 3584 16574
spec 16563 54 16575
spec 16554 4688 16576
spec 16546 8 16577
mp 507 16578 599
+ 51 2015
+ 16580 771
= 16581 2018
imp 4933 16582
imp 604 16583
+ 51 2026
+ 16585 3695
= 16586 536
imp 4938 16587
imp 604 16588
all 16589
+ 51 4713
+ 16591 3702
= 16592 213
imp 4945 16593
imp 623 16594
all 16595
all 16596
+ 51 4871
+ 16598 637
= 16599 213
imp 4953 16600
imp 623 16601
all 16602
all 16603
all 16604
spec 653 2005 666
spec 16605 756 16606
spec 16597 54 16607
spec 16590 2005 16608
spec 16584 20 16609
mp 604 16610 672
mp 4932 16611 5007
mp 16539 16579 16612
mp 16489 16537 16613
= 15789 16486
+ 496 16491
= 15780 16616
+ 16616 0
= 15781 16618
imp 1122 16619
imp 16617 16620
= 15805 8
= 15806 11
imp 3367 16623
imp 16622 16624
all 16625
= 15828 8
+ 15828 20
= 16628 11
imp 183 16629
imp 16627 16630
all 16631
all 16632
spec 190 15789 413
spec 16633 20 16634
spec 16626 16486 16635
spec 16621 3586 16636
= 15780 0
+ 195 2878
+ 489 16639
+ 51 16640
+ 16641 4126
+ 16640 3962
= 16643 16485
+ 490 12892
+ 16645 3968
= 16646 16491
+ 51 16645
+ 16648 4135
= 16649 16494
imp 16647 16650
imp 795 16651
+ 511 12901
+ 16653 3977
= 16654 8
+ 51 16653
+ 16656 4144
= 16657 807
imp 16655 16658
imp 795 16659
all 16660
+ 528 12914
+ 16662 3989
= 16663 8
+ 51 16662
+ 16665 4154
= 16666 213
imp 16664 16667
imp 812 16668
all 16669
all 16670
+ 545 12930
+ 16672 96
= 16673 8
+ 51 16672
+ 16675 564
= 16676 213
imp 16674 16677
imp 812 16678
all 16679
all 16680
all 16681
spec 836 16640 837
spec 16682 3962 16683
spec 16671 1 16684
spec 16661 16485 16685
spec 16652 0 16686
mp 795 16687 843
+ 16639 3961
= 16689 16484
+ 12892 3967
= 16691 16490
+ 55 12892
+ 16693 4016
= 16694 16542
imp 16692 16695
imp 507 16696
+ 12901 3976
= 16698 8
+ 55 12901
+ 16700 4023
= 16701 536
imp 16699 16702
imp 507 16703
all 16704
+ 12914 3988
= 16706 8
+ 55 12914
+ 16708 4031
= 16709 213
imp 16707 16710
imp 541 16711
all 16712
all 16713
+ 12930 96
= 16715 8
+ 55 12930
+ 16717 564
= 16718 213
imp 16716 16719
imp 541 16720
all 16721
all 16722
all 16723
spec 580 16639 593
spec 16724 3961 16725
spec 16714 54 16726
spec 16705 16484 16727
spec 16697 8 16728
mp 507 16729 599
+ 51 2888
+ 16731 1009
= 16732 16580
imp 6061 16733
imp 795 16734
+ 13057 1022
= 16736 807
imp 6067 16737
imp 795 16738
all 16739
+ 13064 4058
= 16741 213
imp 6074 16742
imp 812 16743
all 16744
all 16745
+ 13073 564
= 16747 213
imp 3039 16748
imp 812 16749
all 16750
all 16751
all 16752
spec 836 2878 837
spec 16753 994 16754
spec 16746 1 16755
spec 16740 2005 16756
spec 16735 20 16757
mp 795 16758 843
mp 6059 16759 6106
mp 16690 16730 16760
mp 16644 16688 16761
= 352 16641
+ 496 16645
= 1566 16764
+ 16764 0
= 15780 16766
imp 3373 16767
imp 16765 16768
= 254 8
= 15805 11
imp 6808 16771
imp 16770 16772
all 16773
= 249 8
+ 249 20
= 16776 11
imp 183 16777
imp 16775 16778
all 16779
all 16780
spec 190 352 413
spec 16781 111 16782
spec 16774 16641 16783
spec 16769 4126 16784
+ 496 16639
+ 51 16786
+ 16787 3394
+ 16786 3393
= 16789 16640
+ 12893 3400
= 16791 16645
+ 51 12893
+ 16793 3404
= 16794 16648
imp 16792 16795
imp 795 16796
+ 12902 3412
= 16798 8
+ 12968 3416
= 16800 807
imp 16799 16801
imp 795 16802
all 16803
+ 12915 3425
= 16805 8
+ 12976 3429
= 16807 213
imp 16806 16808
imp 812 16809
all 16810
all 16811
+ 12931 96
= 16813 8
+ 12985 564
= 16815 213
imp 16814 16816
imp 812 16817
all 16818
all 16819
all 16820
spec 836 16786 837
spec 16821 3393 16822
spec 16812 1 16823
spec 16804 16640 16824
spec 16797 0 16825
mp 795 16826 843
+ 16639 3392
= 16828 16639
+ 12892 3399
= 16830 12892
+ 51 12892
+ 16832 3458
= 16833 16693
imp 16831 16834
imp 604 16835
+ 12901 3411
= 16837 8
+ 13013 3466
= 16839 536
imp 16838 16840
imp 604 16841
all 16842
+ 12914 3424
= 16844 8
+ 13021 3475
= 16846 213
imp 16845 16847
imp 623 16848
all 16849
all 16850
+ 13030 637
= 16852 213
imp 16716 16853
imp 623 16854
all 16855
all 16856
all 16857
spec 653 16639 666
spec 16858 3392 16859
spec 16851 54 16860
spec 16843 16639 16861
spec 16836 8 16862
mp 604 16863 672
+ 2878 756
= 16865 2878
+ 16731 2019
= 16867 16731
imp 14748 16868
imp 795 16869
= 14749 8
+ 13057 3504
= 16872 807
imp 16871 16873
imp 795 16874
all 16875
+ 13064 3512
= 16877 213
imp 14756 16878
imp 812 16879
all 16880
all 16881
spec 16753 756 16754
spec 16882 1 16883
spec 16876 2878 16884
spec 16870 20 16885
mp 795 16886 843
+ 3058 815
= 16888 3058
imp 3320 16889
imp 507 16890
= 14784 536
imp 3326 16892
imp 507 16893
all 16894
= 14788 213
imp 3333 16896
imp 541 16897
all 16898
all 16899
spec 3091 755 3092
spec 16900 54 16901
spec 16895 526 16902
spec 16891 96 16903
mp 507 16904 599
mp 3319 16905 3358
mp 16866 16887 16906
mp 16829 16864 16907
mp 16790 16827 16908
= 288 16787
= 275 12894
+ 12894 0
= 1566 16912
imp 183 16913
imp 16911 16914
spec 7720 16787 7729
spec 16915 3394 16916
+ 3583 3168
+ 3582 3167
= 16919 16786
+ 3596 3179
= 16921 16793
imp 13450 16922
imp 795 16923
= 13451 8
= 13453 807
imp 16925 16926
imp 795 16927
all 16928
= 13459 213
imp 13458 16930
imp 812 16931
all 16932
all 16933
spec 3640 3167 3641
spec 16934 1 16935
spec 16929 16786 16936
spec 16924 0 16937
mp 795 16938 843
+ 3581 3166
= 16940 16639
+ 3651 3238
= 16942 16832
imp 13478 16943
imp 795 16944
= 13479 8
= 13481 807
imp 16946 16947
imp 795 16948
all 16949
= 13487 213
imp 13486 16951
imp 812 16952
all 16953
all 16954
spec 3685 3166 3686
spec 16955 1 16956
spec 16950 16639 16957
spec 16945 8 16958
mp 795 16959 843
+ 770 1010
= 16961 16731
imp 3281 16962
imp 795 16963
= 13506 807
imp 3287 16965
imp 795 16966
all 16967
= 13510 213
imp 3294 16969
imp 812 16970
all 16971
all 16972
spec 4071 995 4072
spec 16973 1 16974
spec 16968 2878 16975
spec 16964 20 16976
mp 795 16977 843
mp 3279 16978 3359
mp 16941 16960 16979
mp 16920 16939 16980
= 3734 3730
imp 3367 16982
imp 3729 16983
spec 7899 3583 7900
spec 16984 3168 16985
mp 3727 16986 3771
mp 3363 16987 3954
subst 7733 16918 16787 16981 16988
subst 7732 691 16787 16989 7985
mp 16910 16917 16990
mp 3557 16991 3888
subst 5234 16788 16641 16909 16992
mp 16763 16785 16993
mp 4306 16994 4398
subst 16638 16642 16486 16762 16995
mp 16615 16637 16996
mp 3726 16997 3839
subst 16483 16487 16400 16614 16998
mp 16461 16482 16999
mp 4305 17000 4429
subst 16386 16401 4690 16460 17001
mp 16385 16399 17002
subst 16384 4691 2875 4822 17003
spec 193 15791 413
subst 16381 16382 2875 17004 17005
mp 16359 16380 17006
mp 4659 17007 5491
subst 15855 4442 2875 4658 17008
subst 15855 2875 15846 16358 17009
mp 15852 15853 17010
intro 17011
mp 15804 15850 17012
+ 15794 0
= 17014 15781
imp 17015 83
all 17016
imp 17017 83
+ 15811 0
= 17019 15806
imp 17020 83
all 17021
imp 17022 83
+ 15806 8
= 15817 17024
imp 17025 83
all 17026
imp 17027 83
imp 105 17028
imp 17023 17029
+ 15940 0
= 17031 15829
imp 17032 83
all 17033
imp 17034 83
+ 15942 0
+ 15829 8
= 17036 17037
imp 17038 83
all 17039
imp 17040 83
imp 92 17041
imp 17035 17042
all 17043
+ 12300 249
+ 17045 250
+ 17046 0
= 17047 96
imp 17048 83
all 17049
imp 17050 83
+ 17046 20
+ 17052 0
= 17053 119
imp 17054 83
all 17055
imp 17056 83
imp 92 17057
imp 17051 17058
all 17059
all 17060
spec 128 15845 413
spec 17061 15790 17062
spec 17044 8 17063
spec 17030 0 17064
+ 15793 0
= 17066 15780
imp 17067 83
all 17068
imp 17069 83
+ 15810 0
= 17071 15805
imp 17072 83
all 17073
imp 17074 83
+ 15805 8
= 17019 17076
imp 17077 83
all 17078
imp 17079 83
imp 5566 17080
imp 17075 17081
+ 15939 0
= 17083 15828
imp 17084 83
all 17085
imp 17086 83
+ 16145 0
+ 15828 8
= 17088 17089
imp 17090 83
all 17091
imp 17092 83
imp 92 17093
imp 17087 17094
all 17095
+ 17045 0
= 17097 96
imp 17098 83
all 17099
imp 17100 83
+ 17045 20
+ 17102 0
= 17103 119
imp 17104 83
all 17105
imp 17106 83
imp 92 17107
imp 17101 17108
all 17109
all 17110
spec 128 15844 413
spec 17111 15789 17112
spec 17096 96 17113
spec 17082 20 17114
= 6186 203
imp 17116 83
all 17117
imp 17118 83
= 2724 1566
imp 17120 83
all 17121
imp 17122 83
= 256 254
imp 17124 83
all 17125
imp 17126 83
+ 254 8
= 17071 17128
imp 17129 83
all 17130
imp 17131 83
imp 6204 17132
imp 17127 17133
= 15626 249
imp 17135 83
all 17136
imp 17137 83
+ 14820 0
+ 249 8
= 17139 17140
imp 17141 83
all 17142
imp 17143 83
imp 92 17144
imp 17138 17145
all 17146
+ 12300 0
= 17148 96
imp 17149 83
all 17150
imp 17151 83
+ 12300 20
+ 17153 0
= 17154 119
imp 17155 83
all 17156
imp 17157 83
imp 92 17158
imp 17152 17159
all 17160
all 17161
spec 128 275 413
spec 17162 352 17163
spec 17147 131 17164
spec 17134 111 17165
= 275 352
spec 15212 352 15213
subst 10487 352 275 413 10489
mp 17167 17168 17169
mp 17123 17166 17170
spec 6259 111 6260
mp 1537 17172 413
mp 17119 17171 17173
mp 17070 17115 17174
mp 116 17175 413
mp 17018 17065 17176
mp 92 17177 413
mp 15800 17013 17178
mp 15788 15792 17179
intro 17180
mp 154 15779 17181
intro 17182
intro 17183
intro 17184
gen 17185
gen 17186
gen 17187
gen 17188
gen 17189
spec 15776 250 17190
spec 15769 202 17191
spec 15761 203 17192
spec 15748 111 17193
spec 15737 96 17194
mp 252 17195 413
mp 255 17196 413
mp 267 17197 413
mp 280 413 17198
mp 281 15724 17199
intro 17200
mp 267 413 413
mp 268 17201 17202
intro 17203
imp 15630 83
= 11 250
imp 17206 83
all 17207
imp 17208 83
imp 17205 17209
spec 226 203 413
spec 17210 202 17211
mp 12298 17212 413
mp 267 17204 17213
mp 88 413 17214
intro 17215
= 96 202
= 0 275
imp 17218 183
imp 17217 17219
imp 12301 17220
imp 12299 17221
= 111 250
= 0 253
imp 17224 88
imp 17223 17225
imp 12310 17226
imp 12308 17227
all 17228
= 20 2940
= 0 248
imp 17231 88
imp 17230 17232
imp 12322 17233
imp 12320 17234
all 17235
all 17236
= 20 6404
imp 289 88
imp 17238 17239
imp 12335 17240
imp 12333 17241
all 17242
all 17243
all 17244
= 20 111
imp 17246 17239
imp 12347 17247
imp 12345 17248
all 17249
all 17250
all 17251
all 17252
imp 12357 17247
imp 12356 17254
all 17255
all 17256
all 17257
all 17258
all 17259
+ 12380 203
+ 17261 275
+ 17262 9
+ 17263 0
= 17264 12368
imp 17265 83
all 17266
imp 17267 83
= 12370 17263
imp 17269 83
all 17270
imp 17271 83
+ 12399 202
+ 17273 253
+ 17274 130
= 12398 17275
imp 17276 83
all 17277
imp 17278 83
+ 17275 0
= 17280 8
imp 17281 83
all 17282
imp 17283 83
imp 17284 12415
imp 17279 17285
+ 12436 111
+ 17287 288
+ 17288 147
spec 12435 17289 12441
spec 17286 12378 17290
= 12444 17289
spec 17270 1 413
= 0 17263
= 17263 0
= 17288 12458
= 17262 12660
= 17263 12662
imp 735 17298
imp 17297 17299
= 17274 8
= 17275 11
imp 1877 17302
imp 17301 17303
all 17304
+ 12671 250
+ 17306 248
= 17307 8
+ 17307 20
= 17309 11
imp 183 17310
imp 17308 17311
all 17312
all 17313
spec 190 17288 413
spec 17314 147 17315
spec 17305 12458 17316
spec 17300 6364 17317
= 17262 0
+ 489 16491
+ 51 17320
+ 17321 7514
+ 17320 3559
= 17323 4661
+ 490 16500
+ 17325 7519
= 17326 6371
+ 51 17325
+ 17328 7523
= 17329 12469
imp 17327 17330
imp 795 17331
+ 511 16510
+ 17333 7529
= 17334 8
+ 51 17333
+ 17336 7533
= 17337 807
imp 17335 17338
imp 795 17339
all 17340
+ 528 16521
+ 17342 7540
= 17343 8
+ 51 17342
+ 17345 7545
= 17346 213
imp 17344 17347
imp 812 17348
all 17349
all 17350
+ 2920 6407
+ 1017 17352
+ 545 17353
+ 17354 96
= 17355 8
+ 51 17354
+ 17357 564
= 17358 213
imp 17356 17359
imp 812 17360
all 17361
all 17362
all 17363
spec 836 17320 837
spec 17364 3559 17365
spec 17351 1 17366
spec 17341 4661 17367
spec 17332 0 17368
mp 795 17369 843
+ 16491 3398
= 17371 2897
+ 16500 3409
= 17373 4455
+ 55 16500
+ 17375 3415
= 17376 4458
imp 17374 17377
imp 507 17378
+ 16510 3422
= 17380 8
+ 55 16510
+ 17382 3428
= 17383 536
imp 17381 17384
imp 507 17385
all 17386
+ 16521 3436
= 17388 8
+ 55 16521
+ 17390 3439
= 17391 213
imp 17389 17392
imp 541 17393
all 17394
all 17395
+ 17353 96
= 17397 8
+ 55 17353
+ 17399 564
= 17400 213
imp 17398 17401
imp 541 17402
all 17403
all 17404
all 17405
spec 580 16491 593
spec 17406 3398 17407
spec 17396 54 17408
spec 17387 2897 17409
spec 17379 8 17410
mp 507 17411 599
+ 16490 3172
= 17413 2896
+ 16499 3184
= 17415 4454
+ 16549 3465
= 17417 4509
imp 17416 17418
imp 507 17419
+ 16509 3198
= 17421 8
+ 16557 3474
= 17423 536
imp 17422 17424
imp 507 17425
all 17426
+ 16520 3215
= 17428 8
+ 16566 3482
= 17430 213
imp 17429 17431
imp 541 17432
all 17433
all 17434
+ 17352 96
= 17436 8
+ 55 17352
+ 17438 564
= 17439 213
imp 17437 17440
imp 541 17441
all 17442
all 17443
all 17444
spec 580 16490 593
spec 17445 3172 17446
spec 17435 54 17447
spec 17427 2896 17448
spec 17420 20 17449
mp 507 17450 599
+ 16585 563
= 17452 4550
imp 6502 17453
imp 604 17454
+ 16591 3295
= 17456 536
imp 5791 17457
imp 604 17458
all 17459
+ 16598 3305
= 17461 213
imp 6511 17462
imp 623 17463
all 17464
all 17465
+ 51 6407
+ 17467 637
= 17468 213
imp 6519 17469
imp 623 17470
all 17471
all 17472
all 17473
spec 653 2015 666
spec 17474 544 17475
spec 17466 54 17476
spec 17460 2895 17477
spec 17455 96 17478
mp 604 17479 672
mp 5778 17480 6569
mp 17414 17451 17481
mp 17372 17412 17482
mp 17324 17370 17483
= 17287 17321
+ 496 17325
= 17261 17486
+ 17486 0
= 17262 17488
imp 7732 17489
imp 17487 17490
= 17273 8
= 17274 11
imp 13135 17493
imp 17492 17494
all 17495
= 17306 8
+ 17306 20
= 17498 11
imp 183 17499
imp 17497 17500
all 17501
all 17502
spec 190 17287 413
spec 17503 288 17504
spec 17496 17321 17505
spec 17491 7514 17506
= 17261 0
+ 12891 7122
+ 12890 3892
= 17510 17320
+ 12900 7127
= 17512 17325
+ 12906 7131
= 17514 17328
imp 17513 17515
imp 795 17516
+ 12913 7137
= 17518 8
+ 12919 7141
= 17520 807
imp 17519 17521
imp 795 17522
all 17523
+ 12929 7149
= 17525 8
+ 12935 7156
= 17527 213
imp 17526 17528
imp 812 17529
all 17530
all 17531
spec 12956 3892 12957
spec 17532 1 17533
spec 17524 17320 17534
spec 17517 0 17535
mp 795 17536 843
+ 12889 3175
= 17538 16491
+ 12899 3187
= 17540 16500
+ 12967 3191
= 17542 17375
imp 17541 17543
imp 507 17544
+ 12912 3203
= 17546 8
+ 12975 3207
= 17548 536
imp 17547 17549
imp 507 17550
all 17551
+ 12928 7148
= 17553 8
+ 12984 7199
= 17555 213
imp 17554 17556
imp 541 17557
all 17558
all 17559
spec 13001 3175 13002
spec 17560 54 17561
spec 17552 16491 17562
spec 17545 8 17563
mp 507 17564 599
+ 2891 3174
= 17566 16490
+ 2909 3186
= 17568 16499
+ 13012 3246
= 17570 16549
imp 17569 17571
imp 507 17572
+ 2928 3202
= 17574 8
+ 13020 3255
= 17576 536
imp 17575 17577
imp 507 17578
all 17579
+ 12927 6864
= 17581 8
+ 13029 7240
= 17583 213
imp 17582 17584
imp 541 17585
all 17586
all 17587
spec 13046 3174 13047
spec 17588 54 17589
spec 17580 16490 17590
spec 17573 20 17591
mp 507 17592 599
= 1250 2015
= 10656 2026
+ 3022 2175
= 17596 16585
imp 17595 17597
imp 795 17598
+ 2927 3201
= 17600 8
+ 3031 3296
= 17602 807
imp 17601 17603
imp 795 17604
all 17605
+ 12926 6863
= 17607 8
+ 13072 7001
= 17609 213
imp 17608 17610
imp 812 17611
all 17612
all 17613
spec 13089 1006 13090
spec 17614 1 17615
spec 17606 2015 17616
spec 17599 96 17617
mp 795 17618 843
= 10687 2060
imp 8805 17620
imp 604 17621
+ 3075 3335
= 17623 536
imp 4981 17624
imp 604 17625
all 17626
+ 13105 7041
= 17628 213
imp 8814 17629
imp 623 17630
all 17631
all 17632
spec 13119 766 13120
spec 17633 54 17634
spec 17627 1248 17635
spec 17622 111 17636
mp 604 17637 672
mp 4969 17638 8828
mp 17594 17619 17639
mp 17567 17593 17640
mp 17539 17565 17641
mp 17511 17537 17642
= 17261 13136
imp 3373 17644
imp 13134 17645
= 17273 11
imp 6808 17647
imp 13140 17648
all 17649
spec 13152 111 13153
spec 17650 12891 17651
spec 17646 7122 17652
mp 13132 17653 13417
mp 7353 17654 7441
subst 17508 17509 17321 17643 17655
mp 17485 17507 17656
mp 7710 17657 7986
subst 17319 17322 12458 17484 17658
mp 17296 17318 17659
mp 6574 17660 8284
subst 17295 12459 12455 12658 17661
refl 17289
law 17663
subst 17294 17289 12455 17662 17664
subst 12448 12455 17289 17665 14985
mp 17292 17293 17666
intro 17667
mp 17272 17291 17668
+ 17262 0
= 17670 12367
imp 17671 83
all 17672
imp 17673 83
+ 17274 0
= 17675 12395
imp 17676 83
all 17677
imp 17678 83
= 17280 15000
imp 17680 83
all 17681
imp 17682 83
imp 166 17683
imp 17679 17684
+ 17307 0
= 17686 12421
imp 17687 83
all 17688
imp 17689 83
+ 17309 0
= 17691 15013
imp 17692 83
all 17693
imp 17694 83
imp 92 17695
imp 17690 17696
all 17697
+ 15021 2940
+ 17699 251
+ 17700 0
= 17701 96
imp 17702 83
all 17703
imp 17704 83
+ 17700 20
+ 17706 0
= 17707 119
imp 17708 83
all 17709
imp 17710 83
imp 92 17711
imp 17705 17712
all 17713
all 17714
spec 128 17288 413
spec 17715 12377 17716
spec 17698 147 17717
spec 17685 8 17718
+ 17261 0
= 17720 12366
imp 17721 83
all 17722
imp 17723 83
+ 17273 0
= 17725 12394
imp 17726 83
all 17727
imp 17728 83
= 2724 8
imp 17730 83
all 17731
imp 17732 83
= 17675 15053
imp 17734 83
all 17735
imp 17736 83
imp 17733 17737
imp 17729 17738
+ 17306 0
= 17740 12420
imp 17741 83
all 17742
imp 17743 83
+ 17498 0
= 17745 15066
imp 17746 83
all 17747
imp 17748 83
imp 92 17749
imp 17744 17750
all 17751
+ 17699 0
= 17753 96
imp 17754 83
all 17755
imp 17756 83
+ 17699 20
+ 17758 0
= 17759 119
imp 17760 83
all 17761
imp 17762 83
imp 92 17763
imp 17757 17764
all 17765
all 17766
spec 128 17287 413
spec 17767 12376 17768
spec 17752 288 17769
spec 17739 0 17770
= 9849 8
imp 17772 83
all 17773
imp 17774 83
= 17725 15107
imp 17776 83
all 17777
imp 17778 83
imp 17775 17779
imp 15102 17780
spec 15127 111 15144
spec 17781 20 17782
mp 15097 17783 15209
= 111 20
imp 3373 17775
spec 94 111 413
spec 17786 20 17787
subst 281 20 111 413 15216
mp 17785 17788 17789
mp 2660 17784 17790
mp 17724 17771 17791
imp 7732 17733
spec 94 288 413
spec 17793 0 17794
subst 243 0 288 413 15223
mp 3579 17795 17796
mp 1638 17792 17797
mp 17674 17719 17798
mp 178 17799 413
mp 17268 17669 17800
mp 12374 12379 17801
intro 17802
mp 334 6281 17803
mp 92 6279 17804
+ 17262 8
s 17806
+ 17807 0
= 17808 17806
imp 17809 83
all 17810
imp 17811 83
+ 17288 0
spec 143 17813 413
= 15244 17806
imp 17815 83
all 17816
imp 17817 83
= 17808 15243
imp 17819 83
all 17820
imp 17821 83
+ 17274 20
s 17823
+ 17824 0
= 17825 15256
imp 17826 83
all 17827
imp 17828 83
= 17825 8
imp 17830 83
all 17831
imp 17832 83
imp 15265 17833
imp 17829 17834
+ 17307 96
s 17836
+ 17837 0
= 17838 20
imp 17839 83
all 17840
imp 17841 83
= 17838 8
imp 17843 83
all 17844
imp 17845 83
imp 92 17846
imp 17842 17847
all 17848
s 17813
spec 109 17850 413
spec 17849 15286 17851
spec 17835 17813 17852
+ 17850 1
= 17854 15286
spec 17820 1 413
+ 17807 1
= 17857 0
= 17850 12455
= 17807 13838
= 17857 13840
imp 2080 17861
imp 17860 17862
= 17824 8
+ 17824 1
= 17865 11
imp 2080 17866
imp 17864 17867
all 17868
= 17837 8
+ 17837 20
= 17871 11
imp 183 17872
imp 17870 17873
all 17874
all 17875
spec 190 17850 413
spec 17876 1 17877
spec 17869 12455 17878
spec 17863 8290 17879
= 17807 0
+ 54 17813
+ 54 17806
= 17883 0
= 17813 6359
= 17806 0
= 17883 7892
imp 17886 17887
imp 7891 17888
= 17823 0
+ 54 17823
= 17891 11
imp 17890 17892
imp 883 17893
all 17894
spec 889 17813 890
spec 17895 7734 17896
spec 17889 6359 17897
mp 7889 17898 7926
= 17806 12662
imp 88 17900
imp 17297 17901
= 17823 11
imp 183 17903
imp 17301 17904
all 17905
spec 17314 0 17315
spec 17906 12458 17907
spec 17902 8119 17908
mp 17296 17909 17659
mp 8245 17910 8281
subst 17886 15406 6359 15427 17911
mp 17885 17899 17912
subst 17884 13865 12455 14038 17913
spec 193 17813 413
subst 17881 17882 12455 17914 17915
mp 17859 17880 17916
mp 8479 17917 9788
subst 17858 13578 12455 13836 17918
subst 17858 12455 15286 15364 17919
mp 17855 17856 17920
intro 17921
mp 17822 17853 17922
= 15452 17262
imp 17924 83
all 17925
imp 17926 83
= 15457 17274
imp 17928 83
all 17929
imp 17930 83
+ 17274 8
= 15261 17932
imp 17933 83
all 17934
imp 17935 83
imp 1628 17936
imp 17931 17937
= 15469 17307
imp 17939 83
all 17940
imp 17941 83
+ 17307 8
= 15474 17943
imp 17944 83
all 17945
imp 17946 83
imp 92 17947
imp 17942 17948
all 17949
spec 15501 17288 15502
spec 17950 9 17951
spec 17938 0 17952
= 11 275
imp 17954 83
all 17955
imp 17956 83
= 15510 17261
imp 17958 83
all 17959
imp 17960 83
= 15515 17273
imp 17962 83
all 17963
imp 17964 83
+ 17273 8
= 15457 17966
imp 17967 83
all 17968
imp 17969 83
imp 92 17970
imp 17965 17971
= 15527 17306
imp 17973 83
all 17974
imp 17975 83
+ 17306 8
= 15532 17977
imp 17978 83
all 17979
imp 17980 83
imp 92 17981
imp 17976 17982
all 17983
spec 15555 17287 15556
spec 17984 0 17985
spec 17972 288 17986
= 97 203
imp 17988 83
all 17989
imp 17990 83
spec 15580 111 15612
mp 15568 17992 15686
spec 15688 111 15689
mp 17246 17994 413
mp 17991 17993 17995
mp 17961 17987 17996
spec 93 288 2744
mp 289 17998 413
mp 17957 17997 17999
mp 17927 17953 18000
mp 166 18001 413
mp 17818 17923 18002
mp 17812 17814 18003
intro 18004
mp 224 9995 18005
mp 158 17805 18006
intro 18007
intro 18008
intro 18009
intro 18010
gen 18011
gen 18012
gen 18013
gen 18014
gen 18015
gen 18016
spec 17260 250 18017
spec 17253 203 18018
spec 17245 96 18019
spec 17237 20 18020
spec 17229 8 18021
spec 17222 0 18022
mp 255 18023 413
mp 274 18024 413
mp 261 18025 413
mp 289 18026 413
intro 18027
= 15626 2940
imp 18029 83
all 18030
imp 18031 83
imp 18032 17775
imp 15726 18033
imp 15725 18034
= 17148 6404
imp 18036 83
all 18037
imp 18038 83
imp 18039 92
imp 15740 18040
imp 15739 18041
all 18042
= 1548 12319
imp 18044 83
all 18045
imp 18046 83
imp 18047 92
imp 15751 18048
imp 15750 18049
all 18050
all 18051
imp 2315 92
imp 15763 18053
imp 15762 18054
all 18055
all 18056
all 18057
imp 1537 18053
imp 15770 18059
all 18060
all 18061
all 18062
all 18063
s 15795
+ 18065 0
= 18066 15795
imp 18067 83
all 18068
imp 18069 83
spec 143 15846 413
+ 15780 288
+ 18072 9
+ 18073 0
= 18074 15795
imp 18075 83
all 18076
imp 18077 83
= 18066 18073
imp 18079 83
all 18080
imp 18081 83
s 15812
+ 18083 0
+ 15805 275
+ 18085 130
= 18084 18086
imp 18087 83
all 18088
imp 18089 83
+ 18086 0
= 18091 8
imp 18092 83
all 18093
imp 18094 83
= 18084 8
imp 18096 83
all 18097
imp 18098 83
imp 18095 18099
imp 18090 18100
+ 15940 111
s 18102
+ 18103 0
= 18104 20
imp 18105 83
all 18106
imp 18107 83
= 18104 8
imp 18109 83
all 18110
imp 18111 83
imp 92 18112
imp 18108 18113
all 18114
+ 15789 130
+ 18116 147
s 15846
spec 109 18118 413
spec 18115 18117 18119
spec 18101 15846 18120
+ 18118 1
= 18122 18117
spec 18080 1 413
+ 18065 1
= 18125 0
+ 528 12449
+ 511 18127
+ 490 18128
+ 489 18129
+ 55 18130
= 0 18073
= 18073 0
+ 51 2874
+ 55 3582
+ 18134 18135
+ 2874 3582
= 18137 18130
+ 51 2897
+ 55 3591
+ 18139 18140
+ 55 12453
= 18141 18142
imp 12507 18143
imp 604 18144
= 12508 8
= 15327 536
imp 18146 18147
imp 604 18148
all 18149
= 15331 213
imp 12516 18151
imp 623 18152
all 18153
all 18154
+ 14114 637
= 18156 213
imp 4484 18157
imp 623 18158
all 18159
all 18160
all 18161
spec 653 2874 666
spec 18162 3582 18163
spec 18155 54 18164
spec 18150 18130 18165
spec 18145 0 18166
mp 604 18167 672
+ 2873 3581
= 18169 18129
+ 2969 3651
+ 55 12452
= 18171 18172
imp 12536 18173
imp 507 18174
= 12537 8
= 12539 536
imp 18176 18177
imp 507 18178
all 18179
= 12546 213
imp 12545 18181
imp 541 18182
all 18183
all 18184
spec 4533 3581 4534
spec 18185 54 18186
spec 18180 18129 18187
spec 18175 8 18188
mp 507 18189 599
+ 2872 527
= 18191 18128
+ 3015 770
+ 55 12451
= 18193 18194
imp 12565 18195
imp 507 18196
= 12566 8
= 12568 536
imp 18198 18199
imp 507 18200
all 18201
= 12575 213
imp 12574 18203
imp 541 18204
all 18205
all 18206
spec 4574 527 4575
spec 18207 54 18208
spec 18202 18128 18209
spec 18197 20 18210
mp 507 18211 599
+ 2871 526
= 18213 18127
+ 3060 626
+ 55 12450
= 18215 18216
imp 12594 18217
imp 507 18218
= 12595 8
= 12597 536
imp 18220 18221
imp 507 18222
all 18223
= 12604 213
imp 12603 18225
imp 541 18226
all 18227
all 18228
spec 4615 526 4616
spec 18229 54 18230
spec 18224 18127 18231
spec 18219 96 18232
mp 507 18233 599
spec 12628 111 12641
mp 507 18235 599
mp 12623 18236 12652
mp 18214 18234 18237
mp 18192 18212 18238
mp 18170 18190 18239
mp 18138 18168 18240
= 147 18135
= 18116 18134
= 18072 14054
+ 14054 0
= 18073 18245
imp 735 18246
imp 18244 18247
= 18085 8
= 18086 11
imp 1877 18250
imp 18249 18251
all 18252
+ 15828 253
= 18254 8
+ 18254 20
= 18256 11
imp 183 18257
imp 18255 18258
all 18259
all 18260
spec 190 18116 413
spec 18261 147 18262
spec 18253 18134 18263
spec 18248 18135 18264
= 18072 0
+ 16486 3391
+ 16485 3390
= 18268 2874
+ 16494 3403
= 18270 18139
imp 17372 18271
imp 795 18272
= 17373 8
+ 16503 3415
= 18275 807
imp 18274 18276
imp 795 18277
all 18278
+ 16513 3428
= 18280 213
imp 17381 18281
imp 812 18282
all 18283
all 18284
spec 16531 3390 16532
spec 18285 1 18286
spec 18279 2874 18287
spec 18273 0 18288
mp 795 18289 843
+ 16484 3163
= 18291 2873
+ 16542 3457
= 18293 2969
imp 17414 18294
imp 507 18295
= 17415 8
= 17417 536
imp 18297 18298
imp 507 18299
all 18300
= 17423 213
imp 17422 18302
imp 541 18303
all 18304
all 18305
spec 16573 3163 16574
spec 18306 54 18307
spec 18301 2873 18308
spec 18296 8 18309
mp 507 18310 599
+ 16580 550
= 18312 3015
imp 5778 18313
imp 604 18314
= 17452 536
imp 5784 18316
imp 604 18317
all 18318
= 17456 213
imp 5791 18320
imp 623 18321
all 18322
all 18323
spec 16605 527 16606
spec 18324 54 18325
spec 18319 2872 18326
spec 18315 20 18327
mp 604 18328 672
mp 5776 18329 5850
mp 18292 18311 18330
mp 18269 18290 18331
= 18072 16618
imp 3579 18333
imp 16617 18334
= 18085 11
imp 7732 18336
imp 16622 18337
all 18338
spec 16633 130 16634
spec 18339 16486 18340
spec 18335 3391 18341
mp 16615 18342 16996
mp 3558 18343 3843
subst 18266 18267 18134 18332 18344
mp 18243 18265 18345
+ 3583 4128
+ 3582 4127
= 18348 3582
+ 3596 4136
= 18350 18140
imp 8164 18351
imp 604 18352
= 8165 8
= 10163 536
imp 18354 18355
imp 604 18356
all 18357
= 10167 213
imp 8172 18359
imp 623 18360
all 18361
all 18362
spec 4005 4127 4006
spec 18363 54 18364
spec 18358 3582 18365
spec 18353 0 18366
mp 604 18367 672
+ 3651 4187
= 18369 3651
imp 5898 18370
imp 795 18371
= 8193 807
imp 5904 18373
imp 795 18374
all 18375
= 8197 213
imp 5911 18377
imp 812 18378
all 18379
all 18380
spec 3685 3392 3686
spec 18381 1 18382
spec 18376 3581 18383
spec 18372 8 18384
mp 795 18385 843
mp 5896 18386 5943
mp 18349 18368 18387
= 736 3730
imp 88 18389
imp 3729 18390
spec 888 3583 891
spec 18391 4128 18392
mp 3727 18393 3771
mp 4305 18394 4429
subst 737 18347 18135 18388 18395
subst 735 192 18135 18396 974
mp 18242 18346 18397
subst 18133 18136 18131 18241 18398
refl 18117
law 18400
subst 18132 18117 18131 18399 18401
+ 18131 4441
+ 18130 4127
= 18404 18130
+ 18142 4447
= 18406 18142
imp 13636 18407
imp 507 18408
= 13637 8
= 13639 536
imp 18410 18411
imp 507 18412
all 18413
= 13646 213
imp 13644 18415
imp 541 18416
all 18417
all 18418
+ 13603 96
= 18420 8
+ 13653 564
= 18422 213
imp 18421 18423
imp 541 18424
all 18425
all 18426
all 18427
spec 580 18130 593
spec 18428 4127 18429
spec 18419 54 18430
spec 18414 18130 18431
spec 18409 0 18432
mp 507 18433 599
+ 18129 3392
= 18435 18129
+ 18172 4187
= 18437 18172
imp 13677 18438
imp 507 18439
= 13678 8
= 13680 536
imp 18441 18442
imp 507 18443
all 18444
= 13687 213
imp 13685 18446
imp 541 18447
all 18448
all 18449
+ 13602 96
= 18451 8
+ 13694 564
= 18453 213
imp 18452 18454
imp 541 18455
all 18456
all 18457
all 18458
spec 580 18129 593
spec 18459 3392 18460
spec 18450 54 18461
spec 18445 18129 18462
spec 18440 8 18463
mp 507 18464 599
+ 18128 756
= 18466 18128
+ 18194 2019
= 18468 18194
imp 13718 18469
imp 507 18470
= 13719 8
= 13721 536
imp 18472 18473
imp 507 18474
all 18475
= 13728 213
imp 13726 18477
imp 541 18478
all 18479
all 18480
+ 13601 96
= 18482 8
+ 13735 564
= 18484 213
imp 18483 18485
imp 541 18486
all 18487
all 18488
all 18489
spec 580 18128 593
spec 18490 756 18491
spec 18481 54 18492
spec 18476 18128 18493
spec 18471 20 18494
mp 507 18495 599
+ 18127 755
= 18497 18127
+ 18216 815
= 18499 18216
imp 13759 18500
imp 507 18501
= 13760 8
= 13762 536
imp 18503 18504
imp 507 18505
all 18506
= 13769 213
imp 13767 18508
imp 541 18509
all 18510
all 18511
+ 13600 96
= 18513 8
+ 13776 564
= 18515 213
imp 18514 18516
imp 541 18517
all 18518
all 18519
all 18520
spec 580 18127 593
spec 18521 755 18522
spec 18512 54 18523
spec 18507 18127 18524
spec 18502 96 18525
mp 507 18526 599
spec 13804 111 13827
mp 507 18528 599
mp 13800 18529 13830
mp 18498 18527 18530
mp 18467 18496 18531
mp 18436 18465 18532
mp 18405 18434 18533
= 18118 18131
= 18065 12454
+ 12454 0
= 18125 18537
imp 2080 18538
imp 18536 18539
= 18083 8
+ 18083 1
= 18542 11
imp 2080 18543
imp 18541 18544
all 18545
= 18103 8
+ 18103 20
= 18548 11
imp 183 18549
imp 18547 18550
all 18551
all 18552
spec 190 18118 413
spec 18553 1 18554
spec 18546 18131 18555
spec 18540 4441 18556
= 18065 0
+ 54 15846
+ 54 15795
= 18560 0
+ 3583 2875
+ 3582 2874
= 18563 18130
+ 3596 2902
= 18565 18142
imp 13895 18566
imp 604 18567
= 13896 8
= 13898 536
imp 18569 18570
imp 604 18571
all 18572
= 13904 213
imp 13903 18574
imp 623 18575
all 18576
all 18577
spec 4005 2874 4006
spec 18578 54 18579
spec 18573 18130 18580
spec 18568 0 18581
mp 604 18582 672
+ 3581 2873
= 18584 18129
+ 3651 2969
= 18586 18172
imp 13923 18587
imp 604 18588
= 13924 8
= 13926 536
imp 18590 18591
imp 604 18592
all 18593
= 13932 213
imp 13931 18595
imp 623 18596
all 18597
all 18598
spec 4762 2873 4763
spec 18599 54 18600
spec 18594 18129 18601
spec 18589 8 18602
mp 604 18603 672
+ 527 2872
= 18605 18128
+ 770 3015
= 18607 18194
imp 13951 18608
imp 604 18609
= 13952 8
= 13954 536
imp 18611 18612
imp 604 18613
all 18614
= 13960 213
imp 13959 18616
imp 623 18617
all 18618
all 18619
spec 3716 2872 3717
spec 18620 54 18621
spec 18615 18128 18622
spec 18610 20 18623
mp 604 18624 672
+ 526 2871
= 18626 18127
+ 626 3060
= 18628 18216
imp 13979 18629
imp 604 18630
= 13980 8
= 13982 536
imp 18632 18633
imp 604 18634
all 18635
= 13988 213
imp 13987 18637
imp 623 18638
all 18639
all 18640
spec 3349 2871 3350
spec 18641 54 18642
spec 18636 18127 18643
spec 18631 96 18644
mp 604 18645 672
spec 14011 111 14024
mp 604 18647 672
mp 14007 18648 14032
mp 18627 18646 18649
mp 18606 18625 18650
mp 18585 18604 18651
mp 18564 18583 18652
= 15846 2875
= 18560 3730
imp 15857 18655
imp 3729 18656
= 15812 0
+ 54 15812
= 18659 11
imp 18658 18660
imp 883 18661
all 18662
spec 889 15846 890
spec 18663 3583 18664
spec 18657 2875 18665
mp 3727 18666 3771
mp 18654 18667 16355
subst 18561 18562 18131 18653 18668
spec 193 15846 413
subst 18558 18559 18131 18669 18670
mp 18535 18557 18671
mp 4659 18672 5491
subst 18126 18403 18131 18534 18673
subst 18126 18131 18117 18402 18674
mp 18123 18124 18675
intro 18676
mp 18082 18121 18677
+ 18072 0
= 18679 15794
imp 18680 83
all 18681
imp 18682 83
+ 18085 0
= 18684 15811
imp 18685 83
all 18686
imp 18687 83
+ 15811 8
= 18091 18689
imp 18690 83
all 18691
imp 18692 83
imp 166 18693
imp 18688 18694
+ 18254 0
= 18696 15940
imp 18697 83
all 18698
imp 18699 83
+ 18256 0
+ 15940 8
= 18701 18702
imp 18703 83
all 18704
imp 18705 83
imp 92 18706
imp 18700 18707
all 18708
+ 9827 2940
+ 18710 248
+ 18711 0
= 18712 96
imp 18713 83
all 18714
imp 18715 83
+ 18711 20
+ 18717 0
= 18718 119
imp 18719 83
all 18720
imp 18721 83
imp 92 18722
imp 18716 18723
all 18724
all 18725
spec 128 18116 413
spec 18726 15845 18727
spec 18709 147 18728
spec 18695 8 18729
+ 15780 0
= 18731 15793
imp 18732 83
all 18733
imp 18734 83
+ 15805 0
= 18736 15810
imp 18737 83
all 18738
imp 18739 83
+ 15810 8
= 18684 18741
imp 18742 83
all 18743
imp 18744 83
imp 1638 18745
imp 18740 18746
+ 15828 0
= 18748 15939
imp 18749 83
all 18750
imp 18751 83
+ 16628 0
+ 15939 8
= 18753 18754
imp 18755 83
all 18756
imp 18757 83
imp 92 18758
imp 18752 18759
all 18760
+ 18710 0
= 18762 96
imp 18763 83
all 18764
imp 18765 83
+ 18710 20
+ 18767 0
= 18768 119
imp 18769 83
all 18770
imp 18771 83
imp 92 18772
imp 18766 18773
all 18774
all 18775
spec 128 15789 413
spec 18776 15844 18777
spec 18761 130 18778
spec 18747 96 18779
= 283 352
imp 18781 83
all 18782
imp 18783 83
= 1567 253
imp 18785 83
all 18786
imp 18787 83
= 9922 248
imp 18789 83
all 18790
imp 18791 83
+ 248 8
= 18736 18793
imp 18794 83
all 18795
imp 18796 83
imp 17775 18797
imp 18792 18798
+ 249 0
= 18800 251
imp 18801 83
all 18802
imp 18803 83
+ 16776 0
+ 251 8
= 18805 18806
imp 18807 83
all 18808
imp 18809 83
imp 92 18810
imp 18804 18811
all 18812
+ 9827 0
= 18814 96
imp 18815 83
all 18816
imp 18817 83
+ 9827 20
+ 18819 0
= 18820 119
imp 18821 83
all 18822
imp 18823 83
imp 92 18824
imp 18818 18825
all 18826
all 18827
spec 128 352 413
spec 18828 275 18829
spec 18813 111 18830
spec 18799 131 18831
spec 9975 275 9976
mp 15770 18833 413
mp 18788 18832 18834
= 111 131
spec 17786 131 17787
subst 5620 131 111 413 5622
mp 18836 18837 18838
mp 18784 18835 18839
mp 18735 18780 18840
mp 2315 18841 413
mp 18683 18730 18842
mp 178 18843 413
mp 18078 18678 18844
mp 18070 18071 18845
intro 18846
mp 334 6281 18847
intro 18848
intro 18849
intro 18850
gen 18851
gen 18852
gen 18853
gen 18854
gen 18855
spec 18064 250 18856
spec 18058 202 18857
spec 18052 203 18858
spec 18043 111 18859
spec 18035 96 18860
mp 252 18861 413
mp 255 18862 413
mp 260 18863 413
mp 287 413 18864
mp 289 18028 18865
intro 18866
mp 260 413 413
mp 261 18867 18868
mp 88 413 18869
intro 18870
mp 12298 17216 18871
intro 18872
dne 18873
intro 18874
mp 290 413 413
intro 18876
intro 18877
mp 292 413 18878
intro 18879
dne 18880
mp 290 18875 18881
intro 18882
mp 282 413 413
intro 18884
intro 18885
mp 292 413 18886
intro 18887
dne 18888
mp 282 18883 18889
intro 18890
mp 269 413 413
intro 18892
intro 18893
mp 271 413 18894
intro 18895
dne 18896
mp 269 18891 18897
intro 18898
mp 262 413 413
intro 18900
intro 18901
mp 271 413 18902
intro 18903
dne 18904
mp 262 18899 18905
intro 18906
intro 18907
intro 18908
intro 18909
intro 18910
gen 18911
gen 18912
gen 18913
gen 18914
gen 18915
gen 18916
gen 18917
gen 18918
mp 306 12297 18919
intro 18920
intro 18921
= 16 45
= 8 20
imp 18923 18924
spec 49 0 413
spec 48 8 18926
spec 18925 20 18927
mp 233 413 413
intro 18929
intro 18930
mp 241 413 18931
intro 18932
dne 18933
= 21 21
spec 229 8 413
refl 21
law 18937
mp 18935 18936 18938
intro 18939
mp 231 18934 18940
mp 232 18928 18941
intro 18942
gen 18943
gen 18944
gen 18945
mp 247 18922 18946
intro 18947
imp 158 83
spec 180 0 413
spec 179 8 18950
mp 18949 18951 413
mp 166 413 18952
intro 18953
dne 18954
intro 18955
gen 18956
gen 18957
mp 227 18948 18958
intro 18959
* 250 8
+ 18961 203
* 202 8
+ 18963 111
+ 18962 18964
= 18965 0
* 204 0
+ 18967 206
* 2842 8
+ 18969 353
= 18970 0
+ 70 206
* 96 8
+ 18973 353
+ 18973 0
= 18974 18975
refl 18972
law 18977
subst 18976 206 8 413 18978
+ 64 353
= 18970 18980
refl 18968
law 18982
subst 18981 204 20 413 18983
subst 18971 18972 213 18979 18984
* 0 203
* 0 202
+ 18987 2376
+ 18986 18988
= 0 18970
+ 18986 18987
+ 18991 2376
* 8 202
* 8 250
+ 18993 18994
+ 18995 0
+ 18994 0
+ 18993 18997
= 18996 18998
* 20 250
+ 19000 8
+ 19001 0
+ 19000 11
= 19002 19003
all 19004
spec 26 18986 413
spec 19005 18987 19006
spec 18999 2376 19007
+ 18991 206
+ 18995 353
= 19010 18996
+ 0 203
= 283 19012
spec 18 111 413
spec 19013 96 19014
refl 19009
law 19016
subst 19011 206 2376 19015 19017
+ 0 353
= 18970 19019
= 18969 0
+ 203 202
* 19022 0
+ 202 250
* 19024 8
= 19025 0
+ 210 208
+ 18963 18961
= 19028 0
+ 18986 208
+ 18993 18961
+ 18993 0
= 19031 19032
* 250 0
* 0 250
= 19034 19035
spec 66 202 413
spec 19036 0 19037
refl 19030
law 19039
subst 19033 208 18987 19038 19040
+ 0 18961
= 19028 19042
= 208 18987
spec 66 203 413
spec 19044 0 19045
refl 19027
law 19047
subst 19043 210 18986 19046 19048
subst 19029 19030 18991 19041 19049
* 19024 0
+ 208 19034
= 19051 19052
* 15631 0
+ 19034 59
= 19054 19055
all 19056
spec 80 203 413
spec 19057 202 19058
spec 19053 0 19059
subst 19026 19027 18991 19050 19060
= 18969 64
+ 0 250
= 263 19063
spec 18 202 413
spec 19064 203 19065
refl 18967
law 19067
subst 19062 204 19022 19066 19068
subst 19021 19023 18991 19061 19069
subst 19020 18967 18991 19070 18983
subst 18971 19009 18992 19018 19071
subst 18971 18992 18989 19008 19072
subst 18990 18968 18989 19073 18983
+ 18987 111
+ 18986 96
+ 19075 19076
+ 18994 203
+ 18993 111
+ 19078 19079
= 19080 0
+ 18986 2376
+ 18987 19082
+ 18994 19032
= 19084 18998
* 20 2940
+ 19086 11
+ 19086 0
+ 8 19088
= 19087 19089
all 19090
spec 37 18987 413
spec 19091 18986 19092
spec 19085 2376 19093
+ 111 19076
+ 18987 19095
+ 203 19079
+ 18994 19097
= 19098 18997
= 19097 0
+ 18986 206
+ 18993 353
= 19102 19032
refl 19101
law 19104
subst 19103 206 2376 19015 19105
+ 203 19032
+ 18993 283
= 19107 19108
+ 202 11
+ 8 9849
= 19110 19111
all 19112
spec 37 111 413
spec 19113 18986 19114
spec 19109 96 19115
subst 19100 19101 19082 19106 19116
refl 19096
law 19118
subst 19099 19095 19082 19117 19119
+ 19078 0
+ 18994 283
= 19121 19122
+ 19086 8
+ 19124 0
= 19125 19087
all 19126
spec 26 18987 413
spec 19127 111 19128
spec 19123 19076 19129
subst 19081 19096 19083 19120 19130
subst 19081 19083 18989 19094 19131
+ 19075 211
+ 19078 18964
= 19134 19121
+ 0 111
= 18964 19136
refl 211
law 19138
subst 19137 210 18986 19046 19139
refl 19133
law 19141
subst 19135 211 19076 19140 19142
+ 0 18964
= 18965 19144
= 18962 19012
refl 209
law 19147
subst 19146 208 18987 19038 19148
refl 212
law 19150
subst 19145 209 19075 19149 19151
subst 18966 19133 19077 19143 19152
subst 18966 19077 18989 19132 19153
subst 18966 18989 18968 19074 19154
subst 18966 18968 213 18985 19155
intro 19156
intro 19157
gen 19158
gen 19159
gen 19160
gen 19161
gen 19162
gen 19163
gen 19164
mp 223 18960 19165
intro 19166
+ 508 8
= 0 19168
= 19168 0
spec 6 0 413
= 19168 16
refl 196
law 19173
subst 19172 195 1 944 19174
subst 19170 5 0 19171 19175
subst 19169 196 0 19176 19174
subst 183 0 196 19177 413
intro 19178
gen 19179
gen 19180
gen 19181
mp 201 19167 19182
intro 19183
spec 18 0 413
spec 17 54 19185
+ 8 54
= 0 19187
= 19187 0
s 2
s 1191
= 19191 147
refl 19190
law 19193
subst 19192 2 0 932 19194
addS 0 1
law 19196
subst 19189 19190 147 19195 19197
refl 14028
law 19199
subst 19188 14028 147 19198 19200
subst 735 14028 192 19186 19201
gen 19202
mp 194 19184 19203
intro 19204
= 2357 28
refl 2339
law 19207
subst 19206 20 0 413 19208
+ 0 96
= 206 19210
refl 184
law 19212
subst 19211 96 8 413 19213
subst 719 2339 11 19209 19214
intro 19215
intro 19216
gen 19217
gen 19218
gen 19219
gen 19220
mp 191 19205 19221
intro 19222
imp 243 83
spec 169 0 413
spec 168 8 19225
imp 10514 2771
spec 160 8 413
spec 19227 0 19228
mp 154 19229 413
mp 158 19226 19230
imp 183 105
spec 94 8 413
spec 19232 0 19233
subst 243 0 8 413 15223
mp 88 19234 19235
mp 92 413 19236
intro 19237
mp 19224 19231 19238
intro 19239
gen 19240
gen 19241
mp 181 19223 19242
intro 19243
imp 92 1628
imp 2717 19245
spec 1641 0 1642
spec 19246 8 19247
imp 183 83
imp 19249 1628
imp 105 19250
spec 169 8 413
spec 19251 0 19252
mp 92 19253 413
mp 162 19254 413
mp 166 19248 19255
mp 158 19256 413
mp 1615 1616 19257
intro 19258
dne 19259
intro 19260
intro 19261
gen 19262
gen 19263
mp 174 19244 19264
intro 19265
spec 152 0 413
mp 146 19267 413
spec 1563 0 413
= 12253 0
= 0 117
refl 119
law 19272
subst 19271 119 20 413 19273
subst 281 20 119 19274 15216
= 12253 112
subst 2746 8 147 413 2748
+ 54 19210
+ 96 147
+ 111 9
= 0 19280
= 19280 0
+ 96 192
+ 111 736
= 19284 0
+ 54 97
+ 54 1541
= 19287 192
= 112 19136
spec 18 96 413
spec 19289 0 19290
refl 19286
law 19292
subst 19288 97 19210 19291 19293
+ 111 192
= 19295 3958
+ 203 11
+ 8 283
= 19297 19298
all 19299
spec 37 96 413
spec 19300 54 19301
spec 19296 0 19302
subst 19285 19286 19278 19294 19303
= 19280 112
refl 19279
law 19306
subst 19305 147 192 19202 19307
subst 19282 19283 19278 19304 19308
subst 19281 19279 19278 19309 19307
+ 691 0
+ 3734 8
= 19312 0
+ 3734 0
= 19314 3958
+ 736 0
= 19316 1651
all 19317
spec 26 54 413
spec 19318 96 19319
spec 19315 0 19320
subst 19313 19286 19278 19294 19321
= 12253 16
+ 96 54
spec 19289 54 19290
+ 111 54
= 0 19326
= 19326 0
s 3908
s 4349
= 19330 147
refl 19329
law 19332
subst 19331 3908 96 3910 19333
addS 96 1
law 19335
subst 19328 19329 288 19334 19336
refl 19324
law 19338
subst 19327 19324 288 19337 19339
subst 7732 19324 691 19325 19340
refl 1548
law 19342
subst 19323 288 691 19341 19343
subst 19270 19311 19278 19322 19344
subst 19270 19278 19279 19310 19345
subst 19276 147 8 19277 19346
subst 19270 119 20 19275 19347
mp 2714 19269 19348
intro 19349
mp 1565 413 19350
intro 19351
gen 19352
mp 150 19268 19353
intro 19354
dne 19355
mp 2717 413 19356
intro 19357
= 96 97
subst 243 0 1 413 15223
= 0 3908
refl 1150
law 19362
subst 19361 1150 20 1152 19363
subst 19359 1 0 19360 19364
subst 1122 28 8 413 19365
mp 40 413 19366
intro 19367
dne 19368
mp 2717 413 19369
intro 19370
mp 146 19358 19371
intro 19372
dne 19373
mp 2717 413 19374
intro 19375
gen 19376
mp 91 413 19377
intro 19378
dne 19379
intro 19380
intro 19381
gen 19382
gen 19383
mp 170 19266 19384
intro 19385
= 11 130
imp 19387 83
all 19388
imp 19389 83
imp 224 19390
all 19391
imp 160 19392
all 19393
imp 86 83
= 11 1
imp 19396 83
all 19397
imp 19398 83
imp 19395 19399
all 19400
ind 160
spec 86 0 413
mp 86 413 19403
intro 19404
dne 19405
intro 19406
gen 19407
mp 19401 19402 19408
= 28 288
imp 19410 83
all 19411
imp 19412 83
spec 137 0 413
spec 136 20 19414
imp 10519 15509
spec 19416 0 413
= 276 9
imp 19418 83
all 19419
imp 19420 83
imp 10518 19421
spec 137 20 413
spec 19422 0 19423
mp 105 19424 413
subst 1638 147 8 19277 19425
mp 2717 413 19426
intro 19427
mp 10514 19417 19428
mp 2771 19415 19429
subst 17957 147 8 19277 19430
mp 19413 413 19431
intro 19432
gen 19433
mp 150 19268 19434
intro 19435
dne 19436
mp 19390 413 19437
intro 19438
= 11 288
imp 19440 83
all 19441
imp 19442 83
spec 86 9 413
subst 19443 1 0 19360 19444
mp 19390 413 19445
intro 19446
mp 146 19439 19447
intro 19448
dne 19449
intro 19450
gen 19451
intro 19452
gen 19453
mp 19394 19409 19454
mp 161 19386 19455
intro 19456
= 147 1
imp 19458 83
= 9 147
imp 19460 83
all 19461
imp 19462 83
imp 19459 19463
imp 152 19464
all 19465
imp 2287 83
= 1 147
imp 19468 83
all 19469
imp 19470 83
imp 19467 19471
ind 152
mp 2287 413 2293
intro 19474
dne 19475
intro 19476
mp 19472 19473 19477
= 147 147
spec 19461 0 413
refl 147
law 19481
mp 19479 19480 19482
intro 19483
intro 19484
intro 19485
gen 19486
mp 19466 19478 19487
mp 153 19457 19488
intro 19489
nz 0
law 19491
= 2390 1191
+ 0 9
= 19494 2
= 9 1
imp 19495 19496
+ 0 130
= 19498 16
imp 19499 718
all 19500
spec 49 147 413
spec 19501 1 19502
spec 19497 8 19503
= 0 1150
refl 1191
law 19506
subst 19505 1191 8 1193 19507
subst 1646 8 1191 19508 413
+ 884 8
= 19510 0
= 1652 192
= 28 45
spec 18 8 413
spec 19513 0 19514
refl 1651
law 19516
subst 19512 11 16 19515 19517
+ 884 0
= 19519 1373
spec 19318 8 19319
spec 19520 0 19521
subst 19511 1651 2565 19518 19522
= 273 16
spec 19513 54 19514
+ 20 54
= 0 19526
= 19526 0
s 1150
= 19529 147
refl 19191
law 19531
subst 19530 1191 8 1193 19532
addS 8 1
law 19534
subst 19528 19191 9 19533 19535
refl 19187
law 19537
subst 19527 19187 9 19536 19538
subst 1877 19187 736 19525 19539
subst 19524 9 736 19540 2708
subst 1646 19316 2565 19523 19541
subst 2706 10 2565 19542 2708
+ 8 192
+ 20 736
= 19545 0
+ 20 192
= 19547 1373
+ 96 11
+ 8 97
= 19549 19550
all 19551
spec 37 8 413
spec 19552 54 19553
spec 19548 0 19554
subst 19546 1651 2565 19518 19555
= 2347 28
subst 19557 147 192 19202 2508
subst 2401 19544 2565 19556 19558
subst 2401 2565 10 19543 19559
subst 2401 10 1191 19509 19560
mp 19493 19504 19561
mp 19458 19492 19562
mp 83 413 19563
intro 19564
gen 19565
mp 141 413 19566
intro 19567
dne 19568
intro 19569
gen 19570
mp 144 19490 19571
intro 19572
= 1548 130
imp 19574 83
all 19575
imp 19576 83
spec 19575 0 413
= 352 147
= 0 119
refl 28
law 19581
subst 19580 28 8 413 19582
subst 2746 8 28 19583 2748
+ 54 45
= 0 324
+ 45 54
+ 8 96
+ 19588 54
= 19589 0
+ 0 884
= 19544 1651
spec 37 0 413
spec 36 54 19593
spec 19592 20 19594
+ 0 19526
+ 8 19324
= 19597 11
= 97 19210
spec 18 20 413
spec 19599 54 19600
refl 19596
law 19602
subst 19598 19526 884 19601 19603
+ 19588 0
= 19605 19550
spec 26 0 413
spec 25 20 19607
spec 19606 54 19608
subst 19590 19596 19591 19604 19609
subst 19590 19591 19585 19595 19610
s 45
= 0 19589
+ 45 1
s 19614
+ 19588 1
s 19616
= 19617 147
add0 45
law 19619
refl 19615
law 19621
subst 19618 19614 45 19620 19622
addS 45 1
law 19624
subst 19590 19615 19612 19623 19625
refl 19587
law 19627
subst 19613 19587 19612 19626 19628
= 324 147
spec 19599 0 19600
refl 480
law 19632
subst 19630 28 45 19631 19633
subst 1372 19612 19587 19629 19634
subst 1372 19587 19585 19611 19635
subst 19586 480 19585 19636 19633
+ 691 8
= 19638 0
= 1374 192
refl 1373
law 19641
subst 19640 28 45 19631 19642
= 19311 19286
spec 19318 20 19319
spec 19644 0 19645
subst 19639 1373 19585 19643 19646
= 352 16
= 0 19324
= 19324 0
= 19329 147
refl 19529
law 19652
subst 19651 1150 20 1152 19653
addS 20 1
law 19655
subst 19650 19529 130 19654 19656
refl 19526
law 19658
subst 19649 19526 130 19657 19659
subst 3579 19526 884 19601 19660
subst 19648 130 884 19661 5622
subst 5228 19519 19585 19647 19662
subst 5228 19585 480 19637 19663
subst 19579 28 8 19584 19664
mp 132 19578 19665
intro 19666
mp 19577 413 19667
intro 19668
gen 19669
mp 91 413 19670
intro 19671
dne 19672
intro 19673
gen 19674
gen 19675
mp 138 19573 19676
intro 19677
= 9912 117
imp 19679 83
all 19680
imp 19681 83
= 9917 465
imp 19683 83
all 19684
imp 19685 83
+ 465 11
= 19687 117
spec 19684 11 413
+ 6312 21
= 19690 19210
= 0 2783
refl 1554
law 19693
subst 19692 1554 111 413 19694
refl 111
law 19696
subst 12312 111 1554 19695 19697
= 19690 10449
= 0 1541
refl 97
law 19701
subst 19700 97 20 413 19702
subst 281 20 97 19703 15216
= 19690 0
+ 96 203
+ 8 19706
+ 0 19707
+ 1554 97
+ 2783 1541
= 0 19710
= 19710 0
+ 8 203
+ 19713 19210
+ 20 202
+ 8 111
+ 19715 19716
= 19717 0
+ 0 19706
+ 8 19719
spec 19552 0 19553
spec 35 19706 19721
+ 203 19210
+ 8 19723
+ 202 19716
+ 20 19725
= 19726 28
= 19725 0
+ 0 465
+ 8 6312
= 19730 11
+ 0 202
= 9849 19732
spec 18 203 413
spec 19733 96 19734
refl 19729
law 19736
subst 19731 465 19706 19735 19737
+ 250 11
+ 8 263
= 19739 19740
all 19741
spec 37 203 413
spec 19742 0 19743
spec 19112 96 19744
subst 19728 19729 19719 19738 19745
refl 19724
law 19747
subst 19727 19723 19719 19746 19748
+ 19715 0
+ 20 9849
= 19750 19751
+ 119 0
= 19753 19549
all 19754
spec 26 8 413
spec 19755 203 19756
spec 19752 19210 19757
subst 19718 19724 19720 19749 19758
subst 19718 19720 19708 19722 19759
+ 19713 97
+ 19715 1541
= 19762 19750
refl 19761
law 19764
subst 19763 97 19210 19291 19765
+ 0 1541
= 19710 19767
spec 19733 8 19734
refl 19709
law 19770
subst 19768 1554 19713 19769 19771
subst 19712 19761 19714 19766 19772
subst 19712 19714 19708 19760 19773
subst 19711 19709 19708 19774 19771
+ 19706 16
+ 111 202
+ 19777 2339
= 19778 0
+ 0 19713
+ 96 19780
+ 8 19715
+ 111 19782
= 19783 0
+ 96 19713
+ 0 19785
+ 111 19715
+ 8 19787
= 19788 11
+ 111 28
+ 20 112
= 19790 19791
spec 19300 8 19301
spec 19792 203 19793
refl 19786
law 19795
subst 19789 19785 19707 19794 19796
+ 111 11
+ 8 112
= 19798 19799
spec 19300 0 19301
spec 19800 19713 19801
subst 19784 19786 19708 19797 19802
+ 203 16
+ 96 19804
+ 202 2339
+ 111 19806
= 19807 112
= 19806 0
+ 0 1554
+ 8 2783
= 19811 11
refl 19810
law 19813
subst 19812 1554 19713 19769 19814
spec 19112 8 19744
subst 19809 19810 19780 19815 19816
refl 19805
law 19818
subst 19808 19804 19780 19817 19819
+ 19777 0
+ 111 9849
= 19821 19822
= 2759 19297
all 19824
spec 26 96 413
spec 19825 203 19826
spec 19823 16 19827
subst 19779 19805 19781 19820 19828
subst 19779 19781 19708 19803 19829
+ 19706 11
+ 19777 21
= 19832 19821
refl 19831
law 19834
subst 19833 11 16 19515 19835
+ 0 21
= 19690 19837
refl 19687
law 19839
subst 19838 465 19706 19735 19840
subst 19705 19831 19776 19836 19841
subst 19705 19776 19708 19830 19842
subst 19705 19708 19709 19775 19843
subst 19699 97 20 19704 19844
subst 19691 1554 111 19698 19845
mp 19688 19689 19846
intro 19847
mp 19686 413 19848
intro 19849
gen 19850
mp 100 413 19851
intro 19852
dne 19853
mp 19682 413 19854
intro 19855
gen 19856
mp 115 413 19857
intro 19858
dne 19859
intro 19860
intro 19861
gen 19862
gen 19863
gen 19864
gen 19865
mp 129 19678 19866
intro 19867
= 112 20
imp 19869 83
all 19870
imp 19871 83
= 19798 20
spec 2658 11 413
+ 203 21
= 19875 0
= 19875 16
= 0 1128
refl 1541
law 19879
subst 19878 1541 96 413 19880
refl 96
law 19882
subst 12303 96 1541 19881 19883
+ 0 19716
+ 1128 8
= 0 19886
= 19886 0
+ 19716 0
+ 20 203
+ 19890 8
= 19891 0
+ 8 19136
spec 35 111 19721
+ 20 1554
= 19895 28
spec 19013 0 19014
refl 19799
law 19898
subst 19896 112 19136 19897 19899
+ 19890 0
+ 20 283
= 19901 19902
spec 19755 111 19756
spec 19903 0 19904
subst 19892 19799 19893 19900 19905
subst 19892 19893 19885 19894 19906
= 19886 16
spec 19013 8 19014
refl 11925
law 19910
subst 19908 1541 19716 19909 19911
subst 19888 19889 19885 19907 19912
subst 19887 11925 19885 19913 19911
+ 111 16
+ 203 2339
= 19916 0
+ 8 1128
= 19918 11
refl 19767
law 19920
subst 19919 1541 19716 19909 19921
spec 19113 0 19114
spec 19299 8 19923
subst 19917 19767 19885 19922 19924
= 19875 283
refl 19798
law 19927
subst 19926 11 16 19515 19928
subst 19876 19915 19885 19925 19929
subst 19876 19885 11925 19914 19930
subst 19877 1541 96 19884 19931
subst 19876 97 20 19704 19932
mp 19873 19874 19933
intro 19934
mp 2660 413 19935
intro 19936
gen 19937
mp 100 413 19938
intro 19939
dne 19940
mp 19872 413 19941
intro 19942
gen 19943
mp 100 413 19944
intro 19945
dne 19946
intro 19947
intro 19948
gen 19949
gen 19950
gen 19951
mp 110 19868 19952
intro 19953
= 1191 0
spec 90 1 413
= 1150 0
subst 19957 8 0 413 1193
mp 19955 19956 19958
intro 19959
intro 19960
gen 19961
gen 19962
mp 95 19954 19963
intro 19964
spec 84 0 413
mp 6 19966 19171
intro 19967
gen 19968
mp 87 19965 19969
intro 19970
* 184 8
= 19972 0
* 0 21
* 8 184
= 19975 0
* 0 20
+ 19977 64
* 8 96
* 8 20
+ 19979 19980
= 19981 0
+ 70 64
+ 18973 19980
= 19984 18975
spec 66 0 413
spec 65 8 19986
refl 19983
law 19988
subst 19985 64 59 19987 19989
+ 0 19980
= 19981 19991
spec 65 20 19986
refl 19978
law 19994
subst 19992 19977 70 19993 19995
subst 19982 19983 77 19990 19996
* 8 97
+ 19979 59
= 19998 19999
spec 74 0 413
spec 73 20 20001
spec 20000 8 20002
subst 19976 19978 77 19997 20003
* 184 0
* 0 184
= 20005 20006
spec 66 21 413
spec 20007 0 20008
subst 19973 19974 77 20004 20009
gen 20010
gen 20011
gen 20012
mp 81 19971 20013
intro 20014
* 20 2390
* 20 147
+ 69 20017
= 20016 20018
imp 72 20019
all 20020
* 8 2
* 8 1
+ 59 20023
= 20022 20024
ind 72
* 20 1191
= 20027 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 20031 20032
* 20 1
= 0 20034
mul0 8
law 20036
refl 20023
law 20038
subst 20035 20023 1 20037 20039
refl 20030
law 20041
subst 20033 1 20023 20040 20042
= 0 20031
add0 59
law 20045
subst 20044 20030 59 20046 20042
subst 20029 20030 20024 20043 20047
= 20027 70
refl 20022
law 20050
subst 20049 2 0 932 20051
subst 20028 59 20024 20048 20052
mp 20025 20026 20053
* 96 2347
= 20055 0
* 20 12
* 96 1591
= 20058 0
+ 68 20
* 96 21
+ 20061 96
= 20062 0
+ 71 20
* 96 20
+ 20065 18973
+ 20066 96
= 20067 0
+ 70 20
+ 69 20069
+ 18973 96
+ 20065 20071
+ 20065 0
= 20072 20073
* 96 9
= 0 20075
mulS 20 0
law 20077
refl 20017
law 20079
subst 20076 20017 20069 20078 20080
refl 20070
law 20082
subst 20074 20069 20017 20081 20083
+ 20066 0
+ 20065 18975
= 20085 20086
* 111 96
+ 20088 8
+ 20089 0
+ 20088 11
= 20090 20091
all 20092
spec 26 69 413
spec 20093 70 20094
spec 20087 20 20095
subst 20068 20070 20018 20084 20096
= 20062 19210
refl 20060
law 20099
subst 20098 68 71 413 20100
subst 20063 20064 20018 20097 20101
mulS 20 11
law 20103
subst 20059 20060 20018 20102 20104
* 96 0
= 20055 20106
addS 8 0
law 20108
refl 20016
law 20110
subst 20107 2390 12 20109 20111
subst 20056 20057 20018 20105 20112
intro 20113
gen 20114
mp 20021 20054 20115
gen 20116
gen 20117
mp 75 20015 20118
intro 20119
* 8 147
* 147 8
= 20121 20122
imp 65 20123
all 20124
* 0 1
= 20126 51
ind 65
= 20023 0
= 0 496
refl 51
law 20131
subst 20130 51 1 1174 20132
mul0 0
law 20134
subst 20129 1 51 20133 20135
mp 20127 20128 20136
* 20 9
= 20138 0
+ 59 8
+ 69 20
= 20141 0
+ 64 8
* 9 20
= 0 20144
spec 62 0 413
spec 61 8 20146
refl 20122
law 20148
subst 20145 20122 20143 20147 20149
= 20141 45
refl 20140
law 20152
subst 20151 59 64 413 20153
subst 20142 20143 20122 20150 20154
mulS 8 0
law 20156
subst 20139 20140 20122 20155 20157
intro 20158
gen 20159
mp 20125 20137 20160
gen 20161
mp 67 20120 20162
intro 20163
* 9 147
+ 20121 147
= 20165 20166
imp 61 20167
all 20168
* 147 1
+ 20126 1
= 20170 20171
ind 61
* 9 1
= 20174 0
+ 20023 1
= 0 20176
add0 20126
law 20178
refl 20171
law 20180
subst 20177 20171 20126 20179 20181
= 0 20023
refl 20126
law 20184
subst 20183 20126 1 20135 20185
subst 2080 20126 20171 20182 20186
mul0 147
law 20188
subst 20175 1 20171 20187 20189
mp 20172 20173 20190
* 130 9
= 20192 0
+ 58 9
* 130 8
+ 20195 130
= 20196 0
+ 60 9
+ 69 8
+ 20199 130
= 20200 0
+ 60 8
s 20202
+ 20199 20
s 20204
= 20205 0
+ 20140 0
s 20207
+ 20141 8
s 20209
= 20210 0
+ 20140 147
+ 20141 9
= 20213 19494
= 0 20138
refl 20121
law 20216
subst 20215 20121 20140 20157 20217
refl 20212
law 20219
subst 20214 20140 20121 20218 20220
= 0 20213
addS 20140 0
law 20223
subst 20222 20212 20208 20224 20220
subst 20211 20212 20166 20221 20225
= 20205 147
+ 20199 0
+ 20032 8
= 20228 20229
+ 20065 8
+ 20231 0
+ 20073 8
= 20232 20233
all 20234
spec 32 59 413
spec 20235 0 20236
spec 20230 8 20237
refl 20203
law 20239
subst 20227 20202 20207 20238 20240
subst 20206 20208 20166 20226 20241
addS 60 8
law 20243
subst 20201 20203 20166 20242 20244
= 20196 19498
refl 20194
law 20247
subst 20246 58 60 413 20248
subst 20197 20198 20166 20245 20249
mulS 9 0
law 20251
subst 20193 20194 20166 20250 20252
intro 20253
gen 20254
mp 20169 20191 20255
gen 20256
mp 63 20164 20257
intro 20258
* 54 147
= 20260 147
imp 56 20261
all 20262
* 54 1
= 20264 1
ind 56
mul0 54
law 20267
mp 20265 20266 20268
* 54 9
= 20270 0
= 1647 0
s 675
s 1656
= 20274 0
s 55
s 489
= 20277 147
refl 20276
law 20279
subst 20278 55 0 413 20280
= 20274 147
add0 55
law 20283
refl 20273
law 20285
subst 20282 675 55 20284 20286
subst 20275 20276 147 20281 20287
addS 55 1
law 20289
subst 20272 20273 147 20288 20290
mulS 54 0
law 20292
subst 20271 677 147 20291 20293
intro 20294
gen 20295
mp 20263 20269 20296
mp 57 20259 20297
intro 20298
* 1 147
= 20300 1
imp 52 20301
all 20302
* 1 1
= 20304 1
ind 52
mul0 1
law 20307
mp 20305 20306 20308
* 1 9
= 20310 0
= 1719 0
add0 51
law 20313
subst 20312 51 1 413 20314
mulS 1 0
law 20316
subst 20311 845 1 20315 20317
intro 20318
gen 20319
mp 20303 20309 20320
mp 53 20299 20321
intro 20322
= 97 28
= 96 20
imp 20324 20325
= 112 11
imp 20327 1121
all 20328
spec 43 20 413
spec 20329 8 20330
spec 20326 0 20331
= 19588 0
spec 17 8 19185
subst 20333 16 11 20334 413
subst 1432 45 11 20335 19631
mp 39 20332 20336
intro 20337
gen 20338
gen 20339
gen 20340
mp 50 20323 20341
intro 20342
+ 20 147
= 20344 2390
imp 20345 40
imp 41 20346
all 20347
= 1191 2
imp 20349 88
ind 41
subst 19957 2 0 932 413
subst 183 1191 0 20352 19508
intro 20353
mp 20350 20351 20354
= 480 12
inj 28 11
law 20357
+ 96 9
= 20359 0
subst 20360 2390 12 20109 413
= 0 20359
addS 20 0
law 20363
refl 20344
law 20365
subst 20362 20344 480 20364 20366
subst 1372 20344 12 20361 20367
mp 20356 20358 20368
mp 39 413 20369
intro 20370
intro 20371
gen 20372
mp 20348 20355 20373
gen 20374
gen 20375
mp 44 20343 20376
intro 20377
+ 96 21
= 20379 0
+ 184 8
= 20381 0
+ 2339 0
+ 2357 0
+ 20 97
= 20384 20385
spec 19755 20 19756
spec 20386 0 20387
= 20381 16
spec 19599 8 19600
refl 22
law 20391
subst 20389 21 2339 20390 20392
subst 20382 20383 34 20388 20393
= 0 20381
+ 96 28
= 234 20396
= 11925 19798
all 20398
spec 26 20 413
spec 20399 8 20400
spec 20397 0 20401
subst 20395 22 23 20402 20392
subst 20380 22 34 20394 20403
gen 20404
gen 20405
gen 20406
mp 38 20378 20407
intro 20408
+ 20 16
+ 119 20
= 0 20411
spec 20399 0 20400
spec 19754 8 20413
refl 29
law 20415
subst 20412 29 20410 20414 20416
= 20379 97
refl 23
law 20419
subst 20418 11 16 19515 20420
subst 20380 20410 29 20417 20421
subst 20382 23 29 20422 20402
gen 20423
gen 20424
gen 20425
mp 33 20409 20426
intro 20427
+ 21 147
+ 20 2390
= 20429 20430
imp 24 20431
all 20432
+ 11 1
+ 8 2
= 20434 20435
ind 24
+ 21 1
= 20438 0
= 21 28
= 0 1191
refl 2
law 20442
subst 20441 2 0 932 20443
refl 11
law 20445
subst 20440 0 2 20444 20446
add0 11
law 20448
subst 20439 11 20435 20447 20449
mp 20436 20437 20450
+ 184 9
= 20452 0
s 22
s 20381
= 20455 0
s 23
s 20379
= 20458 0
+ 20 12
+ 96 1591
= 20461 97
subst 2400 2390 12 20109 2508
refl 20460
law 20464
subst 20462 12 2390 20463 20465
= 0 20461
addS 20 11
law 20468
subst 20467 20460 20457 20469 20465
subst 20459 20460 20430 20466 20470
= 20455 147
refl 20454
law 20473
subst 20472 22 23 413 20474
subst 20456 20457 20430 20471 20475
addS 21 0
law 20477
subst 20453 20454 20430 20476 20478
intro 20479
gen 20480
mp 20433 20451 20481
gen 20482
gen 20483
mp 27 20428 20484
intro 20485
+ 147 8
= 2390 20487
imp 17 20488
all 20489
= 2 5
ind 17
= 0 1185
refl 5
law 20494
subst 20493 5 0 19171 20495
subst 19955 0 5 20496 932
mp 20491 20492 20497
+ 9 20
= 0 20499
spec 14 0 413
spec 13 8 20501
refl 20487
law 20503
subst 20500 20487 2391 20502 20504
= 1591 147
subst 20506 11 16 413 1821
subst 1650 2391 20487 20505 20507
subst 2401 12 20487 20508 20109
intro 20509
gen 20510
mp 20490 20498 20511
gen 20512
mp 19 20486 20513
intro 20514
+ 9 147
s 2390
= 20516 20517
imp 13 20518
all 20519
+ 147 1
= 20521 19190
ind 13
+ 9 1
= 20524 0
subst 19460 0 2 20444 19482
add0 147
law 20527
subst 20525 147 19190 20526 20528
mp 20522 20523 20529
+ 130 9
= 20531 0
s 12
s 1591
= 20534 147
refl 20533
law 20536
subst 20535 12 2390 20463 20537
= 11997 147
refl 12046
law 20540
subst 20539 10 12 413 20541
subst 12189 20533 20517 20538 20542
addS 9 0
law 20544
subst 20532 12046 20517 20543 20545
intro 20546
gen 20547
mp 20520 20530 20548
gen 20549
mp 15 20515 20550
intro 20551
+ 1 147
= 20553 147
imp 6 20554
all 20555
ind 6
mp 795 20557 938
+ 1 9
= 20559 0
s 5
s 1185
= 20562 147
refl 20561
law 20564
subst 20563 5 0 413 20565
addS 1 0
law 20567
subst 20560 20561 147 20566 20568
intro 20569
gen 20570
mp 20556 20558 20571
mp 7 20552 20572
intro 20573
gen 932
mp 4 20574 20575"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((n0 + n2) = (n0 + n1)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 + n2)) + n3) = (n0 + n1)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (n0 + n1)) → False)) → False) → ((n0 + n2) = (n0 + n1))) → ((((∀ n3 : Nat, ((((n0 + n1) + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (n2 = n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((n0 = n1) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → ((((Nat.succ n2) + n4) = n1) → (n3 = (n0 + n4))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n1 + n3) = n2) → ((((Nat.succ n2) + n4) = (n0 + n1)) → ((((Nat.succ n3) + n5) = n0) → (n4 = n5)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) = n2) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (n1 = n0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → ((((Nat.succ n2) + n4) = n0) → ((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n1) → False)) → False) → (n5 = n2)) → ((((∀ n8 : Nat, (((n1 + n8) = n2) → False)) → False) → (n5 = (Nat.succ n2))) → False)) → False) → ((((Nat.succ n5) + n6) = (Nat.succ n0)) → ((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n3) → False)) → False) → (n7 = n4)) → ((((∀ n8 : Nat, (((n3 + n8) = n4) → False)) → False) → (n7 = (Nat.succ n4))) → False)) → False) → (n6 = n7)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((n0 + n2) = (n0 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ (n0 + n2)) + n3) = (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (n0 + n1))) → ((n0 + n2) = (n0 + n1))) ∧ ((∃ n3 : Nat, (((n0 + n1) + n3) = n0)) → (n2 = 0))) → (n2 = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → False) → (∃ n2 : Nat, ((n1 + n2) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((n0 = n1) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → ((((Nat.succ n2) + n4) = n1) → (n3 = (n0 + n4))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n1 + n3) = n2) → ((((Nat.succ n2) + n4) = (n0 + n1)) → ((((Nat.succ n3) + n5) = n0) → (n4 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) = n2) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + n1))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) → (n1 = n0))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → ((((Nat.succ n2) + n4) = n0) → ((((∃ n8 : Nat, (((Nat.succ n2) + n8) = n1)) → (n5 = n2)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n2)) → (n5 = (Nat.succ n2)))) → ((((Nat.succ n5) + n6) = (Nat.succ n0)) → ((((∃ n8 : Nat, (((Nat.succ n4) + n8) = n3)) → (n7 = n4)) ∧ ((∃ n8 : Nat, ((n3 + n8) = n4)) → (n7 = (Nat.succ n4)))) → (n6 = n7))))))))))))))) :=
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
