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
imp 171 6"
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
imp 232 83
all 248
imp 249 83
all 250
all 251
s 119
+ 253 0
= 254 184
imp 255 83
all 256
imp 257 83
imp 178 258
all 259
all 260
all 261
imp 178 83
imp 92 263
all 264
all 265
imp 166 162
all 267
all 268
+ 130 8
= 270 206
= 131 96
= 8 112
imp 272 273
imp 271 274
all 275
all 276
all 277
all 278
all 279
= 117 96
s 96
+ 282 8
+ 203 111
= 283 284
= 131 203
imp 286 88
imp 285 287
imp 281 288
all 289
all 290
all 291
all 292
all 293
all 294
= 131 206
imp 296 83
all 297
imp 298 83
= 10 96
imp 300 83
all 301
imp 302 83
imp 299 303
imp 102 304
all 305
all 306
all 307
all 308
= 10 130
imp 310 83
all 311
imp 312 83
imp 313 243
imp 92 314
all 315
all 316
imp 317 83
imp 309 318
imp 319 83
imp 320 83
imp 295 321
imp 322 83
imp 323 83
imp 280 324
imp 325 83
imp 326 83
imp 269 327
imp 328 83
imp 329 83
imp 266 330
imp 331 83
imp 332 83
imp 227 333
imp 334 83
imp 335 83
imp 247 336
imp 337 83
imp 338 83
imp 262 339
imp 340 83
imp 341 83
imp 252 342
imp 343 83
= 10 184
imp 345 83
all 346
imp 347 83
imp 303 348
all 349
all 350
all 351
hyp
= 234 8
imp 354 83
all 355
imp 356 83
imp 357 83
+ 206 0
= 359 8
imp 360 83
all 361
imp 362 83
imp 363 83
= 10 206
imp 365 83
all 366
imp 367 83
imp 364 368
spec 180 21 353
spec 369 0 370
= 254 119
imp 372 83
all 373
imp 374 83
spec 143 28 353
+ 9 184
+ 377 0
= 378 119
imp 379 83
all 380
imp 381 83
= 254 377
imp 383 83
all 384
imp 385 83
s 117
+ 387 0
+ 130 206
= 388 389
imp 390 83
all 391
imp 392 83
+ 389 0
= 394 8
imp 395 83
all 396
imp 397 83
= 388 8
imp 399 83
all 400
imp 401 83
imp 398 402
imp 393 403
+ 203 96
s 405
+ 406 0
= 407 20
imp 408 83
all 409
imp 410 83
= 407 8
imp 412 83
all 413
imp 414 83
imp 92 415
imp 411 416
all 417
+ 147 21
s 28
spec 109 420 353
spec 418 419 421
spec 404 28 422
+ 420 8
= 424 419
spec 384 8 353
+ 253 20
= 427 0
* 54 8
* 54 20
+ 430 54
+ 429 431
+ 55 432
= 0 377
= 377 0
* 1 8
+ 195 54
+ 436 437
+ 55 438
+ 430 1
+ 429 440
+ 51 441
+ 439 442
+ 438 441
= 444 432
+ 54 1
= 446 54
* 1 96
+ 448 54
+ 195 449
* 54 96
+ 451 1
+ 430 452
+ 450 453
+ 451 54
+ 430 455
= 454 456
+ 55 450
+ 51 453
+ 458 459
+ 55 456
= 460 461
imp 457 462
imp 447 463
* 1 111
+ 465 54
+ 448 466
* 54 111
+ 468 1
+ 451 469
+ 467 470
= 471 8
+ 55 467
+ 51 470
+ 473 474
+ 55 8
= 475 476
imp 472 477
imp 447 478
all 479
= 446 20
* 1 203
+ 482 54
+ 465 483
* 54 203
+ 485 1
+ 468 486
+ 484 487
= 488 8
+ 55 484
+ 51 487
+ 490 491
= 492 213
imp 489 493
imp 481 494
all 495
all 496
* 1 202
+ 498 54
+ 482 499
+ 500 96
= 501 8
+ 55 500
+ 51 96
+ 503 504
= 505 213
imp 502 506
imp 481 507
all 508
all 509
all 510
+ 55 111
+ 512 504
= 513 213
imp 207 514
imp 481 515
all 516
all 517
all 518
all 519
+ 54 203
= 521 20
+ 512 211
= 523 213
imp 207 524
imp 522 525
all 526
all 527
all 528
all 529
all 530
spec 222 54 353
spec 531 1 532
spec 520 438 533
spec 511 441 534
spec 497 54 535
spec 480 432 536
spec 464 0 537
spec 3 54 353
mp 447 538 539
+ 437 440
= 541 431
+ 1 54
= 543 54
+ 449 452
= 545 455
+ 51 449
+ 55 452
+ 547 548
+ 55 455
= 549 550
imp 546 551
imp 544 552
+ 466 469
= 554 8
+ 51 466
+ 55 469
+ 556 557
= 558 476
imp 555 559
imp 544 560
all 561
= 543 20
+ 483 486
= 564 8
+ 51 483
+ 55 486
+ 566 567
= 568 213
imp 565 569
imp 563 570
all 571
all 572
+ 499 96
= 574 8
+ 51 499
+ 55 96
+ 576 577
= 578 213
imp 575 579
imp 563 580
all 581
all 582
all 583
+ 51 111
+ 585 577
= 586 213
imp 207 587
imp 563 588
all 589
all 590
all 591
all 592
+ 1 203
= 594 20
+ 585 211
= 596 213
imp 207 597
imp 595 598
all 599
all 600
all 601
all 602
all 603
spec 222 1 353
spec 604 54 605
spec 593 437 606
spec 584 440 607
spec 573 54 608
spec 562 431 609
spec 553 8 610
spec 6 54 353
mp 544 611 612
+ 51 54
+ 55 1
+ 614 615
+ 55 54
= 616 617
imp 447 618
imp 544 619
= 446 8
= 616 476
imp 621 622
imp 544 623
all 624
= 616 213
imp 621 626
imp 563 627
all 628
all 629
+ 54 96
= 631 8
+ 614 577
= 633 213
imp 632 634
imp 563 635
all 636
all 637
all 638
spec 593 54 606
spec 639 1 640
spec 630 54 641
spec 625 54 642
spec 620 20 643
mp 544 644 612
mp 447 645 539
mp 542 613 646
mp 445 540 647
= 21 442
= 147 439
+ 429 450
= 9 651
= 184 0
+ 651 0
= 377 654
imp 653 655
imp 652 656
= 130 8
= 206 0
= 389 11
imp 659 660
imp 658 661
all 662
= 282 8
+ 282 20
= 665 11
imp 183 666
imp 664 667
all 668
all 669
spec 190 147 353
spec 670 21 671
spec 663 439 672
spec 657 442 673
= 9 0
+ 54 8
= 676 0
+ 51 438
+ 195 1
+ 436 679
+ 55 680
+ 678 681
+ 438 680
= 683 438
+ 448 1
+ 195 685
+ 450 686
= 687 450
+ 51 450
+ 55 686
+ 689 690
= 691 458
imp 688 692
imp 544 693
+ 465 1
+ 448 695
+ 467 696
= 697 8
+ 51 467
+ 55 696
+ 699 700
= 701 476
imp 698 702
imp 544 703
all 704
+ 482 1
+ 465 706
+ 484 707
= 708 8
+ 51 484
+ 55 707
+ 710 711
= 712 213
imp 709 713
imp 563 714
all 715
all 716
+ 51 500
+ 718 577
= 719 213
imp 502 720
imp 563 721
all 722
all 723
all 724
spec 593 438 606
spec 725 680 726
spec 717 54 727
spec 705 438 728
spec 694 0 729
mp 544 730 612
+ 437 679
= 732 437
+ 1 1
= 734 1
+ 449 685
= 736 449
+ 51 685
+ 547 738
= 739 547
imp 737 740
imp 735 741
+ 466 695
= 743 8
+ 51 695
+ 556 745
+ 51 8
= 746 747
imp 744 748
imp 735 749
all 750
= 734 20
+ 483 706
= 753 8
+ 51 706
+ 566 755
= 756 213
imp 754 757
imp 752 758
all 759
all 760
+ 576 504
= 762 213
imp 575 763
imp 752 764
all 765
all 766
all 767
+ 585 504
= 769 213
imp 207 770
imp 752 771
all 772
all 773
all 774
all 775
spec 604 1 605
spec 776 437 777
spec 768 679 778
spec 761 1 779
spec 751 437 780
spec 742 8 781
spec 3 1 353
mp 735 782 783
+ 51 1
+ 614 785
= 786 614
imp 447 787
imp 735 788
= 786 747
imp 621 790
imp 735 791
all 792
= 786 213
imp 621 794
imp 752 795
all 796
all 797
+ 614 504
= 799 213
imp 632 800
imp 752 801
all 802
all 803
all 804
spec 776 54 777
spec 805 1 806
spec 798 1 807
spec 793 54 808
spec 789 20 809
mp 735 810 783
mp 447 811 539
mp 733 784 812
mp 684 731 813
= 0 681
= 54 678
+ 436 450
= 54 817
+ 817 0
= 676 819
imp 88 820
imp 818 821
= 54 8
+ 54 20
= 824 11
imp 183 825
imp 823 826
all 827
all 828
spec 190 54 353
spec 829 0 830
spec 828 678 831
spec 822 681 832
= 54 438
= 54 0
+ 436 0
= 54 836
imp 835 837
spec 200 0 353
spec 199 54 839
spec 838 438 840
= 54 437
= 54 196
imp 835 843
+ 448 0
= 8 845
imp 88 846
all 847
spec 200 8 353
spec 848 54 849
spec 844 437 850
= 54 54
= 54 845
imp 835 853
+ 465 0
= 8 855
imp 88 856
all 857
spec 200 20 353
spec 858 54 859
spec 854 54 860
refl 54
law 862
mp 852 861 863
mp 842 851 864
mp 834 841 865
mp 816 833 866
+ 429 686
= 0 868
= 868 0
add0 0
law 871
+ 0 680
+ 8 686
= 874 11
= 686 0
add0 1
law 877
+ 1 679
+ 1 685
= 880 5
= 685 0
= 685 2
spec 52 20 353
refl 679
law 885
subst 883 195 1 884 886
subst 882 734 1 878 887
refl 879
law 889
subst 881 679 1 888 890
+ 0 685
= 686 892
spec 52 8 353
refl 680
law 895
subst 893 436 1 894 896
subst 876 879 734 891 897
subst 876 734 1 878 898
refl 873
law 900
subst 875 680 1 899 901
+ 0 686
= 868 903
spec 56 0 353
refl 681
law 906
subst 904 55 0 905 907
subst 870 873 2 902 908
subst 870 2 0 872 909
subst 869 681 0 910 907
mp 815 867 911
subst 677 682 439 814 912
spec 193 0 353
subst 675 192 439 913 914
mp 650 674 915
+ 436 440
+ 51 917
+ 429 679
+ 51 919
+ 918 920
+ 917 919
= 922 441
+ 195 452
+ 430 685
+ 924 925
= 926 453
+ 51 924
+ 51 925
+ 928 929
= 930 459
imp 927 931
imp 735 932
+ 448 469
+ 451 695
+ 934 935
= 936 8
+ 51 934
+ 51 935
+ 938 939
= 940 747
imp 937 941
imp 735 942
all 943
+ 465 486
+ 468 706
+ 945 946
= 947 8
+ 51 945
+ 51 946
+ 949 950
= 951 213
imp 948 952
imp 752 953
all 954
all 955
* 54 202
+ 957 1
+ 482 958
+ 959 96
= 960 8
+ 51 959
+ 962 504
= 963 213
imp 961 964
imp 752 965
all 966
all 967
all 968
spec 776 917 777
spec 969 919 970
spec 956 1 971
spec 944 441 972
spec 933 0 973
mp 735 974 783
+ 440 679
= 976 440
+ 452 685
= 978 452
+ 51 452
+ 55 685
+ 980 981
= 982 548
imp 979 983
imp 544 984
+ 469 695
= 986 8
+ 51 469
+ 55 695
+ 988 989
= 990 476
imp 987 991
imp 544 992
all 993
+ 486 706
= 995 8
+ 51 486
+ 55 706
+ 997 998
= 999 213
imp 996 1000
imp 563 1001
all 1002
all 1003
+ 958 96
= 1005 8
+ 51 958
+ 1007 577
= 1008 213
imp 1006 1009
imp 563 1010
all 1011
all 1012
all 1013
spec 593 440 606
spec 1014 679 1015
spec 1004 54 1016
spec 994 440 1017
spec 985 8 1018
mp 544 1019 612
+ 615 785
= 1021 615
imp 735 1022
imp 447 1023
= 734 8
= 1021 476
imp 1025 1026
imp 447 1027
all 1028
= 1021 213
imp 1025 1030
imp 481 1031
all 1032
all 1033
+ 1 96
= 1035 8
+ 615 504
= 1037 213
imp 1036 1038
imp 481 1039
all 1040
all 1041
all 1042
spec 520 1 533
spec 1043 1 1044
spec 1034 54 1045
spec 1029 1 1046
spec 1024 20 1047
mp 447 1048 539
mp 735 1049 783
mp 977 1020 1050
mp 923 975 1051
= 8 920
= 20 918
+ 436 924
= 96 1055
+ 1055 0
= 184 1057
imp 183 1058
imp 1056 1059
= 111 8
= 96 0
= 206 11
imp 1062 1063
imp 1061 1064
all 1065
= 203 8
+ 203 20
= 1068 11
imp 183 1069
imp 1067 1070
all 1071
all 1072
spec 190 20 353
spec 1073 8 1074
spec 1066 918 1075
spec 1060 920 1076
= 0 1055
= 1055 0
+ 1 20
spec 6 20 353
+ 1 917
+ 1 924
= 1083 5
= 924 0
+ 1 440
+ 1 452
= 1087 5
= 452 0
+ 20 1
add0 20
law 1091
= 452 2
spec 56 20 353
refl 440
law 1095
subst 1093 430 20 1094 1096
subst 1089 1090 20 1092 1097
refl 1086
law 1099
subst 1088 440 20 1098 1100
+ 0 452
= 924 1102
refl 917
law 1104
subst 1103 436 1 894 1105
subst 1085 1086 1080 1101 1106
subst 1085 1080 20 1081 1107
refl 1082
law 1109
subst 1084 917 20 1108 1110
+ 0 924
= 1055 1112
spec 52 0 353
refl 918
law 1115
subst 1113 51 1 1114 1116
subst 1079 1082 1080 1111 1117
subst 1079 1080 20 1081 1118
subst 1078 918 20 1119 1116
mp 1054 1077 1120
+ 436 925
= 0 1122
= 1122 0
+ 1 8
spec 6 8 353
+ 1 919
+ 1 925
= 1128 5
= 925 0
+ 8 1
add0 8
law 1132
+ 8 679
+ 20 685
= 1135 28
refl 1134
law 1137
subst 1136 679 1 888 1138
= 925 892
spec 56 8 353
refl 919
law 1142
subst 1140 429 8 1141 1143
subst 1130 1134 1131 1139 1144
subst 1130 1131 8 1133 1145
refl 1127
law 1147
subst 1129 919 8 1146 1148
+ 0 925
= 1122 1150
refl 920
law 1152
subst 1151 51 1 1114 1153
subst 1124 1127 1125 1149 1154
subst 1124 1125 8 1126 1155
subst 1123 920 8 1156 1153
mp 1053 1121 1157
subst 653 921 442 1052 1158
mp 649 916 1159
subst 435 443 433 648 1160
refl 419
law 1162
subst 434 419 433 1161 1163
+ 436 431
+ 55 1165
+ 1166 920
+ 1165 919
= 1168 432
+ 195 455
+ 1170 925
= 1171 456
+ 55 1170
+ 1173 929
= 1174 461
imp 1172 1175
imp 447 1176
+ 468 54
+ 448 1178
+ 1179 935
= 1180 8
+ 55 1179
+ 1182 939
= 1183 476
imp 1181 1184
imp 447 1185
all 1186
+ 485 54
+ 465 1188
+ 1189 946
= 1190 8
+ 55 1189
+ 1192 950
= 1193 213
imp 1191 1194
imp 481 1195
all 1196
all 1197
+ 957 54
+ 482 1199
+ 1200 96
= 1201 8
+ 55 1200
+ 1203 504
= 1204 213
imp 1202 1205
imp 481 1206
all 1207
all 1208
all 1209
spec 520 1165 533
spec 1210 919 1211
spec 1198 54 1212
spec 1187 432 1213
spec 1177 0 1214
mp 447 1215 539
+ 431 679
= 1217 431
+ 455 685
= 1219 455
+ 51 455
+ 1221 981
= 1222 550
imp 1220 1223
imp 544 1224
+ 1178 695
= 1226 8
+ 51 1178
+ 1228 989
= 1229 476
imp 1227 1230
imp 544 1231
all 1232
+ 1188 706
= 1234 8
+ 51 1188
+ 1236 998
= 1237 213
imp 1235 1238
imp 563 1239
all 1240
all 1241
+ 1199 96
= 1243 8
+ 51 1199
+ 1245 577
= 1246 213
imp 1244 1247
imp 563 1248
all 1249
all 1250
all 1251
spec 593 431 606
spec 1252 679 1253
spec 1242 54 1254
spec 1233 431 1255
spec 1225 8 1256
mp 544 1257 612
+ 617 785
= 1259 617
imp 447 1260
imp 447 1261
= 1259 476
imp 621 1263
imp 447 1264
all 1265
= 1259 213
imp 621 1267
imp 481 1268
all 1269
all 1270
+ 617 504
= 1272 213
imp 632 1273
imp 481 1274
all 1275
all 1276
all 1277
spec 520 54 533
spec 1278 1 1279
spec 1271 54 1280
spec 1266 54 1281
spec 1262 20 1282
mp 447 1283 539
mp 447 1284 539
mp 1218 1258 1285
mp 1169 1216 1286
= 420 1166
+ 429 1170
= 253 1289
+ 1289 0
= 427 1291
imp 183 1292
imp 1290 1293
= 387 8
+ 387 96
= 1296 11
imp 1062 1297
imp 1295 1298
all 1299
= 406 8
+ 406 20
= 1302 11
imp 183 1303
imp 1301 1304
all 1305
all 1306
spec 190 420 353
spec 1307 8 1308
spec 1300 1166 1309
spec 1294 920 1310
= 253 0
+ 54 28
+ 54 119
= 1314 0
+ 55 917
+ 678 1316
+ 438 917
= 1318 1165
+ 450 924
= 1320 1170
+ 55 924
+ 689 1322
= 1323 1173
imp 1321 1324
imp 544 1325
+ 467 934
= 1327 8
+ 55 934
+ 699 1329
= 1330 476
imp 1328 1331
imp 544 1332
all 1333
+ 484 945
= 1335 8
+ 55 945
+ 710 1337
= 1338 213
imp 1336 1339
imp 563 1340
all 1341
all 1342
spec 725 917 726
spec 1343 54 1344
spec 1334 1165 1345
spec 1326 0 1346
mp 544 1347 612
+ 547 980
= 1349 1221
imp 546 1350
imp 735 1351
+ 556 988
= 1353 747
imp 555 1354
imp 735 1355
all 1356
+ 566 997
= 1358 213
imp 565 1359
imp 752 1360
all 1361
all 1362
spec 768 440 778
spec 1363 1 1364
spec 1357 431 1365
spec 1352 8 1366
mp 735 1367 783
mp 542 1368 646
mp 1319 1348 1369
= 28 1316
= 119 0
= 1314 819
imp 1372 1373
imp 818 1374
= 117 0
+ 54 117
= 1377 11
imp 1376 1378
imp 823 1379
all 1380
spec 829 28 830
spec 1381 678 1382
spec 1375 1316 1383
mp 816 1384 866
+ 918 681
+ 917 680
= 1387 917
+ 924 686
= 1389 924
+ 928 690
= 1391 1322
imp 1390 1392
imp 544 1393
+ 934 696
= 1395 8
+ 938 700
= 1397 476
imp 1396 1398
imp 544 1399
all 1400
+ 945 707
= 1402 8
+ 949 711
= 1404 213
imp 1403 1405
imp 563 1406
all 1407
all 1408
+ 962 577
= 1410 213
imp 961 1411
imp 563 1412
all 1413
all 1414
all 1415
spec 593 917 606
spec 1416 680 1417
spec 1409 54 1418
spec 1401 917 1419
spec 1394 0 1420
mp 544 1421 612
+ 980 738
= 1423 980
imp 979 1424
imp 735 1425
+ 988 745
= 1427 747
imp 987 1428
imp 735 1429
all 1430
+ 997 755
= 1432 213
imp 996 1433
imp 752 1434
all 1435
all 1436
+ 1007 504
= 1438 213
imp 1006 1439
imp 752 1440
all 1441
all 1442
all 1443
spec 776 440 777
spec 1444 679 1445
spec 1437 1 1446
spec 1431 440 1447
spec 1426 8 1448
mp 735 1449 783
mp 977 1450 1050
mp 1388 1422 1451
= 119 1057
imp 88 1453
imp 1056 1454
= 117 11
imp 183 1456
imp 1061 1457
all 1458
spec 1073 0 1074
spec 1459 918 1460
spec 1455 681 1461
mp 1054 1462 1120
mp 815 1463 911
subst 1372 1386 1316 1452 1464
mp 1371 1385 1465
subst 1315 1317 1166 1370 1466
spec 193 28 353
subst 1312 1313 1166 1467 1468
mp 1288 1311 1469
mp 1053 1470 1157
subst 428 1167 433 1287 1471
subst 428 433 419 1164 1472
mp 425 426 1473
intro 1474
mp 386 423 1475
= 131 111
imp 1477 83
all 1478
imp 1479 83
+ 111 8
= 394 1481
imp 1482 83
all 1483
imp 1484 83
imp 363 1485
imp 1480 1486
+ 282 0
= 1488 203
imp 1489 83
all 1490
imp 1491 83
+ 665 0
+ 203 8
= 1493 1494
imp 1495 83
all 1496
imp 1497 83
imp 92 1498
imp 1492 1499
all 1500
s 111
+ 1502 0
= 1503 96
imp 1504 83
all 1505
imp 1506 83
+ 1502 20
+ 1508 0
= 1509 119
imp 1510 83
all 1511
imp 1512 83
imp 92 1513
imp 1507 1514
all 1515
all 1516
spec 128 147 353
spec 1517 20 1518
spec 1501 21 1519
spec 1487 0 1520
mp 303 1521 353
mp 357 1522 353
mp 382 1476 1523
mp 375 376 1524
intro 1525
mp 358 371 1526
intro 1527
gen 1528
gen 1529
gen 1530
mp 352 353 1531
s 21
+ 1533 0
= 1534 20
imp 1535 83
all 1536
imp 1537 83
imp 1538 83
s 184
+ 1540 0
= 1541 8
imp 1542 83
all 1543
imp 1544 83
imp 1545 83
= 11 184
imp 1547 83
all 1548
imp 1549 83
imp 1546 1550
spec 226 11 353
spec 1551 8 1552
= 131 20
imp 1554 83
all 1555
imp 1556 83
spec 143 8 353
= 131 1533
imp 1559 83
all 1560
imp 1561 83
= 1488 1540
imp 1563 83
all 1564
imp 1565 83
= 1488 8
imp 1567 83
all 1568
imp 1569 83
imp 1545 1570
imp 1566 1571
= 1503 20
imp 1573 83
all 1574
imp 1575 83
= 1503 8
imp 1577 83
all 1578
imp 1579 83
imp 92 1580
imp 1576 1581
all 1582
spec 109 9 353
spec 1583 12 1584
spec 1572 8 1585
spec 1560 0 353
= 270 0
+ 429 54
+ 55 1589
= 0 1533
= 1533 0
+ 54 11
+ 54 21
= 1594 0
+ 436 54
+ 51 1596
+ 429 1
+ 55 1598
+ 1597 1599
+ 1596 1598
= 1601 1589
+ 51 437
+ 55 440
+ 1603 1604
+ 55 431
= 1605 1606
imp 542 1607
imp 544 1608
= 545 8
= 549 476
imp 1610 1611
imp 544 1612
all 1613
= 558 213
imp 555 1615
imp 563 1616
all 1617
all 1618
+ 483 96
= 1620 8
+ 566 577
= 1622 213
imp 1621 1623
imp 563 1624
all 1625
all 1626
all 1627
spec 593 1596 606
spec 1628 1598 1629
spec 1619 54 1630
spec 1614 1589 1631
spec 1609 0 1632
mp 544 1633 612
spec 620 8 643
mp 544 1635 612
mp 447 1636 539
mp 1602 1634 1637
= 11 1599
= 54 1597
= 21 0
+ 438 0
= 1594 1642
imp 1641 1643
imp 834 1644
+ 54 184
= 1646 11
imp 653 1647
imp 823 1648
all 1649
spec 829 11 830
spec 1650 1597 1651
spec 1645 1599 1652
= 54 1596
spec 838 1596 840
spec 844 54 850
mp 852 1656 863
mp 1654 1655 1657
mp 1640 1653 1658
+ 51 1598
+ 436 1
+ 55 1661
+ 1660 1662
+ 1598 1661
= 1664 1598
+ 51 440
+ 55 679
+ 1666 1667
= 1668 1604
imp 977 1669
imp 544 1670
= 978 8
= 982 476
imp 1672 1673
imp 544 1674
all 1675
= 990 213
imp 987 1677
imp 563 1678
all 1679
all 1680
+ 486 96
= 1682 8
+ 997 577
= 1684 213
imp 1683 1685
imp 563 1686
all 1687
all 1688
all 1689
spec 593 1598 606
spec 1690 1661 1691
spec 1681 54 1692
spec 1676 1598 1693
spec 1671 0 1694
mp 544 1695 612
spec 1024 8 1047
mp 447 1697 539
mp 735 1698 783
mp 1665 1696 1699
= 0 1662
= 8 1660
= 20 917
+ 917 0
= 21 1704
imp 88 1705
imp 1703 1706
all 1459
spec 190 8 353
spec 1708 0 1709
spec 188 1660 1710
spec 1707 1662 1711
= 0 917
= 917 0
+ 1 1598
= 1086 5
= 440 0
= 440 2
refl 1598
law 1719
subst 1718 429 8 1141 1720
subst 1717 1131 8 1133 1721
refl 1715
law 1723
subst 1716 1598 8 1722 1724
+ 0 440
= 917 1726
refl 1660
law 1728
subst 1727 51 1 1114 1729
subst 1714 1715 1125 1725 1730
subst 1714 1125 8 1126 1731
subst 1713 1660 8 1732 1729
mp 1702 1712 1733
= 0 919
= 919 0
+ 0 1661
= 1134 11
= 679 0
= 679 2
refl 1661
law 1741
subst 1740 436 1 894 1742
subst 1739 734 1 878 1743
refl 1737
law 1745
subst 1738 1661 1 1744 1746
+ 0 679
= 919 1748
refl 1662
law 1750
subst 1749 55 0 905 1751
subst 1736 1737 2 1747 1752
subst 1736 2 0 872 1753
subst 1735 1662 0 1754 1751
mp 1701 1734 1755
subst 1641 1663 1599 1700 1756
mp 1639 1659 1757
subst 1595 1600 1590 1638 1758
spec 193 11 353
subst 1592 1593 1590 1759 1760
refl 12
law 1762
subst 1591 12 1590 1761 1763
+ 51 1589
+ 1765 1662
+ 1589 1661
= 1767 1589
+ 51 431
+ 1769 1667
= 1770 1606
imp 1218 1771
imp 544 1772
= 1219 8
= 1222 476
imp 1774 1775
imp 544 1776
all 1777
= 1229 213
imp 1227 1779
imp 563 1780
all 1781
all 1782
+ 1188 96
= 1784 8
+ 1236 577
= 1786 213
imp 1785 1787
imp 563 1788
all 1789
all 1790
all 1791
spec 593 1589 606
spec 1792 1661 1793
spec 1783 54 1794
spec 1778 1589 1795
spec 1773 0 1796
mp 544 1797 612
spec 1262 8 1282
mp 447 1799 539
mp 447 1800 539
mp 1768 1798 1801
= 9 1765
= 130 1165
+ 1165 0
= 270 1805
imp 88 1806
imp 1804 1807
= 1502 8
= 1508 11
imp 183 1810
imp 1809 1811
all 1812
all 1813
spec 190 9 353
spec 1814 0 1815
spec 669 1765 1816
spec 1808 1662 1817
= 130 0
= 824 0
+ 1597 1660
+ 1603 1666
= 1822 1769
imp 542 1823
imp 735 1824
= 1349 747
imp 1610 1826
imp 735 1827
all 1828
= 1353 213
imp 555 1830
imp 752 1831
all 1832
all 1833
+ 566 504
= 1835 213
imp 1621 1836
imp 752 1837
all 1838
all 1839
all 1840
spec 776 1596 777
spec 1841 1598 1842
spec 1834 1 1843
spec 1829 1589 1844
spec 1825 0 1845
mp 735 1846 783
mp 1602 1847 1637
= 824 1642
imp 183 1849
imp 834 1850
= 631 11
imp 1062 1852
imp 823 1853
all 1854
spec 829 8 830
spec 1855 1597 1856
spec 1851 1660 1857
mp 1640 1858 1658
mp 1702 1859 1733
subst 1820 1821 1765 1848 1860
spec 193 8 353
subst 1819 676 1765 1861 1862
mp 1803 1818 1863
mp 1701 1864 1755
subst 1588 1766 1590 1802 1865
subst 1588 1590 12 1764 1866
mp 13 1587 1867
intro 1868
mp 1562 1586 1869
mp 1538 1870 353
mp 1557 1558 1871
intro 1872
mp 1539 1553 1873
gen 1874
gen 1875
mp 252 353 1876
= 234 119
imp 1878 83
all 1879
imp 1880 83
imp 1881 83
spec 369 28 370
+ 20 119
s 1884
+ 1885 0
= 1886 1884
imp 1887 83
all 1888
imp 1889 83
spec 143 34 353
= 378 1884
imp 1892 83
all 1893
imp 1894 83
= 1886 377
imp 1896 83
all 1897
imp 1898 83
+ 96 117
s 1900
+ 1901 0
= 1902 389
imp 1903 83
all 1904
imp 1905 83
= 1902 8
imp 1907 83
all 1908
imp 1909 83
imp 398 1910
imp 1906 1911
+ 111 405
s 1913
+ 1914 0
= 1915 20
imp 1916 83
all 1917
imp 1918 83
= 1915 8
imp 1920 83
all 1921
imp 1922 83
imp 92 1923
imp 1919 1924
all 1925
s 34
spec 109 1927 353
spec 1926 419 1928
spec 1912 34 1929
+ 1927 1
= 1931 419
spec 1897 1 353
+ 1885 1
= 1934 0
+ 51 680
+ 433 1936
+ 432 680
= 1938 432
+ 456 686
= 1940 456
+ 51 686
+ 461 1942
= 1943 461
imp 1941 1944
imp 447 1945
+ 451 1178
+ 1947 696
= 1948 8
+ 55 1947
+ 51 696
+ 1950 1951
= 1952 476
imp 1949 1953
imp 447 1954
all 1955
+ 468 1188
+ 1957 707
= 1958 8
+ 55 1957
+ 51 707
+ 1960 1961
= 1962 213
imp 1959 1963
imp 481 1964
all 1965
all 1966
+ 485 1199
+ 1968 96
= 1969 8
+ 55 1968
+ 1971 504
= 1972 213
imp 1970 1973
imp 481 1974
all 1975
all 1976
all 1977
spec 520 432 533
spec 1978 680 1979
spec 1967 54 1980
spec 1956 432 1981
spec 1946 0 1982
mp 447 1983 539
+ 550 738
= 1985 550
imp 1220 1986
imp 447 1987
+ 55 1178
+ 1989 745
= 1990 476
imp 1227 1991
imp 447 1992
all 1993
+ 55 1188
+ 1995 755
= 1996 213
imp 1235 1997
imp 481 1998
all 1999
all 2000
+ 55 1199
+ 2002 504
= 2003 213
imp 1244 2004
imp 481 2005
all 2006
all 2007
all 2008
spec 520 431 533
spec 2009 679 2010
spec 2001 54 2011
spec 1994 431 2012
spec 1988 8 2013
mp 447 2014 539
mp 1218 2015 1285
mp 1939 1984 2016
= 1 1936
= 1927 433
+ 429 456
= 1885 2020
= 1 0
+ 2020 0
= 1934 2023
imp 2022 2024
imp 2021 2025
= 1901 8
+ 1901 1
= 2028 11
imp 2022 2029
imp 2027 2030
all 2031
= 1914 8
+ 1914 20
= 2034 11
imp 183 2035
imp 2033 2036
all 2037
all 2038
spec 190 1927 353
spec 2039 1 2040
spec 2032 433 2041
spec 2026 1936 2042
= 1885 0
+ 54 34
+ 54 1884
= 2046 0
+ 55 441
+ 678 2048
+ 55 453
+ 689 2050
= 2051 461
imp 457 2052
imp 544 2053
+ 55 470
+ 699 2055
= 2056 476
imp 472 2057
imp 544 2058
all 2059
+ 55 487
+ 710 2061
= 2062 213
imp 489 2063
imp 563 2064
all 2065
all 2066
spec 725 441 726
spec 2067 54 2068
spec 2060 432 2069
spec 2054 0 2070
mp 544 2071 612
mp 445 2072 647
= 34 2048
= 1884 0
= 2046 819
imp 2075 2076
imp 818 2077
= 1900 0
+ 54 1900
= 2080 11
imp 2079 2081
imp 823 2082
all 2083
spec 829 34 830
spec 2084 678 2085
spec 2078 2048 2086
mp 816 2087 866
+ 920 1316
+ 919 917
= 2090 441
+ 925 924
= 2092 453
+ 929 1322
= 2094 2050
imp 2093 2095
imp 544 2096
+ 935 934
= 2098 8
+ 939 1329
= 2100 476
imp 2099 2101
imp 544 2102
all 2103
+ 946 945
= 2105 8
+ 950 1337
= 2107 213
imp 2106 2108
imp 563 2109
all 2110
all 2111
+ 498 1
+ 485 2113
+ 2114 96
= 2115 8
+ 51 2114
+ 2117 577
= 2118 213
imp 2116 2119
imp 563 2120
all 2121
all 2122
all 2123
spec 593 919 606
spec 2124 917 2125
spec 2112 54 2126
spec 2104 441 2127
spec 2097 0 2128
mp 544 2129 612
+ 679 440
= 2131 440
+ 685 452
= 2133 452
+ 981 980
= 2135 548
imp 2134 2136
imp 447 2137
+ 695 469
= 2139 8
+ 989 988
= 2141 476
imp 2140 2142
imp 447 2143
all 2144
+ 706 486
= 2146 8
+ 998 997
= 2148 213
imp 2147 2149
imp 481 2150
all 2151
all 2152
+ 2113 96
= 2154 8
+ 55 2113
+ 2156 504
= 2157 213
imp 2155 2158
imp 481 2159
all 2160
all 2161
all 2162
spec 520 679 533
spec 2163 440 2164
spec 2153 54 2165
spec 2145 440 2166
spec 2138 8 2167
mp 447 2168 539
+ 785 615
= 2170 615
imp 735 2171
imp 544 2172
= 2170 476
imp 1025 2174
imp 544 2175
all 2176
= 2170 213
imp 1025 2178
imp 563 2179
all 2180
all 2181
+ 785 577
= 2183 213
imp 1036 2184
imp 563 2185
all 2186
all 2187
all 2188
spec 593 1 606
spec 2189 1 2190
spec 2182 54 2191
spec 2177 1 2192
spec 2173 20 2193
mp 544 2194 612
mp 735 2195 783
mp 2132 2169 2196
mp 2091 2130 2197
= 20 1122
+ 1122 0
= 1884 2200
imp 1372 2201
imp 2199 2202
= 1900 11
imp 1376 2204
imp 182 2205
all 2206
spec 1708 28 1709
spec 2207 920 2208
spec 2203 1316 2209
mp 1053 2210 1157
mp 1371 2211 1465
subst 2075 2089 2048 2198 2212
mp 2074 2088 2213
subst 2047 2049 433 2073 2214
spec 193 34 353
subst 2044 2045 433 2215 2216
mp 2019 2043 2217
= 1 680
= 1 836
imp 2022 2220
spec 199 1 839
spec 2221 680 2222
= 1 679
= 1 196
imp 2022 2225
spec 848 1 849
spec 2226 679 2227
= 1 1
= 1 845
imp 2022 2230
spec 858 1 859
spec 2231 1 2232
refl 1
law 2234
mp 2229 2233 2235
mp 2224 2228 2236
mp 2219 2223 2237
mp 2018 2218 2238
subst 1935 1937 433 2017 2239
subst 1935 433 419 1164 2240
mp 1932 1933 2241
intro 2242
mp 1899 1930 2243
imp 272 83
all 2245
imp 2246 83
= 394 119
imp 2248 83
all 2249
imp 2250 83
imp 363 2251
imp 2247 2252
= 1488 111
imp 2254 83
all 2255
imp 2256 83
= 1493 1481
imp 2258 83
all 2259
imp 2260 83
imp 92 2261
imp 2257 2262
all 2263
spec 1517 8 1518
spec 2264 21 2265
spec 2253 28 2266
mp 178 2267 353
mp 1881 2268 353
mp 1895 2244 2269
mp 1890 1891 2270
intro 2271
mp 1882 1883 2272
intro 2273
gen 2274
gen 2275
gen 2276
mp 262 353 2277
mp 247 353 353
mp 227 353 353
+ 8 20
s 2281
+ 2282 0
= 2283 2281
imp 2284 83
all 2285
imp 2286 83
spec 143 16 353
+ 20 9
+ 2289 0
= 2290 2281
imp 2291 83
all 2292
imp 2293 83
= 2283 2289
imp 2295 83
all 2296
imp 2297 83
+ 20 96
s 2299
+ 2300 0
+ 96 130
= 2301 2302
imp 2303 83
all 2304
imp 2305 83
+ 2302 0
= 2307 8
imp 2308 83
all 2309
imp 2310 83
= 2301 8
imp 2312 83
all 2313
imp 2314 83
imp 2311 2315
imp 2306 2316
+ 96 111
s 2318
+ 2319 0
= 2320 20
imp 2321 83
all 2322
imp 2323 83
= 2320 8
imp 2325 83
all 2326
imp 2327 83
imp 92 2328
imp 2324 2329
all 2330
+ 8 147
s 16
spec 109 2333 353
spec 2331 2332 2334
spec 2317 16 2335
+ 2333 1
= 2337 2332
spec 2296 1 353
+ 2282 1
= 2340 0
= 0 2289
= 2289 0
+ 55 1596
+ 1660 2344
+ 1598 1596
= 2346 1589
+ 440 437
= 2348 431
+ 55 437
+ 1666 2350
= 2351 1606
imp 2349 2352
imp 544 2353
+ 452 449
= 2355 8
+ 55 449
+ 980 2357
= 2358 476
imp 2356 2359
imp 544 2360
all 2361
+ 469 466
= 2363 8
+ 55 466
+ 988 2365
= 2366 213
imp 2364 2367
imp 563 2368
all 2369
all 2370
spec 1690 1596 1691
spec 2371 54 2372
spec 2362 1589 2373
spec 2354 0 2374
mp 544 2375 612
+ 615 614
= 2377 617
imp 544 2378
imp 447 2379
= 543 8
= 2377 476
imp 2381 2382
imp 447 2383
all 2384
= 2377 213
imp 2381 2386
imp 481 2387
all 2388
all 2389
spec 1043 54 1044
spec 2390 54 2391
spec 2385 54 2392
spec 2380 8 2393
mp 447 2394 539
mp 544 2395 612
mp 2347 2376 2396
= 147 2344
= 2289 1704
imp 675 2399
imp 1703 2400
= 2302 11
imp 1819 2402
imp 182 2403
all 2404
spec 1708 147 1709
spec 2405 1660 2406
spec 2401 2344 2407
mp 1702 2408 1733
+ 1597 1662
+ 1596 1661
= 2411 1596
+ 1603 1667
= 2413 2350
imp 733 2414
imp 544 2415
= 736 8
+ 547 981
= 2418 476
imp 2417 2419
imp 544 2420
all 2421
+ 556 989
= 2423 213
imp 744 2424
imp 563 2425
all 2426
all 2427
spec 1628 1661 1629
spec 2428 54 2429
spec 2422 1596 2430
spec 2416 0 2431
mp 544 2432 612
spec 789 8 809
mp 735 2434 783
mp 447 2435 539
mp 2412 2433 2436
= 676 1642
imp 88 2438
imp 834 2439
spec 828 1597 831
spec 2440 1662 2441
mp 1640 2442 1658
mp 1701 2443 1755
subst 677 2410 2344 2437 2444
subst 675 192 2344 2445 914
mp 2398 2409 2446
subst 2343 2345 1590 2397 2447
refl 2332
law 2449
subst 2342 2332 1590 2448 2450
+ 51 1661
+ 1590 2452
+ 51 679
+ 1606 2454
= 2455 1606
imp 1218 2456
imp 447 2457
= 1985 476
imp 1774 2459
imp 447 2460
all 2461
= 1990 213
imp 1227 2463
imp 481 2464
all 2465
all 2466
+ 1995 504
= 2468 213
imp 1785 2469
imp 481 2470
all 2471
all 2472
all 2473
spec 520 1589 533
spec 2474 1661 2475
spec 2467 54 2476
spec 2462 1589 2477
spec 2458 0 2478
mp 447 2479 539
mp 1768 2480 1801
= 1 2452
= 2333 1590
= 2282 432
+ 432 0
= 2340 2485
imp 2022 2486
imp 2484 2487
= 2300 8
+ 2300 1
= 2490 11
imp 2022 2491
imp 2489 2492
all 2493
= 2319 8
+ 2319 20
= 2496 11
imp 183 2497
imp 2495 2498
all 2499
all 2500
spec 190 2333 353
spec 2501 1 2502
spec 2494 1590 2503
spec 2488 2452 2504
= 2282 0
+ 54 16
+ 54 2281
= 2508 0
= 16 1599
= 2281 0
= 2508 1642
imp 2511 2512
imp 834 2513
= 2299 0
+ 54 2299
= 2516 11
imp 2515 2517
imp 823 2518
all 2519
spec 829 16 830
spec 2520 1597 2521
spec 2514 1599 2522
mp 1640 2523 1658
+ 1662 1660
+ 1661 1598
= 2526 1598
+ 1667 1666
= 2528 1604
imp 2132 2529
imp 447 2530
= 2133 8
= 2135 476
imp 2532 2533
imp 447 2534
all 2535
= 2141 213
imp 2140 2537
imp 481 2538
all 2539
all 2540
+ 706 96
= 2542 8
+ 998 504
= 2544 213
imp 2543 2545
imp 481 2546
all 2547
all 2548
all 2549
spec 520 1661 533
spec 2550 1598 2551
spec 2541 54 2552
spec 2536 1598 2553
spec 2531 0 2554
mp 447 2555 539
spec 2173 8 2193
mp 544 2557 612
mp 735 2558 783
mp 2527 2556 2559
= 8 919
+ 919 0
= 2281 2562
imp 183 2563
imp 2561 2564
= 2299 11
imp 1062 2566
imp 40 2567
all 2568
spec 190 0 353
spec 189 8 2570
spec 2569 1662 2571
spec 2565 1660 2572
mp 1701 2573 1755
mp 1702 2574 1733
subst 2511 2525 1599 2560 2575
mp 2510 2524 2576
subst 2509 1600 1590 1638 2577
spec 193 16 353
subst 2506 2507 1590 2578 2579
mp 2483 2505 2580
= 1 1661
spec 2221 1661 2222
spec 2226 1 2227
mp 2229 2584 2235
mp 2582 2583 2585
mp 2482 2581 2586
subst 2341 2453 1590 2481 2587
subst 2341 1590 2332 2451 2588
mp 2338 2339 2589
intro 2590
mp 2298 2336 2591
= 2307 21
imp 2593 83
all 2594
imp 2595 83
imp 166 2596
imp 101 2597
+ 203 0
= 2599 96
imp 2600 83
all 2601
imp 2602 83
+ 1068 0
= 2604 119
imp 2605 83
all 2606
imp 2607 83
imp 92 2608
imp 2603 2609
all 2610
all 2611
spec 128 8 353
spec 2612 0 2613
spec 126 147 2614
spec 2598 8 2615
mp 92 2616 353
mp 178 2617 353
mp 2294 2592 2618
mp 2287 2288 2619
intro 2620
intro 2621
gen 2622
gen 2623
mp 266 353 2624
+ 270 0
= 2626 2281
imp 2627 83
all 2628
imp 2629 83
= 2283 270
imp 2631 83
all 2632
imp 2633 83
= 2301 665
imp 2635 83
all 2636
imp 2637 83
= 1493 8
imp 2639 83
all 2640
imp 2641 83
imp 2642 2315
imp 2638 2643
spec 2331 10 2334
spec 2644 16 2645
= 2337 10
spec 2632 1 353
= 0 270
refl 10
law 2650
subst 2649 10 1590 1866 2651
subst 2341 1590 10 2652 2588
mp 2647 2648 2653
intro 2654
mp 2634 2646 2655
= 1488 20
imp 2657 83
all 2658
imp 2659 83
= 1493 21
imp 2661 83
all 2662
imp 2663 83
imp 92 2664
imp 2660 2665
s 203
+ 2667 0
= 2668 96
imp 2669 83
all 2670
imp 2671 83
+ 2667 20
+ 2673 0
= 2674 119
imp 2675 83
all 2676
imp 2677 83
imp 92 2678
imp 2672 2679
all 2680
all 2681
spec 128 9 353
spec 2682 0 2683
spec 1516 0 2684
spec 2666 8 2685
mp 166 2686 353
spec 94 0 353
spec 93 8 2688
= 0 20
refl 8
law 2691
subst 2690 8 0 353 2692
mp 243 2689 2693
mp 158 2687 2694
mp 2630 2656 2695
mp 2287 2288 2696
intro 2697
intro 2698
gen 2699
gen 2700
mp 269 353 2701
+ 1494 0
= 2703 20
imp 2704 83
all 2705
imp 2706 83
= 28 1494
imp 2708 83
all 2709
imp 2710 83
= 11 96
imp 2712 83
all 2713
imp 2714 83
imp 2715 183
imp 105 2716
spec 173 8 353
spec 2717 112 2718
s 1494
+ 2720 0
= 2721 20
imp 2722 83
all 2723
imp 2724 83
imp 2725 83
+ 202 20
s 2727
+ 2728 0
= 2729 8
imp 2730 83
all 2731
imp 2732 83
imp 2733 83
= 11 2727
imp 2735 83
all 2736
imp 2737 83
imp 2734 2738
spec 226 112 353
spec 2739 8 2740
+ 284 283
+ 2742 20
s 2743
+ 2744 0
= 2745 2743
imp 2746 83
all 2747
imp 2748 83
+ 206 131
+ 2750 8
spec 143 2751 353
+ 665 111
+ 2753 2720
+ 2754 0
= 2755 2743
imp 2756 83
all 2757
imp 2758 83
= 2745 2754
imp 2760 83
all 2761
imp 2762 83
+ 204 1508
+ 2764 96
s 2765
+ 2766 0
+ 1502 96
+ 2768 203
+ 2769 2728
= 2767 2770
imp 2771 83
all 2772
imp 2773 83
+ 2770 0
= 2775 8
imp 2776 83
all 2777
imp 2778 83
= 2767 8
imp 2780 83
all 2781
imp 2782 83
imp 2779 2783
imp 2774 2784
v n7
+ 2786 202
+ 2667 96
+ 2787 2788
+ 2789 111
s 2790
+ 2791 0
= 2792 20
imp 2793 83
all 2794
imp 2795 83
= 2792 8
imp 2797 83
all 2798
imp 2799 83
imp 92 2800
imp 2796 2801
all 2802
+ 270 96
s 112
+ 2804 2805
s 2751
spec 109 2807 353
spec 2803 2806 2808
spec 2785 2751 2809
+ 2807 1
= 2811 2806
spec 2761 1 353
+ 2744 1
= 2814 0
s 54
+ 468 2816
+ 451 2817
+ 430 2818
+ 429 2819
+ 55 2820
= 0 2754
= 2754 0
+ 451 466
+ 430 2824
+ 429 2825
+ 51 2826
+ 195 1179
+ 436 2828
+ 55 2829
+ 2827 2830
+ 2826 2829
= 2832 2820
+ 468 483
+ 451 2834
+ 430 2835
+ 448 1189
+ 195 2837
+ 2836 2838
+ 485 2816
+ 468 2840
+ 451 2841
+ 430 2842
= 2839 2843
+ 51 2836
+ 55 2838
+ 2845 2846
+ 55 2843
= 2847 2848
imp 2844 2849
imp 544 2850
+ 485 499
+ 468 2852
+ 451 2853
+ 465 1200
+ 448 2855
+ 2854 2856
= 2857 8
+ 51 2854
+ 55 2856
+ 2859 2860
= 2861 476
imp 2858 2862
imp 544 2863
all 2864
* 1 2786
+ 2866 54
+ 957 2867
+ 485 2868
+ 468 2869
* 54 2786
+ 2871 54
+ 498 2872
+ 482 2873
+ 465 2874
+ 2870 2875
= 2876 8
+ 51 2870
+ 55 2875
+ 2878 2879
= 2880 213
imp 2877 2881
imp 563 2882
all 2883
all 2884
v n8
* 1 2886
+ 2887 54
+ 2871 2888
+ 957 2889
+ 485 2890
+ 2891 96
= 2892 8
+ 51 2891
+ 2894 577
= 2895 213
imp 2893 2896
imp 563 2897
all 2898
all 2899
all 2900
spec 593 2826 606
spec 2901 2829 2902
spec 2885 54 2903
spec 2865 2820 2904
spec 2851 0 2905
mp 544 2906 612
+ 2825 2828
= 2908 2819
+ 2835 2837
= 2910 2842
+ 55 2835
+ 51 2837
+ 2912 2913
+ 55 2842
= 2914 2915
imp 2911 2916
imp 447 2917
+ 2853 2855
= 2919 8
+ 55 2853
+ 51 2855
+ 2921 2922
= 2923 476
imp 2920 2924
imp 447 2925
all 2926
+ 2869 2874
= 2928 8
+ 55 2869
+ 51 2874
+ 2930 2931
= 2932 213
imp 2929 2933
imp 481 2934
all 2935
all 2936
+ 2890 96
= 2938 8
+ 55 2890
+ 2940 504
= 2941 213
imp 2939 2942
imp 481 2943
all 2944
all 2945
all 2946
spec 520 2825 533
spec 2947 2828 2948
spec 2937 54 2949
spec 2927 2819 2950
spec 2918 8 2951
mp 447 2952 539
+ 2824 1179
= 2954 2818
+ 2834 1189
= 2956 2841
+ 55 2834
+ 51 1189
+ 2958 2959
+ 55 2841
= 2960 2961
imp 2957 2962
imp 447 2963
+ 2852 1200
= 2965 8
+ 55 2852
+ 51 1200
+ 2967 2968
= 2969 476
imp 2966 2970
imp 447 2971
all 2972
+ 2868 2873
= 2974 8
+ 55 2868
+ 51 2873
+ 2976 2977
= 2978 213
imp 2975 2979
imp 481 2980
all 2981
all 2982
+ 2889 96
= 2984 8
+ 55 2889
+ 2986 504
= 2987 213
imp 2985 2988
imp 481 2989
all 2990
all 2991
all 2992
spec 520 2824 533
spec 2993 1179 2994
spec 2983 54 2995
spec 2973 2818 2996
spec 2964 20 2997
mp 447 2998 539
+ 466 1178
= 3000 2817
+ 483 1188
= 3002 2840
+ 55 483
+ 3004 1236
+ 55 2840
= 3005 3006
imp 3003 3007
imp 447 3008
+ 499 1199
= 3010 8
+ 55 499
+ 3012 1245
= 3013 476
imp 3011 3014
imp 447 3015
all 3016
+ 2867 2872
= 3018 8
+ 55 2867
+ 51 2872
+ 3020 3021
= 3022 213
imp 3019 3023
imp 481 3024
all 3025
all 3026
+ 2888 96
= 3028 8
+ 55 2888
+ 3030 504
= 3031 213
imp 3029 3032
imp 481 3033
all 3034
all 3035
all 3036
spec 520 466 533
spec 3037 1178 3038
spec 3027 54 3039
spec 3017 2817 3040
spec 3009 96 3041
mp 447 3042 539
+ 54 54
= 3044 2816
+ 614 617
+ 55 2816
= 3046 3047
imp 3045 3048
imp 544 3049
= 3044 8
= 3046 476
imp 3051 3052
imp 544 3053
all 3054
= 3046 213
imp 3051 3056
imp 563 3057
all 3058
all 3059
spec 639 54 640
spec 3060 54 3061
spec 3055 2816 3062
spec 3050 111 3063
mp 544 3064 612
= 3044 0
s 446
= 3067 147
refl 3067
law 3069
subst 3068 446 54 539 3070
addS 54 1
law 3072
subst 3066 3067 2816 3071 3073
mp 3045 3065 3074
mp 3001 3043 3075
mp 2955 2999 3076
mp 2909 2953 3077
mp 2833 2907 3078
= 2805 2830
= 2804 2827
+ 436 2836
= 2753 3082
= 2720 0
+ 3082 0
= 2754 3085
imp 3084 3086
imp 3083 3087
= 2769 8
= 2728 0
= 2770 11
imp 3090 3091
imp 3089 3092
all 3093
+ 2667 111
+ 3095 202
= 3096 8
+ 3096 20
= 3098 11
imp 183 3099
imp 3097 3100
all 3101
all 3102
spec 190 2804 353
spec 3103 2805 3104
spec 3094 2827 3105
spec 3088 2830 3106
= 2753 0
+ 430 467
+ 429 3109
+ 51 3110
+ 195 935
+ 436 3112
+ 51 3113
+ 3111 3114
+ 3110 3113
= 3116 2826
+ 451 484
+ 430 3118
+ 448 946
+ 195 3120
+ 3119 3121
= 3122 2836
+ 51 3119
+ 51 3121
+ 3124 3125
= 3126 2845
imp 3123 3127
imp 735 3128
+ 468 500
+ 451 3130
+ 465 2114
+ 448 3132
+ 3131 3133
= 3134 8
+ 51 3131
+ 51 3133
+ 3136 3137
= 3138 747
imp 3135 3139
imp 735 3140
all 3141
+ 498 2867
+ 485 3143
+ 468 3144
+ 2866 1
+ 957 3146
+ 482 3147
+ 465 3148
+ 3145 3149
= 3150 8
+ 51 3145
+ 51 3149
+ 3152 3153
= 3154 213
imp 3151 3155
imp 752 3156
all 3157
all 3158
+ 2866 2888
+ 957 3160
+ 485 3161
+ 3162 96
= 3163 8
+ 51 3162
+ 3165 504
= 3166 213
imp 3164 3167
imp 752 3168
all 3169
all 3170
all 3171
spec 776 3110 777
spec 3172 3113 3173
spec 3159 1 3174
spec 3142 2826 3175
spec 3129 0 3176
mp 735 3177 783
+ 3109 3112
= 3179 2825
+ 3118 3120
= 3181 2835
+ 55 3118
+ 51 3120
+ 3183 3184
= 3185 2912
imp 3182 3186
imp 447 3187
+ 3130 3132
= 3189 8
+ 55 3130
+ 51 3132
+ 3191 3192
= 3193 476
imp 3190 3194
imp 447 3195
all 3196
+ 3144 3148
= 3198 8
+ 55 3144
+ 51 3148
+ 3200 3201
= 3202 213
imp 3199 3203
imp 481 3204
all 3205
all 3206
+ 3161 96
= 3208 8
+ 55 3161
+ 3210 504
= 3211 213
imp 3209 3212
imp 481 3213
all 3214
all 3215
all 3216
spec 520 3109 533
spec 3217 3112 3218
spec 3207 54 3219
spec 3197 2825 3220
spec 3188 8 3221
mp 447 3222 539
+ 467 935
= 3224 2824
+ 484 946
= 3226 2834
+ 490 950
= 3228 2958
imp 3227 3229
imp 447 3230
+ 500 2114
= 3232 8
+ 503 2117
= 3234 476
imp 3233 3235
imp 447 3236
all 3237
+ 3143 3147
= 3239 8
+ 55 3143
+ 51 3147
+ 3241 3242
= 3243 213
imp 3240 3244
imp 481 3245
all 3246
all 3247
+ 3160 96
= 3249 8
+ 55 3160
+ 3251 504
= 3252 213
imp 3250 3253
imp 481 3254
all 3255
all 3256
all 3257
spec 520 467 533
spec 3258 935 3259
spec 3248 54 3260
spec 3238 2824 3261
spec 3231 20 3262
mp 447 3263 539
= 743 466
= 753 483
+ 566 998
= 3267 3004
imp 3266 3268
imp 544 3269
+ 499 2113
= 3271 8
+ 576 2156
= 3273 476
imp 3272 3274
imp 544 3275
all 3276
+ 2867 3146
= 3278 8
+ 51 2867
+ 55 3146
+ 3280 3281
= 3282 213
imp 3279 3283
imp 563 3284
all 3285
all 3286
+ 51 2888
+ 3288 577
= 3289 213
imp 3029 3290
imp 563 3291
all 3292
all 3293
all 3294
spec 593 466 606
spec 3295 695 3296
spec 3287 54 3297
spec 3277 466 3298
spec 3270 96 3299
mp 544 3300 612
spec 789 111 809
mp 735 3302 783
mp 447 3303 539
mp 3265 3301 3304
mp 3225 3264 3305
mp 3180 3223 3306
mp 3117 3178 3307
= 96 3114
= 270 3111
+ 436 3119
= 665 3311
= 111 0
+ 3311 0
= 2753 3314
imp 3313 3315
imp 3312 3316
= 2768 8
= 203 0
= 2769 11
imp 3319 3320
imp 3318 3321
all 3322
= 3095 8
+ 3095 20
= 3325 11
imp 183 3326
imp 3324 3327
all 3328
all 3329
spec 190 270 353
spec 3330 96 3331
spec 3323 3111 3332
spec 3317 3114 3333
= 665 0
+ 436 3109
+ 51 3336
+ 195 696
+ 429 3338
+ 51 3339
+ 3337 3340
+ 3336 3339
= 3342 3110
+ 195 3118
+ 448 707
+ 430 3345
+ 3344 3346
= 3347 3119
+ 51 3344
+ 51 3346
+ 3349 3350
= 3351 3124
imp 3348 3352
imp 735 3353
+ 448 3130
+ 482 2113
+ 465 3356
+ 451 3357
+ 3355 3358
= 3359 8
+ 51 3355
+ 51 3358
+ 3361 3362
= 3363 747
imp 3360 3364
imp 735 3365
all 3366
+ 465 3144
+ 498 3146
+ 482 3369
+ 468 3370
+ 3368 3371
= 3372 8
+ 51 3368
+ 51 3371
+ 3374 3375
= 3376 213
imp 3373 3377
imp 752 3378
all 3379
all 3380
+ 482 3161
+ 3382 96
= 3383 8
+ 51 3382
+ 3385 504
= 3386 213
imp 3384 3387
imp 752 3388
all 3389
all 3390
all 3391
spec 776 3336 777
spec 3392 3339 3393
spec 3381 1 3394
spec 3367 3110 3395
spec 3354 0 3396
mp 735 3397 783
+ 3109 3338
= 3399 3109
+ 3118 3345
= 3401 3118
+ 51 3118
+ 55 3345
+ 3403 3404
= 3405 3183
imp 3402 3406
imp 544 3407
+ 3130 3357
= 3409 8
+ 51 3130
+ 55 3357
+ 3411 3412
= 3413 476
imp 3410 3414
imp 544 3415
all 3416
+ 3144 3370
= 3418 8
+ 51 3144
+ 55 3370
+ 3420 3421
= 3422 213
imp 3419 3423
imp 563 3424
all 3425
all 3426
+ 51 3161
+ 3428 577
= 3429 213
imp 3209 3430
imp 563 3431
all 3432
all 3433
all 3434
spec 593 3109 606
spec 3435 3338 3436
spec 3427 54 3437
spec 3417 3109 3438
spec 3408 8 3439
mp 544 3440 612
= 697 467
= 708 484
+ 490 1961
= 3444 490
imp 3443 3445
imp 447 3446
+ 500 3356
= 3448 8
+ 51 3356
+ 503 3450
= 3451 476
imp 3449 3452
imp 447 3453
all 3454
+ 3143 3369
= 3456 8
+ 51 3369
+ 3241 3458
= 3459 213
imp 3457 3460
imp 481 3461
all 3462
all 3463
spec 3258 696 3259
spec 3464 54 3465
spec 3455 467 3466
spec 3447 20 3467
mp 447 3468 539
= 756 566
imp 3266 3470
imp 735 3471
+ 51 2113
+ 576 3473
= 3474 747
imp 3272 3475
imp 735 3476
all 3477
+ 51 3146
+ 3280 3479
= 3480 213
imp 3279 3481
imp 752 3482
all 3483
all 3484
+ 3288 504
= 3486 213
imp 3029 3487
imp 752 3488
all 3489
all 3490
all 3491
spec 776 466 777
spec 3492 695 3493
spec 3485 1 3494
spec 3478 466 3495
spec 3472 96 3496
mp 735 3497 783
mp 3265 3498 3304
mp 3442 3469 3499
mp 3400 3441 3500
mp 3343 3398 3501
= 8 3340
= 130 3337
+ 436 3344
= 282 3505
+ 3505 0
= 665 3507
imp 183 3508
imp 3506 3509
= 2768 11
imp 1062 3511
imp 1809 3512
all 3513
= 2667 8
= 2673 11
imp 183 3516
imp 3515 3517
all 3518
all 3519
spec 190 130 353
spec 3520 8 3521
spec 3514 3337 3522
spec 3510 3340 3523
= 282 0
= 631 0
+ 195 467
+ 436 3527
+ 51 3528
+ 430 696
+ 436 3530
+ 51 3531
+ 3529 3532
+ 3528 3531
= 3534 3336
+ 448 484
+ 195 3536
+ 451 707
+ 195 3538
+ 3537 3539
= 3540 3344
+ 51 3537
+ 51 3539
+ 3542 3543
= 3544 3349
imp 3541 3545
imp 735 3546
+ 465 500
+ 448 3548
+ 468 3356
+ 448 3550
+ 3549 3551
= 3552 8
+ 51 3549
+ 51 3551
+ 3554 3555
= 3556 747
imp 3553 3557
imp 735 3558
all 3559
+ 482 3143
+ 465 3561
+ 485 3369
+ 465 3563
+ 3562 3564
= 3565 8
+ 51 3562
+ 51 3564
+ 3567 3568
= 3569 213
imp 3566 3570
imp 752 3571
all 3572
all 3573
+ 498 3160
+ 482 3575
+ 3576 96
= 3577 8
+ 51 3576
+ 3579 504
= 3580 213
imp 3578 3581
imp 752 3582
all 3583
all 3584
all 3585
spec 776 3528 777
spec 3586 3531 3587
spec 3574 1 3588
spec 3560 3336 3589
spec 3547 0 3590
mp 735 3591 783
+ 3527 3530
= 3593 3109
+ 3536 3538
= 3595 3118
+ 51 3536
+ 51 3538
+ 3597 3598
= 3599 3403
imp 3596 3600
imp 735 3601
+ 3548 3550
= 3603 8
+ 51 3548
+ 51 3550
+ 3605 3606
= 3607 747
imp 3604 3608
imp 735 3609
all 3610
+ 3561 3563
= 3612 8
+ 51 3561
+ 51 3563
+ 3614 3615
= 3616 213
imp 3613 3617
imp 752 3618
all 3619
all 3620
+ 3575 96
= 3622 8
+ 51 3575
+ 3624 504
= 3625 213
imp 3623 3626
imp 752 3627
all 3628
all 3629
all 3630
spec 776 3527 777
spec 3631 3530 3632
spec 3621 1 3633
spec 3611 3109 3634
spec 3602 8 3635
mp 735 3636 783
= 712 490
imp 3443 3638
imp 544 3639
+ 55 3356
+ 718 3641
= 3642 476
imp 3449 3643
imp 544 3644
all 3645
+ 51 3143
+ 55 3369
+ 3647 3648
= 3649 213
imp 3457 3650
imp 563 3651
all 3652
all 3653
+ 51 3160
+ 3655 577
= 3656 213
imp 3250 3657
imp 563 3658
all 3659
all 3660
all 3661
spec 593 467 606
spec 3662 696 3663
spec 3654 54 3664
spec 3646 467 3665
spec 3640 20 3666
mp 544 3667 612
mp 3442 3668 3499
mp 3594 3637 3669
mp 3535 3592 3670
= 20 3532
= 54 3529
+ 436 3537
= 54 3674
+ 3674 0
= 631 3676
imp 1062 3677
imp 3675 3678
+ 54 111
= 3680 11
imp 3313 3681
imp 823 3682
all 3683
spec 829 20 830
spec 3684 3529 3685
spec 3679 3532 3686
= 54 3528
spec 838 3528 840
= 54 3527
spec 844 3527 850
= 54 467
spec 854 467 860
= 54 466
= 54 855
imp 835 3695
+ 482 0
= 8 3697
imp 88 3698
all 3699
spec 200 96 353
spec 3700 54 3701
spec 3696 466 3702
= 54 3697
imp 835 3704
+ 498 0
= 8 3706
imp 88 3707
all 3708
spec 200 111 353
spec 3709 54 3710
spec 3705 54 3711
mp 852 3712 863
mp 3694 3703 3713
mp 3692 3693 3714
mp 3690 3691 3715
mp 3688 3689 3716
mp 3673 3687 3717
+ 436 3539
= 0 3719
= 3719 0
+ 1 3531
+ 1 3539
= 3723 5
= 3539 0
+ 1 3530
+ 1 3538
= 3727 5
= 3538 0
+ 20 696
+ 96 707
= 3731 97
= 707 0
+ 1 695
+ 1 706
= 3735 5
= 706 0
= 706 2
spec 52 111 353
refl 695
law 3740
subst 3738 465 1 3739 3741
subst 3737 734 1 878 3742
refl 3734
law 3744
subst 3736 695 1 3743 3745
+ 0 706
= 707 3747
spec 52 96 353
refl 696
law 3750
subst 3748 448 1 3749 3751
subst 3733 3734 734 3746 3752
subst 3733 734 1 878 3753
refl 3730
law 3755
subst 3732 696 1 3754 3756
+ 0 707
= 3538 3758
refl 3530
law 3760
subst 3759 430 20 1094 3761
subst 3729 3730 1090 3757 3762
subst 3729 1090 20 1092 3763
refl 3726
law 3765
subst 3728 3530 20 3764 3766
+ 0 3538
= 3539 3768
refl 3531
law 3770
subst 3769 436 1 894 3771
subst 3725 3726 1080 3767 3772
subst 3725 1080 20 1081 3773
refl 3722
law 3775
subst 3724 3531 20 3774 3776
+ 0 3539
= 3719 3778
refl 3532
law 3780
subst 3779 51 1 1114 3781
subst 3721 3722 1080 3777 3782
subst 3721 1080 20 1081 3783
subst 3720 3532 20 3784 3781
mp 3672 3718 3785
subst 3526 3533 3337 3671 3786
spec 193 20 353
subst 3525 824 3337 3787 3788
mp 3504 3524 3789
+ 436 3346
= 0 3791
= 3791 0
+ 1 3339
+ 1 3346
= 3795 5
= 3346 0
+ 8 3338
+ 20 3345
= 3799 28
= 3345 0
+ 1 696
+ 1 707
= 3803 5
refl 3802
law 3805
subst 3804 696 1 3754 3806
= 3345 3758
refl 3338
law 3809
subst 3808 195 1 884 3810
subst 3801 3802 734 3807 3811
subst 3801 734 1 878 3812
refl 3798
law 3814
subst 3800 3338 1 3813 3815
+ 0 3345
= 3346 3817
refl 3339
law 3819
subst 3818 429 8 1141 3820
subst 3797 3798 1131 3816 3821
subst 3797 1131 8 1133 3822
refl 3794
law 3824
subst 3796 3339 8 3823 3825
+ 0 3346
= 3791 3827
refl 3340
law 3829
subst 3828 51 1 1114 3830
subst 3793 3794 1125 3826 3831
subst 3793 1125 8 1126 3832
subst 3792 3340 8 3833 3830
mp 3503 3790 3834
subst 3335 3341 3111 3502 3835
mp 3310 3334 3836
+ 436 3121
= 0 3838
= 3838 0
spec 6 96 353
+ 1 3113
+ 1 3121
= 3843 5
= 3121 0
+ 1 3112
+ 1 3120
= 3847 5
= 3120 0
+ 1 935
+ 1 946
= 3851 5
= 946 0
+ 96 1
add0 96
law 3855
+ 96 695
+ 111 706
= 3858 112
refl 3857
law 3860
subst 3859 695 1 3743 3861
= 946 3747
spec 56 96 353
refl 935
law 3865
subst 3863 451 96 3864 3866
subst 3853 3857 3854 3862 3867
subst 3853 3854 96 3856 3868
refl 3850
law 3870
subst 3852 935 96 3869 3871
+ 0 946
= 3120 3873
refl 3112
law 3875
subst 3874 195 1 884 3876
subst 3849 3850 1035 3872 3877
subst 3849 1035 96 3841 3878
refl 3846
law 3880
subst 3848 3112 96 3879 3881
+ 0 3120
= 3121 3883
refl 3113
law 3885
subst 3884 436 1 894 3886
subst 3845 3846 1035 3882 3887
subst 3845 1035 96 3841 3888
refl 3842
law 3890
subst 3844 3113 96 3889 3891
+ 0 3121
= 3838 3893
refl 3114
law 3895
subst 3894 51 1 1114 3896
subst 3840 3842 1035 3892 3897
subst 3840 1035 96 3841 3898
subst 3839 3114 96 3899 3896
mp 3309 3837 3900
subst 3108 3115 2827 3308 3901
mp 3081 3107 3902
+ 54 112
+ 54 1494
= 3905 0
+ 195 934
+ 436 3907
+ 55 3908
+ 3529 3909
+ 3528 3908
= 3911 2829
+ 448 945
+ 195 3913
+ 3537 3914
= 3915 2838
+ 55 3914
+ 3542 3917
= 3918 2846
imp 3916 3919
imp 544 3920
+ 465 959
+ 448 3922
+ 3549 3923
= 3924 8
+ 55 3923
+ 3554 3926
= 3927 476
imp 3925 3928
imp 544 3929
all 3930
+ 2871 1
+ 498 3932
+ 482 3933
+ 465 3934
+ 3562 3935
= 3936 8
+ 55 3935
+ 3567 3938
= 3939 213
imp 3937 3940
imp 563 3941
all 3942
all 3943
+ 3579 577
= 3945 213
imp 3578 3946
imp 563 3947
all 3948
all 3949
all 3950
spec 593 3528 606
spec 3951 3908 3952
spec 3944 54 3953
spec 3931 2829 3954
spec 3921 0 3955
mp 544 3956 612
+ 3527 3907
= 3958 2828
+ 3536 3913
= 3960 2837
+ 51 3913
+ 3597 3962
= 3963 2913
imp 3961 3964
imp 735 3965
+ 3548 3922
= 3967 8
+ 51 3922
+ 3605 3969
= 3970 747
imp 3968 3971
imp 735 3972
all 3973
+ 3561 3934
= 3975 8
+ 51 3934
+ 3614 3977
= 3978 213
imp 3976 3979
imp 752 3980
all 3981
all 3982
spec 3631 3907 3632
spec 3983 1 3984
spec 3974 2828 3985
spec 3966 8 3986
mp 735 3987 783
= 1327 1179
= 1335 1189
+ 710 949
= 3991 2959
imp 3990 3992
imp 735 3993
+ 500 959
= 3995 8
+ 718 962
= 3997 747
imp 3996 3998
imp 735 3999
all 4000
+ 3143 3933
= 4002 8
+ 51 3933
+ 3647 4004
= 4005 213
imp 4003 4006
imp 752 4007
all 4008
all 4009
+ 3655 504
= 4011 213
imp 3250 4012
imp 752 4013
all 4014
all 4015
all 4016
spec 776 467 777
spec 4017 934 4018
spec 4010 1 4019
spec 4001 1179 4020
spec 3994 20 4021
mp 735 4022 783
= 554 1178
= 564 1188
= 1358 1236
imp 4025 4026
imp 735 4027
+ 499 958
= 4029 8
+ 576 1007
= 4031 747
imp 4030 4032
imp 735 4033
all 4034
+ 2867 3932
= 4036 8
+ 51 3932
+ 3280 4038
= 4039 213
imp 4037 4040
imp 752 4041
all 4042
all 4043
spec 3492 469 3493
spec 4044 1 4045
spec 4035 1178 4046
spec 4028 96 4047
mp 735 4048 783
spec 620 111 643
mp 544 4050 612
mp 447 4051 539
mp 4024 4049 4052
mp 3989 4023 4053
mp 3959 3988 4054
mp 3912 3957 4055
= 112 3909
= 1494 0
= 3905 3676
imp 4058 4059
imp 3675 4060
= 2727 0
+ 54 2727
= 4063 11
imp 4062 4064
imp 823 4065
all 4066
spec 829 112 830
spec 4067 3529 4068
spec 4061 3909 4069
mp 3673 4070 3717
+ 51 3908
+ 436 3338
+ 55 4073
+ 4072 4074
+ 3908 4073
= 4076 3908
+ 195 3345
+ 3914 4078
= 4079 3914
+ 51 3914
+ 55 4078
+ 4081 4082
= 4083 3917
imp 4080 4084
imp 544 4085
+ 448 3357
+ 3923 4087
= 4088 8
+ 51 3923
+ 55 4087
+ 4090 4091
= 4092 476
imp 4089 4093
imp 544 4094
all 4095
+ 465 3370
+ 3935 4097
= 4098 8
+ 51 3935
+ 55 4097
+ 4100 4101
= 4102 213
imp 4099 4103
imp 563 4104
all 4105
all 4106
* 54 2886
+ 4108 1
+ 2866 4109
+ 498 4110
+ 482 4111
+ 4112 96
= 4113 8
+ 51 4112
+ 4115 577
= 4116 213
imp 4114 4117
imp 563 4118
all 4119
all 4120
all 4121
spec 593 3908 606
spec 4122 4073 4123
spec 4107 54 4124
spec 4096 3908 4125
spec 4086 0 4126
mp 544 4127 612
+ 3907 3338
= 4129 3907
+ 3913 3345
= 4131 3913
+ 51 3345
+ 3962 4133
= 4134 3962
imp 4132 4135
imp 735 4136
+ 3922 3357
= 4138 8
+ 51 3357
+ 3969 4140
= 4141 747
imp 4139 4142
imp 735 4143
all 4144
+ 3934 3370
= 4146 8
+ 51 3370
+ 3977 4148
= 4149 213
imp 4147 4150
imp 752 4151
all 4152
all 4153
+ 4111 96
= 4155 8
+ 51 4111
+ 4157 504
= 4158 213
imp 4156 4159
imp 752 4160
all 4161
all 4162
all 4163
spec 776 3907 777
spec 4164 3338 4165
spec 4154 1 4166
spec 4145 3907 4167
spec 4137 8 4168
mp 735 4169 783
= 1395 934
= 1402 945
+ 949 1961
= 4173 949
imp 4172 4174
imp 735 4175
+ 959 3356
= 4177 8
+ 962 3450
= 4179 747
imp 4178 4180
imp 735 4181
all 4182
+ 3933 3369
= 4184 8
+ 4004 3458
= 4186 213
imp 4185 4187
imp 752 4188
all 4189
all 4190
+ 4110 96
= 4192 8
+ 51 4110
+ 4194 504
= 4195 213
imp 4193 4196
imp 752 4197
all 4198
all 4199
all 4200
spec 776 934 777
spec 4201 696 4202
spec 4191 1 4203
spec 4183 934 4204
spec 4176 20 4205
mp 735 4206 783
= 986 469
= 995 486
= 1432 997
imp 4209 4210
imp 735 4211
+ 958 2113
= 4213 8
+ 1007 3473
= 4215 747
imp 4214 4216
imp 735 4217
all 4218
+ 3932 3146
= 4220 8
+ 4038 3479
= 4222 213
imp 4221 4223
imp 752 4224
all 4225
all 4226
+ 4109 96
= 4228 8
+ 51 4109
+ 4230 504
= 4231 213
imp 4229 4232
imp 752 4233
all 4234
all 4235
all 4236
spec 776 469 777
spec 4237 695 4238
spec 4227 1 4239
spec 4219 469 4240
spec 4212 96 4241
mp 735 4242 783
spec 1024 111 1047
mp 447 4244 539
mp 735 4245 783
mp 4208 4243 4246
mp 4171 4207 4247
mp 4130 4170 4248
mp 4077 4128 4249
= 0 4074
= 111 4072
+ 436 3914
= 203 4253
+ 4253 0
= 1494 4255
imp 88 4256
imp 4254 4257
= 202 8
= 2727 11
imp 183 4260
imp 4259 4261
all 4262
= 2786 8
+ 2786 20
= 4265 11
imp 183 4266
imp 4264 4267
all 4268
all 4269
spec 190 111 353
spec 4270 0 4271
spec 4263 4072 4272
spec 4258 4074 4273
= 0 4253
= 4253 0
+ 1 111
spec 6 111 353
+ 1 3908
+ 1 3914
= 4280 5
= 3914 0
+ 1 3907
+ 1 3913
= 4284 5
= 3913 0
+ 1 934
+ 1 945
= 4288 5
= 945 0
+ 1 469
+ 1 486
= 4292 5
= 486 0
+ 111 1
add0 111
law 4296
= 486 2
spec 56 111 353
refl 469
law 4300
subst 4298 468 111 4299 4301
subst 4294 4295 111 4297 4302
refl 4291
law 4304
subst 4293 469 111 4303 4305
+ 0 486
= 945 4307
refl 934
law 4309
subst 4308 448 1 3749 4310
subst 4290 4291 4277 4306 4311
subst 4290 4277 111 4278 4312
refl 4287
law 4314
subst 4289 934 111 4313 4315
+ 0 945
= 3913 4317
refl 3907
law 4319
subst 4318 195 1 884 4320
subst 4286 4287 4277 4316 4321
subst 4286 4277 111 4278 4322
refl 4283
law 4324
subst 4285 3907 111 4323 4325
+ 0 3913
= 3914 4327
refl 3908
law 4329
subst 4328 436 1 894 4330
subst 4282 4283 4277 4326 4331
subst 4282 4277 111 4278 4332
refl 4279
law 4334
subst 4281 3908 111 4333 4335
+ 0 3914
= 4253 4337
refl 4072
law 4339
subst 4338 51 1 1114 4340
subst 4276 4279 4277 4336 4341
subst 4276 4277 111 4278 4342
subst 4275 4072 111 4343 4340
mp 4252 4274 4344
+ 429 4078
= 0 4346
= 4346 0
+ 0 4073
+ 8 4078
= 4350 11
= 4078 0
+ 1 3338
+ 1 3345
= 4354 5
refl 4353
law 4356
subst 4355 3338 1 3813 4357
= 4078 3817
refl 4073
law 4360
subst 4359 436 1 894 4361
subst 4352 4353 734 4358 4362
subst 4352 734 1 878 4363
refl 4349
law 4365
subst 4351 4073 1 4364 4366
+ 0 4078
= 4346 4368
refl 4074
law 4370
subst 4369 55 0 905 4371
subst 4348 4349 2 4367 4372
subst 4348 2 0 872 4373
subst 4347 4074 0 4374 4371
mp 4251 4345 4375
subst 4058 4075 3909 4250 4376
mp 4057 4071 4377
subst 3906 3910 2830 4056 4378
spec 193 112 353
subst 3084 3904 2830 4379 4380
mp 3080 3903 4381
subst 2823 2831 2821 3079 4382
refl 2806
law 4384
subst 2822 2806 2821 4383 4385
+ 51 4073
+ 2821 4387
+ 2820 4073
= 4389 2820
+ 2843 4078
= 4391 2843
+ 51 4078
+ 2848 4393
= 4394 2848
imp 4392 4395
imp 447 4396
+ 957 2816
+ 485 4398
+ 468 4399
+ 451 4400
+ 4401 4087
= 4402 8
+ 55 4401
+ 51 4087
+ 4404 4405
= 4406 476
imp 4403 4407
imp 447 4408
all 4409
+ 2871 2816
+ 957 4411
+ 485 4412
+ 468 4413
+ 4414 4097
= 4415 8
+ 55 4414
+ 51 4097
+ 4417 4418
= 4419 213
imp 4416 4420
imp 481 4421
all 4422
all 4423
+ 4108 2816
+ 2871 4425
+ 957 4426
+ 485 4427
+ 4428 96
= 4429 8
+ 55 4428
+ 4431 504
= 4432 213
imp 4430 4433
imp 481 4434
all 4435
all 4436
all 4437
spec 520 2820 533
spec 4438 4073 4439
spec 4424 54 4440
spec 4410 2820 4441
spec 4397 0 4442
mp 447 4443 539
+ 2819 3338
= 4445 2819
+ 2842 3345
= 4447 2842
+ 2915 4133
= 4449 2915
imp 4448 4450
imp 447 4451
+ 4400 3357
= 4453 8
+ 55 4400
+ 4455 4140
= 4456 476
imp 4454 4457
imp 447 4458
all 4459
+ 4413 3370
= 4461 8
+ 55 4413
+ 4463 4148
= 4464 213
imp 4462 4465
imp 481 4466
all 4467
all 4468
+ 4427 96
= 4470 8
+ 55 4427
+ 4472 504
= 4473 213
imp 4471 4474
imp 481 4475
all 4476
all 4477
all 4478
spec 520 2819 533
spec 4479 3338 4480
spec 4469 54 4481
spec 4460 2819 4482
spec 4452 8 4483
mp 447 4484 539
+ 2818 696
= 4486 2818
+ 2841 707
= 4488 2841
+ 2961 1961
= 4490 2961
imp 4489 4491
imp 447 4492
+ 4399 3356
= 4494 8
+ 55 4399
+ 4496 3450
= 4497 476
imp 4495 4498
imp 447 4499
all 4500
+ 4412 3369
= 4502 8
+ 55 4412
+ 4504 3458
= 4505 213
imp 4503 4506
imp 481 4507
all 4508
all 4509
+ 4426 96
= 4511 8
+ 55 4426
+ 4513 504
= 4514 213
imp 4512 4515
imp 481 4516
all 4517
all 4518
all 4519
spec 520 2818 533
spec 4520 696 4521
spec 4510 54 4522
spec 4501 2818 4523
spec 4493 20 4524
mp 447 4525 539
+ 2817 695
= 4527 2817
+ 2840 706
= 4529 2840
+ 3006 755
= 4531 3006
imp 4530 4532
imp 447 4533
+ 4398 2113
= 4535 8
+ 55 4398
+ 4537 3473
= 4538 476
imp 4536 4539
imp 447 4540
all 4541
+ 4411 3146
= 4543 8
+ 55 4411
+ 4545 3479
= 4546 213
imp 4544 4547
imp 481 4548
all 4549
all 4550
+ 4425 96
= 4552 8
+ 55 4425
+ 4554 504
= 4555 213
imp 4553 4556
imp 481 4557
all 4558
all 4559
all 4560
spec 520 2817 533
spec 4561 695 4562
spec 4551 54 4563
spec 4542 2817 4564
spec 4534 96 4565
mp 447 4566 539
+ 2816 1
= 4568 2816
+ 3047 785
= 4570 3047
imp 4569 4571
imp 447 4572
= 4568 8
= 4570 476
imp 4574 4575
imp 447 4576
all 4577
= 4570 213
imp 4574 4579
imp 481 4580
all 4581
all 4582
+ 2816 96
= 4584 8
+ 3047 504
= 4586 213
imp 4585 4587
imp 481 4588
all 4589
all 4590
all 4591
spec 520 2816 533
spec 4592 1 4593
spec 4583 54 4594
spec 4578 2816 4595
spec 4573 111 4596
mp 447 4597 539
spec 3 2816 353
mp 4569 4598 4599
mp 4528 4567 4600
mp 4487 4526 4601
mp 4446 4485 4602
mp 4390 4444 4603
= 1 4387
= 2807 2821
+ 429 2843
= 2744 4607
+ 4607 0
= 2814 4609
imp 2022 4610
imp 4608 4611
= 2766 8
+ 2766 1
= 4614 11
imp 2022 4615
imp 4613 4616
all 4617
= 2791 8
+ 2791 20
= 4620 11
imp 183 4621
imp 4619 4622
all 4623
all 4624
spec 190 2807 353
spec 4625 1 4626
spec 4618 2821 4627
spec 4612 4387 4628
= 2744 0
+ 54 2751
+ 54 2743
= 4632 0
+ 430 1947
+ 429 4634
+ 55 4635
+ 3529 4636
+ 3528 4635
= 4638 2820
+ 451 1957
+ 430 4640
+ 3537 4641
= 4642 2843
+ 55 4641
+ 3542 4644
= 4645 2848
imp 4643 4646
imp 544 4647
+ 468 1968
+ 451 4649
+ 3549 4650
= 4651 8
+ 55 4650
+ 3554 4653
= 4654 476
imp 4652 4655
imp 544 4656
all 4657
+ 957 2872
+ 485 4659
+ 468 4660
+ 3562 4661
= 4662 8
+ 55 4661
+ 3567 4664
= 4665 213
imp 4663 4666
imp 563 4667
all 4668
all 4669
spec 3951 4635 3952
spec 4670 54 4671
spec 4658 2820 4672
spec 4648 0 4673
mp 544 4674 612
+ 3527 4634
= 4676 2819
+ 3536 4640
= 4678 2842
+ 55 4640
+ 3597 4680
= 4681 2915
imp 4679 4682
imp 544 4683
+ 3548 4649
= 4685 8
+ 55 4649
+ 3605 4687
= 4688 476
imp 4686 4689
imp 544 4690
all 4691
+ 3561 4660
= 4693 8
+ 55 4660
+ 3614 4695
= 4696 213
imp 4694 4697
imp 563 4698
all 4699
all 4700
+ 3624 577
= 4702 213
imp 3623 4703
imp 563 4704
all 4705
all 4706
all 4707
spec 593 3527 606
spec 4708 4634 4709
spec 4701 54 4710
spec 4692 2819 4711
spec 4684 8 4712
mp 544 4713 612
+ 467 1947
= 4715 2818
+ 484 1957
= 4717 2841
+ 710 1960
= 4719 2961
imp 4718 4720
imp 544 4721
+ 500 1968
= 4723 8
+ 718 1971
= 4725 476
imp 4724 4726
imp 544 4727
all 4728
+ 3143 4659
= 4730 8
+ 55 4659
+ 3647 4732
= 4733 213
imp 4731 4734
imp 563 4735
all 4736
all 4737
spec 3662 1947 3663
spec 4738 54 4739
spec 4729 2818 4740
spec 4722 20 4741
mp 544 4742 612
+ 566 1995
= 4744 3006
imp 3003 4745
imp 544 4746
+ 576 2002
= 4748 476
imp 3011 4749
imp 544 4750
all 4751
+ 55 2872
+ 3280 4753
= 4754 213
imp 3019 4755
imp 563 4756
all 4757
all 4758
spec 3295 1178 3296
spec 4759 54 4760
spec 4752 2817 4761
spec 4747 96 4762
mp 544 4763 612
mp 3001 4764 3075
mp 4716 4743 4765
mp 4677 4714 4766
mp 4639 4675 4767
= 2751 4636
= 2743 0
= 4632 3676
imp 4770 4771
imp 3675 4772
= 2765 0
+ 54 2765
= 4775 11
imp 4774 4776
imp 823 4777
all 4778
spec 829 2751 830
spec 4779 3529 4780
spec 4773 4636 4781
mp 3673 4782 3717
+ 436 4634
+ 55 4784
+ 4785 3340
+ 4784 3339
= 4787 4635
+ 195 4640
+ 4789 3346
= 4790 4641
+ 55 4789
+ 4792 3350
= 4793 4644
imp 4791 4794
imp 447 4795
+ 448 4649
+ 4797 3358
= 4798 8
+ 55 4797
+ 4800 3362
= 4801 476
imp 4799 4802
imp 447 4803
all 4804
+ 465 4660
+ 4806 3371
= 4807 8
+ 55 4806
+ 4809 3375
= 4810 213
imp 4808 4811
imp 481 4812
all 4813
all 4814
+ 4108 54
+ 2871 4816
+ 957 4817
+ 482 4818
+ 4819 96
= 4820 8
+ 55 4819
+ 4822 504
= 4823 213
imp 4821 4824
imp 481 4825
all 4826
all 4827
all 4828
spec 520 4784 533
spec 4829 3339 4830
spec 4815 54 4831
spec 4805 4635 4832
spec 4796 0 4833
mp 447 4834 539
+ 4634 3338
= 4836 4634
+ 4640 3345
= 4838 4640
+ 51 4640
+ 4840 3404
= 4841 4680
imp 4839 4842
imp 544 4843
+ 4649 3357
= 4845 8
+ 51 4649
+ 4847 3412
= 4848 476
imp 4846 4849
imp 544 4850
all 4851
+ 4660 3370
= 4853 8
+ 51 4660
+ 4855 3421
= 4856 213
imp 4854 4857
imp 563 4858
all 4859
all 4860
+ 4818 96
= 4862 8
+ 51 4818
+ 4864 577
= 4865 213
imp 4863 4866
imp 563 4867
all 4868
all 4869
all 4870
spec 593 4634 606
spec 4871 3338 4872
spec 4861 54 4873
spec 4852 4634 4874
spec 4844 8 4875
mp 544 4876 612
= 1948 1947
= 1958 1957
= 1962 1960
imp 4879 4880
imp 447 4881
+ 1968 3356
= 4883 8
+ 1971 3450
= 4885 476
imp 4884 4886
imp 447 4887
all 4888
+ 4659 3369
= 4890 8
+ 4732 3458
= 4892 213
imp 4891 4893
imp 481 4894
all 4895
all 4896
+ 4817 96
= 4898 8
+ 55 4817
+ 4900 504
= 4901 213
imp 4899 4902
imp 481 4903
all 4904
all 4905
all 4906
spec 520 1947 533
spec 4907 696 4908
spec 4897 54 4909
spec 4889 1947 4910
spec 4882 20 4911
mp 447 4912 539
= 1226 1178
= 1234 1188
= 1996 1995
imp 4915 4916
imp 447 4917
+ 1199 2113
= 4919 8
+ 2002 3473
= 4921 476
imp 4920 4922
imp 447 4923
all 4924
+ 2872 3146
= 4926 8
+ 4753 3479
= 4928 213
imp 4927 4929
imp 481 4930
all 4931
all 4932
+ 4816 96
= 4934 8
+ 55 4816
+ 4936 504
= 4937 213
imp 4935 4938
imp 481 4939
all 4940
all 4941
all 4942
spec 520 1178 533
spec 4943 695 4944
spec 4933 54 4945
spec 4925 1178 4946
spec 4918 96 4947
mp 447 4948 539
spec 1262 111 1282
mp 447 4950 539
mp 447 4951 539
mp 4914 4949 4952
mp 4878 4913 4953
mp 4837 4877 4954
mp 4788 4835 4955
= 2750 4785
+ 429 4789
= 2742 4958
+ 4958 0
= 2743 4960
imp 183 4961
imp 4959 4962
= 2764 8
= 2765 11
imp 1062 4965
imp 4964 4966
all 4967
= 2789 8
+ 2789 20
= 4970 11
imp 183 4971
imp 4969 4972
all 4973
all 4974
spec 190 2750 353
spec 4975 8 4976
spec 4968 4785 4977
spec 4963 3340 4978
= 2742 0
+ 195 470
+ 436 4981
+ 51 4982
+ 55 3336
+ 4983 4984
+ 4982 3336
= 4986 4784
+ 448 487
+ 195 4988
+ 4989 3344
= 4990 4789
+ 51 4989
+ 55 3344
+ 4992 4993
= 4994 4792
imp 4991 4995
imp 544 4996
+ 485 958
+ 465 4998
+ 448 4999
+ 5000 3355
= 5001 8
+ 51 5000
+ 55 3355
+ 5003 5004
= 5005 476
imp 5002 5006
imp 544 5007
all 5008
+ 957 3932
+ 482 5010
+ 465 5011
+ 5012 3368
= 5013 8
+ 51 5012
+ 55 3368
+ 5015 5016
= 5017 213
imp 5014 5018
imp 563 5019
all 5020
all 5021
+ 2871 4109
+ 498 5023
+ 482 5024
+ 5025 96
= 5026 8
+ 51 5025
+ 5028 577
= 5029 213
imp 5027 5030
imp 563 5031
all 5032
all 5033
all 5034
spec 593 4982 606
spec 5035 3336 5036
spec 5022 54 5037
spec 5009 4784 5038
spec 4997 0 5039
mp 544 5040 612
+ 4981 3109
= 5042 4634
+ 4988 3118
= 5044 4640
+ 51 4988
+ 5046 3403
= 5047 4840
imp 5045 5048
imp 735 5049
+ 4999 3130
= 5051 8
+ 51 4999
+ 5053 3411
= 5054 747
imp 5052 5055
imp 735 5056
all 5057
+ 5011 3144
= 5059 8
+ 51 5011
+ 5061 3420
= 5062 213
imp 5060 5063
imp 752 5064
all 5065
all 5066
+ 5024 96
= 5068 8
+ 51 5024
+ 5070 504
= 5071 213
imp 5069 5072
imp 752 5073
all 5074
all 5075
all 5076
spec 776 4981 777
spec 5077 3109 5078
spec 5067 1 5079
spec 5058 4634 5080
spec 5050 8 5081
mp 735 5082 783
+ 470 467
= 5084 1947
+ 487 484
= 5086 1957
+ 491 490
= 5088 1960
imp 5087 5089
imp 544 5090
+ 4998 500
= 5092 8
+ 51 4998
+ 5094 503
= 5095 476
imp 5093 5096
imp 544 5097
all 5098
+ 5010 3143
= 5100 8
+ 51 5010
+ 5102 3241
= 5103 213
imp 5101 5104
imp 563 5105
all 5106
all 5107
+ 5023 96
= 5109 8
+ 51 5023
+ 5111 577
= 5112 213
imp 5110 5113
imp 563 5114
all 5115
all 5116
all 5117
spec 593 470 606
spec 5118 467 5119
spec 5108 54 5120
spec 5099 1947 5121
spec 5091 20 5122
mp 544 5123 612
= 2363 1178
+ 486 483
= 5126 1188
+ 567 566
= 5128 1995
imp 5127 5129
imp 447 5130
+ 958 499
= 5132 8
+ 55 958
+ 5134 576
= 5135 476
imp 5133 5136
imp 447 5137
all 5138
+ 3932 2867
= 5140 8
+ 55 3932
+ 5142 3280
= 5143 213
imp 5141 5144
imp 481 5145
all 5146
all 5147
+ 55 4109
+ 5149 504
= 5150 213
imp 4229 5151
imp 481 5152
all 5153
all 5154
all 5155
spec 520 469 533
spec 5156 466 5157
spec 5148 54 5158
spec 5139 1178 5159
spec 5131 96 5160
mp 447 5161 539
spec 2380 111 2393
mp 447 5163 539
mp 544 5164 612
mp 5125 5162 5165
mp 5085 5124 5166
mp 5043 5083 5167
mp 4987 5041 5168
= 131 4984
= 206 4983
+ 436 4989
= 284 5172
= 283 0
+ 5172 0
= 2742 5175
imp 5174 5176
imp 5173 5177
= 204 8
= 1508 0
= 2764 11
imp 5180 5181
imp 5179 5182
all 5183
= 2787 8
+ 2787 20
= 5186 11
imp 183 5187
imp 5185 5188
all 5189
all 5190
spec 190 206 353
spec 5191 131 5192
spec 5184 4983 5193
spec 5178 4984 5194
= 284 0
+ 4072 3114
+ 3908 3113
= 5198 4982
+ 3914 3121
= 5200 4989
+ 4081 3125
= 5202 4992
imp 5201 5203
imp 735 5204
+ 3923 3133
= 5206 8
+ 4090 3137
= 5208 747
imp 5207 5209
imp 735 5210
all 5211
+ 3935 3149
= 5213 8
+ 4100 3153
= 5215 213
imp 5214 5216
imp 752 5217
all 5218
all 5219
+ 4115 504
= 5221 213
imp 4114 5222
imp 752 5223
all 5224
all 5225
all 5226
spec 776 3908 777
spec 5227 3113 5228
spec 5220 1 5229
spec 5212 4982 5230
spec 5205 0 5231
mp 735 5232 783
+ 3907 3112
= 5234 4981
+ 3913 3120
= 5236 4988
+ 3962 3184
= 5238 5046
imp 5237 5239
imp 735 5240
+ 3922 3132
= 5242 8
+ 3969 3192
= 5244 747
imp 5243 5245
imp 735 5246
all 5247
+ 3934 3148
= 5249 8
+ 3977 3201
= 5251 213
imp 5250 5252
imp 752 5253
all 5254
all 5255
spec 4164 3112 4165
spec 5256 1 5257
spec 5248 4981 5258
spec 5241 8 5259
mp 735 5260 783
= 936 470
= 947 487
= 951 491
imp 5263 5264
imp 735 5265
+ 959 2114
= 5267 8
+ 962 2117
= 5269 747
imp 5268 5270
imp 735 5271
all 5272
+ 3933 3147
= 5274 8
+ 4004 3242
= 5276 213
imp 5275 5277
imp 752 5278
all 5279
all 5280
spec 4201 935 4202
spec 5281 1 5282
spec 5273 470 5283
spec 5266 20 5284
mp 735 5285 783
= 999 567
imp 4209 5287
imp 544 5288
+ 1007 2156
= 5290 476
imp 4214 5291
imp 544 5292
all 5293
+ 4038 3281
= 5295 213
imp 4221 5296
imp 563 5297
all 5298
all 5299
+ 4230 577
= 5301 213
imp 4229 5302
imp 563 5303
all 5304
all 5305
all 5306
spec 593 469 606
spec 5307 695 5308
spec 5300 54 5309
spec 5294 469 5310
spec 5289 96 5311
mp 544 5312 612
mp 4208 5313 4246
mp 5262 5286 5314
mp 5235 5261 5315
mp 5199 5233 5316
= 284 4255
imp 3313 5318
imp 4254 5319
= 204 11
imp 3319 5321
imp 4259 5322
all 5323
spec 4270 96 4271
spec 5324 4072 5325
spec 5320 3114 5326
mp 4252 5327 4344
mp 3309 5328 3900
subst 5196 5197 4983 5317 5329
mp 5171 5195 5330
+ 3337 4074
+ 3336 4073
= 5333 3336
+ 3344 4078
= 5335 3344
+ 3349 4082
= 5337 4993
imp 5336 5338
imp 544 5339
+ 3355 4087
= 5341 8
+ 3361 4091
= 5343 476
imp 5342 5344
imp 544 5345
all 5346
+ 3368 4097
= 5348 8
+ 3374 4101
= 5350 213
imp 5349 5351
imp 563 5352
all 5353
all 5354
+ 3385 577
= 5356 213
imp 3384 5357
imp 563 5358
all 5359
all 5360
all 5361
spec 593 3336 606
spec 5362 4073 5363
spec 5355 54 5364
spec 5347 3336 5365
spec 5340 0 5366
mp 544 5367 612
+ 3403 4133
= 5369 3403
imp 3402 5370
imp 735 5371
+ 3411 4140
= 5373 747
imp 3410 5374
imp 735 5375
all 5376
+ 3420 4148
= 5378 213
imp 3419 5379
imp 752 5380
all 5381
all 5382
+ 3428 504
= 5384 213
imp 3209 5385
imp 752 5386
all 5387
all 5388
all 5389
spec 776 3109 777
spec 5390 3338 5391
spec 5383 1 5392
spec 5377 3109 5393
spec 5372 8 5394
mp 735 5395 783
mp 3400 5396 3500
mp 5334 5368 5397
= 283 3507
imp 88 5399
imp 3506 5400
spec 3520 0 3521
spec 1813 3337 5402
spec 5401 4074 5403
mp 3504 5404 3789
mp 4251 5405 4375
subst 5174 5332 4984 5398 5406
mp 5170 5331 5407
subst 4980 4985 4785 5169 5408
mp 4957 4979 5409
mp 3503 5410 3834
subst 4770 4786 4636 4956 5411
mp 4769 4783 5412
subst 4633 4637 2821 4768 5413
spec 193 2751 353
subst 4630 4631 2821 5414 5415
mp 4606 4629 5416
= 1 4073
spec 2221 4073 2222
= 1 3338
spec 2226 3338 2227
= 1 696
spec 2231 696 2232
= 1 695
= 1 855
imp 2022 5425
spec 3700 1 3701
spec 5426 695 5427
= 1 3697
imp 2022 5429
spec 3709 1 3710
spec 5430 1 5431
mp 2229 5432 2235
mp 5424 5428 5433
mp 5422 5423 5434
mp 5420 5421 5435
mp 5418 5419 5436
mp 4605 5417 5437
subst 2815 4388 2821 4604 5438
subst 2815 2821 2806 4386 5439
mp 2812 2813 5440
intro 5441
mp 2763 2810 5442
+ 2753 0
= 5444 2742
imp 5445 83
all 5446
imp 5447 83
+ 2769 0
= 5449 2764
imp 5450 83
all 5451
imp 5452 83
+ 2764 8
= 2775 5454
imp 5455 83
all 5456
imp 5457 83
imp 2733 5458
imp 5453 5459
+ 3096 0
= 5461 2789
imp 5462 83
all 5463
imp 5464 83
+ 3098 0
+ 2789 8
= 5466 5467
imp 5468 83
all 5469
imp 5470 83
imp 92 5471
imp 5465 5472
all 5473
s 202
+ 5475 203
+ 5476 2786
+ 5477 0
= 5478 96
imp 5479 83
all 5480
imp 5481 83
+ 5477 20
+ 5483 0
= 5484 119
imp 5485 83
all 5486
imp 5487 83
imp 92 5488
imp 5482 5489
all 5490
all 5491
spec 128 2804 353
spec 5492 2750 5493
spec 5474 2805 5494
spec 5460 8 5495
= 112 283
imp 5497 83
all 5498
imp 5499 83
= 1493 284
imp 5501 83
all 5502
imp 5503 83
+ 2768 0
= 5505 204
imp 5506 83
all 5507
imp 5508 83
= 2599 8
imp 5510 83
all 5511
imp 5512 83
+ 204 8
= 5449 5514
imp 5515 83
all 5516
imp 5517 83
imp 5513 5518
imp 5509 5519
+ 3095 0
= 5521 2787
imp 5522 83
all 5523
imp 5524 83
+ 3325 0
+ 2787 8
= 5526 5527
imp 5528 83
all 5529
imp 5530 83
imp 92 5531
imp 5525 5532
all 5533
+ 5476 0
= 5535 96
imp 5536 83
all 5537
imp 5538 83
+ 5476 20
+ 5540 0
= 5541 119
imp 5542 83
all 5543
imp 5544 83
imp 92 5545
imp 5539 5546
all 5547
all 5548
spec 128 270 353
spec 5549 206 5550
spec 5534 96 5551
spec 5520 131 5552
= 5505 8
imp 5554 83
all 5555
imp 5556 83
imp 3335 5557
spec 94 270 353
spec 5558 206 5559
mp 271 5560 353
mp 5504 5553 5561
= 96 131
imp 3313 5513
spec 94 96 353
spec 5564 131 5565
= 0 283
refl 131
law 5568
subst 5567 131 96 353 5569
mp 5563 5566 5570
mp 5500 5562 5571
mp 5448 5496 5572
mp 2725 5573 353
mp 2759 5443 5574
mp 2749 2752 5575
intro 5576
mp 2726 2741 5577
mp 2711 2719 5578
= 131 1494
imp 5580 83
all 5581
imp 5582 83
imp 5583 83
imp 1570 83
imp 5585 2715
spec 226 8 353
spec 5586 112 5587
+ 2753 1494
s 5589
+ 5590 0
= 5591 5589
imp 5592 83
all 5593
imp 5594 83
+ 2804 112
spec 143 5596 353
+ 2742 130
+ 5598 0
= 5599 5589
imp 5600 83
all 5601
imp 5602 83
= 5591 5598
imp 5604 83
all 5605
imp 5606 83
+ 2769 2727
s 5608
+ 5609 0
+ 2764 282
= 5610 5611
imp 5612 83
all 5613
imp 5614 83
+ 5611 0
= 5616 8
imp 5617 83
all 5618
imp 5619 83
= 5610 8
imp 5621 83
all 5622
imp 5623 83
imp 5620 5624
imp 5615 5625
+ 2786 96
+ 3096 5627
s 5628
+ 5629 0
= 5630 20
imp 5631 83
all 5632
imp 5633 83
= 5630 8
imp 5635 83
all 5636
imp 5637 83
imp 92 5638
imp 5634 5639
all 5640
+ 2750 9
s 5596
spec 109 5643 353
spec 5641 5642 5644
spec 5626 5596 5645
+ 5643 1
= 5647 5642
spec 5605 1 353
+ 5590 1
= 5650 0
= 0 5598
= 5598 0
+ 429 3527
+ 51 5654
+ 4785 5655
+ 4784 5654
= 5657 2820
+ 430 3536
+ 4789 5659
= 5660 2843
+ 51 5659
+ 4792 5662
= 5663 2848
imp 5661 5664
imp 447 5665
+ 451 3548
+ 4797 5667
= 5668 8
+ 51 5667
+ 4800 5670
= 5671 476
imp 5669 5672
imp 447 5673
all 5674
+ 468 3561
+ 4806 5676
= 5677 8
+ 51 5676
+ 4809 5679
= 5680 213
imp 5678 5681
imp 481 5682
all 5683
all 5684
spec 4829 5654 4830
spec 5685 54 5686
spec 5675 2820 5687
spec 5666 0 5688
mp 447 5689 539
+ 4634 3527
= 5691 2819
+ 4640 3536
= 5693 2842
+ 55 3536
+ 4840 5695
= 5696 2915
imp 5694 5697
imp 544 5698
+ 4649 3548
= 5700 8
+ 55 3548
+ 4847 5702
= 5703 476
imp 5701 5704
imp 544 5705
all 5706
+ 4660 3561
= 5708 8
+ 55 3561
+ 4855 5710
= 5711 213
imp 5709 5712
imp 563 5713
all 5714
all 5715
spec 4871 3527 4872
spec 5716 54 5717
spec 5707 2819 5718
spec 5699 8 5719
mp 544 5720 612
+ 1947 467
= 5722 2818
+ 1957 484
= 5724 2841
+ 1960 710
= 5726 2961
imp 5725 5727
imp 447 5728
+ 1968 500
= 5730 8
+ 1971 718
= 5732 476
imp 5731 5733
imp 447 5734
all 5735
+ 4659 3143
= 5737 8
+ 4732 3647
= 5739 213
imp 5738 5740
imp 481 5741
all 5742
all 5743
spec 4907 467 4908
spec 5744 54 5745
spec 5736 2818 5746
spec 5729 20 5747
mp 447 5748 539
+ 1178 466
= 5750 2817
+ 1188 483
= 5752 2840
+ 1995 566
= 5754 3006
imp 5753 5755
imp 447 5756
+ 1199 499
= 5758 8
+ 2002 576
= 5760 476
imp 5759 5761
imp 447 5762
all 5763
+ 2872 2867
= 5765 8
+ 4753 3280
= 5767 213
imp 5766 5768
imp 481 5769
all 5770
all 5771
spec 4943 466 4944
spec 5772 54 5773
spec 5764 2817 5774
spec 5757 96 5775
mp 447 5776 539
+ 617 614
= 5778 3047
imp 3045 5779
imp 447 5780
= 5778 476
imp 3051 5782
imp 447 5783
all 5784
= 5778 213
imp 3051 5786
imp 481 5787
all 5788
all 5789
spec 1278 54 1279
spec 5790 54 5791
spec 5785 2816 5792
spec 5781 111 5793
mp 447 5794 539
mp 3045 5795 3074
mp 5751 5777 5796
mp 5723 5749 5797
mp 5692 5721 5798
mp 5658 5690 5799
= 9 5655
= 5598 4960
imp 1819 5802
imp 4959 5803
= 5611 11
imp 3525 5805
imp 4964 5806
all 5807
spec 4975 9 4976
spec 5808 4785 5809
spec 5804 5655 5810
mp 4957 5811 5409
+ 3529 3340
+ 3528 3339
= 5814 5654
+ 3537 3346
= 5816 5659
+ 3542 3350
= 5818 5662
imp 5817 5819
imp 735 5820
+ 3549 3358
= 5822 8
+ 3554 3362
= 5824 747
imp 5823 5825
imp 735 5826
all 5827
+ 3562 3371
= 5829 8
+ 3567 3375
= 5831 213
imp 5830 5832
imp 752 5833
all 5834
all 5835
spec 3586 3339 3587
spec 5836 1 5837
spec 5828 5654 5838
spec 5821 0 5839
mp 735 5840 783
+ 3527 3338
= 5842 3527
+ 3536 3345
= 5844 3536
+ 3597 3404
= 5846 5695
imp 5845 5847
imp 544 5848
+ 3548 3357
= 5850 8
+ 3605 3412
= 5852 476
imp 5851 5853
imp 544 5854
all 5855
+ 3561 3370
= 5857 8
+ 3614 3421
= 5859 213
imp 5858 5860
imp 563 5861
all 5862
all 5863
spec 4708 3338 4709
spec 5864 54 5865
spec 5856 3527 5866
spec 5849 8 5867
mp 544 5868 612
+ 710 1961
= 5870 710
imp 3443 5871
imp 735 5872
+ 718 3450
= 5874 747
imp 3449 5875
imp 735 5876
all 5877
+ 3647 3458
= 5879 213
imp 3457 5880
imp 752 5881
all 5882
all 5883
spec 4017 696 4018
spec 5884 1 5885
spec 5878 467 5886
spec 5873 20 5887
mp 735 5888 783
mp 3442 5889 3499
mp 5843 5869 5890
mp 5815 5841 5891
= 824 3676
imp 183 5893
imp 3675 5894
spec 1855 3529 1856
spec 5895 3340 5896
mp 3673 5897 3717
mp 3503 5898 3834
subst 1820 5813 5655 5892 5899
subst 1819 676 5655 5900 1862
mp 5801 5812 5901
subst 5653 5656 2821 5800 5902
refl 5642
law 5904
subst 5652 5642 2821 5903 5905
= 5643 2821
= 5590 4607
= 5650 4609
imp 2022 5909
imp 5908 5910
= 5609 8
+ 5609 1
= 5913 11
imp 2022 5914
imp 5912 5915
all 5916
= 5629 8
+ 5629 20
= 5919 11
imp 183 5920
imp 5918 5921
all 5922
all 5923
spec 190 5643 353
spec 5924 1 5925
spec 5917 2821 5926
spec 5911 4387 5927
= 5590 0
+ 54 5596
+ 54 5589
= 5931 0
= 5596 4636
= 5589 0
= 5931 3676
imp 5934 5935
imp 3675 5936
= 5608 0
+ 54 5608
= 5939 11
imp 5938 5940
imp 823 5941
all 5942
spec 829 5596 830
spec 5943 3529 5944
spec 5937 4636 5945
mp 3673 5946 3717
+ 2827 3909
+ 2826 3908
= 5949 4635
+ 2836 3914
= 5951 4641
+ 2845 3917
= 5953 4644
imp 5952 5954
imp 544 5955
+ 2854 3923
= 5957 8
+ 2859 3926
= 5959 476
imp 5958 5960
imp 544 5961
all 5962
+ 2870 3935
= 5964 8
+ 2878 3938
= 5966 213
imp 5965 5967
imp 563 5968
all 5969
all 5970
spec 2901 3908 2902
spec 5971 54 5972
spec 5963 4635 5973
spec 5956 0 5974
mp 544 5975 612
+ 2825 3907
= 5977 4634
+ 2835 3913
= 5979 4640
+ 2912 3962
= 5981 4680
imp 5980 5982
imp 447 5983
+ 2853 3922
= 5985 8
+ 2921 3969
= 5987 476
imp 5986 5988
imp 447 5989
all 5990
+ 2869 3934
= 5992 8
+ 2930 3977
= 5994 213
imp 5993 5995
imp 481 5996
all 5997
all 5998
spec 2947 3907 2948
spec 5999 54 6000
spec 5991 4634 6001
spec 5984 8 6002
mp 447 6003 539
+ 2824 934
= 6005 1947
+ 2834 945
= 6007 1957
+ 2958 949
= 6009 1960
imp 6008 6010
imp 447 6011
+ 2852 959
= 6013 8
+ 2967 962
= 6015 476
imp 6014 6016
imp 447 6017
all 6018
+ 2868 3933
= 6020 8
+ 2976 4004
= 6022 213
imp 6021 6023
imp 481 6024
all 6025
all 6026
spec 2993 934 2994
spec 6027 54 6028
spec 6019 1947 6029
spec 6012 20 6030
mp 447 6031 539
+ 3004 997
= 6033 1995
imp 4025 6034
imp 447 6035
+ 3012 1007
= 6037 476
imp 4030 6038
imp 447 6039
all 6040
+ 3020 4038
= 6042 213
imp 4037 6043
imp 481 6044
all 6045
all 6046
spec 3037 469 3038
spec 6047 54 6048
spec 6041 1178 6049
spec 6036 96 6050
mp 447 6051 539
mp 4024 6052 4052
mp 6006 6032 6053
mp 5978 6004 6054
mp 5950 5976 6055
= 5589 3085
imp 4058 6057
imp 3083 6058
= 5608 11
imp 4062 6060
imp 3089 6061
all 6062
spec 3103 112 3104
spec 6063 2827 6064
spec 6059 3909 6065
mp 3081 6066 3902
mp 4057 6067 4377
subst 5934 5948 4636 6056 6068
mp 5933 5947 6069
subst 5932 4637 2821 4768 6070
spec 193 5596 353
subst 5929 5930 2821 6071 6072
mp 5907 5928 6073
mp 4605 6074 5437
subst 5651 4388 2821 4604 6075
subst 5651 2821 5642 5906 6076
mp 5648 5649 6077
intro 6078
mp 5607 5646 6079
+ 2742 0
= 6081 2753
imp 6082 83
all 6083
imp 6084 83
+ 2764 0
= 6086 2769
imp 6087 83
all 6088
imp 6089 83
+ 2769 8
= 5616 6091
imp 6092 83
all 6093
imp 6094 83
imp 1570 6095
imp 6090 6096
+ 2789 0
= 6098 3096
imp 6099 83
all 6100
imp 6101 83
+ 4970 0
+ 3096 8
= 6103 6104
imp 6105 83
all 6106
imp 6107 83
imp 92 6108
imp 6102 6109
all 6110
+ 2886 2786
+ 5475 111
+ 6112 6113
+ 6114 0
= 6115 96
imp 6116 83
all 6117
imp 6118 83
+ 6114 20
+ 6120 0
= 6121 119
imp 6122 83
all 6123
imp 6124 83
imp 92 6125
imp 6119 6126
all 6127
all 6128
spec 128 2750 353
spec 6129 2804 6130
spec 6111 9 6131
spec 6097 112 6132
+ 283 0
= 6134 111
imp 6135 83
all 6136
imp 6137 83
+ 284 0
= 6139 665
imp 6140 83
all 6141
imp 6142 83
+ 204 0
= 6144 2768
imp 6145 83
all 6146
imp 6147 83
= 1509 8
imp 6149 83
all 6150
imp 6151 83
+ 2768 8
= 6086 6153
imp 6154 83
all 6155
imp 6156 83
imp 6152 6157
imp 6148 6158
+ 2787 0
= 6160 3095
imp 6161 83
all 6162
imp 6163 83
+ 5186 0
+ 3095 8
= 6165 6166
imp 6167 83
all 6168
imp 6169 83
imp 92 6170
imp 6164 6171
all 6172
+ 6112 0
= 6174 96
imp 6175 83
all 6176
imp 6177 83
+ 6112 20
+ 6179 0
= 6180 119
imp 6181 83
all 6182
imp 6183 83
imp 92 6184
imp 6178 6185
all 6186
all 6187
spec 128 206 353
spec 6188 270 6189
spec 6173 131 6190
spec 6159 96 6191
= 206 270
= 6144 8
imp 6194 83
all 6195
imp 6196 83
imp 5196 6197
spec 94 206 353
spec 6198 270 6199
= 0 665
refl 270
law 6202
subst 6201 270 206 353 6203
mp 6193 6200 6204
mp 6143 6192 6205
imp 5174 6152
spec 94 131 353
spec 6207 96 6208
mp 272 6209 353
mp 6138 6206 6210
mp 6085 6133 6211
mp 5583 6212 353
mp 5603 6080 6213
mp 5595 5597 6214
intro 6215
mp 5584 5588 6216
mp 2707 5579 6217
intro 6218
intro 6219
gen 6220
gen 6221
gen 6222
gen 6223
gen 6224
mp 280 353 6225
spec 2717 0 2718
spec 226 0 353
spec 225 8 6228
+ 111 204
+ 6230 283
+ 6231 20
s 6232
+ 6233 0
= 6234 6232
imp 6235 83
all 6236
imp 6237 83
+ 96 284
+ 6239 131
+ 6240 8
spec 143 6241 353
+ 405 1508
+ 6243 202
+ 6244 9
+ 6245 0
= 6246 6232
imp 6247 83
all 6248
imp 6249 83
= 6234 6245
imp 6251 83
all 6252
imp 6253 83
+ 203 2787
+ 6255 1508
+ 6256 96
s 6257
+ 6258 0
+ 202 111
+ 6260 2788
+ 6261 2786
+ 6262 130
= 6259 6263
imp 6264 83
all 6265
imp 6266 83
+ 6263 0
= 6268 8
imp 6269 83
all 6270
imp 6271 83
= 6259 8
imp 6273 83
all 6274
imp 6275 83
imp 6272 6276
imp 6267 6277
+ 202 6112
+ 6279 2788
+ 6280 111
s 6281
+ 6282 0
= 6283 20
imp 6284 83
all 6285
imp 6286 83
= 6283 8
imp 6288 83
all 6289
imp 6290 83
imp 92 6291
imp 6287 6292
all 6293
+ 117 283
+ 6295 203
+ 6296 147
s 6241
spec 109 6298 353
spec 6294 6297 6299
spec 6278 6241 6300
+ 6298 1
= 6302 6297
spec 6252 1 353
+ 6233 1
= 6305 0
+ 55 4607
= 0 6245
= 6245 0
+ 429 4641
+ 51 6310
+ 55 3674
+ 6311 6312
+ 6310 3674
= 6314 4607
+ 430 4650
+ 195 3549
+ 6316 6317
+ 430 4401
= 6318 6319
+ 51 6316
+ 55 6317
+ 6321 6322
+ 55 6319
= 6323 6324
imp 6320 6325
imp 544 6326
+ 451 4661
+ 448 3562
+ 6328 6329
= 6330 8
+ 51 6328
+ 55 6329
+ 6332 6333
= 6334 476
imp 6331 6335
imp 544 6336
all 6337
+ 485 4818
+ 468 6339
+ 465 3576
+ 6340 6341
= 6342 8
+ 51 6340
+ 55 6341
+ 6344 6345
= 6346 213
imp 6343 6347
imp 563 6348
all 6349
all 6350
v n9
* 54 6352
+ 6353 54
+ 4108 6354
+ 2871 6355
+ 957 6356
+ 485 6357
+ 6358 96
= 6359 8
+ 51 6358
+ 6361 577
= 6362 213
imp 6360 6363
imp 563 6364
all 6365
all 6366
all 6367
spec 593 6310 606
spec 6368 3674 6369
spec 6351 54 6370
spec 6338 4607 6371
spec 6327 0 6372
mp 544 6373 612
+ 4641 3537
= 6375 2843
+ 4650 3549
= 6377 4401
+ 4653 3554
= 6379 4404
imp 6378 6380
imp 447 6381
+ 4661 3562
= 6383 8
+ 4664 3567
= 6385 476
imp 6384 6386
imp 447 6387
all 6388
+ 6339 3576
= 6390 8
+ 55 6339
+ 6392 3579
= 6393 213
imp 6391 6394
imp 481 6395
all 6396
all 6397
+ 6357 96
= 6399 8
+ 55 6357
+ 6401 504
= 6402 213
imp 6400 6403
imp 481 6404
all 6405
all 6406
all 6407
spec 520 4641 533
spec 6408 3537 6409
spec 6398 54 6410
spec 6389 2843 6411
spec 6382 8 6412
mp 447 6413 539
= 5700 4400
+ 4687 3605
= 6416 4455
imp 6415 6417
imp 447 6418
+ 4695 3614
= 6420 476
imp 5709 6421
imp 447 6422
all 6423
+ 4818 3575
= 6425 8
+ 55 4818
+ 6427 3624
= 6428 213
imp 6426 6429
imp 481 6430
all 6431
all 6432
+ 6356 96
= 6434 8
+ 55 6356
+ 6436 504
= 6437 213
imp 6435 6438
imp 481 6439
all 6440
all 6441
all 6442
spec 520 4640 533
spec 6443 3536 6444
spec 6433 54 6445
spec 6424 2842 6446
spec 6419 20 6447
mp 447 6448 539
= 5730 4399
= 5732 4496
imp 6450 6451
imp 447 6452
= 5739 476
imp 5738 6454
imp 447 6455
all 6456
+ 4817 3160
= 6458 8
+ 4900 3655
= 6460 213
imp 6459 6461
imp 481 6462
all 6463
all 6464
+ 6355 96
= 6466 8
+ 55 6355
+ 6468 504
= 6469 213
imp 6467 6470
imp 481 6471
all 6472
all 6473
all 6474
spec 520 1957 533
spec 6475 484 6476
spec 6465 54 6477
spec 6457 2841 6478
spec 6453 96 6479
mp 447 6480 539
= 5758 4398
= 5760 4537
imp 6482 6483
imp 447 6484
= 5767 476
imp 5766 6486
imp 447 6487
all 6488
+ 4816 2888
= 6490 8
+ 4936 3288
= 6492 213
imp 6491 6493
imp 481 6494
all 6495
all 6496
+ 6354 96
= 6498 8
+ 55 6354
+ 6500 504
= 6501 213
imp 6499 6502
imp 481 6503
all 6504
all 6505
all 6506
spec 520 1188 533
spec 6507 483 6508
spec 6497 54 6509
spec 6489 2840 6510
spec 6485 111 6511
mp 447 6512 539
spec 5781 203 5793
mp 447 6514 539
mp 3045 6515 3074
mp 5753 6513 6516
mp 5725 6481 6517
mp 5694 6449 6518
mp 6376 6414 6519
mp 6315 6374 6520
= 147 6312
= 6296 6311
+ 436 6316
= 6244 6524
+ 6524 0
= 6245 6526
imp 675 6527
imp 6525 6528
= 6262 8
= 6263 11
imp 1819 6531
imp 6530 6532
all 6533
+ 2786 203
+ 6535 6113
+ 6536 2886
= 6537 8
+ 6537 20
= 6539 11
imp 183 6540
imp 6538 6541
all 6542
all 6543
spec 190 6296 353
spec 6544 147 6545
spec 6534 6311 6546
spec 6529 6312 6547
= 6244 0
+ 429 2836
+ 51 6550
+ 51 4253
+ 6551 6552
+ 6550 4253
= 6554 6310
+ 430 2854
+ 195 3923
+ 6556 6557
= 6558 6316
+ 51 6556
+ 51 6557
+ 6560 6561
= 6562 6321
imp 6559 6563
imp 735 6564
+ 451 2870
+ 448 3935
+ 6566 6567
= 6568 8
+ 51 6566
+ 51 6567
+ 6570 6571
= 6572 747
imp 6569 6573
imp 735 6574
all 6575
+ 468 2891
+ 465 4112
+ 6577 6578
= 6579 8
+ 51 6577
+ 51 6578
+ 6581 6582
= 6583 213
imp 6580 6584
imp 752 6585
all 6586
all 6587
* 1 6352
+ 6589 54
+ 4108 6590
+ 2871 6591
+ 957 6592
+ 485 6593
+ 6594 96
= 6595 8
+ 51 6594
+ 6597 504
= 6598 213
imp 6596 6599
imp 752 6600
all 6601
all 6602
all 6603
spec 776 6550 777
spec 6604 4253 6605
spec 6588 1 6606
spec 6576 6310 6607
spec 6565 0 6608
mp 735 6609 783
= 5957 4650
+ 55 2854
+ 6612 4090
= 6613 4653
imp 6611 6614
imp 447 6615
+ 55 2870
+ 6617 4100
= 6618 476
imp 5965 6619
imp 447 6620
all 6621
+ 2891 4112
= 6623 8
+ 55 2891
+ 6625 4115
= 6626 213
imp 6624 6627
imp 481 6628
all 6629
all 6630
+ 6593 96
= 6632 8
+ 55 6593
+ 6634 504
= 6635 213
imp 6633 6636
imp 481 6637
all 6638
all 6639
all 6640
spec 520 2836 533
spec 6641 3914 6642
spec 6631 54 6643
spec 6622 4641 6644
spec 6616 8 6645
mp 447 6646 539
= 5985 4649
= 5987 4687
imp 6648 6649
imp 447 6650
= 5994 476
imp 5993 6652
imp 447 6653
all 6654
+ 2890 4111
= 6656 8
+ 2940 4157
= 6658 213
imp 6657 6659
imp 481 6660
all 6661
all 6662
+ 6592 96
= 6664 8
+ 55 6592
+ 6666 504
= 6667 213
imp 6665 6668
imp 481 6669
all 6670
all 6671
all 6672
spec 520 2835 533
spec 6673 3913 6674
spec 6663 54 6675
spec 6655 4640 6676
spec 6651 20 6677
mp 447 6678 539
= 6013 1968
= 6015 1971
imp 6680 6681
imp 447 6682
= 6022 476
imp 6021 6684
imp 447 6685
all 6686
+ 2889 4110
= 6688 8
+ 2986 4194
= 6690 213
imp 6689 6691
imp 481 6692
all 6693
all 6694
+ 6591 96
= 6696 8
+ 55 6591
+ 6698 504
= 6699 213
imp 6697 6700
imp 481 6701
all 6702
all 6703
all 6704
spec 520 2834 533
spec 6705 945 6706
spec 6695 54 6707
spec 6687 1957 6708
spec 6683 96 6709
mp 447 6710 539
= 4029 1199
= 6037 2002
imp 6712 6713
imp 447 6714
= 6042 476
imp 4037 6716
imp 447 6717
all 6718
+ 2888 4109
= 6720 8
+ 3030 4230
= 6722 213
imp 6721 6723
imp 481 6724
all 6725
all 6726
+ 6590 96
= 6728 8
+ 55 6590
+ 6730 504
= 6731 213
imp 6729 6732
imp 481 6733
all 6734
all 6735
all 6736
spec 520 483 533
spec 6737 486 6738
spec 6727 54 6739
spec 6719 1188 6740
spec 6715 111 6741
mp 447 6742 539
spec 620 203 643
mp 544 6744 612
mp 447 6745 539
mp 4025 6743 6746
mp 6008 6711 6747
mp 5980 6679 6748
mp 5952 6647 6749
mp 6555 6610 6750
= 203 6552
= 6295 6551
+ 436 6556
= 6243 6754
= 202 0
+ 6754 0
= 6244 6757
imp 6756 6758
imp 6755 6759
= 6261 8
= 2786 0
= 6262 11
imp 6762 6763
imp 6761 6764
all 6765
= 6536 8
+ 6536 20
= 6768 11
imp 183 6769
imp 6767 6770
all 6771
all 6772
spec 190 6295 353
spec 6773 203 6774
spec 6766 6551 6775
spec 6760 6552 6776
= 6243 0
+ 430 3120
+ 436 6779
+ 51 6780
+ 429 3344
+ 51 6782
+ 6781 6783
+ 6780 6782
= 6785 6550
+ 451 3132
+ 195 6787
+ 430 3355
+ 6788 6789
= 6790 6556
+ 51 6788
+ 51 6789
+ 6792 6793
= 6794 6560
imp 6791 6795
imp 735 6796
+ 468 3148
+ 448 6798
+ 451 3368
+ 6799 6800
= 6801 8
+ 51 6799
+ 51 6800
+ 6803 6804
= 6805 747
imp 6802 6806
imp 735 6807
all 6808
+ 2887 1
+ 2871 6810
+ 498 6811
+ 485 6812
+ 465 6813
+ 468 3382
+ 6814 6815
= 6816 8
+ 51 6814
+ 51 6815
+ 6818 6819
= 6820 213
imp 6817 6821
imp 752 6822
all 6823
all 6824
+ 6589 1
+ 4108 6826
+ 2866 6827
+ 957 6828
+ 482 6829
+ 6830 96
= 6831 8
+ 51 6830
+ 6833 504
= 6834 213
imp 6832 6835
imp 752 6836
all 6837
all 6838
all 6839
spec 776 6780 777
spec 6840 6782 6841
spec 6825 1 6842
spec 6809 6550 6843
spec 6797 0 6844
mp 735 6845 783
+ 6779 3344
= 6847 2836
+ 6787 3355
= 6849 2854
+ 51 6787
+ 6851 5004
= 6852 6612
imp 6850 6853
imp 544 6854
+ 6798 3368
= 6856 8
+ 51 6798
+ 6858 5016
= 6859 476
imp 6857 6860
imp 544 6861
all 6862
+ 6813 3382
= 6864 8
+ 51 6813
+ 55 3382
+ 6866 6867
= 6868 213
imp 6865 6869
imp 563 6870
all 6871
all 6872
+ 6829 96
= 6874 8
+ 51 6829
+ 6876 577
= 6877 213
imp 6875 6878
imp 563 6879
all 6880
all 6881
all 6882
spec 593 6779 606
spec 6883 3344 6884
spec 6873 54 6885
spec 6863 2836 6886
spec 6855 8 6887
mp 544 6888 612
+ 3120 3118
= 6890 2835
+ 3132 3130
= 6892 2853
+ 55 3132
+ 6894 3411
= 6895 2921
imp 6893 6896
imp 447 6897
+ 3148 3144
= 6899 8
+ 55 3148
+ 6901 3420
= 6902 476
imp 6900 6903
imp 447 6904
all 6905
+ 6812 3161
= 6907 8
+ 55 6812
+ 6909 3428
= 6910 213
imp 6908 6911
imp 481 6912
all 6913
all 6914
+ 6828 96
= 6916 8
+ 55 6828
+ 6918 504
= 6919 213
imp 6917 6920
imp 481 6921
all 6922
all 6923
all 6924
spec 520 3120 533
spec 6925 3118 6926
spec 6915 54 6927
spec 6906 2835 6928
spec 6898 20 6929
mp 447 6930 539
+ 946 484
= 6932 2834
+ 2114 500
= 6934 2852
+ 2117 503
= 6936 2967
imp 6935 6937
imp 544 6938
+ 3147 3143
= 6940 8
+ 3242 3241
= 6942 476
imp 6941 6943
imp 544 6944
all 6945
+ 6811 3160
= 6947 8
+ 51 6811
+ 6949 3251
= 6950 213
imp 6948 6951
imp 563 6952
all 6953
all 6954
+ 6827 96
= 6956 8
+ 51 6827
+ 6958 577
= 6959 213
imp 6957 6960
imp 563 6961
all 6962
all 6963
all 6964
spec 593 946 606
spec 6965 484 6966
spec 6955 54 6967
spec 6946 2834 6968
spec 6939 96 6969
mp 544 6970 612
+ 706 483
= 6972 483
+ 2113 499
= 6974 499
+ 2156 576
= 6976 3012
imp 6975 6977
imp 447 6978
+ 3146 2867
= 6980 8
+ 3281 3280
= 6982 476
imp 6981 6983
imp 447 6984
all 6985
+ 6810 2888
= 6987 8
+ 55 6810
+ 6989 3288
= 6990 213
imp 6988 6991
imp 481 6992
all 6993
all 6994
+ 6826 96
= 6996 8
+ 55 6826
+ 6998 504
= 6999 213
imp 6997 7000
imp 481 7001
all 7002
all 7003
all 7004
spec 520 706 533
spec 7005 483 7006
spec 6995 54 7007
spec 6986 483 7008
spec 6979 111 7009
mp 447 7010 539
+ 785 614
= 7012 614
imp 544 7013
imp 735 7014
= 7012 747
imp 2381 7016
imp 735 7017
all 7018
= 7012 213
imp 2381 7020
imp 752 7021
all 7022
all 7023
+ 785 504
= 7025 213
imp 1036 7026
imp 752 7027
all 7028
all 7029
all 7030
spec 776 1 777
spec 7031 54 7032
spec 7024 1 7033
spec 7019 54 7034
spec 7015 203 7035
mp 735 7036 783
mp 544 7037 612
mp 6973 7011 7038
mp 6933 6971 7039
mp 6891 6931 7040
mp 6848 6889 7041
mp 6786 6846 7042
= 283 6783
= 117 6781
+ 436 6788
= 405 7046
+ 7046 0
= 6243 7048
imp 5180 7049
imp 7047 7050
= 6260 8
= 2788 0
= 6261 11
imp 7053 7054
imp 7052 7055
all 7056
= 6535 8
+ 6535 20
= 7059 11
imp 183 7060
imp 7058 7061
all 7062
all 7063
spec 190 117 353
spec 7064 283 7065
spec 7057 6781 7066
spec 7051 6783 7067
= 405 0
+ 51 3838
+ 51 3791
+ 7070 7071
+ 3838 3791
= 7073 6780
+ 195 3133
+ 195 3358
+ 7075 7076
= 7077 6788
+ 51 7075
+ 51 7076
+ 7079 7080
= 7081 6792
imp 7078 7082
imp 735 7083
+ 448 3149
+ 448 3371
+ 7085 7086
= 7087 8
+ 51 7085
+ 51 7086
+ 7089 7090
= 7091 747
imp 7088 7092
imp 735 7093
all 7094
+ 482 6812
+ 465 7096
+ 2866 6810
+ 498 7098
+ 485 7099
+ 465 7100
+ 7097 7101
= 7102 8
+ 51 7097
+ 51 7101
+ 7104 7105
= 7106 213
imp 7103 7107
imp 752 7108
all 7109
all 7110
+ 498 6828
+ 482 7112
+ 7113 96
= 7114 8
+ 51 7113
+ 7116 504
= 7117 213
imp 7115 7118
imp 752 7119
all 7120
all 7121
all 7122
spec 776 3838 777
spec 7123 3791 7124
spec 7111 1 7125
spec 7095 6780 7126
spec 7084 0 7127
mp 735 7128 783
+ 3121 3346
= 7130 6779
+ 3133 3358
= 7132 6787
+ 3137 3362
= 7134 6851
imp 7133 7135
imp 735 7136
+ 3149 3371
= 7138 8
+ 3153 3375
= 7140 747
imp 7139 7141
imp 735 7142
all 7143
+ 7096 7100
= 7145 8
+ 51 7096
+ 51 7100
+ 7147 7148
= 7149 213
imp 7146 7150
imp 752 7151
all 7152
all 7153
+ 7112 96
= 7155 8
+ 51 7112
+ 7157 504
= 7158 213
imp 7156 7159
imp 752 7160
all 7161
all 7162
all 7163
spec 776 3121 777
spec 7164 3346 7165
spec 7154 1 7166
spec 7144 6779 7167
spec 7137 8 7168
mp 735 7169 783
+ 3120 3345
= 7171 3120
+ 3132 3357
= 7173 3132
+ 3192 3412
= 7175 6894
imp 7174 7176
imp 544 7177
+ 3148 3370
= 7179 8
+ 3201 3421
= 7181 476
imp 7180 7182
imp 544 7183
all 7184
+ 6812 7099
= 7186 8
+ 51 6812
+ 55 7099
+ 7188 7189
= 7190 213
imp 7187 7191
imp 563 7192
all 7193
all 7194
+ 51 6828
+ 7196 577
= 7197 213
imp 6917 7198
imp 563 7199
all 7200
all 7201
all 7202
spec 593 3120 606
spec 7203 3345 7204
spec 7195 54 7205
spec 7185 3120 7206
spec 7178 20 7207
mp 544 7208 612
+ 946 707
= 7210 946
+ 2114 3356
= 7212 2114
+ 2117 3450
= 7214 2117
imp 7213 7215
imp 735 7216
+ 3147 3369
= 7218 8
+ 3242 3458
= 7220 747
imp 7219 7221
imp 735 7222
all 7223
+ 6811 7098
= 7225 8
+ 51 7098
+ 6949 7227
= 7228 213
imp 7226 7229
imp 752 7230
all 7231
all 7232
+ 6958 504
= 7234 213
imp 6957 7235
imp 752 7236
all 7237
all 7238
all 7239
spec 776 946 777
spec 7240 707 7241
spec 7233 1 7242
spec 7224 946 7243
spec 7217 96 7244
mp 735 7245 783
+ 706 706
= 7247 706
+ 2113 2113
= 7249 2113
+ 2156 3473
= 7251 2156
imp 7250 7252
imp 447 7253
+ 3146 3146
= 7255 8
+ 3281 3479
= 7257 476
imp 7256 7258
imp 447 7259
all 7260
+ 6810 6810
= 7262 8
+ 51 6810
+ 6989 7264
= 7265 213
imp 7263 7266
imp 481 7267
all 7268
all 7269
spec 7005 706 7006
spec 7270 54 7271
spec 7261 706 7272
spec 7254 111 7273
mp 447 7274 539
+ 785 785
= 7276 785
imp 735 7277
imp 735 7278
= 7276 747
imp 1025 7280
imp 735 7281
all 7282
= 7276 213
imp 1025 7284
imp 752 7285
all 7286
all 7287
spec 7031 1 7032
spec 7288 1 7289
spec 7283 1 7290
spec 7279 203 7291
mp 735 7292 783
mp 735 7293 783
mp 7248 7275 7294
mp 7211 7246 7295
mp 7172 7209 7296
mp 7131 7170 7297
mp 7074 7129 7298
= 20 7071
= 111 7070
+ 436 7075
= 203 7302
+ 7302 0
= 405 7304
imp 1062 7305
imp 7303 7306
= 6260 11
imp 3313 7308
imp 4259 7309
all 7310
spec 4270 20 4271
spec 7311 7070 7312
spec 7307 7071 7313
= 0 7302
= 7302 0
+ 1 3838
+ 1 7075
= 7318 5
= 7075 0
+ 1 3133
= 7321 5
= 3133 0
+ 1 3132
= 7324 5
= 3132 0
+ 1 2114
= 7327 5
= 2114 0
+ 203 2113
= 7330 2599
= 2113 0
= 2113 2
spec 52 203 353
refl 706
law 7335
subst 7333 482 1 7334 7336
subst 7332 734 1 878 7337
refl 3858
law 7339
subst 7331 706 1 7338 7340
+ 0 2113
= 2114 7342
refl 946
law 7344
subst 7343 468 111 4299 7345
subst 7329 3858 4295 7341 7346
subst 7329 4295 111 4297 7347
refl 3851
law 7349
subst 7328 946 111 7348 7350
+ 0 2114
= 3132 7352
refl 3120
law 7354
subst 7353 448 1 3749 7355
subst 7326 3851 4277 7351 7356
subst 7326 4277 111 4278 7357
refl 3847
law 7359
subst 7325 3120 111 7358 7360
+ 0 3132
= 3133 7362
refl 3121
law 7364
subst 7363 195 1 884 7365
subst 7323 3847 4277 7361 7366
subst 7323 4277 111 4278 7367
refl 3843
law 7369
subst 7322 3121 111 7368 7370
+ 0 3133
= 7075 7372
refl 3838
law 7374
subst 7373 436 1 894 7375
subst 7320 3843 4277 7371 7376
subst 7320 4277 111 4278 7377
refl 7317
law 7379
subst 7319 3838 111 7378 7380
+ 0 7075
= 7302 7382
refl 7070
law 7384
subst 7383 51 1 1114 7385
subst 7316 7317 4277 7381 7386
subst 7316 4277 111 4278 7387
subst 7315 7070 111 7388 7385
mp 7301 7314 7389
+ 436 7076
= 0 7391
= 7391 0
+ 1 3791
+ 1 7076
= 7395 5
= 7076 0
+ 1 3358
= 7398 5
= 3358 0
+ 96 3357
= 7401 97
= 3357 0
+ 1 3356
= 7404 5
= 3356 0
+ 1 2113
= 7407 5
refl 3735
law 7409
subst 7408 706 1 7338 7410
= 3356 7342
refl 707
law 7413
subst 7412 465 1 3739 7414
subst 7406 3735 734 7411 7415
subst 7406 734 1 878 7416
refl 3803
law 7418
subst 7405 707 1 7417 7419
+ 0 3356
= 3357 7421
refl 3345
law 7423
subst 7422 448 1 3749 7424
subst 7403 3803 734 7420 7425
subst 7403 734 1 878 7426
refl 3799
law 7428
subst 7402 3345 1 7427 7429
+ 0 3357
= 3358 7431
refl 3346
law 7433
subst 7432 430 20 1094 7434
subst 7400 3799 1090 7430 7435
subst 7400 1090 20 1092 7436
refl 3795
law 7438
subst 7399 3346 20 7437 7439
+ 0 3358
= 7076 7441
refl 3791
law 7443
subst 7442 436 1 894 7444
subst 7397 3795 1080 7440 7445
subst 7397 1080 20 1081 7446
refl 7394
law 7448
subst 7396 3791 20 7447 7449
+ 0 7076
= 7391 7451
refl 7071
law 7453
subst 7452 51 1 1114 7454
subst 7393 7394 1080 7450 7455
subst 7393 1080 20 1081 7456
subst 7392 7071 20 7457 7454
mp 7300 7390 7458
subst 7069 7072 6781 7299 7459
mp 7045 7068 7460
+ 51 3505
+ 51 4346
+ 7462 7463
+ 3505 4346
= 7465 6782
+ 195 3355
+ 430 4087
+ 7467 7468
= 7469 6789
+ 51 7467
+ 51 7468
+ 7471 7472
= 7473 6793
imp 7470 7474
imp 735 7475
+ 448 3368
+ 451 4097
+ 7477 7478
= 7479 8
+ 51 7477
+ 51 7478
+ 7481 7482
= 7483 747
imp 7480 7484
imp 735 7485
all 7486
+ 465 3382
+ 482 7099
+ 468 7489
+ 7488 7490
= 7491 8
+ 51 7488
+ 51 7490
+ 7493 7494
= 7495 213
imp 7492 7496
imp 752 7497
all 7498
all 7499
+ 2887 6590
+ 2871 7501
+ 498 7502
+ 482 7503
+ 7504 96
= 7505 8
+ 51 7504
+ 7507 504
= 7508 213
imp 7506 7509
imp 752 7510
all 7511
all 7512
all 7513
spec 776 3505 777
spec 7514 4346 7515
spec 7500 1 7516
spec 7487 6782 7517
spec 7476 0 7518
mp 735 7519 783
= 5341 3355
= 5343 5004
imp 7521 7522
imp 544 7523
= 5350 476
imp 5349 7525
imp 544 7526
all 7527
+ 3382 7489
= 7529 8
+ 55 7489
+ 3385 7531
= 7532 213
imp 7530 7533
imp 563 7534
all 7535
all 7536
+ 7503 96
= 7538 8
+ 51 7503
+ 7540 577
= 7541 213
imp 7539 7542
imp 563 7543
all 7544
all 7545
all 7546
spec 593 3344 606
spec 7547 4078 7548
spec 7537 54 7549
spec 7528 3344 7550
spec 7524 8 7551
mp 544 7552 612
= 3409 3130
= 5373 3411
imp 7554 7555
imp 735 7556
= 5378 747
imp 3419 7558
imp 735 7559
all 7560
+ 3161 7099
= 7562 8
+ 51 7099
+ 3428 7564
= 7565 213
imp 7563 7566
imp 752 7567
all 7568
all 7569
+ 7502 96
= 7571 8
+ 51 7502
+ 7573 504
= 7574 213
imp 7572 7575
imp 752 7576
all 7577
all 7578
all 7579
spec 776 3118 777
spec 7580 3345 7581
spec 7570 1 7582
spec 7561 3118 7583
spec 7557 20 7584
mp 735 7585 783
= 3448 500
= 3451 503
imp 7587 7588
imp 447 7589
= 3459 476
imp 3457 7591
imp 447 7592
all 7593
+ 3160 7098
= 7595 8
+ 3251 7227
= 7597 213
imp 7596 7598
imp 481 7599
all 7600
all 7601
+ 7501 96
= 7603 8
+ 55 7501
+ 7605 504
= 7606 213
imp 7604 7607
imp 481 7608
all 7609
all 7610
all 7611
spec 520 484 533
spec 7612 707 7613
spec 7602 54 7614
spec 7594 484 7615
spec 7590 96 7616
mp 447 7617 539
= 3271 499
= 3474 576
imp 7619 7620
imp 735 7621
= 3480 747
imp 3279 7623
imp 735 7624
all 7625
+ 2888 6810
= 7627 8
+ 3288 7264
= 7629 213
imp 7628 7630
imp 752 7631
all 7632
all 7633
+ 51 6590
+ 7635 504
= 7636 213
imp 6729 7637
imp 752 7638
all 7639
all 7640
all 7641
spec 776 483 777
spec 7642 706 7643
spec 7634 1 7644
spec 7626 483 7645
spec 7622 111 7646
mp 735 7647 783
spec 789 203 809
mp 735 7649 783
mp 447 7650 539
mp 3266 7648 7651
mp 3443 7618 7652
mp 3402 7586 7653
mp 5336 7553 7654
mp 7466 7520 7655
= 8 7463
= 282 7462
+ 436 7467
= 1502 7659
+ 7659 0
= 1508 7661
imp 183 7662
imp 7660 7663
= 2788 11
imp 1062 7665
imp 3515 7666
all 7667
= 5475 8
+ 5475 20
= 7670 11
imp 183 7671
imp 7669 7672
all 7673
all 7674
spec 190 282 353
spec 7675 8 7676
spec 7668 7462 7677
spec 7664 7463 7678
= 1502 0
= 3680 0
+ 51 3674
+ 51 3719
+ 7682 7683
+ 3674 3719
= 7685 3505
+ 195 3551
+ 6317 7687
= 7688 7467
+ 51 6317
+ 51 7687
+ 7690 7691
= 7692 7471
imp 7689 7693
imp 735 7694
+ 448 3564
+ 6329 7696
= 7697 8
+ 51 6329
+ 51 7696
+ 7699 7700
= 7701 747
imp 7698 7702
imp 735 7703
all 7704
+ 957 7098
+ 482 7706
+ 465 7707
+ 6341 7708
= 7709 8
+ 51 6341
+ 51 7708
+ 7711 7712
= 7713 213
imp 7710 7714
imp 752 7715
all 7716
all 7717
+ 2866 7501
+ 498 7719
+ 482 7720
+ 7721 96
= 7722 8
+ 51 7721
+ 7724 504
= 7725 213
imp 7723 7726
imp 752 7727
all 7728
all 7729
all 7730
spec 776 3674 777
spec 7731 3719 7732
spec 7718 1 7733
spec 7705 3505 7734
spec 7695 0 7735
mp 735 7736 783
= 3552 3355
= 3556 3361
imp 7738 7739
imp 735 7740
= 3569 747
imp 3566 7742
imp 735 7743
all 7744
+ 3576 7707
= 7746 8
+ 51 7707
+ 3579 7748
= 7749 213
imp 7747 7750
imp 752 7751
all 7752
all 7753
+ 7720 96
= 7755 8
+ 51 7720
+ 7757 504
= 7758 213
imp 7756 7759
imp 752 7760
all 7761
all 7762
all 7763
spec 776 3537 777
spec 7764 3539 7765
spec 7754 1 7766
spec 7745 3344 7767
spec 7741 8 7768
mp 735 7769 783
= 3603 3130
= 3607 3411
imp 7771 7772
imp 735 7773
= 3616 747
imp 3613 7775
imp 735 7776
all 7777
+ 3575 7706
= 7779 8
+ 51 7706
+ 3624 7781
= 7782 213
imp 7780 7783
imp 752 7784
all 7785
all 7786
+ 7719 96
= 7788 8
+ 51 7719
+ 7790 504
= 7791 213
imp 7789 7792
imp 752 7793
all 7794
all 7795
all 7796
spec 776 3536 777
spec 7797 3538 7798
spec 7787 1 7799
spec 7778 3118 7800
spec 7774 20 7801
mp 735 7802 783
= 3642 503
imp 7587 7804
imp 544 7805
= 3649 476
imp 3457 7807
imp 544 7808
all 7809
+ 55 7098
+ 3655 7811
= 7812 213
imp 7596 7813
imp 563 7814
all 7815
all 7816
+ 51 7501
+ 7818 577
= 7819 213
imp 7604 7820
imp 563 7821
all 7822
all 7823
all 7824
spec 593 484 606
spec 7825 707 7826
spec 7817 54 7827
spec 7810 484 7828
spec 7806 96 7829
mp 544 7830 612
mp 3443 7831 7652
mp 3596 7803 7832
mp 3541 7770 7833
mp 7686 7737 7834
= 96 7683
= 54 7682
+ 436 6317
= 54 7838
+ 7838 0
= 3680 7840
imp 3313 7841
imp 7839 7842
= 521 11
imp 3319 7844
imp 823 7845
all 7846
spec 829 96 830
spec 7847 7682 7848
spec 7843 7683 7849
spec 838 3674 840
= 54 3537
spec 844 3537 850
= 54 3536
spec 854 3536 860
= 54 484
spec 3696 484 3702
= 54 483
spec 3705 483 3711
= 54 3706
imp 835 7860
+ 2866 0
= 8 7862
imp 88 7863
all 7864
spec 200 203 353
spec 7865 54 7866
spec 7861 54 7867
mp 852 7868 863
mp 7858 7859 7869
mp 7856 7857 7870
mp 7854 7855 7871
mp 7852 7853 7872
mp 3675 7851 7873
mp 7837 7850 7874
+ 436 7687
= 0 7876
= 7876 0
+ 1 3719
+ 1 7687
= 7880 5
= 7687 0
+ 1 3551
= 7883 5
= 3551 0
+ 1 3550
= 7886 5
= 3550 0
+ 111 3356
= 7889 112
refl 3731
law 7891
subst 7890 707 1 7417 7892
= 3550 7421
refl 3538
law 7895
subst 7894 451 96 3864 7896
subst 7888 3731 3854 7893 7897
subst 7888 3854 96 3856 7898
refl 3727
law 7900
subst 7887 3538 96 7899 7901
+ 0 3550
= 3551 7903
refl 3539
law 7905
subst 7904 195 1 884 7906
subst 7885 3727 1035 7902 7907
subst 7885 1035 96 3841 7908
refl 3723
law 7910
subst 7884 3539 96 7909 7911
+ 0 3551
= 7687 7913
refl 3719
law 7915
subst 7914 436 1 894 7916
subst 7882 3723 1035 7912 7917
subst 7882 1035 96 3841 7918
refl 7879
law 7920
subst 7881 3719 96 7919 7921
+ 0 7687
= 7876 7923
refl 7683
law 7925
subst 7924 51 1 1114 7926
subst 7878 7879 1035 7922 7927
subst 7878 1035 96 3841 7928
subst 7877 7683 96 7929 7926
mp 7836 7875 7930
subst 7681 7684 7462 7835 7931
spec 193 96 353
subst 7680 631 7462 7932 7933
mp 7658 7679 7934
+ 436 7468
= 0 7936
= 7936 0
+ 1 4346
+ 1 7468
= 7940 5
= 7468 0
+ 20 4087
= 7943 28
= 4087 0
+ 1 3357
= 7946 5
refl 4354
law 7948
subst 7947 3345 1 7427 7949
= 4087 7431
refl 4078
law 7952
subst 7951 195 1 884 7953
subst 7945 4354 734 7950 7954
subst 7945 734 1 878 7955
refl 4350
law 7957
subst 7944 4078 1 7956 7958
+ 0 4087
= 7468 7960
refl 4346
law 7962
subst 7961 429 8 1141 7963
subst 7942 4350 1131 7959 7964
subst 7942 1131 8 1133 7965
refl 7939
law 7967
subst 7941 4346 8 7966 7968
+ 0 7468
= 7936 7970
refl 7463
law 7972
subst 7971 51 1 1114 7973
subst 7938 7939 1125 7969 7974
subst 7938 1125 8 1126 7975
subst 7937 7463 8 7976 7973
mp 7657 7935 7977
subst 5180 7464 6783 7656 7978
mp 7044 7461 7979
subst 6778 6784 6551 7043 7980
mp 6753 6777 7981
+ 436 6557
= 0 7983
= 7983 0
spec 6 203 353
+ 1 4253
+ 1 6557
= 7988 5
= 6557 0
+ 1 3923
= 7991 5
= 3923 0
+ 1 3922
= 7994 5
= 3922 0
+ 1 959
= 7997 5
= 959 0
+ 1 958
= 8000 5
= 958 0
+ 203 1
add0 203
law 8004
= 958 2
spec 56 203 353
refl 486
law 8008
subst 8006 485 203 8007 8009
subst 8002 8003 203 8005 8010
refl 4292
law 8012
subst 8001 486 203 8011 8013
+ 0 958
= 959 8015
refl 945
law 8017
subst 8016 465 1 3739 8018
subst 7999 4292 594 8014 8019
subst 7999 594 203 7986 8020
refl 4288
law 8022
subst 7998 945 203 8021 8023
+ 0 959
= 3922 8025
refl 3913
law 8027
subst 8026 448 1 3749 8028
subst 7996 4288 594 8024 8029
subst 7996 594 203 7986 8030
refl 4284
law 8032
subst 7995 3913 203 8031 8033
+ 0 3922
= 3923 8035
refl 3914
law 8037
subst 8036 195 1 884 8038
subst 7993 4284 594 8034 8039
subst 7993 594 203 7986 8040
refl 4280
law 8042
subst 7992 3914 203 8041 8043
+ 0 3923
= 6557 8045
refl 4253
law 8047
subst 8046 436 1 894 8048
subst 7990 4280 594 8044 8049
subst 7990 594 203 7986 8050
refl 7987
law 8052
subst 7989 4253 203 8051 8053
+ 0 6557
= 7983 8055
refl 6552
law 8057
subst 8056 51 1 1114 8058
subst 7985 7987 594 8054 8059
subst 7985 594 203 7986 8060
subst 7984 6552 203 8061 8058
mp 6752 7982 8062
subst 6549 6553 6311 6751 8063
mp 6523 6548 8064
+ 436 4078
+ 55 8066
+ 7682 8067
+ 3674 8066
= 8069 3674
+ 195 4087
+ 6317 8071
= 8072 6317
+ 55 8071
+ 7690 8074
= 8075 6322
imp 8073 8076
imp 544 8077
+ 448 4097
+ 6329 8079
= 8080 8
+ 55 8079
+ 7699 8082
= 8083 476
imp 8081 8084
imp 544 8085
all 8086
+ 465 7489
+ 6341 8088
= 8089 8
+ 55 8088
+ 7711 8091
= 8092 213
imp 8090 8093
imp 563 8094
all 8095
all 8096
+ 7724 577
= 8098 213
imp 7723 8099
imp 563 8100
all 8101
all 8102
all 8103
spec 593 3674 606
spec 8104 8066 8105
spec 8097 54 8106
spec 8087 3674 8107
spec 8078 0 8108
mp 544 8109 612
+ 3537 4078
= 8111 3537
+ 3549 4087
= 8113 3549
+ 3554 4405
= 8115 3554
imp 8114 8116
imp 735 8117
+ 3562 4097
= 8119 8
+ 3567 4418
= 8121 747
imp 8120 8122
imp 735 8123
all 8124
+ 3576 7489
= 8126 8
+ 51 7489
+ 3579 8128
= 8129 213
imp 8127 8130
imp 752 8131
all 8132
all 8133
spec 7764 4078 7765
spec 8134 1 8135
spec 8125 3537 8136
spec 8118 8 8137
mp 735 8138 783
= 5850 3548
+ 3605 4140
= 8141 3605
imp 8140 8142
imp 735 8143
+ 3614 4148
= 8145 747
imp 5858 8146
imp 735 8147
all 8148
+ 3575 7099
= 8150 8
+ 3624 7564
= 8152 213
imp 8151 8153
imp 752 8154
all 8155
all 8156
spec 7797 3345 7798
spec 8157 1 8158
spec 8149 3536 8159
spec 8144 20 8160
mp 735 8161 783
= 5874 718
imp 7587 8163
imp 735 8164
= 5879 747
imp 3457 8166
imp 735 8167
all 8168
+ 3655 7227
= 8170 213
imp 7596 8171
imp 752 8172
all 8173
all 8174
+ 7818 504
= 8176 213
imp 7604 8177
imp 752 8178
all 8179
all 8180
all 8181
spec 776 484 777
spec 8182 707 8183
spec 8175 1 8184
spec 8169 484 8185
spec 8165 96 8186
mp 735 8187 783
mp 3443 8188 7652
mp 5845 8162 8189
mp 8112 8139 8190
mp 8070 8110 8191
= 0 8067
= 676 7840
imp 88 8194
imp 7839 8195
spec 828 7682 831
spec 8196 8067 8197
mp 7837 8198 7874
+ 429 8071
= 0 8200
= 8200 0
+ 0 8066
+ 8 8071
= 8204 11
= 8071 0
+ 1 4078
+ 1 4087
= 8208 5
refl 8207
law 8210
subst 8209 4078 1 7956 8211
= 8071 7960
refl 8066
law 8214
subst 8213 436 1 894 8215
subst 8206 8207 734 8212 8216
subst 8206 734 1 878 8217
refl 8203
law 8219
subst 8205 8066 1 8218 8220
+ 0 8071
= 8200 8222
refl 8067
law 8224
subst 8223 55 0 905 8225
subst 8202 8203 2 8221 8226
subst 8202 2 0 872 8227
subst 8201 8067 0 8228 8225
mp 8193 8199 8229
subst 677 8068 6312 8192 8230
subst 675 192 6312 8231 914
mp 6522 8065 8232
subst 6309 6313 6307 6521 8233
refl 6297
law 8235
subst 6308 6297 6307 8234 8236
+ 51 8066
+ 6307 8238
+ 4607 8066
= 8240 4607
+ 6319 8071
= 8242 6319
+ 51 8071
+ 6324 8244
= 8245 6324
imp 8243 8246
imp 447 8247
+ 451 4414
+ 8249 8079
= 8250 8
+ 55 8249
+ 51 8079
+ 8252 8253
= 8254 476
imp 8251 8255
imp 447 8256
all 8257
+ 468 4428
+ 8259 8088
= 8260 8
+ 55 8259
+ 51 8088
+ 8262 8263
= 8264 213
imp 8261 8265
imp 481 8266
all 8267
all 8268
+ 6353 2816
+ 4108 8270
+ 2871 8271
+ 957 8272
+ 485 8273
+ 8274 96
= 8275 8
+ 55 8274
+ 8277 504
= 8278 213
imp 8276 8279
imp 481 8280
all 8281
all 8282
all 8283
spec 520 4607 533
spec 8284 8066 8285
spec 8269 54 8286
spec 8258 4607 8287
spec 8248 0 8288
mp 447 8289 539
= 4402 4401
= 4406 4404
imp 8291 8292
imp 447 8293
= 4419 476
imp 4416 8295
imp 447 8296
all 8297
+ 4428 7489
= 8299 8
+ 4431 8128
= 8301 213
imp 8300 8302
imp 481 8303
all 8304
all 8305
+ 8273 96
= 8307 8
+ 55 8273
+ 8309 504
= 8310 213
imp 8308 8311
imp 481 8312
all 8313
all 8314
all 8315
spec 520 2843 533
spec 8316 4078 8317
spec 8306 54 8318
spec 8298 2843 8319
spec 8294 8 8320
mp 447 8321 539
= 4453 4400
= 4456 4455
imp 8323 8324
imp 447 8325
= 4464 476
imp 4462 8327
imp 447 8328
all 8329
+ 4427 7099
= 8331 8
+ 4472 7564
= 8333 213
imp 8332 8334
imp 481 8335
all 8336
all 8337
+ 8272 96
= 8339 8
+ 55 8272
+ 8341 504
= 8342 213
imp 8340 8343
imp 481 8344
all 8345
all 8346
all 8347
spec 520 2842 533
spec 8348 3345 8349
spec 8338 54 8350
spec 8330 2842 8351
spec 8326 20 8352
mp 447 8353 539
= 4494 4399
= 4497 4496
imp 8355 8356
imp 447 8357
= 4505 476
imp 4503 8359
imp 447 8360
all 8361
+ 4426 7098
= 8363 8
+ 4513 7227
= 8365 213
imp 8364 8366
imp 481 8367
all 8368
all 8369
+ 8271 96
= 8371 8
+ 55 8271
+ 8373 504
= 8374 213
imp 8372 8375
imp 481 8376
all 8377
all 8378
all 8379
spec 520 2841 533
spec 8380 707 8381
spec 8370 54 8382
spec 8362 2841 8383
spec 8358 96 8384
mp 447 8385 539
= 4535 4398
= 4538 4537
imp 8387 8388
imp 447 8389
= 4546 476
imp 4544 8391
imp 447 8392
all 8393
+ 4425 6810
= 8395 8
+ 4554 7264
= 8397 213
imp 8396 8398
imp 481 8399
all 8400
all 8401
+ 8270 96
= 8403 8
+ 55 8270
+ 8405 504
= 8406 213
imp 8404 8407
imp 481 8408
all 8409
all 8410
all 8411
spec 520 2840 533
spec 8412 706 8413
spec 8402 54 8414
spec 8394 2840 8415
spec 8390 111 8416
mp 447 8417 539
spec 4573 203 4596
mp 447 8419 539
mp 4569 8420 4599
mp 4530 8418 8421
mp 4489 8386 8422
mp 4448 8354 8423
mp 4392 8322 8424
mp 8241 8290 8425
= 1 8238
= 6298 6307
+ 429 6319
= 6233 8429
+ 8429 0
= 6305 8431
imp 2022 8432
imp 8430 8433
= 6258 8
+ 6258 1
= 8436 11
imp 2022 8437
imp 8435 8438
all 8439
= 6282 8
+ 6282 20
= 8442 11
imp 183 8443
imp 8441 8444
all 8445
all 8446
spec 190 6298 353
spec 8447 1 8448
spec 8440 6307 8449
spec 8434 8238 8450
= 6233 0
+ 54 6241
+ 54 6232
= 8454 0
+ 55 6310
+ 7682 8456
+ 3674 6310
= 8458 4607
+ 6317 6316
= 8460 6319
+ 55 6316
+ 7690 8462
= 8463 6324
imp 8461 8464
imp 544 8465
+ 6329 6328
= 8467 8
+ 55 6328
+ 7699 8469
= 8470 476
imp 8468 8471
imp 544 8472
all 8473
+ 6341 6340
= 8475 8
+ 55 6340
+ 7711 8477
= 8478 213
imp 8476 8479
imp 563 8480
all 8481
all 8482
spec 8104 6310 8105
spec 8483 54 8484
spec 8474 4607 8485
spec 8466 0 8486
mp 544 8487 612
= 4651 4401
= 4654 4404
imp 8489 8490
imp 544 8491
= 4665 476
imp 4663 8493
imp 544 8494
all 8495
+ 3576 6339
= 8497 8
+ 3579 6392
= 8499 213
imp 8498 8500
imp 563 8501
all 8502
all 8503
+ 7757 577
= 8505 213
imp 7756 8506
imp 563 8507
all 8508
all 8509
all 8510
spec 593 3537 606
spec 8511 4641 8512
spec 8504 54 8513
spec 8496 2843 8514
spec 8492 8 8515
mp 544 8516 612
= 4685 4400
= 4688 4455
imp 8518 8519
imp 544 8520
= 4696 476
imp 4694 8522
imp 544 8523
all 8524
+ 3575 4818
= 8526 8
+ 3624 6427
= 8528 213
imp 8527 8529
imp 563 8530
all 8531
all 8532
+ 7790 577
= 8534 213
imp 7789 8535
imp 563 8536
all 8537
all 8538
all 8539
spec 593 3536 606
spec 8540 4640 8541
spec 8533 54 8542
spec 8525 2842 8543
spec 8521 20 8544
mp 544 8545 612
= 4723 4399
= 4725 4496
imp 8547 8548
imp 544 8549
= 4733 476
imp 4731 8551
imp 544 8552
all 8553
+ 3160 4817
= 8555 8
+ 3655 4900
= 8557 213
imp 8556 8558
imp 563 8559
all 8560
all 8561
spec 7825 1957 7826
spec 8562 54 8563
spec 8554 2841 8564
spec 8550 96 8565
mp 544 8566 612
= 3010 4398
= 4748 4537
imp 8568 8569
imp 544 8570
= 4754 476
imp 3019 8572
imp 544 8573
all 8574
+ 2888 4816
= 8576 8
+ 3288 4936
= 8578 213
imp 8577 8579
imp 563 8580
all 8581
all 8582
+ 7635 577
= 8584 213
imp 6729 8585
imp 563 8586
all 8587
all 8588
all 8589
spec 593 483 606
spec 8590 1188 8591
spec 8583 54 8592
spec 8575 2840 8593
spec 8571 111 8594
mp 544 8595 612
spec 3050 203 3063
mp 544 8597 612
mp 3045 8598 3074
mp 3003 8596 8599
mp 4718 8567 8600
mp 4679 8546 8601
mp 4643 8517 8602
mp 8459 8488 8603
= 6241 8456
= 6232 0
= 8454 7840
imp 8606 8607
imp 7839 8608
= 6257 0
+ 54 6257
= 8611 11
imp 8610 8612
imp 823 8613
all 8614
spec 829 6241 830
spec 8615 7682 8616
spec 8609 8456 8617
mp 7837 8618 7874
+ 436 4641
+ 55 8620
+ 8621 7463
+ 8620 4346
= 8623 6310
+ 195 4650
+ 8625 7468
= 8626 6316
+ 55 8625
+ 8628 7472
= 8629 8462
imp 8627 8630
imp 447 8631
+ 448 4661
+ 8633 7478
= 8634 8
+ 55 8633
+ 8636 7482
= 8637 476
imp 8635 8638
imp 447 8639
all 8640
+ 465 6339
+ 8642 7490
= 8643 8
+ 55 8642
+ 8645 7494
= 8646 213
imp 8644 8647
imp 481 8648
all 8649
all 8650
+ 482 6357
+ 8652 96
= 8653 8
+ 55 8652
+ 8655 504
= 8656 213
imp 8654 8657
imp 481 8658
all 8659
all 8660
all 8661
spec 520 8620 533
spec 8662 4346 8663
spec 8651 54 8664
spec 8641 6310 8665
spec 8632 0 8666
mp 447 8667 539
+ 4641 4078
= 8669 4641
+ 4650 4087
= 8671 4650
+ 51 4650
+ 8673 4091
= 8674 4653
imp 8672 8675
imp 544 8676
+ 4661 4097
= 8678 8
+ 51 4661
+ 8680 4101
= 8681 476
imp 8679 8682
imp 544 8683
all 8684
+ 6339 7489
= 8686 8
+ 51 6339
+ 8688 7531
= 8689 213
imp 8687 8690
imp 563 8691
all 8692
all 8693
+ 51 6357
+ 8695 577
= 8696 213
imp 6400 8697
imp 563 8698
all 8699
all 8700
all 8701
spec 593 4641 606
spec 8702 4078 8703
spec 8694 54 8704
spec 8685 4641 8705
spec 8677 8 8706
mp 544 8707 612
= 4845 4649
+ 4687 4140
= 8710 4687
imp 8709 8711
imp 447 8712
+ 4695 4148
= 8714 476
imp 4854 8715
imp 447 8716
all 8717
+ 4818 7099
= 8719 8
+ 6427 7564
= 8721 213
imp 8720 8722
imp 481 8723
all 8724
all 8725
spec 6443 3345 6444
spec 8726 54 8727
spec 8718 4640 8728
spec 8713 20 8729
mp 447 8730 539
= 4883 1968
= 4885 1971
imp 8732 8733
imp 447 8734
= 4892 476
imp 4891 8736
imp 447 8737
all 8738
+ 4817 7098
= 8740 8
+ 4900 7227
= 8742 213
imp 8741 8743
imp 481 8744
all 8745
all 8746
spec 6475 707 6476
spec 8747 54 8748
spec 8739 1957 8749
spec 8735 96 8750
mp 447 8751 539
= 4919 1199
= 4921 2002
imp 8753 8754
imp 447 8755
= 4928 476
imp 4927 8757
imp 447 8758
all 8759
+ 4816 6810
= 8761 8
+ 4936 7264
= 8763 213
imp 8762 8764
imp 481 8765
all 8766
all 8767
spec 6507 706 6508
spec 8768 54 8769
spec 8760 1188 8770
spec 8756 111 8771
mp 447 8772 539
spec 1262 203 1282
mp 447 8774 539
mp 447 8775 539
mp 4915 8773 8776
mp 4879 8752 8777
mp 4839 8731 8778
mp 8670 8708 8779
mp 8624 8668 8780
= 6240 8621
+ 429 8625
= 6231 8783
+ 8783 0
= 6232 8785
imp 183 8786
imp 8784 8787
= 6256 8
= 6257 11
imp 1062 8790
imp 8789 8791
all 8792
= 6280 8
+ 6280 20
= 8795 11
imp 183 8796
imp 8794 8797
all 8798
all 8799
spec 190 6240 353
spec 8800 8 8801
spec 8793 8621 8802
spec 8788 7463 8803
= 6231 0
+ 451 487
+ 195 8806
+ 436 8807
+ 51 8808
+ 436 5659
+ 55 8810
+ 8809 8811
+ 8808 8810
= 8813 8620
+ 468 4998
+ 448 8815
+ 195 8816
+ 195 5667
+ 8817 8818
= 8819 8625
+ 51 8817
+ 55 8818
+ 8821 8822
= 8823 8628
imp 8820 8824
imp 544 8825
+ 485 5010
+ 465 8827
+ 448 8828
+ 448 5676
+ 8829 8830
= 8831 8
+ 51 8829
+ 55 8830
+ 8833 8834
= 8835 476
imp 8832 8836
imp 544 8837
all 8838
+ 957 5023
+ 482 8840
+ 465 8841
+ 485 3575
+ 465 8843
+ 8842 8844
= 8845 8
+ 51 8842
+ 55 8844
+ 8847 8848
= 8849 213
imp 8846 8850
imp 563 8851
all 8852
all 8853
+ 6353 1
+ 4108 8855
+ 2871 8856
+ 498 8857
+ 482 8858
+ 8859 96
= 8860 8
+ 51 8859
+ 8862 577
= 8863 213
imp 8861 8864
imp 563 8865
all 8866
all 8867
all 8868
spec 593 8808 606
spec 8869 8810 8870
spec 8854 54 8871
spec 8839 8620 8872
spec 8826 0 8873
mp 544 8874 612
+ 8807 5659
= 8876 4641
+ 8816 5667
= 8878 4650
+ 51 8816
+ 8880 5670
= 8881 8673
imp 8879 8882
imp 735 8883
+ 8828 5676
= 8885 8
+ 51 8828
+ 8887 5679
= 8888 747
imp 8886 8889
imp 735 8890
all 8891
+ 8841 8843
= 8893 8
+ 51 8841
+ 51 8843
+ 8895 8896
= 8897 213
imp 8894 8898
imp 752 8899
all 8900
all 8901
+ 8858 96
= 8903 8
+ 51 8858
+ 8905 504
= 8906 213
imp 8904 8907
imp 752 8908
all 8909
all 8910
all 8911
spec 776 8807 777
spec 8912 5659 8913
spec 8902 1 8914
spec 8892 4641 8915
spec 8884 8 8916
mp 735 8917 783
+ 8806 3536
= 8919 4640
+ 8815 3548
= 8921 4649
+ 51 8815
+ 8923 5702
= 8924 4687
imp 8922 8925
imp 544 8926
+ 8827 3561
= 8928 8
+ 51 8827
+ 8930 5710
= 8931 476
imp 8929 8932
imp 544 8933
all 8934
+ 8840 3575
= 8936 8
+ 51 8840
+ 55 3575
+ 8938 8939
= 8940 213
imp 8937 8941
imp 563 8942
all 8943
all 8944
+ 8857 96
= 8946 8
+ 51 8857
+ 8948 577
= 8949 213
imp 8947 8950
imp 563 8951
all 8952
all 8953
all 8954
spec 593 8806 606
spec 8955 3536 8956
spec 8945 54 8957
spec 8935 4640 8958
spec 8927 20 8959
mp 544 8960 612
= 5092 1968
+ 55 4998
+ 8963 718
= 8964 1971
imp 8962 8965
imp 447 8966
+ 55 5010
+ 8968 3647
= 8969 476
imp 5101 8970
imp 447 8971
all 8972
+ 5023 3160
= 8974 8
+ 55 5023
+ 8976 3655
= 8977 213
imp 8975 8978
imp 481 8979
all 8980
all 8981
+ 8856 96
= 8983 8
+ 55 8856
+ 8985 504
= 8986 213
imp 8984 8987
imp 481 8988
all 8989
all 8990
all 8991
spec 520 487 533
spec 8992 484 8993
spec 8982 54 8994
spec 8973 1957 8995
spec 8967 96 8996
mp 447 8997 539
= 5132 1199
= 5135 2002
imp 8999 9000
imp 447 9001
= 5143 476
imp 5141 9003
imp 447 9004
all 9005
+ 4109 2888
= 9007 8
+ 5149 3288
= 9009 213
imp 9008 9010
imp 481 9011
all 9012
all 9013
+ 8855 96
= 9015 8
+ 55 8855
+ 9017 504
= 9018 213
imp 9016 9019
imp 481 9020
all 9021
all 9022
all 9023
spec 520 486 533
spec 9024 483 9025
spec 9014 54 9026
spec 9006 1188 9027
spec 9002 111 9028
mp 447 9029 539
spec 2380 203 2393
mp 447 9031 539
mp 544 9032 612
mp 5127 9030 9033
mp 5087 8998 9034
mp 8920 8961 9035
mp 8877 8918 9036
mp 8814 8875 9037
= 131 8811
= 6239 8809
+ 436 8817
= 6230 9041
+ 9041 0
= 6231 9043
imp 5174 9044
imp 9042 9045
= 6255 8
= 6256 11
imp 5180 9048
imp 9047 9049
all 9050
= 6279 8
+ 6279 20
= 9053 11
imp 183 9054
imp 9052 9055
all 9056
all 9057
spec 190 6239 353
spec 9058 131 9059
spec 9051 8809 9060
spec 9046 8811 9061
= 6230 0
+ 51 5172
+ 7683 9064
+ 3719 5172
= 9066 8808
+ 195 5000
+ 7687 9068
= 9069 8817
+ 51 9068
+ 7691 9071
= 9072 8821
imp 9070 9073
imp 735 9074
+ 448 5012
+ 7696 9076
= 9077 8
+ 51 9076
+ 7700 9079
= 9080 747
imp 9078 9081
imp 735 9082
all 9083
+ 465 5025
+ 7708 9085
= 9086 8
+ 51 9085
+ 7712 9088
= 9089 213
imp 9087 9090
imp 752 9091
all 9092
all 9093
+ 2887 6826
+ 2871 9095
+ 498 9096
+ 482 9097
+ 9098 96
= 9099 8
+ 51 9098
+ 9101 504
= 9102 213
imp 9100 9103
imp 752 9104
all 9105
all 9106
all 9107
spec 776 3719 777
spec 9108 5172 9109
spec 9094 1 9110
spec 9084 8808 9111
spec 9075 0 9112
mp 735 9113 783
+ 3539 4989
= 9115 8807
+ 3551 5000
= 9117 8816
+ 3555 5003
= 9119 8880
imp 9118 9120
imp 735 9121
+ 3564 5012
= 9123 8
+ 3568 5015
= 9125 747
imp 9124 9126
imp 735 9127
all 9128
+ 7707 5025
= 9130 8
+ 7748 5028
= 9132 213
imp 9131 9133
imp 752 9134
all 9135
all 9136
+ 9097 96
= 9138 8
+ 51 9097
+ 9140 504
= 9141 213
imp 9139 9142
imp 752 9143
all 9144
all 9145
all 9146
spec 776 3539 777
spec 9147 4989 9148
spec 9137 1 9149
spec 9129 8807 9150
spec 9122 8 9151
mp 735 9152 783
+ 3538 4988
= 9154 8806
+ 3550 4999
= 9156 8815
+ 3606 5053
= 9158 8923
imp 9157 9159
imp 735 9160
+ 3563 5011
= 9162 8
+ 3615 5061
= 9164 747
imp 9163 9165
imp 735 9166
all 9167
+ 7706 5024
= 9169 8
+ 7781 5070
= 9171 213
imp 9170 9172
imp 752 9173
all 9174
all 9175
+ 9096 96
= 9177 8
+ 51 9096
+ 9179 504
= 9180 213
imp 9178 9181
imp 752 9182
all 9183
all 9184
all 9185
spec 776 3538 777
spec 9186 4988 9187
spec 9176 1 9188
spec 9168 8806 9189
spec 9161 20 9190
mp 735 9191 783
+ 707 487
= 9193 487
+ 3356 4998
= 9195 4998
+ 3641 5094
= 9197 8963
imp 9196 9198
imp 447 9199
+ 3369 5010
= 9201 8
+ 3648 5102
= 9203 476
imp 9202 9204
imp 447 9205
all 9206
+ 7098 5023
= 9208 8
+ 7811 5111
= 9210 213
imp 9209 9211
imp 481 9212
all 9213
all 9214
+ 9095 96
= 9216 8
+ 55 9095
+ 9218 504
= 9219 213
imp 9217 9220
imp 481 9221
all 9222
all 9223
all 9224
spec 520 707 533
spec 9225 487 9226
spec 9215 54 9227
spec 9207 487 9228
spec 9200 96 9229
mp 447 9230 539
= 2146 486
+ 2113 958
= 9233 958
+ 3473 5134
= 9235 5134
imp 9234 9236
imp 544 9237
+ 3146 3932
= 9239 8
+ 3479 5142
= 9241 476
imp 9240 9242
imp 544 9243
all 9244
+ 6810 4109
= 9246 8
+ 7264 5149
= 9248 213
imp 9247 9249
imp 563 9250
all 9251
all 9252
+ 51 6826
+ 9254 577
= 9255 213
imp 6997 9256
imp 563 9257
all 9258
all 9259
all 9260
spec 593 706 606
spec 9261 486 9262
spec 9253 54 9263
spec 9245 486 9264
spec 9238 111 9265
mp 544 9266 612
spec 2173 203 2193
mp 544 9268 612
mp 735 9269 783
mp 9232 9267 9270
mp 9194 9231 9271
mp 9155 9192 9272
mp 9116 9153 9273
mp 9067 9114 9274
= 284 9064
= 111 7876
= 204 0
+ 7876 0
= 6230 9279
imp 9278 9280
imp 9277 9281
= 2787 0
= 6255 11
imp 9283 9284
imp 1067 9285
all 9286
all 4263
spec 190 96 353
spec 9288 284 9289
spec 9287 7683 9290
spec 9282 9064 9291
mp 7836 9292 7930
+ 6552 7070
+ 4253 3838
= 9295 5172
+ 6557 7075
= 9297 9068
+ 6561 7079
= 9299 9071
imp 9298 9300
imp 735 9301
+ 6567 7085
= 9303 8
+ 6571 7089
= 9305 747
imp 9304 9306
imp 735 9307
all 9308
+ 6578 7097
= 9310 8
+ 6582 7104
= 9312 213
imp 9311 9313
imp 752 9314
all 9315
all 9316
+ 2887 8855
+ 2866 9318
+ 498 9319
+ 482 9320
+ 9321 96
= 9322 8
+ 51 9321
+ 9324 504
= 9325 213
imp 9323 9326
imp 752 9327
all 9328
all 9329
all 9330
spec 776 4253 777
spec 9331 3838 9332
spec 9317 1 9333
spec 9309 5172 9334
spec 9302 0 9335
mp 735 9336 783
= 5206 5000
= 5208 5003
imp 9338 9339
imp 735 9340
= 5215 747
imp 5214 9342
imp 735 9343
all 9344
+ 4112 7096
= 9346 8
+ 4115 7147
= 9348 213
imp 9347 9349
imp 752 9350
all 9351
all 9352
+ 9320 96
= 9354 8
+ 51 9320
+ 9356 504
= 9357 213
imp 9355 9358
imp 752 9359
all 9360
all 9361
all 9362
spec 776 3914 777
spec 9363 3121 9364
spec 9353 1 9365
spec 9345 4989 9366
spec 9341 8 9367
mp 735 9368 783
= 5242 4999
= 5244 5053
imp 9370 9371
imp 735 9372
= 5251 747
imp 5250 9374
imp 735 9375
all 9376
+ 4111 6812
= 9378 8
+ 4157 7188
= 9380 213
imp 9379 9381
imp 752 9382
all 9383
all 9384
+ 9319 96
= 9386 8
+ 51 9319
+ 9388 504
= 9389 213
imp 9387 9390
imp 752 9391
all 9392
all 9393
all 9394
spec 776 3913 777
spec 9395 3120 9396
spec 9385 1 9397
spec 9377 4988 9398
spec 9373 20 9399
mp 735 9400 783
= 5267 4998
= 5269 5094
imp 9402 9403
imp 735 9404
= 5276 747
imp 5275 9406
imp 735 9407
all 9408
+ 4110 6811
= 9410 8
+ 4194 6949
= 9412 213
imp 9411 9413
imp 752 9414
all 9415
all 9416
+ 9318 96
= 9418 8
+ 51 9318
+ 9420 504
= 9421 213
imp 9419 9422
imp 752 9423
all 9424
all 9425
all 9426
spec 776 945 777
spec 9427 946 9428
spec 9417 1 9429
spec 9409 487 9430
spec 9405 96 9431
mp 735 9432 783
= 4213 958
= 5290 5134
imp 9434 9435
imp 544 9436
= 5295 476
imp 4221 9438
imp 544 9439
all 9440
+ 4109 6810
= 9442 8
+ 4230 6989
= 9444 213
imp 9443 9445
imp 563 9446
all 9447
all 9448
+ 51 8855
+ 9450 577
= 9451 213
imp 9016 9452
imp 563 9453
all 9454
all 9455
all 9456
spec 593 486 606
spec 9457 706 9458
spec 9449 54 9459
spec 9441 486 9460
spec 9437 111 9461
mp 544 9462 612
spec 1024 203 1047
mp 447 9464 539
mp 735 9465 783
mp 4209 9463 9466
mp 5263 9433 9467
mp 5237 9401 9468
mp 5201 9369 9469
mp 9296 9337 9470
= 202 7983
+ 7983 0
= 204 9473
imp 3319 9474
imp 9472 9475
= 2787 11
imp 6756 9477
imp 4264 9478
all 9479
= 2886 8
+ 2886 20
= 9482 11
imp 183 9483
imp 9481 9484
all 9485
all 9486
spec 190 203 353
spec 9487 111 9488
spec 9480 6552 9489
spec 9476 7070 9490
mp 6752 9491 8062
mp 7301 9492 7389
subst 9278 9294 9064 9471 9493
mp 9276 9293 9494
subst 9063 9065 8809 9275 9495
mp 9040 9062 9496
+ 51 8810
+ 9498 8067
+ 8810 8066
= 9500 8810
+ 8818 8071
= 9502 8818
+ 51 8818
+ 9504 8074
= 9505 8822
imp 9503 9506
imp 544 9507
+ 8830 8079
= 9509 8
+ 51 8830
+ 9511 8082
= 9512 476
imp 9510 9513
imp 544 9514
all 9515
+ 8844 8088
= 9517 8
+ 51 8844
+ 9519 8091
= 9520 213
imp 9518 9521
imp 563 9522
all 9523
all 9524
+ 957 7719
+ 482 9526
+ 9527 96
= 9528 8
+ 51 9527
+ 9530 577
= 9531 213
imp 9529 9532
imp 563 9533
all 9534
all 9535
all 9536
spec 593 8810 606
spec 9537 8066 9538
spec 9525 54 9539
spec 9516 8810 9540
spec 9508 0 9541
mp 544 9542 612
+ 5659 4078
= 9544 5659
+ 5667 4087
= 9546 5667
+ 5670 4405
= 9548 5670
imp 9547 9549
imp 735 9550
+ 5676 4097
= 9552 8
+ 5679 4418
= 9554 747
imp 9553 9555
imp 735 9556
all 9557
+ 8843 7489
= 9559 8
+ 8896 8128
= 9561 213
imp 9560 9562
imp 752 9563
all 9564
all 9565
+ 9526 96
= 9567 8
+ 51 9526
+ 9569 504
= 9570 213
imp 9568 9571
imp 752 9572
all 9573
all 9574
all 9575
spec 776 5659 777
spec 9576 4078 9577
spec 9566 1 9578
spec 9558 5659 9579
spec 9551 8 9580
mp 735 9581 783
+ 5702 4140
= 9583 5702
imp 8140 9584
imp 447 9585
+ 5710 4148
= 9587 476
imp 5858 9588
imp 447 9589
all 9590
+ 8939 7564
= 9592 213
imp 8151 9593
imp 481 9594
all 9595
all 9596
+ 55 7719
+ 9598 504
= 9599 213
imp 7789 9600
imp 481 9601
all 9602
all 9603
all 9604
spec 520 3536 533
spec 9605 3345 9606
spec 9597 54 9607
spec 9591 3536 9608
spec 9586 20 9609
mp 447 9610 539
mp 5845 9611 8189
mp 9545 9582 9612
mp 9501 9543 9613
= 130 9498
+ 436 8818
= 282 9616
+ 9616 0
= 283 9618
imp 88 9619
imp 9617 9620
spec 1813 9498 5402
spec 9621 8067 9622
+ 7682 7071
+ 3674 3791
= 9625 8810
+ 6317 7076
= 9627 8818
+ 7690 7080
= 9629 9504
imp 9628 9630
imp 735 9631
+ 6329 7086
= 9633 8
+ 7699 7090
= 9635 747
imp 9634 9636
imp 735 9637
all 9638
+ 6341 7101
= 9640 8
+ 7711 7105
= 9642 213
imp 9641 9643
imp 752 9644
all 9645
all 9646
spec 7731 3791 7732
spec 9647 1 9648
spec 9639 8810 9649
spec 9632 0 9650
mp 735 9651 783
= 5822 5667
= 5824 5670
imp 9653 9654
imp 735 9655
= 5831 747
imp 5830 9657
imp 735 9658
all 9659
+ 3576 7100
= 9661 8
+ 3579 7148
= 9663 213
imp 9662 9664
imp 752 9665
all 9666
all 9667
spec 7764 3346 7765
spec 9668 1 9669
spec 9660 5659 9670
spec 9656 8 9671
mp 735 9672 783
= 5852 5702
imp 8140 9674
imp 544 9675
= 5859 476
imp 5858 9677
imp 544 9678
all 9679
+ 3624 7189
= 9681 213
imp 8151 9682
imp 563 9683
all 9684
all 9685
spec 8540 3345 8541
spec 9686 54 9687
spec 9680 3536 9688
spec 9676 20 9689
mp 544 9690 612
mp 5845 9691 8189
mp 5817 9673 9692
mp 9626 9652 9693
= 631 7840
imp 1062 9695
imp 7839 9696
spec 3684 7682 3685
spec 9697 7071 9698
mp 7837 9699 7874
mp 7300 9700 7458
subst 3526 9624 9498 9694 9701
subst 3525 824 9498 9702 3788
mp 9615 9623 9703
mp 8193 9704 8229
subst 5174 9499 8811 9614 9705
mp 9039 9497 9706
subst 8805 8812 8621 9038 9707
mp 8782 8804 9708
mp 7657 9709 7977
subst 8606 8622 8456 8781 9710
mp 8605 8619 9711
subst 8455 8457 6307 8604 9712
spec 193 6241 353
subst 8452 8453 6307 9713 9714
mp 8428 8451 9715
= 1 8066
spec 2221 8066 2222
= 1 4078
spec 2226 4078 2227
= 1 3345
spec 2231 3345 2232
= 1 707
spec 5426 707 5427
= 1 706
spec 5430 706 5431
= 1 3706
imp 2022 9727
spec 7865 1 7866
spec 9728 1 9729
mp 2229 9730 2235
mp 9725 9726 9731
mp 9723 9724 9732
mp 9721 9722 9733
mp 9719 9720 9734
mp 9717 9718 9735
mp 8427 9716 9736
subst 6306 8239 6307 8426 9737
subst 6306 6307 6297 8237 9738
mp 6303 6304 9739
intro 9740
mp 6254 6301 9741
+ 6244 0
= 9743 6231
imp 9744 83
all 9745
imp 9746 83
+ 6262 0
= 9748 6256
imp 9749 83
all 9750
imp 9751 83
+ 6256 8
= 6268 9753
imp 9754 83
all 9755
imp 9756 83
imp 166 9757
imp 9752 9758
+ 6537 0
= 9760 6280
imp 9761 83
all 9762
imp 9763 83
+ 6539 0
+ 6280 8
= 9765 9766
imp 9767 83
all 9768
imp 9769 83
imp 92 9770
imp 9764 9771
all 9772
+ 2886 202
s 2786
+ 9775 203
+ 9774 9776
+ 9777 6352
+ 9778 0
= 9779 96
imp 9780 83
all 9781
imp 9782 83
+ 9778 20
+ 9784 0
= 9785 119
imp 9786 83
all 9787
imp 9788 83
imp 92 9789
imp 9783 9790
all 9791
all 9792
spec 128 6296 353
spec 9793 6240 9794
spec 9773 147 9795
spec 9759 8 9796
+ 202 0
= 9798 283
imp 9799 83
all 9800
imp 9801 83
+ 6243 0
= 9803 6230
imp 9804 83
all 9805
imp 9806 83
+ 6261 0
= 9808 6255
imp 9809 83
all 9810
imp 9811 83
+ 2786 0
= 9813 8
imp 9814 83
all 9815
imp 9816 83
+ 6255 8
= 9748 9818
imp 9819 83
all 9820
imp 9821 83
imp 9817 9822
imp 9812 9823
+ 6536 0
= 9825 6279
imp 9826 83
all 9827
imp 9828 83
+ 6768 0
+ 6279 8
= 9830 9831
imp 9832 83
all 9833
imp 9834 83
imp 92 9835
imp 9829 9836
all 9837
+ 9777 0
= 9839 96
imp 9840 83
all 9841
imp 9842 83
+ 9777 20
+ 9844 0
= 9845 119
imp 9846 83
all 9847
imp 9848 83
imp 92 9849
imp 9843 9850
all 9851
all 9852
spec 128 6295 353
spec 9853 6239 9854
spec 9838 203 9855
spec 9824 131 9856
= 1509 204
imp 9858 83
all 9859
imp 9860 83
+ 405 0
= 9862 111
imp 9863 83
all 9864
imp 9865 83
+ 6260 0
= 9867 203
imp 9868 83
all 9869
imp 9870 83
+ 2788 0
= 9872 8
imp 9873 83
all 9874
imp 9875 83
= 9808 1494
imp 9877 83
all 9878
imp 9879 83
imp 9876 9880
imp 9871 9881
+ 6535 0
= 9883 202
imp 9884 83
all 9885
imp 9886 83
+ 7059 0
+ 202 8
= 9888 9889
imp 9890 83
all 9891
imp 9892 83
imp 92 9893
imp 9887 9894
all 9895
+ 9774 0
= 9897 96
imp 9898 83
all 9899
imp 9900 83
+ 9774 20
+ 9902 0
= 9903 119
imp 9904 83
all 9905
imp 9906 83
imp 92 9907
imp 9901 9908
all 9909
all 9910
spec 128 117 353
spec 9911 96 9912
spec 9896 283 9913
spec 9882 284 9914
= 9867 8
imp 9916 83
all 9917
imp 9918 83
imp 7069 9919
spec 94 117 353
spec 9920 96 9921
mp 281 9922 353
mp 9866 9915 9923
imp 5180 9876
spec 94 283 353
spec 9925 284 9926
mp 285 9927 353
mp 9861 9924 9928
mp 9807 9857 9929
= 203 131
imp 6756 9817
spec 94 203 353
spec 9932 131 9933
subst 5567 131 203 353 5569
mp 9931 9934 9935
mp 9802 9930 9936
mp 9747 9797 9937
mp 178 9938 353
mp 6250 9742 9939
mp 6238 6242 9940
intro 9941
mp 263 6229 9942
mp 92 6227 9943
spec 5586 0 5587
+ 6244 8
s 9946
+ 9947 0
= 9948 9946
imp 9949 83
all 9950
imp 9951 83
+ 6296 0
spec 143 9953 353
+ 6231 130
+ 9955 0
= 9956 9946
imp 9957 83
all 9958
imp 9959 83
= 9948 9955
imp 9961 83
all 9962
imp 9963 83
+ 6262 20
s 9965
+ 9966 0
+ 6256 282
= 9967 9968
imp 9969 83
all 9970
imp 9971 83
+ 9968 0
= 9973 8
imp 9974 83
all 9975
imp 9976 83
= 9967 8
imp 9978 83
all 9979
imp 9980 83
imp 9977 9981
imp 9972 9982
+ 6537 96
s 9984
+ 9985 0
= 9986 20
imp 9987 83
all 9988
imp 9989 83
= 9986 8
imp 9991 83
all 9992
imp 9993 83
imp 92 9994
imp 9990 9995
all 9996
+ 6240 9
s 9953
spec 109 9999 353
spec 9997 9998 10000
spec 9983 9953 10001
+ 9999 1
= 10003 9998
spec 9962 1 353
+ 9947 1
= 10006 0
= 0 9955
= 9955 0
+ 429 3537
+ 51 10010
+ 8621 10011
+ 8620 10010
= 10013 4607
+ 430 3549
+ 8625 10015
= 10016 6319
+ 51 10015
+ 8628 10018
= 10019 6324
imp 10017 10020
imp 447 10021
+ 451 3562
+ 8633 10023
= 10024 8
+ 51 10023
+ 8636 10026
= 10027 476
imp 10025 10028
imp 447 10029
all 10030
+ 468 3576
+ 8642 10032
= 10033 8
+ 51 10032
+ 8645 10035
= 10036 213
imp 10034 10037
imp 481 10038
all 10039
all 10040
spec 8662 10010 8663
spec 10041 54 10042
spec 10031 4607 10043
spec 10022 0 10044
mp 447 10045 539
+ 55 3549
+ 8673 10047
= 10048 4404
imp 6378 10049
imp 544 10050
+ 55 3562
+ 8680 10052
= 10053 476
imp 6384 10054
imp 544 10055
all 10056
+ 55 3576
+ 8688 10058
= 10059 213
imp 6391 10060
imp 563 10061
all 10062
all 10063
spec 8702 3537 8703
spec 10064 54 10065
spec 10057 2843 10066
spec 10051 8 10067
mp 544 10068 612
mp 6376 10069 6519
mp 10014 10046 10070
= 9 10011
= 9955 8785
imp 1819 10073
imp 8784 10074
= 9968 11
imp 3525 10076
imp 8789 10077
all 10078
spec 8800 9 8801
spec 10079 8621 10080
spec 10075 10011 10081
mp 8782 10082 9708
+ 7682 7463
+ 3674 4346
= 10085 10010
+ 6317 7468
= 10087 10015
+ 7690 7472
= 10089 10018
imp 10088 10090
imp 735 10091
+ 6329 7478
= 10093 8
+ 7699 7482
= 10095 747
imp 10094 10096
imp 735 10097
all 10098
+ 6341 7490
= 10100 8
+ 7711 7494
= 10102 213
imp 10101 10103
imp 752 10104
all 10105
all 10106
spec 7731 4346 7732
spec 10107 1 10108
spec 10099 10010 10109
spec 10092 0 10110
mp 735 10111 783
+ 3554 4091
= 10113 10047
imp 8114 10114
imp 544 10115
+ 3567 4101
= 10117 476
imp 8120 10118
imp 544 10119
all 10120
+ 3579 7531
= 10122 213
imp 8127 10123
imp 563 10124
all 10125
all 10126
spec 8511 4078 8512
spec 10127 54 10128
spec 10121 3537 10129
spec 10116 8 10130
mp 544 10131 612
mp 8112 10132 8190
mp 10086 10112 10133
= 824 7840
imp 183 10135
imp 7839 10136
spec 1855 7682 1856
spec 10137 7463 10138
mp 7837 10139 7874
mp 7657 10140 7977
subst 1820 10084 10011 10134 10141
subst 1819 676 10011 10142 1862
mp 10072 10083 10143
subst 10009 10012 6307 10071 10144
refl 9998
law 10146
subst 10008 9998 6307 10145 10147
= 9999 6307
= 9947 8429
= 10006 8431
imp 2022 10151
imp 10150 10152
= 9966 8
+ 9966 1
= 10155 11
imp 2022 10156
imp 10154 10157
all 10158
= 9985 8
+ 9985 20
= 10161 11
imp 183 10162
imp 10160 10163
all 10164
all 10165
spec 190 9999 353
spec 10166 1 10167
spec 10159 6307 10168
spec 10153 8238 10169
= 9947 0
+ 54 9953
+ 54 9946
= 10173 0
= 9953 8456
= 9946 0
= 10173 7840
imp 10176 10177
imp 7839 10178
= 9965 0
+ 54 9965
= 10181 11
imp 10180 10182
imp 823 10183
all 10184
spec 829 9953 830
spec 10185 7682 10186
spec 10179 8456 10187
mp 7837 10188 7874
+ 6311 8067
+ 6310 8066
= 10191 6310
+ 6316 8071
= 10193 6316
+ 6321 8074
= 10195 8462
imp 10194 10196
imp 544 10197
+ 6328 8079
= 10199 8
+ 6332 8082
= 10201 476
imp 10200 10202
imp 544 10203
all 10204
+ 6340 8088
= 10206 8
+ 6344 8091
= 10208 213
imp 10207 10209
imp 563 10210
all 10211
all 10212
spec 6368 8066 6369
spec 10213 54 10214
spec 10205 6310 10215
spec 10198 0 10216
mp 544 10217 612
+ 4653 4405
= 10219 4653
imp 8672 10220
imp 447 10221
+ 4664 4418
= 10223 476
imp 8679 10224
imp 447 10225
all 10226
+ 6392 8128
= 10228 213
imp 8687 10229
imp 481 10230
all 10231
all 10232
spec 6408 4078 6409
spec 10233 54 10234
spec 10227 4641 10235
spec 10222 8 10236
mp 447 10237 539
mp 8670 10238 8779
mp 10192 10218 10239
= 9946 6526
imp 88 10241
imp 6525 10242
= 9965 11
imp 183 10244
imp 6530 10245
all 10246
spec 6544 0 6545
spec 10247 6311 10248
spec 10243 8067 10249
mp 6523 10250 8064
mp 8193 10251 8229
subst 10176 10190 8456 10240 10252
mp 10175 10189 10253
subst 10174 8457 6307 8604 10254
spec 193 9953 353
subst 10171 10172 6307 10255 10256
mp 10149 10170 10257
mp 8427 10258 9736
subst 10007 8239 6307 8426 10259
subst 10007 6307 9998 10148 10260
mp 10004 10005 10261
intro 10262
mp 9964 10002 10263
+ 6231 0
= 10265 6244
imp 10266 83
all 10267
imp 10268 83
+ 6256 0
= 10270 6262
imp 10271 83
all 10272
imp 10273 83
+ 6262 8
= 9973 10275
imp 10276 83
all 10277
imp 10278 83
imp 1570 10279
imp 10274 10280
+ 6280 0
= 10282 6537
imp 10283 83
all 10284
imp 10285 83
+ 8795 0
+ 6537 8
= 10287 10288
imp 10289 83
all 10290
imp 10291 83
imp 92 10292
imp 10286 10293
all 10294
+ 6352 2886
+ 2786 10296
+ 10297 6113
+ 10298 0
= 10299 96
imp 10300 83
all 10301
imp 10302 83
+ 10298 20
+ 10304 0
= 10305 119
imp 10306 83
all 10307
imp 10308 83
imp 92 10309
imp 10303 10310
all 10311
all 10312
spec 128 6240 353
spec 10313 6296 10314
spec 10295 9 10315
spec 10281 0 10316
= 6134 202
imp 10318 83
all 10319
imp 10320 83
+ 6230 0
= 10322 6243
imp 10323 83
all 10324
imp 10325 83
+ 6255 0
= 10327 6261
imp 10328 83
all 10329
imp 10330 83
+ 6261 8
= 10270 10332
imp 10333 83
all 10334
imp 10335 83
imp 6152 10336
imp 10331 10337
+ 6279 0
= 10339 6536
imp 10340 83
all 10341
imp 10342 83
+ 9053 0
+ 6536 8
= 10344 10345
imp 10346 83
all 10347
imp 10348 83
imp 92 10349
imp 10343 10350
all 10351
+ 10297 0
= 10353 96
imp 10354 83
all 10355
imp 10356 83
+ 10297 20
+ 10358 0
= 10359 119
imp 10360 83
all 10361
imp 10362 83
imp 92 10363
imp 10357 10364
all 10365
all 10366
spec 128 6239 353
spec 10367 6295 10368
spec 10352 131 10369
spec 10338 203 10370
= 6144 1508
imp 10372 83
all 10373
imp 10374 83
= 112 405
imp 10376 83
all 10377
imp 10378 83
= 2599 6260
imp 10380 83
all 10381
imp 10382 83
= 6160 8
imp 10384 83
all 10385
imp 10386 83
+ 6260 8
= 10327 10388
imp 10389 83
all 10390
imp 10391 83
imp 10387 10392
imp 10383 10393
= 9798 6535
imp 10395 83
all 10396
imp 10397 83
+ 2727 0
+ 6535 8
= 10399 10400
imp 10401 83
all 10402
imp 10403 83
imp 92 10404
imp 10398 10405
all 10406
= 9813 96
imp 10408 83
all 10409
imp 10410 83
+ 4265 0
= 10412 119
imp 10413 83
all 10414
imp 10415 83
imp 92 10416
imp 10411 10417
all 10418
all 10419
spec 128 96 353
spec 10420 117 10421
spec 10407 284 10422
spec 10394 283 10423
= 96 117
spec 5564 117 5565
= 0 405
refl 117
law 10428
subst 10427 117 96 353 10429
mp 10425 10426 10430
mp 10379 10424 10431
= 284 283
imp 9278 10387
spec 94 284 353
spec 10434 283 10435
= 0 1508
refl 283
law 10438
subst 10437 283 284 353 10439
mp 10433 10436 10440
mp 10375 10432 10441
mp 10326 10371 10442
spec 6207 203 6208
mp 286 10444 353
mp 10321 10443 10445
mp 10269 10317 10446
mp 166 10447 353
mp 9960 10264 10448
mp 9952 9954 10449
intro 10450
mp 224 9945 10451
mp 158 9944 10452
intro 10453
intro 10454
intro 10455
gen 10456
gen 10457
gen 10458
gen 10459
gen 10460
gen 10461
mp 295 353 10462
imp 105 83
= 112 8
imp 10465 83
all 10466
imp 10467 83
imp 10468 83
= 10 111
imp 10470 83
all 10471
imp 10472 83
imp 10469 10473
spec 180 20 353
spec 10474 0 10475
+ 20 206
+ 10477 8
s 10478
+ 10479 0
= 10480 10478
imp 10481 83
all 10482
imp 10483 83
+ 8 184
+ 10485 0
spec 143 10486 353
+ 1481 130
+ 10488 96
+ 10489 0
= 10490 10478
imp 10491 83
all 10492
imp 10493 83
= 10480 10489
imp 10495 83
all 10496
imp 10497 83
+ 6239 20
s 10499
+ 10500 0
+ 1068 282
+ 10502 111
= 10501 10503
imp 10504 83
all 10505
imp 10506 83
+ 10503 0
= 10508 8
imp 10509 83
all 10510
imp 10511 83
= 10501 8
imp 10513 83
all 10514
imp 10515 83
imp 10512 10516
imp 10507 10517
+ 6230 96
s 10519
+ 10520 0
= 10521 20
imp 10522 83
all 10523
imp 10524 83
= 10521 8
imp 10526 83
all 10527
imp 10528 83
imp 92 10529
imp 10525 10530
all 10531
+ 97 9
+ 10533 20
s 10486
spec 109 10535 353
spec 10532 10534 10536
spec 10518 10486 10537
+ 10535 1
= 10539 10534
spec 10496 1 353
+ 10479 1
= 10542 0
+ 55 2020
= 0 10489
= 10489 0
+ 55 1289
+ 51 1122
+ 10547 10548
+ 1289 1122
= 10550 2020
+ 430 1179
+ 10552 3112
= 10553 4634
+ 55 10552
+ 51 3112
+ 10555 10556
+ 55 4634
= 10557 10558
imp 10554 10559
imp 447 10560
+ 451 1189
+ 10562 3120
= 10563 8
+ 55 10562
+ 10565 3184
= 10566 476
imp 10564 10567
imp 447 10568
all 10569
+ 468 1200
+ 10571 3132
= 10572 8
+ 55 10571
+ 10574 3192
= 10575 213
imp 10573 10576
imp 481 10577
all 10578
all 10579
+ 485 2873
+ 10581 96
= 10582 8
+ 55 10581
+ 10584 504
= 10585 213
imp 10583 10586
imp 481 10587
all 10588
all 10589
all 10590
spec 520 1289 533
spec 10591 1122 10592
spec 10580 54 10593
spec 10570 2020 10594
spec 10561 0 10595
mp 447 10596 539
= 1180 1947
= 1183 1950
imp 10598 10599
imp 447 10600
= 1193 476
imp 1191 10602
imp 447 10603
all 10604
+ 1200 2114
= 10606 8
+ 1203 2117
= 10608 213
imp 10607 10609
imp 481 10610
all 10611
all 10612
+ 2873 96
= 10614 8
+ 55 2873
+ 10616 504
= 10617 213
imp 10615 10618
imp 481 10619
all 10620
all 10621
all 10622
spec 520 1170 533
spec 10623 925 10624
spec 10613 54 10625
spec 10605 456 10626
spec 10601 8 10627
mp 447 10628 539
= 1229 1989
imp 4914 10630
imp 544 10631
= 1237 476
imp 1235 10633
imp 544 10634
all 10635
+ 1245 2156
= 10637 213
imp 4920 10638
imp 563 10639
all 10640
all 10641
+ 2872 96
= 10643 8
+ 3021 577
= 10645 213
imp 10644 10646
imp 563 10647
all 10648
all 10649
all 10650
spec 593 455 606
spec 10651 685 10652
spec 10642 54 10653
spec 10636 455 10654
spec 10632 20 10655
mp 544 10656 612
spec 1262 96 1282
mp 447 10658 539
mp 447 10659 539
mp 1220 10657 10660
mp 1172 10629 10661
mp 10551 10597 10662
= 20 10548
= 10533 10547
+ 429 10552
= 10488 10666
+ 10666 0
= 10489 10668
imp 1062 10669
imp 10667 10670
= 10502 8
= 10503 11
imp 3313 10673
imp 10672 10674
all 10675
+ 202 96
+ 10677 1502
= 10678 8
+ 10678 20
= 10680 11
imp 183 10681
imp 10679 10682
all 10683
all 10684
spec 190 10533 353
spec 10685 20 10686
spec 10676 10547 10687
spec 10671 10548 10688
= 10488 0
+ 55 1055
+ 51 651
+ 10691 10692
+ 1055 651
= 10694 1289
+ 3907 3109
= 10696 10552
+ 55 3907
+ 51 3109
+ 10698 10699
= 10700 10555
imp 10697 10701
imp 447 10702
+ 3913 3118
= 10704 8
+ 55 3913
+ 10706 3403
= 10707 476
imp 10705 10708
imp 447 10709
all 10710
+ 3922 3130
= 10712 8
+ 55 3922
+ 10714 3411
= 10715 213
imp 10713 10716
imp 481 10717
all 10718
all 10719
+ 3934 96
= 10721 8
+ 55 3934
+ 10723 504
= 10724 213
imp 10722 10725
imp 481 10726
all 10727
all 10728
all 10729
spec 520 1055 533
spec 10730 651 10731
spec 10720 54 10732
spec 10711 1289 10733
spec 10703 0 10734
mp 447 10735 539
+ 924 450
= 10737 1170
+ 934 467
= 10739 1179
+ 938 473
= 10741 1182
imp 10740 10742
imp 544 10743
+ 945 484
= 10745 8
+ 949 490
= 10747 476
imp 10746 10748
imp 544 10749
all 10750
+ 959 500
= 10752 8
+ 962 503
= 10754 213
imp 10753 10755
imp 563 10756
all 10757
all 10758
+ 3933 96
= 10760 8
+ 4004 577
= 10762 213
imp 10761 10763
imp 563 10764
all 10765
all 10766
all 10767
spec 593 924 606
spec 10768 450 10769
spec 10759 54 10770
spec 10751 1170 10771
spec 10744 8 10772
mp 544 10773 612
= 2355 455
+ 988 556
= 10776 1228
imp 5125 10777
imp 735 10778
= 5126 8
+ 997 566
= 10781 747
imp 10780 10782
imp 735 10783
all 10784
+ 1007 576
= 10786 213
imp 5133 10787
imp 752 10788
all 10789
all 10790
+ 3932 96
= 10792 8
+ 4038 504
= 10794 213
imp 10793 10795
imp 752 10796
all 10797
all 10798
all 10799
spec 776 452 777
spec 10800 449 10801
spec 10791 1 10802
spec 10785 455 10803
spec 10779 20 10804
mp 735 10805 783
spec 2380 96 2393
mp 447 10807 539
mp 544 10808 612
mp 10775 10806 10809
mp 10738 10774 10810
mp 10695 10736 10811
= 9 10692
= 97 10691
+ 429 3907
= 1481 10815
+ 10815 0
= 10488 10817
imp 1819 10818
imp 10816 10819
= 1068 8
= 10502 11
imp 3525 10822
imp 10821 10823
all 10824
= 10677 8
+ 10677 20
= 10827 11
imp 183 10828
imp 10826 10829
all 10830
all 10831
spec 190 97 353
spec 10832 9 10833
spec 10825 10691 10834
spec 10820 10692 10835
= 1481 0
+ 51 1055
+ 436 686
+ 55 10839
+ 10838 10840
+ 1055 10839
= 10842 1055
+ 51 3907
+ 55 3338
+ 10844 10845
= 10846 10698
imp 4130 10847
imp 544 10848
= 4131 8
+ 3962 3404
= 10851 476
imp 10850 10852
imp 544 10853
all 10854
+ 3969 3412
= 10856 213
imp 4139 10857
imp 563 10858
all 10859
all 10860
+ 3977 577
= 10862 213
imp 10722 10863
imp 563 10864
all 10865
all 10866
all 10867
spec 593 1055 606
spec 10868 10839 10869
spec 10861 54 10870
spec 10855 1055 10871
spec 10849 0 10872
mp 544 10873 612
+ 938 1951
= 10875 938
imp 4171 10876
imp 735 10877
= 4173 747
imp 1403 10879
imp 735 10880
all 10881
= 4179 213
imp 4178 10883
imp 752 10884
all 10885
all 10886
+ 4004 504
= 10888 213
imp 10761 10889
imp 752 10890
all 10891
all 10892
all 10893
spec 776 924 777
spec 10894 686 10895
spec 10887 1 10896
spec 10882 924 10897
spec 10878 8 10898
mp 735 10899 783
= 1427 988
imp 4208 10901
imp 735 10902
= 1432 747
imp 996 10904
imp 735 10905
all 10906
= 4215 213
imp 4214 10908
imp 752 10909
all 10910
all 10911
spec 10800 685 10801
spec 10912 1 10913
spec 10907 452 10914
spec 10903 20 10915
mp 735 10916 783
spec 1024 96 1047
mp 447 10918 539
mp 735 10919 783
mp 979 10917 10920
mp 1390 10900 10921
mp 10843 10874 10922
= 0 10840
= 96 10838
= 111 3908
+ 3908 0
= 1481 10927
imp 88 10928
imp 10926 10929
spec 9288 0 9289
spec 1072 10838 10931
spec 10930 10840 10932
= 0 3908
= 3908 0
+ 1 1055
= 4283 5
= 3907 0
= 4287 5
= 934 0
= 4291 5
= 469 0
= 469 2
refl 452
law 10944
subst 10943 451 96 3864 10945
subst 10942 3854 96 3856 10946
refl 1087
law 10948
subst 10941 452 96 10947 10949
+ 0 469
= 934 10951
refl 924
law 10953
subst 10952 195 1 884 10954
subst 10940 1087 1035 10950 10955
subst 10940 1035 96 3841 10956
refl 1083
law 10958
subst 10939 924 96 10957 10959
+ 0 934
= 3907 10961
refl 1055
law 10963
subst 10962 436 1 894 10964
subst 10938 1083 1035 10960 10965
subst 10938 1035 96 3841 10966
refl 10936
law 10968
subst 10937 1055 96 10967 10969
+ 0 3907
= 3908 10971
refl 10838
law 10973
subst 10972 51 1 1114 10974
subst 10935 10936 1035 10970 10975
subst 10935 1035 96 3841 10976
subst 10934 10838 96 10977 10974
mp 10925 10933 10978
= 0 3339
= 3339 0
+ 0 10839
= 3798 11
= 3338 0
+ 1 686
= 3802 5
= 696 0
= 3734 5
= 695 0
= 695 2
refl 685
law 10991
subst 10990 448 1 3749 10992
subst 10989 734 1 878 10993
refl 880
law 10995
subst 10988 685 1 10994 10996
+ 0 695
= 696 10998
refl 686
law 11000
subst 10999 195 1 884 11001
subst 10987 880 734 10997 11002
subst 10987 734 1 878 11003
refl 10985
law 11005
subst 10986 686 1 11004 11006
+ 0 696
= 3338 11008
refl 10839
law 11010
subst 11009 436 1 894 11011
subst 10984 10985 734 11007 11012
subst 10984 734 1 878 11013
refl 10982
law 11015
subst 10983 10839 1 11014 11016
+ 0 3338
= 3339 11018
refl 10840
law 11020
subst 11019 55 0 905 11021
subst 10981 10982 2 11017 11022
subst 10981 2 0 872 11023
subst 10980 10840 0 11024 11021
mp 10924 10979 11025
subst 10837 10841 10691 10923 11026
mp 10814 10836 11027
+ 51 817
+ 51 868
+ 11029 11030
+ 817 868
= 11032 651
+ 51 3527
+ 51 3530
+ 11034 11035
= 11036 10699
imp 3594 11037
imp 735 11038
= 3595 8
= 3599 747
imp 11040 11041
imp 735 11042
all 11043
= 3607 213
imp 3604 11045
imp 752 11046
all 11047
all 11048
+ 3561 96
= 11050 8
+ 3614 504
= 11052 213
imp 11051 11053
imp 752 11054
all 11055
all 11056
all 11057
spec 776 817 777
spec 11058 868 11059
spec 11049 1 11060
spec 11044 651 11061
spec 11039 0 11062
mp 735 11063 783
= 701 473
imp 3442 11065
imp 544 11066
= 712 476
imp 709 11068
imp 544 11069
all 11070
= 3642 213
imp 3449 11072
imp 563 11073
all 11074
all 11075
+ 3143 96
= 11077 8
+ 3647 577
= 11079 213
imp 11078 11080
imp 563 11081
all 11082
all 11083
all 11084
spec 593 450 606
spec 11085 686 11086
spec 11076 54 11087
spec 11071 450 11088
spec 11067 8 11089
mp 544 11090 612
= 746 556
imp 3265 11092
imp 735 11093
= 756 747
imp 754 11095
imp 735 11096
all 11097
= 3474 213
imp 3272 11099
imp 752 11100
all 11101
all 11102
+ 2867 96
= 11104 8
+ 3280 504
= 11106 213
imp 11105 11107
imp 752 11108
all 11109
all 11110
all 11111
spec 776 449 777
spec 11112 685 11113
spec 11103 1 11114
spec 11098 449 11115
spec 11094 20 11116
mp 735 11117 783
spec 789 96 809
mp 735 11119 783
mp 447 11120 539
mp 737 11118 11121
mp 688 11091 11122
mp 11033 11064 11123
= 8 11030
= 54 11029
+ 3528 0
= 824 11127
imp 183 11128
imp 3688 11129
spec 1855 11029 1856
spec 11130 11030 11131
spec 838 817 840
= 54 450
spec 844 450 850
= 54 449
spec 854 449 860
spec 3696 54 3702
mp 852 11138 863
mp 11136 11137 11139
mp 11134 11135 11140
mp 818 11133 11141
mp 11126 11132 11142
= 0 3531
= 3531 0
+ 1 868
= 3726 5
= 3530 0
= 3730 28
refl 874
law 11150
subst 11149 686 1 11004 11151
= 3530 11008
refl 868
law 11154
subst 11153 429 8 1141 11155
subst 11148 874 1131 11152 11156
subst 11148 1131 8 1133 11157
refl 11146
law 11159
subst 11147 868 8 11158 11160
+ 0 3530
= 3531 11162
refl 11030
law 11164
subst 11163 51 1 1114 11165
subst 11145 11146 1125 11161 11166
subst 11145 1125 8 1126 11167
subst 11144 11030 8 11168 11165
mp 11125 11143 11169
subst 1820 11031 10692 11124 11170
subst 1819 676 10692 11171 1862
mp 10813 11028 11172
subst 10690 10693 10547 10812 11173
mp 10665 10689 11174
= 0 3113
= 3113 0
+ 1 1122
= 3846 5
= 3112 0
= 3850 5
= 935 0
= 3857 97
refl 1135
law 11184
subst 11183 685 1 10994 11185
= 935 10998
refl 925
law 11188
subst 11187 430 20 1094 11189
subst 11182 1135 1090 11186 11190
subst 11182 1090 20 1092 11191
refl 1128
law 11193
subst 11181 925 20 11192 11194
+ 0 935
= 3112 11196
refl 1122
law 11198
subst 11197 436 1 894 11199
subst 11180 1128 1080 11195 11200
subst 11180 1080 20 1081 11201
refl 11178
law 11203
subst 11179 1122 20 11202 11204
+ 0 3112
= 3113 11206
refl 10548
law 11208
subst 11207 51 1 1114 11209
subst 11177 11178 1080 11205 11210
subst 11177 1080 20 1081 11211
subst 11176 10548 20 11212 11209
mp 10664 11175 11213
subst 10546 10549 10544 10663 11214
refl 10534
law 11216
subst 10545 10534 10544 11215 11217
+ 51 10839
+ 10544 11219
+ 2020 10839
= 11221 2020
+ 51 3338
+ 10558 11223
= 11224 10558
imp 4837 11225
imp 447 11226
= 4838 8
+ 4680 4133
= 11229 476
imp 11228 11230
imp 447 11231
all 11232
= 8710 213
imp 4846 11234
imp 481 11235
all 11236
all 11237
+ 4660 96
= 11239 8
+ 4695 504
= 11241 213
imp 11240 11242
imp 481 11243
all 11244
all 11245
all 11246
spec 520 2020 533
spec 11247 10839 11248
spec 11238 54 11249
spec 11233 2020 11250
spec 11227 0 11251
mp 447 11252 539
= 1952 1950
imp 4878 11254
imp 447 11255
= 1962 476
imp 1959 11257
imp 447 11258
all 11259
= 4885 213
imp 4884 11261
imp 481 11262
all 11263
all 11264
+ 4659 96
= 11266 8
+ 4732 504
= 11268 213
imp 11267 11269
imp 481 11270
all 11271
all 11272
all 11273
spec 520 456 533
spec 11274 686 11275
spec 11265 54 11276
spec 11260 456 11277
spec 11256 8 11278
mp 447 11279 539
= 1990 1989
imp 4914 11281
imp 447 11282
= 1996 476
imp 1235 11284
imp 447 11285
all 11286
= 4921 213
imp 4920 11288
imp 481 11289
all 11290
all 11291
+ 4753 504
= 11293 213
imp 10644 11294
imp 481 11295
all 11296
all 11297
all 11298
spec 520 455 533
spec 11299 685 11300
spec 11292 54 11301
spec 11287 455 11302
spec 11283 20 11303
mp 447 11304 539
mp 1220 11305 10660
mp 1941 11280 11306
mp 11222 11253 11307
= 1 11219
= 10535 10544
= 10479 4635
+ 4635 0
= 10542 11312
imp 2022 11313
imp 11311 11314
= 10500 8
+ 10500 1
= 11317 11
imp 2022 11318
imp 11316 11319
all 11320
= 10520 8
+ 10520 20
= 11323 11
imp 183 11324
imp 11322 11325
all 11326
all 11327
spec 190 10535 353
spec 11328 1 11329
spec 11321 10544 11330
spec 11315 11219 11331
= 10479 0
+ 54 10486
+ 54 10478
= 11335 0
+ 429 453
+ 55 11337
+ 11029 11338
+ 817 11337
= 11340 2020
+ 430 470
+ 3527 11342
= 11343 4634
+ 55 11342
+ 11034 11345
= 11346 10558
imp 11344 11347
imp 544 11348
+ 3536 8806
= 11350 8
+ 55 8806
+ 3597 11352
= 11353 476
imp 11351 11354
imp 544 11355
all 11356
+ 3548 8815
= 11358 8
+ 55 8815
+ 3605 11360
= 11361 213
imp 11359 11362
imp 563 11363
all 11364
all 11365
+ 3614 577
= 11367 213
imp 11051 11368
imp 563 11369
all 11370
all 11371
all 11372
spec 593 817 606
spec 11373 11337 11374
spec 11366 54 11375
spec 11357 2020 11376
spec 11349 0 11377
mp 544 11378 612
= 471 1947
= 2056 1950
imp 11380 11381
imp 544 11382
= 2062 476
imp 489 11384
imp 544 11385
all 11386
+ 500 4998
= 11388 8
+ 718 8963
= 11390 213
imp 11389 11391
imp 563 11392
all 11393
all 11394
spec 11085 453 11086
spec 11395 54 11396
spec 11387 456 11397
spec 11383 8 11398
mp 544 11399 612
= 558 1989
imp 4024 11401
imp 544 11402
= 568 476
imp 565 11404
imp 544 11405
all 11406
+ 576 5134
= 11408 213
imp 4030 11409
imp 563 11410
all 11411
all 11412
+ 3280 577
= 11414 213
imp 11105 11415
imp 563 11416
all 11417
all 11418
all 11419
spec 593 449 606
spec 11420 452 11421
spec 11413 54 11422
spec 11407 455 11423
spec 11403 20 11424
mp 544 11425 612
spec 620 96 643
mp 544 11427 612
mp 447 11428 539
mp 546 11426 11429
mp 457 11400 11430
mp 11341 11379 11431
= 10486 11338
= 10478 0
= 11335 11127
imp 11434 11435
imp 3688 11436
= 10499 0
+ 54 10499
= 11439 11
imp 11438 11440
imp 823 11441
all 11442
spec 829 10486 830
spec 11443 11029 11444
spec 11437 11338 11445
mp 11126 11446 11142
+ 51 11337
+ 11448 10840
+ 11337 10839
= 11450 11337
+ 11342 3338
= 11452 11342
+ 51 11342
+ 11454 10845
= 11455 11345
imp 11453 11456
imp 544 11457
+ 8806 3345
= 11459 8
+ 51 8806
+ 11461 3404
= 11462 476
imp 11460 11463
imp 544 11464
all 11465
+ 8815 3357
= 11467 8
+ 8923 3412
= 11469 213
imp 11468 11470
imp 563 11471
all 11472
all 11473
+ 8827 96
= 11475 8
+ 8930 577
= 11477 213
imp 11476 11478
imp 563 11479
all 11480
all 11481
all 11482
spec 593 11337 606
spec 11483 10839 11484
spec 11474 54 11485
spec 11466 11337 11486
spec 11458 0 11487
mp 544 11488 612
+ 453 686
= 11490 453
+ 470 696
= 11492 470
+ 2055 1951
= 11494 2055
imp 11493 11495
imp 447 11496
+ 487 707
= 11498 8
+ 2061 1961
= 11500 476
imp 11499 11501
imp 447 11502
all 11503
+ 4998 3356
= 11505 8
+ 8963 3450
= 11507 213
imp 11506 11508
imp 481 11509
all 11510
all 11511
+ 5010 96
= 11513 8
+ 8968 504
= 11515 213
imp 11514 11516
imp 481 11517
all 11518
all 11519
all 11520
spec 520 453 533
spec 11521 686 11522
spec 11512 54 11523
spec 11504 453 11524
spec 11497 8 11525
mp 447 11526 539
+ 557 745
= 11528 557
imp 4208 11529
imp 447 11530
+ 567 755
= 11532 476
imp 996 11533
imp 447 11534
all 11535
+ 5134 3473
= 11537 213
imp 4214 11538
imp 481 11539
all 11540
all 11541
+ 5142 504
= 11543 213
imp 10793 11544
imp 481 11545
all 11546
all 11547
all 11548
spec 520 452 533
spec 11549 685 11550
spec 11542 54 11551
spec 11536 452 11552
spec 11531 20 11553
mp 447 11554 539
mp 979 11555 10920
mp 11491 11527 11556
mp 11451 11489 11557
= 10485 11448
+ 436 11342
= 10477 11560
+ 11560 0
= 10478 11562
imp 88 11563
imp 11561 11564
= 6239 8
= 10499 11
imp 183 11567
imp 11566 11568
all 11569
= 6230 8
+ 6230 20
= 11572 11
imp 183 11573
imp 11571 11574
all 11575
all 11576
spec 190 10485 353
spec 11577 0 11578
spec 11570 11448 11579
spec 11565 10840 11580
= 10477 0
+ 436 453
+ 51 11583
+ 11030 11584
+ 868 11583
= 11586 11337
+ 3530 4981
= 11588 11342
+ 51 4981
+ 11035 11590
= 11591 11454
imp 11589 11592
imp 735 11593
= 9154 8
+ 3598 5046
= 11596 747
imp 11595 11597
imp 735 11598
all 11599
= 9156 8
= 9158 213
imp 11601 11602
imp 752 11603
all 11604
all 11605
+ 3563 96
= 11607 8
+ 3615 504
= 11609 213
imp 11608 11610
imp 752 11611
all 11612
all 11613
all 11614
spec 776 868 777
spec 11615 11583 11616
spec 11606 1 11617
spec 11600 11337 11618
spec 11594 0 11619
mp 735 11620 783
+ 686 453
= 11622 453
+ 696 470
= 11624 470
+ 700 474
= 11626 2055
imp 11625 11627
imp 447 11628
= 9193 8
+ 711 491
= 11631 476
imp 11630 11632
imp 447 11633
all 11634
= 9195 8
= 9197 213
imp 11636 11637
imp 481 11638
all 11639
all 11640
+ 3369 96
= 11642 8
+ 3648 504
= 11644 213
imp 11643 11645
imp 481 11646
all 11647
all 11648
all 11649
spec 520 686 533
spec 11650 453 11651
spec 11641 54 11652
spec 11635 453 11653
spec 11629 8 11654
mp 447 11655 539
= 2139 469
+ 745 557
= 11658 557
imp 11657 11659
imp 544 11660
+ 755 567
= 11662 476
imp 2147 11663
imp 544 11664
all 11665
= 9233 8
= 9235 213
imp 11667 11668
imp 563 11669
all 11670
all 11671
+ 3146 96
= 11673 8
+ 3479 577
= 11675 213
imp 11674 11676
imp 563 11677
all 11678
all 11679
all 11680
spec 593 685 606
spec 11681 452 11682
spec 11672 54 11683
spec 11666 452 11684
spec 11661 20 11685
mp 544 11686 612
spec 2173 96 2193
mp 544 11688 612
mp 735 11689 783
mp 2134 11687 11690
mp 11623 11656 11691
mp 11587 11621 11692
= 184 11584
= 20 3531
+ 3531 0
= 10477 11696
imp 659 11697
imp 11695 11698
= 6239 11
imp 5196 11700
imp 182 11701
all 11702
spec 1708 184 1709
spec 11703 11030 11704
spec 11699 11584 11705
mp 11125 11706 11169
+ 10838 10548
+ 1055 1122
= 11709 11583
+ 10844 10556
= 11711 11590
imp 5235 11712
imp 735 11713
= 5236 8
= 5238 747
imp 11715 11716
imp 735 11717
all 11718
= 5244 213
imp 5243 11720
imp 752 11721
all 11722
all 11723
+ 3977 504
= 11725 213
imp 10722 11726
imp 752 11727
all 11728
all 11729
all 11730
spec 776 1055 777
spec 11731 1122 11732
spec 11724 1 11733
spec 11719 11583 11734
spec 11714 0 11735
mp 735 11736 783
= 940 474
imp 5262 11738
imp 735 11739
= 951 747
imp 948 11741
imp 735 11742
all 11743
= 5269 213
imp 5268 11745
imp 752 11746
all 11747
all 11748
spec 10894 925 10895
spec 11749 1 11750
spec 11744 453 11751
spec 11740 8 11752
mp 735 11753 783
= 990 557
imp 4208 11755
imp 544 11756
= 999 476
imp 996 11758
imp 544 11759
all 11760
= 5290 213
imp 4214 11762
imp 563 11763
all 11764
all 11765
+ 4038 577
= 11767 213
imp 10793 11768
imp 563 11769
all 11770
all 11771
all 11772
spec 593 452 606
spec 11773 685 11774
spec 11766 54 11775
spec 11761 452 11776
spec 11757 20 11777
mp 544 11778 612
mp 979 11779 10920
mp 927 11754 11780
mp 11710 11737 11781
= 206 10927
imp 1062 11783
imp 10926 11784
= 284 11
imp 3313 11786
imp 1067 11787
all 11788
spec 9288 20 9289
spec 11789 10838 11790
spec 11785 10548 11791
mp 10925 11792 10978
mp 10664 11793 11213
subst 659 11708 11584 11782 11794
mp 11694 11707 11795
subst 11582 11585 11448 11693 11796
mp 11559 11581 11797
mp 10924 11798 11025
subst 11434 11449 11338 11558 11799
mp 11433 11447 11800
subst 11336 11339 10544 11432 11801
spec 193 10486 353
subst 11333 11334 10544 11802 11803
mp 11310 11332 11804
= 1 10839
spec 2221 10839 2222
= 1 686
spec 2226 686 2227
= 1 685
spec 2231 685 2232
spec 5426 1 5427
mp 2229 11812 2235
mp 11810 11811 11813
mp 11808 11809 11814
mp 11806 11807 11815
mp 11309 11805 11816
subst 10543 11220 10544 11308 11817
subst 10543 10544 10534 11218 11818
mp 10540 10541 11819
intro 11820
mp 10498 10538 11821
+ 10488 0
= 11823 10477
imp 11824 83
all 11825
imp 11826 83
+ 10502 0
= 11828 6239
imp 11829 83
all 11830
imp 11831 83
+ 6239 8
= 10508 11833
imp 11834 83
all 11835
imp 11836 83
imp 10468 11837
imp 11832 11838
+ 10678 0
= 11840 6230
imp 11841 83
all 11842
imp 11843 83
+ 10680 0
+ 6230 8
= 11845 11846
imp 11847 83
all 11848
imp 11849 83
imp 92 11850
imp 11844 11851
all 11852
+ 2786 111
+ 11854 2667
+ 11855 0
= 11856 96
imp 11857 83
all 11858
imp 11859 83
+ 11855 20
+ 11861 0
= 11862 119
imp 11863 83
all 11864
imp 11865 83
imp 92 11866
imp 11860 11867
all 11868
all 11869
spec 128 10533 353
spec 11870 10485 11871
spec 11853 20 11872
spec 11839 0 11873
+ 1481 0
= 11875 20
imp 11876 83
all 11877
imp 11878 83
= 2604 96
imp 11880 83
all 11881
imp 11882 83
= 11828 119
imp 11884 83
all 11885
imp 11886 83
imp 1570 11887
imp 11883 11888
+ 10677 0
= 11890 111
imp 11891 83
all 11892
imp 11893 83
+ 10827 0
= 11895 1481
imp 11896 83
all 11897
imp 11898 83
imp 92 11899
imp 11894 11900
all 11901
+ 11854 0
= 11903 96
imp 11904 83
all 11905
imp 11906 83
+ 11854 20
+ 11908 0
= 11909 119
imp 11910 83
all 11911
imp 11912 83
imp 92 11913
imp 11907 11914
all 11915
all 11916
spec 128 97 353
spec 11917 8 11918
spec 11902 9 11919
spec 11889 184 11920
= 2604 8
imp 11922 83
all 11923
imp 11924 83
imp 10837 11925
spec 94 97 353
spec 11926 8 11927
mp 102 11928 353
mp 11879 11921 11929
mp 299 11930 353
mp 11827 11874 11931
mp 105 11932 353
mp 10494 11822 11933
mp 10484 10487 11934
intro 11935
mp 10464 10476 11936
intro 11937
intro 11938
gen 11939
gen 11940
gen 11941
gen 11942
mp 309 353 11943
spec 173 0 353
spec 172 8 11945
s 270
+ 11947 0
= 11948 270
imp 11949 83
all 11950
imp 11951 83
spec 143 10 353
+ 9 130
+ 11954 0
= 11955 270
imp 11956 83
all 11957
imp 11958 83
= 11948 11954
imp 11960 83
all 11961
imp 11962 83
s 665
+ 11964 0
+ 130 282
= 11965 11966
imp 11967 83
all 11968
imp 11969 83
+ 11966 0
= 11971 8
imp 11972 83
all 11973
imp 11974 83
= 11965 8
imp 11976 83
all 11977
imp 11978 83
imp 11975 11979
imp 11970 11980
s 2768
+ 11982 0
= 11983 20
imp 11984 83
all 11985
imp 11986 83
= 11983 8
imp 11988 83
all 11989
imp 11990 83
imp 92 11991
imp 11987 11992
all 11993
+ 147 9
s 10
spec 109 11996 353
spec 11994 11995 11997
spec 11981 10 11998
+ 11996 1
= 12000 11995
spec 11961 1 353
+ 11947 1
= 12003 0
+ 429 2816
+ 55 12005
= 0 11954
= 11954 0
+ 2344 1765
+ 1596 1589
= 12010 12005
+ 437 431
+ 430 2816
= 12012 12013
+ 2350 1769
+ 55 12013
= 12015 12016
imp 12014 12017
imp 447 12018
+ 449 455
= 12020 8
+ 2357 1221
= 12022 476
imp 12021 12023
imp 447 12024
all 12025
= 3000 8
+ 2365 1228
= 12028 213
imp 12027 12029
imp 481 12030
all 12031
all 12032
+ 3004 504
= 12034 213
imp 1621 12035
imp 481 12036
all 12037
all 12038
all 12039
spec 520 1596 533
spec 12040 1589 12041
spec 12033 54 12042
spec 12026 12005 12043
spec 12019 0 12044
mp 447 12045 539
spec 3050 8 3063
mp 544 12047 612
mp 3045 12048 3074
mp 12011 12046 12049
+ 429 437
= 9 12051
+ 12051 0
= 11954 12053
imp 1819 12054
imp 12052 12055
= 11966 11
imp 3525 12057
imp 658 12058
all 12059
spec 670 9 671
spec 12060 2344 12061
spec 12056 1765 12062
mp 2398 12063 2446
mp 1803 12064 1863
subst 12008 12009 12006 12050 12065
refl 11995
law 12067
subst 12007 11995 12006 12066 12068
+ 12006 2452
+ 12005 1661
= 12071 12005
+ 12013 679
= 12073 12013
+ 12016 2454
= 12075 12016
imp 12074 12076
imp 447 12077
+ 451 2816
+ 12079 685
= 12080 8
+ 55 12079
+ 12082 738
= 12083 476
imp 12081 12084
imp 447 12085
all 12086
= 4527 8
+ 55 2817
+ 12089 745
= 12090 213
imp 12088 12091
imp 481 12092
all 12093
all 12094
+ 2840 96
= 12096 8
+ 3006 504
= 12098 213
imp 12097 12099
imp 481 12100
all 12101
all 12102
all 12103
spec 520 12005 533
spec 12104 1661 12105
spec 12095 54 12106
spec 12087 12005 12107
spec 12078 0 12108
mp 447 12109 539
spec 4573 8 4596
mp 447 12111 539
mp 4569 12112 4599
mp 12072 12110 12113
= 11996 12006
+ 429 12013
= 11947 12116
+ 12116 0
= 12003 12118
imp 2022 12119
imp 12117 12120
= 11964 8
+ 11964 1
= 12123 11
imp 2022 12124
imp 12122 12125
all 12126
= 11982 8
+ 11982 20
= 12129 11
imp 183 12130
imp 12128 12131
all 12132
all 12133
spec 190 11996 353
spec 12134 1 12135
spec 12127 12006 12136
spec 12121 2452 12137
= 11947 0
+ 54 10
+ 54 270
= 12141 0
+ 1597 1590
+ 1603 1606
= 12144 12016
imp 12014 12145
imp 544 12146
+ 547 550
= 12148 476
imp 12021 12149
imp 544 12150
all 12151
+ 556 1989
= 12153 213
imp 12027 12154
imp 563 12155
all 12156
all 12157
spec 1628 1589 1629
spec 12158 54 12159
spec 12152 12005 12160
spec 12147 0 12161
mp 544 12162 612
mp 12011 12163 12049
= 10 1590
= 12141 1642
imp 1588 12166
imp 834 12167
+ 54 665
= 12169 11
imp 3335 12170
imp 823 12171
all 12172
spec 829 10 830
spec 12173 1597 12174
spec 12168 1590 12175
mp 1640 12176 1658
mp 12165 12177 1866
subst 12142 12143 12006 12164 12178
spec 193 10 353
subst 12139 12140 12006 12179 12180
mp 12115 12138 12181
mp 2482 12182 2586
subst 12004 12070 12006 12114 12183
subst 12004 12006 11995 12069 12184
mp 12001 12002 12185
intro 12186
mp 11963 11999 12187
= 131 282
imp 12189 83
all 12190
imp 12191 83
= 11971 283
imp 12193 83
all 12194
imp 12195 83
imp 1570 12196
imp 12192 12197
= 1488 1502
imp 12199 83
all 12200
imp 12201 83
+ 1502 8
= 1493 12203
imp 12204 83
all 12205
imp 12206 83
imp 92 12207
imp 12202 12208
all 12209
spec 1517 9 1518
spec 12210 9 12211
spec 12198 0 12212
mp 313 12213 353
mp 166 12214 353
mp 11959 12188 12215
mp 11952 11953 12216
intro 12217
mp 224 9945 12218
mp 158 11946 12219
mp 263 6229 2621
mp 92 12220 12221
intro 12222
intro 12223
gen 12224
gen 12225
mp 317 11944 12226
intro 12227
mp 320 10463 12228
intro 12229
mp 323 6226 12230
intro 12231
mp 326 2702 12232
intro 12233
mp 329 2625 12234
intro 12235
mp 332 2280 12236
intro 12237
mp 335 2279 12238
intro 12239
mp 338 2278 12240
intro 12241
mp 341 1877 12242
intro 12243
mp 344 1532 12244
intro 12245
intro 12246
= 16 45
= 8 20
imp 12248 12249
spec 49 0 353
spec 48 8 12251
spec 12250 20 12252
mp 233 353 353
intro 12254
intro 12255
mp 241 353 12256
intro 12257
dne 12258
= 21 21
spec 229 8 353
refl 21
law 12262
mp 12260 12261 12263
intro 12264
mp 231 12259 12265
mp 232 12253 12266
intro 12267
gen 12268
gen 12269
gen 12270
mp 247 12247 12271
intro 12272
imp 158 83
spec 180 0 353
spec 179 8 12275
mp 12274 12276 353
mp 166 353 12277
intro 12278
dne 12279
intro 12280
gen 12281
gen 12282
mp 227 12273 12283
intro 12284
* 2786 8
+ 12286 203
* 202 8
+ 12288 111
+ 12287 12289
= 12290 0
* 204 0
+ 12292 206
* 2787 8
+ 12294 284
= 12295 0
+ 70 206
* 96 8
+ 12298 284
+ 12298 0
= 12299 12300
refl 12297
law 12302
subst 12301 206 8 353 12303
+ 64 284
= 12295 12305
refl 12293
law 12307
subst 12306 204 20 353 12308
subst 12296 12297 213 12304 12309
* 0 203
* 0 202
+ 12312 2318
+ 12311 12313
= 0 12295
+ 12311 12312
+ 12316 2318
* 8 202
* 8 2786
+ 12318 12319
+ 12320 0
+ 12319 0
+ 12318 12322
= 12321 12323
* 20 2786
+ 12325 8
+ 12326 0
+ 12325 11
= 12327 12328
all 12329
spec 26 12311 353
spec 12330 12312 12331
spec 12324 2318 12332
+ 12316 206
+ 12320 284
= 12335 12321
+ 0 203
= 2599 12337
spec 18 111 353
spec 12338 96 12339
refl 12334
law 12341
subst 12336 206 2318 12340 12342
+ 0 284
= 12295 12344
= 12294 0
+ 203 202
* 12347 0
+ 202 2786
* 12349 8
= 12350 0
+ 210 208
+ 12288 12286
= 12353 0
+ 12311 208
+ 12318 12286
+ 12318 0
= 12356 12357
* 2786 0
* 0 2786
= 12359 12360
spec 66 202 353
spec 12361 0 12362
refl 12355
law 12364
subst 12358 208 12312 12363 12365
+ 0 12286
= 12353 12367
= 208 12312
spec 66 203 353
spec 12369 0 12370
refl 12352
law 12372
subst 12368 210 12311 12371 12373
subst 12354 12355 12316 12366 12374
* 12349 0
+ 208 12359
= 12376 12377
+ 2786 8
* 12379 0
+ 12359 59
= 12380 12381
all 12382
spec 80 203 353
spec 12383 202 12384
spec 12378 0 12385
subst 12351 12352 12316 12375 12386
= 12294 64
+ 0 2786
= 9813 12389
spec 18 202 353
spec 12390 203 12391
refl 12292
law 12393
subst 12388 204 12347 12392 12394
subst 12346 12348 12316 12387 12395
subst 12345 12292 12316 12396 12308
subst 12296 12334 12317 12343 12397
subst 12296 12317 12314 12333 12398
subst 12315 12293 12314 12399 12308
+ 12312 111
+ 12311 96
+ 12401 12402
+ 12319 203
+ 12318 111
+ 12404 12405
= 12406 0
+ 12311 2318
+ 12312 12408
+ 12319 12357
= 12410 12323
* 20 2886
+ 12412 11
+ 12412 0
+ 8 12414
= 12413 12415
all 12416
spec 37 12312 353
spec 12417 12311 12418
spec 12411 2318 12419
+ 111 12402
+ 12312 12421
+ 203 12405
+ 12319 12423
= 12424 12322
= 12423 0
+ 12311 206
+ 12318 284
= 12428 12357
refl 12427
law 12430
subst 12429 206 2318 12340 12431
+ 203 12357
+ 12318 2599
= 12433 12434
+ 202 11
+ 8 9798
= 12436 12437
all 12438
spec 37 111 353
spec 12439 12311 12440
spec 12435 96 12441
subst 12426 12427 12408 12432 12442
refl 12422
law 12444
subst 12425 12421 12408 12443 12445
+ 12404 0
+ 12319 2599
= 12447 12448
+ 12412 8
+ 12450 0
= 12451 12413
all 12452
spec 26 12312 353
spec 12453 111 12454
spec 12449 12402 12455
subst 12407 12422 12409 12446 12456
subst 12407 12409 12314 12420 12457
+ 12401 211
+ 12404 12289
= 12460 12447
+ 0 111
= 12289 12462
refl 211
law 12464
subst 12463 210 12311 12371 12465
refl 12459
law 12467
subst 12461 211 12402 12466 12468
+ 0 12289
= 12290 12470
= 12287 12337
refl 209
law 12473
subst 12472 208 12312 12363 12474
refl 212
law 12476
subst 12471 209 12401 12475 12477
subst 12291 12459 12403 12469 12478
subst 12291 12403 12314 12458 12479
subst 12291 12314 12293 12400 12480
subst 12291 12293 213 12310 12481
intro 12482
intro 12483
gen 12484
gen 12485
gen 12486
gen 12487
gen 12488
gen 12489
gen 12490
mp 223 12285 12491
intro 12492
+ 448 8
= 0 12494
= 12494 0
spec 6 0 353
= 12494 16
refl 196
law 12499
subst 12498 195 1 884 12500
subst 12496 5 0 12497 12501
subst 12495 196 0 12502 12500
subst 183 0 196 12503 353
intro 12504
gen 12505
gen 12506
gen 12507
mp 201 12493 12508
intro 12509
+ 0 54
spec 18 0 353
spec 17 54 12512
+ 8 54
= 0 12514
= 12514 0
s 2
s 1131
= 12518 147
refl 12517
law 12520
subst 12519 2 0 872 12521
addS 0 1
law 12523
subst 12516 12517 147 12522 12524
refl 12511
law 12526
subst 12515 12511 147 12525 12527
subst 675 12511 192 12513 12528
gen 12529
mp 194 12510 12530
intro 12531
= 2299 28
refl 2281
law 12534
subst 12533 20 0 353 12535
+ 0 96
= 206 12537
refl 184
law 12539
subst 12538 96 8 353 12540
subst 659 2281 11 12536 12541
intro 12542
intro 12543
gen 12544
gen 12545
gen 12546
gen 12547
mp 191 12532 12548
intro 12549
imp 243 83
spec 169 0 353
spec 168 8 12552
imp 10464 2715
spec 160 8 353
spec 12554 0 12555
mp 154 12556 353
mp 158 12553 12557
imp 183 105
spec 94 8 353
spec 12559 0 12560
refl 0
law 12562
subst 243 0 8 353 12563
mp 88 12561 12564
mp 92 353 12565
intro 12566
mp 12551 12558 12567
intro 12568
gen 12569
gen 12570
mp 181 12550 12571
intro 12572
imp 92 1570
imp 2660 12574
spec 1583 0 1584
spec 12575 8 12576
imp 183 83
imp 12578 1570
imp 105 12579
spec 169 8 353
spec 12580 0 12581
mp 92 12582 353
mp 162 12583 353
mp 166 12577 12584
mp 158 12585 353
mp 1557 1558 12586
intro 12587
dne 12588
intro 12589
intro 12590
gen 12591
gen 12592
mp 174 12573 12593
intro 12594
spec 152 0 353
mp 146 12596 353
spec 1505 0 353
= 12203 0
= 0 96
= 0 117
refl 119
law 12602
subst 12601 119 20 353 12603
refl 20
law 12605
subst 12600 20 119 12604 12606
= 12203 112
subst 2690 8 147 353 2692
+ 54 12537
+ 96 147
+ 111 9
= 0 12612
= 12612 0
+ 96 192
+ 111 676
= 12616 0
+ 54 97
+ 54 1481
= 12619 192
= 112 12462
spec 18 96 353
spec 12621 0 12622
refl 12618
law 12624
subst 12620 97 12537 12623 12625
+ 111 192
= 12627 3904
+ 203 11
+ 8 2599
= 12629 12630
all 12631
spec 37 96 353
spec 12632 54 12633
spec 12628 0 12634
subst 12617 12618 12610 12626 12635
= 12612 112
refl 12611
law 12638
subst 12637 147 192 12529 12639
subst 12614 12615 12610 12636 12640
subst 12613 12611 12610 12641 12639
+ 631 0
+ 3680 8
= 12644 0
+ 3680 0
= 12646 3904
+ 676 0
= 12648 1593
all 12649
spec 26 54 353
spec 12650 96 12651
spec 12647 0 12652
subst 12645 12618 12610 12626 12653
= 12203 16
+ 96 54
spec 12621 54 12622
+ 111 54
= 0 12658
= 12658 0
s 3854
s 4295
= 12662 147
refl 12661
law 12664
subst 12663 3854 96 3856 12665
addS 96 1
law 12667
subst 12660 12661 282 12666 12668
refl 12656
law 12670
subst 12659 12656 282 12669 12671
subst 7680 12656 631 12657 12672
refl 1488
law 12674
subst 12655 282 631 12673 12675
subst 12599 12643 12610 12654 12676
subst 12599 12610 12611 12642 12677
subst 12608 147 8 12609 12678
subst 12599 119 20 12607 12679
mp 2657 12598 12680
intro 12681
mp 1507 353 12682
intro 12683
gen 12684
mp 150 12597 12685
intro 12686
dne 12687
mp 2660 353 12688
intro 12689
= 96 97
subst 243 0 1 353 12563
= 0 3854
refl 1090
law 12694
subst 12693 1090 20 1092 12695
subst 12691 1 0 12692 12696
subst 1062 28 8 353 12697
mp 40 353 12698
intro 12699
dne 12700
mp 2660 353 12701
intro 12702
mp 146 12690 12703
intro 12704
dne 12705
mp 2660 353 12706
intro 12707
gen 12708
mp 91 353 12709
intro 12710
dne 12711
intro 12712
intro 12713
gen 12714
gen 12715
mp 170 12595 12716
intro 12717
= 11 130
imp 12719 83
all 12720
imp 12721 83
imp 224 12722
all 12723
imp 160 12724
all 12725
imp 86 83
= 11 1
imp 12728 83
all 12729
imp 12730 83
imp 12727 12731
all 12732
ind 160
spec 86 0 353
mp 86 353 12735
intro 12736
dne 12737
intro 12738
gen 12739
mp 12733 12734 12740
= 28 282
imp 12742 83
all 12743
imp 12744 83
= 11 1502
imp 12746 83
all 12747
imp 12748 83
spec 137 0 353
spec 136 20 12750
= 11 111
imp 12752 83
all 12753
imp 12754 83
imp 10469 12755
spec 12756 0 353
= 1503 9
imp 12758 83
all 12759
imp 12760 83
imp 10468 12761
spec 137 20 353
spec 12762 0 12763
mp 105 12764 353
subst 1580 147 8 12609 12765
mp 2660 353 12766
intro 12767
mp 10464 12757 12768
mp 2715 12751 12769
subst 12749 147 8 12609 12770
mp 12745 353 12771
intro 12772
gen 12773
mp 150 12597 12774
intro 12775
dne 12776
mp 12722 353 12777
intro 12778
= 11 282
imp 12780 83
all 12781
imp 12782 83
spec 86 9 353
subst 12783 1 0 12692 12784
mp 12722 353 12785
intro 12786
mp 146 12779 12787
intro 12788
dne 12789
intro 12790
gen 12791
intro 12792
gen 12793
mp 12726 12741 12794
mp 161 12718 12795
intro 12796
= 147 1
imp 12798 83
= 9 147
imp 12800 83
all 12801
imp 12802 83
imp 12799 12803
imp 152 12804
all 12805
imp 2229 83
= 1 147
imp 12808 83
all 12809
imp 12810 83
imp 12807 12811
ind 152
mp 2229 353 2235
intro 12814
dne 12815
intro 12816
mp 12812 12813 12817
= 147 147
spec 12801 0 353
refl 147
law 12821
mp 12819 12820 12822
intro 12823
intro 12824
intro 12825
gen 12826
mp 12806 12818 12827
mp 153 12797 12828
intro 12829
nz 0
law 12831
= 2332 1131
+ 0 9
= 12834 2
= 9 1
imp 12835 12836
+ 0 130
= 12838 16
imp 12839 658
all 12840
spec 49 147 353
spec 12841 1 12842
spec 12837 8 12843
= 0 1090
refl 1131
law 12846
subst 12845 1131 8 1133 12847
subst 1588 8 1131 12848 353
+ 824 8
= 12850 0
= 1594 192
= 28 45
spec 18 8 353
spec 12853 0 12854
refl 1593
law 12856
subst 12852 11 16 12855 12857
+ 824 0
= 12859 1313
spec 12650 8 12651
spec 12860 0 12861
subst 12851 1593 2507 12858 12862
= 270 16
spec 12853 54 12854
+ 20 54
= 0 12866
= 12866 0
s 1090
= 12869 147
refl 12518
law 12871
subst 12870 1131 8 1133 12872
addS 8 1
law 12874
subst 12868 12518 9 12873 12875
refl 12514
law 12877
subst 12867 12514 9 12876 12878
subst 1819 12514 676 12865 12879
subst 12864 9 676 12880 2651
subst 1588 12648 2507 12863 12881
subst 2649 10 2507 12882 2651
+ 8 192
+ 20 676
= 12885 0
+ 20 192
= 12887 1313
+ 96 11
+ 8 97
= 12889 12890
all 12891
spec 37 8 353
spec 12892 54 12893
spec 12888 0 12894
subst 12886 1593 2507 12858 12895
= 2289 28
subst 12897 147 192 12529 2450
subst 2343 12884 2507 12896 12898
subst 2343 2507 10 12883 12899
subst 2343 10 1131 12849 12900
mp 12833 12844 12901
mp 12798 12832 12902
mp 83 353 12903
intro 12904
gen 12905
mp 141 353 12906
intro 12907
dne 12908
intro 12909
gen 12910
mp 144 12830 12911
intro 12912
= 1488 130
imp 12914 83
all 12915
imp 12916 83
spec 12915 0 353
= 283 147
= 0 119
refl 28
law 12921
subst 12920 28 8 353 12922
subst 2690 8 28 12923 2692
+ 54 45
= 0 253
+ 45 54
+ 8 96
+ 12928 54
= 12929 0
+ 0 824
= 12884 1593
spec 37 0 353
spec 36 54 12933
spec 12932 20 12934
+ 0 12866
+ 8 12656
= 12937 11
= 97 12537
spec 18 20 353
spec 12939 54 12940
refl 12936
law 12942
subst 12938 12866 824 12941 12943
+ 12928 0
= 12945 12890
spec 26 0 353
spec 25 20 12947
spec 12946 54 12948
subst 12930 12936 12931 12944 12949
subst 12930 12931 12925 12935 12950
s 45
= 0 12929
+ 45 1
s 12954
+ 12928 1
s 12956
= 12957 147
add0 45
law 12959
refl 12955
law 12961
subst 12958 12954 45 12960 12962
addS 45 1
law 12964
subst 12930 12955 12952 12963 12965
refl 12927
law 12967
subst 12953 12927 12952 12966 12968
= 253 147
spec 12939 0 12940
refl 420
law 12972
subst 12970 28 45 12971 12973
subst 1312 12952 12927 12969 12974
subst 1312 12927 12925 12951 12975
subst 12926 420 12925 12976 12973
+ 631 8
= 12978 0
= 1314 192
refl 1313
law 12981
subst 12980 28 45 12971 12982
= 12643 12618
spec 12650 20 12651
spec 12984 0 12985
subst 12979 1313 12925 12983 12986
= 283 16
= 0 12656
= 12656 0
= 12661 147
refl 12869
law 12992
subst 12991 1090 20 1092 12993
addS 20 1
law 12995
subst 12990 12869 130 12994 12996
refl 12866
law 12998
subst 12989 12866 130 12997 12999
subst 3525 12866 824 12941 13000
subst 12988 130 824 13001 5569
subst 5174 12859 12925 12987 13002
subst 5174 12925 420 12977 13003
subst 12919 28 8 12924 13004
mp 132 12918 13005
intro 13006
mp 12917 353 13007
intro 13008
gen 13009
mp 91 353 13010
intro 13011
dne 13012
intro 13013
gen 13014
gen 13015
mp 138 12913 13016
intro 13017
= 9862 117
imp 13019 83
all 13020
imp 13021 83
= 9867 405
imp 13023 83
all 13024
imp 13025 83
+ 405 11
= 13027 117
spec 13024 11 353
+ 6260 21
= 13030 12537
= 0 203
= 0 2727
refl 1494
law 13034
subst 13033 1494 111 353 13035
refl 111
law 13037
subst 13032 111 1494 13036 13038
= 13030 10399
= 0 1481
refl 97
law 13042
subst 13041 97 20 353 13043
subst 12600 20 97 13044 12606
= 13030 0
+ 96 203
+ 8 13047
+ 0 13048
+ 1494 97
+ 2727 1481
= 0 13051
= 13051 0
+ 8 203
+ 13054 12537
+ 20 202
+ 8 111
+ 13056 13057
= 13058 0
+ 0 13047
+ 8 13060
spec 12892 0 12893
spec 35 13047 13062
+ 203 12537
+ 8 13064
+ 202 13057
+ 20 13066
= 13067 28
= 13066 0
+ 0 405
+ 8 6260
= 13071 11
+ 0 202
= 9798 13073
spec 18 203 353
spec 13074 96 13075
refl 13070
law 13077
subst 13072 405 13047 13076 13078
+ 2786 11
+ 8 9813
= 13080 13081
all 13082
spec 37 203 353
spec 13083 0 13084
spec 12438 96 13085
subst 13069 13070 13060 13079 13086
refl 13065
law 13088
subst 13068 13064 13060 13087 13089
+ 13056 0
+ 20 9798
= 13091 13092
+ 119 0
= 13094 12889
all 13095
spec 26 8 353
spec 13096 203 13097
spec 13093 12537 13098
subst 13059 13065 13061 13090 13099
subst 13059 13061 13049 13063 13100
+ 13054 97
+ 13056 1481
= 13103 13091
refl 13102
law 13105
subst 13104 97 12537 12623 13106
+ 0 1481
= 13051 13108
spec 13074 8 13075
refl 13050
law 13111
subst 13109 1494 13054 13110 13112
subst 13053 13102 13055 13107 13113
subst 13053 13055 13049 13101 13114
subst 13052 13050 13049 13115 13112
+ 13047 16
+ 111 202
+ 13118 2281
= 13119 0
+ 0 13054
+ 96 13121
+ 8 13056
+ 111 13123
= 13124 0
+ 96 13054
+ 0 13126
+ 111 13056
+ 8 13128
= 13129 11
+ 111 28
+ 20 112
= 13131 13132
spec 12632 8 12633
spec 13133 203 13134
refl 13127
law 13136
subst 13130 13126 13048 13135 13137
+ 111 11
+ 8 112
= 13139 13140
spec 12632 0 12633
spec 13141 13054 13142
subst 13125 13127 13049 13138 13143
+ 203 16
+ 96 13145
+ 202 2281
+ 111 13147
= 13148 112
= 13147 0
+ 0 1494
+ 8 2727
= 13152 11
refl 13151
law 13154
subst 13153 1494 13054 13110 13155
spec 12438 8 13085
subst 13150 13151 13121 13156 13157
refl 13146
law 13159
subst 13149 13145 13121 13158 13160
+ 13118 0
+ 111 9798
= 13162 13163
= 2703 12629
all 13165
spec 26 96 353
spec 13166 203 13167
spec 13164 16 13168
subst 13120 13146 13122 13161 13169
subst 13120 13122 13049 13144 13170
+ 13047 11
+ 13118 21
= 13173 13162
refl 13172
law 13175
subst 13174 11 16 12855 13176
+ 0 21
= 13030 13178
refl 13027
law 13180
subst 13179 405 13047 13076 13181
subst 13046 13172 13117 13177 13182
subst 13046 13117 13049 13171 13183
subst 13046 13049 13050 13116 13184
subst 13040 97 20 13045 13185
subst 13031 1494 111 13039 13186
mp 13028 13029 13187
intro 13188
mp 13026 353 13189
intro 13190
gen 13191
mp 100 353 13192
intro 13193
dne 13194
mp 13022 353 13195
intro 13196
gen 13197
mp 115 353 13198
intro 13199
dne 13200
intro 13201
intro 13202
gen 13203
gen 13204
gen 13205
gen 13206
mp 129 13018 13207
intro 13208
= 112 20
imp 13210 83
all 13211
imp 13212 83
= 13139 20
spec 2601 11 353
+ 203 21
= 13216 0
= 13216 16
= 0 111
= 0 1068
refl 1481
law 13221
subst 13220 1481 96 353 13222
refl 96
law 13224
subst 13219 96 1481 13223 13225
+ 0 13057
+ 1068 8
= 0 13228
= 13228 0
+ 13057 0
+ 20 203
+ 13232 8
= 13233 0
+ 8 12462
spec 35 111 13062
+ 20 1494
= 13237 28
spec 12338 0 12339
refl 13140
law 13240
subst 13238 112 12462 13239 13241
+ 13232 0
+ 20 2599
= 13243 13244
spec 13096 111 13097
spec 13245 0 13246
subst 13234 13140 13235 13242 13247
subst 13234 13235 13227 13236 13248
= 13228 16
spec 12338 8 12339
refl 11875
law 13252
subst 13250 1481 13057 13251 13253
subst 13230 13231 13227 13249 13254
subst 13229 11875 13227 13255 13253
+ 111 16
+ 203 2281
= 13258 0
+ 8 1068
= 13260 11
refl 13108
law 13262
subst 13261 1481 13057 13251 13263
spec 12439 0 12440
spec 12631 8 13265
subst 13259 13108 13227 13264 13266
= 13216 2599
refl 13139
law 13269
subst 13268 11 16 12855 13270
subst 13217 13257 13227 13267 13271
subst 13217 13227 11875 13256 13272
subst 13218 1481 96 13226 13273
subst 13217 97 20 13045 13274
mp 13214 13215 13275
intro 13276
mp 2603 353 13277
intro 13278
gen 13279
mp 100 353 13280
intro 13281
dne 13282
mp 13213 353 13283
intro 13284
gen 13285
mp 100 353 13286
intro 13287
dne 13288
intro 13289
intro 13290
gen 13291
gen 13292
gen 13293
mp 110 13209 13294
intro 13295
= 1131 0
spec 90 1 353
= 1090 0
subst 13299 8 0 353 1133
mp 13297 13298 13300
intro 13301
intro 13302
gen 13303
gen 13304
mp 95 13296 13305
intro 13306
spec 84 0 353
mp 6 13308 12497
intro 13309
gen 13310
mp 87 13307 13311
intro 13312
* 184 8
= 13314 0
* 0 21
* 8 184
= 13317 0
* 0 20
+ 13319 64
* 8 96
* 8 20
+ 13321 13322
= 13323 0
+ 70 64
+ 12298 13322
= 13326 12300
spec 66 0 353
spec 65 8 13328
refl 13325
law 13330
subst 13327 64 59 13329 13331
+ 0 13322
= 13323 13333
spec 65 20 13328
refl 13320
law 13336
subst 13334 13319 70 13335 13337
subst 13324 13325 77 13332 13338
* 8 97
+ 13321 59
= 13340 13341
spec 74 0 353
spec 73 20 13343
spec 13342 8 13344
subst 13318 13320 77 13339 13345
* 184 0
* 0 184
= 13347 13348
spec 66 21 353
spec 13349 0 13350
subst 13315 13316 77 13346 13351
gen 13352
gen 13353
gen 13354
mp 81 13313 13355
intro 13356
* 20 2332
* 20 147
+ 69 13359
= 13358 13360
imp 72 13361
all 13362
* 8 2
* 8 1
+ 59 13365
= 13364 13366
ind 72
* 20 1131
= 13369 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 13373 13374
* 20 1
= 0 13376
mul0 8
law 13378
refl 13365
law 13380
subst 13377 13365 1 13379 13381
refl 13372
law 13383
subst 13375 1 13365 13382 13384
= 0 13373
add0 59
law 13387
subst 13386 13372 59 13388 13384
subst 13371 13372 13366 13385 13389
= 13369 70
refl 13364
law 13392
subst 13391 2 0 872 13393
subst 13370 59 13366 13390 13394
mp 13367 13368 13395
* 96 2289
= 13397 0
* 20 12
* 96 1533
= 13400 0
+ 68 20
* 96 21
+ 13403 96
= 13404 0
+ 71 20
* 96 20
+ 13407 12298
+ 13408 96
= 13409 0
+ 70 20
+ 69 13411
+ 12298 96
+ 13407 13413
+ 13407 0
= 13414 13415
* 96 9
= 0 13417
mulS 20 0
law 13419
refl 13359
law 13421
subst 13418 13359 13411 13420 13422
refl 13412
law 13424
subst 13416 13411 13359 13423 13425
+ 13408 0
+ 13407 12300
= 13427 13428
* 111 96
+ 13430 8
+ 13431 0
+ 13430 11
= 13432 13433
all 13434
spec 26 69 353
spec 13435 70 13436
spec 13429 20 13437
subst 13410 13412 13360 13426 13438
= 13404 12537
refl 13402
law 13441
subst 13440 68 71 353 13442
subst 13405 13406 13360 13439 13443
mulS 20 11
law 13445
subst 13401 13402 13360 13444 13446
* 96 0
= 13397 13448
addS 8 0
law 13450
refl 13358
law 13452
subst 13449 2332 12 13451 13453
subst 13398 13399 13360 13447 13454
intro 13455
gen 13456
mp 13363 13396 13457
gen 13458
gen 13459
mp 75 13357 13460
intro 13461
* 8 147
* 147 8
= 13463 13464
imp 65 13465
all 13466
* 0 1
= 13468 51
ind 65
= 13365 0
= 0 436
refl 51
law 13473
subst 13472 51 1 1114 13474
mul0 0
law 13476
subst 13471 1 51 13475 13477
mp 13469 13470 13478
* 20 9
= 13480 0
+ 59 8
+ 69 20
= 13483 0
+ 64 8
* 9 20
= 0 13486
spec 62 0 353
spec 61 8 13488
refl 13464
law 13490
subst 13487 13464 13485 13489 13491
= 13483 45
refl 13482
law 13494
subst 13493 59 64 353 13495
subst 13484 13485 13464 13492 13496
mulS 8 0
law 13498
subst 13481 13482 13464 13497 13499
intro 13500
gen 13501
mp 13467 13479 13502
gen 13503
mp 67 13462 13504
intro 13505
* 9 147
+ 13463 147
= 13507 13508
imp 61 13509
all 13510
* 147 1
+ 13468 1
= 13512 13513
ind 61
* 9 1
= 13516 0
+ 13365 1
= 0 13518
add0 13468
law 13520
refl 13513
law 13522
subst 13519 13513 13468 13521 13523
= 0 13365
refl 13468
law 13526
subst 13525 13468 1 13477 13527
subst 2022 13468 13513 13524 13528
mul0 147
law 13530
subst 13517 1 13513 13529 13531
mp 13514 13515 13532
* 130 9
= 13534 0
+ 58 9
* 130 8
+ 13537 130
= 13538 0
+ 60 9
+ 69 8
+ 13541 130
= 13542 0
+ 60 8
s 13544
+ 13541 20
s 13546
= 13547 0
+ 13482 0
s 13549
+ 13483 8
s 13551
= 13552 0
+ 13482 147
+ 13483 9
= 13555 12834
= 0 13480
refl 13463
law 13558
subst 13557 13463 13482 13499 13559
refl 13554
law 13561
subst 13556 13482 13463 13560 13562
= 0 13555
addS 13482 0
law 13565
subst 13564 13554 13550 13566 13562
subst 13553 13554 13508 13563 13567
= 13547 147
+ 13541 0
+ 13374 8
= 13570 13571
+ 13407 8
+ 13573 0
+ 13415 8
= 13574 13575
all 13576
spec 32 59 353
spec 13577 0 13578
spec 13572 8 13579
refl 13545
law 13581
subst 13569 13544 13549 13580 13582
subst 13548 13550 13508 13568 13583
addS 60 8
law 13585
subst 13543 13545 13508 13584 13586
= 13538 12838
refl 13536
law 13589
subst 13588 58 60 353 13590
subst 13539 13540 13508 13587 13591
mulS 9 0
law 13593
subst 13535 13536 13508 13592 13594
intro 13595
gen 13596
mp 13511 13533 13597
gen 13598
mp 63 13506 13599
intro 13600
* 54 147
= 13602 147
imp 56 13603
all 13604
* 54 1
= 13606 1
ind 56
mul0 54
law 13609
mp 13607 13608 13610
* 54 9
= 13612 0
= 1589 0
s 615
s 1598
= 13616 0
s 55
s 429
= 13619 147
refl 13618
law 13621
subst 13620 55 0 353 13622
= 13616 147
add0 55
law 13625
refl 13615
law 13627
subst 13624 615 55 13626 13628
subst 13617 13618 147 13623 13629
addS 55 1
law 13631
subst 13614 13615 147 13630 13632
mulS 54 0
law 13634
subst 13613 617 147 13633 13635
intro 13636
gen 13637
mp 13605 13611 13638
mp 57 13601 13639
intro 13640
* 1 147
= 13642 1
imp 52 13643
all 13644
* 1 1
= 13646 1
ind 52
mul0 1
law 13649
mp 13647 13648 13650
* 1 9
= 13652 0
= 1661 0
add0 51
law 13655
subst 13654 51 1 353 13656
mulS 1 0
law 13658
subst 13653 785 1 13657 13659
intro 13660
gen 13661
mp 13645 13651 13662
mp 53 13641 13663
intro 13664
= 97 28
= 96 20
imp 13666 13667
= 112 11
imp 13669 1061
all 13670
spec 43 20 353
spec 13671 8 13672
spec 13668 0 13673
= 12928 0
spec 17 8 12512
subst 13675 16 11 13676 353
subst 1372 45 11 13677 12971
mp 39 13674 13678
intro 13679
gen 13680
gen 13681
gen 13682
mp 50 13665 13683
intro 13684
+ 20 147
= 13686 2332
imp 13687 40
imp 41 13688
all 13689
= 1131 2
imp 13691 88
ind 41
subst 13299 2 0 872 353
subst 183 1131 0 13694 12848
intro 13695
mp 13692 13693 13696
= 420 12
inj 28 11
law 13699
+ 96 9
= 13701 0
subst 13702 2332 12 13451 353
= 0 13701
addS 20 0
law 13705
refl 13686
law 13707
subst 13704 13686 420 13706 13708
subst 1312 13686 12 13703 13709
mp 13698 13700 13710
mp 39 353 13711
intro 13712
intro 13713
gen 13714
mp 13690 13697 13715
gen 13716
gen 13717
mp 44 13685 13718
intro 13719
+ 96 21
= 13721 0
+ 184 8
= 13723 0
+ 2281 0
+ 2299 0
+ 20 97
= 13726 13727
spec 13096 20 13097
spec 13728 0 13729
= 13723 16
spec 12939 8 12940
refl 22
law 13733
subst 13731 21 2281 13732 13734
subst 13724 13725 34 13730 13735
= 0 13723
+ 96 28
= 234 13738
= 11875 13139
all 13740
spec 26 20 353
spec 13741 8 13742
spec 13739 0 13743
subst 13737 22 23 13744 13734
subst 13722 22 34 13736 13745
gen 13746
gen 13747
gen 13748
mp 38 13720 13749
intro 13750
+ 20 16
+ 119 20
= 0 13753
spec 13741 0 13742
spec 13095 8 13755
refl 29
law 13757
subst 13754 29 13752 13756 13758
= 13721 97
refl 23
law 13761
subst 13760 11 16 12855 13762
subst 13722 13752 29 13759 13763
subst 13724 23 29 13764 13744
gen 13765
gen 13766
gen 13767
mp 33 13751 13768
intro 13769
+ 21 147
+ 20 2332
= 13771 13772
imp 24 13773
all 13774
+ 11 1
+ 8 2
= 13776 13777
ind 24
+ 21 1
= 13780 0
= 21 28
= 0 1131
refl 2
law 13784
subst 13783 2 0 872 13785
refl 11
law 13787
subst 13782 0 2 13786 13788
add0 11
law 13790
subst 13781 11 13777 13789 13791
mp 13778 13779 13792
+ 184 9
= 13794 0
s 22
s 13723
= 13797 0
s 23
s 13721
= 13800 0
+ 20 12
+ 96 1533
= 13803 97
subst 2342 2332 12 13451 2450
refl 13802
law 13806
subst 13804 12 2332 13805 13807
= 0 13803
addS 20 11
law 13810
subst 13809 13802 13799 13811 13807
subst 13801 13802 13772 13808 13812
= 13797 147
refl 13796
law 13815
subst 13814 22 23 353 13816
subst 13798 13799 13772 13813 13817
addS 21 0
law 13819
subst 13795 13796 13772 13818 13820
intro 13821
gen 13822
mp 13775 13793 13823
gen 13824
gen 13825
mp 27 13770 13826
intro 13827
+ 147 8
= 2332 13829
imp 17 13830
all 13831
= 2 5
ind 17
= 0 1125
refl 5
law 13836
subst 13835 5 0 12497 13837
subst 13297 0 5 13838 872
mp 13833 13834 13839
+ 9 20
= 0 13841
spec 14 0 353
spec 13 8 13843
refl 13829
law 13845
subst 13842 13829 2333 13844 13846
= 1533 147
subst 13848 11 16 353 1763
subst 1592 2333 13829 13847 13849
subst 2343 12 13829 13850 13451
intro 13851
gen 13852
mp 13832 13840 13853
gen 13854
mp 19 13828 13855
intro 13856
+ 9 147
s 2332
= 13858 13859
imp 13 13860
all 13861
+ 147 1
= 13863 12517
ind 13
+ 9 1
= 13866 0
subst 12800 0 2 13786 12822
add0 147
law 13869
subst 13867 147 12517 13868 13870
mp 13864 13865 13871
+ 130 9
= 13873 0
s 12
s 1533
= 13876 147
refl 13875
law 13878
subst 13877 12 2332 13805 13879
= 11947 147
refl 11996
law 13882
subst 13881 10 12 353 13883
subst 12139 13875 13859 13880 13884
addS 9 0
law 13886
subst 13874 11996 13859 13885 13887
intro 13888
gen 13889
mp 13862 13872 13890
gen 13891
mp 15 13857 13892
intro 13893
+ 1 147
= 13895 147
imp 6 13896
all 13897
ind 6
mp 735 13899 878
+ 1 9
= 13901 0
s 5
s 1125
= 13904 147
refl 13903
law 13906
subst 13905 5 0 353 13907
addS 1 0
law 13909
subst 13902 13903 147 13908 13910
intro 13911
gen 13912
mp 13898 13900 13913
mp 7 13894 13914
intro 13915
gen 872
mp 4 13916 13917"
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
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((n0 + n2) = (n0 + n1)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 + n2)) + n3) = (n0 + n1)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (n0 + n1)) → False)) → False) → ((n0 + n2) = (n0 + n1))) → ((((∀ n3 : Nat, ((((n0 + n1) + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (n2 = n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((n0 = n1) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → ((((Nat.succ n2) + n4) = n1) → (n3 = (n0 + n4))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n1 + n3) = n2) → ((((Nat.succ n2) + n4) = (n0 + n1)) → ((((Nat.succ n3) + n5) = n0) → (n4 = n5)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) = n2) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (n1 = n0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((n0 + n2) = (n0 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ (n0 + n2)) + n3) = (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (n0 + n1))) → ((n0 + n2) = (n0 + n1))) ∧ ((∃ n3 : Nat, (((n0 + n1) + n3) = n0)) → (n2 = 0))) → (n2 = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → False) → (∃ n2 : Nat, ((n1 + n2) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((n0 = n1) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → ((((Nat.succ n2) + n4) = n1) → (n3 = (n0 + n4))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n1 + n3) = n2) → ((((Nat.succ n2) + n4) = (n0 + n1)) → ((((Nat.succ n3) + n5) = n0) → (n4 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) = n2) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + n1))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) → (n1 = n0))))))))))))))) :=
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
