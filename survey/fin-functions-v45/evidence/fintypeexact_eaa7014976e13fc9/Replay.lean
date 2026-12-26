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
v n5
= 25 82
imp 83 10
all 84
imp 85 10
= 32 26
imp 87 10
all 88
imp 89 10
imp 64 90
imp 86 91
all 92
all 93
= 3 26
imp 95 10
all 96
imp 97 10
* 1 4
s 99
= 32 100
imp 101 10
all 102
imp 103 10
* 2 100
+ 105 6
= 82 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 104 111
imp 112 10
* 24 4
s 114
= 32 115
imp 116 10
all 117
imp 118 10
* 2 115
+ 120 6
= 82 121
imp 122 10
all 123
imp 124 10
imp 125 10
imp 119 126
imp 127 10
= 14 6
imp 128 129
imp 113 130
imp 30 131
imp 98 132
all 133
all 134
all 135
+ 0 2
= 137 4
imp 138 10
all 139
imp 140 10
imp 136 141
imp 94 142
all 143
all 144
all 145
all 146
* 24 26
s 148
= 32 149
imp 150 10
all 151
imp 152 10
* 2 149
+ 154 6
= 33 155
imp 156 10
all 157
imp 158 10
imp 159 10
imp 153 160
imp 161 10
= 32 4
imp 163 10
all 164
imp 165 10
imp 162 166
imp 86 167
all 168
all 169
* 1 33
s 171
= 32 172
imp 173 10
all 174
imp 175 10
* 2 172
+ 177 6
= 40 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
imp 49 129
imp 185 186
imp 30 187
imp 98 188
all 189
all 190
all 191
= 32 14
imp 193 10
all 194
imp 195 10
* 31 82
s 197
= 25 198
imp 199 10
all 200
imp 201 10
* 2 198
+ 203 14
= 26 204
imp 205 10
all 206
imp 207 10
imp 208 10
imp 202 209
imp 210 10
imp 211 10
imp 166 212
imp 213 10
imp 214 10
all 215
imp 216 10
imp 217 10
= 3 14
imp 219 10
all 220
imp 221 10
imp 218 222
imp 196 223
imp 192 224
imp 170 225
all 226
all 227
all 228
all 229
all 230
imp 196 217
all 232
+ 6 2
= 234 14
imp 235 10
all 236
imp 237 10
imp 233 238
all 239
all 240
all 241
all 242
imp 243 10
imp 231 244
imp 245 10
imp 246 10
imp 147 247
imp 248 10
imp 249 10
imp 81 250
imp 251 10
v n13
* 1 253
s 254
= 25 255
imp 256 10
all 257
imp 258 10
v n14
* 2 255
+ 261 14
= 260 262
imp 263 10
all 264
imp 265 10
imp 266 10
imp 259 267
imp 268 10
v n11
* 1 270
s 271
= 32 272
imp 273 10
all 274
imp 275 10
v n12
* 2 272
+ 278 6
= 277 279
imp 280 10
all 281
imp 282 10
imp 283 10
imp 276 284
imp 285 10
+ 6 14
s 287
+ 288 2
s 1
* 290 270
s 291
= 289 292
imp 293 10
all 294
imp 295 10
* 2 292
+ 297 287
= 277 298
imp 299 10
all 300
imp 301 10
imp 302 10
imp 296 303
imp 304 10
imp 286 305
imp 269 306
imp 98 307
all 308
all 309
all 310
v n9
* 1 312
s 313
= 25 314
imp 315 10
all 316
imp 317 10
v n10
* 2 314
+ 320 14
= 319 321
imp 322 10
all 323
imp 324 10
imp 325 10
imp 318 326
imp 327 10
* 290 33
s 329
= 289 330
imp 331 10
all 332
imp 333 10
* 2 330
+ 335 287
= 40 336
imp 337 10
all 338
imp 339 10
imp 340 10
imp 334 341
imp 342 10
imp 185 343
imp 328 344
imp 98 345
all 346
all 347
all 348
z
s 350
+ 351 2
* 351 40
s 353
= 352 354
imp 355 10
all 356
imp 357 10
* 2 354
+ 359 350
= 312 360
imp 361 10
all 362
imp 363 10
imp 364 10
imp 358 365
imp 366 10
* 351 4
s 368
= 352 369
imp 370 10
all 371
imp 372 10
* 2 369
+ 374 350
= 82 375
imp 376 10
all 377
imp 378 10
imp 379 10
imp 373 380
imp 381 10
= 32 314
imp 383 10
all 384
imp 385 10
+ 320 6
= 319 387
imp 388 10
all 389
imp 390 10
imp 391 10
imp 386 392
imp 393 10
= 14 4
+ 2 0
= 6 396
imp 395 397
imp 395 10
= 6 2
imp 399 400
imp 401 10
imp 398 402
imp 403 10
imp 394 404
imp 269 405
imp 98 406
all 407
all 408
all 409
= 137 26
imp 411 10
all 412
imp 413 10
= 25 172
imp 415 10
all 416
imp 417 10
+ 177 14
= 40 419
imp 420 10
all 421
imp 422 10
imp 423 10
imp 418 424
imp 425 10
= 137 82
imp 427 10
all 428
imp 429 10
= 2 6
imp 430 431
s 82
+ 433 2
= 434 0
imp 435 10
all 436
imp 437 10
+ 6 0
= 2 439
imp 438 440
imp 441 10
imp 432 442
imp 443 10
imp 286 444
imp 426 445
imp 414 446
all 447
all 448
all 449
imp 410 450
imp 382 451
imp 367 452
imp 349 453
imp 311 454
all 455
all 456
all 457
all 458
all 459
all 460
all 461
all 462
all 463
all 464
all 465
= 3 4
imp 467 10
all 468
imp 469 10
* 1 82
s 471
= 32 472
imp 473 10
all 474
imp 475 10
* 2 472
+ 477 6
= 26 478
imp 479 10
all 480
imp 481 10
imp 482 10
imp 476 483
imp 484 10
* 290 82
s 486
= 289 487
imp 488 10
all 489
imp 490 10
* 2 487
+ 492 287
= 26 493
imp 494 10
all 495
imp 496 10
imp 497 10
imp 491 498
imp 499 10
imp 485 500
imp 426 501
imp 470 502
all 503
all 504
all 505
* 351 14
s 507
= 352 508
imp 509 10
all 510
imp 511 10
* 2 508
+ 513 350
= 0 514
imp 515 10
all 516
imp 517 10
imp 518 10
imp 512 519
imp 520 10
= 352 198
imp 522 10
all 523
imp 524 10
+ 203 350
= 26 526
imp 527 10
all 528
imp 529 10
imp 530 10
imp 525 531
imp 532 10
imp 196 533
all 534
+ 14 2
= 536 0
imp 537 10
all 538
imp 539 10
= 2 350
imp 128 541
imp 540 542
all 543
all 544
imp 535 545
imp 521 546
imp 506 547
all 548
all 549
all 550
all 551
all 552
imp 553 10
imp 466 554
imp 555 10
imp 556 10
imp 81 557
imp 558 10
imp 559 10
imp 252 560
imp 561 10"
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
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
* 283 519
s 758
= 7 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 5
= 690 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
= 1 364
= 5 127
imp 773 774
imp 773 89
imp 776 104
imp 777 89
imp 775 778
imp 779 89
imp 780 89
imp 772 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 379 789
all 790
* 283 723
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n10
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
= 1 519
= 5 512
imp 808 809
imp 808 89
imp 811 104
imp 812 89
imp 810 813
imp 814 89
imp 815 89
imp 807 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 325 821
imp 511 822
all 823
all 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 791 831
all 832
all 833
all 834
all 835
all 836
= 127 112
= 1 17
imp 838 839
imp 838 89
= 1 5
imp 841 842
imp 843 89
imp 840 844
imp 845 89
imp 846 89
all 847
imp 848 89
all 849
all 850
all 851
all 852
all 831
all 854
all 855
all 856
all 857
= 113 127
imp 859 89
all 860
imp 861 89
= 25 127
imp 863 89
all 864
imp 865 89
= 5 17
imp 867 89
= 5 112
imp 869 839
imp 869 89
imp 871 842
imp 872 89
imp 870 873
imp 874 89
= 7 127
imp 876 89
all 877
imp 878 89
imp 875 879
imp 868 880
imp 866 881
imp 862 882
all 883
all 884
all 885
all 886
= 17 112
imp 888 89
= 17 127
= 1 112
imp 890 891
imp 890 89
imp 893 839
imp 894 89
imp 892 895
imp 896 89
imp 774 891
imp 774 89
imp 899 842
imp 900 89
imp 898 901
imp 902 89
imp 903 37
imp 897 904
imp 871 905
imp 889 906
all 907
all 908
all 909
all 910
all 911
= 169 563
imp 913 89
all 914
imp 915 89
= 7 561
imp 917 89
all 918
imp 919 89
imp 732 920
imp 916 921
all 922
all 923
s 512
= 665 925
imp 926 89
all 927
imp 928 89
= 169 925
imp 930 89
all 931
imp 932 89
* 168 723
s 934
= 7 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 5
= 798 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 37
imp 807 949
imp 933 950
imp 929 951
all 952
all 953
all 954
* 283 512
s 956
= 7 957
imp 958 89
all 959
imp 960 89
* 1 957
+ 962 5
= 519 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 961 968
imp 969 89
= 1 127
imp 971 869
imp 971 89
imp 973 104
imp 974 89
imp 972 975
imp 976 89
imp 977 89
imp 807 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 528 983
imp 511 984
all 985
all 986
imp 528 879
imp 511 988
all 989
all 990
= 665 512
imp 992 89
all 993
imp 994 89
imp 699 37
imp 772 996
imp 683 997
imp 995 998
all 999
all 1000
all 1001
imp 1002 89
imp 991 1003
imp 1004 89
imp 987 1005
imp 970 1006
imp 955 1007
imp 924 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
= 7 723
imp 1017 89
all 1018
imp 1019 89
imp 325 1020
imp 511 1021
all 1022
all 1023
imp 747 37
imp 624 1025
imp 683 1026
imp 995 1027
all 1028
all 1029
all 1030
= 113 519
imp 1032 89
all 1033
imp 1034 89
imp 1031 1035
imp 1024 1036
all 1037
all 1038
all 1039
= 7 925
imp 1041 89
all 1042
imp 1043 89
imp 325 1044
imp 916 1045
all 1046
all 1047
imp 933 1026
imp 929 1049
all 1050
all 1051
all 1052
= 665 561
imp 1054 89
all 1055
imp 1056 89
imp 1053 1057
imp 1048 1058
imp 1040 1059
all 1060
all 1061
all 1062
all 1063
= 7 512
imp 1065 89
all 1066
imp 1067 89
imp 325 1068
imp 511 1069
all 1070
all 1071
imp 1031 862
imp 1072 1073
all 1074
all 1075
all 1076
all 1077
* 6 364
s 1079
= 169 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 17
= 512 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
imp 1093 89
imp 879 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
= 665 17
imp 1101 89
all 1102
imp 1103 89
imp 1100 1104
imp 379 1105
imp 1002 1106
imp 991 1107
all 1108
all 1109
all 1110
all 1111
all 1112
imp 379 1099
all 1114
* 6 519
s 1116
= 169 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 17
= 690 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
imp 1130 89
imp 1068 1131
imp 1132 89
imp 325 1133
imp 511 1134
all 1135
all 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1115 1143
all 1144
all 1145
all 1146
all 1147
v n13
* 283 1149
s 1150
= 169 1151
imp 1152 89
all 1153
imp 1154 89
v n14
* 1 1151
+ 1157 17
= 1156 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1155 1163
imp 1164 89
v n11
* 283 1166
s 1167
= 7 1168
imp 1169 89
all 1170
imp 1171 89
v n12
* 1 1168
+ 1174 5
= 1173 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1172 1180
imp 1181 89
+ 5 17
s 1183
+ 1184 1
s 283
* 1186 1166
s 1187
= 1185 1188
imp 1189 89
all 1190
imp 1191 89
* 1 1188
+ 1193 1183
= 1173 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1192 1199
imp 1200 89
imp 1182 1201
imp 1165 1202
imp 995 1203
all 1204
all 1205
all 1206
= 169 793
imp 1208 89
all 1209
imp 1210 89
+ 799 17
= 798 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1211 1217
imp 1218 89
* 1186 519
s 1220
= 1185 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 1183
= 690 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
imp 772 1234
imp 1219 1235
imp 995 1236
all 1237
all 1238
all 1239
* 51 690
s 1241
= 216 1242
imp 1243 89
all 1244
imp 1245 89
* 1 1242
+ 1247 0
= 723 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
imp 1246 1253
imp 1254 89
* 51 127
s 1256
= 216 1257
imp 1258 89
all 1259
imp 1260 89
* 1 1257
+ 1262 0
= 364 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1261 1268
imp 1269 89
+ 1 112
= 5 1271
imp 890 1272
imp 893 104
imp 1274 89
imp 1273 1275
imp 1276 89
imp 807 1277
imp 1165 1278
imp 995 1279
all 1280
all 1281
all 1282
= 113 512
imp 1284 89
all 1285
imp 1286 89
= 169 759
imp 1288 89
all 1289
imp 1290 89
+ 764 17
= 690 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1291 1297
imp 1298 89
= 113 364
imp 1300 89
all 1301
imp 1302 89
imp 1303 842
+ 563 1
= 1305 112
imp 1306 89
all 1307
imp 1308 89
+ 5 112
= 1 1310
imp 1309 1311
imp 1312 89
imp 1304 1313
imp 1314 89
imp 1182 1315
imp 1299 1316
imp 1287 1317
all 1318
all 1319
all 1320
imp 1283 1321
imp 1270 1322
imp 1255 1323
imp 1240 1324
imp 1207 1325
all 1326
all 1327
all 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
all 1335
all 1336
= 665 127
imp 1338 89
all 1339
imp 1340 89
= 7 384
imp 1342 89
all 1343
imp 1344 89
* 1 384
+ 1346 5
= 512 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1345 1352
imp 1353 89
* 1186 364
s 1355
= 1185 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 1183
= 512 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1354 1369
imp 1299 1370
imp 1341 1371
all 1372
all 1373
all 1374
* 51 17
s 1376
= 216 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 0
= 112 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
= 216 1080
imp 1391 89
all 1392
imp 1393 89
+ 1085 0
= 512 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1394 1400
imp 1401 89
imp 379 1402
all 1403
imp 747 191
imp 375 1405
all 1406
all 1407
imp 1404 1408
imp 1390 1409
imp 1375 1410
all 1411
all 1412
all 1413
all 1414
all 1415
imp 1416 89
imp 1337 1417
imp 1418 89
imp 1419 89
imp 716 1420
imp 1421 89
imp 1115 204
all 1423
all 1424
all 1425
all 1426
imp 1427 89
imp 1113 1428
imp 1429 89
imp 1430 89
imp 1078 1431
imp 1432 89
imp 1433 89
imp 716 1434
imp 1435 89
hyp
mp 716 1437 1437
mp 1078 1437 1437
mp 1113 1437 1437
= 7 364
imp 1441 89
all 1442
imp 1443 89
* 6 512
s 1445
= 169 1446
imp 1447 89
all 1448
imp 1449 89
* 1 1446
+ 1451 17
= 519 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1450 1457
imp 1458 89
imp 1459 89
imp 1444 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 379 1465
all 1466
= 7 519
imp 1468 89
all 1469
imp 1470 89
* 6 690
s 1472
= 169 1473
imp 1474 89
all 1475
imp 1476 89
* 1 1473
+ 1478 17
= 723 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1477 1484
imp 1485 89
imp 1486 89
imp 1471 1487
imp 1488 89
imp 325 1489
imp 511 1490
all 1491
all 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1467 1499
imp 879 1131
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 379 1505
all 1506
* 6 723
s 1508
= 169 1509
imp 1510 89
all 1511
imp 1512 89
* 1 1509
+ 1514 17
= 798 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1513 1520
imp 1521 89
imp 1522 89
imp 1068 1523
imp 1524 89
imp 325 1525
imp 511 1526
all 1527
all 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1507 1535
all 1536
= 723 1086
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1084 1542
imp 1543 89
imp 1544 89
imp 879 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 379 1550
all 1551
= 1166 1123
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1121 1557
imp 1558 89
imp 1559 89
imp 1068 1560
imp 1561 89
imp 325 1562
imp 511 1563
all 1564
all 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1552 1572
all 1573
all 1574
spec 1147 112 1437
spec 1575 17 1576
spec 1537 5 1577
spec 1500 1 1578
mp 1115 1579 1437
= 364 318
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 307 1585
imp 1586 89
imp 1587 1471
imp 683 1588
all 1589
all 1590
= 665 519
imp 1592 89
all 1593
imp 1594 89
= 169 519
imp 1596 89
all 1597
imp 1598 89
= 512 617
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 616 1604
imp 1605 89
= 512 643
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 641 1611
imp 1612 89
imp 1613 37
imp 1606 1614
imp 1599 1615
imp 1595 1616
all 1617
all 1618
all 1619
= 128 364
imp 1621 89
all 1622
imp 1623 89
imp 1620 1624
imp 1591 1625
= 7 690
imp 1627 89
all 1628
imp 1629 89
imp 325 1630
imp 1599 1631
all 1632
all 1633
= 665 690
imp 1635 89
all 1636
imp 1637 89
= 169 690
imp 1639 89
all 1640
imp 1641 89
imp 1642 1026
imp 1638 1643
all 1644
all 1645
all 1646
+ 364 1
= 1648 512
imp 1649 89
all 1650
imp 1651 89
imp 1647 1652
imp 1634 1653
all 1654
spec 1077 112 1437
spec 1039 17 1656
spec 1655 5 1657
spec 1626 1 1658
= 665 1473
imp 1660 89
all 1661
imp 1662 89
+ 1478 112
= 723 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1663 1669
imp 1670 89
imp 1671 89
imp 1471 1672
imp 1673 89
imp 624 1674
imp 995 1675
= 7 381
imp 1677 89
all 1678
imp 1679 89
* 1 381
+ 1681 5
= 512 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1680 1687
imp 1688 89
imp 1630 1523
imp 1690 89
imp 1689 1691
imp 1599 1692
all 1693
spec 1694 5 1437
spec 1676 1 1695
mp 511 1696 1437
mp 325 1697 1437
mp 1068 1437 1437
intro 1699
intro 1700
mp 1132 1698 1701
intro 1702
dne 1703
intro 1704
intro 1705
gen 1706
gen 1707
mp 1072 1659 1708
= 562 935
imp 1710 89
all 1711
imp 1712 89
+ 940 127
= 798 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1713 1719
imp 1720 89
= 112 1
imp 948 1722
imp 1721 1723
* 283 798
s 1725
= 169 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 17
= 1166 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
= 7 1726
imp 1740 89
all 1741
imp 1742 89
+ 1731 5
= 1166 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1743 1749
imp 1750 89
imp 1751 104
imp 1739 1752
all 1753
= 169 1168
imp 1755 89
all 1756
imp 1757 89
+ 1174 17
= 1173 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1758 1764
imp 1765 89
imp 1182 104
imp 1766 1767
all 1768
all 1769
= 1149 462
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 460 1775
imp 1776 89
= 1149 617
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 616 1782
imp 1783 89
imp 1784 104
imp 1777 1785
all 1786
all 1787
all 1788
spec 630 690 1437
spec 1789 519 1790
spec 1770 1 1791
spec 1754 17 1792
spec 1724 5 1793
= 562 519
imp 1795 89
all 1796
imp 1797 89
* 561 364
s 1799
= 7 1800
imp 1801 89
all 1802
imp 1803 89
* 1 1800
+ 1805 5
= 512 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1804 1811
imp 1812 89
= 562 1509
imp 1814 89
all 1815
imp 1816 89
+ 1514 127
= 798 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1817 1823
imp 1824 89
imp 1825 89
imp 1630 1826
imp 1827 89
imp 1813 1828
imp 1798 1829
* 6 798
s 1831
= 169 1832
imp 1833 89
all 1834
imp 1835 89
* 1 1832
+ 1837 17
= 1166 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1836 1843
imp 1844 89
imp 1845 89
imp 1020 1846
imp 1847 89
imp 528 1848
imp 1642 1849
all 1850
spec 1851 17 1437
spec 1830 1 1852
mp 995 1853 1437
mp 624 1854 1437
mp 1671 1437 1437
intro 1856
intro 1857
mp 1673 1855 1858
intro 1859
dne 1860
mp 1671 1794 1861
= 665 1509
imp 1863 89
all 1864
imp 1865 89
+ 1514 112
= 798 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1866 1872
imp 1873 89
imp 1874 89
imp 1630 1875
imp 1876 89
imp 1354 1877
imp 1595 1878
spec 1851 5 1437
spec 1879 1 1880
mp 683 1881 1437
mp 747 1882 1437
mp 1486 1437 1437
intro 1884
intro 1885
mp 1488 1883 1886
intro 1887
dne 1888
mp 1486 1862 1889
intro 1890
intro 1891
intro 1892
intro 1893
gen 1894
gen 1895
gen 1896
mp 1031 1709 1897
mp 862 1437 1898
intro 1899
gen 1900
mp 1139 1437 1901
intro 1902
dne 1903
mp 375 1437 1904
intro 1905
gen 1906
mp 1142 1580 1907
intro 1908
dne 1909
intro 1910
gen 1911
gen 1912
gen 1913
gen 1914
mp 1427 1440 1915
intro 1916
mp 1430 1439 1917
intro 1918
mp 1433 1438 1919
intro 1920
mp 1436 1437 1921
= 169 1221
imp 1923 89
all 1924
imp 1925 89
+ 1226 17
= 690 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1926 1932
imp 1933 89
= 7 1188
imp 1935 89
all 1936
imp 1937 89
+ 1193 5
= 1173 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
= 665 364
imp 1947 89
all 1948
imp 1949 89
imp 1950 842
= 1305 283
imp 1952 89
all 1953
imp 1954 89
imp 1955 1311
imp 1956 89
imp 1951 1957
imp 1958 89
imp 1946 1959
imp 1934 1960
imp 995 1961
all 1962
all 1963
imp 1320 1964
all 1965
= 2 364
imp 1967 89
all 1968
imp 1969 89
* 51 512
s 1971
= 169 1972
imp 1973 89
all 1974
imp 1975 89
* 1 1972
+ 1977 17
= 519 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1976 1983
imp 1984 89
* 51 798
s 1986
= 7 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 5
= 1166 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
= 2 127
imp 2001 89
all 2002
imp 2003 89
imp 2004 842
= 562 0
imp 2006 89
all 2007
imp 2008 89
= 1 1183
imp 2009 2010
imp 2011 89
imp 2005 2012
imp 2013 89
imp 2000 2014
imp 1985 2015
imp 1970 2016
all 2017
all 2018
ind 1320
= 5 0
refl 5
law 2022
subst 839 5 0 1437 2023
subst 104 0 5 2024 1437
intro 2025
mp 2005 1437 2026
= 562 127
imp 2028 89
all 2029
imp 2030 89
spec 181 112 1437
= 1305 0
imp 2033 89
all 2034
imp 2035 89
= 1305 5
imp 2037 89
all 2038
imp 2039 89
imp 97 2040
imp 2036 2041
+ 925 1
= 2043 17
imp 2044 89
all 2045
imp 2046 89
= 2043 5
imp 2048 89
all 2049
imp 2050 89
imp 108 2051
imp 2047 2052
all 2053
spec 125 283 1437
spec 2054 0 2055
spec 2042 112 2056
mp 2009 2057 1437
spec 97 112 1437
mp 2004 2058 2059
mp 2031 2032 2060
intro 2061
dne 2062
intro 2063
mp 2011 2027 2064
intro 2065
intro 2066
= 216 1987
imp 2068 89
all 2069
imp 2070 89
+ 1992 0
= 1166 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2071 2077
imp 2078 89
* 51 1166
s 2080
= 169 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 17
= 1173 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
= 7 2081
imp 2095 89
all 2096
imp 2097 89
+ 2086 5
= 1173 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2098 2104
imp 2105 89
imp 2106 104
imp 2094 2107
* 51 1173
s 2109
= 169 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 17
= 1149 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
= 7 2110
imp 2124 89
all 2125
imp 2126 89
+ 2115 5
= 1149 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2127 2133
imp 2134 89
imp 2135 104
imp 2123 2136
all 2137
= 7 1151
imp 2139 89
all 2140
imp 2141 89
+ 1157 5
= 1156 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2142 2148
imp 2149 89
imp 2150 104
imp 1165 2151
all 2152
all 2153
v n15
= 2155 462
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 460 2160
imp 2161 89
= 2155 617
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 616 2167
imp 2168 89
imp 2169 104
imp 2162 2170
all 2171
all 2172
all 2173
spec 630 798 1437
spec 2174 723 2175
spec 2154 0 2176
spec 2138 1 2177
spec 2108 0 2178
mp 2000 2179 1437
mp 2079 2180 1437
mp 191 2067 2181
intro 2182
= 216 1972
imp 2184 89
all 2185
imp 2186 89
+ 1977 0
= 519 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2187 2193
imp 2194 89
* 51 519
s 2196
= 665 2197
imp 2198 89
all 2199
imp 2200 89
* 1 2197
+ 2202 112
= 690 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2201 2208
imp 2209 89
= 7 2197
imp 2211 89
all 2212
imp 2213 89
+ 2202 5
= 690 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2221 89
= 17 1
imp 2222 2223
imp 2210 2224
= 169 1242
imp 2226 89
all 2227
imp 2228 89
+ 1247 17
= 723 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2229 2235
imp 2236 89
= 7 1242
imp 2238 89
all 2239
imp 2240 89
+ 1247 5
= 723 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2241 2247
imp 2248 89
imp 2249 104
imp 2237 2250
all 2251
imp 807 104
imp 1219 2253
all 2254
all 2255
= 1166 462
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 460 2261
imp 2262 89
= 1166 617
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 616 2268
imp 2269 89
imp 2270 104
imp 2263 2271
all 2272
all 2273
all 2274
spec 630 512 1437
spec 2275 364 2276
spec 2256 0 2277
spec 2252 5 2278
spec 2225 0 2279
mp 1985 2280 1437
mp 2195 2281 1437
mp 2021 2183 2282
intro 2283
intro 2284
intro 2285
gen 2286
gen 2287
mp 2019 2020 2288
* 561 1156
s 2290
= 7 2291
imp 2292 89
all 2293
imp 2294 89
* 1 2291
+ 2296 5
= 2155 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2295 2302
imp 2303 89
imp 2304 89
all 2305
* 168 2155
s 2307
= 7 2308
imp 2309 89
all 2310
imp 2311 89
v n16
* 1 2308
+ 2314 5
= 2313 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2312 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
v n17
= 2326 318
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 307 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
all 2336
spec 335 1149 1437
spec 2337 1173 2338
spec 2325 17 2339
= 562 512
imp 2341 89
all 2342
imp 2343 89
imp 2344 867
= 2043 561
imp 2346 89
all 2347
imp 2348 89
+ 17 127
= 5 2350
imp 2349 2351
imp 2352 89
imp 2345 2353
imp 2354 89
* 563 1166
s 2356
= 7 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 5
= 1173 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
imp 2370 89
all 2371
* 168 1173
s 2373
= 7 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 5
= 1149 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 1156 318
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 307 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
all 2400
spec 335 798 1437
spec 2401 723 2402
spec 2390 112 2403
= 1305 519
imp 2405 89
all 2406
imp 2407 89
imp 2408 888
s 519
+ 2410 1
= 2411 563
imp 2412 89
all 2413
imp 2414 89
+ 112 364
= 17 2416
imp 2415 2417
imp 2418 89
imp 2409 2419
imp 2420 89
* 925 1156
s 2422
= 7 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 5
= 2155 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
imp 2436 89
all 2437
spec 2325 127 2339
= 2043 690
imp 2440 89
all 2441
imp 2442 89
= 112 127
imp 2443 2444
s 690
+ 2446 1
= 2447 925
imp 2448 89
all 2449
imp 2450 89
+ 127 512
= 112 2452
imp 2451 2453
imp 2454 89
imp 2445 2455
imp 2456 89
* 2410 1166
s 2458
= 7 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 5
= 1173 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
imp 2472 89
all 2473
spec 2390 364 2403
= 2411 723
imp 2476 89
all 2477
imp 2478 89
= 127 364
imp 2479 2480
s 723
+ 2482 1
= 2483 2410
imp 2484 89
all 2485
imp 2486 89
+ 364 519
= 127 2488
imp 2487 2489
imp 2490 89
imp 2481 2491
imp 2492 89
+ 519 1
= 2494 723
imp 2495 89
all 2496
imp 2497 89
imp 2498 104
= 2483 519
imp 2500 89
all 2501
imp 2502 89
+ 1 519
= 5 2504
imp 2503 2505
imp 2506 89
imp 2499 2507
imp 2508 89
= 512 690
+ 17 519
= 112 2511
imp 2510 2512
imp 2510 89
= 112 17
imp 2514 2515
imp 2516 89
imp 2513 2517
imp 2518 89
= 364 42
= 127 1310
= 1 512
refl 127
law 2523
subst 773 127 1310 1437 2524
= 2350 1
refl 364
law 2527
subst 2522 364 42 1437 2528
+ 1 127
= 2530 1310
subst 839 5 1 1437 2023
= 8 1310
refl 112
law 2534
subst 971 112 17 1437 2535
refl 42
law 2537
subst 2533 17 112 2536 2538
subst 2531 1 5 2532 2539
subst 2526 42 364 2529 2540
subst 2522 1310 127 2525 2541
intro 2542
= 2447 5
imp 2544 89
all 2545
imp 2546 89
= 519 1
imp 2548 89
imp 2547 2549
spec 189 512 1437
spec 2550 690 2551
mp 2479 2552 1437
mp 2514 1437 2553
mp 2515 2543 2554
intro 2555
= 2494 2410
imp 2557 89
all 2558
imp 2559 89
+ 690 1
= 2561 2446
imp 2562 89
all 2563
imp 2564 89
= 2561 5
imp 2566 89
all 2567
imp 2568 89
imp 2547 2569
imp 2565 2570
+ 723 1
= 2572 17
imp 2573 89
all 2574
imp 2575 89
= 2572 5
imp 2577 89
all 2578
imp 2579 89
imp 108 2580
imp 2576 2581
all 2582
spec 125 512 1437
spec 2583 925 2584
spec 2571 690 2585
spec 102 512 1437
mp 2560 2586 2587
mp 2479 2588 1437
mp 2498 1437 2589
mp 104 2556 2590
intro 2591
mp 2481 1437 2592
+ 512 690
= 1 2594
+ 1 690
= 2350 2596
+ 1310 690
= 2530 2598
subst 839 5 2504 1437 2023
+ 5 690
+ 2601 1
= 2602 2598
+ 2601 112
= 2604 1
+ 1 2511
+ 42 519
= 1 2598
+ 1310 1
+ 5 113
= 2609 2610
spec 23 1 1437
spec 22 17 2612
spec 2611 519 2613
refl 2607
law 2615
subst 2608 2607 2606 2614 2616
+ 519 17
+ 1 2618
+ 690 112
+ 5 2620
= 2621 8
= 2561 2596
spec 15 519 1437
spec 2623 17 2624
refl 2619
law 2626
subst 2622 2618 2511 2625 2627
+ 5 2561
= 2602 2629
spec 22 519 2612
spec 2630 17 2631
subst 2605 2619 2606 2628 2632
subst 2605 2606 2607 2617 2633
subst 2603 17 112 2536 2634
subst 2599 2504 5 2600 2635
subst 2597 42 364 2529 2636
subst 2595 1310 127 2525 2637
intro 2638
mp 2514 1437 1437
mp 2515 2639 2640
intro 2641
= 690 512
imp 2643 89
= 2572 519
imp 2645 89
all 2646
imp 2647 89
+ 798 1
= 2649 5
imp 2650 89
all 2651
imp 2652 89
= 723 1
imp 2654 89
s 798
+ 2656 1
= 2657 5
imp 2658 89
all 2659
imp 2660 89
imp 2655 2661
imp 2653 2662
spec 210 690 1437
spec 2663 512 2664
= 2657 6
imp 2666 89
all 2667
imp 2668 89
imp 2669 2653
spec 252 690 1437
spec 2670 512 2671
mp 2487 2672 1437
mp 2648 2665 2673
= 1 723
refl 690
law 2676
subst 2675 690 512 1437 2677
mp 2510 1437 2678
intro 2679
mp 2644 2674 2680
mp 2503 1437 2681
mp 2505 2642 2682
mp 2489 1437 2683
intro 2684
= 8 2598
subst 971 112 2511 1437 2535
subst 2686 2511 112 2687 2617
subst 2599 1 5 2532 2688
subst 2597 42 364 2529 2689
subst 2595 1310 127 2525 2690
intro 2691
mp 2510 1437 1437
mp 2512 2692 2693
intro 2694
imp 2548 2569
spec 110 512 1437
spec 2696 690 2697
mp 2510 2698 1437
mp 2498 1437 2699
mp 104 2695 2700
mp 2489 1437 2701
intro 2702
mp 2514 2685 2703
intro 2704
dne 2705
intro 2706
mp 2490 2593 2707
intro 2708
intro 2709
s 2350
+ 2711 1
s 2410
* 2713 2155
s 2714
= 2712 2715
imp 2716 89
all 2717
imp 2718 89
* 1 2715
+ 2720 2350
= 2313 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2719 2726
imp 2727 89
= 1305 2715
imp 2729 89
all 2730
imp 2731 89
+ 2720 364
= 2313 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
s 2446
* 2741 2313
s 2742
= 2043 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 512
= 2326 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
= 7 2743
imp 2757 89
all 2758
imp 2759 89
+ 2748 5
= 2326 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2760 2766
imp 2767 89
= 364 1
imp 2768 2769
imp 2756 2770
s 2482
* 2772 2326
s 2773
= 169 2774
imp 2775 89
all 2776
imp 2777 89
v n18
* 1 2774
+ 2780 17
= 2779 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2778 2786
imp 2787 89
= 7 2774
imp 2789 89
all 2790
imp 2791 89
+ 2780 5
= 2779 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2792 2798
imp 2799 89
imp 2800 104
imp 2788 2801
all 2802
* 283 2779
s 2804
= 169 2805
imp 2806 89
all 2807
imp 2808 89
v n19
* 1 2805
+ 2811 17
= 2810 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2809 2817
imp 2818 89
= 7 2805
imp 2820 89
all 2821
imp 2822 89
+ 2811 5
= 2810 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2823 2829
imp 2830 89
imp 2831 104
imp 2819 2832
all 2833
all 2834
v n20
= 2836 462
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 460 2841
imp 2842 89
= 2836 617
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 616 2848
imp 2849 89
imp 2850 104
imp 2843 2851
all 2852
all 2853
all 2854
spec 630 2155 1437
spec 2855 1156 2856
spec 2835 925 2857
spec 2803 127 2858
spec 2771 1310 2859
mp 2740 2860 1437
* 2410 2155
s 2862
= 169 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 17
= 2313 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
* 2410 2326
s 2877
= 562 2878
imp 2879 89
all 2880
imp 2881 89
* 1 2878
+ 2883 127
= 2779 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2882 2889
imp 2890 89
= 2411 798
imp 2892 89
all 2893
imp 2894 89
= 2447 1166
imp 2896 89
all 2897
imp 2898 89
* 2446 2779
s 2900
= 1305 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 364
= 2810 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
* 2446 2313
s 2915
= 7 2916
imp 2917 89
all 2918
imp 2919 89
* 1 2916
+ 2921 5
= 2326 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
+ 5 364
s 2930
+ 2931 1
= 2932 2743
imp 2933 89
all 2934
imp 2935 89
+ 2748 2930
= 2326 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
imp 2929 2944
imp 2914 2945
imp 2899 2946
= 2483 1173
imp 2948 89
all 2949
imp 2950 89
* 2482 2810
s 2952
= 169 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 17
= 2836 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
* 2482 2326
s 2967
= 7 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 5
= 2779 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
= 1185 2774
imp 2982 89
all 2983
imp 2984 89
+ 2780 1183
= 2779 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2985 2991
imp 2992 89
imp 2981 2993
imp 2966 2994
imp 2951 2995
all 2996
= 665 1149
imp 2998 89
all 2999
imp 3000 89
* 283 2836
s 3002
= 169 3003
imp 3004 89
all 3005
imp 3006 89
v n21
* 1 3003
+ 3009 17
= 3008 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3007 3015
imp 3016 89
* 1186 2779
s 3018
= 1185 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 1183
= 2810 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 2831 3032
imp 3017 3033
imp 3001 3034
all 3035
all 3036
spec 3037 512 1437
spec 2997 112 3038
spec 2947 5 3039
mp 2895 3040 1437
mp 2891 3041 1437
mp 2876 3042 1437
mp 2728 2861 3043
mp 2521 2710 3044
intro 3045
s 1310
+ 3047 1
* 2713 1166
s 3049
= 3048 3050
imp 3051 89
all 3052
imp 3053 89
* 1 3050
+ 3055 1310
= 1173 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3054 3061
imp 3062 89
= 2043 3050
imp 3064 89
all 3065
imp 3066 89
+ 3055 512
= 1173 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3067 3073
imp 3074 89
* 2741 1173
s 3076
= 2411 3077
imp 3078 89
all 3079
imp 3080 89
* 1 3077
+ 3082 519
= 1149 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3081 3088
imp 3089 89
= 7 3077
imp 3091 89
all 3092
imp 3093 89
+ 3082 5
= 1149 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3094 3100
imp 3101 89
= 512 1
imp 3102 3103
imp 3090 3104
* 2772 1149
s 3106
= 169 3107
imp 3108 89
all 3109
imp 3110 89
* 1 3107
+ 3112 17
= 1156 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3111 3118
imp 3119 89
= 7 3107
imp 3121 89
all 3122
imp 3123 89
+ 3112 5
= 1156 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3124 3130
imp 3131 89
imp 3132 104
imp 3120 3133
all 3134
* 283 1156
s 3136
= 169 3137
imp 3138 89
all 3139
imp 3140 89
* 1 3137
+ 3142 17
= 2155 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3141 3148
imp 3149 89
= 7 3137
imp 3151 89
all 3152
imp 3153 89
+ 3142 5
= 2155 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
imp 3162 104
imp 3150 3163
all 3164
all 3165
= 2313 462
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 460 3171
imp 3172 89
= 2313 617
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 616 3178
imp 3179 89
imp 3180 104
imp 3173 3181
all 3182
all 3183
all 3184
spec 630 1166 1437
spec 3185 798 3186
spec 3166 925 3187
spec 3135 364 3188
spec 3105 42 3189
mp 3075 3190 1437
* 2410 1149
s 3192
= 665 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 112
= 1156 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
* 2446 1156
s 3207
= 562 3208
imp 3209 89
all 3210
imp 3211 89
* 1 3208
+ 3213 127
= 2155 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3212 3219
imp 3220 89
* 2446 1173
s 3222
= 7 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 5
= 1149 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
+ 5 127
s 3237
+ 3238 1
= 3239 3077
imp 3240 89
all 3241
imp 3242 89
+ 3082 3237
= 1149 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3243 3249
imp 3250 89
imp 3236 3251
imp 3221 3252
imp 2899 3253
* 2482 2155
s 3255
= 169 3256
imp 3257 89
all 3258
imp 3259 89
* 1 3256
+ 3261 17
= 2313 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
* 2482 1149
s 3270
= 7 3271
imp 3272 89
all 3273
imp 3274 89
* 1 3271
+ 3276 5
= 1156 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3275 3282
imp 3283 89
= 1185 3107
imp 3285 89
all 3286
imp 3287 89
+ 3112 1183
= 1156 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3288 3294
imp 3295 89
imp 3284 3296
imp 3269 3297
imp 2951 3298
all 3299
* 283 2313
s 3301
= 169 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 17
= 2326 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
* 1186 1156
s 3316
= 1185 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 1183
= 2155 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
imp 3162 3330
imp 3315 3331
imp 3001 3332
all 3333
all 3334
spec 3335 512 1437
spec 3300 17 3336
spec 3254 1 3337
mp 2895 3338 1437
mp 3206 3339 1437
mp 2472 3340 1437
mp 3063 3191 3341
mp 2520 3046 3342
intro 3343
mp 2516 1437 1437
intro 3345
intro 3346
mp 2518 1437 3347
intro 3348
dne 3349
mp 2516 3344 3350
intro 3351
mp 2513 1437 1437
intro 3353
intro 3354
mp 2518 1437 3355
intro 3356
dne 3357
mp 2513 3352 3358
intro 3359
= 7 3208
imp 3361 89
all 3362
imp 3363 89
+ 3213 5
= 2155 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3364 3370
imp 3371 89
= 519 723
= 127 2596
imp 3373 3374
imp 3373 89
= 127 1
imp 3376 3377
imp 3378 89
imp 3375 3379
imp 3380 89
imp 3372 3381
imp 2914 3382
imp 2899 3383
= 7 3256
imp 3385 89
all 3386
imp 3387 89
+ 3261 5
= 2313 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3388 3394
imp 3395 89
= 690 798
+ 1 723
= 5 3398
imp 3397 3399
imp 3397 89
imp 3401 104
imp 3402 89
imp 3400 3403
imp 3404 89
imp 3396 3405
imp 2966 3406
imp 2951 3407
all 3408
= 7 3302
imp 3410 89
all 3411
imp 3412 89
+ 3307 5
= 2326 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3413 3419
imp 3420 89
= 17 1166
+ 1 798
= 5 3423
imp 3422 3424
imp 3422 89
imp 3426 104
imp 3427 89
imp 3425 3428
imp 3429 89
imp 3421 3430
imp 3017 3431
imp 3001 3432
all 3433
all 3434
spec 3435 512 1437
spec 3409 112 3436
spec 3384 17 3437
mp 2895 3438 1437
mp 2891 3439 1437
mp 3206 3440 1437
mp 2519 3360 3441
intro 3442
mp 2506 1437 1437
intro 3444
intro 3445
mp 2508 1437 3446
intro 3447
dne 3448
mp 2506 3443 3449
intro 3450
mp 2499 1437 1437
intro 3452
intro 3453
mp 2508 1437 3454
intro 3455
dne 3456
mp 2499 3451 3457
intro 3458
= 2494 798
imp 3460 89
all 3461
imp 3462 89
= 2561 1166
imp 3464 89
all 3465
imp 3466 89
= 169 3223
imp 3468 89
all 3469
imp 3470 89
+ 3228 17
= 1149 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
= 2561 798
imp 3480 89
all 3481
imp 3482 89
imp 3483 842
= 2657 690
imp 3485 89
all 3486
imp 3487 89
= 1 2601
imp 3488 3489
imp 3490 89
imp 3484 3491
imp 3492 89
imp 2929 3493
imp 3479 3494
imp 3467 3495
= 2572 1173
imp 3497 89
all 3498
imp 3499 89
= 169 3271
imp 3501 89
all 3502
imp 3503 89
+ 3276 17
= 1156 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3504 3510
imp 3511 89
= 2572 1166
imp 3513 89
all 3514
imp 3515 89
imp 3516 842
s 1166
+ 3518 1
= 3519 723
imp 3520 89
all 3521
imp 3522 89
+ 5 723
= 1 3524
imp 3523 3525
imp 3526 89
imp 3517 3527
imp 3528 89
imp 2981 3529
imp 3512 3530
imp 3500 3531
all 3532
spec 3533 1 1437
spec 3496 5 3534
spec 2571 723 2585
mp 2560 3536 2587
mp 2895 3537 1437
mp 3463 3535 3538
mp 2472 3539 1437
mp 2876 3540 1437
mp 2509 3459 3541
mp 2493 1437 3542
intro 3543
gen 3544
mp 2474 2475 3545
intro 3546
dne 3547
mp 2457 1437 3548
intro 3549
gen 3550
mp 2438 2439 3551
intro 3552
dne 3553
mp 2421 1437 3554
intro 3555
gen 3556
mp 2372 2404 3557
intro 3558
dne 3559
mp 2355 1437 3560
intro 3561
gen 3562
mp 2306 2340 3563
intro 3564
dne 3565
intro 3566
intro 3567
intro 3568
gen 3569
gen 3570
intro 3571
gen 3572
mp 1966 2289 3573
intro 3574
intro 3575
intro 3576
intro 3577
intro 3578
gen 3579
gen 3580
gen 3581
gen 3582
gen 3583
gen 3584
gen 3585
gen 3586
gen 3587
gen 3588
gen 3589
mp 1337 1437 3590
s 168
* 3592 127
s 3593
= 7 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 5
= 364 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
imp 3607 191
imp 740 3608
all 3609
imp 1407 3610
all 3611
= 2 17
imp 3613 89
all 3614
imp 3615 89
* 51 112
s 3617
= 7 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 5
= 127 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
imp 3631 191
imp 3616 3632
all 3633
ind 1407
= 216 3618
imp 3636 89
all 3637
imp 3638 89
+ 3623 0
= 127 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3639 3645
imp 3646 89
= 169 1257
imp 3648 89
all 3649
imp 3650 89
+ 1262 17
= 364 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3651 3657
imp 3658 89
= 7 1257
imp 3660 89
all 3661
imp 3662 89
+ 1262 5
= 364 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3663 3669
imp 3670 89
imp 3671 104
imp 3659 3672
* 51 364
s 3674
= 169 3675
imp 3676 89
all 3677
imp 3678 89
* 1 3675
+ 3680 17
= 512 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
= 7 3675
imp 3689 89
all 3690
imp 3691 89
+ 3680 5
= 512 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3692 3698
imp 3699 89
imp 3700 104
imp 3688 3701
all 3702
= 169 957
imp 3704 89
all 3705
imp 3706 89
+ 962 17
= 519 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3707 3713
imp 3714 89
imp 970 104
imp 3715 3716
all 3717
all 3718
= 690 462
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 460 3724
imp 3725 89
= 690 617
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 616 3731
imp 3732 89
imp 3733 104
imp 3726 3734
all 3735
all 3736
all 3737
spec 630 112 1437
spec 3738 17 3739
spec 3719 0 3740
spec 3703 1 3741
spec 3673 0 3742
mp 3631 3743 1437
mp 3647 3744 1437
intro 3745
intro 3746
gen 3747
mp 3634 3635 3748
imp 1354 89
all 3750
imp 528 89
all 3752
imp 3753 89
= 690 318
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 307 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
all 3764
spec 335 127 1437
spec 3765 112 3766
spec 3754 5 3767
+ 1 0
= 5 3769
subst 839 5 3769 1437 2023
= 3769 0
refl 1
law 3773
subst 842 1 0 1437 3774
add0 0
law 3776
subst 3772 0 1 3775 3777
subst 191 3769 5 3771 3778
intro 3779
+ 5 0
s 3781
+ 3782 1
= 3783 1356
imp 3784 89
all 3785
imp 3786 89
+ 1361 3781
= 512 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3787 3793
imp 3794 89
= 169 1356
imp 3796 89
all 3797
imp 3798 89
+ 1361 17
= 512 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3799 3805
imp 3806 89
s 561
* 3808 512
s 3809
= 665 3810
imp 3811 89
all 3812
imp 3813 89
* 1 3810
+ 3815 112
= 519 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3814 3821
imp 3822 89
= 7 3810
imp 3824 89
all 3825
imp 3826 89
+ 3815 5
= 519 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 3827 3833
imp 3834 89
imp 3835 2223
imp 3823 3836
s 563
* 3838 519
s 3839
= 169 3840
imp 3841 89
all 3842
imp 3843 89
* 1 3840
+ 3845 17
= 690 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3844 3851
imp 3852 89
= 7 3840
imp 3854 89
all 3855
imp 3856 89
+ 3845 5
= 690 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3857 3863
imp 3864 89
imp 3865 104
imp 3853 3866
all 3867
* 283 690
s 3869
= 169 3870
imp 3871 89
all 3872
imp 3873 89
* 1 3870
+ 3875 17
= 723 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3874 3881
imp 3882 89
= 7 3870
imp 3884 89
all 3885
imp 3886 89
+ 3875 5
= 723 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3887 3893
imp 3894 89
imp 3895 104
imp 3883 3896
all 3897
all 3898
= 798 462
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 460 3904
imp 3905 89
= 798 617
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 616 3911
imp 3912 89
imp 3913 104
imp 3906 3914
all 3915
all 3916
all 3917
spec 630 364 1437
spec 3918 127 3919
spec 3899 168 3920
spec 3868 5 3921
spec 3837 3769 3922
mp 3807 3923 1437
= 216 759
imp 3925 89
all 3926
imp 3927 89
+ 764 0
= 690 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3928 3934
imp 3935 89
= 562 364
imp 3937 89
all 3938
imp 3939 89
* 561 690
s 3941
= 216 3942
imp 3943 89
all 3944
imp 3945 89
* 1 3942
+ 3947 0
= 723 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3946 3953
imp 3954 89
* 561 512
s 3956
= 7 3957
imp 3958 89
all 3959
imp 3960 89
* 1 3957
+ 3962 5
= 519 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3961 3968
imp 3969 89
= 3783 3810
imp 3971 89
all 3972
imp 3973 89
+ 3815 3781
= 519 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3974 3980
imp 3981 89
imp 3970 3982
imp 3955 3983
imp 3940 3984
= 1305 512
imp 3986 89
all 3987
imp 3988 89
* 563 723
s 3990
= 169 3991
imp 3992 89
all 3993
imp 3994 89
* 1 3991
+ 3996 17
= 798 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
* 563 519
s 4005
= 7 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 5
= 690 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
= 1185 3840
imp 4020 89
all 4021
imp 4022 89
+ 3845 1183
= 690 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4019 4031
imp 4004 4032
imp 3989 4033
all 4034
* 1186 690
s 4036
= 1185 4037
imp 4038 89
all 4039
imp 4040 89
* 1 4037
+ 4042 1183
= 723 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4041 4048
imp 4049 89
imp 3895 4050
imp 1739 4051
imp 1595 4052
all 4053
all 4054
spec 4055 17 1437
spec 4035 0 4056
spec 3985 1 4057
mp 1341 4058 1437
= 216 1473
imp 4060 89
all 4061
imp 4062 89
+ 1478 0
= 723 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4063 4069
imp 4070 89
imp 1444 4071
spec 4072 17 1437
mp 1341 4073 1437
mp 3936 4059 4074
mp 1354 4075 1437
mp 3795 3924 4076
mp 3770 3780 4077
intro 4078
imp 3970 191
imp 1624 4080
spec 4081 1 1437
= 113 283
imp 4083 89
all 4084
imp 4085 89
= 128 561
imp 4087 89
all 4088
imp 4089 89
= 562 5
imp 4091 89
all 4092
imp 4093 89
imp 4094 635
imp 4090 4095
= 1648 17
imp 4097 89
all 4098
imp 4099 89
= 1648 5
imp 4101 89
all 4102
imp 4103 89
imp 108 4104
imp 4100 4105
all 4106
spec 125 17 1437
spec 4107 168 4108
spec 4096 112 4109
spec 102 17 1437
mp 4086 4110 4111
mp 1341 4112 1437
mp 862 4082 4113
mp 1354 4114 1437
mp 191 4079 4115
mp 2021 1437 4116
intro 4117
gen 4118
mp 3751 3768 4119
intro 4120
dne 4121
intro 4122
intro 4123
gen 4124
intro 4125
gen 4126
mp 3612 3749 4127
intro 4128
intro 4129
intro 4130
gen 4131
gen 4132
gen 4133
gen 4134
gen 4135
mp 1416 3591 4136
intro 4137
mp 1419 1438 4138
intro 4139
mp 1422 1922 4140
intro 4141
intro 4142
= 7 168
imp 4144 89
all 4145
imp 4146 89
imp 4147 1099
all 4148
imp 916 1134
all 4150
all 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4149 4158
imp 1144 4159
all 4160
= 7 0
imp 4162 89
all 4163
imp 4164 89
= 169 425
imp 4166 89
all 4167
imp 4168 89
* 1 425
+ 4170 17
= 364 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4169 4176
imp 4177 89
imp 4178 89
imp 423 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4165 4184
all 4185
= 169 0
imp 4187 89
all 4188
imp 4189 89
imp 325 1462
imp 4190 4191
all 4192
all 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4186 4200
ind 1144
= 0 318
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 307 4207
imp 4208 89
imp 4209 1096
imp 4190 4210
all 4211
all 4212
imp 4213 89
all 4214
imp 4215 89
spec 4198 0 1437
* 168 0
s 4218
= 7 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 5
= 0 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
imp 4232 4181
imp 4190 4233
all 4234
all 4235
spec 4214 0 1437
= 169 17
imp 4238 89
all 4239
imp 4240 89
spec 181 5 1437
= 665 0
imp 4243 89
all 4244
imp 4245 89
= 665 5
imp 4247 89
all 4248
imp 4249 89
imp 97 4250
imp 4246 4251
= 562 17
imp 4253 89
all 4254
imp 4255 89
imp 108 4094
imp 4256 4257
all 4258
spec 125 6 1437
spec 4259 0 4260
spec 4252 5 4261
mp 4190 4262 1437
spec 97 5 1437
mp 3616 4263 4264
mp 4241 4242 4265
intro 4266
dne 4267
intro 4268
intro 4269
gen 4270
gen 4271
mp 4236 4237 4272
intro 4273
mp 4216 4217 4274
intro 4275
intro 4276
mp 4201 4202 4277
imp 287 1465
spec 4279 1 1437
= 25 168
imp 4281 89
all 4282
imp 4283 89
imp 121 186
imp 740 4285
imp 108 4250
imp 1104 4287
all 4288
spec 125 193 1437
spec 4289 5 4290
spec 4286 6 4291
mp 379 4292 1437
spec 102 5 1437
mp 4284 4293 4294
mp 4147 4280 4295
intro 4296
gen 4297
mp 1115 1437 4298
imp 933 1490
all 4300
all 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
= 169 2410
imp 4309 89
all 4310
imp 4311 89
imp 325 1691
imp 4312 4313
all 4314
all 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
= 562 1446
imp 4323 89
all 4324
imp 4325 89
+ 1451 127
= 519 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 4334 89
imp 1444 4335
imp 4336 89
imp 4337 89
all 4338
= 665 283
imp 4340 89
all 4341
imp 4342 89
imp 1133 89
all 4344
imp 4345 89
imp 920 4346
spec 4347 17 1437
spec 92 168 1437
mp 4343 4348 4349
= 169 2446
imp 4351 89
all 4352
imp 4353 89
imp 325 1848
imp 4354 4355
all 4356
all 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
* 925 5
s 4365
= 665 4366
imp 4367 89
all 4368
imp 4369 89
* 1 4366
+ 4371 112
= 17 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4370 4377
imp 4378 89
imp 528 325
imp 1642 4380
all 4381
all 4382
imp 4383 89
imp 4379 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
* 2410 5
s 4392
= 665 4393
imp 4394 89
all 4395
imp 4396 89
* 1 4393
+ 4398 112
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4397 4404
imp 4405 89
= 169 723
imp 4407 89
all 4408
imp 4409 89
imp 4410 700
all 4411
all 4412
imp 4413 89
imp 4406 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 732 325
imp 683 4423
all 4424
all 4425
imp 4426 89
imp 679 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
all 4435
= 798 692
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 689 4441
imp 4442 89
imp 4443 325
imp 683 4444
all 4445
all 4446
imp 4447 89
imp 679 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
all 4456
all 4457
spec 715 17 1437
spec 4458 5 4459
spec 4436 112 4460
spec 4422 1 4461
= 169 2482
imp 4463 89
all 4464
imp 4465 89
= 7 798
imp 4467 89
all 4468
imp 4469 89
* 6 1166
s 4471
= 169 4472
imp 4473 89
all 4474
imp 4475 89
* 1 4472
+ 4477 17
= 1173 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4476 4483
imp 4484 89
imp 4485 89
imp 4470 4486
imp 4487 89
imp 325 4488
imp 4466 4489
all 4490
all 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
= 169 2656
imp 4499 89
all 4500
imp 4501 89
= 7 1166
imp 4503 89
all 4504
imp 4505 89
* 6 1173
s 4507
= 169 4508
imp 4509 89
all 4510
imp 4511 89
* 1 4508
+ 4513 17
= 1149 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4512 4519
imp 4520 89
imp 4521 89
imp 4506 4522
imp 4523 89
imp 325 4524
imp 4502 4525
all 4526
all 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 1587 4488
imp 4466 4535
all 4536
all 4537
imp 4538 89
all 4539
imp 4540 89
spec 4532 5 1437
spec 4539 1 1437
= 5 519
imp 4544 89
= 665 723
imp 4546 89
all 4547
imp 4548 89
= 665 4472
imp 4550 89
all 4551
imp 4552 89
+ 4477 112
= 1173 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4553 4559
imp 4560 89
imp 4561 89
imp 4470 4562
imp 4563 89
imp 772 4564
imp 4549 4565
= 169 798
imp 4567 89
all 4568
imp 4569 89
imp 732 4524
imp 4570 4571
all 4572
spec 4573 5 1437
spec 4566 1 4574
mp 1642 4575 1437
imp 732 1689
imp 4570 4577
all 4578
all 4579
= 169 1166
imp 4581 89
all 4582
imp 4583 89
imp 948 528
imp 4584 4585
all 4586
all 4587
imp 624 772
imp 4549 4589
imp 4588 4590
= 169 1173
imp 4592 89
all 4593
imp 4594 89
* 168 798
s 4596
= 7 4597
imp 4598 89
all 4599
imp 4600 89
* 1 4597
+ 4602 5
= 1166 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4601 4608
imp 4609 89
imp 4610 699
imp 4595 4611
all 4612
all 4613
imp 1689 732
imp 4570 4615
imp 4614 4616
all 4617
* 168 1166
s 4619
= 7 4620
imp 4621 89
all 4622
imp 4623 89
* 1 4620
+ 4625 5
= 1173 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4624 4631
imp 4632 89
imp 4633 732
imp 511 4634
all 4635
all 4636
imp 528 948
imp 740 4638
imp 4637 4639
all 4640
all 4641
= 798 521
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 518 4647
imp 4648 89
imp 2387 4649
imp 511 4650
all 4651
all 4652
= 690 643
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 641 4658
imp 4659 89
imp 4660 4610
imp 740 4661
imp 4653 4662
all 4663
all 4664
all 4665
* 168 1149
s 4667
= 7 4668
imp 4669 89
all 4670
imp 4671 89
* 1 4668
+ 4673 5
= 1156 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4672 4679
imp 4680 89
imp 4681 528
imp 511 4682
all 4683
all 4684
imp 747 4633
imp 740 4686
imp 4685 4687
all 4688
all 4689
all 4690
all 4691
= 2155 725
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 722 4697
imp 4698 89
imp 4699 528
imp 511 4700
all 4701
all 4702
= 1149 521
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 518 4708
imp 4709 89
imp 747 4710
imp 740 4711
imp 4703 4712
all 4713
all 4714
all 4715
all 4716
all 4717
spec 756 512 1437
spec 4718 364 4719
spec 4692 112 4720
spec 4666 17 4721
spec 4642 519 4722
spec 4618 5 4723
spec 4591 1 4724
mp 4580 4725 1437
mp 1642 4726 1437
mp 325 4727 1437
mp 528 4576 4728
intro 4729
= 25 690
imp 4731 89
all 4732
imp 4733 89
imp 2223 89
imp 4735 4250
imp 121 4736
spec 210 5 1437
spec 4737 519 4738
= 665 6
imp 4740 89
all 4741
imp 4742 89
imp 4743 121
spec 252 5 1437
spec 4744 519 4745
mp 4354 4746 1437
mp 4734 4739 4747
mp 4545 4748 1437
mp 1642 4730 4749
mp 1848 1437 4750
intro 4751
imp 4633 89
imp 4570 4753
imp 4754 89
subst 839 5 519 1437 2023
= 2483 4472
imp 4757 89
all 4758
imp 4759 89
+ 4477 723
= 1173 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4760 4766
imp 4767 89
imp 4768 89
imp 4470 4769
imp 4770 89
* 2446 112
s 4772
= 7 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 5
= 127 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
= 1305 4773
imp 4787 89
all 4788
imp 4789 89
+ 4778 364
= 127 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4790 4796
imp 4797 89
* 2482 127
s 4799
= 2043 4800
imp 4801 89
all 4802
imp 4803 89
* 1 4800
+ 4805 512
= 364 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4804 4811
imp 4812 89
= 7 4800
imp 4814 89
all 4815
imp 4816 89
+ 4805 5
= 364 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4817 4823
imp 4824 89
imp 4825 2769
imp 4813 4826
* 2656 364
s 4828
= 169 4829
imp 4830 89
all 4831
imp 4832 89
* 1 4829
+ 4834 17
= 512 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4833 4840
imp 4841 89
= 7 4829
imp 4843 89
all 4844
imp 4845 89
+ 4834 5
= 512 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4846 4852
imp 4853 89
imp 4854 104
imp 4842 4855
all 4856
spec 3719 519 3740
spec 4857 127 4858
spec 4827 1 4859
mp 4798 4860 1437
subst 4178 5 519 1437 1437
mp 4786 4861 4862
subst 4771 127 1 4863 1437
subst 4755 519 5 4756 4864
mp 1848 1437 4865
intro 4866
mp 4545 4752 4867
intro 4868
dne 4869
intro 4870
intro 4871
gen 4872
gen 4873
mp 4358 4543 4874
intro 4875
mp 4541 4542 4876
intro 4877
intro 4878
mp 4383 1437 1437
intro 4880
intro 4881
mp 4385 1437 4882
intro 4883
dne 4884
mp 4383 4879 4885
intro 4886
mp 4379 1437 1437
intro 4888
intro 4889
mp 4385 1437 4890
intro 4891
dne 4892
mp 4379 4887 4893
intro 4894
mp 4386 4895 1437
mp 4534 1437 4896
intro 4897
gen 4898
mp 4388 1437 4899
intro 4900
dne 4901
mp 4498 1437 4902
intro 4903
gen 4904
mp 4391 4462 4905
intro 4906
dne 4907
mp 4364 1437 4908
intro 4909
gen 4910
mp 4339 4350 4911
intro 4912
dne 4913
mp 4322 1437 4914
intro 4915
gen 4916
mp 1139 1437 4917
intro 4918
dne 4919
mp 4308 1437 4920
intro 4921
gen 4922
mp 1142 4299 4923
intro 4924
dne 4925
intro 4926
intro 4927
gen 4928
mp 4161 4278 4929
gen 4930
gen 4931
gen 4932
mp 1148 4143 4933
intro 4934
* 563 5
s 4936
= 665 4937
imp 4938 89
all 4939
imp 4940 89
* 1 4937
+ 4942 112
= 17 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4941 4948
imp 4949 89
imp 1599 4423
all 4951
all 4952
imp 4953 89
imp 4950 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 948 325
imp 1642 4962
all 4963
all 4964
imp 4965 89
imp 4379 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4610 325
imp 683 4975
all 4976
all 4977
imp 4978 89
imp 679 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
all 4987
= 1173 692
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 689 4993
imp 4994 89
imp 4995 325
imp 683 4996
all 4997
all 4998
imp 4999 89
imp 679 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
all 5008
all 5009
spec 715 127 1437
spec 5010 112 5011
spec 4988 17 5012
spec 4974 1 5013
= 562 112
imp 5015 89
all 5016
imp 5017 89
= 1305 127
imp 5019 89
all 5020
imp 5021 89
= 665 2446
imp 5023 89
all 5024
imp 5025 89
imp 4354 1026
imp 5026 5027
all 5028
all 5029
all 5030
imp 4312 1069
all 5032
all 5033
imp 4354 1588
all 5035
all 5036
= 665 2482
imp 5038 89
all 5039
imp 5040 89
imp 4466 1615
imp 5041 5042
all 5043
all 5044
all 5045
= 2043 364
imp 5047 89
all 5048
imp 5049 89
imp 5046 5050
imp 5037 5051
imp 4466 1631
all 5053
all 5054
= 665 2656
imp 5056 89
all 5057
imp 5058 89
imp 4502 1026
imp 5059 5060
all 5061
all 5062
all 5063
= 2411 512
imp 5065 89
all 5066
imp 5067 89
imp 5064 5068
imp 5055 5069
all 5070
spec 1039 561 1656
spec 5071 5 5072
spec 5052 1 5073
imp 809 89
imp 807 1471
imp 1638 5076
imp 4610 1630
imp 4410 5078
all 5079
spec 5080 5 1437
spec 5077 1 5081
mp 1599 5082 1437
imp 4610 1689
imp 4410 5084
all 5085
all 5086
imp 4633 528
imp 4570 5088
all 5089
all 5090
imp 624 807
imp 1638 5092
imp 5091 5093
imp 2387 699
imp 4584 5095
all 5096
all 5097
imp 1689 4610
imp 4410 5099
imp 5098 5100
all 5101
imp 4681 732
imp 511 5103
all 5104
all 5105
imp 528 4633
imp 740 5107
imp 5106 5108
all 5109
all 5110
* 168 1156
s 5112
= 7 5113
imp 5114 89
all 5115
imp 5116 89
* 1 5113
+ 5118 5
= 2155 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5117 5124
imp 5125 89
imp 5126 4649
imp 511 5127
all 5128
all 5129
imp 4660 2387
imp 740 5131
imp 5130 5132
all 5133
all 5134
all 5135
imp 2322 528
imp 511 5137
all 5138
all 5139
imp 747 4681
imp 740 5141
imp 5140 5142
all 5143
all 5144
all 5145
all 5146
= 2326 725
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 722 5152
imp 5153 89
imp 5154 528
imp 511 5155
all 5156
all 5157
= 2155 521
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 518 5163
imp 5164 89
imp 747 5165
imp 740 5166
imp 5158 5167
all 5168
all 5169
all 5170
all 5171
all 5172
spec 756 690 1437
spec 5173 519 5174
spec 5147 112 5175
spec 5136 17 5176
spec 5111 512 5177
spec 5102 5 5178
spec 5094 1 5179
mp 5087 5180 1437
mp 1599 5181 1437
mp 325 5182 1437
mp 732 5083 5183
intro 5184
= 25 519
imp 5186 89
all 5187
imp 5188 89
spec 4737 512 4738
spec 4744 512 4745
mp 4312 5191 1437
mp 5189 5190 5192
mp 5075 5193 1437
mp 1599 5185 5194
mp 1068 1437 5195
intro 5196
* 2410 112
s 5198
= 1305 5199
imp 5200 89
all 5201
imp 5202 89
* 1 5199
+ 5204 364
= 127 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5203 5210
imp 5211 89
= 7 5199
imp 5213 89
all 5214
imp 5215 89
+ 5204 5
= 127 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5216 5222
imp 5223 89
* 2446 127
s 5225
= 169 5226
imp 5227 89
all 5228
imp 5229 89
* 1 5226
+ 5231 17
= 364 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5230 5237
imp 5238 89
= 7 5226
imp 5240 89
all 5241
imp 5242 89
+ 5231 5
= 364 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5243 5249
imp 5250 89
imp 5251 104
imp 5239 5252
* 2482 364
s 5254
= 169 5255
imp 5256 89
all 5257
imp 5258 89
* 1 5255
+ 5260 17
= 512 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5259 5266
imp 5267 89
= 7 5255
imp 5269 89
all 5270
imp 5271 89
+ 5260 5
= 512 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5272 5278
imp 5279 89
imp 5280 104
imp 5268 5281
all 5282
spec 3719 512 3740
spec 5283 1 5284
spec 5253 127 5285
subst 4178 5 512 1437 1437
mp 5224 5286 5287
mp 5212 5288 1437
subst 842 1 127 5289 3774
subst 1471 127 1 5290 1437
mp 1068 1437 5291
intro 5292
mp 5075 5197 5293
intro 5294
dne 5295
intro 5296
intro 5297
gen 5298
gen 5299
mp 5034 5074 5300
= 17 519
imp 5302 89
= 562 723
imp 5304 89
all 5305
imp 5306 89
* 561 798
s 5308
= 7 5309
imp 5310 89
all 5311
imp 5312 89
* 1 5309
+ 5314 5
= 1166 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5313 5320
imp 5321 89
imp 1751 2515
imp 5322 5323
imp 4549 5324
imp 5307 5325
= 1305 798
imp 5327 89
all 5328
imp 5329 89
= 127 5
imp 4633 5331
imp 2370 5332
imp 4570 5333
imp 5330 5334
all 5335
= 665 1166
imp 5337 89
all 5338
imp 5339 89
* 283 1173
s 5341
= 7 5342
imp 5343 89
all 5344
imp 5345 89
* 1 5342
+ 5347 5
= 1149 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5346 5353
imp 5354 89
imp 2387 37
imp 5355 5356
imp 4584 5357
imp 5340 5358
all 5359
all 5360
spec 5361 17 1437
spec 5336 5 5362
spec 5326 1 5363
mp 1638 5364 1437
mp 1642 5365 1437
imp 1813 5322
imp 5307 5367
imp 5098 5368
imp 4595 5103
all 5370
all 5371
imp 4570 5107
imp 5372 5373
all 5374
imp 5126 948
imp 511 5376
all 5377
all 5378
imp 699 2387
imp 740 5380
imp 5379 5381
all 5382
all 5383
= 1166 521
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 518 5389
imp 5390 89
imp 2322 5391
imp 511 5392
all 5393
all 5394
= 723 643
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 641 5400
imp 5401 89
imp 5402 4681
imp 740 5403
imp 5395 5404
all 5405
all 5406
all 5407
* 168 2313
s 5409
= 7 5410
imp 5411 89
all 5412
imp 5413 89
* 1 5410
+ 5415 5
= 2326 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5414 5421
imp 5422 89
imp 5423 528
imp 511 5424
all 5425
all 5426
imp 747 5126
imp 740 5428
imp 5427 5429
all 5430
all 5431
all 5432
all 5433
= 2779 725
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
imp 722 5439
imp 5440 89
imp 5441 528
imp 511 5442
all 5443
all 5444
= 2313 521
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 518 5450
imp 5451 89
imp 747 5452
imp 740 5453
imp 5445 5454
all 5455
all 5456
all 5457
all 5458
all 5459
spec 756 723 1437
spec 5460 690 5461
spec 5434 127 5462
spec 5408 112 5463
spec 5384 519 5464
spec 5375 17 5465
spec 5369 1 5466
mp 5091 5467 1437
mp 1638 5468 1437
mp 624 5469 1437
mp 807 5366 5470
imp 1354 1751
imp 4549 5472
imp 5098 5473
spec 5375 5 5465
spec 5474 1 5475
mp 5091 5476 1437
mp 1642 5477 1437
mp 747 5478 1437
mp 948 5471 5479
intro 5480
mp 1642 5481 4749
mp 37 1437 5482
intro 5483
= 2411 1832
imp 5485 89
all 5486
imp 5487 89
+ 1837 519
= 1166 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5488 5494
imp 5495 89
imp 5496 89
imp 1020 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
= 2043 793
imp 5503 89
all 5504
imp 5505 89
+ 799 512
= 798 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
imp 5514 89
imp 1638 5515
imp 5516 89
spec 5500 17 1437
mp 1638 1437 1437
= 2043 5226
imp 5520 89
all 5521
imp 5522 89
+ 5231 512
= 364 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5523 5529
imp 5530 89
* 2656 512
s 5532
= 169 5533
imp 5534 89
all 5535
imp 5536 89
* 1 5533
+ 5538 17
= 519 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5537 5544
imp 5545 89
= 7 5533
imp 5547 89
all 5548
imp 5549 89
+ 5538 5
= 519 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5558 104
imp 5546 5559
all 5560
imp 772 104
imp 1299 5562
all 5563
all 5564
= 723 462
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 460 5570
imp 5571 89
= 723 617
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 616 5577
imp 5578 89
imp 5579 104
imp 5572 5580
all 5581
all 5582
all 5583
spec 630 127 1437
spec 5584 112 5585
spec 5565 519 5586
spec 5561 1 5587
spec 5282 364 5588
subst 1093 5 519 1437 1437
mp 5251 5589 5590
mp 5531 5591 1437
subst 5322 1 364 5592 5470
mp 5514 5519 5593
intro 5594
mp 5517 5518 5595
intro 5596
mp 5502 1437 5597
intro 5598
dne 5599
mp 37 1437 5600
intro 5601
mp 4545 5484 5602
intro 5603
dne 5604
intro 5605
= 113 690
imp 5607 89
all 5608
imp 5609 89
imp 1722 89
imp 5611 4094
imp 635 5612
spec 210 17 1437
spec 5613 519 5614
= 562 6
imp 5616 89
all 5617
imp 5618 89
imp 5619 635
spec 252 17 1437
spec 5620 519 5621
mp 5026 5622 1437
mp 5610 5615 5623
mp 5303 5624 1437
mp 1638 5606 5625
mp 37 1437 5626
intro 5627
= 2043 935
imp 5629 89
all 5630
imp 5631 89
+ 940 512
= 798 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5632 5638
imp 5639 89
imp 5640 89
imp 1642 5641
imp 5642 89
spec 5500 5 1437
mp 1642 1437 1437
subst 1093 17 519 1437 1437
mp 5251 5589 5646
mp 5531 5647 1437
subst 1751 1 364 5648 5479
mp 5640 5645 5649
intro 5650
mp 5643 5644 5651
intro 5652
mp 5502 1437 5653
intro 5654
dne 5655
intro 5656
mp 1642 5657 4749
mp 37 1437 5658
intro 5659
subst 1722 519 5 4756 1437
mp 37 1437 5661
intro 5662
mp 4545 5660 5663
intro 5664
dne 5665
mp 37 1437 5666
intro 5667
mp 5303 5628 5668
intro 5669
dne 5670
intro 5671
intro 5672
intro 5673
intro 5674
gen 5675
gen 5676
gen 5677
mp 5031 5301 5678
intro 5679
mp 4953 1437 1437
intro 5681
intro 5682
mp 4955 1437 5683
intro 5684
dne 5685
mp 4953 5680 5686
intro 5687
mp 4950 1437 1437
intro 5689
intro 5690
mp 4955 1437 5691
intro 5692
dne 5693
mp 4950 5688 5694
intro 5695
mp 4956 5696 1437
mp 5022 1437 5697
intro 5698
gen 5699
mp 4958 1437 5700
intro 5701
dne 5702
mp 5018 1437 5703
intro 5704
gen 5705
mp 4961 5014 5706
intro 5707
dne 5708
intro 5709
intro 5710
intro 5711
intro 5712
gen 5713
gen 5714
gen 5715
gen 5716
gen 5717
mp 1113 4935 5718
intro 5719
imp 511 1045
all 5721
all 5722
= 113 561
imp 5724 89
all 5725
imp 5726 89
imp 1031 5727
imp 5723 5728
all 5729
all 5730
all 5731
imp 1077 5732
all 5733
imp 325 4165
imp 511 5735
all 5736
all 5737
= 113 0
imp 5739 89
all 5740
imp 5741 89
imp 1031 5742
imp 5738 5743
all 5744
all 5745
all 5746
ind 1077
= 17 0
imp 5749 89
= 7 1377
imp 5751 89
all 5752
imp 5753 89
+ 1382 5
= 112 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
imp 5762 89
all 5763
imp 1587 89
all 5765
imp 5766 89
all 5767
spec 335 5 1437
spec 5768 1 5769
spec 333 0 5770
= 128 0
imp 5772 89
all 5773
imp 5774 89
spec 181 1 1437
imp 97 186
imp 4190 5777
spec 4289 0 4290
spec 5778 1 5779
= 216 364
imp 5781 89
all 5782
imp 5783 89
imp 3631 4165
imp 5784 5785
imp 747 4165
imp 683 5787
all 5788
spec 5789 0 1437
spec 5786 1 5790
= 0 112
imp 5792 89
= 0 1
imp 5794 89
imp 5795 229
imp 97 5796
spec 210 0 1437
spec 5797 112 5798
mp 2004 5799 2059
= 112 0
refl 0
law 5802
subst 191 0 112 1437 5803
mp 5801 1437 5804
intro 5805
mp 5793 5800 5806
mp 359 5791 5807
mp 5762 5808 1437
mp 4165 5780 5809
spec 97 1 1437
mp 97 5810 5811
mp 180 5776 5812
intro 5813
dne 5814
mp 5775 1437 5815
intro 5816
gen 5817
mp 5764 5771 5818
intro 5819
dne 5820
mp 5742 1437 5821
intro 5822
= 8 0
imp 5824 89
all 5825
imp 5826 89
refl 17
law 5828
subst 891 17 0 1437 5829
spec 97 0 1437
subst 5827 0 17 5830 5831
mp 5742 1437 5832
intro 5833
mp 5750 5823 5834
intro 5835
dne 5836
intro 5837
intro 5838
gen 5839
gen 5840
gen 5841
mp 5747 5748 5842
= 112 193
imp 5844 89
all 5845
spec 198 17 1437
mp 5750 5847 1437
= 128 563
imp 5849 89
all 5850
imp 5851 89
= 8 925
imp 5853 89
all 5854
imp 5855 89
subst 971 112 193 1437 2535
= 169 561
imp 5858 89
all 5859
imp 5860 89
imp 1689 37
imp 1354 5862
imp 5861 5863
imp 1057 5864
all 5865
all 5866
all 5867
= 7 2410
imp 5869 89
all 5870
imp 5871 89
imp 747 5872
imp 586 5873
all 5874
all 5875
imp 325 4470
imp 511 5877
all 5878
all 5879
imp 1031 5610
imp 5880 5881
all 5882
all 5883
all 5884
imp 325 4506
imp 511 5886
all 5887
all 5888
= 113 723
imp 5890 89
all 5891
imp 5892 89
imp 1031 5893
imp 5889 5894
all 5895
all 5896
all 5897
= 512 318
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 307 5903
imp 5904 89
= 7 2446
imp 5906 89
all 5907
imp 5908 89
imp 5905 5909
imp 5861 5910
all 5911
all 5912
= 665 563
imp 5914 89
all 5915
imp 5916 89
= 519 617
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 616 5922
imp 5923 89
= 519 643
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 641 5929
imp 5930 89
imp 5931 37
imp 5924 5932
imp 916 5933
imp 5917 5934
all 5935
all 5936
all 5937
imp 5938 933
imp 5913 5939
imp 5898 5940
= 7 1173
imp 5942 89
all 5943
imp 5944 89
imp 325 5945
imp 511 5946
all 5947
all 5948
= 113 798
imp 5950 89
all 5951
imp 5952 89
imp 1031 5953
imp 5949 5954
all 5955
all 5956
all 5957
= 7 2482
imp 5959 89
all 5960
imp 5961 89
imp 325 5962
imp 916 5963
all 5964
all 5965
= 665 2410
imp 5967 89
all 5968
imp 5969 89
imp 1053 5970
imp 5966 5971
imp 5958 5972
all 5973
= 7 1149
imp 5975 89
all 5976
imp 5977 89
imp 325 5978
imp 511 5979
all 5980
all 5981
= 113 1166
imp 5983 89
all 5984
imp 5985 89
imp 1031 5986
imp 5982 5987
all 5988
all 5989
all 5990
= 7 2656
imp 5992 89
all 5993
imp 5994 89
imp 325 5995
imp 916 5996
all 5997
all 5998
imp 1053 5026
imp 5999 6000
imp 5991 6001
all 6002
all 6003
spec 1063 127 1437
spec 6004 1 6005
spec 5974 17 6006
spec 5941 5 6007
mp 5885 6008 1437
imp 1689 5909
imp 740 6010
all 6011
all 6012
subst 6013 112 193 1437 1437
mp 5876 6009 6014
= 169 127
imp 6016 89
all 6017
imp 6018 89
imp 528 37
imp 970 6020
imp 6019 6021
imp 1341 6022
all 6023
all 6024
all 6025
subst 6026 112 193 1437 1437
mp 5868 6015 6027
subst 5856 193 112 5857 6028
mp 5852 1437 6029
intro 6030
gen 6031
mp 5846 5848 6032
intro 6033
dne 6034
mp 5727 1437 6035
intro 6036
= 8 563
imp 6038 89
all 6039
imp 6040 89
spec 97 283 1437
subst 6041 0 17 5830 6042
mp 5727 1437 6043
intro 6044
mp 5750 6037 6045
intro 6046
dne 6047
intro 6048
intro 6049
gen 6050
gen 6051
gen 6052
intro 6053
gen 6054
mp 5734 5843 6055
mp 1078 5720 6056
intro 6057
* 561 17
s 6059
= 7 6060
imp 6061 89
all 6062
imp 6063 89
* 1 6060
+ 6065 5
= 112 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6064 6071
imp 6072 89
imp 6073 89
all 6074
spec 333 17 5770
= 5 364
imp 2675 6077
imp 2675 89
imp 6079 104
imp 6080 89
imp 6078 6081
imp 6082 89
imp 6083 89
imp 772 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 325 6089
imp 1642 6090
all 6091
all 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
= 1 798
imp 6099 809
imp 6099 89
imp 6101 104
imp 6102 89
imp 6100 6103
imp 6104 89
imp 6105 89
imp 3895 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 325 6111
imp 511 6112
all 6113
all 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
= 1 1166
imp 6122 809
imp 6122 89
imp 6124 104
imp 6125 89
imp 6123 6126
imp 6127 89
imp 6128 89
imp 807 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 325 6134
imp 511 6135
all 6136
all 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
all 6144
imp 1751 816
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 325 6150
imp 511 6151
all 6152
all 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
all 6160
all 6161
= 1173 800
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 797 6167
imp 6168 89
imp 6169 816
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 325 6174
imp 511 6175
all 6176
all 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
all 6184
all 6185
all 6186
spec 857 17 1437
spec 6187 5 6188
spec 6162 127 6189
spec 6145 1 6190
spec 6121 112 6191
= 1305 925
imp 6193 89
all 6194
imp 6195 89
= 2043 2410
imp 6197 89
all 6198
imp 6199 89
imp 1642 1021
all 6201
all 6202
imp 4410 1026
imp 4549 6204
all 6205
all 6206
all 6207
imp 6208 89
imp 6203 6209
imp 6210 89
+ 512 1
= 6212 519
imp 6213 89
all 6214
imp 6215 89
= 2494 5
imp 6217 89
all 6218
imp 6219 89
= 2411 6
imp 6221 89
all 6222
imp 6223 89
imp 6220 6224
spec 175 364 1437
spec 6225 512 6226
imp 1587 4470
imp 4410 6228
all 6229
all 6230
= 665 798
imp 6232 89
all 6233
imp 6234 89
imp 4570 1615
imp 6235 6236
all 6237
all 6238
all 6239
= 2494 690
imp 6241 89
all 6242
imp 6243 89
imp 6240 6244
imp 6231 6245
imp 4570 5886
all 6247
all 6248
imp 4584 1026
imp 5340 6250
all 6251
all 6252
all 6253
= 2561 723
imp 6255 89
all 6256
imp 6257 89
imp 6254 6258
imp 6249 6259
all 6260
spec 5957 364 1437
spec 6261 5 6262
spec 6246 1 6263
mp 6203 6264 1437
mp 6208 6265 1437
mp 6216 6227 6266
intro 6267
mp 6208 1437 1437
intro 6269
intro 6270
mp 6210 1437 6271
intro 6272
dne 6273
mp 6208 6268 6274
intro 6275
mp 6203 1437 1437
intro 6277
intro 6278
mp 6210 1437 6279
intro 6280
dne 6281
mp 6203 6276 6282
intro 6283
* 925 127
s 6285
= 665 6286
imp 6287 89
all 6288
imp 6289 89
* 1 6286
+ 6291 112
= 364 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6290 6297
imp 6298 89
imp 4466 997
imp 5041 6300
all 6301
all 6302
all 6303
imp 528 5962
imp 4354 6305
all 6306
all 6307
imp 699 5995
imp 4466 6309
all 6310
all 6311
imp 732 37
imp 3895 6313
imp 4502 6314
imp 5059 6315
all 6316
all 6317
all 6318
* 2410 364
s 6320
= 7 6321
imp 6322 89
all 6323
imp 6324 89
* 1 6321
+ 6326 5
= 512 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6325 6332
imp 6333 89
imp 6099 869
imp 6335 6103
imp 6336 89
imp 6337 89
imp 3895 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 747 6343
imp 4410 6344
all 6345
all 6346
imp 747 4470
imp 4410 6348
all 6349
all 6350
imp 4570 5863
imp 6235 6352
all 6353
all 6354
all 6355
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6347 6359
imp 6334 6360
imp 6319 6361
imp 6312 6362
imp 4502 921
all 6364
all 6365
= 665 3518
imp 6367 89
all 6368
imp 6369 89
= 169 3518
imp 6371 89
all 6372
imp 6373 89
imp 6374 950
imp 6370 6375
all 6376
all 6377
all 6378
* 2446 512
s 6380
= 7 6381
imp 6382 89
all 6383
imp 6384 89
* 1 6381
+ 6386 5
= 519 6387
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 6385 6392
imp 6393 89
imp 1689 983
imp 4570 6395
all 6396
all 6397
imp 1689 879
imp 4570 6399
all 6400
all 6401
imp 4584 6021
imp 5340 6403
all 6404
all 6405
all 6406
imp 6407 89
imp 6402 6408
imp 6409 89
imp 6398 6410
imp 6394 6411
imp 6379 6412
imp 6366 6413
all 6414
imp 948 920
imp 916 6416
all 6417
all 6418
imp 4610 37
imp 1751 6420
imp 933 6421
imp 929 6422
all 6423
all 6424
all 6425
imp 1751 978
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 528 6431
imp 511 6432
all 6433
all 6434
imp 6435 1005
imp 772 6436
imp 6426 6437
imp 6419 6438
all 6439
all 6440
imp 4610 920
imp 916 6442
all 6443
all 6444
imp 4633 37
imp 1182 6446
imp 933 6447
imp 929 6448
all 6449
all 6450
all 6451
= 690 521
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 518 6457
imp 6458 89
imp 1182 978
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6459 6464
imp 511 6465
all 6466
all 6467
imp 6459 879
imp 511 6469
all 6470
all 6471
= 723 765
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 763 6477
imp 6478 89
= 723 692
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 689 6484
imp 6485 89
imp 6486 37
imp 6479 6487
imp 683 6488
imp 995 6489
all 6490
all 6491
all 6492
imp 6493 89
imp 6472 6494
imp 6495 89
imp 6468 6496
imp 3895 6497
imp 6452 6498
imp 6445 6499
all 6500
all 6501
all 6502
imp 4633 920
imp 916 6504
all 6505
all 6506
imp 933 5357
imp 929 6508
all 6509
all 6510
all 6511
imp 5355 978
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 528 6517
imp 511 6518
all 6519
all 6520
imp 6521 1005
imp 807 6522
imp 6512 6523
imp 6507 6524
all 6525
all 6526
all 6527
all 6528
= 1149 725
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 722 6534
imp 6535 89
imp 6536 920
imp 916 6537
all 6538
all 6539
= 1156 800
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 797 6545
imp 6546 89
= 1156 941
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 939 6552
imp 6553 89
imp 6554 37
imp 6547 6555
imp 933 6556
imp 929 6557
all 6558
all 6559
all 6560
= 1166 963
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 961 6566
imp 6567 89
imp 6547 978
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 528 6573
imp 511 6574
all 6575
all 6576
imp 6577 1005
imp 6568 6578
imp 6561 6579
imp 6540 6580
all 6581
all 6582
all 6583
all 6584
all 6585
spec 1015 127 1437
spec 6586 112 6587
spec 6529 5 6588
spec 6503 1 6589
spec 6441 364 6590
spec 6415 512 6591
spec 6363 17 6592
mp 6308 6593 1437
mp 6304 6594 1437
mp 6299 6595 1437
mp 6093 6596 1437
mp 6211 6284 6597
mp 6200 1437 6598
intro 6599
gen 6600
mp 6095 1437 6601
intro 6602
dne 6603
mp 6196 1437 6604
intro 6605
gen 6606
mp 6098 6192 6607
intro 6608
dne 6609
mp 567 1437 6610
intro 6611
gen 6612
mp 6075 6076 6613
intro 6614
dne 6615
intro 6616
intro 6617
intro 6618
gen 6619
gen 6620
gen 6621
gen 6622
mp 1064 6058 6623
intro 6624
imp 5322 781
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 772 6630
imp 995 6631
imp 2522 6077
imp 2522 89
imp 6634 104
imp 6635 89
imp 6633 6636
imp 6637 89
imp 6638 89
imp 1182 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 732 6644
imp 1599 6645
all 6646
spec 6647 5 1437
spec 6632 1 6648
mp 511 6649 1437
mp 528 6650 1437
imp 891 89
= 8 364
imp 6653 89
all 6654
imp 6655 89
= 25 512
imp 6657 89
all 6658
imp 6659 89
imp 6077 971
imp 6077 89
imp 6662 842
imp 6663 89
imp 6661 6664
imp 6665 89
imp 6666 1068
imp 899 6667
imp 6660 6668
imp 1652 6669
imp 809 773
imp 5075 842
imp 6672 89
imp 6671 6673
imp 6674 89
imp 6675 1471
imp 6662 6676
imp 5189 6677
imp 6216 6678
all 6679
imp 4544 839
imp 4545 842
imp 6682 89
imp 6681 6683
imp 6684 89
imp 6685 1630
imp 868 6686
imp 4734 6687
imp 5610 6688
all 6689
all 6690
spec 886 127 1437
spec 6691 112 6692
spec 6680 1 6693
spec 6670 5 6694
= 1305 6
imp 6696 89
all 6697
imp 6698 89
imp 6699 4104
spec 252 112 1437
spec 6700 127 6701
* 925 723
s 6703
= 562 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 127
= 798 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
= 2043 925
imp 6718 89
all 6719
imp 6720 89
= 2411 2410
imp 6722 89
all 6723
imp 6724 89
* 2410 798
s 6726
= 7 6727
imp 6728 89
all 6729
imp 6730 89
* 1 6727
+ 6732 5
= 1166 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6731 6738
imp 6739 89
imp 6740 1044
imp 6725 6741
imp 4633 5872
imp 4354 6743
all 6744
spec 6745 364 1437
spec 6742 112 6746
spec 92 563 1437
mp 6721 6747 6748
mp 6717 6749 1437
mp 567 6702 6750
mp 1624 6695 6751
= 7 563
imp 6753 89
all 6754
imp 6755 89
spec 252 1 1437
spec 251 127 6757
= 562 2410
imp 6759 89
all 6760
imp 6761 89
imp 5322 1044
imp 6762 6763
spec 6745 17 1437
spec 6764 1 6765
= 6212 925
imp 6767 89
all 6768
imp 6769 89
imp 6220 4094
imp 1798 6771
= 1305 17
imp 6773 89
all 6774
imp 6775 89
imp 108 2040
imp 6776 6777
all 6778
spec 125 168 1437
spec 6779 364 6780
spec 6772 563 6781
mp 995 6782 1437
spec 102 364 1437
mp 6770 6783 6784
mp 929 6766 6785
mp 807 6786 1437
mp 6756 6758 6787
mp 6656 6752 6788
= 17 364
imp 4094 5611
spec 189 17 1437
spec 6791 364 6792
mp 995 6793 1437
= 562 793
imp 6795 89
all 6796
imp 6797 89
+ 799 127
= 798 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6798 6804
imp 6805 89
= 112 512
imp 6740 6807
imp 5322 6808
imp 6725 6809
imp 6762 6810
= 1305 2446
imp 6812 89
all 6813
imp 6814 89
imp 4354 5333
imp 6815 6816
all 6817
imp 4466 5357
imp 5041 6819
all 6820
all 6821
spec 6822 17 1437
spec 6818 364 6823
spec 6811 112 6824
mp 929 6825 6785
mp 6721 6826 6748
subst 5322 1 112 1437 1437
mp 6806 6827 6828
mp 6717 6829 1437
mp 6790 6794 6830
intro 6831
mp 6652 6789 6832
mp 977 6833 1437
intro 6834
mp 977 1437 1437
intro 6836
intro 6837
mp 979 1437 6838
intro 6839
dne 6840
mp 977 6835 6841
intro 6842
mp 807 1437 1437
intro 6844
intro 6845
mp 979 1437 6846
intro 6847
dne 6848
mp 807 6843 6849
intro 6850
mp 980 6851 1437
mp 511 1437 6852
intro 6853
gen 6854
mp 982 6651 6855
intro 6856
dne 6857
intro 6858
intro 6859
gen 6860
gen 6861
mp 991 1437 6862
= 7 3942
imp 6864 89
all 6865
imp 6866 89
+ 3947 5
= 723 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6867 6873
imp 6874 89
imp 2370 6639
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6875 6880
imp 1798 6881
imp 5355 816
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 948 6887
imp 1642 6888
all 6889
spec 6890 17 1437
spec 6882 1 6891
mp 995 6892 1437
mp 772 6893 1437
* 561 1166
s 6895
= 7 6896
imp 6897 89
all 6898
imp 6899 89
* 1 6896
+ 6901 5
= 1173 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6900 6907
imp 6908 89
imp 2522 6790
imp 6634 2223
imp 6911 89
imp 6910 6912
imp 6913 89
imp 6914 89
imp 6909 6915
imp 6916 89
imp 6917 89
all 6918
= 562 690
imp 6920 89
all 6921
imp 6922 89
* 561 723
s 6924
= 7 6925
imp 6926 89
all 6927
imp 6928 89
* 1 6925
+ 6930 5
= 798 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6929 6936
imp 6937 89
* 563 1173
s 6939
= 7 6940
imp 6941 89
all 6942
imp 6943 89
* 1 6940
+ 6945 5
= 1149 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 6944 6951
imp 6952 89
imp 6953 816
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6938 6958
imp 6923 6959
= 1 690
imp 6961 4544
imp 6961 89
imp 6963 104
imp 6964 89
imp 6962 6965
imp 6966 89
imp 6967 89
imp 2150 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 4610 6973
imp 4410 6974
all 6975
spec 6976 17 1437
spec 6960 5 6977
mp 1595 6978 1437
mp 3883 6979 1437
= 562 2446
imp 6981 89
all 6982
imp 6983 89
= 2043 2482
imp 6985 89
all 6986
imp 6987 89
= 1305 2482
imp 6989 89
all 6990
imp 6991 89
* 925 1173
s 6993
= 7 6994
imp 6995 89
all 6996
imp 6997 89
* 1 6994
+ 6999 5
= 1149 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6998 7005
imp 7006 89
= 364 127
imp 6953 7008
imp 7007 7009
imp 6992 7010
imp 6988 7011
= 2411 2656
imp 7013 89
all 7014
imp 7015 89
= 7 3193
imp 7017 89
all 7018
imp 7019 89
+ 3198 5
= 1156 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7020 7026
imp 7027 89
= 512 5
imp 4681 7029
imp 7028 7030
imp 4502 7031
imp 7016 7032
all 7033
imp 5126 37
imp 3162 7035
imp 6374 7036
imp 6370 7037
all 7038
all 7039
spec 7040 127 1437
spec 7034 112 7041
spec 7012 1 7042
= 1305 690
imp 7044 89
all 7045
imp 7046 89
= 2043 723
imp 7048 89
all 7049
imp 7050 89
imp 2580 2051
imp 7051 7052
= 2411 17
imp 7054 89
all 7055
imp 7056 89
= 2411 5
imp 7058 89
all 7059
imp 7060 89
imp 108 7061
imp 7057 7062
all 7063
spec 125 561 1437
spec 7064 519 7065
spec 7053 2410 7066
mp 7047 7067 1437
spec 102 519 1437
mp 2565 7068 7069
mp 6815 7043 7070
= 1305 723
imp 7072 89
all 7073
imp 7074 89
imp 2580 2040
imp 7075 7076
spec 2054 519 2055
spec 7077 2410 7078
mp 6923 7079 1437
mp 2565 7080 7069
mp 6984 7071 7081
imp 809 6790
imp 5075 37
imp 7084 89
imp 7083 7085
imp 7086 89
= 17 512
imp 7088 89
imp 5302 2522
imp 5303 839
imp 7091 89
imp 7090 7092
imp 7093 89
imp 4544 2522
imp 7095 6683
imp 7096 89
imp 7097 37
imp 7094 7098
imp 5075 7099
imp 7089 7100
= 112 519
imp 7102 89
= 112 690
imp 7104 808
imp 7104 89
imp 7106 891
imp 7107 89
imp 7105 7108
imp 7109 89
= 5 690
imp 7111 808
imp 7111 89
imp 7113 842
imp 7114 89
imp 7112 7115
imp 7116 89
= 112 5
imp 7117 7118
imp 7110 7119
imp 4545 7120
imp 7103 7121
all 7122
= 17 690
imp 7124 89
= 17 723
imp 7126 6961
imp 7126 89
imp 7128 839
imp 7129 89
imp 7127 7130
imp 7131 89
= 5 723
imp 7133 6961
imp 7133 89
imp 7135 842
imp 7136 89
imp 7134 7137
imp 7138 89
imp 7139 37
imp 7132 7140
imp 7113 7141
imp 7125 7142
all 7143
all 7144
= 17 798
imp 7146 891
imp 7146 89
imp 7148 839
imp 7149 89
imp 7147 7150
imp 7151 89
= 5 798
imp 7153 891
imp 7153 89
imp 7155 842
imp 7156 89
imp 7154 7157
imp 7158 89
imp 7159 37
imp 7152 7160
imp 871 7161
imp 889 7162
all 7163
all 7164
all 7165
spec 911 512 1437
spec 7166 364 7167
spec 7145 5 7168
spec 7123 1 7169
spec 7101 17 7170
= 127 519
imp 2769 89
imp 2051 7173
spec 189 127 1437
spec 7174 519 7175
mp 7047 7176 1437
* 2446 1166
s 7178
= 2043 7179
imp 7180 89
all 7181
imp 7182 89
* 1 7179
+ 7184 512
= 1173 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7183 7190
imp 7191 89
= 2043 2357
imp 7193 89
all 7194
imp 7195 89
+ 2362 512
= 1173 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7196 7202
imp 7203 89
= 2447 2446
imp 7205 89
all 7206
imp 7207 89
= 2483 2482
imp 7209 89
all 7210
imp 7211 89
* 2482 1173
s 7213
= 7 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 5
= 1149 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
= 364 690
imp 7227 7228
imp 7007 7229
imp 7212 7230
imp 6988 7231
spec 7034 519 7041
spec 7232 364 7233
mp 6815 7234 7070
spec 92 2410 1437
mp 7208 7235 7236
subst 7007 5 364 1437 1437
mp 7204 7237 7238
mp 7192 7239 1437
mp 7172 7177 7240
intro 7241
mp 6662 7171 7242
imp 3377 89
imp 2040 7244
spec 189 112 1437
spec 7245 519 7246
mp 6923 7247 1437
= 2043 6896
imp 7249 89
all 7250
imp 7251 89
+ 6901 512
= 1173 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7252 7258
imp 7259 89
= 127 690
imp 7227 7261
imp 6953 7262
imp 7212 7263
imp 6992 7264
= 2043 2656
imp 7266 89
all 7267
imp 7268 89
* 925 1149
s 7270
= 7 7271
imp 7272 89
all 7273
imp 7274 89
* 1 7271
+ 7276 5
= 1156 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7275 7282
imp 7283 89
= 364 5
imp 4681 7285
imp 7284 7286
imp 4502 7287
imp 7269 7288
all 7289
spec 7040 112 1437
spec 7290 519 7291
spec 7265 364 7292
mp 6984 7293 7081
mp 7208 7294 7236
subst 6953 1 364 1437 1437
mp 7260 7295 7296
mp 7192 7297 1437
mp 7102 7248 7298
intro 7299
mp 776 7243 7300
mp 7087 7301 1437
mp 6914 7302 1437
subst 7007 5 1 7303 1437
mp 2370 7082 7304
mp 6909 7305 1437
intro 7306
mp 6914 1437 1437
intro 7308
intro 7309
mp 6916 1437 7310
intro 7311
dne 7312
mp 6914 7307 7313
intro 7314
mp 6909 1437 1437
intro 7316
intro 7317
mp 6916 1437 7318
intro 7319
dne 7320
mp 6909 7315 7321
intro 7322
mp 6917 7323 1437
mp 838 1437 7324
intro 7325
gen 7326
mp 6919 6980 7327
intro 7328
dne 7329
intro 7330
mp 780 1437 1437
intro 7332
intro 7333
mp 6626 1437 7334
intro 7335
dne 7336
mp 780 7331 7337
intro 7338
mp 5322 1437 1437
intro 7340
intro 7341
mp 6626 1437 7342
intro 7343
dne 7344
mp 5322 7339 7345
intro 7346
mp 6627 7347 1437
mp 2515 1437 7348
intro 7349
gen 7350
mp 6629 6894 7351
intro 7352
dne 7353
intro 7354
intro 7355
intro 7356
intro 7357
gen 7358
gen 7359
gen 7360
mp 1002 6863 7361
intro 7362
intro 7363
intro 7364
intro 7365
intro 7366
gen 7367
gen 7368
gen 7369
gen 7370
gen 7371
gen 7372
gen 7373
mp 1016 6625 7374
intro 7375
mp 900 1437 1437
intro 7377
intro 7378
mp 902 1437 7379
intro 7380
dne 7381
mp 899 7382 1437
mp 894 1437 1437
intro 7384
intro 7385
mp 896 1437 7386
intro 7387
dne 7388
mp 893 7389 1437
subst 842 1 17 7390 3774
subst 1722 1 5 7383 7391
mp 37 1437 7392
intro 7393
mp 898 1437 1437
intro 7395
intro 7396
mp 902 1437 7397
intro 7398
dne 7399
mp 774 7400 1437
subst 1722 1 112 7401 7391
mp 888 1437 7402
intro 7403
dne 7404
mp 37 1437 7405
intro 7406
mp 899 7394 7407
intro 7408
dne 7409
mp 37 1437 7410
intro 7411
mp 892 1437 1437
intro 7413
intro 7414
mp 896 1437 7415
intro 7416
dne 7417
mp 890 7418 1437
subst 842 1 5 7383 3774
subst 2223 1 112 7419 7420
mp 869 1437 7421
intro 7422
dne 7423
mp 37 1437 7424
intro 7425
subst 839 5 127 1437 2023
subst 1722 127 5 7427 1437
mp 37 1437 7428
intro 7429
mp 899 7426 7430
intro 7431
dne 7432
mp 37 1437 7433
intro 7434
mp 893 7412 7435
intro 7436
dne 7437
intro 7438
intro 7439
intro 7440
intro 7441
gen 7442
gen 7443
gen 7444
gen 7445
gen 7446
mp 912 7376 7447
intro 7448
mp 872 1437 1437
intro 7450
intro 7451
mp 874 1437 7452
intro 7453
dne 7454
mp 871 7455 1437
subst 842 1 5 7456 3774
spec 4737 112 4738
mp 866 7458 1437
mp 871 7459 1437
subst 1444 5 1 7457 7460
mp 879 1437 7461
intro 7462
mp 870 1437 1437
intro 7464
intro 7465
mp 874 1437 7466
intro 7467
dne 7468
mp 869 7469 1437
subst 842 1 17 7470 3774
spec 5613 112 5614
mp 862 7472 1437
subst 891 17 112 1437 5829
subst 2223 112 17 7474 1437
mp 867 1437 7475
intro 7476
mp 889 7473 7477
subst 1444 17 1 7471 7478
mp 879 1437 7479
intro 7480
mp 871 7463 7481
intro 7482
dne 7483
intro 7484
intro 7485
intro 7486
intro 7487
gen 7488
gen 7489
gen 7490
gen 7491
mp 887 7449 7492
intro 7493
imp 3895 6639
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 379 7502
all 7503
imp 1751 6968
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 325 7509
imp 511 7510
all 7511
all 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7504 7519
imp 808 774
imp 7521 813
imp 7522 89
imp 7523 89
imp 807 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 379 7532
all 7533
imp 2675 809
imp 7535 6081
imp 7536 89
imp 7537 89
imp 1182 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 325 7543
imp 511 7544
all 7545
all 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7534 7553
all 7554
imp 1751 781
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 379 7563
all 7564
imp 325 6887
imp 511 7566
all 7567
all 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7565 7575
all 7576
all 7577
= 1173 765
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 763 7583
imp 7584 89
imp 7585 781
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 379 7593
all 7594
imp 6547 816
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 325 7600
imp 511 7601
all 7602
all 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7595 7610
all 7611
all 7612
all 7613
spec 836 127 1437
spec 7614 112 7615
spec 7578 17 7616
spec 7555 5 7617
spec 7520 1 7618
imp 699 89
all 7620
imp 7621 89
= 723 318
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 307 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
all 7632
spec 335 364 1437
spec 7633 127 7634
spec 7622 1 7635
imp 6875 6639
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 6666 89
all 7645
imp 7088 773
imp 7089 842
imp 7648 89
imp 7647 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7102 839
imp 7103 842
imp 7656 89
imp 7655 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
all 7662
spec 852 1 1437
spec 851 127 7664
spec 7663 112 7665
spec 7654 1 7666
= 7 3991
imp 7668 89
all 7669
imp 7670 89
+ 3996 5
= 798 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7671 7677
imp 7678 89
imp 7679 816
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
spec 7685 1 1437
imp 1299 7645
imp 7689 89
spec 7639 5 1437
mp 1299 1437 1437
mp 6666 7692 1437
intro 7693
mp 7690 7691 7694
intro 7695
mp 7641 7688 7696
intro 7697
mp 7687 1437 7698
intro 7699
gen 7700
mp 7646 7667 7701
intro 7702
dne 7703
mp 7644 1437 7704
intro 7705
gen 7706
mp 3753 7636 7707
intro 7708
dne 7709
intro 7710
gen 7711
mp 791 7619 7712
gen 7713
gen 7714
gen 7715
gen 7716
gen 7717
mp 858 7494 7718
intro 7719
imp 2515 89
imp 2515 842
= 1 1
imp 7721 7723
imp 7724 89
imp 7722 7725
imp 7726 89
spec 847 1 1437
mp 2515 1437 1437
intro 7729
dne 7730
intro 7731
mp 7722 1437 7732
intro 3774
mp 7724 7733 7734
intro 7735
mp 7727 7728 7736
intro 7737
mp 849 1437 7738
intro 7739
= 5 5
imp 2515 7741
imp 7721 104
imp 7743 89
imp 7742 7744
imp 7745 89
spec 847 5 1437
intro 2023
mp 7742 1437 7748
mp 7743 7749 7732
intro 7750
mp 7746 7747 7751
intro 7752
mp 849 1437 7753
intro 7754
mp 7721 7740 7755
intro 7756
dne 7757
gen 7758
gen 7759
gen 7760
gen 7761
mp 853 7720 7762
intro 7763
imp 4147 789
all 7765
imp 916 822
all 7767
all 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7766 7775
imp 832 7776
all 7777
imp 970 978
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 4165 7786
all 7787
imp 325 7499
imp 4190 7789
all 7790
all 7791
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7788 7798
ind 832
imp 4209 786
imp 4190 7801
all 7802
all 7803
imp 7804 89
all 7805
imp 7806 89
spec 7796 0 1437
imp 4232 7783
imp 4190 7809
all 7810
all 7811
spec 7805 0 1437
mp 7812 7813 4272
intro 7814
mp 7807 7808 7815
intro 7816
intro 7817
mp 7799 7800 7818
imp 287 7502
spec 7820 1 1437
mp 4147 7821 4295
intro 7822
gen 7823
mp 791 1437 7824
imp 933 7510
all 7826
all 7827
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 2675 7111
imp 7835 6081
imp 7836 89
imp 7837 89
imp 1182 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 325 7843
imp 4312 7844
all 7845
all 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
* 563 690
s 7854
= 7 7855
imp 7856 89
all 7857
imp 7858 89
* 1 7855
+ 7860 5
= 723 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7859 7866
imp 7867 89
imp 7868 6639
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 821 89
all 7876
imp 7877 89
imp 920 7878
spec 7879 17 1437
mp 4343 7880 4349
imp 6099 7133
imp 7882 6103
imp 7883 89
imp 7884 89
imp 5355 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 325 7890
imp 4354 7891
all 7892
all 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 6122 7153
imp 7901 6126
imp 7902 89
imp 7903 89
imp 2150 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 325 7909
imp 4466 7910
all 7911
all 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
= 1 1173
= 5 1166
imp 7920 7921
imp 7920 89
imp 7923 104
imp 7924 89
imp 7922 7925
imp 7926 89
imp 7927 89
imp 3162 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 325 7933
imp 4502 7934
all 7935
all 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 1587 7909
imp 4466 7944
all 7945
all 7946
imp 7947 89
all 7948
imp 7949 89
spec 7941 5 1437
spec 7948 1 1437
* 561 1149
s 7953
= 7 7954
imp 7955 89
all 7956
imp 7957 89
* 1 7954
+ 7959 5
= 1156 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7958 7965
imp 7966 89
imp 7967 7904
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 772 7972
imp 4549 7973
imp 732 7933
imp 4570 7975
all 7976
spec 7977 5 1437
spec 7974 1 7978
mp 1642 7979 1437
mp 528 7980 4728
intro 7981
mp 1642 7982 4749
mp 7890 1437 7983
intro 7984
imp 6122 7146
imp 6124 2223
imp 7987 89
imp 7986 7988
imp 7989 89
imp 7990 89
imp 4681 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
* 2656 1149
s 7997
= 7 7998
imp 7999 89
all 8000
imp 8001 89
* 1 7998
+ 8003 5
= 1156 8004
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 8002 8009
imp 8010 89
imp 8011 7904
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
subst 8016 127 1 4863 1437
subst 7996 519 5 4756 8017
mp 7890 1437 8018
intro 8019
mp 4545 7985 8020
intro 8021
dne 8022
intro 8023
intro 8024
gen 8025
gen 8026
mp 7894 7952 8027
intro 8028
mp 7950 7951 8029
intro 8030
intro 8031
mp 4383 8032 4885
intro 8033
mp 4379 8034 4893
intro 8035
mp 4386 8036 1437
mp 7943 1437 8037
intro 8038
gen 8039
mp 4388 1437 8040
intro 8041
dne 8042
mp 7919 1437 8043
intro 8044
gen 8045
mp 4391 4462 8046
intro 8047
dne 8048
mp 7900 1437 8049
intro 8050
gen 8051
mp 7875 7881 8052
intro 8053
dne 8054
mp 7853 1437 8055
intro 8056
gen 8057
mp 827 1437 8058
intro 8059
dne 8060
mp 7834 1437 8061
intro 8062
gen 8063
mp 830 7825 8064
intro 8065
dne 8066
intro 8067
intro 8068
gen 8069
mp 7778 7819 8070
gen 8071
gen 8072
gen 8073
gen 8074
mp 837 7764 8075
intro 8076
imp 772 89
all 8078
imp 732 89
all 8080
imp 8081 89
= 798 318
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 307 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
all 8092
spec 335 512 1437
spec 8093 364 8094
spec 8082 5 8095
= 169 384
imp 8097 89
all 8098
imp 8099 89
+ 1346 17
= 512 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8100 8106
imp 8107 89
= 169 3957
imp 8109 89
all 8110
imp 8111 89
+ 3962 17
= 519 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8112 8118
imp 8119 89
imp 3970 104
imp 8120 8121
= 169 4006
imp 8123 89
all 8124
imp 8125 89
+ 4011 17
= 690 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 8126 8132
imp 8133 89
imp 4019 104
imp 8134 8135
all 8136
spec 3899 17 3920
spec 8137 1 8138
spec 8122 5 8139
imp 6875 3970
imp 3940 8141
imp 948 699
imp 683 8143
all 8144
spec 8145 17 1437
spec 8142 1 8146
mp 1341 8147 1437
mp 772 8148 1437
mp 1354 8140 8149
mp 8108 8150 1437
subst 6875 1 5 8151 1437
mp 1299 1437 8152
intro 8153
gen 8154
mp 8079 8096 8155
intro 8156
dne 8157
intro 8158
intro 8159
intro 8160
gen 8161
gen 8162
gen 8163
gen 8164
gen 8165
gen 8166
gen 8167
mp 757 8077 8168
intro 8169
imp 363 268
imp 229 8171
all 8172
+ 364 17
+ 8174 1
= 8175 5
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8173 8180
imp 8181 89
imp 8182 89
imp 229 8183
imp 8184 89
imp 8185 89
all 8186
+ 512 112
+ 8188 1
= 8189 5
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 271 8194
imp 8195 89
imp 8196 89
imp 229 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
spec 281 113 1437
spec 8202 5 8203
= 562 4937
imp 8205 89
all 8206
imp 8207 89
+ 4942 127
= 17 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8208 8214
imp 8215 89
imp 8216 4954
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 699 650
imp 683 8225
all 8226
all 8227
imp 8228 89
all 8229
imp 6656 268
imp 229 8231
all 8232
= 6212 5
imp 8234 89
all 8235
imp 8236 89
imp 732 650
imp 1599 8238
all 8239
all 8240
imp 8241 89
all 8242
imp 8243 89
imp 8237 8244
imp 8233 8245
imp 229 8246
imp 948 650
imp 511 8248
all 8249
all 8250
imp 8251 89
all 8252
imp 8253 89
imp 6220 8254
imp 271 8255
imp 229 8256
all 8257
imp 5391 650
imp 511 8259
all 8260
all 8261
imp 8262 89
all 8263
imp 8264 89
imp 2569 8265
imp 271 8266
imp 229 8267
all 8268
all 8269
spec 663 127 1437
spec 8270 112 8271
spec 8258 17 8272
spec 8247 1 8273
mp 229 8274 1437
mp 8173 8275 1437
= 1648 8174
imp 8277 89
all 8278
imp 8279 89
= 6212 8188
imp 8281 89
all 8282
imp 8283 89
imp 8193 8237
imp 8284 8285
= 2494 17
imp 8287 89
all 8288
imp 8289 89
imp 108 6220
imp 8290 8291
all 8292
+ 127 5
spec 125 127 1437
spec 8293 8294 8295
spec 8286 1 8296
= 8294 8294
spec 8278 5 1437
refl 8294
law 8300
mp 8298 8299 8301
intro 8302
mp 8280 8297 8303
mp 8179 8304 1437
mp 4104 8276 8305
= 1305 4366
imp 8307 89
all 8308
imp 8309 89
+ 4371 364
= 17 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 8310 8316
imp 8317 89
imp 8318 4966
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
* 563 112
s 8327
= 562 8328
imp 8329 89
all 8330
imp 8331 89
* 1 8328
+ 8333 127
= 5 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8332 8339
imp 8340 89
= 127 1682
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 1680 8346
imp 8347 89
= 112 1682
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 1680 8353
imp 8354 89
imp 8348 8355
imp 1599 8356
all 8357
all 8358
imp 8359 89
imp 8341 8360
imp 8361 89
imp 8362 89
all 8363
imp 6656 416
imp 229 8365
all 8366
= 8 512
imp 8368 89
all 8369
imp 8370 89
imp 8371 497
imp 229 8372
all 8373
= 169 6286
imp 8375 89
all 8376
imp 8377 89
+ 6291 17
= 5 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8378 8384
imp 8385 89
= 364 521
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 518 8391
imp 8392 89
imp 8393 535
imp 1642 8394
all 8395
all 8396
imp 8397 89
imp 8386 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 264 8403
imp 8374 8404
imp 493 8405
imp 264 368
imp 229 8407
all 8408
= 5 8101
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8100 8414
imp 8415 89
= 512 692
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 689 8421
imp 8422 89
= 112 692
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 689 8428
imp 8429 89
imp 8423 8430
imp 511 8431
all 8432
all 8433
imp 8434 89
imp 8416 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 363 8440
imp 8409 8441
imp 359 8442
all 8443
spec 551 1 1437
spec 550 5 8445
spec 8444 112 8446
spec 8406 17 8447
mp 225 8448 1437
mp 8367 8449 1437
= 8189 17
imp 8451 89
all 8452
imp 8453 89
= 113 8188
imp 8455 89
all 8456
imp 8457 89
+ 519 127
= 128 8459
imp 8460 89
all 8461
imp 8462 89
+ 8459 1
= 8464 5
imp 8465 89
all 8466
imp 8467 89
imp 8468 635
imp 8463 8469
spec 4107 8174 4108
spec 8470 5 8471
+ 17 364
= 8473 8174
spec 8456 364 1437
= 113 1271
spec 15 17 1437
spec 8476 364 8477
mp 8474 8475 8478
intro 8479
mp 8458 8472 8480
mp 8454 8481 1437
mp 117 8450 8482
= 2043 4393
imp 8484 89
all 8485
imp 8486 89
+ 4398 512
= 17 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
imp 4410 4975
all 8496
all 8497
imp 8498 89
imp 8495 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
spec 8505 1 1437
imp 732 8355
imp 1599 8509
all 8510
all 8511
imp 8512 89
imp 8341 8513
imp 8514 89
spec 8321 17 1437
mp 8341 1437 1437
= 364 963
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 961 8522
imp 8523 89
= 127 963
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 961 8529
imp 8530 89
imp 8524 8531
imp 1638 8532
= 364 692
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 689 8538
imp 8539 89
imp 8423 8540
imp 4410 8541
all 8542
spec 8543 5 1437
spec 8533 1 8544
mp 1599 8545 1437
imp 807 8524
imp 1638 8547
imp 4610 8423
imp 4410 8549
all 8550
spec 8551 5 1437
spec 8548 1 8552
mp 1599 8553 1437
mp 732 8554 1437
mp 8348 8546 8555
intro 8556
intro 8557
gen 8558
gen 8559
mp 8512 8517 8560
intro 8561
mp 8515 8516 8562
intro 8563
mp 8323 8508 8564
intro 8565
intro 8566
mp 8359 1437 1437
intro 8568
intro 8569
mp 8361 1437 8570
intro 8571
dne 8572
mp 8359 8567 8573
intro 8574
intro 8517
intro 8576
mp 8361 1437 8577
intro 8578
dne 8579
mp 8341 8575 8580
intro 8581
mp 8362 8582 1437
mp 8507 1437 8583
intro 8584
gen 8585
mp 8364 8483 8586
intro 8587
dne 8588
mp 8326 1437 8589
intro 8590
gen 8591
mp 8230 8306 8592
intro 8593
dne 8594
intro 8595
mp 8179 1437 1437
intro 8597
intro 8598
mp 8181 1437 8599
intro 8600
dne 8601
mp 8179 8596 8602
intro 8603
mp 8173 1437 1437
intro 8605
intro 8606
mp 8181 1437 8607
intro 8608
dne 8609
mp 8173 8604 8610
intro 8611
mp 8182 1437 1437
intro 8613
intro 8614
mp 8184 1437 8615
intro 8616
dne 8617
mp 8182 8612 8618
intro 8619
mp 229 1437 1437
intro 8621
intro 8622
mp 8184 1437 8623
intro 8624
dne 8625
mp 229 8620 8626
intro 8627
mp 8185 8628 1437
mp 8224 1437 8629
intro 8630
gen 8631
mp 8187 8204 8632
intro 8633
dne 8634
gen 8635
gen 8636
gen 8637
gen 8638
mp 716 8170 8639
intro 8640
imp 699 8355
imp 6019 8642
all 8643
all 8644
imp 8645 89
all 8646
imp 8647 89
imp 264 8648
all 8649
= 25 17
imp 8651 89
all 8652
imp 8653 89
spec 8649 5 1437
spec 92 5 1437
mp 8654 8655 8656
intro 8657
imp 5861 8642
all 8659
all 8660
imp 8661 89
all 8662
imp 8663 89
imp 423 8664
imp 8649 8665
all 8666
imp 4190 651
all 8668
all 8669
imp 8670 89
all 8671
imp 8672 89
imp 3616 8673
ind 8649
imp 1689 4209
imp 4190 8676
all 8677
all 8678
spec 8671 0 1437
mp 8679 8680 4272
intro 8681
intro 8682
mp 8674 8675 8683
mp 264 1437 1437
imp 732 535
imp 916 8686
all 8687
all 8688
imp 8689 89
all 8690
imp 8691 89
imp 970 89
all 8693
spec 7622 5 7635
imp 948 8430
imp 933 8696
all 8697
all 8698
imp 8699 89
all 8700
imp 8701 89
= 169 1800
imp 8703 89
all 8704
imp 8705 89
+ 1805 17
= 5 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 8706 8712
imp 8713 89
imp 8540 8430
imp 683 8715
all 8716
all 8717
imp 8718 89
imp 8714 8719
imp 8720 89
imp 8721 89
all 8722
= 59 512
imp 8724 89
all 8725
imp 8726 89
imp 6656 8727
imp 229 8728
all 8729
* 563 512
s 8731
= 169 8732
imp 8733 89
all 8734
imp 8735 89
* 1 8732
+ 8737 17
= 5 8738
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 8736 8743
imp 8744 89
= 512 725
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 722 8750
imp 8751 89
= 112 725
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 722 8757
imp 8758 89
imp 8752 8759
imp 1599 8760
all 8761
all 8762
imp 8763 89
imp 8745 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 6656 8769
imp 8730 8770
imp 5784 8771
= 216 512
imp 8773 89
all 8774
imp 8775 89
= 59 519
imp 8777 89
all 8778
imp 8779 89
imp 264 8780
imp 229 8781
all 8782
= 5 1292
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 1291 8788
imp 8789 89
= 519 941
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 939 8795
imp 8796 89
= 112 941
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 939 8802
imp 8803 89
imp 8797 8804
imp 511 8805
all 8806
all 8807
imp 8808 89
imp 8790 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8371 8814
imp 8783 8815
imp 8776 8816
all 8817
imp 6459 535
imp 511 8819
all 8820
all 8821
imp 8822 89
imp 507 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 264 8828
imp 500 8829
imp 493 8830
all 8831
all 8832
spec 551 5 1437
spec 8833 112 8834
spec 8818 17 8835
spec 8772 1 8836
mp 359 8837 1437
= 8 519
imp 8839 89
all 8840
imp 8841 89
imp 8842 8727
imp 229 8843
spec 8844 1 1437
mp 229 8845 1437
= 128 512
imp 8847 89
all 8848
imp 8849 89
= 25 364
imp 8851 89
all 8852
imp 8853 89
imp 4104 108
imp 8854 8855
spec 125 1 1437
spec 124 112 8857
spec 8856 364 8858
mp 363 8859 1437
mp 8850 8860 1437
mp 8371 8846 8861
intro 8862
intro 8863
gen 8864
mp 371 8838 8865
= 2494 127
imp 8867 89
all 8868
imp 8869 89
imp 2569 108
imp 4734 8871
spec 124 512 8857
spec 8872 112 8873
* 561 519
s 8875
= 7 8876
imp 8877 89
all 8878
imp 8879 89
* 1 8876
+ 8881 5
= 690 8882
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
imp 8880 8887
imp 8888 89
= 8 690
imp 8890 89
all 8891
imp 8892 89
imp 8889 8893
= 8 723
imp 8895 89
all 8896
imp 8897 89
imp 732 8898
all 8899
= 8 798
imp 8901 89
all 8902
imp 8903 89
imp 8089 8904
all 8905
all 8906
spec 556 512 1437
spec 8907 364 8908
spec 8900 17 8909
spec 8894 1 8910
mp 970 8911 1437
mp 8842 8874 8912
mp 8870 8913 1437
mp 363 8866 8914
imp 4610 8759
imp 4312 8916
all 8917
all 8918
imp 8919 89
all 8920
imp 8921 89
spec 8920 1 1437
= 512 3888
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 3887 8928
imp 8929 89
= 127 3888
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 3887 8935
imp 8936 89
imp 8930 8937
imp 1595 8938
= 364 941
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 939 8944
imp 8945 89
imp 8797 8946
imp 1642 8947
all 8948
spec 8949 5 1437
spec 8939 1 8950
mp 683 8951 1437
imp 1751 8930
imp 1595 8953
imp 4633 8797
imp 1642 8955
all 8956
spec 8957 5 1437
spec 8954 1 8958
mp 683 8959 1437
mp 948 8960 1437
mp 8540 8952 8961
intro 8962
spec 4737 364 4738
spec 4744 364 4745
mp 933 8965 1437
mp 6660 8964 8966
mp 6662 8967 1437
mp 683 8963 8968
mp 8430 1437 8969
intro 8970
= 127 1479
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 1477 8976
imp 8977 89
subst 839 5 364 1437 2023
= 7 6704
imp 8980 89
all 8981
imp 8982 89
+ 6709 5
= 798 8984
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 8983 8989
imp 8990 89
* 2410 690
s 8992
= 7 8993
imp 8994 89
all 8995
imp 8996 89
* 1 8993
+ 8998 5
= 127 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8997 9004
imp 9005 89
= 1305 6727
imp 9007 89
all 9008
imp 9009 89
+ 6732 364
= 1166 9011
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 9010 9016
imp 9017 89
imp 6740 3377
imp 9018 9019
= 169 7179
imp 9021 89
all 9022
imp 9023 89
+ 7184 17
= 1173 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 9024 9030
imp 9031 89
= 7 7179
imp 9033 89
all 9034
imp 9035 89
+ 7184 5
= 1173 9037
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 9036 9042
imp 9043 89
imp 9044 104
imp 9032 9045
all 9046
= 169 5342
imp 9048 89
all 9049
imp 9050 89
+ 5347 17
= 1149 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9051 9057
imp 9058 89
imp 5355 104
imp 9059 9060
all 9061
all 9062
= 1156 462
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 460 9068
imp 9069 89
= 1156 617
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 616 9075
imp 9076 89
imp 9077 104
imp 9070 9078
all 9079
all 9080
all 9081
spec 630 723 1437
spec 9082 690 9083
spec 9063 364 9084
spec 9047 112 9085
spec 9020 1 9086
mp 6717 9087 1437
mp 8991 9088 1437
subst 9006 112 1 9089 1437
intro 9090
subst 2522 364 5 8979 2528
subst 1845 5 364 9092 1437
mp 8991 9091 9093
subst 8978 364 5 8979 9094
mp 8430 1437 9095
intro 9096
mp 6662 8971 9097
intro 9098
dne 9099
intro 9100
intro 9101
gen 9102
gen 9103
mp 8699 8923 9104
intro 9105
intro 9106
mp 8718 1437 1437
intro 9108
intro 9109
mp 8720 1437 9110
intro 9111
dne 9112
mp 8718 9107 9113
intro 9114
mp 8714 1437 1437
intro 9116
intro 9117
mp 8720 1437 9118
intro 9119
dne 9120
mp 8714 9115 9121
intro 9122
mp 8721 9123 1437
mp 8922 1437 9124
intro 9125
gen 9126
mp 8723 8915 9127
intro 9128
dne 9129
mp 8702 1437 9130
intro 9131
gen 9132
mp 8694 8695 9133
intro 9134
dne 9135
mp 8692 1437 9136
intro 9137
gen 9138
mp 8647 8685 9139
intro 9140
dne 9141
intro 9142
imp 186 108
imp 4284 9144
spec 124 193 8857
spec 9145 17 9146
spec 102 1 1437
mp 102 9147 9148
mp 423 9149 1437
mp 264 9143 9150
intro 9151
intro 9152
gen 9153
mp 8667 8684 9154
mp 8650 8658 9155
intro 9156
intro 9157
intro 9158
gen 9159
gen 9160
gen 9161
gen 9162
mp 664 8641 9163
intro 9164
+ 470 5
= 9166 364
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
imp 616 9171
imp 9172 89
+ 470 17
= 9174 364
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 460 9179
imp 9180 89
= 665 1800
imp 9182 89
all 9183
imp 9184 89
* 1800 1
+ 9186 112
= 9187 512
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 9185 9192
imp 9193 89
+ 9186 5
= 9195 512
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 1804 9200
imp 9201 89
imp 9202 2223
imp 9194 9203
* 8732 1
+ 9205 17
= 9206 519
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 8736 9211
imp 9212 89
= 7 8732
imp 9214 89
all 9215
imp 9216 89
+ 9205 5
= 9218 519
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9217 9223
imp 9224 89
imp 9225 104
imp 9213 9226
all 9227
= 587 690
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 586 9233
imp 9234 89
= 289 690
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 287 9240
imp 9241 89
imp 9242 104
imp 9235 9243
all 9244
all 9245
spec 606 127 1437
spec 9246 302 9247
spec 9228 5 9248
spec 9204 1 9249
imp 1813 9202
* 514 1
+ 9252 5
= 9253 519
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
imp 518 9258
imp 9259 89
imp 528 9260
all 9261
= 309 690
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 307 9267
imp 9268 89
imp 3761 9269
all 9270
all 9271
spec 611 127 1437
spec 9272 112 9273
spec 9262 17 9274
spec 9251 5 9275
mp 469 9276 1437
mp 9181 9250 9277
spec 9251 1 9275
mp 624 9279 1437
mp 9173 9278 9280
intro 9281
intro 9282
gen 9283
gen 9284
gen 9285
gen 9286
gen 9287
mp 631 9165 9288
intro 9289
mp 307 1437 1437
intro 9291
intro 9292
mp 324 1437 9293
intro 9294
dne 9295
mp 307 1437 9296
mp 322 1437 1437
intro 9298
intro 9299
mp 324 1437 9300
intro 9301
dne 9302
spec 9176 1 1437
* 428 5
+ 9305 17
= 9306 1
subst 773 127 318 1437 2524
= 9306 42
= 470 461
spec 66 303 1437
spec 9310 1 9311
refl 309
law 9313
subst 9309 308 317 9312 9314
subst 9307 318 127 9308 9315
mp 310 9304 9316
intro 9317
mp 9178 1437 9318
intro 9319
gen 9320
mp 321 9303 9321
intro 9322
dne 9323
mp 313 9297 9324
intro 9325
intro 9326
gen 9327
gen 9328
gen 9329
gen 9330
mp 612 9290 9331
intro 9332
imp 573 89
all 9334
+ 568 17
= 569 9336
= 2530 1271
imp 9338 838
+ 1 364
= 9340 13
imp 9341 7285
all 9342
spec 46 112 1437
spec 9343 17 9344
spec 9339 568 9345
* 563 17
+ 9347 127
= 9348 1
* 563 1
+ 9350 112
+ 9347 112
= 9351 9352
imp 264 2223
imp 121 9354
spec 214 5 1437
spec 9355 1 9356
= 562 925
imp 9358 89
all 9359
imp 9360 89
+ 4936 112
= 9362 512
+ 9350 127
= 9364 512
imp 9365 204
imp 9363 9366
imp 9361 9367
= 1305 2410
imp 9369 89
all 9370
imp 9371 89
+ 4365 127
= 9373 519
* 925 1
+ 9375 364
= 9376 519
imp 9377 204
imp 9374 9378
imp 9372 9379
all 9380
= 2043 2446
imp 9382 89
all 9383
imp 9384 89
+ 4392 364
= 9386 690
* 2410 1
+ 9388 17
= 9389 690
imp 9390 204
imp 9387 9391
imp 9385 9392
all 9393
all 9394
= 562 2482
imp 9396 89
all 9397
imp 9398 89
* 2446 5
+ 9400 112
= 9401 723
* 2446 1
+ 9403 17
= 9404 723
imp 9405 204
imp 9402 9406
imp 9399 9407
all 9408
all 9409
all 9410
= 569 798
= 572 798
imp 9413 204
imp 9412 9414
imp 567 9415
all 9416
all 9417
all 9418
all 9419
spec 581 364 1437
spec 9420 127 9421
spec 9411 17 9422
spec 9395 112 9423
spec 9381 1 9424
spec 9368 5 9425
mp 5917 9426 1437
mp 573 9427 1437
mp 570 9428 1437
mp 108 9357 9429
= 9348 512
= 9351 512
imp 9432 264
imp 9431 9433
imp 6196 9434
+ 4365 364
= 9436 519
+ 9375 127
= 9438 519
imp 9439 204
imp 9437 9440
imp 6200 9441
all 9442
= 2411 2446
imp 9444 89
all 9445
imp 9446 89
+ 4392 512
= 9448 690
imp 9449 9391
imp 9447 9450
all 9451
all 9452
spec 9411 112 9422
spec 9453 17 9454
spec 9443 5 9455
spec 9435 1 9456
mp 567 9457 1437
mp 570 9458 1437
mp 573 9459 1437
mp 204 9430 9460
subst 839 5 1 9461 2023
subst 842 1 5 9462 3774
refl 9336
law 9464
subst 9353 5 1 9463 9465
= 1 9362
refl 572
law 9468
subst 9467 572 364 1437 9469
subst 3103 572 9336 9466 9470
subst 9349 364 9336 9471 1437
mp 9337 9346 9472
mp 2515 1437 9473
intro 9474
gen 9475
mp 9335 1437 9476
intro 9477
dne 9478
mp 37 1437 9479
intro 9480
gen 9481
mp 590 1437 9482
intro 9483
dne 9484
intro 9485
mp 598 1437 1437
intro 9487
intro 9488
mp 600 1437 9489
intro 9490
dne 9491
mp 598 9486 9492
intro 9493
mp 287 1437 1437
intro 9495
intro 9496
mp 600 1437 9497
intro 9498
dne 9499
mp 287 9494 9500
intro 9501
mp 601 9502 1437
intro 9503
mp 591 1437 1437
intro 9505
intro 9506
mp 593 1437 9507
intro 9508
dne 9509
mp 591 9504 9510
intro 9511
mp 586 1437 1437
intro 9513
intro 9514
mp 593 1437 9515
intro 9516
dne 9517
mp 586 9512 9518
intro 9519
mp 594 9520 1437
intro 9521
intro 9522
gen 9523
gen 9524
gen 9525
gen 9526
mp 607 9333 9527
intro 9528
s 9348
+ 9530 1
= 9531 9348
imp 9532 89
all 9533
imp 9534 89
spec 181 569 1437
+ 9362 1
= 9537 9348
imp 9538 89
all 9539
imp 9540 89
= 9531 9362
imp 9542 89
all 9543
imp 9544 89
* 925 112
+ 9546 364
s 9547
+ 9548 1
* 925 17
+ 9550 127
= 9549 9551
imp 9552 89
all 9553
imp 9554 89
+ 9551 1
= 9556 5
imp 9557 89
all 9558
imp 9559 89
= 9549 5
imp 9561 89
all 9562
imp 9563 89
imp 9560 9564
imp 9555 9565
* 2410 127
+ 9567 512
s 9568
+ 9569 1
= 9570 17
imp 9571 89
all 9572
imp 9573 89
= 9570 5
imp 9575 89
all 9576
imp 9577 89
imp 108 9578
imp 9574 9579
all 9580
s 569
spec 125 9582 1437
spec 9581 572 9583
spec 9566 569 9584
+ 9347 563
+ 9586 1
= 9587 9362
imp 9588 89
all 9589
imp 9590 89
= 9531 9586
imp 9592 89
all 9593
imp 9594 89
+ 9546 925
= 9549 9596
imp 9597 89
all 9598
imp 9599 89
+ 9596 1
= 9601 5
imp 9602 89
all 9603
imp 9604 89
imp 9605 9564
imp 9600 9606
+ 568 561
spec 9581 9608 9583
spec 9607 572 9609
+ 9347 561
+ 9611 1
= 9612 9586
imp 9613 89
all 9614
imp 9615 89
= 9531 9611
imp 9617 89
all 9618
imp 9619 89
+ 9546 563
= 9549 9621
imp 9622 89
all 9623
imp 9624 89
+ 9621 1
= 9626 5
imp 9627 89
all 9628
imp 9629 89
imp 9630 9564
imp 9625 9631
+ 568 283
spec 9581 9633 9583
spec 9632 9608 9634
= 9582 9633
= 9530 1
imp 9637 9564
spec 110 9582 1437
spec 9638 9633 9639
= 1 9611
addS 568 112
law 9642
refl 9633
law 9644
subst 9641 9633 9582 9643 9645
mp 9636 9640 9646
mp 9620 9635 9647
+ 9347 1
= 9649 9347
imp 9650 89
all 9651
imp 9652 89
+ 9546 1
= 9654 9546
imp 9655 89
all 9656
imp 9657 89
+ 9546 5
= 9626 9659
imp 9660 89
all 9661
imp 9662 89
imp 2040 9663
imp 9658 9664
+ 9567 1
= 9666 9567
imp 9667 89
all 9668
imp 9669 89
+ 9567 17
+ 9671 1
+ 9567 5
= 9672 9673
imp 9674 89
all 9675
imp 9676 89
imp 108 9677
imp 9670 9678
all 9679
* 2446 364
+ 9681 1
= 9682 112
imp 9683 89
all 9684
imp 9685 89
+ 9681 17
+ 9687 1
= 9688 135
imp 9689 89
all 9690
imp 9691 89
imp 108 9692
imp 9686 9693
all 9694
all 9695
spec 144 568 1437
spec 9696 568 9697
spec 9680 283 9698
spec 9665 561 9699
spec 92 568 1437
mp 9653 9700 9701
mp 567 9702 1437
mp 9616 9648 9703
mp 9595 9610 9704
+ 4936 1
= 9706 9362
imp 9707 89
all 9708
imp 9709 89
= 9587 4936
imp 9711 89
all 9712
imp 9713 89
= 9601 9550
imp 9715 89
all 9716
imp 9717 89
+ 9550 1
= 9719 5
imp 9720 89
all 9721
imp 9722 89
imp 9723 9605
imp 9718 9724
+ 9567 2410
+ 9726 1
= 9727 17
imp 9728 89
all 9729
imp 9730 89
= 9727 5
imp 9732 89
all 9733
imp 9734 89
imp 108 9735
imp 9731 9736
all 9737
spec 125 9608 1437
spec 9738 571 9739
spec 9725 572 9740
* 563 168
+ 9742 1
= 9743 4936
imp 9744 89
all 9745
imp 9746 89
= 9587 9742
imp 9748 89
all 9749
imp 9750 89
* 925 283
= 9601 9752
imp 9753 89
all 9754
imp 9755 89
+ 9752 1
= 9757 5
imp 9758 89
all 9759
imp 9760 89
imp 9761 9605
imp 9756 9762
* 561 6
spec 9738 9764 9739
spec 9763 571 9765
= 9608 9764
= 9586 1
imp 9768 9605
spec 110 9608 1437
spec 9769 9764 9770
= 1 9742
mulS 561 5
law 9773
refl 9764
law 9775
subst 9772 9764 9608 9774 9776
mp 9767 9771 9777
mp 9751 9766 9778
= 1305 563
imp 9780 89
all 9781
imp 9782 89
= 9757 4365
imp 9784 89
all 9785
imp 9786 89
imp 4250 9787
imp 6721 9788
* 2410 17
+ 9790 1
= 9791 4392
imp 9792 89
all 9793
imp 9794 89
imp 108 9795
imp 6725 9796
all 9797
= 2447 112
imp 9799 89
all 9800
imp 9801 89
* 2446 17
+ 9803 1
= 9804 148
imp 9805 89
all 9806
imp 9807 89
imp 108 9808
imp 9802 9809
all 9810
all 9811
spec 157 561 1437
spec 9812 561 9813
spec 9798 6 9814
spec 9789 1 9815
spec 92 561 1437
mp 9783 9816 9817
mp 186 9818 1437
mp 9747 9779 9819
mp 9714 9741 9820
= 572 572
spec 9708 17 1437
mp 9822 9823 9469
intro 9824
mp 9710 9821 9825
mp 9591 9705 9826
mp 9545 9585 9827
= 572 569
= 9362 1
imp 9830 9560
spec 110 572 1437
spec 9831 569 9832
= 1 9348
refl 569
law 9835
subst 9834 569 364 1437 9836
subst 9830 364 569 9837 1437
mp 9829 9833 9838
mp 9541 9828 9839
mp 9535 9536 9840
intro 9841
imp 204 89
spec 559 1 1437
spec 558 5 9844
mp 9843 9845 1437
mp 186 9842 9846
intro 9847
dne 9848
intro 9849
intro 9850
intro 9851
gen 9852
gen 9853
gen 9854
gen 9855
gen 9856
gen 9857
mp 582 9529 9858
intro 9859
imp 842 89
spec 210 1 1437
spec 209 5 9862
imp 272 264
spec 206 5 1437
spec 9864 1 9865
mp 200 9866 1437
mp 204 9863 9867
imp 2223 121
spec 110 5 1437
spec 9869 1 9870
subst 842 1 5 1437 3774
mp 104 9871 9872
mp 108 1437 9873
intro 9874
mp 9861 9868 9875
intro 9876
gen 9877
gen 9878
mp 560 9860 9879
intro 9880
+ 5 317
= 9882 127
spec 8852 317 1437
* 5 428
+ 17 9885
= 9886 1
= 25 42
spec 15 5 1437
spec 9888 317 9889
subst 9887 318 127 9308 9890
mp 9883 9884 9891
intro 9892
mp 8854 1437 9893
intro 9894
gen 9895
mp 321 9303 9896
intro 9897
dne 9898
intro 9899
gen 9900
gen 9901
gen 9902
gen 9903
mp 557 9881 9904
intro 9905
* 1080 1
* 1800 17
s 9908
= 9907 9909
imp 9910 89
all 9911
imp 9912 89
imp 879 9913
all 9914
imp 9915 89
all 9916
imp 204 368
imp 229 9918
all 9919
* 1446 1
* 957 17
s 9922
= 9921 9923
imp 9924 89
all 9925
imp 9926 89
imp 423 9927
all 9928
imp 9929 89
all 9930
imp 9931 89
imp 9920 9932
imp 359 9933
spec 442 17 1437
spec 9934 5 9935
mp 493 9936 1437
mp 500 9937 1437
+ 1805 112
= 5 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9185 9944
imp 9945 89
imp 699 8430
imp 683 9947
all 9948
all 9949
imp 9950 89
imp 9946 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
s 9305
* 427 364
+ 9958 17
* 9957 9959
+ 364 9960
= 9961 462
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 460 9966
imp 9967 89
* 8732 112
s 9969
* 8731 519
+ 9971 127
* 9970 9972
+ 519 9973
= 9974 521
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 518 9979
imp 9980 89
imp 528 9981
imp 511 9982
all 9983
all 9984
imp 9985 89
imp 9968 9986
imp 9987 89
s 308
* 302 127
+ 9990 5
* 9989 9991
+ 127 9992
spec 9954 9993 1437
= 25 427
imp 9995 89
all 9996
imp 9997 89
imp 121 4743
spec 175 5 1437
spec 9999 302 10000
= 128 427
imp 10002 89
all 10003
imp 10004 89
imp 4104 121
imp 1303 10006
= 128 17
imp 10008 89
all 10009
imp 10010 89
imp 108 635
imp 10011 10012
all 10013
spec 125 5 1437
spec 10014 112 10015
spec 10007 302 10016
mp 866 10017 1437
+ 1256 1
= 10019 427
imp 10020 89
all 10021
imp 10022 89
= 128 1256
imp 10024 89
all 10025
imp 10026 89
= 1648 3674
imp 10028 89
all 10029
imp 10030 89
+ 3674 1
= 10032 5
imp 10033 89
all 10034
imp 10035 89
imp 10036 4104
imp 10031 10037
= 6212 17
imp 10039 89
all 10040
imp 10041 89
imp 108 8237
imp 10042 10043
all 10044
spec 125 112 1437
spec 10045 3617 10046
spec 10038 302 10047
= 112 3617
imp 3377 4104
spec 110 112 1437
spec 10050 3617 10051
= 1 1256
spec 56 112 1437
refl 3617
law 10055
subst 10053 3617 112 10054 10056
mp 10049 10052 10057
mp 10027 10048 10058
= 128 127
imp 10060 89
all 10061
imp 10062 89
= 216 283
imp 10064 89
all 10065
imp 10066 89
= 216 561
imp 10068 89
all 10069
imp 10070 89
= 10032 568
imp 10072 89
all 10073
imp 10074 89
imp 4104 10075
imp 10071 10076
= 216 563
imp 10078 89
all 10079
imp 10080 89
+ 1376 1
= 10082 4936
imp 10083 89
all 10084
imp 10085 89
imp 108 10086
imp 10081 10087
all 10088
= 10082 148
imp 10090 89
all 10091
imp 10092 89
imp 108 10093
imp 493 10094
all 10095
all 10096
spec 157 51 1437
spec 10097 168 10098
spec 10089 112 10099
spec 10077 112 10100
spec 220 17 1437
mp 10067 10101 10102
spec 92 112 1437
mp 10063 10103 10104
mp 10023 10059 10105
mp 10005 10018 10106
mp 9998 10001 10107
mp 460 1437 10108
* 1 9991
+ 10110 127
* 10111 303
+ 10112 5
= 9993 10113
spec 9963 10111 1437
s 470
* 10116 9959
+ 364 10117
* 1 9959
+ 10119 364
* 10120 428
+ 10121 17
= 10118 10122
s 9186
* 1799 512
+ 10125 5
* 10124 10126
+ 512 10127
* 1 10126
+ 10129 512
* 10130 1800
+ 10131 5
= 10128 10132
all 10133
s 9205
* 8731 17
+ 10136 5
* 10135 10137
+ 17 10138
* 1 10137
+ 10140 17
* 10141 8732
+ 10142 5
= 10139 10143
all 10144
all 10145
spec 455 302 1437
spec 10146 127 10147
spec 10134 5 10148
spec 10123 1 10149
mp 10114 10115 10150
intro 10151
mp 9965 10109 10152
intro 10153
mp 9968 1437 10154
= 9252 9973
imp 10156 89
all 10157
imp 10158 89
* 759 1
= 10160 5
imp 10161 89
all 10162
imp 10163 89
+ 690 5
= 10165 1292
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 1291 10170
imp 10171 89
imp 10164 10172
imp 1299 10173
+ 10125 112
* 9909 10175
= 169 3942
imp 10177 89
all 10178
imp 10179 89
+ 3947 17
= 723 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 10180 10186
imp 10187 89
* 3942 1
= 10189 5
imp 10190 89
all 10191
imp 10192 89
+ 723 5
= 10194 10181
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
imp 10180 10199
imp 10200 89
imp 10193 10201
imp 10188 10202
all 10203
* 793 1
= 10205 5
imp 10206 89
all 10207
imp 10208 89
+ 798 5
= 10210 1212
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 1211 10215
imp 10216 89
imp 10209 10217
imp 1219 10218
all 10219
all 10220
+ 1166 5
= 10222 462
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 460 10227
imp 10228 89
imp 474 10229
imp 2263 10230
all 10231
all 10232
all 10233
spec 488 512 1437
spec 10234 364 10235
spec 10221 5 10236
spec 10204 1 10237
spec 10174 10176 10238
mp 528 10239 1437
= 9252 9970
imp 10241 89
all 10242
imp 10243 89
* 925 519
s 10245
* 10246 127
s 10247
= 10160 10248
imp 10249 89
all 10250
imp 10251 89
* 10248 5
= 10160 10253
imp 10254 89
all 10255
imp 10256 89
imp 10252 10257
= 10189 17
imp 10259 89
all 10260
imp 10261 89
= 10189 69
imp 10263 89
all 10264
imp 10265 89
imp 10262 10266
all 10267
spec 249 1080 1437
spec 10268 9909 10269
spec 10258 10175 10270
* 1117 1
= 10272 10248
imp 10273 89
all 10274
imp 10275 89
imp 1068 10276
spec 10277 5 1437
mp 511 10278 1437
mp 10244 10271 10279
mp 10159 10240 10280
intro 10281
intro 10282
gen 10283
gen 10284
mp 9985 10155 10285
intro 10286
mp 9988 9994 10287
intro 10288
mp 9956 1437 10289
intro 10290
gen 10291
mp 9917 9938 10292
intro 10293
dne 10294
intro 10295
intro 10296
intro 10297
gen 10298
gen 10299
gen 10300
gen 10301
mp 552 9906 10302
intro 10303
mp 460 1437 1437
intro 10305
intro 10306
mp 468 1437 10307
intro 10308
dne 10309
mp 460 1437 10310
mp 466 1437 1437
intro 10312
intro 10313
mp 468 1437 10314
intro 10315
dne 10316
+ 512 17
= 10318 9939
imp 10319 89
all 10320
imp 10321 89
= 9186 17
imp 10323 89
all 10324
+ 519 112
+ 8737 127
= 10326 10327
imp 10328 89
all 10329
imp 10330 89
* 8 1800
+ 10332 112
= 10318 10333
spec 10329 8 1437
* 18 8732
+ 10336 127
= 1271 10337
* 5 1800
+ 10339 112
refl 512
law 10341
subst 808 512 10340 1437 10342
* 17 8732
+ 10344 127
+ 10345 1
= 10346 10337
* 8732 5
= 1 10348
refl 9186
law 10350
subst 10349 9186 17 1437 10351
subst 891 17 9186 10352 5829
+ 10345 10348
= 10354 1
* 127 364
* 1 10356
* 1 364
* 5 10356
* 5 364
+ 10360 112
+ 10359 10361
+ 5 10362
+ 10358 10363
+ 10357 10364
+ 1 10365
= 1 10337
= 10337 1
+ 10359 10360
+ 5 10369
+ 10358 10370
+ 10357 10371
+ 1 10372
+ 10373 112
* 364 512
* 5 10375
* 5 512
* 17 10375
* 17 512
+ 10378 10379
+ 17 10380
+ 10377 10381
+ 10376 10382
+ 5 10383
+ 10384 127
= 10385 1
+ 10372 112
+ 1 10387
+ 10383 127
+ 5 10389
= 10390 8
= 10389 1
+ 10371 112
+ 10357 10393
+ 10382 127
+ 10376 10395
+ 10376 1
= 10396 10397
= 10395 1
+ 10370 112
+ 10358 10400
+ 10381 127
+ 10377 10402
+ 10377 1
= 10403 10404
= 10402 1
+ 10369 112
+ 5 10407
+ 10380 127
+ 17 10409
= 10410 25
+ 10380 1
+ 10379 1
+ 10378 10413
= 10412 10414
* 512 519
* 112 10416
+ 10417 5
+ 10418 1
+ 10417 8
= 10419 10420
all 10421
spec 23 10359 1437
spec 10422 10360 10423
spec 10415 112 10424
refl 10408
law 10426
subst 10411 10407 10362 10425 10427
+ 10381 1
+ 17 10412
= 10429 10430
+ 112 8
= 159 10432
all 10433
spec 23 5 1437
spec 10434 10369 10435
spec 10431 112 10436
subst 10406 10408 10363 10428 10437
refl 10401
law 10439
subst 10405 10400 10363 10438 10440
+ 10382 1
+ 10377 10429
= 10442 10443
* 17 519
+ 10445 5
+ 10446 1
+ 10445 8
= 10447 10448
all 10449
spec 23 10358 1437
spec 10450 10370 10451
spec 10444 112 10452
subst 10399 10401 10364 10441 10453
refl 10394
law 10455
subst 10398 10393 10364 10454 10456
+ 10383 1
+ 10376 10442
= 10458 10459
* 17 10416
+ 10461 5
+ 10462 1
+ 10461 8
= 10463 10464
all 10465
spec 23 10357 1437
spec 10466 10371 10467
spec 10460 112 10468
subst 10392 10394 10365 10457 10469
refl 10388
law 10471
subst 10391 10387 10365 10470 10472
+ 10384 1
+ 5 10458
= 10474 10475
spec 22 10372 2612
spec 10476 112 10477
subst 10386 10388 10366 10473 10478
= 10337 2530
= 10336 1
+ 10356 364
+ 51 10482
* 13 10483
+ 10375 512
+ 51 10485
* 1183 10486
= 10487 1
+ 10357 10358
+ 1 10489
+ 10490 10370
+ 10376 10377
+ 5 10492
+ 10493 10381
= 10494 1
+ 10489 10370
+ 1 10496
+ 10492 10381
+ 5 10498
= 10499 8
+ 10492 1
+ 10376 10404
= 10501 10502
spec 10466 10358 10467
spec 10503 10370 10504
refl 10497
law 10506
subst 10500 10496 10372 10505 10507
+ 10493 1
+ 5 10501
= 10509 10510
spec 22 10489 2612
spec 10511 10370 10512
subst 10495 10497 10373 10508 10513
* 1 10483
* 5 10483
+ 10515 10516
* 5 10486
* 17 10486
+ 10518 10519
= 10520 1
+ 10490 10516
+ 10493 10519
= 10523 10509
= 10519 1
* 5 51
* 5 10482
+ 10526 10527
* 17 51
* 17 10485
+ 10529 10530
= 10531 1
+ 5 10527
+ 17 10530
= 10534 25
+ 10375 1
* 17 10536
+ 10378 70
= 10537 10538
* 112 8
+ 148 238
= 10540 10541
all 10542
spec 74 5 1437
spec 10543 10356 10544
spec 10539 364 10545
refl 10533
law 10547
subst 10535 10527 10369 10546 10548
+ 1 10530
= 10531 10550
spec 53 5 1437
refl 10528
law 10553
subst 10551 10526 5 10552 10554
subst 10532 10533 10370 10549 10555
* 17 216
+ 10529 70
= 10557 10558
spec 10543 51 10544
spec 10559 10482 10560
subst 10525 10528 10370 10556 10561
refl 10522
law 10563
subst 10524 10516 10370 10562 10564
+ 1 10519
= 10520 10566
= 10518 1
* 1 10482
+ 52 10569
* 5 10485
+ 10526 10571
= 10572 1
+ 1 10569
+ 5 10571
= 10575 8
* 5 10536
+ 10376 59
= 10577 10578
spec 74 1 1437
spec 73 10356 10580
spec 10579 364 10581
refl 10574
law 10583
subst 10576 10569 10489 10582 10584
+ 1 10571
= 10572 10586
spec 53 1 1437
refl 10570
law 10589
subst 10587 52 1 10588 10590
subst 10573 10574 10490 10585 10591
* 5 216
+ 10526 59
= 10593 10594
spec 73 51 10580
spec 10595 10482 10596
subst 10568 10570 10490 10592 10597
refl 10517
law 10599
subst 10567 10515 10490 10598 10600
subst 10521 10522 10491 10565 10601
* 1183 1
+ 59 70
= 10603 10604
spec 80 1 1437
spec 79 5 10606
spec 10605 10483 10607
subst 10488 10517 10491 10602 10608
subst 10488 10491 10373 10514 10609
* 13 1800
* 1183 8732
= 10612 10603
= 8732 1
+ 10482 51
+ 10485 51
= 10616 1
+ 51 364
+ 10356 10618
+ 10375 216
+ 51 10536
= 10620 10621
+ 10416 8
+ 10416 1
+ 5 10624
= 10623 10625
all 10626
spec 34 10356 1437
spec 10627 51 10628
spec 10622 364 10629
+ 364 51
+ 10356 10631
+ 512 51
+ 10375 10633
= 10634 10536
+ 1 512
= 6212 10636
spec 15 364 1437
spec 10637 51 10638
refl 10632
law 10640
subst 10635 10631 10618 10639 10641
+ 10485 1
+ 10375 6212
= 10643 10644
+ 10416 5
+ 10646 1
= 10647 10623
all 10648
spec 23 10356 1437
spec 10649 364 10650
spec 10645 51 10651
subst 10617 10632 10619 10642 10652
subst 10617 10619 10483 10630 10653
s 10482
= 1 10616
+ 10482 0
s 10657
+ 10485 0
s 10659
= 10660 193
add0 10482
law 10662
refl 10658
law 10664
subst 10661 10657 10482 10663 10665
addS 10482 0
law 10667
subst 10617 10658 10655 10666 10668
refl 10615
law 10670
subst 10656 10615 10655 10669 10671
= 8732 193
= 8731 1
+ 51 127
* 10675 364
* 10618 512
= 10677 1
+ 364 10356
spec 10637 10356 10638
+ 3674 10356
+ 1971 10375
+ 1 10375
= 10682 10683
spec 56 364 1437
refl 10681
law 10686
subst 10684 3674 364 10685 10687
* 10618 1
* 364 1
+ 55 10690
= 10689 10691
+ 51 5
* 10693 1
+ 55 59
= 10694 10695
all 10696
spec 80 51 1437
spec 10697 127 10698
spec 10692 364 10699
subst 10678 10681 10679 10688 10700
subst 10678 10679 10482 10680 10701
* 1 512
= 8731 10703
= 563 1
+ 127 51
= 1648 9340
spec 15 127 1437
spec 10707 51 10708
= 1 10631
= 10631 1
+ 127 0
s 10712
+ 364 0
s 10714
= 10715 193
add0 127
law 10717
refl 10713
law 10719
subst 10716 10712 127 10718 10720
addS 127 0
law 10722
subst 10711 10713 561 10721 10723
refl 10706
law 10725
subst 10710 10706 561 10724 10726
subst 10705 10706 10675 10709 10727
refl 1799
law 10729
subst 10704 561 10675 10728 10730
subst 10674 10676 10482 10702 10731
refl 1800
law 10733
subst 10673 1799 10482 10732 10734
subst 10614 10655 10615 10672 10735
subst 10614 10615 10483 10654 10736
refl 10611
law 10738
subst 10613 1800 10483 10737 10739
= 10336 8737
spec 9888 1 9889
refl 10332
law 10743
subst 10741 8 13 10742 10744
subst 10481 10611 10484 10740 10745
subst 10481 10484 10373 10610 10746
refl 10333
law 10748
subst 10480 10332 10373 10747 10749
subst 10368 10374 10366 10479 10750
subst 10367 10333 10366 10751 10749
+ 10363 10490
+ 10379 127
+ 10378 10754
+ 17 10755
+ 10756 10493
= 10757 1
+ 10358 10362
+ 10357 10759
+ 1 10760
+ 5 10761
+ 10377 10755
+ 10376 10763
+ 5 10764
+ 17 10765
= 10766 1
+ 5 10760
+ 1 10768
+ 17 10764
+ 5 10770
= 10771 8
= 10770 1
+ 5 10759
+ 10357 10774
+ 17 10763
+ 10376 10776
= 10777 10397
+ 17 10404
+ 10377 25
= 10779 10780
= 10432 2610
all 10782
spec 34 5 1437
spec 10783 10358 10784
spec 10781 10362 10785
refl 10775
law 10787
subst 10778 10774 10364 10786 10788
+ 17 10397
+ 10376 25
= 10790 10791
spec 10783 10357 10784
spec 10792 10759 10793
subst 10773 10775 10365 10789 10794
refl 10769
law 10796
subst 10772 10768 10365 10795 10797
spec 10783 1 10784
spec 32 10760 10799
subst 10767 10769 10366 10798 10800
+ 10362 10490
+ 5 10802
+ 10755 10493
+ 17 10804
= 10805 25
= 10804 1
+ 10358 10361
+ 10357 10808
+ 1 10809
+ 10359 10810
+ 10377 10754
+ 10376 10812
+ 5 10813
+ 10378 10814
= 10815 1
+ 10359 10809
+ 1 10817
+ 10378 10813
+ 5 10819
= 10820 8
= 10819 1
+ 10359 10808
+ 10357 10823
+ 10378 10812
+ 10376 10825
= 10826 10397
+ 10378 10404
+ 10378 1
+ 10377 10829
= 10828 10830
+ 10417 1
+ 5 10832
= 10420 10833
all 10834
spec 34 10359 1437
spec 10835 10358 10836
spec 10831 10361 10837
refl 10824
law 10839
subst 10827 10823 10759 10838 10840
+ 10378 10397
+ 10376 10829
= 10842 10843
spec 10835 10357 10836
spec 10844 10808 10845
subst 10822 10824 10760 10841 10846
refl 10818
law 10848
subst 10821 10817 10760 10847 10849
+ 10378 8
+ 5 10829
= 10851 10852
spec 10835 1 10836
spec 10853 10809 10854
subst 10816 10818 10761 10850 10855
+ 10361 10490
+ 10359 10857
+ 10754 10493
+ 10378 10859
= 10860 10829
= 10859 1
+ 10358 112
+ 10357 10863
+ 1 10864
+ 10360 10865
+ 10377 127
+ 10376 10867
+ 5 10868
+ 10379 10869
= 10870 1
+ 10360 10864
+ 1 10872
+ 10379 10868
+ 5 10874
= 10875 8
= 10874 1
+ 10360 10863
+ 10357 10878
+ 10379 10867
+ 10376 10880
= 10881 10397
+ 10379 10404
+ 10377 10413
= 10883 10884
* 112 519
+ 10886 8
+ 10886 1
+ 5 10888
= 10887 10889
all 10890
spec 34 10360 1437
spec 10891 10358 10892
spec 10885 112 10893
refl 10879
law 10895
subst 10882 10878 10808 10894 10896
+ 10379 10397
+ 10376 10413
= 10898 10899
spec 10891 10357 10892
spec 10900 10863 10901
subst 10877 10879 10809 10897 10902
refl 10873
law 10904
subst 10876 10872 10809 10903 10905
+ 10379 8
+ 5 10413
= 10907 10908
spec 10891 1 10892
spec 10909 10864 10910
subst 10871 10873 10810 10906 10911
+ 112 10490
+ 10360 10913
+ 127 10493
+ 10379 10915
= 10916 10413
= 10915 1
+ 112 10489
+ 1 10919
+ 127 10492
+ 5 10921
= 10922 8
= 10921 1
+ 112 10358
+ 10357 10925
+ 127 10377
+ 10376 10927
= 10928 10397
= 128 2530
spec 15 112 1437
spec 10930 10358 10931
refl 10926
law 10933
subst 10929 10925 10863 10932 10934
+ 127 10397
+ 10376 128
= 10936 10937
+ 364 8
+ 5 1648
= 10939 10940
all 10941
spec 34 112 1437
spec 10942 10357 10943
spec 10938 10358 10944
subst 10924 10926 10864 10935 10945
refl 10920
law 10947
subst 10923 10919 10864 10946 10948
+ 127 8
+ 5 128
= 10950 10951
spec 10942 1 10943
spec 10952 10489 10953
subst 10918 10920 10865 10949 10954
refl 10914
law 10956
subst 10917 10913 10865 10955 10957
+ 10754 1
+ 10379 128
= 10959 10960
+ 10886 5
+ 10962 1
= 10963 10887
all 10964
spec 23 10360 1437
spec 10965 112 10966
spec 10961 10490 10967
subst 10862 10914 10866 10958 10968
subst 10862 10866 10810 10912 10969
refl 10858
law 10971
subst 10861 10857 10810 10970 10972
+ 10755 1
+ 10378 10959
= 10974 10975
spec 10422 10361 10423
spec 10976 10490 10977
subst 10807 10858 10811 10973 10978
subst 10807 10811 10761 10856 10979
refl 10803
law 10981
subst 10806 10802 10761 10980 10982
+ 10756 1
+ 17 10974
= 10984 10985
spec 10434 10362 10435
spec 10986 10490 10987
subst 10758 10803 10762 10983 10988
subst 10758 10762 10366 10801 10989
+ 10363 9186
+ 10756 10348
= 10992 10984
= 10348 1
* 10483 1
* 10486 5
= 10996 1
* 10482 1
+ 55 10998
* 51 5
* 10485 5
+ 11000 11001
= 11002 1
+ 1 10998
+ 5 11001
= 11005 8
= 11001 1
* 10356 1
+ 11008 10690
* 10375 5
* 512 5
+ 11010 11011
= 11012 1
+ 10357 10690
+ 10376 11011
= 11015 10397
* 512 1
= 11017 10703
spec 66 364 1437
spec 11018 1 11019
refl 11014
law 11021
subst 11016 10690 10358 11020 11022
+ 1 11011
= 11012 11024
= 11010 1
* 127 10358
* 364 10377
= 11028 1
* 1 127
* 11030 364
* 10360 1
* 5 10690
= 11032 11033
spec 86 1 1437
spec 85 127 11035
spec 11034 364 11036
* 127 1
* 11038 364
* 364 5
* 11040 512
= 11041 10703
= 10690 10358
spec 66 127 1437
spec 11043 1 11044
refl 11039
law 11046
subst 11042 11038 11030 11045 11047
= 1 11041
* 11040 1
* 364 59
= 11050 11051
* 11011 1
* 512 59
= 11053 11054
all 11055
spec 86 127 1437
spec 11056 1 11057
spec 11052 364 11058
subst 11049 11039 11027 11059 11047
subst 11029 11039 11031 11048 11060
subst 11029 11031 10357 11037 11061
* 127 10690
* 364 11011
= 11064 10690
refl 11063
law 11066
subst 11065 10690 10358 11020 11067
* 10375 1
* 364 11017
= 11069 11070
spec 11056 364 11057
spec 11071 1 11072
subst 11026 11063 11027 11068 11073
subst 11026 11027 10357 11062 11074
refl 11009
law 11076
subst 11025 11008 10357 11075 11077
subst 11013 11014 10489 11023 11078
* 10485 1
+ 11069 11017
= 11080 11081
* 10646 1
* 10416 1
+ 11084 59
= 11083 11085
all 11086
spec 80 10356 1437
spec 11087 364 11088
spec 11082 1 11089
subst 11007 11009 10489 11079 11090
refl 11004
law 11092
subst 11006 10998 10489 11091 11093
+ 1 11001
= 11002 11095
spec 56 1 1437
refl 10999
law 11098
subst 11096 55 1 11097 11099
subst 11003 11004 10490 11094 11100
* 10486 1
+ 55 11080
= 11102 11103
spec 10697 10482 10698
spec 11104 1 11105
subst 10997 10999 10490 11101 11106
= 10348 64
subst 11108 1800 10483 10737 10351
subst 10994 10995 10490 11107 11109
refl 10991
law 11111
subst 10993 9186 10490 11110 11112
+ 1 10348
= 10354 11114
= 10345 1
= 10345 2530
= 10344 1
= 10344 70
refl 10339
law 11120
subst 11119 1800 10483 10737 11121
subst 11118 10516 10370 10562 11122
refl 10340
law 11124
subst 11117 10339 10370 11123 11125
subst 11116 10400 10363 10438 11126
+ 10340 9186
refl 11128
law 11129
subst 11115 10340 10363 11127 11130
subst 10355 10991 10753 11113 11131
subst 10355 10753 10366 10990 11132
subst 10355 10366 10333 10752 11133
subst 10347 9186 17 10353 11134
subst 10338 10340 512 10343 11135
mp 10334 10335 11136
intro 11137
mp 10331 1437 11138
intro 11139
gen 11140
mp 10325 1437 11141
intro 11142
dne 11143
mp 10322 1437 11144
intro 11145
gen 11146
mp 465 10317 11147
intro 11148
dne 11149
mp 479 10311 11150
intro 11151
intro 11152
intro 11153
gen 11154
gen 11155
gen 11156
gen 11157
gen 11158
mp 489 10304 11159
intro 11160
* 127 112
+ 11162 17
* 666 11163
+ 112 11164
= 11165 1
* 5 112
* 1 11167
* 17 112
* 1 11169
* 112 112
* 17 11171
* 1 11172
+ 17 11169
+ 5 11174
+ 11173 11175
+ 11170 11176
+ 11168 11177
+ 64 11178
* 5 11163
+ 11180 112
* 11181 561
+ 11182 17
= 1 11183
= 11183 1
+ 11173 11174
+ 11170 11186
+ 11168 11187
+ 64 11188
+ 11189 5
* 5 17
* 17 127
* 5 11192
* 112 127
* 5 11194
* 127 127
* 112 11196
* 5 11197
+ 112 11194
+ 11198 11199
+ 11195 11200
+ 11193 11201
+ 11191 11202
+ 11203 17
= 11204 1
+ 11188 5
+ 64 11206
+ 11202 17
+ 11191 11208
+ 11191 1
= 11209 11210
= 11208 1
+ 11187 5
+ 11168 11213
+ 11201 17
+ 11193 11215
+ 11193 1
= 11216 11217
= 11215 1
+ 11186 5
+ 11170 11220
+ 11200 17
+ 11195 11222
+ 11195 1
= 11223 11224
= 11222 1
+ 11174 5
+ 11173 11227
+ 11199 17
+ 11198 11229
+ 11198 1
= 11230 11231
= 11229 1
+ 5 11169
+ 17 11234
+ 112 25
+ 17 113
= 11236 11237
all 10952
spec 34 17 1437
spec 11239 5 11240
spec 11238 11169 11241
+ 11169 5
+ 17 11243
+ 11194 17
+ 112 11245
= 11246 113
+ 11194 1
+ 1 11194
= 11248 11249
spec 15 11169 1437
spec 11250 5 11251
refl 11244
law 11253
subst 11247 11243 11234 11252 11254
+ 11199 1
+ 112 11248
= 11256 11257
+ 8294 1
= 11259 10950
all 11260
spec 23 17 1437
spec 11261 11169 11262
spec 11258 5 11263
subst 11233 11244 11235 11255 11264
subst 11233 11235 11175 11242 11265
refl 11228
law 11267
subst 11232 11227 11175 11266 11268
+ 11200 1
+ 11198 11256
= 11270 11271
* 364 364
* 127 11273
* 17 11274
+ 11275 5
+ 11276 1
+ 11275 8
= 11277 11278
all 11279
spec 23 11173 1437
spec 11280 11174 11281
spec 11272 5 11282
subst 11226 11228 11176 11269 11283
refl 11221
law 11285
subst 11225 11220 11176 11284 11286
+ 11201 1
+ 11195 11270
= 11288 11289
* 17 10356
+ 11291 5
+ 11292 1
+ 11291 8
= 11293 11294
all 11295
spec 23 11170 1437
spec 11296 11186 11297
spec 11290 5 11298
subst 11219 11221 11177 11287 11299
refl 11214
law 11301
subst 11218 11213 11177 11300 11302
+ 11202 1
+ 11193 11288
= 11304 11305
* 112 364
* 17 11307
+ 11308 5
+ 11309 1
+ 11308 8
= 11310 11311
all 11312
spec 23 11168 1437
spec 11313 11187 11314
spec 11306 5 11315
subst 11212 11214 11178 11303 11316
refl 11207
law 11318
subst 11211 11206 11178 11317 11319
+ 11203 1
+ 11191 11304
= 11321 11322
+ 11243 1
+ 11169 8
= 11324 11325
all 11326
spec 23 64 1437
spec 11327 11188 11328
spec 11323 5 11329
subst 11205 11207 11179 11320 11330
= 11183 42
= 11182 1
+ 11170 17
+ 64 11334
+ 51 112
* 11335 11336
+ 11195 112
+ 11191 11338
* 11339 10675
= 11340 1
+ 64 11168
+ 11342 11187
+ 11191 11193
+ 11344 1
+ 11191 11217
= 11345 11346
spec 11327 11168 11328
spec 11347 11187 11348
* 64 11336
* 11334 11336
+ 11350 11351
* 11191 10675
* 11338 10675
+ 11353 11354
= 11355 1
+ 11342 11351
+ 11344 11354
= 11358 11345
= 11354 1
+ 11170 11173
+ 11361 11174
+ 11195 11198
+ 11363 1
+ 11195 11231
= 11364 11365
spec 11296 11173 11297
spec 11366 11174 11367
* 11170 11336
* 17 11336
+ 11369 11370
* 11195 10675
* 112 10675
+ 11372 11373
= 11374 1
+ 11361 11370
+ 11363 11373
= 11377 11364
= 11373 1
+ 10529 11169
* 112 51
+ 11381 11194
= 11382 11249
spec 53 17 1437
refl 11380
law 11385
subst 11383 10529 17 11384 11386
* 112 216
+ 11381 238
= 11388 11389
* 127 8
* 127 5
+ 11392 11038
= 11391 11393
all 11394
spec 74 17 1437
spec 11395 51 11396
spec 11390 112 11397
subst 11379 11380 11174 11387 11398
refl 11376
law 11400
subst 11378 11370 11174 11399 11401
+ 1 11373
= 11374 11403
= 11372 1
* 11170 51
* 11170 112
+ 11406 11407
* 11195 51
* 11195 127
+ 11409 11410
= 11411 1
+ 11170 11407
+ 11195 11410
= 11414 11224
= 11410 1
* 11169 112
* 1 11417
* 11194 127
* 5 11419
= 11420 59
* 11194 1
* 112 11038
= 11422 11423
* 11392 1
* 127 59
= 11425 11426
all 11427
spec 86 17 1437
spec 11428 112 11429
spec 11424 112 11430
refl 11418
law 11432
subst 11421 11417 11172 11431 11433
* 11195 1
* 5 11422
= 11435 11436
spec 85 11169 11035
spec 11437 112 11438
subst 11416 11418 11173 11434 11439
refl 11413
law 11441
subst 11415 11407 11173 11440 11442
+ 1 11410
= 11411 11444
spec 53 11170 1437
refl 11408
law 11447
subst 11445 11406 11170 11446 11448
subst 11412 11413 11361 11443 11449
* 11195 216
+ 11409 11435
= 11451 11452
* 11291 8
* 11291 5
* 11291 1
+ 11455 11456
= 11454 11457
all 11458
spec 74 11170 1437
spec 11459 51 11460
spec 11453 112 11461
subst 11405 11408 11361 11450 11462
refl 11371
law 11464
subst 11404 11369 11361 11463 11465
subst 11375 11376 11362 11402 11466
* 11338 1
+ 11435 238
= 11468 11469
* 11292 1
+ 11456 59
= 11471 11472
all 11473
spec 80 11170 1437
spec 11474 17 11475
spec 11470 11336 11476
subst 11360 11371 11362 11467 11477
subst 11360 11362 11187 11368 11478
refl 11357
law 11480
subst 11359 11351 11187 11479 11481
+ 1 11354
= 11355 11483
= 11353 1
* 64 51
* 64 112
+ 11486 11487
* 11191 51
* 11191 127
+ 11489 11490
= 11491 1
+ 64 11487
+ 11191 11490
= 11494 11210
* 11191 1
* 5 70
= 11496 11497
spec 85 5 11035
spec 11498 112 11499
refl 11493
law 11501
subst 11495 11487 11168 11500 11502
+ 1 11490
= 11491 11504
spec 53 64 1437
refl 11488
law 11507
subst 11505 11486 64 11506 11508
subst 11492 11493 11342 11503 11509
* 11191 216
+ 11489 11496
= 11511 11512
* 11169 8
* 11169 5
* 11169 1
+ 11515 11516
= 11514 11517
all 11518
spec 74 64 1437
spec 11519 51 11520
spec 11513 112 11521
subst 11485 11488 11342 11510 11522
refl 11352
law 11524
subst 11484 11350 11342 11523 11525
subst 11356 11357 11343 11482 11526
* 11339 1
+ 11496 11468
= 11528 11529
* 11243 1
+ 11516 59
= 11531 11532
all 11533
spec 80 64 1437
spec 11534 11334 11535
spec 11530 11336 11536
subst 11341 11352 11343 11527 11537
subst 11341 11343 11189 11349 11538
* 11335 283
* 11339 561
= 11541 11528
= 561 1
+ 112 51
spec 10930 51 10931
= 1 10706
= 10706 1
+ 112 0
s 11548
= 10713 193
add0 112
law 11551
refl 11549
law 11553
subst 11550 11548 112 11552 11554
addS 112 0
law 11556
subst 11547 11549 283 11555 11557
refl 11544
law 11559
subst 11546 11544 283 11558 11560
subst 11543 11544 11336 11545 11561
refl 11540
law 11563
subst 11542 283 11336 11562 11564
* 1 561
= 11182 11566
= 11181 1
+ 64 11170
+ 11569 17
+ 11191 11195
+ 11571 1
+ 11191 11224
= 11572 11573
spec 11327 11170 11328
spec 11574 17 11575
= 11181 1271
= 11180 1
* 1 11234
* 5 25
+ 11191 59
= 11580 11581
spec 73 5 10580
spec 11582 11169 11583
= 11180 59
= 11163 1
= 11163 42
= 11038 11030
spec 66 112 1437
spec 11588 17 11589
refl 445
law 11591
subst 11587 348 11169 11590 11592
subst 11586 11243 11234 11252 11593
refl 448
law 11595
subst 11585 445 11234 11594 11596
subst 11578 11579 11569 11584 11597
refl 449
law 11599
subst 11577 448 11569 11598 11600
subst 11568 11570 11335 11576 11601
refl 450
law 11603
subst 11567 449 11335 11602 11604
subst 11333 11540 11337 11565 11605
subst 11333 11337 11189 11539 11606
refl 451
law 11608
subst 11332 450 11189 11607 11609
subst 11185 11190 11179 11331 11610
subst 11184 451 11179 11611 11609
+ 11173 11234
+ 11170 11613
+ 11168 11614
+ 64 11615
+ 17 11616
+ 17 11194
+ 11198 11618
+ 11195 11619
+ 11193 11620
+ 11191 11621
+ 112 11622
= 11623 1
+ 17 11615
+ 64 11625
+ 112 11621
+ 11191 11627
= 11628 11210
= 11627 1
+ 17 11614
+ 11168 11631
+ 112 11620
+ 11193 11633
= 11634 11217
= 11633 1
+ 17 11613
+ 11170 11637
+ 112 11619
+ 11195 11639
= 11640 11224
= 11639 1
+ 11173 11235
+ 112 11618
+ 11198 11644
= 11645 11231
refl 11643
law 11647
subst 11646 11235 11175 11242 11648
+ 112 11231
+ 11198 113
= 11650 11651
spec 11239 11173 11240
spec 11652 11234 11653
subst 11642 11643 11176 11649 11654
refl 11638
law 11656
subst 11641 11637 11176 11655 11657
+ 112 11224
+ 11195 113
= 11659 11660
spec 11239 11170 11240
spec 11661 11613 11662
subst 11636 11638 11177 11658 11663
refl 11632
law 11665
subst 11635 11631 11177 11664 11666
+ 112 11217
+ 11193 113
= 11668 11669
spec 11239 11168 11240
spec 11670 11614 11671
subst 11630 11632 11178 11667 11672
refl 11626
law 11674
subst 11629 11625 11178 11673 11675
+ 112 11210
+ 11191 113
= 11677 11678
spec 11239 64 11240
spec 11679 11615 11680
subst 11624 11626 11179 11676 11681
= 11165 113
= 11164 1
* 1 112
+ 1 11685
+ 51 11686
* 11687 11234
* 5 127
+ 5 11689
+ 51 11690
* 11691 11618
= 11692 1
+ 11168 11361
+ 64 11694
+ 11234 11695
+ 11193 11363
+ 11191 11697
+ 11618 11698
= 11699 1
+ 11173 11169
+ 11170 11701
+ 11168 11702
+ 64 11703
+ 5 11704
+ 11198 11194
+ 11195 11706
+ 11193 11707
+ 11191 11708
+ 17 11709
= 11710 1
+ 5 11703
+ 64 11712
+ 17 11708
+ 11191 11714
= 11715 11210
= 11714 1
+ 5 11702
+ 11168 11718
+ 17 11707
+ 11193 11720
= 11721 11217
= 11720 1
+ 5 11701
+ 11170 11724
+ 17 11706
+ 11195 11726
= 11727 11224
+ 17 11231
+ 11198 25
= 11729 11730
spec 10783 11173 10784
spec 11731 11169 11732
refl 11725
law 11734
subst 11728 11724 11613 11733 11735
+ 17 11224
+ 11195 25
= 11737 11738
spec 10783 11170 10784
spec 11739 11701 11740
subst 11723 11725 11614 11736 11741
refl 11719
law 11743
subst 11722 11718 11614 11742 11744
+ 17 11217
+ 11193 25
= 11746 11747
spec 10783 11168 10784
spec 11748 11702 11749
subst 11717 11719 11615 11745 11750
refl 11713
law 11752
subst 11716 11712 11615 11751 11753
+ 17 11210
+ 11191 25
= 11755 11756
spec 10783 64 10784
spec 11757 11703 11758
subst 11711 11713 11616 11754 11759
+ 11169 11695
+ 5 11761
+ 11194 11698
+ 17 11763
= 11764 25
= 11763 1
+ 11169 11694
+ 64 11767
+ 11194 11697
+ 11191 11769
= 11770 11210
= 11769 1
+ 11169 11361
+ 11168 11773
+ 11194 11363
+ 11193 11775
= 11776 11217
= 11775 1
+ 11169 11173
+ 11170 11779
+ 11194 11198
+ 11195 11781
= 11782 11224
spec 11250 11173 11251
refl 11780
law 11785
subst 11783 11779 11701 11784 11786
+ 11194 11224
+ 11195 11248
= 11788 11789
+ 10356 8
+ 10356 1
+ 5 11792
= 11791 11793
all 11794
spec 34 11169 1437
spec 11795 11170 11796
spec 11790 11173 11797
subst 11778 11780 11702 11787 11798
refl 11774
law 11800
subst 11777 11773 11702 11799 11801
+ 11194 11217
+ 11193 11248
= 11803 11804
spec 11795 11168 11796
spec 11805 11361 11806
subst 11772 11774 11703 11802 11807
refl 11768
law 11809
subst 11771 11767 11703 11808 11810
+ 11194 11210
+ 11191 11248
= 11812 11813
spec 11795 64 11796
spec 11814 11694 11815
subst 11766 11768 11704 11811 11816
refl 11762
law 11818
subst 11765 11761 11704 11817 11819
+ 11618 1
+ 17 11248
= 11821 11822
spec 10434 11169 10435
spec 11823 11695 11824
subst 11700 11762 11705 11820 11825
subst 11700 11705 11616 11760 11826
* 51 11234
* 11686 11234
+ 11828 11829
* 51 11618
* 11690 11618
+ 11831 11832
= 11833 1
+ 11234 11829
+ 11618 11832
= 11836 11821
= 11832 1
+ 11168 11173
+ 11569 11839
+ 11193 11198
+ 11571 11841
= 11842 1
+ 11170 11839
+ 64 11844
+ 11195 11841
+ 11191 11846
= 11847 11210
+ 11195 11217
+ 11193 11224
= 11849 11850
+ 11291 1
+ 5 11852
= 11294 11853
all 11854
spec 34 11170 1437
spec 11855 11168 11856
spec 11851 11173 11857
refl 11845
law 11859
subst 11848 11844 11694 11858 11860
spec 11574 11839 11575
subst 11843 11845 11695 11861 11862
* 11685 11234
+ 11579 11864
* 5 11618
* 11689 11618
+ 11866 11867
= 11868 1
+ 11569 11864
+ 11571 11867
= 11871 11572
= 11867 1
* 11685 5
* 11685 11169
+ 11874 11875
* 11689 17
* 11689 11194
+ 11877 11878
= 11879 1
+ 11168 11875
+ 11193 11878
= 11882 11217
= 11878 1
* 112 11169
* 1 11885
* 127 11194
* 5 11887
= 11888 59
= 11887 1
* 348 112
* 11162 127
= 11892 11030
refl 11891
law 11894
subst 11893 348 11169 11590 11895
= 1 11892
* 11162 1
* 127 238
= 11898 11899
all 11052
spec 86 112 1437
spec 11901 17 11902
spec 11900 112 11903
subst 11897 11891 11885 11904 11895
subst 11890 11891 11417 11896 11905
subst 11890 11417 11172 11431 11906
refl 11886
law 11908
subst 11889 11885 11172 11907 11909
* 11689 1
* 5 11038
= 11911 11912
spec 85 112 11035
spec 11913 11169 11914
subst 11884 11886 11173 11910 11915
refl 11881
law 11917
subst 11883 11875 11173 11916 11918
+ 1 11878
= 11879 11920
= 11877 1
* 1 148
* 5 146
= 11924 59
spec 11588 5 11589
refl 11923
law 11927
subst 11925 148 11167 11926 11928
spec 11913 5 11914
subst 11922 11923 11168 11929 11930
refl 11876
law 11932
subst 11921 11874 11168 11931 11933
subst 11880 11881 11839 11919 11934
* 11689 25
+ 11877 11911
= 11936 11937
* 17 364
* 11939 8
* 11939 5
* 11939 1
+ 11941 11942
= 11940 11943
all 11944
spec 74 11685 1437
spec 11945 5 11946
spec 11938 11169 11947
subst 11873 11876 11839 11935 11948
refl 11870
law 11950
subst 11872 11864 11839 11949 11951
+ 1 11867
= 11868 11953
refl 11865
law 11955
subst 11954 11579 11569 11584 11956
subst 11869 11870 11840 11952 11957
* 11690 1
+ 59 11911
= 11959 11960
spec 79 11685 10606
spec 11961 11234 11962
subst 11838 11865 11840 11958 11963
subst 11838 11840 11695 11863 11964
refl 11835
law 11966
subst 11837 11829 11695 11965 11967
+ 1 11832
= 11833 11969
= 11831 1
* 51 11169
+ 11000 11972
* 51 11194
+ 1376 11974
= 11975 1
+ 5 11972
+ 17 11974
= 11978 25
spec 56 11169 1437
refl 11977
law 11981
subst 11979 11972 11169 11980 11982
+ 1 11974
= 11975 11984
spec 56 5 1437
refl 11973
law 11987
subst 11985 11000 5 11986 11988
subst 11976 11977 11234 11983 11989
* 51 25
+ 1376 55
= 11991 11992
* 51 8
+ 11000 55
= 11994 11995
all 11996
spec 74 51 1437
spec 11997 5 11998
spec 11993 11169 11999
subst 11971 11973 11234 11990 12000
refl 11830
law 12002
subst 11970 11828 11234 12001 12003
subst 11834 11835 11696 11968 12004
* 11691 1
+ 55 11959
= 12006 12007
spec 10697 11686 10698
spec 12008 11234 12009
subst 11693 11830 11696 12005 12010
subst 11693 11696 11616 11827 12011
* 11687 445
* 11691 11163
= 12014 12006
refl 12013
law 12016
subst 12015 445 11234 11594 12017
* 1 11163
= 11164 12019
= 666 1
+ 11686 51
+ 11690 51
= 12023 1
+ 51 11685
+ 1 12025
+ 5 216
+ 51 8
= 12027 12028
spec 34 1 1437
spec 33 51 12030
spec 12029 11685 12031
+ 11685 51
+ 1 12033
+ 11689 51
+ 5 12035
= 12036 8
+ 11689 1
+ 1 11689
= 12038 12039
spec 15 11685 1437
spec 12040 51 12041
refl 12034
law 12043
subst 12037 12033 12025 12042 12044
+ 11690 1
+ 5 12038
= 12046 12047
spec 22 11685 2612
spec 12048 51 12049
subst 12024 12034 12026 12045 12050
subst 12024 12026 11687 12032 12051
s 11686
= 1 12023
+ 11686 0
s 12055
+ 11690 0
s 12057
= 12058 193
add0 11686
law 12060
refl 12056
law 12062
subst 12059 12055 11686 12061 12063
addS 11686 0
law 12065
subst 12024 12056 12053 12064 12066
refl 12022
law 12068
subst 12054 12022 12053 12067 12069
= 666 193
= 568 1
* 11336 1
* 10675 5
= 12074 1
+ 55 238
+ 11000 11392
= 12077 1
+ 1 238
+ 5 11392
= 12080 8
spec 11588 1 11589
refl 12079
law 12083
subst 12081 238 11685 12082 12084
+ 1 11392
= 12077 12086
refl 12076
law 12088
subst 12087 55 1 11097 12089
subst 12078 12079 11686 12085 12090
* 10675 1
+ 55 11038
= 12092 12093
spec 10697 112 10698
spec 12094 1 12095
subst 12075 12076 11686 12091 12096
= 568 64
refl 288
law 12099
subst 12098 283 11336 11562 12100
subst 12072 12073 11686 12097 12101
refl 444
law 12103
subst 12071 288 11686 12102 12104
subst 12021 12053 12022 12070 12105
subst 12021 12022 11687 12052 12106
refl 446
law 12108
subst 12020 444 11687 12107 12109
subst 11684 12013 11688 12018 12110
subst 11684 11688 11616 12012 12111
refl 447
law 12113
subst 11683 446 11616 12112 12114
subst 11166 11617 11179 11682 12115
subst 11166 11179 451 11612 12116
gen 12117
gen 12118
gen 12119
gen 12120
mp 456 11161 12121
intro 12122
imp 423 9913
all 12124
imp 12125 89
all 12126
imp 12127 89
imp 204 12128
all 12129
spec 12129 1 1437
spec 92 1 1437
mp 92 12131 12132
intro 12133
imp 287 9913
all 12135
imp 12136 89
all 12137
imp 12138 89
imp 379 12139
imp 12129 12140
all 12141
imp 4165 434
all 12143
imp 12144 89
all 12145
imp 12146 89
imp 97 12147
ind 12129
* 6 112
s 12150
* 12151 1
* 303 0
s 12153
= 12152 12154
imp 12155 89
all 12156
imp 12157 89
imp 4165 12158
all 12159
spec 12145 0 1437
mp 4165 5780 1437
mp 97 12162 5811
mp 180 5776 12163
intro 12164
dne 12165
intro 12166
gen 12167
mp 12160 12161 12168
intro 12169
intro 12170
mp 12148 12149 12171
spec 9145 5 9146
mp 102 12173 9148
mp 379 12174 1437
mp 204 1437 12175
* 8732 17
s 12177
= 9921 12178
imp 12179 89
all 12180
imp 12181 89
imp 920 12182
all 12183
imp 12184 89
all 12185
imp 12186 89
* 384 5
= 12188 10124
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
all 12193
= 113 112
imp 12195 89
all 12196
imp 12197 89
* 514 5
= 12199 10135
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 879 12206
imp 10063 12207
imp 8730 12208
imp 5784 12209
imp 8371 8780
imp 229 12211
all 12212
* 685 5
s 10160
= 12214 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 379 12222
imp 8854 12223
imp 12213 12224
imp 8776 12225
all 12226
= 216 519
imp 12228 89
all 12229
imp 12230 89
= 59 690
imp 12232 89
all 12233
imp 12234 89
imp 363 12235
imp 229 12236
all 12237
* 718 5
* 3870 1
s 12240
= 12239 12241
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 379 12248
imp 375 12249
imp 12238 12250
imp 12231 12251
all 12252
all 12253
spec 400 112 1437
spec 12254 17 12255
spec 12227 17 12256
spec 12210 5 12257
mp 359 12258 1437
mp 371 12259 1437
spec 92 17 1437
mp 12198 12260 12261
mp 740 12262 1437
* 10246 17
s 12264
= 10272 12265
imp 12266 89
all 12267
imp 12268 89
imp 6756 12269
all 12270
imp 12271 89
all 12272
imp 12273 89
* 1473 1
* 8993 17
s 12276
= 12275 12277
imp 12278 89
all 12279
imp 12280 89
imp 1044 12281
all 12282
imp 12283 89
all 12284
imp 12285 89
* 127 12265
+ 12287 17
* 10246 12288
s 12289
= 10272 12290
imp 12291 89
all 12292
imp 12293 89
imp 6756 12294
all 12295
* 17 10124
+ 12297 1
spec 12284 12298 1437
* 718 1
= 12300 5
imp 12301 89
all 12302
imp 12303 89
s 10348
* 9970 12305
* 112 12305
+ 12307 5
* 8732 12308
s 12309
= 1 12290
* 10246 1
s 12312
* 127 12313
+ 12314 1
* 10246 12315
s 12316
* 10248 12313
= 12317 12318
* 8993 1
s 12320
* 5 12321
+ 12322 1
* 8993 12323
s 12324
* 8993 5
s 12326
* 12327 12321
= 12325 12328
all 12329
spec 411 8732 1437
spec 12330 112 12331
spec 12319 5 12332
refl 12310
law 12334
subst 12311 12310 12306 12333 12335
* 10248 12265
= 10272 12337
imp 12338 89
all 12339
imp 12340 89
* 8993 364
s 12342
= 12300 12343
imp 12344 89
all 12345
imp 12346 89
* 12343 5
= 12300 12348
imp 12349 89
all 12350
imp 12351 89
imp 12347 12352
= 10205 17
imp 12354 89
all 12355
imp 12356 89
= 10205 69
imp 12358 89
all 12359
imp 12360 89
imp 12357 12361
all 12362
* 193 512
s 12364
spec 249 12365 1437
spec 12363 9970 12366
spec 12353 12305 12367
= 12275 12343
imp 12369 89
all 12370
imp 12371 89
imp 1068 12372
spec 12373 1 1437
spec 209 127 9862
mp 6756 6758 1437
mp 6656 12375 12376
mp 973 12377 1437
mp 1444 12374 12378
mp 10276 12368 12379
mp 12341 1437 12380
intro 12381
* 8993 112
s 12383
* 12343 12384
= 12275 12385
imp 12386 89
all 12387
imp 12388 89
subst 842 1 127 1437 3774
* 925 690
s 12391
* 12392 1
= 12393 5
imp 12394 89
all 12395
imp 12396 89
* 12305 9970
= 1 12337
* 10248 1
* 1 10248
= 12400 12401
spec 66 9970 1437
spec 12402 12305 12403
refl 12306
law 12405
subst 12399 12306 12398 12404 12406
* 4006 1
= 12408 12265
imp 12409 89
all 12410
imp 12411 89
= 12393 12384
imp 12413 89
all 12414
imp 12415 89
* 12384 5
= 12393 12417
imp 12418 89
all 12419
imp 12420 89
imp 12416 12421
* 2410 723
s 12423
* 12424 1
= 12425 17
imp 12426 89
all 12427
imp 12428 89
= 12425 69
imp 12430 89
all 12431
imp 12432 89
imp 12429 12433
all 12434
spec 249 3957 1437
spec 12435 12305 12436
spec 12422 9970 12437
* 3957 17
= 12439 12305
spec 12410 17 1437
mp 12440 12441 1437
intro 12442
mp 12412 12438 12443
subst 12397 12398 12306 12407 12444
subst 12389 127 1 12390 12445
mp 12341 1437 12446
intro 12447
mp 973 12382 12448
intro 12449
dne 12450
subst 12304 12306 12310 12336 12451
intro 12452
gen 12453
mp 12296 12299 12454
intro 12455
mp 12286 1437 12456
intro 12457
gen 12458
mp 12191 1437 12459
intro 12460
dne 12461
mp 12274 1437 12462
intro 12463
gen 12464
mp 12194 12263 12465
intro 12466
dne 12467
mp 12187 1437 12468
intro 12469
gen 12470
mp 12127 12176 12471
intro 12472
dne 12473
intro 12474
intro 12475
gen 12476
mp 12142 12172 12477
mp 12130 12134 12478
intro 12479
intro 12480
gen 12481
gen 12482
mp 443 12123 12483
intro 12484
s 148
* 17 12486
+ 12487 5
* 112 12488
s 12489
= 12490 1
* 17 17
* 5 12492
* 1 12493
* 1 17
+ 12495 11191
+ 12494 12496
+ 51 12497
s 348
* 12499 12486
= 1 12500
= 12500 1
+ 51 11191
+ 51 12495
* 12503 12504
+ 51 11169
+ 51 11167
* 12506 12507
= 12508 1
+ 12494 11191
+ 12504 12510
* 5 11172
+ 12512 11169
+ 12507 12513
= 12514 1
+ 12495 12510
+ 51 12516
+ 11167 12513
+ 51 12518
= 12519 216
+ 12512 1
+ 11167 12521
+ 11167 1
+ 12512 12523
= 12522 12524
+ 11192 8
+ 11192 1
+ 5 12527
= 12526 12528
all 12529
spec 34 12495 1437
spec 12530 12494 12531
spec 12525 11191 12532
refl 12517
law 12534
subst 12520 12516 12497 12533 12535
+ 12507 1
+ 51 12523
= 12537 12538
+ 10693 1
= 12540 12028
all 12541
spec 23 51 1437
spec 12542 12495 12543
spec 12539 12510 12544
subst 12515 12517 12498 12536 12545
* 51 12504
* 11191 12504
+ 12547 12548
* 51 12507
* 11169 12507
+ 12550 12551
= 12552 1
+ 12504 12548
+ 12507 12551
= 12555 12537
= 12551 1
+ 11191 12494
+ 11169 1
+ 1 11169
= 12559 12560
spec 15 11191 1437
spec 12561 12494 12562
* 11191 12495
+ 11489 12564
* 11169 51
* 11169 11167
+ 12566 12567
= 12568 1
+ 11191 12564
+ 11169 12567
= 12571 12559
= 12567 1
* 1 12492
* 5 12574
* 5 11171
* 17 12576
= 12577 1
* 64 12492
spec 11498 12492 11499
* 59 12492
* 69 11171
* 1 11171
= 12582 12583
= 70 12495
spec 66 5 1437
spec 12585 1 12586
refl 12581
law 12588
subst 12584 59 64 12587 12589
= 1 12582
* 148 1
* 112 59
= 12592 12593
all 12594
spec 86 5 1437
spec 12595 1 12596
spec 84 12492 12597
subst 12591 12581 12575 12598 12589
subst 12578 12581 12579 12590 12599
subst 12578 12579 12494 12580 12600
* 17 12495
* 5 12602
* 112 11167
* 17 12604
= 12605 70
= 12604 1
* 12495 17
* 11167 1
* 5 238
= 12609 12610
spec 85 17 11035
spec 12611 17 12612
* 70 17
* 148 112
= 12615 11685
= 238 11685
spec 66 17 1437
spec 12617 1 12618
refl 12614
law 12620
subst 12616 70 12495 12619 12621
= 1 12615
spec 11428 1 11429
spec 12594 17 12624
subst 12623 12614 12602 12625 12621
subst 12607 12614 12608 12622 12626
subst 12607 12608 12574 12613 12627
refl 12603
law 12629
subst 12606 12602 12574 12628 12630
* 17 238
= 11516 12632
spec 12595 17 12596
spec 12633 12495 12634
subst 12573 12603 12575 12631 12635
subst 12573 12575 12494 12601 12636
refl 12570
law 12638
subst 12572 12564 12494 12637 12639
+ 1 12567
= 12568 12641
spec 53 11191 1437
refl 12565
law 12644
subst 12642 11489 11191 12643 12645
subst 12569 12570 12558 12640 12646
* 11169 216
+ 12566 11516
= 12648 12649
* 11194 8
* 11194 5
+ 12652 11422
= 12651 12653
all 12654
spec 74 11191 1437
spec 12655 51 12656
spec 12650 12495 12657
subst 12557 12565 12558 12647 12658
subst 12557 12558 12510 12563 12659
refl 12554
law 12661
subst 12556 12548 12510 12660 12662
+ 1 12551
= 12552 12664
= 12550 1
* 51 51
* 51 12495
+ 12667 12668
* 51 11167
+ 12667 12670
= 12671 1
+ 51 12668
+ 51 12670
= 12674 216
spec 56 12495 1437
refl 12673
law 12677
subst 12675 12668 12495 12676 12678
+ 1 12670
= 12671 12680
spec 56 51 1437
refl 12669
law 12683
subst 12681 12667 51 12682 12684
subst 12672 12673 12504 12679 12685
* 51 216
+ 12667 55
= 12687 12688
spec 11997 51 11998
spec 12689 12495 12690
subst 12666 12669 12504 12686 12691
refl 12549
law 12693
subst 12665 12547 12504 12692 12694
subst 12553 12554 12511 12663 12695
* 12506 1
+ 55 11516
= 12697 12698
spec 10697 11191 10698
spec 12699 12504 12700
subst 12509 12549 12511 12696 12701
subst 12509 12511 12498 12546 12702
* 12503 402
* 12506 12486
= 12705 12697
= 12486 1
+ 12495 51
+ 1 11167
= 12523 12709
spec 15 12495 1437
spec 12710 51 12711
s 12495
+ 11167 51
= 1 12714
= 12714 1
+ 12495 0
s 12717
+ 11167 0
s 12719
= 12720 193
add0 12495
law 12722
refl 12718
law 12724
subst 12721 12717 12495 12723 12725
addS 12495 0
law 12727
subst 12716 12718 12713 12726 12728
refl 12708
law 12730
subst 12715 12708 12713 12729 12731
= 12486 193
refl 402
law 12734
subst 12733 70 12495 12619 12735
subst 12707 12713 12708 12732 12736
subst 12707 12708 12504 12712 12737
refl 12704
law 12739
subst 12706 402 12504 12738 12740
* 1 12486
= 12500 12742
= 12499 1
+ 11191 51
spec 12561 51 12562
s 11191
+ 11169 51
= 1 12748
= 12748 1
+ 11191 0
s 12751
+ 11169 0
s 12753
= 12754 193
add0 11191
law 12756
refl 12752
law 12758
subst 12755 12751 11191 12757 12759
addS 11191 0
law 12761
subst 12750 12752 12747 12760 12762
refl 12745
law 12764
subst 12749 12745 12747 12763 12765
= 12499 193
spec 12617 5 12618
refl 407
law 12769
subst 12767 69 11191 12768 12770
subst 12744 12747 12745 12766 12771
subst 12744 12745 12503 12746 12772
refl 408
law 12774
subst 12743 407 12503 12773 12775
subst 12502 12704 12505 12741 12776
subst 12502 12505 12498 12703 12777
subst 12501 408 12498 12778 12775
+ 12497 51
+ 11167 11169
+ 12512 12781
+ 12782 51
= 12783 1
+ 51 12496
+ 12494 12785
+ 12512 216
+ 51 12521
= 12787 12788
* 17 11197
+ 12790 8
+ 12790 1
+ 5 12792
= 12791 12793
all 12794
spec 34 12494 1437
spec 12795 51 12796
spec 12789 12496 12797
+ 12496 51
+ 12494 12799
+ 12781 51
+ 12512 12801
= 12802 12521
= 12801 1
+ 12495 12503
+ 11167 216
= 12806 12538
spec 12530 51 12531
spec 12807 11191 12808
+ 12495 12745
+ 11167 12748
= 12811 12523
refl 12810
law 12813
subst 12812 12745 12503 12746 12814
+ 12781 1
+ 11167 12559
= 12816 12817
+ 11192 5
+ 12819 1
= 12820 12526
all 12821
spec 23 12495 1437
spec 12822 11191 12823
spec 12818 51 12824
subst 12804 12810 12805 12815 12825
subst 12804 12805 12785 12809 12826
refl 12800
law 12828
subst 12803 12799 12785 12827 12829
+ 12782 1
+ 12512 12816
= 12831 12832
+ 12790 5
+ 12834 1
= 12835 12791
all 12836
spec 23 12494 1437
spec 12837 12496 12838
spec 12833 51 12839
subst 12784 12800 12786 12830 12840
subst 12784 12786 12498 12798 12841
s 12497
= 1 12783
+ 12497 0
s 12845
+ 12782 0
s 12847
= 12848 193
add0 12497
law 12850
refl 12846
law 12852
subst 12849 12845 12497 12851 12853
addS 12497 0
law 12855
subst 12784 12846 12843 12854 12856
refl 12780
law 12858
subst 12844 12780 12843 12857 12859
= 12490 193
= 12489 1
* 1 11191
+ 12863 5
+ 1 12864
* 17 12865
* 5 11169
+ 12867 17
+ 5 12868
* 112 12869
= 12870 1
* 17 12864
+ 70 12872
* 112 12868
+ 148 12874
= 12875 1
+ 12495 12872
+ 11167 12874
= 12878 12523
= 12874 1
* 17 12863
+ 12881 69
* 112 12867
+ 12883 348
= 12884 1
+ 12494 69
+ 12512 348
= 12887 12521
refl 12886
law 12889
subst 12888 69 11191 12768 12890
+ 1 348
= 12884 12892
= 12883 1
* 17 11191
* 1 12895
* 5 11885
= 12897 59
= 11885 1
* 11191 17
spec 12633 17 12634
* 69 17
= 11891 11685
refl 12902
law 12904
subst 12903 69 11191 12768 12905
= 1 11891
* 348 1
* 112 70
= 12908 12909
spec 11428 5 11429
spec 12910 17 12911
subst 12907 12902 12895 12912 12905
subst 12899 12902 12900 12906 12913
subst 12899 12900 12493 12901 12914
refl 12896
law 12916
subst 12898 12895 12493 12915 12917
* 12495 11191
spec 12611 11191 12612
* 70 11191
* 148 11169
= 12922 11170
refl 12921
law 12924
subst 12923 70 12495 12619 12925
= 1 12922
spec 12594 11191 12624
subst 12927 12921 12881 12928 12925
subst 12894 12921 12919 12926 12929
subst 12894 12919 12896 12920 12930
subst 12894 12896 12494 12918 12931
refl 12882
law 12933
subst 12893 12881 12494 12932 12934
subst 12885 12886 12510 12891 12935
+ 12867 1
* 112 12937
+ 12883 238
= 12938 12939
spec 11395 12863 11396
spec 12940 5 12941
subst 12880 12882 12510 12936 12942
refl 12877
law 12944
subst 12879 12872 12510 12943 12945
+ 1 12874
= 12875 12947
refl 12873
law 12949
subst 12948 70 12495 12619 12950
subst 12876 12877 12516 12946 12951
spec 11395 1 11396
spec 10542 12864 12953
subst 12871 12873 12516 12952 12954
subst 12871 12516 12497 12533 12955
= 12489 238
= 12488 1
+ 12864 1
+ 12868 5
= 12960 1
+ 12863 13
+ 12867 8
+ 5 12937
= 12963 12964
* 17 11194
+ 12966 8
+ 12966 1
+ 5 12968
= 12967 12969
all 12970
spec 34 12863 1437
spec 12971 1 12972
spec 12965 5 12973
+ 12863 8
+ 12867 18
= 12976 12937
refl 12975
law 12978
subst 12977 8 13 10742 12979
+ 12868 1
+ 12867 25
= 12981 12982
+ 12966 5
+ 12984 1
= 12985 12967
all 12986
spec 23 12863 1437
spec 12987 5 12988
spec 12983 1 12989
subst 12961 12975 12962 12980 12990
subst 12961 12962 12865 12974 12991
= 12488 13
= 12487 1
* 5 12504
* 17 12507
= 12996 1
+ 5 12863
spec 9888 12863 9889
* 5 12495
+ 10526 13000
* 17 11167
+ 10529 13002
= 13003 1
+ 5 13000
+ 17 13002
= 13006 25
= 13002 1
* 64 17
spec 11498 17 11499
* 59 17
* 69 112
= 13012 11685
refl 13011
law 13014
subst 13013 59 64 12587 13015
= 1 13012
spec 84 17 12597
subst 13017 13011 13000 13018 13015
subst 13008 13011 13009 13016 13019
subst 13008 13009 12863 13010 13020
refl 13005
law 13022
subst 13007 13000 12863 13021 13023
+ 1 13002
= 13003 13025
refl 13001
law 13027
subst 13026 10526 5 10552 13028
subst 13004 13005 12998 13024 13029
spec 10559 12495 10560
subst 12997 13001 12998 13030 13031
subst 12997 12998 12864 12999 13032
= 12487 70
refl 403
law 13035
subst 13034 402 12504 12738 13036
subst 12994 12995 12864 13033 13037
refl 404
law 13039
subst 12993 403 12864 13038 13040
subst 12958 12959 12865 12992 13041
refl 405
law 13043
subst 12957 404 12865 13042 13044
subst 12862 12866 12497 12956 13045
refl 406
law 13047
subst 12861 405 12497 13046 13048
subst 12491 12843 12780 12860 13049
subst 12491 12780 12498 12842 13050
subst 12491 12498 408 12779 13051
gen 13052
gen 13053
gen 13054
mp 412 12485 13055
intro 13056
* 957 5
* 3957 1
s 13059
= 13058 13060
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
= 58 364
imp 13068 89
all 13069
spec 8729 193 1437
spec 220 1 1437
mp 220 13071 13072
imp 635 186
imp 6019 13074
spec 4289 17 4290
spec 13075 112 13076
+ 193 5
= 13078 17
spec 421 5 1437
+ 6 17
= 13081 1
+ 51 13
+ 168 5
= 1 13084
= 13084 1
+ 51 17
+ 13087 5
= 13088 1
+ 51 18
= 13090 216
refl 12028
law 13092
subst 13091 8 13 10742 13093
+ 13087 1
+ 51 25
= 13095 13096
spec 12542 5 12543
spec 13097 1 13098
subst 13089 12028 13083 13094 13099
= 13084 13
= 168 1
+ 5 51
spec 9888 51 9889
+ 17 51
= 1 13105
= 13105 1
+ 17 0
s 13108
= 13109 193
add0 5
law 13111
refl 3782
law 13113
subst 13110 3781 5 13112 13114
addS 5 0
law 13116
subst 13107 3782 6 13115 13117
refl 13103
law 13119
subst 13106 13103 6 13118 13120
subst 13102 13103 10693 13104 13121
refl 7
law 13123
subst 13101 6 10693 13122 13124
subst 13086 12540 13083 13100 13125
subst 13085 7 13083 13126 13124
+ 216 5
spec 12542 1 12543
spec 12541 5 13129
= 13081 42
= 6 1
+ 1 51
spec 15 1 1437
spec 14 51 13134
= 1 13103
= 13103 1
s 3769
= 3782 193
add0 1
law 13140
refl 13138
law 13142
subst 13139 3769 1 13141 13143
addS 1 0
law 13145
subst 13137 13138 193 13144 13146
refl 13133
law 13148
subst 13136 13133 193 13147 13149
subst 13132 13133 216 13135 13150
refl 13078
law 13152
subst 13131 193 216 13151 13153
subst 13082 13128 13083 13130 13154
subst 13082 13083 7 13127 13155
subst 13082 7 17 1437 13156
mp 13079 13080 13157
intro 13158
mp 423 13077 13159
mp 862 13160 1437
mp 879 13073 13161
* 8876 5
s 12408
= 13163 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
* 957 1
* 956 956
* 956 13173
s 13174
= 13172 13175
imp 13176 89
all 13177
= 216 956
imp 13179 89
all 13180
imp 13181 89
spec 346 380 1437
= 216 568
imp 13184 89
all 13185
imp 13186 89
imp 229 13187
imp 10071 13188
spec 236 168 1437
spec 13189 364 13190
mp 10067 13191 10102
mp 8776 13192 1437
mp 13182 13183 13193
* 7855 5
s 12393
= 13195 13196
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
* 561 8875
* 6059 13204
+ 13205 5
* 8876 13206
= 13207 13164
imp 13208 89
all 13209
imp 13210 89
* 283 5
* 283 956
* 13212 13213
+ 13214 1
spec 13201 13215 1437
* 957 13215
* 3957 13214
s 13218
= 13217 13219
spec 13209 13214 1437
= 13207 1
* 957 13214
+ 13223 13172
* 8876 13205
+ 13225 13163
= 13226 1
+ 13223 13175
* 8875 8875
* 8875 13229
s 13230
+ 13225 13231
= 13232 1
* 513 13214
s 13234
+ 13223 13235
* 758 13205
s 13237
+ 13225 13238
= 13239 1
+ 957 513
* 13241 13214
s 13242
+ 8876 758
* 13244 13205
s 13245
* 1 13205
s 13247
= 13246 13248
= 1 4006
= 4006 1
+ 283 168
* 13252 512
s 13253
+ 561 283
* 13255 519
s 13256
= 13257 1
+ 956 513
s 13259
= 1 13244
+ 8876 1
+ 8875 1
s 13263
= 13262 13264
spec 11 956 1437
spec 13265 513 13266
refl 13241
law 13268
subst 13261 13241 13260 13267 13269
= 13257 193
* 13255 1
+ 571 288
= 13272 13273
+ 563 5
* 13275 1
+ 9350 59
= 13276 13277
all 13278
spec 80 283 1437
spec 13279 168 13280
spec 13274 512 13281
refl 13254
law 13283
subst 13271 13253 13259 13282 13284
subst 13258 13260 13241 13270 13285
* 1 519
s 13287
= 4006 13288
+ 283 17
s 13290
= 1 13255
addS 283 17
law 13293
refl 13252
law 13295
subst 13292 13252 13291 13294 13296
= 563 193
+ 561 112
= 1 13299
refl 13290
law 13301
subst 13300 13290 127 1437 13302
refl 561
law 13304
subst 13298 127 13290 13303 13305
subst 10705 13291 13252 13297 13306
refl 3957
law 13308
subst 13289 561 13252 13307 13309
subst 13251 13254 13241 13286 13310
subst 13250 3957 13241 13311 13309
refl 13243
law 13313
subst 13249 13241 3957 13312 13314
+ 13223 13234
s 13316
+ 13225 13237
s 13318
= 13319 193
= 1 13245
* 13244 1
* 8876 1
* 758 1
+ 13323 13324
= 13322 13325
+ 7855 5
* 13327 1
* 7855 1
+ 13329 59
= 13328 13330
all 13331
spec 80 957 1437
spec 13332 513 13333
spec 13326 13214 13334
refl 13242
law 13336
subst 13321 13242 13316 13335 13337
refl 13317
law 13339
subst 13320 13316 13242 13338 13340
addS 13223 13234
law 13342
subst 13240 13317 13243 13341 13343
subst 13240 13243 13219 13315 13344
+ 13225 193
= 13232 13346
= 1 13237
= 13237 1
* 168 13212
* 512 13213
* 13350 13351
* 519 13204
* 1 13353
= 13354 13230
* 283 6059
= 1 13356
= 13356 1
* 168 5
* 283 13359
* 283 17
* 561 13361
= 13362 571
refl 13360
law 13364
subst 13363 13359 512 1437 13365
+ 12867 11167
+ 11191 13367
+ 5 13368
= 1 13362
= 13362 1
+ 5 11191
* 11336 13372
* 10675 11174
= 13374 1
+ 13372 13367
+ 11174 1
+ 17 12559
= 13377 13378
spec 10434 11191 10435
spec 13379 13367 13380
* 51 13372
* 112 13372
+ 13382 13383
* 51 11174
* 127 11174
+ 13385 13386
= 13387 1
+ 13372 13383
+ 11174 13386
= 13390 13377
= 13386 1
+ 11167 12867
+ 1 11192
= 12527 13394
spec 15 11167 1437
spec 13395 12867 13396
* 112 11191
+ 148 13398
* 127 11169
+ 146 13400
= 13401 1
+ 11167 13398
+ 11192 13400
= 13404 12527
= 13400 1
* 5 348
* 17 11162
= 13408 70
refl 13407
law 13410
subst 13409 348 11169 11590 13411
* 11167 17
* 11192 1
* 17 11038
= 13414 13415
spec 12595 112 12596
spec 13416 17 13417
* 148 17
* 146 112
= 13420 11685
refl 13419
law 13422
subst 13421 148 11167 11926 13423
= 1 13420
* 146 1
* 127 70
= 13426 13427
spec 11901 5 11902
spec 13428 17 13429
subst 13425 13419 13398 13430 13423
subst 13406 13419 13413 13424 13431
subst 13406 13413 13407 13418 13432
subst 13406 13407 12867 13412 13433
refl 13403
law 13435
subst 13405 13398 12867 13434 13436
+ 1 13400
= 13401 13438
refl 13399
law 13440
subst 13439 148 11167 11926 13441
subst 13402 13403 13393 13437 13442
* 127 25
+ 146 11038
= 13444 13445
* 364 8
+ 11040 10690
= 13447 13448
all 13449
spec 74 112 1437
spec 13450 5 13451
spec 13446 11191 13452
subst 13392 13399 13393 13443 13453
subst 13392 13393 13367 13397 13454
refl 13389
law 13456
subst 13391 13383 13367 13455 13457
+ 1 13386
= 13387 13459
= 13385 1
* 51 11191
+ 11000 13462
+ 1376 11972
= 13464 1
+ 5 13462
+ 17 11972
= 13467 25
spec 56 11191 1437
refl 13466
law 13470
subst 13468 13462 11191 13469 13471
+ 1 11972
= 13464 13473
refl 13463
law 13475
subst 13474 11000 5 11986 13476
subst 13465 13466 13372 13472 13477
spec 11993 11191 11999
subst 13461 13463 13372 13478 13479
refl 13384
law 13481
subst 13460 13382 13372 13480 13482
subst 13388 13389 13376 13458 13483
spec 12094 13372 12095
subst 13375 13384 13376 13484 13485
subst 13375 13376 13369 13381 13486
* 11336 13359
* 10675 13361
= 13489 12092
= 13361 1
* 13087 5
* 11336 17
= 13493 1
+ 11000 69
+ 1376 348
= 13496 1
+ 5 69
+ 17 348
= 13499 25
refl 13498
law 13501
subst 13500 69 11191 12768 13502
= 13496 12892
refl 13495
law 13505
subst 13504 11000 5 11986 13506
subst 13497 13498 13372 13503 13507
= 12073 12076
spec 10697 17 10698
spec 13509 5 13510
subst 13494 13495 13372 13508 13511
= 13361 12495
= 283 1
spec 8476 51 8477
= 1 11544
= 11544 1
= 11549 193
add0 17
law 13519
refl 13109
law 13521
subst 13518 13108 17 13520 13522
addS 17 0
law 13524
subst 13517 13109 168 13523 13525
refl 13105
law 13527
subst 13516 13105 168 13526 13528
subst 13514 13105 13087 13515 13529
refl 13359
law 13531
subst 13513 168 13087 13530 13532
subst 13491 13492 13372 13512 13533
refl 13488
law 13535
subst 13490 13359 13372 13534 13536
* 1 13361
= 13362 13538
subst 13539 283 11336 11562 13365
subst 13371 13488 13373 13537 13540
subst 13371 13373 13369 13487 13541
subst 13370 13360 13369 13542 13365
+ 5 11167
* 13087 13544
+ 17 11192
* 11336 13546
= 13547 1
+ 11191 12867
+ 13544 13549
+ 11169 12966
+ 13546 13551
= 13552 1
+ 11167 13549
+ 5 13554
+ 11192 13551
+ 17 13556
= 13557 25
= 13556 1
+ 11191 13393
+ 11192 12966
+ 11169 13561
= 13562 12559
refl 13560
law 13564
subst 13563 13393 13367 13397 13565
+ 11192 12559
+ 11169 12527
= 13567 13568
+ 11307 8
+ 11307 1
+ 5 13571
= 13570 13572
all 13573
spec 34 11167 1437
spec 13574 11191 13575
spec 13569 12867 13576
subst 13559 13560 13368 13566 13577
refl 13555
law 13579
subst 13558 13554 13368 13578 13580
+ 13546 1
+ 17 12527
= 13582 13583
spec 10434 11167 10435
spec 13584 13549 13585
subst 13553 13555 13369 13581 13586
* 51 13544
* 17 13544
+ 13588 13589
* 51 13546
* 112 13546
+ 13591 13592
= 13593 1
+ 13544 13589
+ 13546 13592
= 13596 13582
= 13592 1
+ 69 13002
* 112 11192
+ 348 13600
= 13601 1
+ 11191 13002
+ 11169 13600
= 13604 12559
= 13600 1
* 11191 112
spec 12633 112 12634
* 348 127
= 13609 11030
refl 13012
law 13611
subst 13610 69 11191 12768 13612
= 1 13609
spec 12910 112 12911
subst 13614 13012 13002 13615 13612
subst 13606 13012 13607 13613 13616
subst 13606 13607 12867 13608 13617
refl 13603
law 13619
subst 13605 13002 12867 13618 13620
+ 1 13600
= 13601 13622
refl 13599
law 13624
subst 13623 69 11191 12768 13625
subst 13602 13603 13549 13621 13626
* 112 25
+ 348 238
= 13628 13629
spec 11395 5 11396
spec 13630 11167 13631
subst 13598 13599 13549 13627 13632
refl 13595
law 13634
subst 13597 13589 13549 13633 13635
+ 1 13592
= 13593 13637
= 13591 1
+ 11000 12670
* 51 11192
+ 1376 13641
= 13642 1
+ 5 12670
+ 17 13641
= 13645 25
spec 56 11167 1437
refl 13644
law 13648
subst 13646 12670 11167 13647 13649
+ 1 13641
= 13642 13651
refl 13640
law 13653
subst 13652 11000 5 11986 13654
subst 13643 13644 13544 13650 13655
spec 11993 11167 11999
subst 13639 13640 13544 13656 13657
refl 13590
law 13659
subst 13638 13588 13544 13658 13660
subst 13594 13595 13550 13636 13661
spec 13509 13544 13510
subst 13548 13590 13550 13662 13663
subst 13548 13550 13369 13587 13664
* 13087 13212
* 11336 6059
= 13667 12073
= 6059 1
* 11336 5
* 10675 17
= 13671 1
+ 11000 148
+ 1376 146
= 13674 1
+ 5 148
+ 17 146
= 13677 25
refl 13676
law 13679
subst 13678 148 11167 11926 13680
+ 1 146
= 13674 13682
refl 13673
law 13684
subst 13683 11000 5 11986 13685
subst 13675 13676 13544 13681 13686
spec 12094 5 12095
subst 13672 13673 13544 13687 13688
= 6059 12495
refl 13212
law 13691
subst 13690 283 11336 11562 13692
subst 13669 13670 13544 13689 13693
refl 13666
law 13695
subst 13668 13212 13544 13694 13696
* 1 6059
= 13356 13698
refl 13350
law 13700
subst 13699 168 13087 13530 13701
subst 13358 13666 13545 13697 13702
subst 13358 13545 13369 13665 13703
subst 13358 13369 13360 13543 13704
subst 13358 13360 956 13366 13705
subst 13357 13350 956 13706 13701
* 8875 1
= 13708 13230
= 1 13353
= 13353 1
* 512 283
* 13712 956
* 519 561
* 13714 8875
* 1 8875
= 13715 13716
* 519 1
= 13718 13287
spec 66 512 1437
spec 13719 283 13720
refl 13713
law 13722
subst 13717 13712 956 13721 13723
= 1 13715
* 13714 1
* 519 571
= 13726 13727
* 690 5
* 13729 1
* 690 59
= 13730 13731
all 13732
spec 86 512 1437
spec 13733 283 13734
spec 13728 956 13735
subst 13725 13713 13351 13736 13723
subst 13711 13713 13173 13724 13737
refl 13351
law 13739
subst 13710 13351 13173 13738 13740
refl 13174
law 13742
subst 13709 13173 13351 13741 13743
subst 13355 956 13350 13707 13744
* 6059 1
* 758 13746
* 13356 13718
= 13747 13748
* 3941 59
* 690 1
* 568 13751
= 13750 13752
all 13753
* 9347 59
* 4936 70
= 13755 13756
all 13757
all 13758
spec 354 168 1437
spec 13759 512 13760
spec 13754 13212 13761
spec 13749 13213 13762
subst 13349 13352 13174 13745 13763
refl 13234
law 13765
subst 13348 13234 13174 13764 13766
refl 13228
law 13768
subst 13347 13174 13234 13767 13769
subst 13233 13236 13219 13345 13770
+ 13225 1
= 13226 13772
refl 13224
law 13774
subst 13773 13172 13175 1437 13775
subst 13227 13228 13219 13771 13776
+ 13205 1
* 8876 13778
+ 13225 13323
= 13779 13780
* 7855 8
+ 13195 13329
= 13782 13783
all 13784
spec 74 957 1437
spec 13785 13214 13786
spec 13781 1 13787
subst 13222 13224 13219 13777 13788
mp 13220 13221 13789
intro 13790
mp 13211 13216 13791
intro 13792
mp 13203 1437 13793
intro 13794
gen 13795
mp 13178 13194 13796
intro 13797
dne 13798
mp 13171 1437 13799
intro 13800
gen 13801
mp 13070 13162 13802
intro 13803
dne 13804
mp 13067 1437 13805
intro 13806
gen 13807
mp 378 1437 13808
intro 13809
dne 13810
intro 13811
intro 13812
intro 13813
intro 13814
gen 13815
gen 13816
gen 13817
gen 13818
mp 401 13057 13819
intro 13820
* 11162 69
= 13822 1
* 112 83
* 112 69
* 127 13825
= 13826 1
* 112 11497
* 146 148
= 1 13829
spec 13428 70 13429
refl 350
law 13832
subst 13830 350 13828 13831 13833
= 13826 11038
= 13825 1
* 17 148
= 1 13837
= 13837 1
= 13837 70
refl 11497
law 13841
subst 13840 70 12495 12619 13842
subst 13839 13000 12863 13021 13843
subst 13838 11497 12863 13844 13842
* 17 64
= 13398 1
* 1 69
= 13407 59
refl 13848
law 13850
subst 13849 69 11191 12768 13851
* 12495 5
spec 12611 5 12612
* 70 5
= 13419 12495
refl 13855
law 13857
subst 13856 70 12495 12619 13858
= 1 13419
spec 12594 5 12624
subst 13860 13855 13846 13861 13858
subst 13847 13855 13853 13859 13862
subst 13847 13853 13848 13854 13863
subst 13847 13848 12863 13852 13864
= 13825 238
refl 83
law 13867
subst 13866 59 64 12587 13868
subst 13836 13846 12863 13865 13869
subst 13836 12863 11497 13845 13870
refl 13824
law 13872
subst 13835 83 11497 13871 13873
subst 13827 13828 350 13834 13874
spec 11900 59 11903
subst 13823 13824 350 13875 13876
gen 13877
gen 13878
gen 13879
gen 13880
mp 355 13821 13881
intro 13882
spec 337 1 1437
mp 229 13884 1437
* 168 1
* 17 12492
s 13887
= 13886 13888
imp 13889 89
all 13890
imp 13891 89
s 59
* 6 13893
= 13894 341
spec 13890 13893 1437
s 64
* 193 13897
* 1 1
* 1 13899
s 13900
= 13898 13901
subst 839 5 193 1437 2023
s 6
* 6 5
s 13905
* 13904 13906
= 13907 1
+ 13899 13900
+ 13899 13909
+ 13899 13910
+ 1 13911
+ 1 13912
+ 1 13913
+ 51 13914
+ 51 13915
* 193 193
* 193 13917
s 13918
* 6 6
* 6 13920
s 13921
= 1 13922
= 13922 1
+ 13915 51
+ 339 340
+ 339 13926
+ 339 13927
+ 5 13928
+ 5 13929
+ 5 13930
+ 51 13931
+ 13932 51
= 13933 1
+ 13914 51
+ 51 13935
+ 13931 51
+ 51 13937
= 13938 216
= 13937 1
+ 51 13913
+ 1 13941
spec 12029 13913 12031
+ 13913 51
+ 1 13944
+ 13930 51
+ 5 13946
= 13947 8
= 13946 1
+ 51 13912
+ 1 13950
spec 12029 13912 12031
+ 13912 51
+ 1 13953
+ 13929 51
+ 5 13955
= 13956 8
= 13955 1
+ 51 13911
+ 1 13959
spec 12029 13911 12031
+ 13911 51
+ 1 13962
+ 13928 51
+ 5 13964
= 13965 8
= 13964 1
+ 51 13910
+ 13899 13968
+ 339 216
+ 339 1
+ 51 13971
= 13970 13972
+ 12492 8
+ 12492 1
+ 5 13975
= 13974 13976
all 13977
spec 34 13899 1437
spec 13978 51 13979
spec 13973 13910 13980
+ 13910 51
+ 13899 13982
+ 13927 51
+ 339 13984
= 13985 13971
= 13984 1
+ 51 13909
+ 13899 13988
spec 13973 13909 13980
+ 13909 51
+ 13899 13991
+ 13926 51
+ 339 13993
= 13994 13971
= 13993 1
+ 51 13900
+ 13899 13997
spec 13973 13900 13980
+ 13900 51
+ 13899 14000
+ 340 51
+ 339 14002
= 14003 13971
+ 340 1
+ 1 340
= 14005 14006
spec 15 13900 1437
spec 14007 51 14008
refl 14001
law 14010
subst 14004 14000 13997 14009 14011
+ 13926 1
+ 339 14005
= 14013 14014
+ 12492 5
+ 14016 1
= 14017 13974
all 14018
spec 23 13899 1437
spec 14019 13900 14020
spec 14015 51 14021
subst 13996 14001 13998 14012 14022
subst 13996 13998 13988 13999 14023
refl 13992
law 14025
subst 13995 13991 13988 14024 14026
+ 13927 1
+ 339 14013
= 14028 14029
spec 14019 13909 14020
spec 14030 51 14031
subst 13987 13992 13989 14027 14032
subst 13987 13989 13968 13990 14033
refl 13983
law 14035
subst 13986 13982 13968 14034 14036
+ 13928 1
+ 339 14028
= 14038 14039
spec 14019 13910 14020
spec 14040 51 14041
subst 13967 13983 13969 14037 14042
subst 13967 13969 13959 13981 14043
refl 13963
law 14045
subst 13966 13962 13959 14044 14046
+ 13929 1
+ 5 14038
= 14048 14049
spec 22 13911 2612
spec 14050 51 14051
subst 13958 13963 13960 14047 14052
subst 13958 13960 13950 13961 14053
refl 13954
law 14055
subst 13957 13953 13950 14054 14056
+ 13930 1
+ 5 14048
= 14058 14059
spec 22 13912 2612
spec 14060 51 14061
subst 13949 13954 13951 14057 14062
subst 13949 13951 13941 13952 14063
refl 13945
law 14065
subst 13948 13944 13941 14064 14066
+ 13931 1
+ 5 14058
= 14068 14069
spec 22 13913 2612
spec 14070 51 14071
subst 13940 13945 13942 14067 14072
subst 13940 13942 13915 13943 14073
refl 13936
law 14075
subst 13939 13935 13915 14074 14076
+ 13932 1
+ 51 14068
= 14078 14079
spec 12542 13914 12543
spec 14080 51 14081
subst 13934 13936 13916 14077 14082
s 13915
= 1 13933
+ 13915 0
s 14086
+ 13932 0
s 14088
= 14089 193
add0 13915
law 14091
refl 14087
law 14093
subst 14090 14086 13915 14092 14094
addS 13915 0
law 14096
subst 13934 14087 14084 14095 14097
refl 13925
law 14099
subst 14085 13925 14084 14098 14100
= 13922 193
= 13921 1
+ 1 13899
+ 1 14104
+ 51 14105
* 216 14106
+ 5 339
+ 5 14108
+ 51 14109
* 10693 14110
= 14111 1
+ 1 13910
+ 14106 14113
+ 5 13927
+ 14110 14115
= 14116 1
+ 14105 14113
+ 51 14118
+ 14109 14115
+ 51 14120
= 14121 216
= 14120 1
+ 14104 14113
+ 1 14124
+ 14108 14115
+ 5 14126
= 14127 8
= 14126 1
+ 13899 14113
+ 1 14130
+ 339 14115
+ 5 14132
= 14133 8
+ 339 8
+ 5 13971
= 14135 14136
spec 13978 1 13979
spec 14137 13910 14138
refl 14131
law 14140
subst 14134 14130 13912 14139 14141
+ 14108 1
= 14143 14136
spec 22 13899 2612
spec 14144 14113 14145
subst 14129 14131 13913 14142 14146
refl 14125
law 14148
subst 14128 14124 13913 14147 14149
+ 14109 1
+ 5 14143
= 14151 14152
spec 22 14104 2612
spec 14153 14113 14154
subst 14123 14125 13914 14150 14155
refl 14119
law 14157
subst 14122 14118 13914 14156 14158
+ 14110 1
+ 51 14151
= 14160 14161
spec 12542 14105 12543
spec 14162 14113 14163
subst 14117 14119 13915 14159 14164
* 51 14106
* 1 14106
+ 14166 14167
* 51 14110
* 5 14110
+ 14169 14170
= 14171 1
+ 14106 14167
+ 14110 14170
= 14174 14160
= 14170 1
* 1 14105
+ 52 14177
* 5 14109
+ 10526 14179
= 14180 1
+ 1 14177
+ 5 14179
= 14183 8
= 14179 1
* 1 14104
+ 13899 14186
* 5 14108
+ 339 14188
= 14189 13971
* 5 8
+ 339 59
= 14191 14192
spec 73 1 10580
spec 14193 13899 14194
refl 14187
law 14196
subst 14190 14186 13909 14195 14197
spec 14193 14104 14194
subst 14185 14187 13910 14198 14199
refl 14182
law 14201
subst 14184 14177 13910 14200 14202
+ 1 14179
= 14180 14204
refl 14178
law 14206
subst 14205 52 1 10588 14207
subst 14181 14182 14113 14203 14208
spec 10595 14105 10596
subst 14176 14178 14113 14209 14210
refl 14173
law 14212
subst 14175 14167 14113 14211 14213
+ 1 14170
= 14171 14215
= 14169 1
* 51 14105
+ 12667 14218
* 51 14109
+ 12667 14220
= 14221 1
+ 51 14218
+ 51 14220
= 14224 216
= 14220 1
* 51 14104
+ 55 14227
* 51 14108
+ 11000 14229
= 14230 1
+ 1 14227
+ 5 14229
= 14233 8
= 14229 1
* 51 13899
+ 55 14236
* 51 339
+ 11000 14238
= 14239 1
+ 1 14236
+ 5 14238
= 14242 8
spec 56 13899 1437
refl 14241
law 14245
subst 14243 14236 13899 14244 14246
+ 1 14238
= 14239 14248
refl 14237
law 14250
subst 14249 55 1 11097 14251
subst 14240 14241 14104 14247 14252
spec 11997 1 11998
spec 11996 13899 14254
subst 14235 14237 14104 14253 14255
refl 14232
law 14257
subst 14234 14227 14104 14256 14258
+ 1 14229
= 14230 14260
refl 14228
law 14262
subst 14261 55 1 11097 14263
subst 14231 14232 14105 14259 14264
spec 11996 14104 14254
subst 14226 14228 14105 14265 14266
refl 14223
law 14268
subst 14225 14218 14105 14267 14269
+ 1 14220
= 14221 14271
refl 14219
law 14273
subst 14272 12667 51 12682 14274
subst 14222 14223 14106 14270 14275
spec 12689 14105 12690
subst 14217 14219 14106 14276 14277
refl 14168
law 14279
subst 14216 14166 14106 14278 14280
subst 14172 14173 14114 14214 14281
spec 10697 1 10698
spec 10696 14106 14283
subst 14112 14168 14114 14282 14284
subst 14112 14114 13915 14165 14285
* 216 13917
* 10693 13920
= 14288 10694
= 13920 1
* 216 216
* 10693 10693
= 14292 1
+ 216 14104
spec 12541 14104 13129
* 1 216
+ 12687 14296
* 51 10693
* 5 10693
+ 14298 14299
= 14300 1
+ 216 14296
+ 10693 14299
= 14303 12540
= 14299 1
+ 52 13899
+ 10526 339
+ 1 339
= 14307 14308
refl 14306
law 14310
subst 14309 52 1 10588 14311
spec 10595 1 10596
subst 14305 14306 14104 14312 14313
refl 14302
law 14315
subst 14304 14296 14104 14314 14316
+ 1 14299
= 14300 14318
= 14298 1
+ 12667 11000
= 14321 1
+ 51 55
+ 51 11000
= 14324 216
refl 14323
law 14326
subst 14325 55 1 11097 14327
+ 1 11000
= 14321 14329
refl 12688
law 14331
subst 14330 12667 51 12682 14332
subst 14322 14323 216 14328 14333
spec 12689 1 12690
subst 14320 12688 216 14334 14335
refl 14297
law 14337
subst 14319 12687 216 14336 14338
subst 14301 14302 14294 14317 14339
spec 10696 216 14283
subst 14293 14297 14294 14340 14341
subst 14293 14294 14106 14295 14342
* 216 193
* 10693 6
= 14345 10694
refl 14344
law 14347
subst 14346 193 216 13151 14348
* 1 6
= 13920 14350
refl 13917
law 14352
subst 14351 193 216 13151 14353
subst 14290 14344 14291 14349 14354
subst 14290 14291 14106 14343 14355
refl 14287
law 14357
subst 14289 13917 14106 14356 14358
* 1 13920
= 13921 14360
refl 13918
law 14362
subst 14361 193 216 13151 14363
subst 14103 14287 14107 14359 14364
subst 14103 14107 13915 14286 14365
refl 13919
law 14367
subst 14102 13918 13915 14366 14368
subst 13924 14084 13925 14101 14369
subst 13924 13925 13916 14083 14370
subst 13923 13919 13916 14371 14368
+ 51 216
+ 51 14104
* 14373 14374
+ 51 10693
+ 51 14108
* 14376 14377
= 14378 1
+ 1 14113
+ 51 14380
+ 14374 14381
+ 5 14115
+ 51 14383
+ 14377 14384
= 14385 1
+ 14104 14381
+ 51 14387
+ 14108 14384
+ 51 14389
= 14390 216
= 14389 1
+ 13899 14381
+ 1 14393
+ 339 14384
+ 5 14395
= 14396 8
= 14395 1
+ 13899 14380
+ 51 14399
+ 339 14383
+ 51 14401
= 14402 216
= 14401 1
spec 14137 14113 14138
subst 14404 14131 13913 14142 14405
refl 14400
law 14407
subst 14403 14399 13913 14406 14408
spec 13973 14380 13980
subst 14398 14400 13941 14409 14410
refl 14394
law 14412
subst 14397 14393 13941 14411 14413
spec 14144 14381 14145
subst 14392 14394 13942 14414 14415
subst 14392 13942 13915 13943 14416
refl 14388
law 14418
subst 14391 14387 13915 14417 14419
+ 14377 1
+ 51 14143
= 14421 14422
spec 12542 14104 12543
spec 14423 14381 14424
subst 14386 14388 13916 14420 14425
* 51 14374
* 216 14374
+ 14427 14428
* 51 14377
* 10693 14377
+ 14430 14431
= 14432 1
+ 14374 14428
+ 14377 14431
= 14435 14421
= 14431 1
+ 1 13909
+ 14374 14438
+ 5 13926
+ 14377 14440
= 14441 1
+ 14104 14438
+ 51 14443
+ 14108 14440
+ 51 14445
= 14446 216
= 14445 1
+ 13899 14438
+ 1 14449
+ 339 14440
+ 5 14451
= 14452 8
spec 14137 13909 14138
refl 14450
law 14455
subst 14453 14449 14113 14454 14456
spec 14144 14438 14145
subst 14448 14450 14380 14457 14458
refl 14444
law 14460
subst 14447 14443 14380 14459 14461
spec 14423 14438 14424
subst 14442 14444 14381 14462 14463
* 1 14374
+ 14427 14465
* 5 14377
+ 14430 14467
= 14468 1
+ 14374 14465
+ 14377 14467
= 14471 14421
= 14467 1
+ 52 14186
+ 10526 14188
= 14475 1
+ 1 14186
+ 5 14188
= 14478 8
refl 14477
law 14480
subst 14479 14186 13909 14195 14481
+ 1 14188
= 14475 14483
refl 14474
law 14485
subst 14484 52 1 10588 14486
subst 14476 14477 14438 14482 14487
spec 10595 14104 10596
subst 14473 14474 14438 14488 14489
refl 14470
law 14491
subst 14472 14465 14438 14490 14492
+ 1 14467
= 14468 14494
= 14430 1
+ 12667 14227
+ 12667 14229
= 14498 1
+ 51 14227
+ 51 14229
= 14501 216
refl 14500
law 14503
subst 14502 14227 14104 14256 14504
= 14498 14260
refl 14497
law 14507
subst 14506 12667 51 12682 14508
subst 14499 14500 14374 14505 14509
spec 12689 14104 12690
subst 14496 14497 14374 14510 14511
refl 14466
law 14513
subst 14495 14427 14374 14512 14514
subst 14469 14470 14439 14493 14515
spec 10696 14374 14283
subst 14437 14466 14439 14516 14517
subst 14437 14439 14381 14464 14518
refl 14434
law 14520
subst 14436 14428 14381 14519 14521
+ 1 14431
= 14432 14523
refl 14429
law 14525
subst 14524 14427 14374 14512 14526
subst 14433 14434 14382 14522 14527
* 14376 1
+ 55 10694
= 14529 14530
spec 10697 216 10698
spec 14531 14374 14532
subst 14379 14429 14382 14528 14533
subst 14379 14382 13916 14426 14534
* 193 1
s 14536
* 14373 14537
* 14376 13906
= 14539 14529
= 13906 1
+ 14104 51
+ 14108 51
= 14543 1
+ 51 13899
+ 1 14545
spec 12029 13899 12031
+ 13899 51
+ 1 14548
+ 339 51
+ 5 14550
= 14551 8
= 13971 14308
spec 15 13899 1437
spec 14553 51 14554
refl 14549
law 14556
subst 14552 14548 14545 14555 14557
spec 14144 51 14145
subst 14544 14549 14546 14558 14559
subst 14544 14546 14374 14547 14560
s 14104
= 1 14543
+ 14104 0
s 14564
+ 14108 0
s 14566
= 14567 193
add0 14104
law 14569
refl 14565
law 14571
subst 14568 14564 14104 14570 14572
addS 14104 0
law 14574
subst 14544 14565 14562 14573 14575
refl 14542
law 14577
subst 14563 14542 14562 14576 14578
= 13906 193
= 13905 1
* 216 1
* 10693 5
= 14583 1
+ 55 13899
+ 11000 339
= 14586 14308
refl 14585
law 14588
subst 14587 55 1 11097 14589
spec 10696 1 14283
subst 14584 14585 14104 14590 14591
= 13905 64
refl 14536
law 14594
subst 14593 193 216 13151 14595
subst 14581 14582 14104 14592 14596
refl 14537
law 14598
subst 14580 14536 14104 14597 14599
subst 14541 14562 14542 14579 14600
subst 14541 14542 14374 14561 14601
refl 14538
law 14603
subst 14540 14537 14374 14602 14604
* 1 13906
= 13907 14606
s 193
= 13904 1
+ 216 51
+ 10693 51
= 14611 1
+ 51 13133
+ 51 13103
= 14614 216
refl 14613
law 14616
subst 14615 13133 216 13135 14617
spec 12541 51 13129
subst 14612 14613 14373 14618 14619
s 216
= 1 14611
+ 216 0
s 14623
+ 10693 0
s 14625
= 14626 193
add0 216
law 14628
refl 14624
law 14630
subst 14627 14623 216 14629 14631
addS 216 0
law 14633
subst 14612 14624 14621 14632 14634
refl 14610
law 14636
subst 14622 14610 14621 14635 14637
= 13904 193
refl 14608
law 14640
subst 14639 193 216 13151 14641
subst 14609 14621 14610 14638 14642
subst 14609 14610 14373 14620 14643
* 14608 14537
refl 14645
law 14646
subst 14607 14608 14373 14644 14647
subst 13908 14538 14375 14605 14648
subst 13908 14375 13916 14535 14649
subst 13908 13916 13919 14372 14650
subst 13902 193 5 13903 14651
mp 13895 13896 14652
intro 14653
mp 13892 1437 14654
intro 14655
gen 14656
mp 196 13885 14657
intro 14658
dne 14659
intro 14660
gen 14661
mp 347 13883 14662
intro 14663
spec 198 1 1437
imp 229 5795
spec 189 0 1437
spec 14666 1 14667
mp 229 14668 1437
mp 5794 14669 3775
intro 14670
mp 192 14665 14671
intro 14672
gen 14673
mp 338 14664 14674
intro 14675
imp 316 89
all 14677
= 9166 17
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
imp 616 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
* 193 5
spec 300 14689 1437
spec 14688 17 14690
imp 624 89
all 14692
imp 14693 89
spec 14692 1 1437
imp 9173 624
* 381 1
+ 14697 5
= 14698 512
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 1680 14703
imp 14704 89
imp 14705 1689
all 14706
= 309 519
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 307 14712
imp 14713 89
= 519 318
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 307 14719
imp 14720 89
imp 14714 14721
all 14722
all 14723
spec 329 112 1437
spec 14724 17 14725
spec 14707 5 14726
spec 14696 1 14727
mp 316 14728 1437
mp 325 14695 14729
intro 14730
mp 14694 1437 14731
intro 14732
gen 14733
mp 14678 14691 14734
intro 14735
dne 14736
gen 14737
gen 14738
gen 14739
mp 336 14676 14740
intro 14741
mp 315 1437 9293
intro 14743
dne 14744
mp 307 1437 14745
mp 313 1437 1437
intro 14747
intro 14748
mp 315 1437 14749
intro 14750
dne 14751
spec 464 1 1437
= 1 9306
subst 14754 309 127 1437 9314
subst 2769 309 318 9315 14755
mp 319 14753 14756
intro 14757
mp 466 1437 14758
intro 14759
gen 14760
mp 312 14752 14761
intro 14762
dne 14763
mp 322 14746 14764
intro 14765
intro 14766
gen 14767
gen 14768
gen 14769
gen 14770
mp 330 14742 14771
intro 14772
= 289 168
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 287 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 299 14783
all 14784
+ 13886 5
= 14786 0
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 4147 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
ind 299
+ 58 0
= 14798 0
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
imp 220 14803
imp 14804 89
spec 14794 0 1437
mp 220 1437 13072
* 193 0
+ 14808 0
= 14809 0
spec 14800 0 1437
* 6 0
+ 14812 0
= 14813 1
mul0 193
law 14815
add0 14808
law 14817
subst 14814 14808 0 14816 14818
mp 14810 14811 14819
intro 14820
mp 14802 14807 14821
intro 14822
mp 14805 14806 14823
intro 14824
mp 14796 14797 14825
+ 571 5
= 14827 283
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 920 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
mp 293 1437 1437
intro 14838
intro 14839
mp 295 1437 14840
intro 14841
dne 14842
+ 9350 5
= 14844 561
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
imp 6756 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
= 6 283
imp 14855 89
+ 3592 1
= 14857 561
imp 14858 89
all 14859
imp 14860 89
+ 571 168
= 14862 283
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 14861 14867
imp 14868 89
spec 14852 6 1437
imp 13102 89
+ 1186 1
= 14872 5
imp 14873 89
all 14874
imp 14875 89
imp 14871 14876
imp 4250 14877
spec 210 6 1437
spec 14878 283 14879
mp 5861 14880 1437
mp 14856 14881 1437
mp 14861 1437 14882
+ 288 6
= 14884 168
spec 14864 1 1437
+ 568 168
= 14887 1
s 289
s 9336
= 14890 193
refl 14889
law 14892
subst 14891 289 17 1437 14893
addS 288 5
law 14895
subst 14888 14889 168 14894 14896
mp 14885 14886 14897
intro 14898
mp 14866 14883 14899
intro 14900
mp 14869 14870 14901
intro 14902
mp 14854 1437 14903
intro 14904
+ 571 0
= 14906 283
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
imp 10071 14911
imp 14912 89
spec 14852 0 1437
spec 220 112 1437
mp 10071 1437 14915
* 283 193
+ 14917 0
= 14918 168
spec 14908 193 1437
+ 9764 0
= 14921 1
+ 288 283
= 9608 1
+ 64 1
+ 64 168
= 14925 14926
= 1 561
= 1 168
refl 6
law 14930
subst 14929 6 283 1437 14931
refl 283
law 14933
subst 14928 283 6 14932 14934
+ 58 6
refl 14936
law 14937
subst 14927 6 283 14935 14938
subst 14924 14884 168 14897 14939
mulS 283 1
law 14941
add0 14917
law 14943
subst 14922 14917 14923 14942 14944
subst 14922 14923 168 14940 14945
mp 14919 14920 14946
intro 14947
mp 14910 14916 14948
intro 14949
mp 14913 14914 14950
intro 14951
mp 14854 1437 14952
intro 14953
mp 14856 14905 14954
intro 14955
dne 14956
mp 14854 1437 14957
intro 14958
gen 14959
mp 292 14843 14960
intro 14961
dne 14962
intro 14963
mp 295 1437 9497
intro 14965
dne 14966
mp 287 14964 14967
mp 14837 1437 14968
intro 14969
gen 14970
mp 298 1437 14971
intro 14972
dne 14973
intro 14974
gen 14975
mp 14785 14826 14976
gen 14977
mp 301 14773 14978
intro 14979
= 8 283
imp 14981 89
all 14982
imp 14983 89
imp 14984 268
imp 229 14985
all 14986
imp 14987 272
imp 14988 89
imp 14989 89
imp 229 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 280 14995
all 14996
imp 5827 268
imp 229 14998
all 14999
imp 15000 200
imp 15001 89
imp 15002 89
imp 229 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
ind 280
= 59 168
imp 15010 89
all 15011
imp 15012 89
imp 5827 15013
imp 229 15014
all 15015
imp 102 89
imp 15016 15017
imp 15018 89
imp 15019 89
imp 220 15020
imp 15021 89
spec 15006 193 1437
= 216 0
imp 15024 89
all 15025
imp 15026 89
spec 181 0 1437
imp 108 229
imp 225 15029
all 15030
spec 125 51 1437
spec 15031 1 15032
spec 15030 0 15033
mp 229 15034 1437
mp 5827 15035 1437
mp 15027 15028 15036
intro 15037
dne 15038
intro 15039
intro 15040
gen 15041
mp 15016 1437 15042
mp 102 15043 9148
intro 15044
mp 15019 14807 15045
intro 15046
mp 15022 15023 15047
intro 15048
mp 15008 15009 15049
= 8 561
imp 15051 89
all 15052
imp 15053 89
imp 15054 268
imp 229 15055
all 15056
imp 635 89
imp 15057 15058
imp 15059 89
imp 15060 89
imp 229 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
* 5 168
= 216 15067
imp 15068 89
all 15069
imp 15070 89
* 17 283
= 59 15072
imp 15073 89
all 15074
imp 15075 89
imp 14984 15076
imp 229 15077
all 15078
= 113 15067
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
imp 15079 15084
imp 15085 89
imp 15086 89
imp 15071 15087
imp 15088 89
spec 15064 14350 1437
= 216 168
imp 15091 89
all 15092
imp 15093 89
spec 236 1 1437
spec 235 6 15095
mp 229 15096 1437
spec 220 5 1437
mp 15094 15097 15098
mp 15071 1437 15099
imp 14929 89
= 70 112
imp 15102 89
all 15103
imp 15104 89
= 70 148
imp 15106 89
all 15107
imp 15108 89
imp 15105 15109
spec 249 1 1437
spec 248 5 15111
spec 15110 168 15112
imp 363 416
imp 229 15114
spec 15115 1 1437
mp 229 15116 1437
spec 251 17 6757
spec 209 168 9862
mp 14984 15119 1437
mp 15101 15120 1437
mp 287 15118 15121
mp 264 15117 15122
mp 268 15113 15123
mp 15076 1437 15124
intro 15125
= 64 15067
spec 15074 5 1437
= 12495 15072
subst 842 1 168 1437 3774
* 1 283
= 288 15131
spec 66 168 1437
spec 15132 5 15133
subst 15129 168 1 15130 15134
mp 15127 15128 15135
intro 15136
mp 15076 1437 15137
intro 15138
mp 15101 15126 15139
intro 15140
dne 15141
intro 15142
intro 15143
gen 15144
mp 15079 1437 15145
= 8 15067
imp 15147 89
all 15148
imp 15149 89
spec 4107 1 4108
spec 10013 14350 15151
mp 121 15152 1437
spec 259 1 1437
spec 258 6 15154
mp 15094 15155 15098
mp 15150 15153 15156
mp 15083 15146 15157
intro 15158
mp 15086 15100 15159
intro 15160
mp 15089 15090 15161
intro 15162
intro 15163
mp 121 1437 1437
intro 15165
intro 15166
mp 273 1437 15167
intro 15168
dne 15169
mp 121 15164 15170
intro 15171
mp 271 1437 1437
intro 15173
intro 15174
mp 273 1437 15175
intro 15176
dne 15177
mp 271 15172 15178
intro 15179
mp 274 1437 1437
intro 15181
intro 15182
mp 276 1437 15183
intro 15184
dne 15185
mp 274 15180 15186
intro 15187
mp 276 1437 8623
intro 15189
dne 15190
mp 229 15188 15191
intro 15192
mp 277 15193 1437
mp 15066 1437 15194
intro 15195
gen 15196
mp 279 1437 15197
intro 15198
dne 15199
intro 15200
gen 15201
mp 14997 15050 15202
gen 15203
mp 282 14980 15204
intro 15205
+ 10529 1
= 15207 69
imp 15208 89
all 15209
imp 15210 89
= 25 10529
imp 15212 89
all 15213
imp 15214 89
= 113 11381
imp 15216 89
all 15217
imp 15218 89
+ 11381 1
= 15220 5
imp 15221 89
all 15222
imp 15223 89
imp 15224 121
imp 15219 15225
spec 10014 10526 10015
spec 15226 59 15227
= 5 10526
spec 9869 10526 9870
= 1 10529
refl 10526
law 15232
subst 15231 10526 5 10552 15233
mp 15229 15230 15234
mp 15215 15228 15235
= 15220 148
imp 15237 89
all 15238
imp 15239 89
imp 229 15240
imp 12198 15241
= 147 11392
imp 15243 89
all 15244
imp 15245 89
imp 108 15246
imp 10063 15247
all 15248
= 1648 112
imp 15250 89
all 15251
imp 15252 89
* 364 17
+ 15254 1
= 15255 148
imp 15256 89
all 15257
imp 15258 89
imp 108 15259
imp 15253 15260
all 15261
all 15262
spec 157 5 1437
spec 15263 5 15264
spec 15249 51 15265
spec 15242 1 15266
mp 8654 15267 8656
mp 229 15268 1437
mp 15211 15236 15269
intro 15270
gen 15271
gen 15272
mp 260 15206 15273
intro 15274
+ 13105 1
= 15276 13103
imp 15277 89
all 15278
imp 15279 89
= 11259 18
imp 15281 89
all 15282
imp 15283 89
imp 15284 10011
all 15285
spec 166 5 1437
spec 15286 1 15287
spec 164 51 15288
= 169 13103
imp 15290 89
all 15291
imp 15292 89
= 15276 168
imp 15294 89
all 15295
imp 15296 89
+ 11544 1
= 15298 283
imp 15299 89
all 15300
imp 15301 89
= 15298 5
imp 15303 89
all 15304
imp 15305 89
imp 4250 15306
imp 15302 15307
+ 10706 1
= 15309 17
imp 15310 89
all 15311
imp 15312 89
= 15309 5
imp 15314 89
all 15315
imp 15316 89
imp 108 15317
imp 15313 15318
all 15319
spec 125 13103 1437
spec 15320 6 15321
spec 15308 13133 15322
= 13103 6
imp 13107 15306
spec 110 13103 1437
spec 15325 6 15326
subst 14929 6 10693 13122 14931
subst 13107 10693 6 15328 13104
mp 15324 15327 15329
mp 15297 15323 15330
= 7 13103
imp 15332 89
all 15333
imp 15334 89
= 665 168
imp 15336 89
all 15337
imp 15338 89
imp 186 4250
imp 15339 15340
spec 4259 193 4260
spec 15341 13133 15342
mp 173 15343 1437
= 193 13133
imp 13132 186
spec 110 193 1437
spec 15346 13133 15347
subst 13136 13133 216 13135 13149
subst 13132 216 13133 15349 13151
mp 15345 15348 15350
mp 15335 15344 15351
mp 15293 15331 15352
mp 15280 15289 15353
intro 15354
gen 15355
gen 15356
mp 253 15275 15357
intro 15358
= 11038 348
imp 15360 89
all 15361
imp 15362 89
* 112 64
= 15364 69
spec 15361 64 1437
* 127 11191
= 15367 1
* 238 5
* 11392 17
= 15370 12495
refl 15369
law 15372
subst 15371 238 17 1437 15373
= 1 15370
spec 11901 1 11902
spec 11427 5 15376
subst 15375 15369 15364 15377 15373
subst 15368 15369 69 15374 15378
mp 15365 15366 15379
intro 15380
mp 15363 1437 15381
intro 15382
gen 15383
mp 241 1437 15384
intro 15385
dne 15386
intro 15387
gen 15388
gen 15389
gen 15390
mp 250 15359 15391
intro 15392
+ 12667 1
= 15394 69
imp 15395 89
all 15396
imp 15397 89
= 216 12667
imp 15399 89
all 15400
imp 15401 89
= 15394 5
imp 15403 89
all 15404
imp 15405 89
imp 15406 229
imp 15402 15407
spec 15031 12667 15032
spec 15408 59 15409
= 51 12667
= 51 1
imp 15412 229
spec 110 51 1437
spec 15413 12667 15414
= 1 12667
refl 12667
law 15417
subst 15416 12667 51 12682 15418
mp 15411 15415 15419
mp 15402 15410 15420
= 15394 148
imp 15422 89
all 15423
imp 15424 89
imp 229 15425
imp 493 15426
= 10082 11392
imp 15428 89
all 15429
imp 15430 89
imp 108 15431
imp 359 15432
all 15433
spec 10097 5 10098
spec 15434 51 15435
spec 15427 1 15436
mp 225 15437 1437
mp 229 15438 1437
mp 15398 15421 15439
intro 15440
intro 15441
gen 15442
gen 15443
mp 237 15393 15444
intro 15445
imp 97 220
spec 175 0 1437
spec 15447 1 15448
mp 97 15449 5811
gen 15450
mp 221 15446 15451
intro 15452
spec 4259 1 4260
spec 4288 5 15454
spec 4737 1 4738
mp 108 15456 1437
mp 187 15457 1437
mp 186 15455 15458
mp 204 15459 1437
mp 4241 4242 15460
intro 15461
dne 15462
intro 15463
intro 15464
gen 15465
gen 15466
mp 215 15453 15467
intro 15468
mp 192 14665 1437
spec 5016 1 1437
+ 561 5
= 15472 1
= 1 133
refl 135
law 15475
subst 15474 135 17 1437 15476
subst 891 17 135 15477 5829
= 15472 128
+ 51 1271
+ 112 193
+ 127 6
= 1 15482
= 15482 1
+ 112 216
+ 127 10693
= 15486 1
+ 51 113
+ 51 8294
= 15489 216
spec 10930 1 10931
refl 15488
law 15492
subst 15490 113 1271 15491 15493
+ 127 216
+ 51 128
= 15495 15496
spec 10942 51 10943
spec 15497 1 15498
subst 15487 15488 15480 15494 15499
= 15482 128
refl 15481
law 15502
subst 15501 193 216 13151 15503
subst 15484 15485 15480 15500 15504
subst 15483 15481 15480 15505 15503
+ 11336 1
+ 10675 5
= 15508 1
+ 10675 1
= 15510 15496
spec 12542 112 12543
spec 15511 1 15512
subst 15509 15488 15480 15494 15513
= 15472 13
refl 665
law 15516
subst 15515 283 11336 11562 15517
subst 15473 15507 15480 15514 15518
subst 15473 15480 15481 15506 15519
subst 15479 193 5 13903 15520
subst 15473 135 17 15478 15521
mp 1101 15471 15522
intro 15523
mp 5018 1437 15524
intro 15525
gen 15526
mp 196 15470 15527
intro 15528
dne 15529
mp 1104 1437 15530
intro 15531
= 112 113
= 1 11548
refl 13108
law 15535
subst 15534 13108 17 13520 15536
subst 15533 0 1 3775 15537
subst 1722 25 5 1437 15538
mp 37 1437 15539
intro 15540
dne 15541
mp 1104 1437 15542
intro 15543
mp 192 15532 15544
intro 15545
dne 15546
mp 1104 1437 15547
intro 15548
gen 15549
mp 107 1437 15550
intro 15551
dne 15552
intro 15553
intro 15554
gen 15555
gen 15556
mp 211 15469 15557
intro 15558
imp 186 89
= 8 168
imp 15561 89
all 15562
imp 15563 89
imp 15560 15564
all 15565
imp 206 15566
all 15567
imp 97 89
imp 15569 5827
all 15570
ind 206
mp 97 1437 5811
intro 15573
dne 15574
intro 15575
gen 15576
mp 15571 15572 15577
= 25 283
imp 15579 89
all 15580
imp 15581 89
spec 175 1 1437
spec 174 17 15583
imp 15058 363
spec 15585 1 1437
imp 635 5619
spec 175 17 1437
spec 15587 1 15588
mp 121 15589 1437
subst 4094 193 5 13903 15590
mp 1104 1437 15591
intro 15592
mp 272 15586 15593
mp 264 15584 15594
subst 15054 193 5 13903 15595
mp 15582 1437 15596
intro 15597
gen 15598
mp 196 15470 15599
intro 15600
dne 15601
mp 15564 1437 15602
intro 15603
spec 97 6 1437
subst 14984 0 1 3775 15605
mp 15564 1437 15606
intro 15607
mp 192 15604 15608
intro 15609
dne 15610
intro 15611
gen 15612
intro 15613
gen 15614
mp 15568 15578 15615
mp 207 15559 15616
intro 15617
= 193 0
imp 15619 89
= 6 193
imp 15621 89
all 15622
imp 15623 89
imp 15620 15624
imp 198 15625
all 15626
= 0 0
imp 15628 89
= 0 193
imp 15630 89
all 15631
imp 15632 89
imp 15629 15633
ind 198
mp 15628 1437 5803
intro 15636
dne 15637
intro 15638
mp 15634 15635 15639
= 193 193
spec 15622 1 1437
refl 193
law 15643
mp 15641 15642 15644
intro 15645
intro 15646
intro 15647
gen 15648
mp 15627 15640 15649
mp 199 15618 15650
intro 15651
mp 186 15455 1437
spec 110 1 1437
spec 109 5 15654
mp 842 15655 2532
mp 204 15653 15656
mp 4241 4242 15657
intro 15658
intro 15659
gen 15660
gen 15661
mp 190 15652 15662
intro 15663
nz 1
law 15665
+ 5 193
= 15667 3781
+ 1 6
= 15669 3769
= 6 0
imp 15670 15671
+ 1 168
= 15673 13
= 168 5
imp 15674 15675
all 15676
spec 46 193 1437
spec 15677 0 15678
spec 15672 5 15679
+ 17 6
= 15681 1
= 1 13108
refl 3781
law 15684
subst 15683 3781 5 13112 15685
subst 13086 5 3781 15686 1437
+ 17 10693
= 15688 1
+ 17 216
= 15690 13096
spec 10783 51 10784
spec 15691 1 15692
subst 15689 12028 13083 13094 15693
= 15681 25
refl 15667
law 15696
subst 15695 193 216 13151 15697
subst 15682 12027 13083 15694 15698
subst 15682 13083 7 13127 15699
subst 15682 7 3781 15687 15700
mp 15668 15680 15701
mp 15619 15666 15702
mp 89 1437 15703
intro 15704
gen 15705
mp 179 1437 15706
intro 15707
dne 15708
intro 15709
gen 15710
mp 182 15664 15711
intro 15712
spec 15337 1 1437
+ 283 5
= 15715 193
= 1 135
refl 25
law 15718
subst 15717 25 5 1437 15719
subst 839 5 25 15720 2023
= 15715 1
+ 51 42
s 25
s 135
= 1 15725
= 15725 1
+ 42 51
+ 1310 51
= 15729 1
+ 1 13087
spec 12029 17 12031
+ 1 13105
+ 5 11544
= 15734 8
refl 15733
law 15736
subst 15735 13105 13087 13515 15737
spec 2611 51 2613
subst 15730 15733 15731 15738 15739
subst 15730 15731 15723 15732 15740
s 42
= 1 15729
+ 42 0
s 15744
+ 1310 0
s 15746
= 15747 193
add0 42
law 15749
refl 15745
law 15751
subst 15748 15744 42 15750 15752
addS 42 0
law 15754
subst 15730 15745 15742 15753 15755
refl 15728
law 15757
subst 15743 15728 15742 15756 15758
= 15725 193
spec 8476 1 8477
refl 15724
law 15762
subst 15760 25 42 15761 15763
subst 15727 15742 15728 15759 15764
subst 15727 15728 15723 15741 15765
subst 15726 15724 15723 15766 15763
+ 11336 5
= 15768 1
+ 51 135
= 15770 216
refl 13096
law 15772
subst 15771 25 42 15761 15773
= 15507 15488
spec 12542 17 12543
spec 15775 1 15776
subst 15769 13096 15723 15774 15777
= 15715 13
refl 169
law 15780
subst 15779 168 13087 13530 15781
subst 15722 13095 15723 15778 15782
subst 15722 15723 15724 15767 15783
subst 15716 25 5 15721 15784
mp 170 15714 15785
intro 15786
mp 15339 1437 15787
intro 15788
gen 15789
mp 107 1437 15790
intro 15791
dne 15792
intro 15793
gen 15794
gen 15795
mp 176 15713 15796
intro 15797
spec 130 1 1437
+ 113 5
= 15800 18
= 11259 113
= 8294 112
imp 15802 15803
= 8175 8
= 8174 5
imp 15805 15806
all 15807
spec 40 113 1437
spec 15808 17 15809
spec 15804 5 15810
+ 8294 17
= 15812 1
+ 1 1310
+ 133 5
= 1 15815
= 15815 1
+ 2350 5
= 15818 1
+ 5 1271
spec 32 112 10799
+ 17 8294
= 15822 25
refl 2610
law 15824
subst 15823 113 1271 15491 15825
+ 2350 1
+ 17 128
= 15827 15828
spec 10434 112 10435
spec 15829 1 15830
subst 15819 2610 15820 15826 15831
subst 15819 15820 15814 15821 15832
= 15815 13
spec 10930 5 10931
refl 159
law 15836
subst 15834 135 1310 15835 15837
subst 15817 2609 15814 15833 15838
subst 15816 159 15814 15839 15837
+ 1271 5
+ 3237 17
= 15842 1
+ 1 135
+ 5 133
= 15845 8
refl 15844
law 15847
subst 15846 135 1310 15835 15848
+ 3237 1
= 15850 10951
spec 22 112 2612
spec 15851 5 15852
subst 15843 15844 15814 15849 15853
= 15812 42
refl 15800
law 15856
subst 15855 113 1271 15491 15857
subst 15813 15841 15814 15854 15858
subst 15813 15814 159 15840 15859
subst 15813 159 18 1437 15860
mp 15801 15811 15861
mp 114 15799 15862
intro 15863
mp 132 1437 15864
intro 15865
gen 15866
mp 162 1437 15867
intro 15868
dne 15869
intro 15870
gen 15871
gen 15872
gen 15873
mp 167 15798 15874
intro 15875
* 364 112
+ 15877 1
= 15878 146
imp 15879 89
all 15880
imp 15881 89
* 512 127
+ 15883 1
= 15884 15877
imp 15885 89
all 15886
imp 15887 89
+ 11167 11038
+ 15877 15889
= 15890 146
spec 15886 15889 1437
+ 11192 64
+ 15883 15893
= 15894 11685
= 1 10318
refl 475
law 15897
subst 15896 475 127 1437 15898
subst 773 127 475 15899 2524
* 10318 5
+ 11192 15901
+ 15883 15902
* 10318 1
= 15903 15904
= 1 8294
refl 113
law 15907
subst 15906 113 17 1437 15908
subst 891 17 113 15909 5829
= 15903 1
+ 11167 11307
+ 10358 15912
+ 64 15913
* 475 113
* 10318 8294
= 1 15916
= 15916 1
* 2930 1271
+ 17 512
* 15920 3237
= 15921 1
+ 64 11167
+ 10358 11307
+ 15923 15924
+ 11191 11192
* 127 512
+ 10377 15927
+ 15926 15928
= 15929 1
+ 11167 15924
+ 64 15931
+ 11192 15928
+ 11191 15933
= 15934 11210
+ 11192 10404
+ 10377 12527
= 15936 15937
spec 13574 10358 13575
spec 15938 11307 15939
refl 15932
law 15941
subst 15935 15931 15913 15940 15942
+ 15926 1
+ 11191 12527
= 15944 15945
spec 11327 11167 11328
spec 15946 15924 15947
subst 15930 15932 15914 15943 15948
* 5 1271
* 364 1271
+ 15950 15951
* 17 3237
* 512 3237
+ 15953 15954
= 15955 1
+ 15923 15951
+ 15926 15954
= 15958 15944
= 15954 1
+ 10690 15877
+ 11011 15883
= 15962 1
+ 10358 15877
+ 10377 15883
= 15965 10404
spec 11018 112 11019
refl 15964
law 15968
subst 15966 15877 11307 15967 15969
+ 1 15883
= 15962 15971
refl 15961
law 15973
subst 15972 10690 10358 11020 15974
subst 15963 15964 15924 15970 15975
* 512 8
+ 11011 11017
= 15977 15978
* 519 8
* 519 5
+ 15981 13718
= 15980 15982
all 15983
spec 74 364 1437
spec 15984 1 15985
spec 15979 112 15986
subst 15960 15961 15924 15976 15987
refl 15957
law 15989
subst 15959 15951 15924 15988 15990
+ 1 15954
= 15955 15992
= 15953 1
+ 59 11167
+ 69 11192
= 15996 13394
refl 15995
law 15998
subst 15997 59 64 12587 15999
spec 10543 1 10544
spec 72 112 16001
subst 15994 15995 15923 16000 16002
refl 15952
law 16004
subst 15993 15950 15923 16003 16005
subst 15956 15957 15925 15991 16006
* 15920 1
+ 70 11017
= 16008 16009
* 135 1
+ 238 59
= 16011 16012
all 16013
spec 80 5 1437
spec 16014 364 16015
spec 16010 1271 16016
subst 15922 15952 15925 16007 16017
subst 15922 15925 15914 15949 16018
* 2930 113
* 15920 8294
= 16021 16008
refl 16020
law 16023
subst 16022 113 1271 15491 16024
* 1 8294
= 15916 16026
spec 10637 5 10638
refl 15915
law 16029
subst 16027 475 2930 16028 16030
subst 15918 16020 15919 16025 16031
subst 15918 15919 15914 16019 16032
subst 15917 15915 15914 16033 16030
+ 10358 11167
+ 64 16035
+ 11307 16036
+ 10377 11192
+ 11191 16038
+ 15927 16039
= 16040 1
+ 11307 16035
+ 64 16042
+ 15927 16038
+ 11191 16044
= 16045 11210
= 16044 1
+ 11307 11167
+ 10358 16048
+ 15927 11192
+ 10377 16050
= 16051 10404
+ 15927 1
+ 1 15927
= 16053 16054
spec 15 11307 1437
spec 16055 11167 16056
refl 16049
law 16058
subst 16052 16048 15912 16057 16059
+ 15927 10404
+ 10377 16053
= 16061 16062
* 364 519
+ 16064 8
+ 16064 1
+ 5 16066
= 16065 16067
all 16068
spec 34 11307 1437
spec 16069 10358 16070
spec 16063 11167 16071
subst 16047 16049 15913 16060 16072
refl 16043
law 16074
subst 16046 16042 15913 16073 16075
+ 15927 11210
+ 11191 16053
= 16077 16078
spec 16069 64 16070
spec 16079 16035 16080
subst 16041 16043 15914 16076 16081
* 475 1
+ 11167 16083
+ 11307 16084
+ 15927 15902
= 16086 16053
= 15902 1
+ 64 10358
+ 11167 16089
+ 11191 10377
+ 11192 16091
= 16092 1
+ 11167 10358
+ 64 16094
+ 11192 10377
+ 11191 16096
= 16097 11210
spec 13395 10358 13396
refl 16095
law 16100
subst 16098 16094 16035 16099 16101
+ 11192 11210
= 16103 15945
spec 13574 64 13575
spec 16104 10358 16105
subst 16093 16095 16036 16102 16106
= 15902 12527
= 15901 1
* 2930 1
* 15920 5
= 16111 1
+ 59 10690
+ 69 11011
= 16114 1
+ 64 10690
+ 11191 11011
= 16117 11210
refl 16116
law 16119
subst 16118 10690 10358 11020 16120
= 16114 11024
refl 16113
law 16123
subst 16122 59 64 12587 16124
subst 16115 16116 16089 16121 16125
spec 16010 1 16016
subst 16112 16113 16089 16126 16127
= 15901 64
refl 16083
law 16130
subst 16129 475 2930 16028 16131
subst 16109 16110 16089 16128 16132
refl 16084
law 16134
subst 16108 16083 16089 16133 16135
subst 16088 16090 16036 16107 16136
refl 16085
law 16138
subst 16087 16084 16036 16137 16139
+ 1 15902
= 15903 16141
+ 15877 16084
refl 16143
law 16144
subst 16142 15877 11307 15967 16145
subst 15911 16085 16037 16140 16146
subst 15911 16037 15914 16082 16147
subst 15911 15914 15915 16034 16148
subst 15905 113 17 15910 16149
subst 15895 475 127 15900 16150
mp 15891 15892 16151
intro 16152
mp 15888 1437 16153
intro 16154
gen 16155
mp 116 1437 16156
intro 16157
dne 16158
mp 15882 1437 16159
intro 16160
gen 16161
mp 131 1437 16162
intro 16163
dne 16164
intro 16165
intro 16166
gen 16167
gen 16168
gen 16169
gen 16170
mp 158 15876 16171
intro 16172
+ 364 112
+ 16174 1
= 16175 133
imp 16176 89
all 16177
imp 16178 89
+ 512 127
+ 16180 1
= 16181 16174
imp 16182 89
all 16183
imp 16184 89
+ 16174 8
= 16186 133
spec 16183 8 1437
+ 16180 18
= 16189 1271
+ 10318 1
= 16189 16191
= 16189 1
+ 5 2416
+ 1 16194
+ 475 113
+ 10318 8294
= 1 16197
= 16197 1
+ 2930 1271
+ 15920 3237
= 16201 1
+ 1 2416
+ 5 16203
spec 32 2416 10799
+ 364 1271
+ 5 16206
+ 512 3237
+ 17 16208
= 16209 25
= 16208 1
+ 1 16174
+ 5 16180
= 16213 8
spec 10637 112 10638
refl 16212
law 16216
subst 16214 16174 2416 16215 16217
+ 512 8
+ 5 6212
= 16219 16220
+ 519 8
+ 5 2494
= 16222 16223
all 16224
spec 34 364 1437
spec 16225 1 16226
spec 16221 112 16227
subst 16211 16212 16203 16218 16228
refl 16207
law 16230
subst 16210 16206 16203 16229 16231
+ 15920 1
+ 17 6212
= 16233 16234
spec 10434 364 10435
spec 16235 1271 16236
subst 16202 16207 16204 16232 16237
subst 16202 16204 16195 16205 16238
+ 2930 113
+ 15920 8294
= 16241 16233
refl 16240
law 16243
subst 16242 113 1271 15491 16244
+ 1 8294
= 16197 16246
refl 16196
law 16248
subst 16247 475 2930 16028 16249
subst 16199 16240 16200 16245 16250
subst 16199 16200 16195 16239 16251
subst 16198 16196 16195 16252 16249
+ 2416 13
+ 2452 1183
= 16255 1
+ 1 2930
+ 112 16257
+ 5 15920
+ 127 16259
= 16260 1
+ 112 2930
+ 1 16262
+ 127 15920
+ 5 16264
= 16265 8
+ 127 25
= 16267 15828
spec 10942 5 10943
spec 16268 364 16269
refl 16263
law 16271
subst 16266 16262 16194 16270 16272
spec 10952 2930 10953
subst 16261 16263 16195 16273 16274
+ 364 13
+ 112 16276
+ 512 1183
+ 127 16278
= 16279 128
= 16278 1
+ 1 475
+ 5 10318
= 16283 8
refl 16282
law 16285
subst 16284 475 2930 16028 16286
spec 16221 5 16227
subst 16281 16282 16257 16287 16288
refl 16277
law 16290
subst 16280 16276 16257 16289 16291
+ 2452 1
+ 127 6212
= 16293 16294
+ 475 1
= 16296 10939
all 16297
spec 23 112 1437
spec 16298 364 16299
spec 16295 13 16300
subst 16256 16277 16258 16292 16301
subst 16256 16258 16195 16275 16302
+ 2416 8
+ 2452 18
= 16305 16293
refl 16304
law 16307
subst 16306 8 13 10742 16308
+ 1 18
= 16189 16310
refl 16186
law 16312
subst 16311 16174 2416 16215 16313
subst 16193 16304 16254 16309 16314
subst 16193 16254 16195 16303 16315
subst 16193 16195 16196 16253 16316
subst 16192 113 17 15910 16317
subst 16190 475 127 15900 16318
mp 16187 16188 16319
intro 16320
mp 16185 1437 16321
intro 16322
gen 16323
mp 116 1437 16324
intro 16325
dne 16326
mp 16179 1437 16327
intro 16328
gen 16329
mp 131 1437 16330
intro 16331
dne 16332
intro 16333
intro 16334
gen 16335
gen 16336
gen 16337
gen 16338
mp 145 16173 16339
intro 16340
= 10950 17
spec 15251 8 1437
+ 364 18
= 16344 1
= 16344 13
= 1 8174
subst 16347 8294 112 1437 8301
subst 971 112 8294 16348 2535
+ 1 3237
+ 8174 5
= 1 16351
= 16351 1
+ 8473 5
= 16354 1
+ 5 2530
spec 32 127 10799
+ 17 475
= 16358 25
spec 10707 1 10708
refl 10951
law 16361
subst 16359 128 2530 16360 16362
+ 8473 1
+ 17 1648
= 16364 16365
spec 10434 127 10435
spec 16366 1 16367
subst 16355 10951 16356 16363 16368
subst 16355 16356 16350 16357 16369
= 16351 13
spec 10707 5 10708
refl 11259
law 16373
subst 16371 8294 3237 16372 16374
subst 16353 15850 16350 16370 16375
subst 16352 11259 16350 16376 16374
+ 127 13
+ 364 1183
= 16379 1
+ 5 8174
= 16381 8
refl 16246
law 16383
subst 16382 8294 3237 16372 16384
all 16221
spec 34 127 1437
spec 16386 1 16387
spec 10941 5 16388
subst 16380 16246 16350 16385 16389
= 16344 1648
refl 10950
law 16392
subst 16391 8 13 10742 16393
subst 16345 16378 16350 16390 16394
subst 16345 16350 11259 16377 16395
subst 16346 8294 112 16349 16396
subst 16345 113 17 15910 16397
mp 16342 16343 16398
intro 16399
mp 15253 1437 16400
intro 16401
gen 16402
mp 116 1437 16403
intro 16404
dne 16405
mp 10011 1437 16406
intro 16407
gen 16408
mp 116 1437 16409
intro 16410
dne 16411
intro 16412
intro 16413
gen 16414
gen 16415
gen 16416
mp 126 16341 16417
intro 16418
= 3781 1
spec 106 0 1437
= 13108 1
subst 16422 5 1 1437 13112
mp 16420 16421 16423
intro 16424
intro 16425
gen 16426
gen 16427
mp 111 16419 16428
intro 16429
= 13133 193
spec 100 51 1437
= 1 6
subst 16433 193 216 13151 15644
subst 13137 216 193 16434 13135
mp 16431 16432 16435
intro 16436
gen 16437
mp 103 16430 16438
intro 16439
spec 95 1 1437
spec 3 1 1437
mp 3 16441 16442
intro 16443
gen 16444
mp 98 16440 16445
intro 16446
= 3769 1
spec 90 0 1437
mp 16448 16449 13141
intro 16450
gen 16451
mp 93 16447 16452
intro 16453
* 69 193
* 5 193
* 17 16456
= 16455 16457
imp 84 16458
all 16459
* 59 0
* 1 0
* 5 16462
= 16461 16463
ind 84
* 69 0
= 16466 1
* 5 0
* 17 0
= 16469 70
= 1 16468
mul0 1
law 16472
refl 16462
law 16474
subst 16471 16462 0 16473 16475
refl 16468
law 16477
subst 16470 0 16462 16476 16478
= 1 16469
mul0 5
law 16481
subst 16480 16468 0 16482 16478
subst 5794 16468 16463 16479 16483
mul0 59
law 16485
subst 16467 0 16463 16484 16486
mp 16464 16465 16487
* 348 6
= 16489 1
+ 82 69
* 348 5
+ 16492 348
= 16493 1
+ 83 69
+ 13825 348
= 16496 1
+ 59 5
* 17 16498
+ 69 17
* 112 16500
= 16501 238
* 17 6
= 1 16503
mulS 5 1
law 16505
refl 16456
law 16507
subst 16504 16456 16498 16506 16508
refl 16499
law 16510
subst 16502 16498 16456 16509 16511
= 1 16501
+ 69 1
* 112 16514
+ 13825 238
= 16515 16516
spec 11395 59 11396
spec 16517 5 16518
subst 16513 16499 16495 16519 16511
subst 16497 16499 16457 16512 16520
= 16493 12892
refl 16491
law 16523
subst 16522 82 83 1437 16524
subst 16494 16495 16457 16521 16525
mulS 69 1
law 16527
subst 16490 16491 16457 16526 16528
intro 16529
gen 16530
mp 16460 16488 16531
gen 16532
gen 16533
mp 87 16454 16534
intro 16535
+ 112 17
* 16537 5
= 16538 1
* 1 18
* 5 16537
= 16541 1
+ 12495 64
+ 11167 11191
= 16544 1
+ 70 64
+ 148 11191
+ 148 1
= 16547 16548
spec 66 1 1437
spec 65 5 16550
refl 16546
law 16552
subst 16549 64 59 16551 16553
+ 1 11191
= 16544 16555
spec 65 17 16550
refl 16543
law 16558
subst 16556 12495 70 16557 16559
subst 16545 16546 77 16554 16560
* 5 113
+ 11167 59
= 16562 16563
spec 73 17 10580
spec 16564 5 16565
subst 16542 16543 77 16561 16566
* 16537 1
* 1 16537
= 16568 16569
spec 66 18 1437
spec 16570 1 16571
subst 16539 16540 77 16567 16572
gen 16573
gen 16574
gen 16575
mp 81 16536 16576
intro 16577
* 17 15667
* 17 193
+ 69 16580
= 16579 16581
imp 72 16582
all 16583
* 5 3769
+ 59 16468
= 16585 16586
ind 72
* 17 3781
= 16589 1
= 69 1
+ 59 0
+ 69 0
= 16593 16514
refl 16592
law 16595
subst 16594 0 16468 16483 16596
= 1 16593
add0 59
law 16599
subst 16598 16592 59 16600 16596
subst 16591 16592 16586 16597 16601
= 16589 70
refl 16585
law 16604
subst 16603 3769 1 13141 16605
subst 16590 59 16586 16602 16606
mp 16587 16588 16607
* 112 15681
= 16609 1
* 17 9
s 18
* 112 16612
= 16613 1
+ 68 17
* 112 18
+ 16616 112
= 16617 1
+ 71 17
+ 348 148
+ 16620 112
= 16621 1
+ 70 17
+ 69 16623
+ 148 112
+ 348 16625
+ 348 1
= 16626 16627
* 112 6
= 1 16629
mulS 17 1
law 16631
refl 16580
law 16633
subst 16630 16580 16623 16632 16634
refl 16624
law 16636
subst 16628 16623 16580 16635 16637
+ 16620 1
+ 348 16548
= 16639 16640
+ 11162 5
+ 16642 1
+ 11162 8
= 16643 16644
all 16645
spec 23 69 1437
spec 16646 70 16647
spec 16641 17 16648
subst 16622 16624 16581 16638 16649
= 16617 1271
refl 16615
law 16652
subst 16651 68 71 1437 16653
subst 16618 16619 16581 16650 16654
mulS 17 8
law 16656
subst 16614 16615 16581 16655 16657
= 16609 238
addS 5 1
law 16660
refl 16579
law 16662
subst 16659 15667 9 16661 16663
subst 16610 16611 16581 16658 16664
intro 16665
gen 16666
mp 16584 16608 16667
gen 16668
gen 16669
mp 75 16578 16670
intro 16671
= 16456 14689
imp 65 16673
all 16674
= 16462 48
ind 65
= 16468 1
* 0 5
= 1 16679
spec 49 1 1437
refl 48
law 16682
subst 16680 48 0 16681 16683
subst 16678 0 48 16684 16473
mp 16676 16677 16685
= 16503 1
= 16500 1
+ 64 5
* 6 17
= 1 16690
spec 62 1 1437
spec 61 5 16692
refl 14689
law 16694
subst 16691 14689 16689 16693 16695
= 16500 42
refl 16498
law 16698
subst 16697 59 64 1437 16699
subst 16688 16689 14689 16696 16700
subst 16687 16498 14689 16701 16506
intro 16702
gen 16703
mp 16675 16686 16704
gen 16705
mp 67 16672 16706
intro 16707
* 6 193
+ 16456 193
= 16709 16710
imp 61 16711
all 16712
+ 16462 0
= 14808 16714
ind 61
= 14812 1
+ 16468 0
= 1 16718
add0 16462
law 16720
refl 16714
law 16722
subst 16719 16714 16462 16721 16723
subst 5794 16462 16714 16724 16476
subst 16717 0 16714 16725 14816
mp 16715 16716 16726
* 168 6
= 16728 1
+ 13359 168
= 16730 1
+ 60 6
+ 69 5
+ 16733 168
= 16734 1
+ 60 5
s 16736
+ 16733 17
s 16738
= 16739 1
+ 16498 1
s 16741
+ 16500 5
s 16743
= 16744 1
+ 16498 193
+ 16500 6
= 16747 15669
refl 16746
law 16749
subst 16748 16498 16456 16509 16750
= 1 16747
addS 16498 1
law 16753
subst 16752 16746 16742 16754 16750
subst 16745 16746 16710 16751 16755
= 16739 193
+ 16733 1
+ 16514 5
= 16758 16759
+ 445 1
+ 16627 5
= 16761 16762
all 16763
spec 29 59 1437
spec 16764 1 16765
spec 16760 5 16766
refl 16737
law 16768
subst 16757 16736 16741 16767 16769
subst 16740 16742 16710 16756 16770
addS 60 5
law 16772
subst 16735 16737 16710 16771 16773
= 16730 15673
subst 16775 58 60 1437 14938
subst 16731 16732 16710 16774 16776
mulS 6 1
law 16778
subst 16729 14936 16710 16777 16779
intro 16780
gen 16781
mp 16713 16727 16782
gen 16783
mp 63 16708 16784
intro 16785
* 51 193
= 16787 193
imp 56 16788
all 16789
* 51 0
= 16791 0
ind 56
mul0 51
law 16794
mp 16792 16793 16795
* 51 6
= 16797 1
+ 55 51
+ 11000 51
= 16800 1
+ 55 0
s 16802
+ 11000 0
s 16804
= 16805 1
s 55
s 11000
= 16808 193
refl 16807
law 16810
subst 16809 55 1 1437 16811
= 16805 193
add0 55
law 16814
refl 16803
law 16816
subst 16813 16802 55 16815 16817
subst 16806 16807 193 16812 16818
addS 55 0
law 16820
subst 16801 16803 193 16819 16821
mulS 51 1
law 16823
subst 16798 16799 193 16822 16824
intro 16825
gen 16826
mp 16790 16796 16827
mp 57 16786 16828
intro 16829
= 10526 1
+ 16462 1
+ 16468 5
= 16833 1
= 16833 13
refl 16832
law 16836
subst 16835 16462 0 16473 16837
subst 16834 2 1 16442 16838
mulS 1 0
law 16840
subst 16831 16832 1 16839 16841
gen 16842
mp 54 16830 16843
intro 16844
* 0 193
= 16846 0
imp 49 16847
all 16848
* 0 0
= 16850 0
ind 49
mul0 0
law 16853
mp 16851 16852 16854
* 0 6
= 16856 1
+ 48 0
+ 16679 0
= 16859 1
add0 48
law 16861
subst 16860 48 0 1437 16862
mulS 0 1
law 16864
subst 16857 16858 0 16863 16865
intro 16866
gen 16867
mp 16849 16855 16868
mp 50 16845 16869
intro 16870
= 113 25
imp 16872 2515
= 128 8
imp 16874 5331
all 16875
spec 40 17 1437
spec 16876 5 16877
spec 16873 1 16878
= 135 1
= 1310 1
spec 14 5 13134
subst 16881 13 8 16882 1437
subst 16880 42 8 16883 15761
mp 36 16879 16884
intro 16885
gen 16886
gen 16887
gen 16888
mp 47 16871 16889
intro 16890
+ 17 193
= 16892 15667
imp 16893 37
imp 38 16894
all 16895
= 3781 3769
imp 16897 104
ind 38
subst 16422 3769 1 13141 1437
subst 2223 3781 1 16900 15686
intro 16901
mp 16898 16899 16902
= 15724 9
inj 25 8
law 16905
+ 112 6
= 16907 1
subst 16908 15667 9 16661 1437
= 1 16907
addS 17 1
law 16911
refl 16892
law 16913
subst 16910 16892 15724 16912 16914
subst 15727 16892 9 16909 16915
mp 16904 16906 16916
mp 36 1437 16917
intro 16918
intro 16919
gen 16920
mp 16896 16903 16921
gen 16922
gen 16923
mp 41 16891 16924
intro 16925
+ 112 18
= 16927 1
+ 16537 5
= 16929 1
+ 1183 1
+ 17 112
+ 16932 1
= 16933 11237
spec 10434 17 10435
spec 16934 1 16935
= 16929 13
spec 8476 5 8477
refl 19
law 16939
subst 16937 18 1183 16938 16940
subst 16930 16931 31 16936 16941
= 1 16929
+ 16537 1
= 16944 11236
spec 11261 5 11262
spec 16945 1 16946
subst 16943 19 20 16947 16940
subst 16928 19 31 16942 16948
gen 16949
gen 16950
gen 16951
mp 35 16926 16952
intro 16953
+ 17 13
+ 135 17
= 1 16956
spec 11261 1 11262
spec 10433 5 16958
refl 26
law 16960
subst 16957 26 16955 16959 16961
= 16927 113
refl 20
law 16964
subst 16963 8 13 10742 16965
subst 16928 16955 26 16962 16966
subst 16930 20 26 16967 16947
gen 16968
gen 16969
gen 16970
mp 30 16954 16971
intro 16972
+ 18 193
+ 17 15667
= 16974 16975
imp 21 16976
all 16977
+ 8 0
+ 5 3769
= 16979 16980
ind 21
+ 18 0
= 16983 1
= 18 25
= 1 3781
refl 3769
law 16987
subst 16986 3769 1 13141 16988
refl 8
law 16990
subst 16985 1 3769 16989 16991
add0 8
law 16993
subst 16984 8 16980 16992 16994
mp 16981 16982 16995
+ 16537 6
= 16997 1
s 19
s 16929
= 17000 1
s 20
s 16927
= 17003 1
+ 17 9
+ 112 16612
= 17006 113
= 1 15681
subst 17008 15667 9 16661 15697
refl 17005
law 17010
subst 17007 9 15667 17009 17011
= 1 17006
addS 17 8
law 17014
subst 17013 17005 17002 17015 17011
subst 17004 17005 16975 17012 17016
= 17000 193
refl 16999
law 17019
subst 17018 19 20 1437 17020
subst 17001 17002 16975 17017 17021
addS 18 1
law 17023
subst 16998 16999 16975 17022 17024
intro 17025
gen 17026
mp 16978 16996 17027
gen 17028
gen 17029
mp 24 16973 17030
intro 17031
= 15667 13078
imp 14 17033
all 17034
= 3769 2
ind 14
+ 0 5
= 1 17038
refl 2
law 17040
subst 17039 2 1 16442 17041
subst 16420 1 2 17042 13141
mp 17036 17037 17043
= 16612 1
s 13
= 1 13081
spec 11 1 1437
spec 10 5 17048
subst 17047 13078 17046 17049 13153
= 16612 193
refl 9
law 17052
subst 17051 8 13 1437 17053
subst 17045 17046 13078 17050 17054
subst 15682 9 13078 17055 16661
intro 17056
gen 17057
mp 17035 17044 17058
gen 17059
mp 16 17032 17060
intro 17061
+ 6 193
s 15667
= 17063 17064
imp 10 17065
all 17066
+ 193 0
= 17068 13138
ind 10
+ 6 0
= 17071 1
subst 15621 1 3769 16989 15644
add0 193
law 17074
subst 17072 193 13138 17073 17075
mp 17069 17070 17076
+ 168 6
= 17078 1
s 7
s 13084
= 17081 1
s 9
s 16612
= 17084 193
refl 17083
law 17086
subst 17085 9 15667 17009 17087
= 17081 193
refl 17080
law 17090
subst 17089 7 9 1437 17091
subst 17082 17083 17064 17088 17092
addS 6 1
law 17094
subst 17079 17080 17064 17093 17095
intro 17096
gen 17097
mp 17067 17077 17098
gen 17099
mp 12 17062 17100
intro 17101
+ 0 193
= 17103 193
imp 3 17104
all 17105
+ 0 0
= 17107 0
ind 3
mp 17108 17109 3777
+ 0 6
= 17111 1
s 2
s 17038
= 17114 193
refl 17113
law 17116
subst 17115 2 1 1437 17117
addS 0 1
law 17119
subst 17112 17113 193 17118 17120
intro 17121
gen 17122
mp 17106 17110 17123
mp 4 17102 17124"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n4 = n5)))))))) → ((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (n5 = n6)))))))) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → ((((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n3) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)) → False)) → False) → False)) → False) → ((((n11 = n9) → (n12 = (n13 + n10))) → ((((n11 = n9) → False) → (n12 = n13)) → False)) → False))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((n11 + n14) = n9) → False)) → False) → (n13 = n12)) → ((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n11) → False)) → False) → (n13 = (n12 + n10))) → False)) → False))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n6 = 0))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n1)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n4 = n5)))))))) → (∃ n4 : Nat, ((n1 + n4) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (n5 = n6)))))))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)))))) → False) → (∃ n5 : Nat, (((Nat.succ n2) + n5) = n3))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)))))))) → (∃ n4 : Nat, ((n3 + n4) = n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))))))))))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)))) → (((n11 = n9) → (n12 = (n13 + n10))) ∧ (((n11 = n9) → False) → (n12 = n13))))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n11 + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n14 : Nat, ((n11 + n14) = n9)) → (n13 = n12)) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n11)) → (n13 = (n12 + n10)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n6 = 0)))))))))))))))) :=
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
