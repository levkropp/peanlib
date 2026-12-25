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
= 3 4
imp 82 10
all 83
imp 84 10
* 1 33
s 86
= 25 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 14
= 40 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
v n5
* 1 101
s 102
= 32 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 6
= 26 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
+ 6 14
s 117
+ 118 2
s 1
* 120 101
s 121
= 119 122
imp 123 10
all 124
imp 125 10
* 2 122
+ 127 117
= 26 128
imp 129 10
all 130
imp 131 10
imp 132 10
imp 126 133
imp 134 10
imp 116 135
imp 100 136
imp 85 137
all 138
all 139
all 140
z
s 142
+ 143 2
* 143 14
s 145
= 144 146
imp 147 10
all 148
imp 149 10
* 2 146
+ 151 142
= 0 152
imp 153 10
all 154
imp 155 10
imp 156 10
imp 150 157
imp 158 10
= 32 14
imp 160 10
all 161
imp 162 10
s 143
+ 164 2
* 31 101
s 166
= 165 167
imp 168 10
all 169
imp 170 10
* 2 167
+ 172 143
= 26 173
imp 174 10
all 175
imp 176 10
imp 177 10
imp 171 178
imp 179 10
imp 180 10
= 144 167
imp 182 10
all 183
imp 184 10
+ 172 142
= 26 186
imp 187 10
all 188
imp 189 10
imp 190 10
imp 185 191
imp 192 10
imp 181 193
imp 163 194
all 195
= 25 0
imp 197 10
all 198
imp 199 10
+ 6 2
= 201 14
imp 202 10
all 203
imp 204 10
* 24 26
s 206
= 165 207
imp 208 10
all 209
imp 210 10
* 2 207
+ 212 143
= 33 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 211 218
imp 219 10
* 31 26
s 221
= 165 222
imp 223 10
all 224
imp 225 10
* 2 222
+ 227 143
= 33 228
imp 229 10
all 230
imp 231 10
imp 232 10
imp 226 233
imp 234 10
imp 220 235
imp 205 236
imp 200 237
all 238
all 239
+ 14 2
= 241 0
imp 242 10
all 243
imp 244 10
* 24 4
s 246
= 32 247
imp 248 10
all 249
imp 250 10
* 2 247
+ 252 6
= 101 253
imp 254 10
all 255
imp 256 10
imp 257 10
imp 251 258
imp 259 10
= 32 0
imp 261 10
all 262
imp 263 10
* 31 33
s 265
= 165 266
imp 267 10
all 268
imp 269 10
* 2 266
+ 271 143
= 40 272
imp 273 10
all 274
imp 275 10
imp 276 10
imp 270 277
imp 278 10
imp 279 163
imp 163 279
imp 281 10
imp 280 282
imp 283 10
imp 264 284
all 285
imp 286 10
imp 205 287
imp 288 10
imp 260 289
imp 245 290
all 291
all 292
imp 240 293
imp 196 294
imp 159 295
imp 141 296
all 297
all 298
all 299
all 300
all 301
imp 302 10
imp 81 303
imp 304 10"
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
imp 186 89
imp 717 204
all 718
all 719
= 665 127
imp 721 89
all 722
imp 723 89
* 283 519
s 725
= 169 726
imp 727 89
all 728
imp 729 89
* 1 726
+ 731 17
= 690 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 730 737
imp 738 89
= 7 384
imp 740 89
all 741
imp 742 89
* 1 384
+ 744 5
= 512 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 743 750
imp 751 89
+ 5 17
s 753
+ 754 1
s 283
* 756 364
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 753
= 512 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 752 771
imp 739 772
imp 724 773
all 774
all 775
all 776
* 51 17
s 778
= 216 779
imp 780 89
all 781
imp 782 89
* 1 779
+ 784 0
= 112 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 783 790
imp 791 89
s 51
+ 793 1
* 6 364
s 795
= 794 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 51
= 512 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 809 89
= 216 796
imp 811 89
all 812
imp 813 89
+ 801 0
= 512 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 814 820
imp 821 89
imp 810 822
imp 379 823
all 824
= 169 112
imp 826 89
all 827
imp 828 89
= 794 514
imp 830 89
all 831
imp 832 89
+ 520 51
= 519 834
imp 835 89
all 836
imp 837 89
imp 838 89
imp 833 839
imp 840 89
* 6 512
s 842
= 794 843
imp 844 89
all 845
imp 846 89
* 1 843
+ 848 51
= 519 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 847 854
imp 855 89
imp 841 856
imp 204 857
imp 829 858
all 859
all 860
= 364 643
imp 862 89
all 863
imp 864 89
imp 865 89
imp 641 866
imp 867 89
* 6 519
s 869
= 794 870
imp 871 89
all 872
imp 873 89
* 1 870
+ 875 51
= 690 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 874 881
imp 882 89
imp 883 379
imp 379 883
imp 885 89
imp 884 886
imp 887 89
imp 423 888
all 889
imp 890 89
imp 204 891
imp 892 89
imp 868 893
imp 375 894
all 895
all 896
imp 861 897
imp 825 898
imp 792 899
imp 777 900
all 901
all 902
all 903
all 904
all 905
hyp
mp 716 907 907
s 168
* 909 127
s 910
= 7 911
imp 912 89
all 913
imp 914 89
* 1 911
+ 916 5
= 364 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 915 922
imp 923 89
= 8 168
imp 925 89
all 926
imp 927 89
imp 287 888
all 929
imp 930 89
imp 928 931
imp 932 89
imp 924 933
imp 829 934
all 935
imp 896 936
all 937
= 2 17
imp 939 89
all 940
imp 941 89
* 51 112
s 943
= 7 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 5
= 127 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
= 8 0
imp 958 89
all 959
imp 960 89
= 7 0
imp 962 89
all 963
imp 964 89
imp 856 379
imp 379 856
imp 967 89
imp 966 968
imp 969 89
imp 965 970
all 971
imp 972 89
imp 961 973
imp 974 89
imp 957 975
imp 942 976
all 977
ind 896
spec 110 1 907
spec 109 0 980
mp 191 981 907
mp 961 907 982
spec 181 1 907
= 169 0
imp 985 89
all 986
imp 987 89
imp 97 186
imp 988 989
= 665 17
imp 991 89
all 992
imp 993 89
= 665 5
imp 995 89
all 996
imp 997 89
imp 108 998
imp 994 999
all 1000
spec 125 193 907
spec 1001 0 1002
spec 990 1 1003
mp 965 1004 907
spec 97 1 907
mp 97 1005 1006
mp 180 984 1007
intro 1008
dne 1009
intro 1010
gen 1011
mp 972 983 1012
intro 1013
intro 1014
= 216 944
imp 1016 89
all 1017
imp 1018 89
+ 949 0
= 127 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
* 51 127
s 1028
= 169 1029
imp 1030 89
all 1031
imp 1032 89
* 1 1029
+ 1034 17
= 364 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1033 1040
imp 1041 89
= 7 1029
imp 1043 89
all 1044
imp 1045 89
+ 1034 5
= 364 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1046 1052
imp 1053 89
imp 1054 104
imp 1042 1055
* 51 364
s 1057
= 169 1058
imp 1059 89
all 1060
imp 1061 89
* 1 1058
+ 1063 17
= 512 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1062 1069
imp 1070 89
= 7 1058
imp 1072 89
all 1073
imp 1074 89
+ 1063 5
= 512 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1075 1081
imp 1082 89
imp 1083 104
imp 1071 1084
all 1085
* 283 512
s 1087
= 169 1088
imp 1089 89
all 1090
imp 1091 89
* 1 1088
+ 1093 17
= 519 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1092 1099
imp 1100 89
= 7 1088
imp 1102 89
all 1103
imp 1104 89
+ 1093 5
= 519 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1105 1111
imp 1112 89
imp 1113 104
imp 1101 1114
all 1115
all 1116
= 690 462
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 460 1122
imp 1123 89
= 690 617
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 616 1129
imp 1130 89
imp 1131 104
imp 1124 1132
all 1133
all 1134
all 1135
spec 630 112 907
spec 1136 17 1137
spec 1117 0 1138
spec 1086 1 1139
spec 1056 0 1140
mp 957 1141 907
mp 1027 1142 907
mp 191 1015 1143
intro 1144
intro 1145
gen 1146
mp 978 979 1147
imp 752 89
all 1149
imp 528 89
all 1151
imp 1152 89
= 690 318
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 307 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
all 1163
spec 335 127 907
spec 1164 112 1165
spec 1153 5 1166
= 25 283
imp 1168 89
all 1169
imp 1170 89
= 7 561
imp 1172 89
all 1173
imp 1174 89
* 6 690
s 1176
= 794 1177
imp 1178 89
all 1179
imp 1180 89
v n9
* 1 1177
+ 1183 51
= 1182 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1181 1189
imp 1190 89
imp 1191 423
imp 423 1191
imp 1193 89
imp 1192 1194
imp 1195 89
imp 1175 1196
all 1197
imp 1198 89
imp 1171 1199
imp 1200 89
= 7 127
imp 1202 89
all 1203
imp 1204 89
imp 1191 379
imp 379 1191
imp 1207 89
imp 1206 1208
imp 1209 89
imp 1205 1210
all 1211
imp 1212 89
imp 264 1213
imp 1214 89
= 794 726
imp 1216 89
all 1217
imp 1218 89
+ 731 51
= 690 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1219 1225
imp 1226 89
imp 1227 89
= 216 726
imp 1229 89
all 1230
imp 1231 89
+ 731 0
= 690 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
+ 1 0
= 5 1241
= 8 561
imp 1243 89
all 1244
imp 1245 89
= 7 563
imp 1247 89
all 1248
imp 1249 89
* 6 1182
s 1251
= 794 1252
imp 1253 89
all 1254
imp 1255 89
v n10
* 1 1252
+ 1258 51
= 1257 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1256 1264
imp 1265 89
imp 1266 379
imp 379 1266
imp 1268 89
imp 1267 1269
imp 1270 89
imp 1250 1271
all 1272
imp 1273 89
imp 1246 1274
imp 1275 89
= 1 17
refl 5
law 1278
subst 1277 5 1 907 1279
imp 1175 1210
all 1281
= 8 283
imp 1283 89
all 1284
imp 1285 89
= 113 283
imp 1287 89
all 1288
imp 1289 89
= 25 127
imp 1291 89
all 1292
imp 1293 89
imp 635 108
imp 1294 1295
spec 125 1 907
spec 124 17 1297
spec 1296 168 1298
mp 264 1299 907
spec 102 17 907
mp 1290 1300 1301
mp 1286 907 1302
= 1 112
imp 1304 89
= 7 364
imp 1306 89
all 1307
imp 1308 89
imp 1266 423
imp 423 1266
imp 1311 89
imp 1310 1312
imp 1313 89
imp 1309 1314
spec 1315 1 907
spec 210 1 907
spec 209 112 1317
spec 252 1 907
spec 251 112 1319
mp 1175 1320 907
mp 363 1318 1321
mp 1305 1322 907
mp 1205 1316 1323
mp 1210 907 1324
intro 1325
* 561 690
s 1327
= 794 1328
imp 1329 89
all 1330
imp 1331 89
* 1 1328
+ 1333 51
= 1182 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1332 1339
imp 1340 89
subst 1266 1 112 907 907
mp 1341 907 1342
intro 1343
dne 1344
intro 1345
mp 1206 907 1346
imp 121 186
imp 829 1348
spec 1001 5 1002
spec 1349 1 1350
mp 379 1351 907
= 1 5
refl 1
law 1354
subst 1353 1 112 907 1355
subst 121 112 1 1356 907
mp 108 1352 1357
mp 180 984 1358
intro 1359
dne 1360
intro 1361
mp 1207 1347 1362
intro 1363
mp 1210 907 1364
intro 1365
mp 1305 1326 1366
intro 1367
dne 1368
intro 1369
gen 1370
mp 1282 1303 1371
intro 1372
subst 1276 1 5 1280 1373
intro 1374
subst 1277 5 1241 907 1279
add0 1
law 1377
subst 1353 1241 5 1376 1378
mp 104 1375 1379
intro 1380
+ 5 0
s 1382
+ 1383 1
= 1384 758
imp 1385 89
all 1386
imp 1387 89
+ 763 1382
= 512 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1388 1394
imp 1395 89
= 169 758
imp 1397 89
all 1398
imp 1399 89
+ 763 17
= 512 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1400 1406
imp 1407 89
s 561
* 1409 512
s 1410
= 665 1411
imp 1412 89
all 1413
imp 1414 89
* 1 1411
+ 1416 112
= 519 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1415 1422
imp 1423 89
= 7 1411
imp 1425 89
all 1426
imp 1427 89
+ 1416 5
= 519 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1428 1434
imp 1435 89
= 17 1
imp 1436 1437
imp 1424 1438
s 563
* 1440 519
s 1441
= 169 1442
imp 1443 89
all 1444
imp 1445 89
* 1 1442
+ 1447 17
= 690 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1446 1453
imp 1454 89
= 7 1442
imp 1456 89
all 1457
imp 1458 89
+ 1447 5
= 690 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1459 1465
imp 1466 89
imp 1467 104
imp 1455 1468
all 1469
* 283 690
s 1471
= 169 1472
imp 1473 89
all 1474
imp 1475 89
* 1 1472
+ 1477 17
= 1182 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1476 1483
imp 1484 89
= 7 1472
imp 1486 89
all 1487
imp 1488 89
+ 1477 5
= 1182 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1489 1495
imp 1496 89
imp 1497 104
imp 1485 1498
all 1499
all 1500
= 1257 462
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 460 1506
imp 1507 89
= 1257 617
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 616 1513
imp 1514 89
imp 1515 104
imp 1508 1516
all 1517
all 1518
all 1519
spec 630 364 907
spec 1520 127 1521
spec 1501 168 1522
spec 1470 5 1523
spec 1439 1241 1524
mp 1408 1525 907
= 562 364
imp 1527 89
all 1528
imp 1529 89
= 216 1328
imp 1531 89
all 1532
imp 1533 89
+ 1333 0
= 1182 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1534 1540
imp 1541 89
* 561 512
s 1543
= 7 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 5
= 519 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
= 1384 1411
imp 1558 89
all 1559
imp 1560 89
+ 1416 1382
= 519 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 1557 1569
imp 1542 1570
imp 1530 1571
+ 563 1
= 1573 512
imp 1574 89
all 1575
imp 1576 89
* 563 1182
s 1578
= 169 1579
imp 1580 89
all 1581
imp 1582 89
* 1 1579
+ 1584 17
= 1257 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1583 1590
imp 1591 89
* 563 519
s 1593
= 7 1594
imp 1595 89
all 1596
imp 1597 89
* 1 1594
+ 1599 5
= 690 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1598 1605
imp 1606 89
= 755 1442
imp 1608 89
all 1609
imp 1610 89
+ 1447 753
= 690 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
imp 1607 1619
imp 1592 1620
imp 1577 1621
all 1622
= 665 519
imp 1624 89
all 1625
imp 1626 89
* 283 1257
s 1628
= 169 1629
imp 1630 89
all 1631
imp 1632 89
v n11
* 1 1629
+ 1635 17
= 1634 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1633 1641
imp 1642 89
* 756 690
s 1644
= 755 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 753
= 1182 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1649 1656
imp 1657 89
imp 1497 1658
imp 1643 1659
imp 1627 1660
all 1661
all 1662
spec 1663 17 907
spec 1623 0 1664
spec 1572 1 1665
mp 724 1666 907
mp 1240 1667 907
mp 752 1668 907
mp 1396 1526 1669
mp 1242 1381 1670
intro 1671
imp 1191 89
= 216 1177
imp 1674 89
all 1675
imp 1676 89
+ 1183 0
= 1182 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1677 1683
imp 1684 89
imp 1673 1685
imp 1309 1686
spec 1687 17 907
mp 724 1688 907
mp 1228 1689 907
mp 1240 1672 1690
mp 1201 907 1691
intro 1692
+ 1 51
= 5 1694
= 5 168
subst 1277 5 168 907 1279
imp 1191 1175
imp 1175 1191
imp 1699 89
imp 1698 1700
imp 1701 89
imp 1175 1702
all 1703
= 665 283
imp 1705 89
all 1706
imp 1707 89
spec 92 168 907
mp 1708 907 1709
intro 907
mp 1698 907 1711
= 8 364
imp 1713 89
all 1714
imp 1715 89
= 794 1579
imp 1717 89
all 1718
imp 1719 89
+ 1584 51
= 1257 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1727 89
imp 1728 1266
imp 1716 1729
imp 1577 1730
= 169 519
imp 1732 89
all 1733
imp 1734 89
* 168 1257
s 1736
= 794 1737
imp 1738 89
all 1739
imp 1740 89
* 1 1737
+ 1742 51
= 1634 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1741 1748
imp 1749 89
* 6 1257
s 1751
= 794 1752
imp 1753 89
all 1754
imp 1755 89
* 1 1752
+ 1757 51
= 1634 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1756 1763
imp 1764 89
imp 1750 1765
imp 204 1766
imp 1735 1767
all 1768
spec 1769 112 907
spec 1731 1 1770
mp 1530 1771 907
mp 363 1772 1321
mp 1341 1773 907
intro 1774
mp 1699 1712 1775
intro 1776
intro 1777
gen 1778
mp 1704 1710 1779
intro 1780
subst 1276 168 5 1697 1781
intro 1782
= 1 283
subst 1277 5 1694 907 1279
= 1694 283
subst 1353 1 17 907 1355
+ 112 51
= 1788 1
+ 51 17
= 283 1
+ 17 51
+ 1 112
= 113 1793
spec 15 17 907
spec 1794 51 1795
= 1 1788
+ 17 0
s 1798
+ 112 0
s 1800
= 1801 193
add0 17
law 1803
refl 1799
law 1805
subst 1802 1798 17 1804 1806
addS 17 0
law 1808
subst 1789 1799 168 1807 1809
refl 1792
law 1811
subst 1797 1792 168 1810 1812
subst 1791 1792 1790 1796 1813
refl 168
law 1815
subst 1784 168 1790 1814 1816
subst 1789 1790 168 1817 1796
subst 1786 17 1 1787 1818
subst 1784 1694 5 1785 1819
mp 1696 1783 1820
intro 1821
+ 5 51
s 1823
+ 1824 1
= 1825 758
imp 1826 89
all 1827
imp 1828 89
+ 763 1823
= 512 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
spec 1439 1694 1524
mp 1408 1838 907
= 1825 1411
imp 1840 89
all 1841
imp 1842 89
+ 1416 1823
= 519 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1843 1849
imp 1850 89
imp 1557 1851
imp 1341 1852
imp 1530 1853
spec 1623 51 1664
spec 1854 1 1855
mp 724 1856 907
mp 1227 1857 907
mp 752 1858 907
mp 1837 1839 1859
mp 1695 1822 1860
intro 1861
spec 214 1 907
spec 213 17 1863
mp 264 1864 907
imp 423 89
spec 719 1 907
spec 718 17 1867
imp 883 180
imp 180 883
imp 1870 89
imp 1869 1871
spec 1211 1 907
mp 423 1873 907
mp 1869 907 907
intro 1875
intro 1876
mp 1872 1874 1877
intro 1878
dne 1879
imp 1341 1191
imp 363 1881
imp 1530 1882
* 168 1182
s 1884
= 794 1885
imp 1886 89
all 1887
imp 1888 89
* 1 1885
+ 1890 51
= 1257 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1889 1896
imp 1897 89
imp 1898 1266
imp 204 1899
imp 683 1900
all 1901
spec 1902 17 907
spec 1883 1 1903
mp 724 1904 907
= 25 168
imp 1906 89
all 1907
imp 1908 89
imp 186 108
imp 1909 1910
spec 124 193 1297
spec 1911 17 1912
spec 102 1 907
mp 102 1913 1914
mp 423 1915 907
mp 264 1905 1916
mp 1227 1917 907
mp 883 1880 1918
mp 180 984 1919
intro 1920
mp 1866 1868 1921
mp 121 1865 1922
mp 1277 1862 1923
mp 1201 907 1924
intro 1925
mp 1228 1693 1926
intro 1927
dne 1928
intro 1929
mp 1212 907 907
intro 1931
intro 1932
mp 1214 907 1933
intro 1934
dne 1935
mp 1212 1930 1936
intro 1937
mp 264 907 907
intro 1939
intro 1940
mp 1214 907 1941
intro 1942
dne 1943
mp 264 1938 1944
intro 1945
= 113 127
imp 1947 89
all 1948
imp 1949 89
= 128 364
imp 1951 89
all 1952
imp 1953 89
imp 1309 1271
all 1955
imp 1956 89
imp 363 1957
imp 1958 89
imp 1557 1959
imp 1954 1960
spec 1961 1 907
= 128 561
imp 1963 89
all 1964
imp 1965 89
= 562 5
imp 1967 89
all 1968
imp 1969 89
imp 1970 635
imp 1966 1971
+ 364 1
= 1973 17
imp 1974 89
all 1975
imp 1976 89
= 1973 5
imp 1978 89
all 1979
imp 1980 89
imp 108 1981
imp 1977 1982
all 1983
spec 125 17 907
spec 1984 168 1985
spec 1972 112 1986
mp 1290 1987 1301
mp 724 1988 907
mp 1950 1962 1989
mp 752 1990 907
mp 1215 1946 1991
mp 1201 907 1992
intro 1993
gen 1994
mp 1150 1167 1995
intro 1996
dne 1997
intro 1998
intro 1999
gen 2000
intro 2001
gen 2002
mp 938 1148 2003
intro 2004
intro 2005
intro 2006
intro 2007
gen 2008
gen 2009
gen 2010
gen 2011
gen 2012
mp 906 908 2013
intro 2014
intro 2015
imp 204 89
spec 559 1 907
spec 558 5 2018
mp 2017 2019 907
mp 186 907 2020
intro 2021
dne 2022
intro 2023
gen 2024
gen 2025
mp 720 2016 2026
intro 2027
imp 363 268
imp 229 2029
all 2030
+ 364 17
+ 2032 1
= 2033 5
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
imp 2040 89
imp 229 2041
imp 2042 89
imp 2043 89
all 2044
+ 512 112
+ 2046 1
= 2047 5
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 271 2052
imp 2053 89
imp 2054 89
imp 229 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
spec 281 113 907
spec 2060 5 2061
* 563 5
s 2063
= 562 2064
imp 2065 89
all 2066
imp 2067 89
* 1 2064
+ 2069 127
= 17 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2068 2075
imp 2076 89
* 168 690
s 2078
= 7 2079
imp 2080 89
all 2081
imp 2082 89
* 1 2079
+ 2084 5
= 1182 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2083 2090
imp 2091 89
imp 2092 325
imp 1735 2093
all 2094
all 2095
imp 2096 89
imp 2077 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 699 650
imp 683 2106
all 2107
all 2108
imp 2109 89
all 2110
imp 1716 268
imp 229 2112
all 2113
+ 512 1
= 2115 5
imp 2116 89
all 2117
imp 2118 89
imp 2092 650
imp 1735 2120
all 2121
all 2122
imp 2123 89
all 2124
imp 2125 89
imp 2119 2126
imp 2114 2127
imp 229 2128
+ 519 1
= 2130 5
imp 2131 89
all 2132
imp 2133 89
= 7 1885
imp 2135 89
all 2136
imp 2137 89
+ 1890 5
= 1257 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 650
imp 511 2147
all 2148
all 2149
imp 2150 89
all 2151
imp 2152 89
imp 2134 2153
imp 271 2154
imp 229 2155
all 2156
+ 690 1
= 2158 5
imp 2159 89
all 2160
imp 2161 89
= 1634 521
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 518 2167
imp 2168 89
imp 2169 650
imp 511 2170
all 2171
all 2172
imp 2173 89
all 2174
imp 2175 89
imp 2162 2176
imp 271 2177
imp 229 2178
all 2179
all 2180
spec 663 127 907
spec 2181 112 2182
spec 2157 17 2183
spec 2129 1 2184
mp 229 2185 907
mp 2031 2186 907
= 1973 2032
imp 2188 89
all 2189
imp 2190 89
= 2115 2046
imp 2192 89
all 2193
imp 2194 89
imp 2051 2119
imp 2195 2196
= 2130 17
imp 2198 89
all 2199
imp 2200 89
imp 108 2134
imp 2201 2202
all 2203
+ 127 5
spec 125 127 907
spec 2204 2205 2206
spec 2197 1 2207
= 2205 2205
spec 2189 5 907
refl 2205
law 2211
mp 2209 2210 2212
intro 2213
mp 2191 2208 2214
mp 2037 2215 907
mp 1981 2187 2216
s 512
* 2218 5
s 2219
= 1573 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 364
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
= 169 690
imp 2234 89
all 2235
imp 2236 89
imp 2146 325
imp 2237 2238
all 2239
all 2240
imp 2241 89
imp 2233 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
* 563 112
s 2251
= 562 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 127
= 5 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
= 7 381
imp 2266 89
all 2267
imp 2268 89
* 1 381
+ 2270 5
= 127 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
= 112 2271
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2269 2283
imp 2284 89
imp 2278 2285
imp 1735 2286
all 2287
all 2288
imp 2289 89
imp 2265 2290
imp 2291 89
imp 2292 89
all 2293
imp 1716 416
imp 229 2295
all 2296
= 8 512
imp 2298 89
all 2299
imp 2300 89
imp 2301 497
imp 229 2302
all 2303
* 2218 127
s 2305
= 169 2306
imp 2307 89
all 2308
imp 2309 89
* 1 2306
+ 2311 17
= 5 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
= 364 521
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 518 2324
imp 2325 89
imp 2326 535
imp 2237 2327
all 2328
all 2329
imp 2330 89
imp 2319 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 264 2336
imp 2304 2337
imp 493 2338
imp 264 368
imp 229 2340
all 2341
= 169 384
imp 2343 89
all 2344
imp 2345 89
+ 744 17
= 5 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2346 2352
imp 2353 89
= 512 692
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 689 2359
imp 2360 89
= 112 692
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 689 2366
imp 2367 89
imp 2361 2368
imp 511 2369
all 2370
all 2371
imp 2372 89
imp 2354 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 363 2378
imp 2342 2379
imp 359 2380
all 2381
spec 551 1 907
spec 550 5 2383
spec 2382 112 2384
spec 2339 17 2385
mp 225 2386 907
mp 2297 2387 907
= 2047 17
imp 2389 89
all 2390
imp 2391 89
= 113 2046
imp 2393 89
all 2394
imp 2395 89
+ 519 127
= 128 2397
imp 2398 89
all 2399
imp 2400 89
+ 2397 1
= 2402 5
imp 2403 89
all 2404
imp 2405 89
imp 2406 635
imp 2401 2407
spec 1984 2032 1985
spec 2408 5 2409
+ 17 364
= 2411 2032
spec 2394 364 907
spec 1794 364 1795
mp 2412 2413 2414
intro 2415
mp 2396 2410 2416
mp 2392 2417 907
mp 117 2388 2418
+ 2218 1
s 519
* 2421 5
s 2422
= 2420 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 512
= 17 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
= 169 1182
imp 2437 89
all 2438
imp 2439 89
= 7 1737
imp 2441 89
all 2442
imp 2443 89
+ 1742 5
= 1634 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2444 2450
imp 2451 89
imp 2452 325
imp 2440 2453
all 2454
all 2455
imp 2456 89
imp 2436 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
spec 2463 1 907
imp 2092 2285
imp 1735 2467
all 2468
all 2469
imp 2470 89
imp 2265 2471
imp 2472 89
spec 2245 17 907
mp 2265 907 907
= 665 690
imp 2476 89
all 2477
imp 2478 89
= 364 1106
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 1105 2484
imp 2485 89
= 127 1106
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 1105 2491
imp 2492 89
imp 2486 2493
imp 2479 2494
= 364 692
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 689 2500
imp 2501 89
imp 2361 2502
imp 2440 2503
all 2504
spec 2505 5 907
spec 2495 1 2506
mp 1735 2507 907
* 283 1182
s 2509
= 7 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 5
= 1257 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
imp 2523 2486
imp 2479 2524
imp 2452 2361
imp 2440 2526
all 2527
spec 2528 5 907
spec 2525 1 2529
mp 1735 2530 907
mp 2092 2531 907
mp 2278 2508 2532
intro 2533
intro 2534
gen 2535
gen 2536
mp 2470 2475 2537
intro 2538
mp 2473 2474 2539
intro 2540
mp 2247 2466 2541
intro 2542
intro 2543
mp 2289 907 907
intro 2545
intro 2546
mp 2291 907 2547
intro 2548
dne 2549
mp 2289 2544 2550
intro 2551
intro 2475
intro 2553
mp 2291 907 2554
intro 2555
dne 2556
mp 2265 2552 2557
intro 2558
mp 2292 2559 907
mp 2465 907 2560
intro 2561
gen 2562
mp 2294 2419 2563
intro 2564
dne 2565
mp 2250 907 2566
intro 2567
gen 2568
mp 2111 2217 2569
intro 2570
dne 2571
intro 2572
mp 2037 907 907
intro 2574
intro 2575
mp 2039 907 2576
intro 2577
dne 2578
mp 2037 2573 2579
intro 2580
mp 2031 907 907
intro 2582
intro 2583
mp 2039 907 2584
intro 2585
dne 2586
mp 2031 2581 2587
intro 2588
mp 2040 907 907
intro 2590
intro 2591
mp 2042 907 2592
intro 2593
dne 2594
mp 2040 2589 2595
intro 2596
mp 229 907 907
intro 2598
intro 2599
mp 2042 907 2600
intro 2601
dne 2602
mp 229 2597 2603
intro 2604
mp 2043 2605 907
mp 2105 907 2606
intro 2607
gen 2608
mp 2045 2062 2609
intro 2610
dne 2611
gen 2612
gen 2613
gen 2614
gen 2615
mp 716 2028 2616
intro 2617
= 169 127
imp 2619 89
all 2620
imp 2621 89
imp 699 2285
imp 2622 2623
all 2624
all 2625
imp 2626 89
all 2627
imp 2628 89
imp 264 2629
all 2630
= 25 17
imp 2632 89
all 2633
imp 2634 89
spec 2630 5 907
spec 92 5 907
mp 2635 2636 2637
intro 2638
= 169 561
imp 2640 89
all 2641
imp 2642 89
imp 2643 2623
all 2644
all 2645
imp 2646 89
all 2647
imp 2648 89
imp 423 2649
imp 2630 2650
all 2651
imp 988 651
all 2653
all 2654
imp 2655 89
all 2656
imp 2657 89
imp 942 2658
ind 2630
= 512 2271
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2269 2665
imp 2666 89
= 0 318
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 307 2672
imp 2673 89
imp 2667 2674
imp 988 2675
all 2676
all 2677
spec 2656 0 907
= 169 17
imp 2680 89
all 2681
imp 2682 89
spec 181 5 907
= 665 0
imp 2685 89
all 2686
imp 2687 89
imp 97 998
imp 2688 2689
= 562 17
imp 2691 89
all 2692
imp 2693 89
imp 108 1970
imp 2694 2695
all 2696
spec 125 6 907
spec 2697 0 2698
spec 2690 5 2699
mp 988 2700 907
spec 97 5 907
mp 942 2701 2702
mp 2683 2684 2703
intro 2704
dne 2705
intro 2706
intro 2707
gen 2708
gen 2709
mp 2678 2679 2710
intro 2711
intro 2712
mp 2659 2660 2713
= 169 563
imp 2715 89
all 2716
imp 2717 89
imp 2092 535
imp 2718 2719
all 2720
all 2721
imp 2722 89
all 2723
imp 2724 89
imp 1113 89
all 2726
imp 699 89
all 2728
imp 2729 89
= 1182 318
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 307 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
all 2740
spec 335 364 907
spec 2741 127 2742
spec 2730 5 2743
= 169 2218
imp 2745 89
all 2746
imp 2747 89
imp 2146 2368
imp 2748 2749
all 2750
all 2751
imp 2752 89
all 2753
imp 2754 89
* 561 364
s 2756
= 169 2757
imp 2758 89
all 2759
imp 2760 89
* 1 2757
+ 2762 17
= 5 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2761 2768
imp 2769 89
imp 2502 2368
imp 683 2771
all 2772
all 2773
imp 2774 89
imp 2770 2775
imp 2776 89
imp 2777 89
all 2778
= 216 364
imp 2780 89
all 2781
imp 2782 89
= 59 512
imp 2784 89
all 2785
imp 2786 89
imp 1716 2787
imp 229 2788
all 2789
* 563 512
s 2791
= 169 2792
imp 2793 89
all 2794
imp 2795 89
* 1 2792
+ 2797 17
= 5 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2796 2803
imp 2804 89
= 512 2085
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2083 2810
imp 2811 89
= 112 2085
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2083 2817
imp 2818 89
imp 2812 2819
imp 1735 2820
all 2821
all 2822
imp 2823 89
imp 2805 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 1716 2829
imp 2790 2830
imp 2783 2831
= 216 512
imp 2833 89
all 2834
imp 2835 89
= 59 519
imp 2837 89
all 2838
imp 2839 89
imp 264 2840
imp 229 2841
all 2842
= 5 732
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 730 2848
imp 2849 89
= 519 2139
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2138 2855
imp 2856 89
= 112 2139
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2138 2862
imp 2863 89
imp 2857 2864
imp 511 2865
all 2866
all 2867
imp 2868 89
imp 2850 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2301 2874
imp 2843 2875
imp 2836 2876
all 2877
= 690 521
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 518 2883
imp 2884 89
imp 2885 535
imp 511 2886
all 2887
all 2888
imp 2889 89
imp 507 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 264 2895
imp 500 2896
imp 493 2897
all 2898
all 2899
spec 551 5 907
spec 2900 112 2901
spec 2878 17 2902
spec 2832 1 2903
mp 359 2904 907
= 8 519
imp 2906 89
all 2907
imp 2908 89
imp 2909 2787
imp 229 2910
spec 2911 1 907
mp 229 2912 907
= 128 512
imp 2914 89
all 2915
imp 2916 89
= 25 364
imp 2918 89
all 2919
imp 2920 89
imp 1981 108
imp 2921 2922
spec 124 112 1297
spec 2923 364 2924
mp 363 2925 907
mp 2917 2926 907
mp 2301 2913 2927
intro 2928
intro 2929
gen 2930
mp 371 2905 2931
= 2130 127
imp 2933 89
all 2934
imp 2935 89
= 25 690
imp 2937 89
all 2938
imp 2939 89
imp 2162 108
imp 2940 2941
spec 124 512 1297
spec 2942 112 2943
* 561 519
s 2945
= 7 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 5
= 690 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
= 8 690
imp 2960 89
all 2961
imp 2962 89
imp 2959 2963
= 8 1182
imp 2965 89
all 2966
imp 2967 89
imp 2092 2968
all 2969
= 1257 318
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 307 2975
imp 2976 89
= 8 1257
imp 2978 89
all 2979
imp 2980 89
imp 2977 2981
all 2982
all 2983
spec 556 512 907
spec 2984 364 2985
spec 2970 17 2986
spec 2964 1 2987
mp 1113 2988 907
mp 2909 2944 2989
mp 2936 2990 907
mp 363 2932 2991
= 169 2421
imp 2993 89
all 2994
imp 2995 89
imp 2452 2819
imp 2996 2997
all 2998
all 2999
imp 3000 89
all 3001
imp 3002 89
spec 3001 1 907
= 5 364
imp 3005 89
= 512 1490
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 1489 3011
imp 3012 89
= 127 1490
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 1489 3018
imp 3019 89
imp 3013 3020
imp 1627 3021
= 364 2139
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 2138 3027
imp 3028 89
imp 2857 3029
imp 2237 3030
all 3031
spec 3032 5 907
spec 3022 1 3033
mp 683 3034 907
= 7 1629
imp 3036 89
all 3037
imp 3038 89
+ 1635 5
= 1634 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3039 3045
imp 3046 89
imp 3047 3013
imp 1627 3048
* 168 1634
s 3050
= 7 3051
imp 3052 89
all 3053
imp 3054 89
v n12
* 1 3051
+ 3057 5
= 3056 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3055 3063
imp 3064 89
imp 3065 2857
imp 2237 3066
all 3067
spec 3068 5 907
spec 3049 1 3069
mp 683 3070 907
mp 2146 3071 907
mp 2502 3035 3072
intro 3073
= 25 512
imp 3075 89
all 3076
imp 3077 89
imp 1437 89
imp 3079 998
imp 121 3080
spec 210 5 907
spec 3081 364 3082
= 665 6
imp 3084 89
all 3085
imp 3086 89
imp 3087 121
spec 252 5 907
spec 3088 364 3089
mp 2748 3090 907
mp 3078 3083 3091
mp 3006 3092 907
mp 683 3074 3093
mp 2368 907 3094
intro 3095
= 169 1177
imp 3097 89
all 3098
imp 3099 89
+ 1183 17
= 127 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3100 3106
imp 3107 89
subst 1277 5 364 907 1279
* 2218 1182
s 3110
= 7 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 5
= 1257 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
* 2421 690
s 3125
= 7 3126
imp 3127 89
all 3128
imp 3129 89
* 1 3126
+ 3131 5
= 127 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 3130 3137
imp 3138 89
= 562 3111
imp 3140 89
all 3141
imp 3142 89
+ 3116 127
= 1257 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3143 3149
imp 3150 89
* 2421 1257
s 3152
= 1573 3153
imp 3154 89
all 3155
imp 3156 89
* 1 3153
+ 3158 364
= 1634 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3157 3164
imp 3165 89
= 7 3153
imp 3167 89
all 3168
imp 3169 89
+ 3158 5
= 1634 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3170 3176
imp 3177 89
= 127 1
imp 3178 3179
imp 3166 3180
s 690
* 3182 1634
s 3183
= 169 3184
imp 3185 89
all 3186
imp 3187 89
* 1 3184
+ 3189 17
= 3056 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3188 3195
imp 3196 89
= 7 3184
imp 3198 89
all 3199
imp 3200 89
+ 3189 5
= 3056 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3201 3207
imp 3208 89
imp 3209 104
imp 3197 3210
all 3211
* 283 3056
s 3213
= 169 3214
imp 3215 89
all 3216
imp 3217 89
v n13
* 1 3214
+ 3220 17
= 3219 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3218 3226
imp 3227 89
= 7 3214
imp 3229 89
all 3230
imp 3231 89
+ 3220 5
= 3219 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3232 3238
imp 3239 89
imp 3240 104
imp 3228 3241
all 3242
all 3243
v n14
= 3245 462
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 460 3250
imp 3251 89
= 3245 617
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 616 3257
imp 3258 89
imp 3259 104
imp 3252 3260
all 3261
all 3262
all 3263
spec 630 1182 907
spec 3264 690 3265
spec 3244 364 3266
spec 3212 112 3267
spec 3181 1 3268
mp 3151 3269 907
mp 3124 3270 907
subst 3139 112 1 3271 907
intro 3272
= 169 1752
imp 3274 89
all 3275
imp 3276 89
+ 1757 17
= 1634 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3277 3283
imp 3284 89
= 1 512
refl 364
law 3287
subst 3286 364 5 3109 3288
subst 3285 5 364 3289 907
mp 3124 3273 3290
subst 3108 364 5 3109 3291
mp 2368 907 3292
intro 3293
mp 3006 3096 3294
intro 3295
dne 3296
intro 3297
intro 3298
gen 3299
gen 3300
mp 2752 3004 3301
intro 3302
intro 3303
mp 2774 907 907
intro 3305
intro 3306
mp 2776 907 3307
intro 3308
dne 3309
mp 2774 3304 3310
intro 3311
mp 2770 907 907
intro 3313
intro 3314
mp 2776 907 3315
intro 3316
dne 3317
mp 2770 3312 3318
intro 3319
mp 2777 3320 907
mp 3003 907 3321
intro 3322
gen 3323
mp 2779 2992 3324
intro 3325
dne 3326
mp 2755 907 3327
intro 3328
gen 3329
mp 2727 2744 3330
intro 3331
dne 3332
mp 2725 907 3333
intro 3334
gen 3335
mp 2628 1939 3336
intro 3337
dne 3338
intro 3339
mp 264 3340 1916
intro 3341
intro 3342
gen 3343
mp 2652 2714 3344
mp 2631 2639 3345
intro 3346
intro 3347
intro 3348
gen 3349
gen 3350
gen 3351
gen 3352
mp 664 2618 3353
intro 3354
+ 470 5
= 3356 364
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 616 3361
imp 3362 89
+ 470 17
= 3364 364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 460 3369
imp 3370 89
= 665 2757
imp 3372 89
all 3373
imp 3374 89
* 2757 1
+ 3376 112
= 3377 512
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3375 3382
imp 3383 89
= 7 2757
imp 3385 89
all 3386
imp 3387 89
+ 3376 5
= 3389 512
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3388 3394
imp 3395 89
imp 3396 1437
imp 3384 3397
* 2792 1
+ 3399 17
= 3400 519
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 2796 3405
imp 3406 89
= 7 2792
imp 3408 89
all 3409
imp 3410 89
+ 3399 5
= 3412 519
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3411 3417
imp 3418 89
imp 3419 104
imp 3407 3420
all 3421
= 587 690
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 586 3427
imp 3428 89
= 289 690
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 287 3434
imp 3435 89
imp 3436 104
imp 3429 3437
all 3438
all 3439
spec 606 127 907
spec 3440 302 3441
spec 3422 5 3442
spec 3398 1 3443
+ 2762 5
= 512 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3388 3450
imp 3451 89
imp 3452 3396
* 514 1
+ 3454 5
= 3455 519
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 518 3460
imp 3461 89
imp 528 3462
all 3463
= 309 690
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 307 3469
imp 3470 89
imp 1160 3471
all 3472
all 3473
spec 611 127 907
spec 3474 112 3475
spec 3464 17 3476
spec 3453 5 3477
mp 469 3478 907
mp 3371 3444 3479
spec 3453 1 3477
mp 624 3481 907
mp 3363 3480 3482
intro 3483
intro 3484
gen 3485
gen 3486
gen 3487
gen 3488
gen 3489
mp 631 3355 3490
intro 3491
mp 307 907 907
intro 3493
intro 3494
mp 324 907 3495
intro 3496
dne 3497
mp 307 907 3498
mp 322 907 907
intro 3500
intro 3501
mp 324 907 3502
intro 3503
dne 3504
spec 3366 1 907
* 428 5
+ 3507 17
= 3508 1
= 1 364
refl 127
law 3511
subst 3510 127 318 907 3512
= 3508 42
= 470 461
spec 66 303 907
spec 3515 1 3516
refl 309
law 3518
subst 3514 308 317 3517 3519
subst 3509 318 127 3513 3520
mp 310 3506 3521
intro 3522
mp 3368 907 3523
intro 3524
gen 3525
mp 321 3505 3526
intro 3527
dne 3528
mp 313 3499 3529
intro 3530
intro 3531
gen 3532
gen 3533
gen 3534
gen 3535
mp 612 3492 3536
intro 3537
imp 573 89
all 3539
= 112 17
+ 568 17
= 569 3542
+ 1 127
= 3544 1793
= 127 112
imp 3545 3546
+ 1 364
= 3548 13
= 364 5
imp 3549 3550
all 3551
spec 46 112 907
spec 3552 17 3553
spec 3547 568 3554
* 563 17
+ 3556 127
= 3557 1
= 512 1
* 563 1
+ 3560 112
+ 3556 112
= 3561 3562
imp 264 1437
imp 121 3564
spec 214 5 907
spec 3565 1 3566
= 665 563
imp 3568 89
all 3569
imp 3570 89
= 562 2218
imp 3572 89
all 3573
imp 3574 89
+ 2063 112
= 3576 512
+ 3560 127
= 3578 512
imp 3579 204
imp 3577 3580
imp 3575 3581
= 1573 2421
imp 3583 89
all 3584
imp 3585 89
+ 2219 127
= 3587 519
* 2218 1
+ 3589 364
= 3590 519
imp 3591 204
imp 3588 3592
imp 3586 3593
all 3594
= 2420 3182
imp 3596 89
all 3597
imp 3598 89
+ 2422 364
= 3600 690
* 2421 1
+ 3602 17
= 3603 690
imp 3604 204
imp 3601 3605
imp 3599 3606
all 3607
all 3608
s 1182
= 562 3610
imp 3611 89
all 3612
imp 3613 89
* 3182 5
+ 3615 112
= 3616 1182
* 3182 1
+ 3618 17
= 3619 1182
imp 3620 204
imp 3617 3621
imp 3614 3622
all 3623
all 3624
all 3625
= 569 1257
= 572 1257
imp 3628 204
imp 3627 3629
imp 567 3630
all 3631
all 3632
all 3633
all 3634
spec 581 364 907
spec 3635 127 3636
spec 3626 17 3637
spec 3609 112 3638
spec 3595 1 3639
spec 3582 5 3640
mp 3571 3641 907
mp 573 3642 907
mp 570 3643 907
mp 108 3567 3644
= 1573 2218
imp 3646 89
all 3647
imp 3648 89
= 3557 512
= 3561 512
imp 3651 264
imp 3650 3652
imp 3649 3653
= 2420 2421
imp 3655 89
all 3656
imp 3657 89
+ 2219 364
= 3659 519
+ 3589 127
= 3661 519
imp 3662 204
imp 3660 3663
imp 3658 3664
all 3665
+ 2421 1
= 3667 3182
imp 3668 89
all 3669
imp 3670 89
+ 2422 512
= 3672 690
imp 3673 3605
imp 3671 3674
all 3675
all 3676
spec 3626 112 3637
spec 3677 17 3678
spec 3666 5 3679
spec 3654 1 3680
mp 567 3681 907
mp 570 3682 907
mp 573 3683 907
mp 204 3645 3684
subst 1277 5 1 3685 1279
subst 1353 1 5 3686 1355
refl 3542
law 3688
subst 3563 5 1 3687 3689
= 1 3576
refl 572
law 3692
subst 3691 572 364 907 3693
subst 3559 572 3542 3690 3694
subst 3558 364 3542 3695 907
mp 3543 3555 3696
mp 3541 907 3697
intro 3698
gen 3699
mp 3540 907 3700
intro 3701
dne 3702
mp 37 907 3703
intro 3704
gen 3705
mp 590 907 3706
intro 3707
dne 3708
intro 3709
mp 598 907 907
intro 3711
intro 3712
mp 600 907 3713
intro 3714
dne 3715
mp 598 3710 3716
intro 3717
mp 287 907 907
intro 3719
intro 3720
mp 600 907 3721
intro 3722
dne 3723
mp 287 3718 3724
intro 3725
mp 601 3726 907
intro 3727
mp 591 907 907
intro 3729
intro 3730
mp 593 907 3731
intro 3732
dne 3733
mp 591 3728 3734
intro 3735
mp 586 907 907
intro 3737
intro 3738
mp 593 907 3739
intro 3740
dne 3741
mp 586 3736 3742
intro 3743
mp 594 3744 907
intro 3745
intro 3746
gen 3747
gen 3748
gen 3749
gen 3750
mp 607 3538 3751
intro 3752
s 3557
+ 3754 1
= 3755 3557
imp 3756 89
all 3757
imp 3758 89
spec 181 569 907
+ 3576 1
= 3761 3557
imp 3762 89
all 3763
imp 3764 89
= 3755 3576
imp 3766 89
all 3767
imp 3768 89
* 2218 112
+ 3770 364
s 3771
+ 3772 1
* 2218 17
+ 3774 127
= 3773 3775
imp 3776 89
all 3777
imp 3778 89
+ 3775 1
= 3780 5
imp 3781 89
all 3782
imp 3783 89
= 3773 5
imp 3785 89
all 3786
imp 3787 89
imp 3784 3788
imp 3779 3789
* 2421 127
+ 3791 512
s 3792
+ 3793 1
= 3794 17
imp 3795 89
all 3796
imp 3797 89
= 3794 5
imp 3799 89
all 3800
imp 3801 89
imp 108 3802
imp 3798 3803
all 3804
s 569
spec 125 3806 907
spec 3805 572 3807
spec 3790 569 3808
+ 3556 563
+ 3810 1
= 3811 3576
imp 3812 89
all 3813
imp 3814 89
= 3755 3810
imp 3816 89
all 3817
imp 3818 89
+ 3770 2218
= 3773 3820
imp 3821 89
all 3822
imp 3823 89
+ 3820 1
= 3825 5
imp 3826 89
all 3827
imp 3828 89
imp 3829 3788
imp 3824 3830
+ 568 561
spec 3805 3832 3807
spec 3831 572 3833
+ 3556 561
+ 3835 1
= 3836 3810
imp 3837 89
all 3838
imp 3839 89
= 3755 3835
imp 3841 89
all 3842
imp 3843 89
+ 3770 563
= 3773 3845
imp 3846 89
all 3847
imp 3848 89
+ 3845 1
= 3850 5
imp 3851 89
all 3852
imp 3853 89
imp 3854 3788
imp 3849 3855
+ 568 283
spec 3805 3857 3807
spec 3856 3832 3858
= 3806 3857
= 3754 1
imp 3861 3788
spec 110 3806 907
spec 3862 3857 3863
= 1 3835
addS 568 112
law 3866
refl 3857
law 3868
subst 3865 3857 3806 3867 3869
mp 3860 3864 3870
mp 3844 3859 3871
+ 3556 1
= 3873 3556
imp 3874 89
all 3875
imp 3876 89
+ 3770 1
= 3878 3770
imp 3879 89
all 3880
imp 3881 89
= 1573 5
imp 3883 89
all 3884
imp 3885 89
+ 3770 5
= 3850 3887
imp 3888 89
all 3889
imp 3890 89
imp 3886 3891
imp 3882 3892
+ 3791 1
= 3894 3791
imp 3895 89
all 3896
imp 3897 89
+ 3791 17
+ 3899 1
+ 3791 5
= 3900 3901
imp 3902 89
all 3903
imp 3904 89
imp 108 3905
imp 3898 3906
all 3907
* 3182 364
+ 3909 1
= 3910 112
imp 3911 89
all 3912
imp 3913 89
+ 3909 17
+ 3915 1
= 3916 135
imp 3917 89
all 3918
imp 3919 89
imp 108 3920
imp 3914 3921
all 3922
all 3923
spec 144 568 907
spec 3924 568 3925
spec 3908 283 3926
spec 3893 561 3927
spec 92 568 907
mp 3877 3928 3929
mp 567 3930 907
mp 3840 3872 3931
mp 3819 3834 3932
+ 2063 1
= 3934 3576
imp 3935 89
all 3936
imp 3937 89
= 3811 2063
imp 3939 89
all 3940
imp 3941 89
= 3825 3774
imp 3943 89
all 3944
imp 3945 89
+ 3774 1
= 3947 5
imp 3948 89
all 3949
imp 3950 89
imp 3951 3829
imp 3946 3952
+ 3791 2421
+ 3954 1
= 3955 17
imp 3956 89
all 3957
imp 3958 89
= 3955 5
imp 3960 89
all 3961
imp 3962 89
imp 108 3963
imp 3959 3964
all 3965
spec 125 3832 907
spec 3966 571 3967
spec 3953 572 3968
* 563 168
+ 3970 1
= 3971 2063
imp 3972 89
all 3973
imp 3974 89
= 3811 3970
imp 3976 89
all 3977
imp 3978 89
* 2218 283
= 3825 3980
imp 3981 89
all 3982
imp 3983 89
+ 3980 1
= 3985 5
imp 3986 89
all 3987
imp 3988 89
imp 3989 3829
imp 3984 3990
* 561 6
spec 3966 3992 3967
spec 3991 571 3993
= 3832 3992
= 3810 1
imp 3996 3829
spec 110 3832 907
spec 3997 3992 3998
= 1 3970
mulS 561 5
law 4001
refl 3992
law 4003
subst 4000 3992 3832 4002 4004
mp 3995 3999 4005
mp 3979 3994 4006
= 1573 563
imp 4008 89
all 4009
imp 4010 89
= 2420 2218
imp 4012 89
all 4013
imp 4014 89
= 3985 2219
imp 4016 89
all 4017
imp 4018 89
imp 998 4019
imp 4015 4020
= 3667 2421
imp 4022 89
all 4023
imp 4024 89
* 2421 17
+ 4026 1
= 4027 2422
imp 4028 89
all 4029
imp 4030 89
imp 108 4031
imp 4025 4032
all 4033
+ 3182 1
= 4035 112
imp 4036 89
all 4037
imp 4038 89
* 3182 17
+ 4040 1
= 4041 148
imp 4042 89
all 4043
imp 4044 89
imp 108 4045
imp 4039 4046
all 4047
all 4048
spec 157 561 907
spec 4049 561 4050
spec 4034 6 4051
spec 4021 1 4052
spec 92 561 907
mp 4011 4053 4054
mp 186 4055 907
mp 3975 4007 4056
mp 3942 3969 4057
= 572 572
spec 3936 17 907
mp 4059 4060 3693
intro 4061
mp 3938 4058 4062
mp 3815 3933 4063
mp 3769 3809 4064
= 572 569
= 3576 1
imp 4067 3784
spec 110 572 907
spec 4068 569 4069
= 1 3557
refl 569
law 4072
subst 4071 569 364 907 4073
subst 4067 364 569 4074 907
mp 4066 4070 4075
mp 3765 4065 4076
mp 3759 3760 4077
intro 4078
mp 186 4079 2020
intro 4080
dne 4081
intro 4082
intro 4083
intro 4084
gen 4085
gen 4086
gen 4087
gen 4088
gen 4089
gen 4090
mp 582 3753 4091
intro 4092
imp 1353 89
spec 209 5 1317
imp 272 264
spec 206 5 907
spec 4096 1 4097
mp 200 4098 907
mp 204 4095 4099
imp 1437 121
spec 110 5 907
spec 4101 1 4102
subst 1353 1 5 907 1355
mp 104 4103 4104
mp 108 907 4105
intro 4106
mp 4094 4100 4107
intro 4108
gen 4109
gen 4110
mp 560 4093 4111
intro 4112
+ 5 317
= 4114 127
spec 2919 317 907
* 5 428
+ 17 4117
= 4118 1
= 25 42
spec 15 5 907
spec 4120 317 4121
subst 4119 318 127 3513 4122
mp 4115 4116 4123
intro 4124
mp 2921 907 4125
intro 4126
gen 4127
mp 321 3505 4128
intro 4129
dne 4130
intro 4131
gen 4132
gen 4133
gen 4134
gen 4135
mp 557 4113 4136
intro 4137
* 796 1
* 2757 17
s 4140
= 4139 4141
imp 4142 89
all 4143
imp 4144 89
imp 1205 4145
all 4146
imp 4147 89
all 4148
imp 204 368
imp 229 4150
all 4151
* 843 1
* 1088 17
s 4154
= 4153 4155
imp 4156 89
all 4157
imp 4158 89
imp 423 4159
all 4160
imp 4161 89
all 4162
imp 4163 89
imp 4152 4164
imp 359 4165
spec 442 17 907
spec 4166 5 4167
mp 493 4168 907
mp 500 4169 907
+ 2762 112
= 5 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 3375 4176
imp 4177 89
imp 699 2368
imp 683 4179
all 4180
all 4181
imp 4182 89
imp 4178 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
s 3507
* 427 364
+ 4190 17
* 4189 4191
+ 364 4192
= 4193 462
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 460 4198
imp 4199 89
* 2792 112
s 4201
* 2791 519
+ 4203 127
* 4202 4204
+ 519 4205
= 4206 521
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 518 4211
imp 4212 89
imp 528 4213
imp 511 4214
all 4215
all 4216
imp 4217 89
imp 4200 4218
imp 4219 89
s 308
* 302 127
+ 4222 5
* 4221 4223
+ 127 4224
spec 4186 4225 907
= 25 427
imp 4227 89
all 4228
imp 4229 89
imp 121 3087
spec 175 5 907
spec 4231 302 4232
= 128 427
imp 4234 89
all 4235
imp 4236 89
= 113 364
imp 4238 89
all 4239
imp 4240 89
imp 1981 121
imp 4241 4242
= 128 17
imp 4244 89
all 4245
imp 4246 89
imp 108 635
imp 4247 4248
all 4249
spec 125 5 907
spec 4250 112 4251
spec 4243 302 4252
mp 1294 4253 907
+ 1028 1
= 4255 427
imp 4256 89
all 4257
imp 4258 89
= 128 1028
imp 4260 89
all 4261
imp 4262 89
= 1973 1057
imp 4264 89
all 4265
imp 4266 89
+ 1057 1
= 4268 5
imp 4269 89
all 4270
imp 4271 89
imp 4272 1981
imp 4267 4273
= 2115 17
imp 4275 89
all 4276
imp 4277 89
imp 108 2119
imp 4278 4279
all 4280
spec 125 112 907
spec 4281 943 4282
spec 4274 302 4283
= 112 943
imp 3179 1981
spec 110 112 907
spec 4286 943 4287
= 1 1028
spec 56 112 907
refl 943
law 4291
subst 4289 943 112 4290 4292
mp 4285 4288 4293
mp 4263 4284 4294
= 128 127
imp 4296 89
all 4297
imp 4298 89
= 216 283
imp 4300 89
all 4301
imp 4302 89
= 216 561
imp 4304 89
all 4305
imp 4306 89
= 4268 568
imp 4308 89
all 4309
imp 4310 89
imp 1981 4311
imp 4307 4312
= 216 563
imp 4314 89
all 4315
imp 4316 89
+ 778 1
= 4318 2063
imp 4319 89
all 4320
imp 4321 89
imp 108 4322
imp 4317 4323
all 4324
= 4318 148
imp 4326 89
all 4327
imp 4328 89
imp 108 4329
imp 493 4330
all 4331
all 4332
spec 157 51 907
spec 4333 168 4334
spec 4325 112 4335
spec 4313 112 4336
spec 220 17 907
mp 4303 4337 4338
spec 92 112 907
mp 4299 4339 4340
mp 4259 4295 4341
mp 4237 4254 4342
mp 4230 4233 4343
mp 460 907 4344
* 1 4223
+ 4346 127
* 4347 303
+ 4348 5
= 4225 4349
spec 4195 4347 907
s 470
* 4352 4191
+ 364 4353
* 1 4191
+ 4355 364
* 4356 428
+ 4357 17
= 4354 4358
s 3376
* 2756 512
+ 4361 5
* 4360 4362
+ 512 4363
* 1 4362
+ 4365 512
* 4366 2757
+ 4367 5
= 4364 4368
all 4369
s 3399
* 2791 17
+ 4372 5
* 4371 4373
+ 17 4374
* 1 4373
+ 4376 17
* 4377 2792
+ 4378 5
= 4375 4379
all 4380
all 4381
spec 455 302 907
spec 4382 127 4383
spec 4370 5 4384
spec 4359 1 4385
mp 4350 4351 4386
intro 4387
mp 4197 4345 4388
intro 4389
mp 4200 907 4390
= 3454 4205
imp 4392 89
all 4393
imp 4394 89
* 726 1
= 4396 5
imp 4397 89
all 4398
imp 4399 89
+ 690 5
= 4401 732
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 730 4406
imp 4407 89
imp 4400 4408
imp 739 4409
+ 4361 112
* 4141 4411
= 169 1328
imp 4413 89
all 4414
imp 4415 89
+ 1333 17
= 1182 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4416 4422
imp 4423 89
* 1328 1
= 4425 5
imp 4426 89
all 4427
imp 4428 89
+ 1182 5
= 4430 4417
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4416 4435
imp 4436 89
imp 4429 4437
imp 4424 4438
all 4439
= 169 2510
imp 4441 89
all 4442
imp 4443 89
+ 2515 17
= 1257 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4444 4450
imp 4451 89
* 2510 1
= 4453 5
imp 4454 89
all 4455
imp 4456 89
+ 1257 5
= 4458 4445
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4444 4463
imp 4464 89
imp 4457 4465
imp 4452 4466
all 4467
all 4468
= 1634 462
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 460 4474
imp 4475 89
+ 1634 5
= 4477 462
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 460 4482
imp 4483 89
imp 474 4484
imp 4476 4485
all 4486
all 4487
all 4488
spec 488 512 907
spec 4489 364 4490
spec 4469 5 4491
spec 4440 1 4492
spec 4410 4412 4493
mp 528 4494 907
= 3454 4202
imp 4496 89
all 4497
imp 4498 89
* 2218 519
s 4500
* 4501 127
s 4502
= 4396 4503
imp 4504 89
all 4505
imp 4506 89
* 4503 5
= 4396 4508
imp 4509 89
all 4510
imp 4511 89
imp 4507 4512
= 4425 17
imp 4514 89
all 4515
imp 4516 89
= 4425 69
imp 4518 89
all 4519
imp 4520 89
imp 4517 4521
all 4522
spec 249 796 907
spec 4523 4141 4524
spec 4513 4411 4525
= 7 512
imp 4527 89
all 4528
imp 4529 89
* 870 1
= 4531 4503
imp 4532 89
all 4533
imp 4534 89
imp 4530 4535
spec 4536 5 907
mp 511 4537 907
mp 4499 4526 4538
mp 4395 4495 4539
intro 4540
intro 4541
gen 4542
gen 4543
mp 4217 4391 4544
intro 4545
mp 4220 4226 4546
intro 4547
mp 4188 907 4548
intro 4549
gen 4550
mp 4149 4170 4551
intro 4552
dne 4553
intro 4554
intro 4555
intro 4556
gen 4557
gen 4558
gen 4559
gen 4560
mp 552 4138 4561
intro 4562
mp 460 907 907
intro 4564
intro 4565
mp 468 907 4566
intro 4567
dne 4568
mp 460 907 4569
mp 466 907 907
intro 4571
intro 4572
mp 468 907 4573
intro 4574
dne 4575
+ 512 17
= 4577 4171
imp 4578 89
all 4579
imp 4580 89
= 3376 17
imp 4582 89
all 4583
+ 519 112
+ 2797 127
= 4585 4586
imp 4587 89
all 4588
imp 4589 89
* 8 2757
+ 4591 112
= 4577 4592
spec 4588 8 907
* 18 2792
+ 4595 127
= 1793 4596
* 5 2757
+ 4598 112
= 1 519
refl 512
law 4601
subst 4600 512 4599 907 4602
* 17 2792
+ 4604 127
+ 4605 1
= 4606 4596
* 2792 5
= 1 4608
refl 3376
law 4610
subst 4609 3376 17 907 4611
refl 17
law 4613
subst 1304 17 3376 4612 4614
+ 4605 4608
= 4616 1
* 127 364
* 1 4618
* 1 364
* 5 4618
* 5 364
+ 4622 112
+ 4621 4623
+ 5 4624
+ 4620 4625
+ 4619 4626
+ 1 4627
= 1 4596
= 4596 1
+ 4621 4622
+ 5 4631
+ 4620 4632
+ 4619 4633
+ 1 4634
+ 4635 112
* 364 512
* 5 4637
* 5 512
* 17 4637
* 17 512
+ 4640 4641
+ 17 4642
+ 4639 4643
+ 4638 4644
+ 5 4645
+ 4646 127
= 4647 1
+ 4634 112
+ 1 4649
+ 4645 127
+ 5 4651
= 4652 8
= 4651 1
+ 4633 112
+ 4619 4655
+ 4644 127
+ 4638 4657
+ 4638 1
= 4658 4659
= 4657 1
+ 4632 112
+ 4620 4662
+ 4643 127
+ 4639 4664
+ 4639 1
= 4665 4666
= 4664 1
+ 4631 112
+ 5 4669
+ 4642 127
+ 17 4671
= 4672 25
+ 4642 1
+ 4641 1
+ 4640 4675
= 4674 4676
* 512 519
* 112 4678
+ 4679 5
+ 4680 1
+ 4679 8
= 4681 4682
all 4683
spec 23 4621 907
spec 4684 4622 4685
spec 4677 112 4686
refl 4670
law 4688
subst 4673 4669 4624 4687 4689
+ 4643 1
+ 17 4674
= 4691 4692
+ 112 8
= 159 4694
all 4695
spec 23 5 907
spec 4696 4631 4697
spec 4693 112 4698
subst 4668 4670 4625 4690 4699
refl 4663
law 4701
subst 4667 4662 4625 4700 4702
+ 4644 1
+ 4639 4691
= 4704 4705
* 17 519
+ 4707 5
+ 4708 1
+ 4707 8
= 4709 4710
all 4711
spec 23 4620 907
spec 4712 4632 4713
spec 4706 112 4714
subst 4661 4663 4626 4703 4715
refl 4656
law 4717
subst 4660 4655 4626 4716 4718
+ 4645 1
+ 4638 4704
= 4720 4721
* 17 4678
+ 4723 5
+ 4724 1
+ 4723 8
= 4725 4726
all 4727
spec 23 4619 907
spec 4728 4633 4729
spec 4722 112 4730
subst 4654 4656 4627 4719 4731
refl 4650
law 4733
subst 4653 4649 4627 4732 4734
+ 4646 1
+ 5 4720
= 4736 4737
spec 23 1 907
spec 22 4634 4739
spec 4738 112 4740
subst 4648 4650 4628 4735 4741
= 4596 3544
= 4595 1
+ 4618 364
+ 51 4745
* 13 4746
+ 4637 512
+ 51 4748
* 753 4749
= 4750 1
+ 4619 4620
+ 1 4752
+ 4753 4632
+ 4638 4639
+ 5 4755
+ 4756 4643
= 4757 1
+ 4752 4632
+ 1 4759
+ 4755 4643
+ 5 4761
= 4762 8
+ 4755 1
+ 4638 4666
= 4764 4765
spec 4728 4620 4729
spec 4766 4632 4767
refl 4760
law 4769
subst 4763 4759 4634 4768 4770
+ 4756 1
+ 5 4764
= 4772 4773
spec 22 4752 4739
spec 4774 4632 4775
subst 4758 4760 4635 4771 4776
* 1 4746
* 5 4746
+ 4778 4779
* 5 4749
* 17 4749
+ 4781 4782
= 4783 1
+ 4753 4779
+ 4756 4782
= 4786 4772
= 4782 1
* 5 51
* 5 4745
+ 4789 4790
* 17 51
* 17 4748
+ 4792 4793
= 4794 1
+ 5 4790
+ 17 4793
= 4797 25
+ 4637 1
* 17 4799
+ 4640 70
= 4800 4801
* 112 8
+ 148 238
= 4803 4804
all 4805
spec 74 5 907
spec 4806 4618 4807
spec 4802 364 4808
refl 4796
law 4810
subst 4798 4790 4631 4809 4811
+ 1 4793
= 4794 4813
spec 53 5 907
refl 4791
law 4816
subst 4814 4789 5 4815 4817
subst 4795 4796 4632 4812 4818
* 17 216
+ 4792 70
= 4820 4821
spec 4806 51 4807
spec 4822 4745 4823
subst 4788 4791 4632 4819 4824
refl 4785
law 4826
subst 4787 4779 4632 4825 4827
+ 1 4782
= 4783 4829
= 4781 1
* 1 4745
+ 52 4832
* 5 4748
+ 4789 4834
= 4835 1
+ 1 4832
+ 5 4834
= 4838 8
* 5 4799
+ 4638 59
= 4840 4841
spec 74 1 907
spec 73 4618 4843
spec 4842 364 4844
refl 4837
law 4846
subst 4839 4832 4752 4845 4847
+ 1 4834
= 4835 4849
spec 53 1 907
refl 4833
law 4852
subst 4850 52 1 4851 4853
subst 4836 4837 4753 4848 4854
* 5 216
+ 4789 59
= 4856 4857
spec 73 51 4843
spec 4858 4745 4859
subst 4831 4833 4753 4855 4860
refl 4780
law 4862
subst 4830 4778 4753 4861 4863
subst 4784 4785 4754 4828 4864
* 753 1
+ 59 70
= 4866 4867
spec 80 1 907
spec 79 5 4869
spec 4868 4746 4870
subst 4751 4780 4754 4865 4871
subst 4751 4754 4635 4777 4872
* 13 2757
* 753 2792
= 4875 4866
= 2792 1
+ 4745 51
+ 4748 51
= 4879 1
+ 51 364
+ 4618 4881
+ 4637 216
+ 51 4799
= 4883 4884
+ 4678 8
+ 4678 1
+ 5 4887
= 4886 4888
all 4889
spec 34 4618 907
spec 4890 51 4891
spec 4885 364 4892
+ 364 51
+ 4618 4894
+ 512 51
+ 4637 4896
= 4897 4799
+ 1 512
= 2115 4899
spec 15 364 907
spec 4900 51 4901
refl 4895
law 4903
subst 4898 4894 4881 4902 4904
+ 4748 1
+ 4637 2115
= 4906 4907
+ 4678 5
+ 4909 1
= 4910 4886
all 4911
spec 23 4618 907
spec 4912 364 4913
spec 4908 51 4914
subst 4880 4895 4882 4905 4915
subst 4880 4882 4746 4893 4916
s 4745
= 1 4879
+ 4745 0
s 4920
+ 4748 0
s 4922
= 4923 193
add0 4745
law 4925
refl 4921
law 4927
subst 4924 4920 4745 4926 4928
addS 4745 0
law 4930
subst 4880 4921 4918 4929 4931
refl 4878
law 4933
subst 4919 4878 4918 4932 4934
= 2792 193
= 2791 1
+ 51 127
* 4938 364
* 4881 512
= 4940 1
+ 364 4618
spec 4900 4618 4901
+ 1057 4618
* 51 512
+ 4945 4637
+ 1 4637
= 4946 4947
spec 56 364 907
refl 4944
law 4950
subst 4948 1057 364 4949 4951
* 4881 1
* 364 1
+ 55 4954
= 4953 4955
+ 51 5
* 4957 1
+ 55 59
= 4958 4959
all 4960
spec 80 51 907
spec 4961 127 4962
spec 4956 364 4963
subst 4941 4944 4942 4952 4964
subst 4941 4942 4745 4943 4965
* 1 512
= 2791 4967
= 563 1
+ 127 51
= 1973 3548
spec 15 127 907
spec 4971 51 4972
= 1 4894
= 4894 1
+ 127 0
s 4976
+ 364 0
s 4978
= 4979 193
add0 127
law 4981
refl 4977
law 4983
subst 4980 4976 127 4982 4984
addS 127 0
law 4986
subst 4975 4977 561 4985 4987
refl 4970
law 4989
subst 4974 4970 561 4988 4990
subst 4969 4970 4938 4973 4991
refl 2756
law 4993
subst 4968 561 4938 4992 4994
subst 4937 4939 4745 4966 4995
refl 2757
law 4997
subst 4936 2756 4745 4996 4998
subst 4877 4918 4878 4935 4999
subst 4877 4878 4746 4917 5000
refl 4874
law 5002
subst 4876 2757 4746 5001 5003
= 4595 2797
spec 4120 1 4121
refl 4591
law 5007
subst 5005 8 13 5006 5008
subst 4744 4874 4747 5004 5009
subst 4744 4747 4635 4873 5010
refl 4592
law 5012
subst 4743 4591 4635 5011 5013
subst 4630 4636 4628 4742 5014
subst 4629 4592 4628 5015 5013
+ 4625 4753
+ 4641 127
+ 4640 5018
+ 17 5019
+ 5020 4756
= 5021 1
+ 4620 4624
+ 4619 5023
+ 1 5024
+ 5 5025
+ 4639 5019
+ 4638 5027
+ 5 5028
+ 17 5029
= 5030 1
+ 5 5024
+ 1 5032
+ 17 5028
+ 5 5034
= 5035 8
= 5034 1
+ 5 5023
+ 4619 5038
+ 17 5027
+ 4638 5040
= 5041 4659
+ 17 4666
+ 4639 25
= 5043 5044
+ 5 113
= 4694 5046
all 5047
spec 34 5 907
spec 5048 4620 5049
spec 5045 4624 5050
refl 5039
law 5052
subst 5042 5038 4626 5051 5053
+ 17 4659
+ 4638 25
= 5055 5056
spec 5048 4619 5049
spec 5057 5023 5058
subst 5037 5039 4627 5054 5059
refl 5033
law 5061
subst 5036 5032 4627 5060 5062
spec 5048 1 5049
spec 32 5024 5064
subst 5031 5033 4628 5063 5065
+ 4624 4753
+ 5 5067
+ 5019 4756
+ 17 5069
= 5070 25
= 5069 1
+ 4620 4623
+ 4619 5073
+ 1 5074
+ 4621 5075
+ 4639 5018
+ 4638 5077
+ 5 5078
+ 4640 5079
= 5080 1
+ 4621 5074
+ 1 5082
+ 4640 5078
+ 5 5084
= 5085 8
= 5084 1
+ 4621 5073
+ 4619 5088
+ 4640 5077
+ 4638 5090
= 5091 4659
+ 4640 4666
+ 4640 1
+ 4639 5094
= 5093 5095
+ 4679 1
+ 5 5097
= 4682 5098
all 5099
spec 34 4621 907
spec 5100 4620 5101
spec 5096 4623 5102
refl 5089
law 5104
subst 5092 5088 5023 5103 5105
+ 4640 4659
+ 4638 5094
= 5107 5108
spec 5100 4619 5101
spec 5109 5073 5110
subst 5087 5089 5024 5106 5111
refl 5083
law 5113
subst 5086 5082 5024 5112 5114
+ 4640 8
+ 5 5094
= 5116 5117
spec 5100 1 5101
spec 5118 5074 5119
subst 5081 5083 5025 5115 5120
+ 4623 4753
+ 4621 5122
+ 5018 4756
+ 4640 5124
= 5125 5094
= 5124 1
+ 4620 112
+ 4619 5128
+ 1 5129
+ 4622 5130
+ 4639 127
+ 4638 5132
+ 5 5133
+ 4641 5134
= 5135 1
+ 4622 5129
+ 1 5137
+ 4641 5133
+ 5 5139
= 5140 8
= 5139 1
+ 4622 5128
+ 4619 5143
+ 4641 5132
+ 4638 5145
= 5146 4659
+ 4641 4666
+ 4639 4675
= 5148 5149
* 112 519
+ 5151 8
+ 5151 1
+ 5 5153
= 5152 5154
all 5155
spec 34 4622 907
spec 5156 4620 5157
spec 5150 112 5158
refl 5144
law 5160
subst 5147 5143 5073 5159 5161
+ 4641 4659
+ 4638 4675
= 5163 5164
spec 5156 4619 5157
spec 5165 5128 5166
subst 5142 5144 5074 5162 5167
refl 5138
law 5169
subst 5141 5137 5074 5168 5170
+ 4641 8
+ 5 4675
= 5172 5173
spec 5156 1 5157
spec 5174 5129 5175
subst 5136 5138 5075 5171 5176
+ 112 4753
+ 4622 5178
+ 127 4756
+ 4641 5180
= 5181 4675
= 5180 1
+ 112 4752
+ 1 5184
+ 127 4755
+ 5 5186
= 5187 8
= 5186 1
+ 112 4620
+ 4619 5190
+ 127 4639
+ 4638 5192
= 5193 4659
= 128 3544
spec 15 112 907
spec 5195 4620 5196
refl 5191
law 5198
subst 5194 5190 5128 5197 5199
+ 127 4659
+ 4638 128
= 5201 5202
+ 364 8
+ 5 1973
= 5204 5205
all 5206
spec 34 112 907
spec 5207 4619 5208
spec 5203 4620 5209
subst 5189 5191 5129 5200 5210
refl 5185
law 5212
subst 5188 5184 5129 5211 5213
+ 127 8
+ 5 128
= 5215 5216
spec 5207 1 5208
spec 5217 4752 5218
subst 5183 5185 5130 5214 5219
refl 5179
law 5221
subst 5182 5178 5130 5220 5222
+ 5018 1
+ 4641 128
= 5224 5225
+ 5151 5
+ 5227 1
= 5228 5152
all 5229
spec 23 4622 907
spec 5230 112 5231
spec 5226 4753 5232
subst 5127 5179 5131 5223 5233
subst 5127 5131 5075 5177 5234
refl 5123
law 5236
subst 5126 5122 5075 5235 5237
+ 5019 1
+ 4640 5224
= 5239 5240
spec 4684 4623 4685
spec 5241 4753 5242
subst 5072 5123 5076 5238 5243
subst 5072 5076 5025 5121 5244
refl 5068
law 5246
subst 5071 5067 5025 5245 5247
+ 5020 1
+ 17 5239
= 5249 5250
spec 4696 4624 4697
spec 5251 4753 5252
subst 5022 5068 5026 5248 5253
subst 5022 5026 4628 5066 5254
+ 4625 3376
+ 5020 4608
= 5257 5249
= 4608 1
* 4746 1
* 4749 5
= 5261 1
* 4745 1
+ 55 5263
* 51 5
* 4748 5
+ 5265 5266
= 5267 1
+ 1 5263
+ 5 5266
= 5270 8
= 5266 1
* 4618 1
+ 5273 4954
* 4637 5
* 512 5
+ 5275 5276
= 5277 1
+ 4619 4954
+ 4638 5276
= 5280 4659
* 512 1
= 5282 4967
spec 66 364 907
spec 5283 1 5284
refl 5279
law 5286
subst 5281 4954 4620 5285 5287
+ 1 5276
= 5277 5289
= 5275 1
* 127 4620
* 364 4639
= 5293 1
* 1 127
* 5295 364
* 4622 1
* 5 4954
= 5297 5298
spec 86 1 907
spec 85 127 5300
spec 5299 364 5301
* 127 1
* 5303 364
* 364 5
* 5305 512
= 5306 4967
= 4954 4620
spec 66 127 907
spec 5308 1 5309
refl 5304
law 5311
subst 5307 5303 5295 5310 5312
= 1 5306
* 5305 1
* 364 59
= 5315 5316
* 5276 1
* 512 59
= 5318 5319
all 5320
spec 86 127 907
spec 5321 1 5322
spec 5317 364 5323
subst 5314 5304 5292 5324 5312
subst 5294 5304 5296 5313 5325
subst 5294 5296 4619 5302 5326
* 127 4954
* 364 5276
= 5329 4954
refl 5328
law 5331
subst 5330 4954 4620 5285 5332
* 4637 1
* 364 5282
= 5334 5335
spec 5321 364 5322
spec 5336 1 5337
subst 5291 5328 5292 5333 5338
subst 5291 5292 4619 5327 5339
refl 5274
law 5341
subst 5290 5273 4619 5340 5342
subst 5278 5279 4752 5288 5343
* 4748 1
+ 5334 5282
= 5345 5346
* 4909 1
* 4678 1
+ 5349 59
= 5348 5350
all 5351
spec 80 4618 907
spec 5352 364 5353
spec 5347 1 5354
subst 5272 5274 4752 5344 5355
refl 5269
law 5357
subst 5271 5263 4752 5356 5358
+ 1 5266
= 5267 5360
spec 56 1 907
refl 5264
law 5363
subst 5361 55 1 5362 5364
subst 5268 5269 4753 5359 5365
* 4749 1
+ 55 5345
= 5367 5368
spec 4961 4745 4962
spec 5369 1 5370
subst 5262 5264 4753 5366 5371
= 4608 64
subst 5373 2757 4746 5001 4611
subst 5259 5260 4753 5372 5374
refl 5256
law 5376
subst 5258 3376 4753 5375 5377
+ 1 4608
= 4616 5379
= 4605 1
= 4605 3544
= 4604 1
= 4604 70
refl 4598
law 5385
subst 5384 2757 4746 5001 5386
subst 5383 4779 4632 4825 5387
refl 4599
law 5389
subst 5382 4598 4632 5388 5390
subst 5381 4662 4625 4700 5391
+ 4599 3376
refl 5393
law 5394
subst 5380 4599 4625 5392 5395
subst 4617 5256 5017 5378 5396
subst 4617 5017 4628 5255 5397
subst 4617 4628 4592 5016 5398
subst 4607 3376 17 4615 5399
subst 4597 4599 512 4603 5400
mp 4593 4594 5401
intro 5402
mp 4590 907 5403
intro 5404
gen 5405
mp 4584 907 5406
intro 5407
dne 5408
mp 4581 907 5409
intro 5410
gen 5411
mp 465 4576 5412
intro 5413
dne 5414
mp 479 4570 5415
intro 5416
intro 5417
intro 5418
gen 5419
gen 5420
gen 5421
gen 5422
gen 5423
mp 489 4563 5424
intro 5425
* 127 112
+ 5427 17
* 666 5428
+ 112 5429
= 5430 1
* 5 112
* 1 5432
* 17 112
* 1 5434
* 112 112
* 17 5436
* 1 5437
+ 17 5434
+ 5 5439
+ 5438 5440
+ 5435 5441
+ 5433 5442
+ 64 5443
* 5 5428
+ 5445 112
* 5446 561
+ 5447 17
= 1 5448
= 5448 1
+ 5438 5439
+ 5435 5451
+ 5433 5452
+ 64 5453
+ 5454 5
* 5 17
* 17 127
* 5 5457
* 112 127
* 5 5459
* 127 127
* 112 5461
* 5 5462
+ 112 5459
+ 5463 5464
+ 5460 5465
+ 5458 5466
+ 5456 5467
+ 5468 17
= 5469 1
+ 5453 5
+ 64 5471
+ 5467 17
+ 5456 5473
+ 5456 1
= 5474 5475
= 5473 1
+ 5452 5
+ 5433 5478
+ 5466 17
+ 5458 5480
+ 5458 1
= 5481 5482
= 5480 1
+ 5451 5
+ 5435 5485
+ 5465 17
+ 5460 5487
+ 5460 1
= 5488 5489
= 5487 1
+ 5439 5
+ 5438 5492
+ 5464 17
+ 5463 5494
+ 5463 1
= 5495 5496
= 5494 1
+ 5 5434
+ 17 5499
+ 112 25
+ 17 113
= 5501 5502
all 5217
spec 34 17 907
spec 5504 5 5505
spec 5503 5434 5506
+ 5434 5
+ 17 5508
+ 5459 17
+ 112 5510
= 5511 113
+ 5459 1
+ 1 5459
= 5513 5514
spec 15 5434 907
spec 5515 5 5516
refl 5509
law 5518
subst 5512 5508 5499 5517 5519
+ 5464 1
+ 112 5513
= 5521 5522
+ 2205 1
= 5524 5215
all 5525
spec 23 17 907
spec 5526 5434 5527
spec 5523 5 5528
subst 5498 5509 5500 5520 5529
subst 5498 5500 5440 5507 5530
refl 5493
law 5532
subst 5497 5492 5440 5531 5533
+ 5465 1
+ 5463 5521
= 5535 5536
* 364 364
* 127 5538
* 17 5539
+ 5540 5
+ 5541 1
+ 5540 8
= 5542 5543
all 5544
spec 23 5438 907
spec 5545 5439 5546
spec 5537 5 5547
subst 5491 5493 5441 5534 5548
refl 5486
law 5550
subst 5490 5485 5441 5549 5551
+ 5466 1
+ 5460 5535
= 5553 5554
* 17 4618
+ 5556 5
+ 5557 1
+ 5556 8
= 5558 5559
all 5560
spec 23 5435 907
spec 5561 5451 5562
spec 5555 5 5563
subst 5484 5486 5442 5552 5564
refl 5479
law 5566
subst 5483 5478 5442 5565 5567
+ 5467 1
+ 5458 5553
= 5569 5570
* 112 364
* 17 5572
+ 5573 5
+ 5574 1
+ 5573 8
= 5575 5576
all 5577
spec 23 5433 907
spec 5578 5452 5579
spec 5571 5 5580
subst 5477 5479 5443 5568 5581
refl 5472
law 5583
subst 5476 5471 5443 5582 5584
+ 5468 1
+ 5456 5569
= 5586 5587
+ 5508 1
+ 5434 8
= 5589 5590
all 5591
spec 23 64 907
spec 5592 5453 5593
spec 5588 5 5594
subst 5470 5472 5444 5585 5595
= 5448 42
= 5447 1
+ 5435 17
+ 64 5599
+ 51 112
* 5600 5601
+ 5460 112
+ 5456 5603
* 5604 4938
= 5605 1
+ 64 5433
+ 5607 5452
+ 5456 5458
+ 5609 1
+ 5456 5482
= 5610 5611
spec 5592 5433 5593
spec 5612 5452 5613
* 64 5601
* 5599 5601
+ 5615 5616
* 5456 4938
* 5603 4938
+ 5618 5619
= 5620 1
+ 5607 5616
+ 5609 5619
= 5623 5610
= 5619 1
+ 5435 5438
+ 5626 5439
+ 5460 5463
+ 5628 1
+ 5460 5496
= 5629 5630
spec 5561 5438 5562
spec 5631 5439 5632
* 5435 5601
* 17 5601
+ 5634 5635
* 5460 4938
* 112 4938
+ 5637 5638
= 5639 1
+ 5626 5635
+ 5628 5638
= 5642 5629
= 5638 1
+ 4792 5434
* 112 51
+ 5646 5459
= 5647 5514
spec 53 17 907
refl 5645
law 5650
subst 5648 4792 17 5649 5651
* 112 216
+ 5646 238
= 5653 5654
* 127 8
* 127 5
+ 5657 5303
= 5656 5658
all 5659
spec 74 17 907
spec 5660 51 5661
spec 5655 112 5662
subst 5644 5645 5439 5652 5663
refl 5641
law 5665
subst 5643 5635 5439 5664 5666
+ 1 5638
= 5639 5668
= 5637 1
* 5435 51
* 5435 112
+ 5671 5672
* 5460 51
* 5460 127
+ 5674 5675
= 5676 1
+ 5435 5672
+ 5460 5675
= 5679 5489
= 5675 1
* 5434 112
* 1 5682
* 5459 127
* 5 5684
= 5685 59
* 5459 1
* 112 5303
= 5687 5688
* 5657 1
* 127 59
= 5690 5691
all 5692
spec 86 17 907
spec 5693 112 5694
spec 5689 112 5695
refl 5683
law 5697
subst 5686 5682 5437 5696 5698
* 5460 1
* 5 5687
= 5700 5701
spec 85 5434 5300
spec 5702 112 5703
subst 5681 5683 5438 5699 5704
refl 5678
law 5706
subst 5680 5672 5438 5705 5707
+ 1 5675
= 5676 5709
spec 53 5435 907
refl 5673
law 5712
subst 5710 5671 5435 5711 5713
subst 5677 5678 5626 5708 5714
* 5460 216
+ 5674 5700
= 5716 5717
* 5556 8
* 5556 5
* 5556 1
+ 5720 5721
= 5719 5722
all 5723
spec 74 5435 907
spec 5724 51 5725
spec 5718 112 5726
subst 5670 5673 5626 5715 5727
refl 5636
law 5729
subst 5669 5634 5626 5728 5730
subst 5640 5641 5627 5667 5731
* 5603 1
+ 5700 238
= 5733 5734
* 5557 1
+ 5721 59
= 5736 5737
all 5738
spec 80 5435 907
spec 5739 17 5740
spec 5735 5601 5741
subst 5625 5636 5627 5732 5742
subst 5625 5627 5452 5633 5743
refl 5622
law 5745
subst 5624 5616 5452 5744 5746
+ 1 5619
= 5620 5748
= 5618 1
* 64 51
* 64 112
+ 5751 5752
* 5456 51
* 5456 127
+ 5754 5755
= 5756 1
+ 64 5752
+ 5456 5755
= 5759 5475
* 5456 1
* 5 70
= 5761 5762
spec 85 5 5300
spec 5763 112 5764
refl 5758
law 5766
subst 5760 5752 5433 5765 5767
+ 1 5755
= 5756 5769
spec 53 64 907
refl 5753
law 5772
subst 5770 5751 64 5771 5773
subst 5757 5758 5607 5768 5774
* 5456 216
+ 5754 5761
= 5776 5777
* 5434 8
* 5434 5
* 5434 1
+ 5780 5781
= 5779 5782
all 5783
spec 74 64 907
spec 5784 51 5785
spec 5778 112 5786
subst 5750 5753 5607 5775 5787
refl 5617
law 5789
subst 5749 5615 5607 5788 5790
subst 5621 5622 5608 5747 5791
* 5604 1
+ 5761 5733
= 5793 5794
* 5508 1
+ 5781 59
= 5796 5797
all 5798
spec 80 64 907
spec 5799 5599 5800
spec 5795 5601 5801
subst 5606 5617 5608 5792 5802
subst 5606 5608 5454 5614 5803
* 5600 283
* 5604 561
= 5806 5793
= 561 1
spec 5195 51 5196
= 1 4970
= 4970 1
= 4977 193
add0 112
law 5813
refl 1801
law 5815
subst 5812 1800 112 5814 5816
addS 112 0
law 5818
subst 5811 1801 283 5817 5819
refl 1788
law 5821
subst 5810 1788 283 5820 5822
subst 5808 1788 5601 5809 5823
refl 5805
law 5825
subst 5807 283 5601 5824 5826
* 1 561
= 5447 5828
= 5446 1
+ 64 5435
+ 5831 17
+ 5456 5460
+ 5833 1
+ 5456 5489
= 5834 5835
spec 5592 5435 5593
spec 5836 17 5837
= 5446 1793
= 5445 1
* 1 5499
* 5 25
+ 5456 59
= 5842 5843
spec 73 5 4843
spec 5844 5434 5845
= 5445 59
= 5428 1
= 5428 42
= 5303 5295
spec 66 112 907
spec 5850 17 5851
refl 445
law 5853
subst 5849 348 5434 5852 5854
subst 5848 5508 5499 5517 5855
refl 448
law 5857
subst 5847 445 5499 5856 5858
subst 5840 5841 5831 5846 5859
refl 449
law 5861
subst 5839 448 5831 5860 5862
subst 5830 5832 5600 5838 5863
refl 450
law 5865
subst 5829 449 5600 5864 5866
subst 5598 5805 5602 5827 5867
subst 5598 5602 5454 5804 5868
refl 451
law 5870
subst 5597 450 5454 5869 5871
subst 5450 5455 5444 5596 5872
subst 5449 451 5444 5873 5871
+ 5438 5499
+ 5435 5875
+ 5433 5876
+ 64 5877
+ 17 5878
+ 17 5459
+ 5463 5880
+ 5460 5881
+ 5458 5882
+ 5456 5883
+ 112 5884
= 5885 1
+ 17 5877
+ 64 5887
+ 112 5883
+ 5456 5889
= 5890 5475
= 5889 1
+ 17 5876
+ 5433 5893
+ 112 5882
+ 5458 5895
= 5896 5482
= 5895 1
+ 17 5875
+ 5435 5899
+ 112 5881
+ 5460 5901
= 5902 5489
= 5901 1
+ 5438 5500
+ 112 5880
+ 5463 5906
= 5907 5496
refl 5905
law 5909
subst 5908 5500 5440 5507 5910
+ 112 5496
+ 5463 113
= 5912 5913
spec 5504 5438 5505
spec 5914 5499 5915
subst 5904 5905 5441 5911 5916
refl 5900
law 5918
subst 5903 5899 5441 5917 5919
+ 112 5489
+ 5460 113
= 5921 5922
spec 5504 5435 5505
spec 5923 5875 5924
subst 5898 5900 5442 5920 5925
refl 5894
law 5927
subst 5897 5893 5442 5926 5928
+ 112 5482
+ 5458 113
= 5930 5931
spec 5504 5433 5505
spec 5932 5876 5933
subst 5892 5894 5443 5929 5934
refl 5888
law 5936
subst 5891 5887 5443 5935 5937
+ 112 5475
+ 5456 113
= 5939 5940
spec 5504 64 5505
spec 5941 5877 5942
subst 5886 5888 5444 5938 5943
= 5430 113
= 5429 1
* 1 112
+ 1 5947
+ 51 5948
* 5949 5499
* 5 127
+ 5 5951
+ 51 5952
* 5953 5880
= 5954 1
+ 5433 5626
+ 64 5956
+ 5499 5957
+ 5458 5628
+ 5456 5959
+ 5880 5960
= 5961 1
+ 5438 5434
+ 5435 5963
+ 5433 5964
+ 64 5965
+ 5 5966
+ 5463 5459
+ 5460 5968
+ 5458 5969
+ 5456 5970
+ 17 5971
= 5972 1
+ 5 5965
+ 64 5974
+ 17 5970
+ 5456 5976
= 5977 5475
= 5976 1
+ 5 5964
+ 5433 5980
+ 17 5969
+ 5458 5982
= 5983 5482
= 5982 1
+ 5 5963
+ 5435 5986
+ 17 5968
+ 5460 5988
= 5989 5489
+ 17 5496
+ 5463 25
= 5991 5992
spec 5048 5438 5049
spec 5993 5434 5994
refl 5987
law 5996
subst 5990 5986 5875 5995 5997
+ 17 5489
+ 5460 25
= 5999 6000
spec 5048 5435 5049
spec 6001 5963 6002
subst 5985 5987 5876 5998 6003
refl 5981
law 6005
subst 5984 5980 5876 6004 6006
+ 17 5482
+ 5458 25
= 6008 6009
spec 5048 5433 5049
spec 6010 5964 6011
subst 5979 5981 5877 6007 6012
refl 5975
law 6014
subst 5978 5974 5877 6013 6015
+ 17 5475
+ 5456 25
= 6017 6018
spec 5048 64 5049
spec 6019 5965 6020
subst 5973 5975 5878 6016 6021
+ 5434 5957
+ 5 6023
+ 5459 5960
+ 17 6025
= 6026 25
= 6025 1
+ 5434 5956
+ 64 6029
+ 5459 5959
+ 5456 6031
= 6032 5475
= 6031 1
+ 5434 5626
+ 5433 6035
+ 5459 5628
+ 5458 6037
= 6038 5482
= 6037 1
+ 5434 5438
+ 5435 6041
+ 5459 5463
+ 5460 6043
= 6044 5489
spec 5515 5438 5516
refl 6042
law 6047
subst 6045 6041 5963 6046 6048
+ 5459 5489
+ 5460 5513
= 6050 6051
+ 4618 8
+ 4618 1
+ 5 6054
= 6053 6055
all 6056
spec 34 5434 907
spec 6057 5435 6058
spec 6052 5438 6059
subst 6040 6042 5964 6049 6060
refl 6036
law 6062
subst 6039 6035 5964 6061 6063
+ 5459 5482
+ 5458 5513
= 6065 6066
spec 6057 5433 6058
spec 6067 5626 6068
subst 6034 6036 5965 6064 6069
refl 6030
law 6071
subst 6033 6029 5965 6070 6072
+ 5459 5475
+ 5456 5513
= 6074 6075
spec 6057 64 6058
spec 6076 5956 6077
subst 6028 6030 5966 6073 6078
refl 6024
law 6080
subst 6027 6023 5966 6079 6081
+ 5880 1
+ 17 5513
= 6083 6084
spec 4696 5434 4697
spec 6085 5957 6086
subst 5962 6024 5967 6082 6087
subst 5962 5967 5878 6022 6088
* 51 5499
* 5948 5499
+ 6090 6091
* 51 5880
* 5952 5880
+ 6093 6094
= 6095 1
+ 5499 6091
+ 5880 6094
= 6098 6083
= 6094 1
+ 5433 5438
+ 5831 6101
+ 5458 5463
+ 5833 6103
= 6104 1
+ 5435 6101
+ 64 6106
+ 5460 6103
+ 5456 6108
= 6109 5475
+ 5460 5482
+ 5458 5489
= 6111 6112
+ 5556 1
+ 5 6114
= 5559 6115
all 6116
spec 34 5435 907
spec 6117 5433 6118
spec 6113 5438 6119
refl 6107
law 6121
subst 6110 6106 5956 6120 6122
spec 5836 6101 5837
subst 6105 6107 5957 6123 6124
* 5947 5499
+ 5841 6126
* 5 5880
* 5951 5880
+ 6128 6129
= 6130 1
+ 5831 6126
+ 5833 6129
= 6133 5834
= 6129 1
* 5947 5
* 5947 5434
+ 6136 6137
* 5951 17
* 5951 5459
+ 6139 6140
= 6141 1
+ 5433 6137
+ 5458 6140
= 6144 5482
= 6140 1
* 112 5434
* 1 6147
* 127 5459
* 5 6149
= 6150 59
= 6149 1
* 348 112
* 5427 127
= 6154 5295
refl 6153
law 6156
subst 6155 348 5434 5852 6157
= 1 6154
* 5427 1
* 127 238
= 6160 6161
all 5317
spec 86 112 907
spec 6163 17 6164
spec 6162 112 6165
subst 6159 6153 6147 6166 6157
subst 6152 6153 5682 6158 6167
subst 6152 5682 5437 5696 6168
refl 6148
law 6170
subst 6151 6147 5437 6169 6171
* 5951 1
* 5 5303
= 6173 6174
spec 85 112 5300
spec 6175 5434 6176
subst 6146 6148 5438 6172 6177
refl 6143
law 6179
subst 6145 6137 5438 6178 6180
+ 1 6140
= 6141 6182
= 6139 1
* 1 148
* 5 146
= 6186 59
spec 5850 5 5851
refl 6185
law 6189
subst 6187 148 5432 6188 6190
spec 6175 5 6176
subst 6184 6185 5433 6191 6192
refl 6138
law 6194
subst 6183 6136 5433 6193 6195
subst 6142 6143 6101 6181 6196
* 5951 25
+ 6139 6173
= 6198 6199
* 17 364
* 6201 8
* 6201 5
* 6201 1
+ 6203 6204
= 6202 6205
all 6206
spec 74 5947 907
spec 6207 5 6208
spec 6200 5434 6209
subst 6135 6138 6101 6197 6210
refl 6132
law 6212
subst 6134 6126 6101 6211 6213
+ 1 6129
= 6130 6215
refl 6127
law 6217
subst 6216 5841 5831 5846 6218
subst 6131 6132 6102 6214 6219
* 5952 1
+ 59 6173
= 6221 6222
spec 79 5947 4869
spec 6223 5499 6224
subst 6100 6127 6102 6220 6225
subst 6100 6102 5957 6125 6226
refl 6097
law 6228
subst 6099 6091 5957 6227 6229
+ 1 6094
= 6095 6231
= 6093 1
* 51 5434
+ 5265 6234
* 51 5459
+ 778 6236
= 6237 1
+ 5 6234
+ 17 6236
= 6240 25
spec 56 5434 907
refl 6239
law 6243
subst 6241 6234 5434 6242 6244
+ 1 6236
= 6237 6246
spec 56 5 907
refl 6235
law 6249
subst 6247 5265 5 6248 6250
subst 6238 6239 5499 6245 6251
* 51 25
+ 778 55
= 6253 6254
* 51 8
+ 5265 55
= 6256 6257
all 6258
spec 74 51 907
spec 6259 5 6260
spec 6255 5434 6261
subst 6233 6235 5499 6252 6262
refl 6092
law 6264
subst 6232 6090 5499 6263 6265
subst 6096 6097 5958 6230 6266
* 5953 1
+ 55 6221
= 6268 6269
spec 4961 5948 4962
spec 6270 5499 6271
subst 5955 6092 5958 6267 6272
subst 5955 5958 5878 6089 6273
* 5949 445
* 5953 5428
= 6276 6268
refl 6275
law 6278
subst 6277 445 5499 5856 6279
* 1 5428
= 5429 6281
= 666 1
+ 5948 51
+ 5952 51
= 6285 1
+ 51 5947
+ 1 6287
+ 5 216
+ 51 8
= 6289 6290
spec 34 1 907
spec 33 51 6292
spec 6291 5947 6293
+ 5947 51
+ 1 6295
+ 5951 51
+ 5 6297
= 6298 8
+ 5951 1
+ 1 5951
= 6300 6301
spec 15 5947 907
spec 6302 51 6303
refl 6296
law 6305
subst 6299 6295 6287 6304 6306
+ 5952 1
+ 5 6300
= 6308 6309
spec 22 5947 4739
spec 6310 51 6311
subst 6286 6296 6288 6307 6312
subst 6286 6288 5949 6294 6313
s 5948
= 1 6285
+ 5948 0
s 6317
+ 5952 0
s 6319
= 6320 193
add0 5948
law 6322
refl 6318
law 6324
subst 6321 6317 5948 6323 6325
addS 5948 0
law 6327
subst 6286 6318 6315 6326 6328
refl 6284
law 6330
subst 6316 6284 6315 6329 6331
= 666 193
= 568 1
* 5601 1
* 4938 5
= 6336 1
+ 55 238
+ 5265 5657
= 6339 1
+ 1 238
+ 5 5657
= 6342 8
spec 5850 1 5851
refl 6341
law 6345
subst 6343 238 5947 6344 6346
+ 1 5657
= 6339 6348
refl 6338
law 6350
subst 6349 55 1 5362 6351
subst 6340 6341 5948 6347 6352
* 4938 1
+ 55 5303
= 6354 6355
spec 4961 112 4962
spec 6356 1 6357
subst 6337 6338 5948 6353 6358
= 568 64
refl 288
law 6361
subst 6360 283 5601 5824 6362
subst 6334 6335 5948 6359 6363
refl 444
law 6365
subst 6333 288 5948 6364 6366
subst 6283 6315 6284 6332 6367
subst 6283 6284 5949 6314 6368
refl 446
law 6370
subst 6282 444 5949 6369 6371
subst 5946 6275 5950 6280 6372
subst 5946 5950 5878 6274 6373
refl 447
law 6375
subst 5945 446 5878 6374 6376
subst 5431 5879 5444 5944 6377
subst 5431 5444 451 5874 6378
gen 6379
gen 6380
gen 6381
gen 6382
mp 456 5426 6383
intro 6384
imp 423 4145
all 6386
imp 6387 89
all 6388
imp 6389 89
imp 204 6390
all 6391
spec 6391 1 907
spec 92 1 907
mp 92 6393 6394
intro 6395
imp 287 4145
all 6397
imp 6398 89
all 6399
imp 6400 89
imp 379 6401
imp 6391 6402
all 6403
imp 965 434
all 6405
imp 6406 89
all 6407
imp 6408 89
imp 97 6409
ind 6391
* 6 112
s 6412
* 6413 1
* 303 0
s 6415
= 6414 6416
imp 6417 89
all 6418
imp 6419 89
imp 965 6420
all 6421
spec 6407 0 907
mp 6422 6423 1012
intro 6424
intro 6425
mp 6410 6411 6426
spec 1911 5 1912
mp 102 6428 1914
mp 379 6429 907
mp 204 907 6430
* 2792 17
s 6432
= 4153 6433
imp 6434 89
all 6435
imp 6436 89
imp 1175 6437
all 6438
imp 6439 89
all 6440
imp 6441 89
* 384 5
= 6443 4360
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
= 113 112
imp 6450 89
all 6451
imp 6452 89
* 514 5
= 6454 4371
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 1205 6461
imp 4299 6462
imp 2790 6463
imp 2783 6464
imp 2301 2840
imp 229 6466
all 6467
* 685 5
s 4396
= 6469 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 379 6477
imp 2921 6478
imp 6468 6479
imp 2836 6480
all 6481
= 216 519
imp 6483 89
all 6484
imp 6485 89
= 59 690
imp 6487 89
all 6488
imp 6489 89
imp 363 6490
imp 229 6491
all 6492
* 2079 5
* 1472 1
s 6495
= 6494 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 379 6503
imp 375 6504
imp 6493 6505
imp 6486 6506
all 6507
all 6508
spec 400 112 907
spec 6509 17 6510
spec 6482 17 6511
spec 6465 5 6512
mp 359 6513 907
mp 371 6514 907
spec 92 17 907
mp 6453 6515 6516
mp 829 6517 907
* 4501 17
s 6519
= 4531 6520
imp 6521 89
all 6522
imp 6523 89
imp 1250 6524
all 6525
imp 6526 89
all 6527
imp 6528 89
= 7 2218
imp 6530 89
all 6531
imp 6532 89
* 1177 1
* 3126 17
s 6535
= 6534 6536
imp 6537 89
all 6538
imp 6539 89
imp 6533 6540
all 6541
imp 6542 89
all 6543
imp 6544 89
* 127 6520
+ 6546 17
* 4501 6547
s 6548
= 4531 6549
imp 6550 89
all 6551
imp 6552 89
imp 1250 6553
all 6554
* 17 4360
+ 6556 1
spec 6543 6557 907
* 2079 1
= 6559 5
imp 6560 89
all 6561
imp 6562 89
s 4608
* 4202 6564
* 112 6564
+ 6566 5
* 2792 6567
s 6568
= 1 6549
* 4501 1
s 6571
* 127 6572
+ 6573 1
* 4501 6574
s 6575
* 4503 6572
= 6576 6577
* 3126 1
s 6579
* 5 6580
+ 6581 1
* 3126 6582
s 6583
* 3126 5
s 6585
* 6586 6580
= 6584 6587
all 6588
spec 411 2792 907
spec 6589 112 6590
spec 6578 5 6591
refl 6569
law 6593
subst 6570 6569 6565 6592 6594
= 1 127
imp 6596 89
* 4503 6520
= 4531 6598
imp 6599 89
all 6600
imp 6601 89
* 3126 364
s 6603
= 6559 6604
imp 6605 89
all 6606
imp 6607 89
* 6604 5
= 6559 6609
imp 6610 89
all 6611
imp 6612 89
imp 6608 6613
= 4453 17
imp 6615 89
all 6616
imp 6617 89
= 4453 69
imp 6619 89
all 6620
imp 6621 89
imp 6618 6622
all 6623
* 193 512
s 6625
spec 249 6626 907
spec 6624 4202 6627
spec 6614 6564 6628
= 6534 6604
imp 6630 89
all 6631
imp 6632 89
imp 4530 6633
spec 6634 1 907
spec 209 127 1317
spec 251 127 1319
mp 1250 6637 907
mp 1716 6636 6638
mp 6597 6639 907
mp 1309 6635 6640
mp 4535 6629 6641
mp 6602 907 6642
intro 6643
* 3126 112
s 6645
* 6604 6646
= 6534 6647
imp 6648 89
all 6649
imp 6650 89
subst 1353 1 127 907 1355
* 2218 690
s 6653
* 6654 1
= 6655 5
imp 6656 89
all 6657
imp 6658 89
* 6564 4202
= 1 6598
* 4503 1
* 1 4503
= 6662 6663
spec 66 4202 907
spec 6664 6564 6665
refl 6565
law 6667
subst 6661 6565 6660 6666 6668
* 1594 1
= 6670 6520
imp 6671 89
all 6672
imp 6673 89
= 6655 6646
imp 6675 89
all 6676
imp 6677 89
* 6646 5
= 6655 6679
imp 6680 89
all 6681
imp 6682 89
imp 6678 6683
* 2421 1182
s 6685
* 6686 1
= 6687 17
imp 6688 89
all 6689
imp 6690 89
= 6687 69
imp 6692 89
all 6693
imp 6694 89
imp 6691 6695
all 6696
spec 249 1544 907
spec 6697 6564 6698
spec 6684 4202 6699
* 1544 17
= 6701 6564
spec 6672 17 907
mp 6702 6703 907
intro 6704
mp 6674 6700 6705
subst 6659 6660 6565 6669 6706
subst 6651 127 1 6652 6707
mp 6602 907 6708
intro 6709
mp 6597 6644 6710
intro 6711
dne 6712
subst 6563 6565 6569 6595 6713
intro 6714
gen 6715
mp 6555 6558 6716
intro 6717
mp 6545 907 6718
intro 6719
gen 6720
mp 6446 907 6721
intro 6722
dne 6723
mp 6529 907 6724
intro 6725
gen 6726
mp 6449 6518 6727
intro 6728
dne 6729
mp 6442 907 6730
intro 6731
gen 6732
mp 6389 6431 6733
intro 6734
dne 6735
intro 6736
intro 6737
gen 6738
mp 6404 6427 6739
mp 6392 6396 6740
intro 6741
intro 6742
gen 6743
gen 6744
mp 443 6385 6745
intro 6746
s 148
* 17 6748
+ 6749 5
* 112 6750
s 6751
= 6752 1
* 17 17
* 5 6754
* 1 6755
* 1 17
+ 6757 5456
+ 6756 6758
+ 51 6759
s 348
* 6761 6748
= 1 6762
= 6762 1
+ 51 5456
+ 51 6757
* 6765 6766
+ 51 5434
+ 51 5432
* 6768 6769
= 6770 1
+ 6756 5456
+ 6766 6772
* 5 5437
+ 6774 5434
+ 6769 6775
= 6776 1
+ 6757 6772
+ 51 6778
+ 5432 6775
+ 51 6780
= 6781 216
+ 6774 1
+ 5432 6783
+ 5432 1
+ 6774 6785
= 6784 6786
+ 5457 8
+ 5457 1
+ 5 6789
= 6788 6790
all 6791
spec 34 6757 907
spec 6792 6756 6793
spec 6787 5456 6794
refl 6779
law 6796
subst 6782 6778 6759 6795 6797
+ 6769 1
+ 51 6785
= 6799 6800
+ 4957 1
= 6802 6290
all 6803
spec 23 51 907
spec 6804 6757 6805
spec 6801 6772 6806
subst 6777 6779 6760 6798 6807
* 51 6766
* 5456 6766
+ 6809 6810
* 51 6769
* 5434 6769
+ 6812 6813
= 6814 1
+ 6766 6810
+ 6769 6813
= 6817 6799
= 6813 1
+ 5456 6756
+ 5434 1
+ 1 5434
= 6821 6822
spec 15 5456 907
spec 6823 6756 6824
* 5456 6757
+ 5754 6826
* 5434 51
* 5434 5432
+ 6828 6829
= 6830 1
+ 5456 6826
+ 5434 6829
= 6833 6821
= 6829 1
* 1 6754
* 5 6836
* 5 5436
* 17 6838
= 6839 1
* 64 6754
spec 5763 6754 5764
* 59 6754
* 69 5436
* 1 5436
= 6844 6845
= 70 6757
spec 66 5 907
spec 6847 1 6848
refl 6843
law 6850
subst 6846 59 64 6849 6851
= 1 6844
* 148 1
* 112 59
= 6854 6855
all 6856
spec 86 5 907
spec 6857 1 6858
spec 84 6754 6859
subst 6853 6843 6837 6860 6851
subst 6840 6843 6841 6852 6861
subst 6840 6841 6756 6842 6862
* 17 6757
* 5 6864
* 112 5432
* 17 6866
= 6867 70
= 6866 1
* 6757 17
* 5432 1
* 5 238
= 6871 6872
spec 85 17 5300
spec 6873 17 6874
* 70 17
* 148 112
= 6877 5947
= 238 5947
spec 66 17 907
spec 6879 1 6880
refl 6876
law 6882
subst 6878 70 6757 6881 6883
= 1 6877
spec 5693 1 5694
spec 6856 17 6886
subst 6885 6876 6864 6887 6883
subst 6869 6876 6870 6884 6888
subst 6869 6870 6836 6875 6889
refl 6865
law 6891
subst 6868 6864 6836 6890 6892
* 17 238
= 5781 6894
spec 6857 17 6858
spec 6895 6757 6896
subst 6835 6865 6837 6893 6897
subst 6835 6837 6756 6863 6898
refl 6832
law 6900
subst 6834 6826 6756 6899 6901
+ 1 6829
= 6830 6903
spec 53 5456 907
refl 6827
law 6906
subst 6904 5754 5456 6905 6907
subst 6831 6832 6820 6902 6908
* 5434 216
+ 6828 5781
= 6910 6911
* 5459 8
* 5459 5
+ 6914 5687
= 6913 6915
all 6916
spec 74 5456 907
spec 6917 51 6918
spec 6912 6757 6919
subst 6819 6827 6820 6909 6920
subst 6819 6820 6772 6825 6921
refl 6816
law 6923
subst 6818 6810 6772 6922 6924
+ 1 6813
= 6814 6926
= 6812 1
* 51 51
* 51 6757
+ 6929 6930
* 51 5432
+ 6929 6932
= 6933 1
+ 51 6930
+ 51 6932
= 6936 216
spec 56 6757 907
refl 6935
law 6939
subst 6937 6930 6757 6938 6940
+ 1 6932
= 6933 6942
spec 56 51 907
refl 6931
law 6945
subst 6943 6929 51 6944 6946
subst 6934 6935 6766 6941 6947
* 51 216
+ 6929 55
= 6949 6950
spec 6259 51 6260
spec 6951 6757 6952
subst 6928 6931 6766 6948 6953
refl 6811
law 6955
subst 6927 6809 6766 6954 6956
subst 6815 6816 6773 6925 6957
* 6768 1
+ 55 5781
= 6959 6960
spec 4961 5456 4962
spec 6961 6766 6962
subst 6771 6811 6773 6958 6963
subst 6771 6773 6760 6808 6964
* 6765 402
* 6768 6748
= 6967 6959
= 6748 1
+ 6757 51
+ 1 5432
= 6785 6971
spec 15 6757 907
spec 6972 51 6973
s 6757
+ 5432 51
= 1 6976
= 6976 1
+ 6757 0
s 6979
+ 5432 0
s 6981
= 6982 193
add0 6757
law 6984
refl 6980
law 6986
subst 6983 6979 6757 6985 6987
addS 6757 0
law 6989
subst 6978 6980 6975 6988 6990
refl 6970
law 6992
subst 6977 6970 6975 6991 6993
= 6748 193
refl 402
law 6996
subst 6995 70 6757 6881 6997
subst 6969 6975 6970 6994 6998
subst 6969 6970 6766 6974 6999
refl 6966
law 7001
subst 6968 402 6766 7000 7002
* 1 6748
= 6762 7004
= 6761 1
+ 5456 51
spec 6823 51 6824
s 5456
+ 5434 51
= 1 7010
= 7010 1
+ 5456 0
s 7013
+ 5434 0
s 7015
= 7016 193
add0 5456
law 7018
refl 7014
law 7020
subst 7017 7013 5456 7019 7021
addS 5456 0
law 7023
subst 7012 7014 7009 7022 7024
refl 7007
law 7026
subst 7011 7007 7009 7025 7027
= 6761 193
spec 6879 5 6880
refl 407
law 7031
subst 7029 69 5456 7030 7032
subst 7006 7009 7007 7028 7033
subst 7006 7007 6765 7008 7034
refl 408
law 7036
subst 7005 407 6765 7035 7037
subst 6764 6966 6767 7003 7038
subst 6764 6767 6760 6965 7039
subst 6763 408 6760 7040 7037
+ 6759 51
+ 5432 5434
+ 6774 7043
+ 7044 51
= 7045 1
+ 51 6758
+ 6756 7047
+ 6774 216
+ 51 6783
= 7049 7050
* 17 5462
+ 7052 8
+ 7052 1
+ 5 7054
= 7053 7055
all 7056
spec 34 6756 907
spec 7057 51 7058
spec 7051 6758 7059
+ 6758 51
+ 6756 7061
+ 7043 51
+ 6774 7063
= 7064 6783
= 7063 1
+ 6757 6765
+ 5432 216
= 7068 6800
spec 6792 51 6793
spec 7069 5456 7070
+ 6757 7007
+ 5432 7010
= 7073 6785
refl 7072
law 7075
subst 7074 7007 6765 7008 7076
+ 7043 1
+ 5432 6821
= 7078 7079
+ 5457 5
+ 7081 1
= 7082 6788
all 7083
spec 23 6757 907
spec 7084 5456 7085
spec 7080 51 7086
subst 7066 7072 7067 7077 7087
subst 7066 7067 7047 7071 7088
refl 7062
law 7090
subst 7065 7061 7047 7089 7091
+ 7044 1
+ 6774 7078
= 7093 7094
+ 7052 5
+ 7096 1
= 7097 7053
all 7098
spec 23 6756 907
spec 7099 6758 7100
spec 7095 51 7101
subst 7046 7062 7048 7092 7102
subst 7046 7048 6760 7060 7103
s 6759
= 1 7045
+ 6759 0
s 7107
+ 7044 0
s 7109
= 7110 193
add0 6759
law 7112
refl 7108
law 7114
subst 7111 7107 6759 7113 7115
addS 6759 0
law 7117
subst 7046 7108 7105 7116 7118
refl 7042
law 7120
subst 7106 7042 7105 7119 7121
= 6752 193
= 6751 1
* 1 5456
+ 7125 5
+ 1 7126
* 17 7127
* 5 5434
+ 7129 17
+ 5 7130
* 112 7131
= 7132 1
* 17 7126
+ 70 7134
* 112 7130
+ 148 7136
= 7137 1
+ 6757 7134
+ 5432 7136
= 7140 6785
= 7136 1
* 17 7125
+ 7143 69
* 112 7129
+ 7145 348
= 7146 1
+ 6756 69
+ 6774 348
= 7149 6783
refl 7148
law 7151
subst 7150 69 5456 7030 7152
+ 1 348
= 7146 7154
= 7145 1
* 17 5456
* 1 7157
* 5 6147
= 7159 59
= 6147 1
* 5456 17
spec 6895 17 6896
* 69 17
= 6153 5947
refl 7164
law 7166
subst 7165 69 5456 7030 7167
= 1 6153
* 348 1
* 112 70
= 7170 7171
spec 5693 5 5694
spec 7172 17 7173
subst 7169 7164 7157 7174 7167
subst 7161 7164 7162 7168 7175
subst 7161 7162 6755 7163 7176
refl 7158
law 7178
subst 7160 7157 6755 7177 7179
* 6757 5456
spec 6873 5456 6874
* 70 5456
* 148 5434
= 7184 5435
refl 7183
law 7186
subst 7185 70 6757 6881 7187
= 1 7184
spec 6856 5456 6886
subst 7189 7183 7143 7190 7187
subst 7156 7183 7181 7188 7191
subst 7156 7181 7158 7182 7192
subst 7156 7158 6756 7180 7193
refl 7144
law 7195
subst 7155 7143 6756 7194 7196
subst 7147 7148 6772 7153 7197
+ 7129 1
* 112 7199
+ 7145 238
= 7200 7201
spec 5660 7125 5661
spec 7202 5 7203
subst 7142 7144 6772 7198 7204
refl 7139
law 7206
subst 7141 7134 6772 7205 7207
+ 1 7136
= 7137 7209
refl 7135
law 7211
subst 7210 70 6757 6881 7212
subst 7138 7139 6778 7208 7213
spec 5660 1 5661
spec 4805 7126 7215
subst 7133 7135 6778 7214 7216
subst 7133 6778 6759 6795 7217
= 6751 238
= 6750 1
+ 7126 1
+ 7130 5
= 7222 1
+ 7125 13
+ 7129 8
+ 5 7199
= 7225 7226
* 17 5459
+ 7228 8
+ 7228 1
+ 5 7230
= 7229 7231
all 7232
spec 34 7125 907
spec 7233 1 7234
spec 7227 5 7235
+ 7125 8
+ 7129 18
= 7238 7199
refl 7237
law 7240
subst 7239 8 13 5006 7241
+ 7130 1
+ 7129 25
= 7243 7244
+ 7228 5
+ 7246 1
= 7247 7229
all 7248
spec 23 7125 907
spec 7249 5 7250
spec 7245 1 7251
subst 7223 7237 7224 7242 7252
subst 7223 7224 7127 7236 7253
= 6750 13
= 6749 1
* 5 6766
* 17 6769
= 7258 1
+ 5 7125
spec 4120 7125 4121
* 5 6757
+ 4789 7262
* 17 5432
+ 4792 7264
= 7265 1
+ 5 7262
+ 17 7264
= 7268 25
= 7264 1
* 64 17
spec 5763 17 5764
* 59 17
* 69 112
= 7274 5947
refl 7273
law 7276
subst 7275 59 64 6849 7277
= 1 7274
spec 84 17 6859
subst 7279 7273 7262 7280 7277
subst 7270 7273 7271 7278 7281
subst 7270 7271 7125 7272 7282
refl 7267
law 7284
subst 7269 7262 7125 7283 7285
+ 1 7264
= 7265 7287
refl 7263
law 7289
subst 7288 4789 5 4815 7290
subst 7266 7267 7260 7286 7291
spec 4822 6757 4823
subst 7259 7263 7260 7292 7293
subst 7259 7260 7126 7261 7294
= 6749 70
refl 403
law 7297
subst 7296 402 6766 7000 7298
subst 7256 7257 7126 7295 7299
refl 404
law 7301
subst 7255 403 7126 7300 7302
subst 7220 7221 7127 7254 7303
refl 405
law 7305
subst 7219 404 7127 7304 7306
subst 7124 7128 6759 7218 7307
refl 406
law 7309
subst 7123 405 6759 7308 7310
subst 6753 7105 7042 7122 7311
subst 6753 7042 6760 7104 7312
subst 6753 6760 408 7041 7313
gen 7314
gen 7315
gen 7316
mp 412 6747 7317
intro 7318
* 1088 5
* 1544 1
s 7321
= 7320 7322
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
= 58 364
imp 7330 89
all 7331
spec 2789 193 907
spec 220 1 907
mp 220 7333 7334
imp 635 186
imp 2622 7336
spec 1001 17 1002
spec 7337 112 7338
+ 193 5
= 7340 17
spec 421 5 907
+ 6 17
= 7343 1
+ 51 13
+ 168 5
= 1 7346
= 7346 1
+ 1790 5
= 7349 1
+ 51 18
= 7351 216
refl 6290
law 7353
subst 7352 8 13 5006 7354
+ 1790 1
+ 51 25
= 7356 7357
spec 6804 5 6805
spec 7358 1 7359
subst 7350 6290 7345 7355 7360
= 7346 13
= 168 1
spec 4120 51 4121
= 1 1792
= 1792 1
= 1799 193
add0 5
law 7368
refl 1383
law 7370
subst 7367 1382 5 7369 7371
addS 5 0
law 7373
subst 7366 1383 6 7372 7374
refl 1823
law 7376
subst 7365 1823 6 7375 7377
subst 7363 1823 4957 7364 7378
refl 7
law 7380
subst 7362 6 4957 7379 7381
subst 7348 6802 7345 7361 7382
subst 7347 7 7345 7383 7381
+ 216 5
spec 6804 1 6805
spec 6803 5 7386
= 7343 42
= 6 1
spec 15 1 907
spec 14 51 7390
= 1 1823
= 1823 1
s 1241
= 1383 193
refl 7394
law 7396
subst 7395 1241 1 1378 7397
addS 1 0
law 7399
subst 7393 7394 193 7398 7400
refl 1694
law 7402
subst 7392 1694 193 7401 7403
subst 7389 1694 216 7391 7404
refl 7340
law 7406
subst 7388 193 216 7405 7407
subst 7344 7385 7345 7387 7408
subst 7344 7345 7 7384 7409
subst 7344 7 17 907 7410
mp 7341 7342 7411
intro 7412
mp 423 7339 7413
mp 1950 7414 907
mp 1205 7335 7415
* 2946 5
s 6670
= 7417 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
* 1088 1
* 1087 1087
* 1087 7427
s 7428
= 7426 7429
imp 7430 89
all 7431
= 216 1087
imp 7433 89
all 7434
imp 7435 89
spec 346 380 907
= 216 568
imp 7438 89
all 7439
imp 7440 89
imp 229 7441
imp 4307 7442
spec 236 168 907
spec 7443 364 7444
mp 4303 7445 4338
mp 2836 7446 907
mp 7436 7437 7447
* 563 690
s 7449
* 7450 5
s 6655
= 7451 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
* 561 17
* 561 2945
* 7460 7461
+ 7462 5
* 2946 7463
= 7464 7418
imp 7465 89
all 7466
imp 7467 89
* 283 5
* 283 1087
* 7469 7470
+ 7471 1
spec 7457 7472 907
* 1088 7472
* 1544 7471
s 7475
= 7474 7476
spec 7466 7471 907
= 7464 1
* 1088 7471
+ 7480 7426
* 2946 7462
+ 7482 7417
= 7483 1
+ 7480 7429
* 2945 2945
* 2945 7486
s 7487
+ 7482 7488
= 7489 1
* 513 7471
s 7491
+ 7480 7492
* 725 7462
s 7494
+ 7482 7495
= 7496 1
+ 1088 513
* 7498 7471
s 7499
+ 2946 725
* 7501 7462
s 7502
* 1 7462
s 7504
= 7503 7505
= 1 1594
= 1594 1
+ 283 168
* 7509 512
s 7510
+ 561 283
* 7512 519
s 7513
= 7514 1
+ 1087 513
s 7516
= 1 7501
+ 2946 1
+ 2945 1
s 7520
= 7519 7521
spec 11 1087 907
spec 7522 513 7523
refl 7498
law 7525
subst 7518 7498 7517 7524 7526
= 7514 193
* 7512 1
+ 571 288
= 7529 7530
+ 563 5
* 7532 1
+ 3560 59
= 7533 7534
all 7535
spec 80 283 907
spec 7536 168 7537
spec 7531 512 7538
refl 7511
law 7540
subst 7528 7510 7516 7539 7541
subst 7515 7517 7498 7527 7542
* 1 519
s 7544
= 1594 7545
+ 283 17
s 7547
= 1 7512
addS 283 17
law 7550
refl 7509
law 7552
subst 7549 7509 7548 7551 7553
= 563 193
+ 561 112
= 1 7556
refl 7547
law 7558
subst 7557 7547 127 907 7559
refl 561
law 7561
subst 7555 127 7547 7560 7562
subst 4969 7548 7509 7554 7563
refl 1544
law 7565
subst 7546 561 7509 7564 7566
subst 7508 7511 7498 7543 7567
subst 7507 1544 7498 7568 7566
refl 7500
law 7570
subst 7506 7498 1544 7569 7571
+ 7480 7491
s 7573
+ 7482 7494
s 7575
= 7576 193
= 1 7502
* 7501 1
* 2946 1
* 725 1
+ 7580 7581
= 7579 7582
+ 7450 5
* 7584 1
* 7450 1
+ 7586 59
= 7585 7587
all 7588
spec 80 1088 907
spec 7589 513 7590
spec 7583 7471 7591
refl 7499
law 7593
subst 7578 7499 7573 7592 7594
refl 7574
law 7596
subst 7577 7573 7499 7595 7597
addS 7480 7491
law 7599
subst 7497 7574 7500 7598 7600
subst 7497 7500 7476 7572 7601
+ 7482 193
= 7489 7603
= 1 7494
= 7494 1
* 168 7469
* 512 7470
* 7607 7608
* 519 7461
* 1 7610
= 7611 7487
* 283 7460
= 1 7613
= 7613 1
* 168 5
* 283 7616
* 283 17
* 561 7618
= 7619 571
refl 7617
law 7621
subst 7620 7616 512 907 7622
+ 7129 5432
+ 5456 7624
+ 5 7625
= 1 7619
= 7619 1
+ 5 5456
* 5601 7629
* 4938 5439
= 7631 1
+ 7629 7624
+ 5439 1
+ 17 6821
= 7634 7635
spec 4696 5456 4697
spec 7636 7624 7637
* 51 7629
* 112 7629
+ 7639 7640
* 51 5439
* 127 5439
+ 7642 7643
= 7644 1
+ 7629 7640
+ 5439 7643
= 7647 7634
= 7643 1
+ 5432 7129
+ 1 5457
= 6789 7651
spec 15 5432 907
spec 7652 7129 7653
* 112 5456
+ 148 7655
* 127 5434
+ 146 7657
= 7658 1
+ 5432 7655
+ 5457 7657
= 7661 6789
= 7657 1
* 5 348
* 17 5427
= 7665 70
refl 7664
law 7667
subst 7666 348 5434 5852 7668
* 5432 17
* 5457 1
* 17 5303
= 7671 7672
spec 6857 112 6858
spec 7673 17 7674
* 148 17
* 146 112
= 7677 5947
refl 7676
law 7679
subst 7678 148 5432 6188 7680
= 1 7677
* 146 1
* 127 70
= 7683 7684
spec 6163 5 6164
spec 7685 17 7686
subst 7682 7676 7655 7687 7680
subst 7663 7676 7670 7681 7688
subst 7663 7670 7664 7675 7689
subst 7663 7664 7129 7669 7690
refl 7660
law 7692
subst 7662 7655 7129 7691 7693
+ 1 7657
= 7658 7695
refl 7656
law 7697
subst 7696 148 5432 6188 7698
subst 7659 7660 7650 7694 7699
* 127 25
+ 146 5303
= 7701 7702
* 364 8
+ 5305 4954
= 7704 7705
all 7706
spec 74 112 907
spec 7707 5 7708
spec 7703 5456 7709
subst 7649 7656 7650 7700 7710
subst 7649 7650 7624 7654 7711
refl 7646
law 7713
subst 7648 7640 7624 7712 7714
+ 1 7643
= 7644 7716
= 7642 1
* 51 5456
+ 5265 7719
+ 778 6234
= 7721 1
+ 5 7719
+ 17 6234
= 7724 25
spec 56 5456 907
refl 7723
law 7727
subst 7725 7719 5456 7726 7728
+ 1 6234
= 7721 7730
refl 7720
law 7732
subst 7731 5265 5 6248 7733
subst 7722 7723 7629 7729 7734
spec 6255 5456 6261
subst 7718 7720 7629 7735 7736
refl 7641
law 7738
subst 7717 7639 7629 7737 7739
subst 7645 7646 7633 7715 7740
spec 6356 7629 6357
subst 7632 7641 7633 7741 7742
subst 7632 7633 7626 7638 7743
* 5601 7616
* 4938 7618
= 7746 6354
= 7618 1
* 1790 5
* 5601 17
= 7750 1
+ 5265 69
+ 778 348
= 7753 1
+ 5 69
+ 17 348
= 7756 25
refl 7755
law 7758
subst 7757 69 5456 7030 7759
= 7753 7154
refl 7752
law 7762
subst 7761 5265 5 6248 7763
subst 7754 7755 7629 7760 7764
= 6335 6338
spec 4961 17 4962
spec 7766 5 7767
subst 7751 7752 7629 7765 7768
= 7618 6757
refl 7616
law 7771
subst 7770 168 1790 1814 7772
subst 7748 7749 7629 7769 7773
refl 7745
law 7775
subst 7747 7616 7629 7774 7776
* 1 7618
= 7619 7778
subst 7779 283 5601 5824 7622
subst 7628 7745 7630 7777 7780
subst 7628 7630 7626 7744 7781
subst 7627 7617 7626 7782 7622
+ 5 5432
* 1790 7784
+ 17 5457
* 5601 7786
= 7787 1
+ 5456 7129
+ 7784 7789
+ 5434 7228
+ 7786 7791
= 7792 1
+ 5432 7789
+ 5 7794
+ 5457 7791
+ 17 7796
= 7797 25
= 7796 1
+ 5456 7650
+ 5457 7228
+ 5434 7801
= 7802 6821
refl 7800
law 7804
subst 7803 7650 7624 7654 7805
+ 5457 6821
+ 5434 6789
= 7807 7808
+ 5572 8
+ 5572 1
+ 5 7811
= 7810 7812
all 7813
spec 34 5432 907
spec 7814 5456 7815
spec 7809 7129 7816
subst 7799 7800 7625 7806 7817
refl 7795
law 7819
subst 7798 7794 7625 7818 7820
+ 7786 1
+ 17 6789
= 7822 7823
spec 4696 5432 4697
spec 7824 7789 7825
subst 7793 7795 7626 7821 7826
* 51 7784
* 17 7784
+ 7828 7829
* 51 7786
* 112 7786
+ 7831 7832
= 7833 1
+ 7784 7829
+ 7786 7832
= 7836 7822
= 7832 1
+ 69 7264
* 112 5457
+ 348 7840
= 7841 1
+ 5456 7264
+ 5434 7840
= 7844 6821
= 7840 1
* 5456 112
spec 6895 112 6896
* 348 127
= 7849 5295
refl 7274
law 7851
subst 7850 69 5456 7030 7852
= 1 7849
spec 7172 112 7173
subst 7854 7274 7264 7855 7852
subst 7846 7274 7847 7853 7856
subst 7846 7847 7129 7848 7857
refl 7843
law 7859
subst 7845 7264 7129 7858 7860
+ 1 7840
= 7841 7862
refl 7839
law 7864
subst 7863 69 5456 7030 7865
subst 7842 7843 7789 7861 7866
* 112 25
+ 348 238
= 7868 7869
spec 5660 5 5661
spec 7870 5432 7871
subst 7838 7839 7789 7867 7872
refl 7835
law 7874
subst 7837 7829 7789 7873 7875
+ 1 7832
= 7833 7877
= 7831 1
+ 5265 6932
* 51 5457
+ 778 7881
= 7882 1
+ 5 6932
+ 17 7881
= 7885 25
spec 56 5432 907
refl 7884
law 7888
subst 7886 6932 5432 7887 7889
+ 1 7881
= 7882 7891
refl 7880
law 7893
subst 7892 5265 5 6248 7894
subst 7883 7884 7784 7890 7895
spec 6255 5432 6261
subst 7879 7880 7784 7896 7897
refl 7830
law 7899
subst 7878 7828 7784 7898 7900
subst 7834 7835 7790 7876 7901
spec 7766 7784 7767
subst 7788 7830 7790 7902 7903
subst 7788 7790 7626 7827 7904
* 1790 7469
* 5601 7460
= 7907 6335
= 7460 1
* 5601 5
* 4938 17
= 7911 1
+ 5265 148
+ 778 146
= 7914 1
+ 5 148
+ 17 146
= 7917 25
refl 7916
law 7919
subst 7918 148 5432 6188 7920
+ 1 146
= 7914 7922
refl 7913
law 7924
subst 7923 5265 5 6248 7925
subst 7915 7916 7784 7921 7926
spec 6356 5 6357
subst 7912 7913 7784 7927 7928
= 7460 6757
refl 7469
law 7931
subst 7930 283 5601 5824 7932
subst 7909 7910 7784 7929 7933
refl 7906
law 7935
subst 7908 7469 7784 7934 7936
* 1 7460
= 7613 7938
refl 7607
law 7940
subst 7939 168 1790 1814 7941
subst 7615 7906 7785 7937 7942
subst 7615 7785 7626 7905 7943
subst 7615 7626 7617 7783 7944
subst 7615 7617 1087 7623 7945
subst 7614 7607 1087 7946 7941
* 2945 1
= 7948 7487
= 1 7610
= 7610 1
* 512 283
* 7952 1087
* 519 561
* 7954 2945
* 1 2945
= 7955 7956
* 519 1
= 7958 7544
spec 66 512 907
spec 7959 283 7960
refl 7953
law 7962
subst 7957 7952 1087 7961 7963
= 1 7955
* 7954 1
* 519 571
= 7966 7967
* 690 5
* 7969 1
* 690 59
= 7970 7971
all 7972
spec 86 512 907
spec 7973 283 7974
spec 7968 1087 7975
subst 7965 7953 7608 7976 7963
subst 7951 7953 7427 7964 7977
refl 7608
law 7979
subst 7950 7608 7427 7978 7980
refl 7428
law 7982
subst 7949 7427 7608 7981 7983
subst 7612 1087 7607 7947 7984
* 7460 1
* 725 7986
* 7613 7958
= 7987 7988
* 1327 59
* 690 1
* 568 7991
= 7990 7992
all 7993
* 3556 59
* 2063 70
= 7995 7996
all 7997
all 7998
spec 354 168 907
spec 7999 512 8000
spec 7994 7469 8001
spec 7989 7470 8002
subst 7606 7609 7428 7985 8003
refl 7491
law 8005
subst 7605 7491 7428 8004 8006
refl 7485
law 8008
subst 7604 7428 7491 8007 8009
subst 7490 7493 7476 7602 8010
+ 7482 1
= 7483 8012
refl 7481
law 8014
subst 8013 7426 7429 907 8015
subst 7484 7485 7476 8011 8016
+ 7462 1
* 2946 8018
+ 7482 7580
= 8019 8020
* 7450 8
+ 7451 7586
= 8022 8023
all 8024
spec 74 1088 907
spec 8025 7471 8026
spec 8021 1 8027
subst 7479 7481 7476 8017 8028
mp 7477 7478 8029
intro 8030
mp 7468 7473 8031
intro 8032
mp 7459 907 8033
intro 8034
gen 8035
mp 7432 7448 8036
intro 8037
dne 8038
mp 7425 907 8039
intro 8040
gen 8041
mp 7332 7416 8042
intro 8043
dne 8044
mp 7329 907 8045
intro 8046
gen 8047
mp 378 907 8048
intro 8049
dne 8050
intro 8051
intro 8052
intro 8053
intro 8054
gen 8055
gen 8056
gen 8057
gen 8058
mp 401 7319 8059
intro 8060
* 5427 69
= 8062 1
* 112 83
* 112 69
* 127 8065
= 8066 1
* 112 5762
* 146 148
= 1 8069
spec 7685 70 7686
refl 350
law 8072
subst 8070 350 8068 8071 8073
= 8066 5303
= 8065 1
* 17 148
= 1 8077
= 8077 1
= 8077 70
refl 5762
law 8081
subst 8080 70 6757 6881 8082
subst 8079 7262 7125 7283 8083
subst 8078 5762 7125 8084 8082
* 17 64
= 7655 1
* 1 69
= 7664 59
refl 8088
law 8090
subst 8089 69 5456 7030 8091
* 6757 5
spec 6873 5 6874
* 70 5
= 7676 6757
refl 8095
law 8097
subst 8096 70 6757 6881 8098
= 1 7676
spec 6856 5 6886
subst 8100 8095 8086 8101 8098
subst 8087 8095 8093 8099 8102
subst 8087 8093 8088 8094 8103
subst 8087 8088 7125 8092 8104
= 8065 238
refl 83
law 8107
subst 8106 59 64 6849 8108
subst 8076 8086 7125 8105 8109
subst 8076 7125 5762 8085 8110
refl 8064
law 8112
subst 8075 83 5762 8111 8113
subst 8067 8068 350 8074 8114
spec 6162 59 6165
subst 8063 8064 350 8115 8116
gen 8117
gen 8118
gen 8119
gen 8120
mp 355 8061 8121
intro 8122
spec 337 1 907
mp 229 8124 907
* 168 1
* 17 6754
s 8127
= 8126 8128
imp 8129 89
all 8130
imp 8131 89
s 59
* 6 8133
= 8134 341
spec 8130 8133 907
s 64
* 193 8137
* 1 1
* 1 8139
s 8140
= 8138 8141
subst 1277 5 193 907 1279
s 6
* 6 5
s 8145
* 8144 8146
= 8147 1
+ 8139 8140
+ 8139 8149
+ 8139 8150
+ 1 8151
+ 1 8152
+ 1 8153
+ 51 8154
+ 51 8155
* 193 193
* 193 8157
s 8158
* 6 6
* 6 8160
s 8161
= 1 8162
= 8162 1
+ 8155 51
+ 339 340
+ 339 8166
+ 339 8167
+ 5 8168
+ 5 8169
+ 5 8170
+ 51 8171
+ 8172 51
= 8173 1
+ 8154 51
+ 51 8175
+ 8171 51
+ 51 8177
= 8178 216
= 8177 1
+ 51 8153
+ 1 8181
spec 6291 8153 6293
+ 8153 51
+ 1 8184
+ 8170 51
+ 5 8186
= 8187 8
= 8186 1
+ 51 8152
+ 1 8190
spec 6291 8152 6293
+ 8152 51
+ 1 8193
+ 8169 51
+ 5 8195
= 8196 8
= 8195 1
+ 51 8151
+ 1 8199
spec 6291 8151 6293
+ 8151 51
+ 1 8202
+ 8168 51
+ 5 8204
= 8205 8
= 8204 1
+ 51 8150
+ 8139 8208
+ 339 216
+ 339 1
+ 51 8211
= 8210 8212
+ 6754 8
+ 6754 1
+ 5 8215
= 8214 8216
all 8217
spec 34 8139 907
spec 8218 51 8219
spec 8213 8150 8220
+ 8150 51
+ 8139 8222
+ 8167 51
+ 339 8224
= 8225 8211
= 8224 1
+ 51 8149
+ 8139 8228
spec 8213 8149 8220
+ 8149 51
+ 8139 8231
+ 8166 51
+ 339 8233
= 8234 8211
= 8233 1
+ 51 8140
+ 8139 8237
spec 8213 8140 8220
+ 8140 51
+ 8139 8240
+ 340 51
+ 339 8242
= 8243 8211
+ 340 1
+ 1 340
= 8245 8246
spec 15 8140 907
spec 8247 51 8248
refl 8241
law 8250
subst 8244 8240 8237 8249 8251
+ 8166 1
+ 339 8245
= 8253 8254
+ 6754 5
+ 8256 1
= 8257 8214
all 8258
spec 23 8139 907
spec 8259 8140 8260
spec 8255 51 8261
subst 8236 8241 8238 8252 8262
subst 8236 8238 8228 8239 8263
refl 8232
law 8265
subst 8235 8231 8228 8264 8266
+ 8167 1
+ 339 8253
= 8268 8269
spec 8259 8149 8260
spec 8270 51 8271
subst 8227 8232 8229 8267 8272
subst 8227 8229 8208 8230 8273
refl 8223
law 8275
subst 8226 8222 8208 8274 8276
+ 8168 1
+ 339 8268
= 8278 8279
spec 8259 8150 8260
spec 8280 51 8281
subst 8207 8223 8209 8277 8282
subst 8207 8209 8199 8221 8283
refl 8203
law 8285
subst 8206 8202 8199 8284 8286
+ 8169 1
+ 5 8278
= 8288 8289
spec 22 8151 4739
spec 8290 51 8291
subst 8198 8203 8200 8287 8292
subst 8198 8200 8190 8201 8293
refl 8194
law 8295
subst 8197 8193 8190 8294 8296
+ 8170 1
+ 5 8288
= 8298 8299
spec 22 8152 4739
spec 8300 51 8301
subst 8189 8194 8191 8297 8302
subst 8189 8191 8181 8192 8303
refl 8185
law 8305
subst 8188 8184 8181 8304 8306
+ 8171 1
+ 5 8298
= 8308 8309
spec 22 8153 4739
spec 8310 51 8311
subst 8180 8185 8182 8307 8312
subst 8180 8182 8155 8183 8313
refl 8176
law 8315
subst 8179 8175 8155 8314 8316
+ 8172 1
+ 51 8308
= 8318 8319
spec 6804 8154 6805
spec 8320 51 8321
subst 8174 8176 8156 8317 8322
s 8155
= 1 8173
+ 8155 0
s 8326
+ 8172 0
s 8328
= 8329 193
add0 8155
law 8331
refl 8327
law 8333
subst 8330 8326 8155 8332 8334
addS 8155 0
law 8336
subst 8174 8327 8324 8335 8337
refl 8165
law 8339
subst 8325 8165 8324 8338 8340
= 8162 193
= 8161 1
+ 1 8139
+ 1 8344
+ 51 8345
* 216 8346
+ 5 339
+ 5 8348
+ 51 8349
* 4957 8350
= 8351 1
+ 1 8150
+ 8346 8353
+ 5 8167
+ 8350 8355
= 8356 1
+ 8345 8353
+ 51 8358
+ 8349 8355
+ 51 8360
= 8361 216
= 8360 1
+ 8344 8353
+ 1 8364
+ 8348 8355
+ 5 8366
= 8367 8
= 8366 1
+ 8139 8353
+ 1 8370
+ 339 8355
+ 5 8372
= 8373 8
+ 339 8
+ 5 8211
= 8375 8376
spec 8218 1 8219
spec 8377 8150 8378
refl 8371
law 8380
subst 8374 8370 8152 8379 8381
+ 8348 1
= 8383 8376
spec 22 8139 4739
spec 8384 8353 8385
subst 8369 8371 8153 8382 8386
refl 8365
law 8388
subst 8368 8364 8153 8387 8389
+ 8349 1
+ 5 8383
= 8391 8392
spec 22 8344 4739
spec 8393 8353 8394
subst 8363 8365 8154 8390 8395
refl 8359
law 8397
subst 8362 8358 8154 8396 8398
+ 8350 1
+ 51 8391
= 8400 8401
spec 6804 8345 6805
spec 8402 8353 8403
subst 8357 8359 8155 8399 8404
* 51 8346
* 1 8346
+ 8406 8407
* 51 8350
* 5 8350
+ 8409 8410
= 8411 1
+ 8346 8407
+ 8350 8410
= 8414 8400
= 8410 1
* 1 8345
+ 52 8417
* 5 8349
+ 4789 8419
= 8420 1
+ 1 8417
+ 5 8419
= 8423 8
= 8419 1
* 1 8344
+ 8139 8426
* 5 8348
+ 339 8428
= 8429 8211
* 5 8
+ 339 59
= 8431 8432
spec 73 1 4843
spec 8433 8139 8434
refl 8427
law 8436
subst 8430 8426 8149 8435 8437
spec 8433 8344 8434
subst 8425 8427 8150 8438 8439
refl 8422
law 8441
subst 8424 8417 8150 8440 8442
+ 1 8419
= 8420 8444
refl 8418
law 8446
subst 8445 52 1 4851 8447
subst 8421 8422 8353 8443 8448
spec 4858 8345 4859
subst 8416 8418 8353 8449 8450
refl 8413
law 8452
subst 8415 8407 8353 8451 8453
+ 1 8410
= 8411 8455
= 8409 1
* 51 8345
+ 6929 8458
* 51 8349
+ 6929 8460
= 8461 1
+ 51 8458
+ 51 8460
= 8464 216
= 8460 1
* 51 8344
+ 55 8467
* 51 8348
+ 5265 8469
= 8470 1
+ 1 8467
+ 5 8469
= 8473 8
= 8469 1
* 51 8139
+ 55 8476
* 51 339
+ 5265 8478
= 8479 1
+ 1 8476
+ 5 8478
= 8482 8
spec 56 8139 907
refl 8481
law 8485
subst 8483 8476 8139 8484 8486
+ 1 8478
= 8479 8488
refl 8477
law 8490
subst 8489 55 1 5362 8491
subst 8480 8481 8344 8487 8492
spec 6259 1 6260
spec 6258 8139 8494
subst 8475 8477 8344 8493 8495
refl 8472
law 8497
subst 8474 8467 8344 8496 8498
+ 1 8469
= 8470 8500
refl 8468
law 8502
subst 8501 55 1 5362 8503
subst 8471 8472 8345 8499 8504
spec 6258 8344 8494
subst 8466 8468 8345 8505 8506
refl 8463
law 8508
subst 8465 8458 8345 8507 8509
+ 1 8460
= 8461 8511
refl 8459
law 8513
subst 8512 6929 51 6944 8514
subst 8462 8463 8346 8510 8515
spec 6951 8345 6952
subst 8457 8459 8346 8516 8517
refl 8408
law 8519
subst 8456 8406 8346 8518 8520
subst 8412 8413 8354 8454 8521
spec 4961 1 4962
spec 4960 8346 8523
subst 8352 8408 8354 8522 8524
subst 8352 8354 8155 8405 8525
* 216 8157
* 4957 8160
= 8528 4958
= 8160 1
* 216 216
* 4957 4957
= 8532 1
+ 216 8344
spec 6803 8344 7386
* 1 216
+ 6949 8536
* 51 4957
* 5 4957
+ 8538 8539
= 8540 1
+ 216 8536
+ 4957 8539
= 8543 6802
= 8539 1
+ 52 8139
+ 4789 339
+ 1 339
= 8547 8548
refl 8546
law 8550
subst 8549 52 1 4851 8551
spec 4858 1 4859
subst 8545 8546 8344 8552 8553
refl 8542
law 8555
subst 8544 8536 8344 8554 8556
+ 1 8539
= 8540 8558
= 8538 1
+ 6929 5265
= 8561 1
+ 51 55
+ 51 5265
= 8564 216
refl 8563
law 8566
subst 8565 55 1 5362 8567
+ 1 5265
= 8561 8569
refl 6950
law 8571
subst 8570 6929 51 6944 8572
subst 8562 8563 216 8568 8573
spec 6951 1 6952
subst 8560 6950 216 8574 8575
refl 8537
law 8577
subst 8559 6949 216 8576 8578
subst 8541 8542 8534 8557 8579
spec 4960 216 8523
subst 8533 8537 8534 8580 8581
subst 8533 8534 8346 8535 8582
* 216 193
* 4957 6
= 8585 4958
refl 8584
law 8587
subst 8586 193 216 7405 8588
* 1 6
= 8160 8590
refl 8157
law 8592
subst 8591 193 216 7405 8593
subst 8530 8584 8531 8589 8594
subst 8530 8531 8346 8583 8595
refl 8527
law 8597
subst 8529 8157 8346 8596 8598
* 1 8160
= 8161 8600
refl 8158
law 8602
subst 8601 193 216 7405 8603
subst 8343 8527 8347 8599 8604
subst 8343 8347 8155 8526 8605
refl 8159
law 8607
subst 8342 8158 8155 8606 8608
subst 8164 8324 8165 8341 8609
subst 8164 8165 8156 8323 8610
subst 8163 8159 8156 8611 8608
+ 51 216
+ 51 8344
* 8613 8614
+ 51 4957
+ 51 8348
* 8616 8617
= 8618 1
+ 1 8353
+ 51 8620
+ 8614 8621
+ 5 8355
+ 51 8623
+ 8617 8624
= 8625 1
+ 8344 8621
+ 51 8627
+ 8348 8624
+ 51 8629
= 8630 216
= 8629 1
+ 8139 8621
+ 1 8633
+ 339 8624
+ 5 8635
= 8636 8
= 8635 1
+ 8139 8620
+ 51 8639
+ 339 8623
+ 51 8641
= 8642 216
= 8641 1
spec 8377 8353 8378
subst 8644 8371 8153 8382 8645
refl 8640
law 8647
subst 8643 8639 8153 8646 8648
spec 8213 8620 8220
subst 8638 8640 8181 8649 8650
refl 8634
law 8652
subst 8637 8633 8181 8651 8653
spec 8384 8621 8385
subst 8632 8634 8182 8654 8655
subst 8632 8182 8155 8183 8656
refl 8628
law 8658
subst 8631 8627 8155 8657 8659
+ 8617 1
+ 51 8383
= 8661 8662
spec 6804 8344 6805
spec 8663 8621 8664
subst 8626 8628 8156 8660 8665
* 51 8614
* 216 8614
+ 8667 8668
* 51 8617
* 4957 8617
+ 8670 8671
= 8672 1
+ 8614 8668
+ 8617 8671
= 8675 8661
= 8671 1
+ 1 8149
+ 8614 8678
+ 5 8166
+ 8617 8680
= 8681 1
+ 8344 8678
+ 51 8683
+ 8348 8680
+ 51 8685
= 8686 216
= 8685 1
+ 8139 8678
+ 1 8689
+ 339 8680
+ 5 8691
= 8692 8
spec 8377 8149 8378
refl 8690
law 8695
subst 8693 8689 8353 8694 8696
spec 8384 8678 8385
subst 8688 8690 8620 8697 8698
refl 8684
law 8700
subst 8687 8683 8620 8699 8701
spec 8663 8678 8664
subst 8682 8684 8621 8702 8703
* 1 8614
+ 8667 8705
* 5 8617
+ 8670 8707
= 8708 1
+ 8614 8705
+ 8617 8707
= 8711 8661
= 8707 1
+ 52 8426
+ 4789 8428
= 8715 1
+ 1 8426
+ 5 8428
= 8718 8
refl 8717
law 8720
subst 8719 8426 8149 8435 8721
+ 1 8428
= 8715 8723
refl 8714
law 8725
subst 8724 52 1 4851 8726
subst 8716 8717 8678 8722 8727
spec 4858 8344 4859
subst 8713 8714 8678 8728 8729
refl 8710
law 8731
subst 8712 8705 8678 8730 8732
+ 1 8707
= 8708 8734
= 8670 1
+ 6929 8467
+ 6929 8469
= 8738 1
+ 51 8467
+ 51 8469
= 8741 216
refl 8740
law 8743
subst 8742 8467 8344 8496 8744
= 8738 8500
refl 8737
law 8747
subst 8746 6929 51 6944 8748
subst 8739 8740 8614 8745 8749
spec 6951 8344 6952
subst 8736 8737 8614 8750 8751
refl 8706
law 8753
subst 8735 8667 8614 8752 8754
subst 8709 8710 8679 8733 8755
spec 4960 8614 8523
subst 8677 8706 8679 8756 8757
subst 8677 8679 8621 8704 8758
refl 8674
law 8760
subst 8676 8668 8621 8759 8761
+ 1 8671
= 8672 8763
refl 8669
law 8765
subst 8764 8667 8614 8752 8766
subst 8673 8674 8622 8762 8767
* 8616 1
+ 55 4958
= 8769 8770
spec 4961 216 4962
spec 8771 8614 8772
subst 8619 8669 8622 8768 8773
subst 8619 8622 8156 8666 8774
* 193 1
s 8776
* 8613 8777
* 8616 8146
= 8779 8769
= 8146 1
+ 8344 51
+ 8348 51
= 8783 1
+ 51 8139
+ 1 8785
spec 6291 8139 6293
+ 8139 51
+ 1 8788
+ 339 51
+ 5 8790
= 8791 8
= 8211 8548
spec 15 8139 907
spec 8793 51 8794
refl 8789
law 8796
subst 8792 8788 8785 8795 8797
spec 8384 51 8385
subst 8784 8789 8786 8798 8799
subst 8784 8786 8614 8787 8800
s 8344
= 1 8783
+ 8344 0
s 8804
+ 8348 0
s 8806
= 8807 193
add0 8344
law 8809
refl 8805
law 8811
subst 8808 8804 8344 8810 8812
addS 8344 0
law 8814
subst 8784 8805 8802 8813 8815
refl 8782
law 8817
subst 8803 8782 8802 8816 8818
= 8146 193
= 8145 1
* 216 1
* 4957 5
= 8823 1
+ 55 8139
+ 5265 339
= 8826 8548
refl 8825
law 8828
subst 8827 55 1 5362 8829
spec 4960 1 8523
subst 8824 8825 8344 8830 8831
= 8145 64
refl 8776
law 8834
subst 8833 193 216 7405 8835
subst 8821 8822 8344 8832 8836
refl 8777
law 8838
subst 8820 8776 8344 8837 8839
subst 8781 8802 8782 8819 8840
subst 8781 8782 8614 8801 8841
refl 8778
law 8843
subst 8780 8777 8614 8842 8844
* 1 8146
= 8147 8846
s 193
= 8144 1
+ 216 51
+ 4957 51
= 8851 1
+ 51 1694
+ 51 1823
= 8854 216
refl 8853
law 8856
subst 8855 1694 216 7391 8857
spec 6803 51 7386
subst 8852 8853 8613 8858 8859
s 216
= 1 8851
+ 216 0
s 8863
+ 4957 0
s 8865
= 8866 193
add0 216
law 8868
refl 8864
law 8870
subst 8867 8863 216 8869 8871
addS 216 0
law 8873
subst 8852 8864 8861 8872 8874
refl 8850
law 8876
subst 8862 8850 8861 8875 8877
= 8144 193
refl 8848
law 8880
subst 8879 193 216 7405 8881
subst 8849 8861 8850 8878 8882
subst 8849 8850 8613 8860 8883
* 8848 8777
refl 8885
law 8886
subst 8847 8848 8613 8884 8887
subst 8148 8778 8615 8845 8888
subst 8148 8615 8156 8775 8889
subst 8148 8156 8159 8612 8890
subst 8142 193 5 8143 8891
mp 8135 8136 8892
intro 8893
mp 8132 907 8894
intro 8895
gen 8896
mp 196 8125 8897
intro 8898
dne 8899
intro 8900
gen 8901
mp 347 8123 8902
intro 8903
spec 198 1 907
= 0 1
imp 8906 89
imp 229 8907
spec 189 0 907
spec 8908 1 8909
mp 229 8910 907
subst 1353 1 0 907 1355
mp 8906 8911 8912
intro 8913
mp 192 8905 8914
intro 8915
gen 8916
mp 338 8904 8917
intro 8918
imp 316 89
all 8920
= 3356 17
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 616 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
* 193 5
spec 300 8932 907
spec 8931 17 8933
imp 624 89
all 8935
imp 8936 89
spec 8935 1 907
imp 3363 624
* 381 1
+ 8940 5
= 8941 512
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 2269 8946
imp 8947 89
imp 8948 2667
all 8949
= 309 519
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 307 8955
imp 8956 89
= 519 318
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 307 8962
imp 8963 89
imp 8957 8964
all 8965
all 8966
spec 329 112 907
spec 8967 17 8968
spec 8950 5 8969
spec 8939 1 8970
mp 316 8971 907
mp 325 8938 8972
intro 8973
mp 8937 907 8974
intro 8975
gen 8976
mp 8921 8934 8977
intro 8978
dne 8979
gen 8980
gen 8981
gen 8982
mp 336 8919 8983
intro 8984
mp 315 907 3495
intro 8986
dne 8987
mp 307 907 8988
mp 313 907 907
intro 8990
intro 8991
mp 315 907 8992
intro 8993
dne 8994
spec 464 1 907
= 364 1
= 1 3508
subst 8998 309 127 907 3519
subst 8997 309 318 3520 8999
mp 319 8996 9000
intro 9001
mp 466 907 9002
intro 9003
gen 9004
mp 312 8995 9005
intro 9006
dne 9007
mp 322 8989 9008
intro 9009
intro 9010
gen 9011
gen 9012
gen 9013
gen 9014
mp 330 8985 9015
intro 9016
= 289 168
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 287 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 299 9027
all 9028
= 7 168
imp 9030 89
all 9031
imp 9032 89
+ 8126 5
= 9034 0
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 9033 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
ind 299
+ 58 0
= 9046 0
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 220 9051
imp 9052 89
spec 9042 0 907
mp 220 907 7334
* 193 0
+ 9056 0
= 9057 0
spec 9048 0 907
* 6 0
+ 9060 0
= 9061 1
mul0 193
law 9063
add0 9056
law 9065
subst 9062 9056 0 9064 9066
mp 9058 9059 9067
intro 9068
mp 9050 9055 9069
intro 9070
mp 9053 9054 9071
intro 9072
mp 9044 9045 9073
+ 571 5
= 9075 283
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
imp 1175 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
mp 293 907 907
intro 9086
intro 9087
mp 295 907 9088
intro 9089
dne 9090
+ 3560 5
= 9092 561
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 1250 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
= 6 283
imp 9103 89
+ 909 1
= 9105 561
imp 9106 89
all 9107
imp 9108 89
+ 571 168
= 9110 283
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9109 9115
imp 9116 89
spec 9100 6 907
imp 7363 89
+ 756 1
= 9120 5
imp 9121 89
all 9122
imp 9123 89
imp 9119 9124
imp 998 9125
spec 210 6 907
spec 9126 283 9127
mp 2643 9128 907
mp 9104 9129 907
mp 9109 907 9130
+ 288 6
= 9132 168
spec 9112 1 907
+ 568 168
= 9135 1
s 289
s 3542
= 9138 193
refl 9137
law 9140
subst 9139 289 17 907 9141
addS 288 5
law 9143
subst 9136 9137 168 9142 9144
mp 9133 9134 9145
intro 9146
mp 9114 9131 9147
intro 9148
mp 9117 9118 9149
intro 9150
mp 9102 907 9151
intro 9152
+ 571 0
= 9154 283
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 4307 9159
imp 9160 89
spec 9100 0 907
spec 220 112 907
mp 4307 907 9163
* 283 193
+ 9165 0
= 9166 168
spec 9156 193 907
+ 3992 0
= 9169 1
+ 288 283
= 3832 1
+ 64 1
+ 64 168
= 9173 9174
= 1 561
= 1 168
refl 6
law 9178
subst 9177 6 283 907 9179
refl 283
law 9181
subst 9176 283 6 9180 9182
+ 58 6
refl 9184
law 9185
subst 9175 6 283 9183 9186
subst 9172 9132 168 9145 9187
mulS 283 1
law 9189
add0 9165
law 9191
subst 9170 9165 9171 9190 9192
subst 9170 9171 168 9188 9193
mp 9167 9168 9194
intro 9195
mp 9158 9164 9196
intro 9197
mp 9161 9162 9198
intro 9199
mp 9102 907 9200
intro 9201
mp 9104 9153 9202
intro 9203
dne 9204
mp 9102 907 9205
intro 9206
gen 9207
mp 292 9091 9208
intro 9209
dne 9210
intro 9211
mp 295 907 3721
intro 9213
dne 9214
mp 287 9212 9215
mp 9085 907 9216
intro 9217
gen 9218
mp 298 907 9219
intro 9220
dne 9221
intro 9222
gen 9223
mp 9029 9074 9224
gen 9225
mp 301 9017 9226
intro 9227
imp 1286 268
imp 229 9229
all 9230
imp 9231 272
imp 9232 89
imp 9233 89
imp 229 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 280 9239
all 9240
imp 961 268
imp 229 9242
all 9243
imp 9244 200
imp 9245 89
imp 9246 89
imp 229 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
ind 280
= 59 168
imp 9254 89
all 9255
imp 9256 89
imp 961 9257
imp 229 9258
all 9259
imp 102 89
imp 9260 9261
imp 9262 89
imp 9263 89
imp 220 9264
imp 9265 89
spec 9250 193 907
= 216 0
imp 9268 89
all 9269
imp 9270 89
spec 181 0 907
imp 108 229
imp 225 9273
all 9274
spec 125 51 907
spec 9275 1 9276
spec 9274 0 9277
mp 229 9278 907
mp 961 9279 907
mp 9271 9272 9280
intro 9281
dne 9282
intro 9283
intro 9284
gen 9285
mp 9260 907 9286
mp 102 9287 1914
intro 9288
mp 9263 9055 9289
intro 9290
mp 9266 9267 9291
intro 9292
mp 9252 9253 9293
imp 1246 268
imp 229 9295
all 9296
imp 635 89
imp 9297 9298
imp 9299 89
imp 9300 89
imp 229 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
* 5 168
= 216 9307
imp 9308 89
all 9309
imp 9310 89
* 17 283
= 59 9312
imp 9313 89
all 9314
imp 9315 89
imp 1286 9316
imp 229 9317
all 9318
= 113 9307
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 9319 9324
imp 9325 89
imp 9326 89
imp 9311 9327
imp 9328 89
spec 9304 8590 907
= 216 168
imp 9331 89
all 9332
imp 9333 89
spec 236 1 907
spec 235 6 9335
mp 229 9336 907
spec 220 5 907
mp 9334 9337 9338
mp 9311 907 9339
imp 9177 89
= 70 112
imp 9342 89
all 9343
imp 9344 89
= 70 148
imp 9346 89
all 9347
imp 9348 89
imp 9345 9349
spec 249 1 907
spec 248 5 9351
spec 9350 168 9352
imp 363 416
imp 229 9354
spec 9355 1 907
mp 229 9356 907
spec 251 17 1319
spec 209 168 1317
mp 1286 9359 907
mp 9341 9360 907
mp 287 9358 9361
mp 264 9357 9362
mp 268 9353 9363
mp 9316 907 9364
intro 9365
= 64 9307
spec 9314 5 907
= 6757 9312
subst 1353 1 168 907 1355
* 1 283
= 288 9371
spec 66 168 907
spec 9372 5 9373
subst 9369 168 1 9370 9374
mp 9367 9368 9375
intro 9376
mp 9316 907 9377
intro 9378
mp 9341 9366 9379
intro 9380
dne 9381
intro 9382
intro 9383
gen 9384
mp 9319 907 9385
= 8 9307
imp 9387 89
all 9388
imp 9389 89
spec 1984 1 1985
spec 4249 8590 9391
mp 121 9392 907
spec 259 1 907
spec 258 6 9394
mp 9334 9395 9338
mp 9390 9393 9396
mp 9323 9386 9397
intro 9398
mp 9326 9340 9399
intro 9400
mp 9329 9330 9401
intro 9402
intro 9403
mp 121 907 907
intro 9405
intro 9406
mp 273 907 9407
intro 9408
dne 9409
mp 121 9404 9410
intro 9411
mp 271 907 907
intro 9413
intro 9414
mp 273 907 9415
intro 9416
dne 9417
mp 271 9412 9418
intro 9419
mp 274 907 907
intro 9421
intro 9422
mp 276 907 9423
intro 9424
dne 9425
mp 274 9420 9426
intro 9427
mp 276 907 2600
intro 9429
dne 9430
mp 229 9428 9431
intro 9432
mp 277 9433 907
mp 9306 907 9434
intro 9435
gen 9436
mp 279 907 9437
intro 9438
dne 9439
intro 9440
gen 9441
mp 9241 9294 9442
gen 9443
mp 282 9228 9444
intro 9445
+ 4792 1
= 9447 69
imp 9448 89
all 9449
imp 9450 89
= 25 4792
imp 9452 89
all 9453
imp 9454 89
= 113 5646
imp 9456 89
all 9457
imp 9458 89
+ 5646 1
= 9460 5
imp 9461 89
all 9462
imp 9463 89
imp 9464 121
imp 9459 9465
spec 4250 4789 4251
spec 9466 59 9467
= 5 4789
spec 4101 4789 4102
= 1 4792
refl 4789
law 9472
subst 9471 4789 5 4815 9473
mp 9469 9470 9474
mp 9455 9468 9475
= 9460 148
imp 9477 89
all 9478
imp 9479 89
imp 229 9480
imp 6453 9481
= 147 5657
imp 9483 89
all 9484
imp 9485 89
imp 108 9486
imp 4299 9487
all 9488
= 1973 112
imp 9490 89
all 9491
imp 9492 89
* 364 17
+ 9494 1
= 9495 148
imp 9496 89
all 9497
imp 9498 89
imp 108 9499
imp 9493 9500
all 9501
all 9502
spec 157 5 907
spec 9503 5 9504
spec 9489 51 9505
spec 9482 1 9506
mp 2635 9507 2637
mp 229 9508 907
mp 9451 9476 9509
intro 9510
gen 9511
gen 9512
mp 260 9446 9513
intro 9514
+ 1792 1
= 9516 1823
imp 9517 89
all 9518
imp 9519 89
= 5524 18
imp 9521 89
all 9522
imp 9523 89
imp 9524 4247
all 9525
spec 166 5 907
spec 9526 1 9527
spec 164 51 9528
= 169 1823
imp 9530 89
all 9531
imp 9532 89
= 9516 168
imp 9534 89
all 9535
imp 9536 89
+ 1788 1
= 9538 283
imp 9539 89
all 9540
imp 9541 89
= 9538 5
imp 9543 89
all 9544
imp 9545 89
imp 998 9546
imp 9542 9547
+ 4970 1
= 9549 17
imp 9550 89
all 9551
imp 9552 89
= 9549 5
imp 9554 89
all 9555
imp 9556 89
imp 108 9557
imp 9553 9558
all 9559
spec 125 1823 907
spec 9560 6 9561
spec 9548 1694 9562
= 1823 6
imp 7366 9546
spec 110 1823 907
spec 9565 6 9566
subst 9177 6 4957 7379 9179
subst 7366 4957 6 9568 7364
mp 9564 9567 9569
mp 9537 9563 9570
= 7 1823
imp 9572 89
all 9573
imp 9574 89
= 665 168
imp 9576 89
all 9577
imp 9578 89
imp 186 998
imp 9579 9580
spec 2697 193 2698
spec 9581 1694 9582
mp 173 9583 907
= 193 1694
imp 7389 186
spec 110 193 907
spec 9586 1694 9587
subst 7392 1694 216 7391 7403
subst 7389 216 1694 9589 7405
mp 9585 9588 9590
mp 9575 9584 9591
mp 9533 9571 9592
mp 9520 9529 9593
intro 9594
gen 9595
gen 9596
mp 253 9515 9597
intro 9598
= 5303 348
imp 9600 89
all 9601
imp 9602 89
* 112 64
= 9604 69
spec 9601 64 907
* 127 5456
= 9607 1
* 238 5
* 5657 17
= 9610 6757
refl 9609
law 9612
subst 9611 238 17 907 9613
= 1 9610
spec 6163 1 6164
spec 5692 5 9616
subst 9615 9609 9604 9617 9613
subst 9608 9609 69 9614 9618
mp 9605 9606 9619
intro 9620
mp 9603 907 9621
intro 9622
gen 9623
mp 241 907 9624
intro 9625
dne 9626
intro 9627
gen 9628
gen 9629
gen 9630
mp 250 9599 9631
intro 9632
+ 6929 1
= 9634 69
imp 9635 89
all 9636
imp 9637 89
= 216 6929
imp 9639 89
all 9640
imp 9641 89
= 9634 5
imp 9643 89
all 9644
imp 9645 89
imp 9646 229
imp 9642 9647
spec 9275 6929 9276
spec 9648 59 9649
= 51 6929
= 51 1
imp 9652 229
spec 110 51 907
spec 9653 6929 9654
= 1 6929
refl 6929
law 9657
subst 9656 6929 51 6944 9658
mp 9651 9655 9659
mp 9642 9650 9660
= 9634 148
imp 9662 89
all 9663
imp 9664 89
imp 229 9665
imp 493 9666
= 4318 5657
imp 9668 89
all 9669
imp 9670 89
imp 108 9671
imp 359 9672
all 9673
spec 4333 5 4334
spec 9674 51 9675
spec 9667 1 9676
mp 225 9677 907
mp 229 9678 907
mp 9638 9661 9679
intro 9680
intro 9681
gen 9682
gen 9683
mp 237 9633 9684
intro 9685
imp 97 220
spec 175 0 907
spec 9687 1 9688
mp 97 9689 1006
gen 9690
mp 221 9686 9691
intro 9692
spec 2697 1 2698
spec 1000 5 9694
spec 3081 1 3082
mp 108 9696 907
mp 187 9697 907
mp 186 9695 9698
mp 204 9699 907
mp 2683 2684 9700
intro 9701
dne 9702
intro 9703
intro 9704
gen 9705
gen 9706
mp 215 9693 9707
intro 9708
mp 192 8905 907
= 562 112
imp 9711 89
all 9712
imp 9713 89
spec 9712 1 907
+ 561 5
= 9716 1
= 1 133
refl 135
law 9719
subst 9718 135 17 907 9720
subst 1304 17 135 9721 4614
= 9716 128
+ 51 1793
+ 112 193
+ 127 6
= 1 9726
= 9726 1
+ 112 216
+ 127 4957
= 9730 1
+ 51 113
+ 51 2205
= 9733 216
spec 5195 1 5196
refl 9732
law 9736
subst 9734 113 1793 9735 9737
+ 127 216
+ 51 128
= 9739 9740
spec 5207 51 5208
spec 9741 1 9742
subst 9731 9732 9724 9738 9743
= 9726 128
refl 9725
law 9746
subst 9745 193 216 7405 9747
subst 9728 9729 9724 9744 9748
subst 9727 9725 9724 9749 9747
+ 5601 1
+ 4938 5
= 9752 1
+ 4938 1
= 9754 9740
spec 6804 112 6805
spec 9755 1 9756
subst 9753 9732 9724 9738 9757
= 9716 13
refl 665
law 9760
subst 9759 283 5601 5824 9761
subst 9717 9751 9724 9758 9762
subst 9717 9724 9725 9750 9763
subst 9723 193 5 8143 9764
subst 9717 135 17 9722 9765
mp 991 9715 9766
intro 9767
mp 9714 907 9768
intro 9769
gen 9770
mp 196 9710 9771
intro 9772
dne 9773
mp 994 907 9774
intro 9775
= 112 1
= 112 113
= 1 1800
refl 1798
law 9780
subst 9779 1798 17 1804 9781
subst 9778 0 1 8912 9782
subst 9777 25 5 907 9783
mp 37 907 9784
intro 9785
dne 9786
mp 994 907 9787
intro 9788
mp 192 9776 9789
intro 9790
dne 9791
mp 994 907 9792
intro 9793
gen 9794
mp 107 907 9795
intro 9796
dne 9797
intro 9798
intro 9799
gen 9800
gen 9801
mp 211 9709 9802
intro 9803
imp 717 928
all 9805
imp 206 9806
all 9807
imp 97 89
imp 9809 961
all 9810
ind 206
mp 97 907 1006
intro 9813
dne 9814
intro 9815
gen 9816
mp 9811 9812 9817
spec 175 1 907
spec 174 17 9819
imp 9298 363
spec 9821 1 907
= 562 6
imp 9823 89
all 9824
imp 9825 89
imp 635 9826
spec 175 17 907
spec 9827 1 9828
mp 121 9829 907
subst 1970 193 5 8143 9830
mp 994 907 9831
intro 9832
mp 272 9822 9833
mp 264 9820 9834
subst 1246 193 5 8143 9835
mp 1171 907 9836
intro 9837
gen 9838
mp 196 9710 9839
intro 9840
dne 9841
mp 928 907 9842
intro 9843
spec 97 6 907
subst 1286 0 1 8912 9845
mp 928 907 9846
intro 9847
mp 192 9844 9848
intro 9849
dne 9850
intro 9851
gen 9852
intro 9853
gen 9854
mp 9808 9818 9855
mp 207 9804 9856
intro 9857
= 193 0
imp 9859 89
= 6 193
imp 9861 89
all 9862
imp 9863 89
imp 9860 9864
imp 198 9865
all 9866
= 0 0
imp 9868 89
= 0 193
imp 9870 89
all 9871
imp 9872 89
imp 9869 9873
ind 198
refl 0
law 9876
mp 9868 907 9877
intro 9878
dne 9879
intro 9880
mp 9874 9875 9881
= 193 193
spec 9862 1 907
refl 193
law 9885
mp 9883 9884 9886
intro 9887
intro 9888
intro 9889
gen 9890
mp 9867 9882 9891
mp 199 9858 9892
intro 9893
mp 186 9695 907
spec 109 5 980
mp 1353 9896 1280
mp 204 9895 9897
mp 2683 2684 9898
intro 9899
intro 9900
gen 9901
gen 9902
mp 190 9894 9903
intro 9904
nz 1
law 9906
+ 5 193
= 9908 1382
+ 1 6
= 9910 1241
= 6 0
imp 9911 9912
+ 1 168
= 9914 13
= 168 5
imp 9915 9916
all 9917
spec 46 193 907
spec 9918 0 9919
spec 9913 5 9920
+ 17 6
= 9922 1
= 1 1798
refl 1382
law 9925
subst 9924 1382 5 7369 9926
subst 7348 5 1382 9927 907
+ 17 4957
= 9929 1
+ 17 216
= 9931 7357
spec 5048 51 5049
spec 9932 1 9933
subst 9930 6290 7345 7355 9934
= 9922 25
refl 9908
law 9937
subst 9936 193 216 7405 9938
subst 9923 6289 7345 9935 9939
subst 9923 7345 7 7384 9940
subst 9923 7 1382 9928 9941
mp 9909 9921 9942
mp 9859 9907 9943
mp 89 907 9944
intro 9945
gen 9946
mp 179 907 9947
intro 9948
dne 9949
intro 9950
gen 9951
mp 182 9905 9952
intro 9953
spec 9577 1 907
+ 283 5
= 9956 193
= 1 135
refl 25
law 9959
subst 9958 25 5 907 9960
subst 1277 5 25 9961 1279
= 9956 1
+ 51 42
s 25
s 135
= 1 9966
= 9966 1
+ 42 51
+ 5 112
+ 9970 51
= 9971 1
+ 1 1790
spec 6291 17 6293
+ 1 1792
+ 5 1788
= 9976 8
refl 9975
law 9978
subst 9977 1792 1790 1796 9979
+ 9970 1
= 9981 5046
spec 22 17 4739
spec 9982 51 9983
subst 9972 9975 9973 9980 9984
subst 9972 9973 9964 9974 9985
s 42
= 1 9971
+ 42 0
s 9989
+ 9970 0
s 9991
= 9992 193
add0 42
law 9994
refl 9990
law 9996
subst 9993 9989 42 9995 9997
addS 42 0
law 9999
subst 9972 9990 9987 9998 10000
refl 9969
law 10002
subst 9988 9969 9987 10001 10003
= 9966 193
spec 1794 1 1795
refl 9965
law 10007
subst 10005 25 42 10006 10008
subst 9968 9987 9969 10004 10009
subst 9968 9969 9964 9986 10010
subst 9967 9965 9964 10011 10008
+ 5601 5
= 10013 1
+ 51 135
= 10015 216
refl 7357
law 10017
subst 10016 25 42 10006 10018
= 9751 9732
spec 6804 17 6805
spec 10020 1 10021
subst 10014 7357 9964 10019 10022
= 9956 13
refl 169
law 10025
subst 10024 168 1790 1814 10026
subst 9963 7356 9964 10023 10027
subst 9963 9964 9965 10012 10028
subst 9957 25 5 9962 10029
mp 170 9955 10030
intro 10031
mp 9579 907 10032
intro 10033
gen 10034
mp 107 907 10035
intro 10036
dne 10037
intro 10038
gen 10039
gen 10040
mp 176 9954 10041
intro 10042
spec 130 1 907
+ 113 5
= 10045 18
= 5524 113
= 2205 112
imp 10047 10048
= 2033 8
= 2032 5
imp 10050 10051
all 10052
spec 40 113 907
spec 10053 17 10054
spec 10049 5 10055
+ 2205 17
= 10057 1
+ 1 9970
+ 133 5
= 1 10060
= 10060 1
+ 17 127
+ 10063 5
= 10064 1
+ 5 1793
spec 32 112 5064
+ 17 2205
= 10068 25
refl 5046
law 10070
subst 10069 113 1793 9735 10071
+ 10063 1
+ 17 128
= 10073 10074
spec 4696 112 4697
spec 10075 1 10076
subst 10065 5046 10066 10072 10077
subst 10065 10066 10059 10067 10078
= 10060 13
spec 5195 5 5196
refl 159
law 10082
subst 10080 135 9970 10081 10083
subst 10062 9981 10059 10079 10084
subst 10061 159 10059 10085 10083
+ 1793 5
+ 5 127
+ 10088 17
= 10089 1
+ 1 135
+ 5 133
= 10092 8
refl 10091
law 10094
subst 10093 135 9970 10081 10095
+ 10088 1
= 10097 5216
spec 22 112 4739
spec 10098 5 10099
subst 10090 10091 10059 10096 10100
= 10057 42
refl 10045
law 10103
subst 10102 113 1793 9735 10104
subst 10058 10087 10059 10101 10105
subst 10058 10059 159 10086 10106
subst 10058 159 18 907 10107
mp 10046 10056 10108
mp 114 10044 10109
intro 10110
mp 132 907 10111
intro 10112
gen 10113
mp 162 907 10114
intro 10115
dne 10116
intro 10117
gen 10118
gen 10119
gen 10120
mp 167 10043 10121
intro 10122
* 364 112
+ 10124 1
= 10125 146
imp 10126 89
all 10127
imp 10128 89
* 512 127
+ 10130 1
= 10131 10124
imp 10132 89
all 10133
imp 10134 89
+ 5432 5303
+ 10124 10136
= 10137 146
spec 10133 10136 907
+ 5457 64
+ 10130 10140
= 10141 5947
= 1 4577
refl 475
law 10144
subst 10143 475 127 907 10145
subst 3510 127 475 10146 3512
* 4577 5
+ 5457 10148
+ 10130 10149
* 4577 1
= 10150 10151
= 1 2205
refl 113
law 10154
subst 10153 113 17 907 10155
subst 1304 17 113 10156 4614
= 10150 1
+ 5432 5572
+ 4620 10159
+ 64 10160
* 475 113
* 4577 2205
= 1 10163
= 10163 1
+ 5 364
* 10166 1793
+ 17 512
* 10168 10088
= 10169 1
+ 64 5432
+ 4620 5572
+ 10171 10172
+ 5456 5457
* 127 512
+ 4639 10175
+ 10174 10176
= 10177 1
+ 5432 10172
+ 64 10179
+ 5457 10176
+ 5456 10181
= 10182 5475
+ 5457 4666
+ 4639 6789
= 10184 10185
spec 7814 4620 7815
spec 10186 5572 10187
refl 10180
law 10189
subst 10183 10179 10160 10188 10190
+ 10174 1
+ 5456 6789
= 10192 10193
spec 5592 5432 5593
spec 10194 10172 10195
subst 10178 10180 10161 10191 10196
* 5 1793
* 364 1793
+ 10198 10199
* 17 10088
* 512 10088
+ 10201 10202
= 10203 1
+ 10171 10199
+ 10174 10202
= 10206 10192
= 10202 1
+ 4954 10124
+ 5276 10130
= 10210 1
+ 4620 10124
+ 4639 10130
= 10213 4666
spec 5283 112 5284
refl 10212
law 10216
subst 10214 10124 5572 10215 10217
+ 1 10130
= 10210 10219
refl 10209
law 10221
subst 10220 4954 4620 5285 10222
subst 10211 10212 10172 10218 10223
* 512 8
+ 5276 5282
= 10225 10226
* 519 8
* 519 5
+ 10229 7958
= 10228 10230
all 10231
spec 74 364 907
spec 10232 1 10233
spec 10227 112 10234
subst 10208 10209 10172 10224 10235
refl 10205
law 10237
subst 10207 10199 10172 10236 10238
+ 1 10202
= 10203 10240
= 10201 1
+ 59 5432
+ 69 5457
= 10244 7651
refl 10243
law 10246
subst 10245 59 64 6849 10247
spec 4806 1 4807
spec 72 112 10249
subst 10242 10243 10171 10248 10250
refl 10200
law 10252
subst 10241 10198 10171 10251 10253
subst 10204 10205 10173 10239 10254
* 10168 1
+ 70 5282
= 10256 10257
* 135 1
+ 238 59
= 10259 10260
all 10261
spec 80 5 907
spec 10262 364 10263
spec 10258 1793 10264
subst 10170 10200 10173 10255 10265
subst 10170 10173 10161 10197 10266
* 10166 113
* 10168 2205
= 10269 10256
refl 10268
law 10271
subst 10270 113 1793 9735 10272
* 1 2205
= 10163 10274
spec 4900 5 4901
refl 10162
law 10277
subst 10275 475 10166 10276 10278
subst 10165 10268 10167 10273 10279
subst 10165 10167 10161 10267 10280
subst 10164 10162 10161 10281 10278
+ 4620 5432
+ 64 10283
+ 5572 10284
+ 4639 5457
+ 5456 10286
+ 10175 10287
= 10288 1
+ 5572 10283
+ 64 10290
+ 10175 10286
+ 5456 10292
= 10293 5475
= 10292 1
+ 5572 5432
+ 4620 10296
+ 10175 5457
+ 4639 10298
= 10299 4666
+ 10175 1
+ 1 10175
= 10301 10302
spec 15 5572 907
spec 10303 5432 10304
refl 10297
law 10306
subst 10300 10296 10159 10305 10307
+ 10175 4666
+ 4639 10301
= 10309 10310
* 364 519
+ 10312 8
+ 10312 1
+ 5 10314
= 10313 10315
all 10316
spec 34 5572 907
spec 10317 4620 10318
spec 10311 5432 10319
subst 10295 10297 10160 10308 10320
refl 10291
law 10322
subst 10294 10290 10160 10321 10323
+ 10175 5475
+ 5456 10301
= 10325 10326
spec 10317 64 10318
spec 10327 10283 10328
subst 10289 10291 10161 10324 10329
* 475 1
+ 5432 10331
+ 5572 10332
+ 10175 10149
= 10334 10301
= 10149 1
+ 64 4620
+ 5432 10337
+ 5456 4639
+ 5457 10339
= 10340 1
+ 5432 4620
+ 64 10342
+ 5457 4639
+ 5456 10344
= 10345 5475
spec 7652 4620 7653
refl 10343
law 10348
subst 10346 10342 10283 10347 10349
+ 5457 5475
= 10351 10193
spec 7814 64 7815
spec 10352 4620 10353
subst 10341 10343 10284 10350 10354
= 10149 6789
= 10148 1
* 10166 1
* 10168 5
= 10359 1
+ 59 4954
+ 69 5276
= 10362 1
+ 64 4954
+ 5456 5276
= 10365 5475
refl 10364
law 10367
subst 10366 4954 4620 5285 10368
= 10362 5289
refl 10361
law 10371
subst 10370 59 64 6849 10372
subst 10363 10364 10337 10369 10373
spec 10258 1 10264
subst 10360 10361 10337 10374 10375
= 10148 64
refl 10331
law 10378
subst 10377 475 10166 10276 10379
subst 10357 10358 10337 10376 10380
refl 10332
law 10382
subst 10356 10331 10337 10381 10383
subst 10336 10338 10284 10355 10384
refl 10333
law 10386
subst 10335 10332 10284 10385 10387
+ 1 10149
= 10150 10389
+ 10124 10332
refl 10391
law 10392
subst 10390 10124 5572 10215 10393
subst 10158 10333 10285 10388 10394
subst 10158 10285 10161 10330 10395
subst 10158 10161 10162 10282 10396
subst 10152 113 17 10157 10397
subst 10142 475 127 10147 10398
mp 10138 10139 10399
intro 10400
mp 10135 907 10401
intro 10402
gen 10403
mp 116 907 10404
intro 10405
dne 10406
mp 10129 907 10407
intro 10408
gen 10409
mp 131 907 10410
intro 10411
dne 10412
intro 10413
intro 10414
gen 10415
gen 10416
gen 10417
gen 10418
mp 158 10123 10419
intro 10420
+ 364 112
+ 10422 1
= 10423 133
imp 10424 89
all 10425
imp 10426 89
+ 512 127
+ 10428 1
= 10429 10422
imp 10430 89
all 10431
imp 10432 89
+ 10422 8
= 10434 133
spec 10431 8 907
+ 10428 18
= 10437 1793
+ 4577 1
= 10437 10439
= 10437 1
+ 112 364
+ 5 10442
+ 1 10443
+ 475 113
+ 4577 2205
= 1 10446
= 10446 1
+ 10166 1793
+ 10168 10088
= 10450 1
+ 1 10442
+ 5 10452
spec 32 10442 5064
+ 364 1793
+ 5 10455
+ 512 10088
+ 17 10457
= 10458 25
= 10457 1
+ 1 10422
+ 5 10428
= 10462 8
spec 4900 112 4901
refl 10461
law 10465
subst 10463 10422 10442 10464 10466
+ 512 8
+ 5 2115
= 10468 10469
+ 519 8
+ 5 2130
= 10471 10472
all 10473
spec 34 364 907
spec 10474 1 10475
spec 10470 112 10476
subst 10460 10461 10452 10467 10477
refl 10456
law 10479
subst 10459 10455 10452 10478 10480
+ 10168 1
+ 17 2115
= 10482 10483
spec 4696 364 4697
spec 10484 1793 10485
subst 10451 10456 10453 10481 10486
subst 10451 10453 10444 10454 10487
+ 10166 113
+ 10168 2205
= 10490 10482
refl 10489
law 10492
subst 10491 113 1793 9735 10493
+ 1 2205
= 10446 10495
refl 10445
law 10497
subst 10496 475 10166 10276 10498
subst 10448 10489 10449 10494 10499
subst 10448 10449 10444 10488 10500
subst 10447 10445 10444 10501 10498
+ 10442 13
+ 127 512
+ 10504 753
= 10505 1
+ 1 10166
+ 112 10507
+ 5 10168
+ 127 10509
= 10510 1
+ 112 10166
+ 1 10512
+ 127 10168
+ 5 10514
= 10515 8
+ 127 25
= 10517 10074
spec 5207 5 5208
spec 10518 364 10519
refl 10513
law 10521
subst 10516 10512 10443 10520 10522
spec 5217 10166 5218
subst 10511 10513 10444 10523 10524
+ 364 13
+ 112 10526
+ 512 753
+ 127 10528
= 10529 128
= 10528 1
+ 1 475
+ 5 4577
= 10533 8
refl 10532
law 10535
subst 10534 475 10166 10276 10536
spec 10470 5 10476
subst 10531 10532 10507 10537 10538
refl 10527
law 10540
subst 10530 10526 10507 10539 10541
+ 10504 1
+ 127 2115
= 10543 10544
+ 475 1
= 10546 5204
all 10547
spec 23 112 907
spec 10548 364 10549
spec 10545 13 10550
subst 10506 10527 10508 10542 10551
subst 10506 10508 10444 10525 10552
+ 10442 8
+ 10504 18
= 10555 10543
refl 10554
law 10557
subst 10556 8 13 5006 10558
+ 1 18
= 10437 10560
refl 10434
law 10562
subst 10561 10422 10442 10464 10563
subst 10441 10554 10503 10559 10564
subst 10441 10503 10444 10553 10565
subst 10441 10444 10445 10502 10566
subst 10440 113 17 10157 10567
subst 10438 475 127 10147 10568
mp 10435 10436 10569
intro 10570
mp 10433 907 10571
intro 10572
gen 10573
mp 116 907 10574
intro 10575
dne 10576
mp 10427 907 10577
intro 10578
gen 10579
mp 131 907 10580
intro 10581
dne 10582
intro 10583
intro 10584
gen 10585
gen 10586
gen 10587
gen 10588
mp 145 10421 10589
intro 10590
= 5215 17
spec 9491 8 907
+ 364 18
= 10594 1
= 10594 13
= 1 2032
subst 10597 2205 112 907 2212
refl 112
law 10599
subst 6596 112 2205 10598 10600
+ 1 10088
+ 2032 5
= 1 10603
= 10603 1
+ 2411 5
= 10606 1
+ 5 3544
spec 32 127 5064
+ 17 475
= 10610 25
spec 4971 1 4972
refl 5216
law 10613
subst 10611 128 3544 10612 10614
+ 2411 1
+ 17 1973
= 10616 10617
spec 4696 127 4697
spec 10618 1 10619
subst 10607 5216 10608 10615 10620
subst 10607 10608 10602 10609 10621
= 10603 13
spec 4971 5 4972
refl 5524
law 10625
subst 10623 2205 10088 10624 10626
subst 10605 10097 10602 10622 10627
subst 10604 5524 10602 10628 10626
+ 127 13
+ 364 753
= 10631 1
+ 5 2032
= 10633 8
refl 10495
law 10635
subst 10634 2205 10088 10624 10636
all 10470
spec 34 127 907
spec 10638 1 10639
spec 5206 5 10640
subst 10632 10495 10602 10637 10641
= 10594 1973
refl 5215
law 10644
subst 10643 8 13 5006 10645
subst 10595 10630 10602 10642 10646
subst 10595 10602 5524 10629 10647
subst 10596 2205 112 10601 10648
subst 10595 113 17 10157 10649
mp 10592 10593 10650
intro 10651
mp 9493 907 10652
intro 10653
gen 10654
mp 116 907 10655
intro 10656
dne 10657
mp 4247 907 10658
intro 10659
gen 10660
mp 116 907 10661
intro 10662
dne 10663
intro 10664
intro 10665
gen 10666
gen 10667
gen 10668
mp 126 10591 10669
intro 10670
= 1382 1
spec 106 0 907
= 1798 1
subst 10674 5 1 907 7369
mp 10672 10673 10675
intro 10676
intro 10677
gen 10678
gen 10679
mp 111 10671 10680
intro 10681
= 1694 193
spec 100 51 907
= 1 6
subst 10685 193 216 7405 9886
subst 7393 216 193 10686 7391
mp 10683 10684 10687
intro 10688
gen 10689
mp 103 10682 10690
intro 10691
spec 95 1 907
spec 3 1 907
mp 3 10693 10694
intro 10695
gen 10696
mp 98 10692 10697
intro 10698
= 1241 1
spec 90 0 907
mp 10700 10701 1378
intro 10702
gen 10703
mp 93 10699 10704
intro 10705
* 69 193
* 5 193
* 17 10708
= 10707 10709
imp 84 10710
all 10711
* 59 0
* 1 0
* 5 10714
= 10713 10715
ind 84
* 69 0
= 10718 1
* 5 0
* 17 0
= 10721 70
= 1 10720
mul0 1
law 10724
refl 10714
law 10726
subst 10723 10714 0 10725 10727
refl 10720
law 10729
subst 10722 0 10714 10728 10730
= 1 10721
mul0 5
law 10733
subst 10732 10720 0 10734 10730
subst 8906 10720 10715 10731 10735
mul0 59
law 10737
subst 10719 0 10715 10736 10738
mp 10716 10717 10739
* 348 6
= 10741 1
+ 82 69
* 348 5
+ 10744 348
= 10745 1
+ 83 69
+ 8065 348
= 10748 1
+ 59 5
* 17 10750
+ 69 17
* 112 10752
= 10753 238
* 17 6
= 1 10755
mulS 5 1
law 10757
refl 10708
law 10759
subst 10756 10708 10750 10758 10760
refl 10751
law 10762
subst 10754 10750 10708 10761 10763
= 1 10753
+ 69 1
* 112 10766
+ 8065 238
= 10767 10768
spec 5660 59 5661
spec 10769 5 10770
subst 10765 10751 10747 10771 10763
subst 10749 10751 10709 10764 10772
= 10745 7154
refl 10743
law 10775
subst 10774 82 83 907 10776
subst 10746 10747 10709 10773 10777
mulS 69 1
law 10779
subst 10742 10743 10709 10778 10780
intro 10781
gen 10782
mp 10712 10740 10783
gen 10784
gen 10785
mp 87 10706 10786
intro 10787
+ 112 17
* 10789 5
= 10790 1
* 1 18
* 5 10789
= 10793 1
+ 6757 64
+ 5432 5456
= 10796 1
+ 70 64
+ 148 5456
+ 148 1
= 10799 10800
spec 66 1 907
spec 65 5 10802
refl 10798
law 10804
subst 10801 64 59 10803 10805
+ 1 5456
= 10796 10807
spec 65 17 10802
refl 10795
law 10810
subst 10808 6757 70 10809 10811
subst 10797 10798 77 10806 10812
* 5 113
+ 5432 59
= 10814 10815
spec 73 17 4843
spec 10816 5 10817
subst 10794 10795 77 10813 10818
* 10789 1
* 1 10789
= 10820 10821
spec 66 18 907
spec 10822 1 10823
subst 10791 10792 77 10819 10824
gen 10825
gen 10826
gen 10827
mp 81 10788 10828
intro 10829
* 17 9908
* 17 193
+ 69 10832
= 10831 10833
imp 72 10834
all 10835
* 5 1241
+ 59 10720
= 10837 10838
ind 72
* 17 1382
= 10841 1
= 69 1
+ 59 0
+ 69 0
= 10845 10766
refl 10844
law 10847
subst 10846 0 10720 10735 10848
= 1 10845
add0 59
law 10851
subst 10850 10844 59 10852 10848
subst 10843 10844 10838 10849 10853
= 10841 70
refl 10837
law 10856
subst 10855 1241 1 1378 10857
subst 10842 59 10838 10854 10858
mp 10839 10840 10859
* 112 9922
= 10861 1
* 17 9
s 18
* 112 10864
= 10865 1
+ 68 17
* 112 18
+ 10868 112
= 10869 1
+ 71 17
+ 348 148
+ 10872 112
= 10873 1
+ 70 17
+ 69 10875
+ 148 112
+ 348 10877
+ 348 1
= 10878 10879
* 112 6
= 1 10881
mulS 17 1
law 10883
refl 10832
law 10885
subst 10882 10832 10875 10884 10886
refl 10876
law 10888
subst 10880 10875 10832 10887 10889
+ 10872 1
+ 348 10800
= 10891 10892
+ 5427 5
+ 10894 1
+ 5427 8
= 10895 10896
all 10897
spec 23 69 907
spec 10898 70 10899
spec 10893 17 10900
subst 10874 10876 10833 10890 10901
= 10869 1793
refl 10867
law 10904
subst 10903 68 71 907 10905
subst 10870 10871 10833 10902 10906
mulS 17 8
law 10908
subst 10866 10867 10833 10907 10909
= 10861 238
addS 5 1
law 10912
refl 10831
law 10914
subst 10911 9908 9 10913 10915
subst 10862 10863 10833 10910 10916
intro 10917
gen 10918
mp 10836 10860 10919
gen 10920
gen 10921
mp 75 10830 10922
intro 10923
= 10708 8932
imp 65 10925
all 10926
= 10714 48
ind 65
= 10720 1
* 0 5
= 1 10931
spec 49 1 907
refl 48
law 10934
subst 10932 48 0 10933 10935
subst 10930 0 48 10936 10725
mp 10928 10929 10937
= 10755 1
= 10752 1
+ 64 5
* 6 17
= 1 10942
spec 62 1 907
spec 61 5 10944
refl 8932
law 10946
subst 10943 8932 10941 10945 10947
= 10752 42
refl 10750
law 10950
subst 10949 59 64 907 10951
subst 10940 10941 8932 10948 10952
subst 10939 10750 8932 10953 10758
intro 10954
gen 10955
mp 10927 10938 10956
gen 10957
mp 67 10924 10958
intro 10959
* 6 193
+ 10708 193
= 10961 10962
imp 61 10963
all 10964
+ 10714 0
= 9056 10966
ind 61
= 9060 1
+ 10720 0
= 1 10970
add0 10714
law 10972
refl 10966
law 10974
subst 10971 10966 10714 10973 10975
subst 8906 10714 10966 10976 10728
subst 10969 0 10966 10977 9064
mp 10967 10968 10978
* 168 6
= 10980 1
+ 7616 168
= 10982 1
+ 60 6
+ 69 5
+ 10985 168
= 10986 1
+ 60 5
s 10988
+ 10985 17
s 10990
= 10991 1
+ 10750 1
s 10993
+ 10752 5
s 10995
= 10996 1
+ 10750 193
+ 10752 6
= 10999 9910
refl 10998
law 11001
subst 11000 10750 10708 10761 11002
= 1 10999
addS 10750 1
law 11005
subst 11004 10998 10994 11006 11002
subst 10997 10998 10962 11003 11007
= 10991 193
+ 10985 1
+ 10766 5
= 11010 11011
+ 445 1
+ 10879 5
= 11013 11014
all 11015
spec 29 59 907
spec 11016 1 11017
spec 11012 5 11018
refl 10989
law 11020
subst 11009 10988 10993 11019 11021
subst 10992 10994 10962 11008 11022
addS 60 5
law 11024
subst 10987 10989 10962 11023 11025
= 10982 9914
subst 11027 58 60 907 9186
subst 10983 10984 10962 11026 11028
mulS 6 1
law 11030
subst 10981 9184 10962 11029 11031
intro 11032
gen 11033
mp 10965 10979 11034
gen 11035
mp 63 10960 11036
intro 11037
* 51 193
= 11039 193
imp 56 11040
all 11041
* 51 0
= 11043 0
ind 56
mul0 51
law 11046
mp 11044 11045 11047
* 51 6
= 11049 1
+ 55 51
+ 5265 51
= 11052 1
+ 55 0
s 11054
+ 5265 0
s 11056
= 11057 1
s 55
s 5265
= 11060 193
refl 11059
law 11062
subst 11061 55 1 907 11063
= 11057 193
add0 55
law 11066
refl 11055
law 11068
subst 11065 11054 55 11067 11069
subst 11058 11059 193 11064 11070
addS 55 0
law 11072
subst 11053 11055 193 11071 11073
mulS 51 1
law 11075
subst 11050 11051 193 11074 11076
intro 11077
gen 11078
mp 11042 11048 11079
mp 57 11038 11080
intro 11081
= 4789 1
+ 10714 1
+ 10720 5
= 11085 1
= 11085 13
refl 11084
law 11088
subst 11087 10714 0 10725 11089
subst 11086 2 1 10694 11090
mulS 1 0
law 11092
subst 11083 11084 1 11091 11093
gen 11094
mp 54 11082 11095
intro 11096
* 0 193
= 11098 0
imp 49 11099
all 11100
* 0 0
= 11102 0
ind 49
mul0 0
law 11105
mp 11103 11104 11106
* 0 6
= 11108 1
+ 48 0
+ 10931 0
= 11111 1
add0 48
law 11113
subst 11112 48 0 907 11114
mulS 0 1
law 11116
subst 11109 11110 0 11115 11117
intro 11118
gen 11119
mp 11101 11107 11120
mp 50 11097 11121
intro 11122
= 113 25
imp 11124 3541
= 128 8
= 127 5
imp 11126 11127
all 11128
spec 40 17 907
spec 11129 5 11130
spec 11125 1 11131
= 135 1
= 9970 1
spec 14 5 7390
subst 11134 13 8 11135 907
subst 11133 42 8 11136 10006
mp 36 11132 11137
intro 11138
gen 11139
gen 11140
gen 11141
mp 47 11123 11142
intro 11143
+ 17 193
= 11145 9908
imp 11146 37
imp 38 11147
all 11148
= 1382 1241
imp 11150 104
ind 38
subst 10674 1241 1 1378 907
subst 1437 1382 1 11153 9927
intro 11154
mp 11151 11152 11155
= 9965 9
inj 25 8
law 11158
+ 112 6
= 11160 1
subst 11161 9908 9 10913 907
= 1 11160
addS 17 1
law 11164
refl 11145
law 11166
subst 11163 11145 9965 11165 11167
subst 9968 11145 9 11162 11168
mp 11157 11159 11169
mp 36 907 11170
intro 11171
intro 11172
gen 11173
mp 11149 11156 11174
gen 11175
gen 11176
mp 41 11144 11177
intro 11178
+ 112 18
= 11180 1
+ 10789 5
= 11182 1
+ 753 1
+ 17 112
+ 11185 1
= 11186 5502
spec 4696 17 4697
spec 11187 1 11188
= 11182 13
spec 1794 5 1795
refl 19
law 11192
subst 11190 18 753 11191 11193
subst 11183 11184 31 11189 11194
= 1 11182
+ 10789 1
= 11197 5501
spec 5526 5 5527
spec 11198 1 11199
subst 11196 19 20 11200 11193
subst 11181 19 31 11195 11201
gen 11202
gen 11203
gen 11204
mp 35 11179 11205
intro 11206
+ 17 13
+ 135 17
= 1 11209
spec 5526 1 5527
spec 4695 5 11211
refl 26
law 11213
subst 11210 26 11208 11212 11214
= 11180 113
refl 20
law 11217
subst 11216 8 13 5006 11218
subst 11181 11208 26 11215 11219
subst 11183 20 26 11220 11200
gen 11221
gen 11222
gen 11223
mp 30 11207 11224
intro 11225
+ 18 193
+ 17 9908
= 11227 11228
imp 21 11229
all 11230
+ 8 0
+ 5 1241
= 11232 11233
ind 21
+ 18 0
= 11236 1
= 18 25
= 1 1382
refl 1241
law 11240
subst 11239 1241 1 1378 11241
refl 8
law 11243
subst 11238 1 1241 11242 11244
add0 8
law 11246
subst 11237 8 11233 11245 11247
mp 11234 11235 11248
+ 10789 6
= 11250 1
s 19
s 11182
= 11253 1
s 20
s 11180
= 11256 1
+ 17 9
+ 112 10864
= 11259 113
= 1 9922
subst 11261 9908 9 10913 9938
refl 11258
law 11263
subst 11260 9 9908 11262 11264
= 1 11259
addS 17 8
law 11267
subst 11266 11258 11255 11268 11264
subst 11257 11258 11228 11265 11269
= 11253 193
refl 11252
law 11272
subst 11271 19 20 907 11273
subst 11254 11255 11228 11270 11274
addS 18 1
law 11276
subst 11251 11252 11228 11275 11277
intro 11278
gen 11279
mp 11231 11249 11280
gen 11281
gen 11282
mp 24 11226 11283
intro 11284
= 9908 7340
imp 14 11286
all 11287
= 1241 2
ind 14
+ 0 5
= 1 11291
refl 2
law 11293
subst 11292 2 1 10694 11294
subst 10672 1 2 11295 1378
mp 11289 11290 11296
= 10864 1
s 13
= 1 7343
spec 11 1 907
spec 10 5 11301
subst 11300 7340 11299 11302 7407
= 10864 193
refl 9
law 11305
subst 11304 8 13 907 11306
subst 11298 11299 7340 11303 11307
subst 9923 9 7340 11308 10913
intro 11309
gen 11310
mp 11288 11297 11311
gen 11312
mp 16 11285 11313
intro 11314
+ 6 193
s 9908
= 11316 11317
imp 10 11318
all 11319
+ 193 0
= 11321 7394
ind 10
+ 6 0
= 11324 1
subst 9861 1 1241 11242 9886
add0 193
law 11327
subst 11325 193 7394 11326 11328
mp 11322 11323 11329
+ 168 6
= 11331 1
s 7
s 7346
= 11334 1
s 9
s 10864
= 11337 193
refl 11336
law 11339
subst 11338 9 9908 11262 11340
= 11334 193
refl 11333
law 11343
subst 11342 7 9 907 11344
subst 11335 11336 11317 11341 11345
addS 6 1
law 11347
subst 11332 11333 11317 11346 11348
intro 11349
gen 11350
mp 11320 11330 11351
gen 11352
mp 12 11315 11353
intro 11354
+ 0 193
= 11356 193
imp 3 11357
all 11358
+ 0 0
= 11360 0
ind 3
add0 0
law 11363
mp 11361 11362 11364
+ 0 6
= 11366 1
s 2
s 11291
= 11369 193
refl 11368
law 11371
subst 11370 2 1 907 11372
addS 0 1
law 11374
subst 11367 11368 193 11373 11375
intro 11376
gen 11377
mp 11359 11365 11378
mp 4 11355 11379"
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
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False)))))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n6) → False)) → False)) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n6) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False))) → False)) → False)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → ((∃ n7 : Nat, ((n6 + n7) = n5)) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0)))))))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → ((∃ n7 : Nat, ((n6 + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))) → (∃ n8 : Nat, (((Nat.succ n7) + n8) = n6))) ∧ ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n6)) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0)))))))))))))))))))))))) :=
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
