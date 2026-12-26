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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
z
s 11
= 10 12
imp 13 5
all 14
imp 15 5
+ 0 9
+ 17 1
+ 3 12
= 18 19
imp 20 5
all 21
imp 22 5
imp 16 23
imp 8 24
all 25
all 26
all 27
+ 3 1
s 9
= 29 30
imp 31 5
all 32
imp 33 5
s 1
= 9 35
imp 36 5
= 29 9
imp 38 5
all 39
imp 40 5
imp 37 41
imp 34 42
imp 42 34
imp 44 5
imp 43 45
imp 46 5
all 47
all 48
imp 49 5
imp 28 50
imp 51 5"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
= 8 6
bot
imp 37 38
all 39
imp 40 38
all 41
= 5 1
= 25 5
imp 44 38
all 45
imp 46 38
imp 43 47
all 48
all 49
v n3
+ 51 1
= 52 17
imp 53 38
all 54
imp 55 38
= 52 5
imp 57 38
all 58
imp 59 38
imp 47 60
imp 56 61
all 62
all 63
all 64
v n4
+ 66 1
= 67 51
imp 68 38
all 69
imp 70 38
+ 66 17
+ 72 1
+ 51 5
= 73 74
imp 75 38
all 76
imp 77 38
imp 47 78
imp 71 79
all 80
all 81
all 82
all 83
+ 74 1
= 85 18
imp 86 38
all 87
imp 88 38
imp 89 56
all 90
all 91
all 92
= 1 0
imp 94 38
s 1
= 5 96
imp 97 38
all 98
imp 99 38
imp 95 100
all 101
imp 43 38
s 17
+ 104 1
= 105 5
imp 106 38
all 107
imp 108 38
imp 103 109
imp 47 110
all 111
all 112
= 105 6
imp 114 38
all 115
imp 116 38
imp 117 47
all 118
all 119
= 25 6
imp 121 38
all 122
imp 123 38
imp 98 47
imp 124 125
imp 125 124
imp 127 38
imp 126 128
imp 129 38
all 130
all 131
s 0
= 8 133
imp 134 38
all 135
imp 136 38
+ 17 133
= 85 138
imp 139 38
all 140
imp 141 38
imp 137 142
imp 56 143
all 144
all 145
all 146
hyp
v n5
+ 149 1
= 150 66
imp 151 38
all 152
imp 153 38
+ 149 17
+ 155 1
+ 66 5
= 156 157
imp 158 38
all 159
imp 160 38
imp 47 161
imp 154 162
all 163
v n6
+ 165 1
= 166 51
imp 167 38
all 168
imp 169 38
+ 165 17
+ 171 1
= 172 74
imp 173 38
all 174
imp 175 38
imp 47 176
imp 170 177
all 178
all 179
spec 83 17 148
spec 180 5 181
spec 164 1 182
spec 80 133 183
mp 56 184 148
mp 137 185 148
intro 186
intro 187
gen 188
gen 189
gen 190
mp 147 148 191
mp 132 192 148
intro 193
intro 194
s 51
+ 196 1
= 197 6
imp 198 38
all 199
imp 200 38
imp 201 60
spec 119 5 148
spec 202 1 203
= 17 1
imp 205 38
= 197 5
imp 207 38
all 208
imp 209 38
imp 206 210
imp 60 211
spec 112 5 148
spec 212 96 213
mp 124 214 148
mp 98 215 148
mp 117 204 216
intro 217
intro 218
mp 126 148 219
= 67 17
imp 221 38
all 222
imp 223 38
= 67 5
imp 225 38
all 226
imp 227 38
imp 47 228
imp 224 229
all 230
spec 64 5 148
spec 231 1 232
spec 62 96 233
mp 98 148 148
mp 47 234 235
spec 41 1 148
mp 41 236 237
mp 124 148 238
intro 239
imp 205 60
spec 49 5 148
spec 241 96 242
mp 97 243 148
mp 124 148 244
intro 245
mp 98 240 246
intro 247
dne 248
intro 249
mp 127 220 250
intro 251
gen 252
gen 253
mp 132 195 254
intro 255
+ 138 1
+ 5 133
= 257 258
imp 259 38
all 260
imp 261 38
+ 157 1
= 263 18
imp 264 38
all 265
imp 266 38
imp 267 224
all 268
spec 92 5 148
spec 269 1 270
spec 90 133 271
= 105 258
imp 273 38
all 274
imp 275 38
= 257 104
imp 277 38
all 278
imp 279 38
+ 51 133
+ 281 1
= 282 196
imp 283 38
all 284
imp 285 38
= 282 5
imp 287 38
all 288
imp 289 38
imp 210 290
imp 286 291
+ 1 133
+ 66 133
+ 294 1
= 295 17
imp 296 38
all 297
imp 298 38
= 295 5
imp 300 38
all 301
imp 302 38
imp 47 303
imp 299 304
all 305
spec 64 258 148
spec 306 6 307
spec 292 293 308
= 258 6
= 138 1
imp 311 290
spec 49 258 148
spec 312 6 313
+ 133 5
= 1 104
= 104 1
+ 1 17
= 25 318
spec 15 5 148
spec 319 133 320
= 1 138
+ 5 0
s 323
+ 17 0
s 325
= 326 96
add0 5
law 328
refl 324
law 330
subst 327 323 5 329 331
addS 5 0
law 333
subst 311 324 6 332 334
refl 258
law 336
subst 322 258 6 335 337
subst 317 258 315 321 338
refl 6
law 340
subst 316 6 315 339 341
subst 311 315 6 342 321
mp 310 314 343
mp 280 309 344
= 7 258
imp 346 38
all 347
imp 348 38
= 197 104
imp 350 38
all 351
imp 352 38
imp 109 210
imp 353 354
s 66
+ 356 1
= 357 17
imp 358 38
all 359
imp 360 38
= 357 5
imp 362 38
all 363
imp 364 38
imp 47 365
imp 361 366
all 367
spec 64 6 148
spec 368 96 369
spec 355 293 370
mp 117 371 148
= 96 293
= 6 1
imp 374 109
spec 49 96 148
spec 375 293 376
+ 133 1
= 1 258
spec 15 1 148
spec 14 133 380
refl 293
law 382
subst 379 293 378 381 383
= 258 1
+ 1 0
s 386
= 324 96
add0 1
law 389
refl 387
law 391
subst 388 386 1 390 392
addS 1 0
law 394
subst 385 387 96 393 395
subst 379 293 96 396 383
subst 374 293 378 381 397
subst 374 378 293 384 398
mp 373 377 399
mp 349 372 400
mp 276 345 401
mp 262 272 402
intro 403
gen 404
gen 405
mp 120 256 406
intro 407
= 197 17
imp 409 38
all 410
imp 411 38
spec 101 1 148
mp 95 413 148
= 357 51
imp 415 38
all 416
imp 417 38
spec 416 1 148
+ 356 5
= 420 1
= 1 51
= 1 72
refl 74
law 424
subst 423 74 17 148 425
refl 17
law 427
subst 422 17 74 426 428
= 420 67
= 1 17
refl 5
law 432
subst 431 5 96 148 433
+ 1 51
+ 133 435
+ 51 96
+ 66 6
= 1 438
= 438 1
+ 51 378
+ 66 315
= 442 1
+ 133 52
+ 133 157
= 445 378
+ 1 66
= 67 447
spec 15 51 148
spec 448 1 449
refl 444
law 451
subst 446 52 435 450 452
+ 66 378
+ 133 67
= 454 455
+ 149 8
+ 5 150
= 457 458
all 459
spec 29 51 148
spec 460 133 461
spec 456 1 462
subst 443 444 436 453 463
= 438 67
refl 437
law 466
subst 465 96 378 398 467
subst 440 441 436 464 468
subst 439 437 436 469 467
+ 133 51
+ 471 1
+ 133 66
+ 473 5
= 474 1
+ 473 1
= 476 455
+ 315 1
+ 133 8
= 478 479
all 480
spec 23 133 148
spec 481 51 482
spec 477 1 483
subst 475 444 436 453 484
= 420 13
= 356 1
spec 448 133 449
= 1 294
= 294 1
+ 51 0
s 491
+ 66 0
s 493
= 494 96
add0 51
law 496
refl 492
law 498
subst 495 491 51 497 499
addS 51 0
law 501
subst 490 492 196 500 502
refl 281
law 504
subst 489 281 196 503 505
subst 487 281 471 488 506
refl 197
law 508
subst 486 196 471 507 509
subst 421 472 436 485 510
subst 421 436 437 470 511
subst 430 96 5 434 512
subst 421 74 17 429 513
mp 409 419 514
intro 515
mp 418 148 516
intro 517
gen 518
mp 99 414 519
intro 520
dne 521
mp 412 148 522
intro 523
= 51 1
= 51 52
= 1 5
refl 1
law 528
subst 527 1 0 148 529
= 1 491
add0 17
law 532
refl 325
law 534
subst 531 325 17 533 535
subst 526 0 1 530 536
subst 525 25 5 148 537
mp 32 148 538
intro 539
dne 540
mp 412 148 541
intro 542
mp 95 524 543
intro 544
dne 545
mp 412 148 546
intro 547
gen 548
mp 46 148 549
intro 550
dne 551
intro 552
intro 553
gen 554
gen 555
mp 113 408 556
intro 557
= 96 0
imp 559 38
= 6 96
imp 561 38
all 562
imp 563 38
imp 560 564
imp 101 565
all 566
= 0 0
imp 568 38
= 0 96
imp 570 38
all 571
imp 572 38
imp 569 573
ind 101
refl 0
law 576
mp 568 148 577
intro 578
dne 579
intro 580
mp 574 575 581
= 96 96
spec 562 1 148
refl 96
law 585
mp 583 584 586
intro 587
intro 588
intro 589
gen 590
mp 567 582 591
mp 102 558 592
intro 593
spec 69 1 148
+ 52 5
= 596 18
= 263 52
= 157 51
imp 598 599
= 156 8
= 155 5
imp 601 602
all 603
spec 35 52 148
spec 604 17 605
spec 600 5 606
+ 157 17
= 608 1
+ 5 51
+ 1 610
+ 72 5
= 1 612
= 612 1
+ 610 1
+ 17 66
+ 616 5
= 617 1
+ 5 435
+ 51 8
+ 5 52
= 620 621
all 622
spec 29 5 148
spec 623 1 624
spec 27 51 625
+ 17 157
= 627 25
refl 621
law 629
subst 628 52 435 450 630
+ 616 1
+ 17 67
= 632 633
= 85 620
all 635
spec 23 5 148
spec 636 51 637
spec 634 1 638
subst 618 621 619 631 639
subst 618 619 611 626 640
= 612 13
spec 448 5 449
refl 85
law 644
subst 642 74 610 643 645
subst 614 615 611 641 646
subst 613 85 611 647 645
+ 435 5
+ 5 66
+ 650 17
= 651 1
+ 1 74
+ 5 72
= 654 8
refl 653
law 656
subst 655 74 610 643 657
+ 650 1
+ 5 67
= 659 660
spec 23 1 148
spec 22 51 662
spec 661 5 663
subst 652 653 611 658 664
= 608 318
refl 596
law 667
subst 666 52 435 450 668
subst 609 649 611 665 669
subst 609 611 85 648 670
subst 609 85 18 148 671
mp 597 607 672
mp 53 595 673
intro 674
mp 71 148 675
intro 676
gen 677
mp 88 148 678
intro 679
dne 680
intro 681
gen 682
gen 683
gen 684
mp 93 594 685
intro 686
+ 149 51
+ 688 1
= 689 72
imp 690 38
all 691
imp 692 38
+ 165 66
+ 694 1
= 695 688
imp 696 38
all 697
imp 698 38
+ 688 8
= 700 72
spec 697 8 148
+ 694 18
= 703 435
+ 149 5
= 1 149
= 1 171
refl 705
law 708
subst 707 705 66 148 709
refl 66
law 711
subst 706 66 705 710 712
= 703 172
= 1 157
refl 52
law 716
subst 715 52 17 148 717
subst 422 17 52 718 428
= 703 1
+ 51 149
+ 5 721
+ 1 722
+ 705 52
+ 171 157
= 1 725
= 725 1
+ 5 149
+ 728 435
+ 17 165
+ 730 650
= 731 1
+ 1 721
+ 5 733
spec 27 721 625
+ 149 435
+ 5 736
+ 165 650
+ 17 738
= 739 25
= 738 1
+ 1 688
+ 5 694
= 743 8
+ 1 165
= 166 745
spec 15 149 148
spec 746 51 747
refl 742
law 749
subst 744 688 721 748 750
+ 165 8
+ 5 166
= 752 753
v n7
+ 755 8
+ 755 1
+ 5 757
= 756 758
all 759
spec 29 149 148
spec 760 1 761
spec 754 51 762
subst 741 742 733 751 763
refl 737
law 765
subst 740 736 733 764 766
+ 730 1
+ 17 166
= 768 769
spec 636 149 637
spec 770 435 771
subst 732 737 734 767 772
subst 732 734 723 735 773
+ 728 52
+ 730 157
= 776 768
refl 775
law 778
subst 777 52 435 450 779
+ 1 157
= 725 781
spec 746 5 747
refl 724
law 784
subst 782 705 728 783 785
subst 727 775 729 780 786
subst 727 729 723 774 787
subst 726 724 723 788 785
+ 721 13
+ 66 165
+ 5 17
+ 791 792
= 793 1
+ 1 728
+ 51 795
+ 5 730
+ 66 797
= 798 1
+ 51 728
+ 1 800
+ 66 730
+ 5 802
= 803 8
+ 66 25
= 805 633
spec 460 5 461
spec 806 149 807
refl 801
law 809
subst 804 800 722 808 810
+ 66 8
= 812 660
spec 460 1 461
spec 813 728 814
subst 799 801 723 811 815
+ 149 13
+ 51 817
+ 165 792
+ 66 819
= 820 67
= 819 1
+ 1 705
+ 5 171
= 824 8
refl 823
law 826
subst 825 705 728 783 827
spec 754 5 762
subst 822 823 795 828 829
refl 818
law 831
subst 821 817 795 830 832
+ 791 1
+ 66 166
= 834 835
+ 705 1
= 837 457
all 838
spec 23 51 148
spec 839 149 840
spec 836 13 841
subst 794 818 796 833 842
subst 794 796 723 816 843
+ 721 8
+ 791 18
= 846 834
spec 319 1 320
refl 845
law 849
subst 847 8 13 848 850
+ 1 18
= 703 852
refl 700
law 854
subst 853 688 721 748 855
subst 720 845 790 851 856
subst 720 790 723 844 857
subst 720 723 724 789 858
subst 714 52 17 719 859
subst 704 705 66 713 860
mp 701 702 861
intro 862
mp 699 148 863
intro 864
gen 865
mp 55 148 866
intro 867
dne 868
mp 693 148 869
intro 870
gen 871
mp 70 148 872
intro 873
dne 874
intro 875
intro 876
gen 877
gen 878
gen 879
gen 880
mp 84 687 881
intro 882
= 150 51
imp 884 38
all 885
imp 886 38
= 812 17
spec 885 8 148
+ 149 18
= 890 1
= 890 13
= 1 66
= 1 155
refl 157
law 895
subst 894 157 51 148 896
refl 51
law 898
subst 893 51 157 897 899
+ 1 650
+ 155 5
= 1 902
= 902 1
+ 17 149
+ 905 5
= 906 1
+ 5 447
spec 27 66 625
+ 17 705
= 910 25
+ 1 149
= 150 912
spec 15 66 148
spec 913 1 914
refl 660
law 916
subst 911 67 447 915 917
+ 905 1
+ 17 150
= 919 920
spec 636 66 637
spec 921 1 922
subst 907 660 908 918 923
subst 907 908 901 909 924
= 902 13
spec 913 5 914
refl 263
law 928
subst 926 157 650 927 929
subst 904 659 901 925 930
subst 903 263 901 931 929
+ 66 13
+ 149 792
= 934 1
+ 5 155
= 936 8
refl 781
law 938
subst 937 157 650 927 939
all 754
spec 29 66 148
spec 941 1 942
spec 459 5 943
subst 935 781 901 940 944
= 890 150
refl 812
law 947
subst 946 8 13 848 948
subst 891 933 901 945 949
subst 891 901 263 932 950
subst 892 157 51 900 951
subst 891 52 17 719 952
mp 888 889 953
intro 954
mp 887 148 955
intro 956
gen 957
mp 55 148 958
intro 959
dne 960
mp 224 148 961
intro 962
gen 963
mp 55 148 964
intro 965
dne 966
intro 967
intro 968
gen 969
gen 970
gen 971
mp 65 883 972
intro 973
= 323 1
spec 45 0 148
= 325 1
subst 977 5 1 148 329
mp 975 976 978
intro 979
intro 980
gen 981
gen 982
mp 50 974 983
intro 984
= 293 96
spec 39 133 148
= 1 6
subst 988 96 378 398 586
subst 385 378 96 989 381
mp 986 987 990
intro 991
gen 992
mp 42 985 993
intro 994
+ 17 96
+ 5 96
= 996 997
imp 998 32
imp 33 999
all 1000
= 323 386
imp 1002 43
ind 33
subst 977 386 1 390 148
= 1 325
refl 323
law 1007
subst 1006 323 5 329 1008
subst 205 323 1 1005 1009
intro 1010
mp 1003 1004 1011
s 25
= 1013 9
inj 25 8
law 1015
s 74
= 1017 1
+ 51 6
= 1019 1
addS 5 1
law 1021
subst 1020 997 9 1022 148
= 1 1019
addS 17 1
law 1025
refl 996
law 1027
subst 1024 996 1013 1026 1028
subst 1018 996 9 1023 1029
mp 1014 1016 1030
mp 31 148 1031
intro 1032
intro 1033
gen 1034
mp 1001 1012 1035
gen 1036
gen 1037
mp 36 995 1038
intro 1039
+ 51 18
= 1041 1
+ 51 17
+ 1043 5
= 1044 1
+ 792 1
+ 17 51
+ 1047 1
+ 17 52
= 1048 1049
spec 636 17 637
spec 1050 1 1051
= 1044 13
= 52 435
spec 15 17 148
spec 1054 5 1055
refl 19
law 1057
subst 1053 18 792 1056 1058
subst 1045 1046 26 1052 1059
= 1 1044
+ 1043 1
+ 51 25
= 1062 1063
= 263 812
all 1065
spec 23 17 148
spec 1066 5 1067
spec 1064 1 1068
subst 1061 19 20 1069 1058
subst 1042 19 26 1060 1070
gen 1071
gen 1072
gen 1073
mp 30 1040 1074
intro 1075
+ 18 96
+ 17 997
= 1077 1078
imp 21 1079
all 1080
+ 8 0
+ 5 386
= 1082 1083
ind 21
+ 18 0
= 1086 1
= 18 25
= 1 323
refl 386
law 1090
subst 1089 386 1 390 1091
refl 8
law 1093
subst 1088 1 386 1092 1094
add0 8
law 1096
subst 1087 8 1083 1095 1097
mp 1084 1085 1098
+ 1043 6
= 1100 1
s 19
s 1044
= 1103 1
s 20
s 1041
= 1106 1
+ 17 9
s 18
+ 51 1109
= 1110 52
+ 17 6
= 1 1112
refl 997
law 1114
subst 1113 997 9 1022 1115
refl 1108
law 1117
subst 1111 9 997 1116 1118
= 1 1110
addS 17 8
law 1121
subst 1120 1108 1105 1122 1118
subst 1107 1108 1078 1119 1123
= 1103 96
refl 1102
law 1126
subst 1125 19 20 148 1127
subst 1104 1105 1078 1124 1128
addS 18 1
law 1130
subst 1101 1102 1078 1129 1131
intro 1132
gen 1133
mp 1081 1099 1134
gen 1135
gen 1136
mp 24 1076 1137
intro 1138
+ 96 5
= 997 1140
imp 14 1141
all 1142
= 386 2
ind 14
+ 0 5
= 1 1146
spec 3 1 148
refl 2
law 1149
subst 1147 2 1 1148 1150
subst 975 1 2 1151 390
mp 1144 1145 1152
= 1112 1
= 1109 1
s 13
+ 6 17
= 1 1157
spec 11 1 148
spec 10 5 1159
refl 1140
law 1161
subst 1158 1140 1156 1160 1162
= 1109 96
refl 9
law 1165
subst 1164 8 13 148 1166
subst 1155 1156 1140 1163 1167
subst 1154 9 1140 1168 1022
intro 1169
gen 1170
mp 1143 1153 1171
gen 1172
mp 16 1139 1173
intro 1174
+ 6 96
s 997
= 1176 1177
imp 10 1178
all 1179
+ 96 0
= 1181 387
ind 10
+ 6 0
= 1184 1
subst 561 1 386 1092 586
add0 96
law 1187
subst 1185 96 387 1186 1188
mp 1182 1183 1189
+ 104 6
= 1191 1
s 7
+ 104 5
s 1194
= 1195 1
s 9
s 1109
= 1198 96
refl 1197
law 1200
subst 1199 9 997 1116 1201
= 1195 96
refl 1193
law 1204
subst 1203 7 9 148 1205
subst 1196 1197 1177 1202 1206
addS 6 1
law 1208
subst 1192 1193 1177 1207 1209
intro 1210
gen 1211
mp 1180 1190 1212
gen 1213
mp 12 1175 1214
intro 1215
+ 0 96
= 1217 96
imp 3 1218
all 1219
+ 0 0
= 1221 0
ind 3
add0 0
law 1224
mp 1222 1223 1225
+ 0 6
= 1227 1
s 2
s 1146
= 1230 96
refl 1229
law 1232
subst 1231 2 1 148 1233
addS 0 1
law 1235
subst 1228 1229 96 1234 1236
intro 1237
gen 1238
mp 1220 1226 1239
mp 4 1216 1240"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = (Nat.succ 0)) → False)) → False) → ((∀ n3 : Nat, ((((n0 + n2) + n3) = (n1 + (Nat.succ 0))) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False) → (((n0 = (Nat.succ n1)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → (((((n0 = (Nat.succ n1)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → ((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False)) → False)) → False))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → ((∃ n3 : Nat, ((n2 + n3) = (Nat.succ 0))) → (∃ n3 : Nat, (((n0 + n2) + n3) = (n1 + (Nat.succ 0))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1))) → (((n0 = (Nat.succ n1)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))) ∧ ((((n0 = (Nat.succ n1)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))) → (∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1)))))))) :=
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
