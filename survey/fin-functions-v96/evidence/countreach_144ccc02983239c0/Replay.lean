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
= 25 0
imp 160 10
all 161
imp 162 10
* 24 26
s 164
= 32 165
imp 166 10
all 167
imp 168 10
* 2 165
+ 170 6
= 33 171
imp 172 10
all 173
imp 174 10
imp 175 10
imp 169 176
imp 177 10
+ 6 2
= 179 143
imp 180 10
all 181
imp 182 10
imp 178 183
imp 163 184
all 185
all 186
+ 14 2
= 188 0
imp 189 10
all 190
imp 191 10
* 24 4
s 193
= 32 194
imp 195 10
all 196
imp 197 10
* 2 194
+ 199 6
= 101 200
imp 201 10
all 202
imp 203 10
imp 204 10
imp 198 205
imp 206 10
= 179 14
imp 208 10
all 209
imp 210 10
imp 207 211
imp 192 212
all 213
all 214
imp 187 215
imp 159 216
imp 141 217
all 218
all 219
all 220
all 221
all 222
= 32 14
imp 224 10
all 225
imp 226 10
s 143
+ 228 2
* 31 101
s 230
= 229 231
imp 232 10
all 233
imp 234 10
* 2 231
+ 236 143
= 26 237
imp 238 10
all 239
imp 240 10
imp 241 10
imp 235 242
imp 243 10
imp 244 10
= 144 231
imp 246 10
all 247
imp 248 10
+ 236 142
= 26 250
imp 251 10
all 252
imp 253 10
imp 254 10
imp 249 255
imp 256 10
imp 245 257
imp 227 258
all 259
= 2 6
= 32 0
imp 262 10
all 263
imp 264 10
* 31 33
s 266
= 229 267
imp 268 10
all 269
imp 270 10
* 2 267
+ 272 143
= 40 273
imp 274 10
all 275
imp 276 10
imp 277 10
imp 271 278
imp 279 10
imp 265 280
all 281
imp 261 282
imp 282 261
imp 284 10
imp 283 285
imp 286 10
= 2 142
= 144 267
imp 289 10
all 290
imp 291 10
+ 272 142
= 40 293
imp 294 10
all 295
imp 296 10
imp 297 10
imp 292 298
imp 299 10
imp 265 300
all 301
imp 288 302
imp 302 288
imp 304 10
imp 303 305
imp 306 10
imp 307 10
imp 287 308
imp 309 10
imp 207 310
imp 192 311
all 312
all 313
imp 260 314
imp 187 315
imp 159 316
imp 141 317
all 318
all 319
all 320
all 321
all 322
v n11
* 1 324
s 325
= 25 326
imp 327 10
all 328
imp 329 10
v n12
* 2 326
+ 332 14
= 331 333
imp 334 10
all 335
imp 336 10
imp 337 10
imp 330 338
imp 339 10
v n9
* 1 341
s 342
= 32 343
imp 344 10
all 345
imp 346 10
v n10
* 2 343
+ 349 6
= 348 350
imp 351 10
all 352
imp 353 10
imp 354 10
imp 347 355
imp 356 10
* 120 341
s 358
= 119 359
imp 360 10
all 361
imp 362 10
* 2 359
+ 364 117
= 348 365
imp 366 10
all 367
imp 368 10
imp 369 10
imp 363 370
imp 371 10
imp 357 372
imp 340 373
imp 85 374
all 375
all 376
all 377
* 143 26
s 379
= 144 380
imp 381 10
all 382
imp 383 10
* 2 380
+ 385 142
= 33 386
imp 387 10
all 388
imp 389 10
imp 390 10
imp 384 391
imp 392 10
= 32 87
imp 394 10
all 395
imp 396 10
+ 92 6
= 40 398
imp 399 10
all 400
imp 401 10
imp 402 10
imp 397 403
imp 404 10
imp 405 180
imp 340 406
imp 85 407
all 408
all 409
all 410
+ 0 2
= 412 4
imp 413 10
all 414
imp 415 10
= 25 343
imp 417 10
all 418
imp 419 10
+ 349 14
= 348 421
imp 422 10
all 423
imp 424 10
imp 425 10
imp 420 426
imp 427 10
imp 116 208
imp 428 429
imp 416 430
all 431
all 432
all 433
imp 411 434
imp 159 435
imp 393 436
imp 141 437
imp 378 438
all 439
all 440
all 441
all 442
all 443
all 444
all 445
all 446
all 447
imp 448 10
imp 323 449
imp 450 10
imp 451 10
imp 223 452
imp 453 10
imp 454 10
imp 81 455
imp 456 10
= 25 103
imp 458 10
all 459
imp 460 10
+ 108 14
= 26 462
imp 463 10
all 464
imp 465 10
imp 466 10
imp 461 467
imp 468 10
= 179 4
imp 470 10
all 471
imp 472 10
* 31 26
s 474
= 25 475
imp 476 10
all 477
imp 478 10
* 2 475
+ 480 14
= 33 481
imp 482 10
all 483
imp 484 10
imp 485 10
imp 479 486
imp 487 10
imp 488 10
imp 473 489
imp 490 10
imp 491 10
all 492
imp 493 10
imp 211 494
imp 469 495
imp 416 496
all 497
all 498
all 499
imp 187 500
imp 159 501
imp 141 502
all 503
all 504
all 505
all 506
all 507
imp 508 10
imp 457 509
imp 510 10"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
= 341 6
imp 342 89
all 343
imp 344 89
all 345
= 264 17
imp 347 89
all 348
imp 349 89
imp 350 89
imp 263 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
all 357
imp 301 292
all 359
all 360
all 361
all 362
imp 292 89
all 364
imp 365 89
all 366
all 367
all 368
= 341 17
imp 370 89
all 371
imp 372 89
= 341 5
imp 374 89
all 375
imp 376 89
= 341 69
imp 378 89
all 379
imp 380 89
imp 377 381
imp 373 382
all 383
all 384
* 112 1
= 386 17
imp 387 89
all 388
imp 389 89
= 386 69
imp 391 89
all 392
imp 393 89
imp 390 394
all 395
all 396
all 397
imp 173 108
all 399
all 400
= 25 69
imp 402 89
all 403
imp 404 89
imp 377 405
all 406
all 407
= 8 112
imp 409 89
all 410
imp 411 89
= 59 17
imp 413 89
all 414
imp 415 89
imp 412 416
imp 377 417
all 418
imp 121 89
imp 419 420
imp 421 89
imp 422 89
imp 377 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
imp 377 197
all 431
* 5 5
* 5 433
s 434
= 58 435
imp 436 89
all 437
imp 438 89
imp 377 439
all 440
* 112 17
* 442 59
* 148 70
= 443 444
all 445
all 446
all 447
all 448
= 341 127
imp 450 89
all 451
imp 452 89
= 8 127
imp 454 89
all 455
imp 456 89
= 59 225
imp 458 89
all 459
imp 460 89
imp 457 461
imp 377 462
all 463
= 25 112
imp 465 89
all 466
imp 467 89
* 168 225
s 469
* 470 5
* 246 225
s 472
* 473 1
s 474
= 471 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
imp 219 482
imp 468 483
imp 464 484
imp 453 485
all 486
all 487
all 488
all 489
s 70
* 5 491
+ 492 1
* 17 493
s 494
s 69
* 496 491
= 495 497
all 498
all 499
all 500
= 59 112
imp 502 89
all 503
imp 504 89
imp 204 505
imp 377 506
all 507
= 7 112
imp 509 89
all 510
imp 511 89
* 6 127
s 513
* 514 1
* 308 17
s 516
= 515 517
imp 518 89
all 519
imp 520 89
imp 512 521
all 522
imp 523 89
all 524
imp 525 89
imp 508 526
imp 373 527
all 528
all 529
s 251
+ 442 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 246
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
* 308 1
= 544 5
imp 545 89
all 546
imp 547 89
+ 225 5
= 549 314
imp 550 89
all 551
imp 552 89
imp 553 89
imp 312 554
imp 555 89
imp 548 556
imp 321 557
all 558
all 559
all 560
all 561
all 562
= 341 112
imp 564 89
all 565
imp 566 89
= 59 127
imp 568 89
all 569
imp 570 89
imp 412 571
imp 377 572
all 573
= 5 314
imp 575 89
all 576
imp 577 89
imp 578 89
imp 312 579
imp 580 89
= 169 225
imp 582 89
all 583
imp 584 89
v n6
* 168 586
s 587
= 7 588
imp 589 89
all 590
imp 591 89
v n7
* 1 588
+ 594 5
= 593 595
imp 596 89
all 597
imp 598 89
imp 599 89
imp 592 600
imp 601 89
= 112 595
imp 603 89
all 604
imp 605 89
imp 606 89
imp 592 607
imp 608 89
imp 602 609
imp 585 610
all 611
all 612
imp 613 89
imp 581 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 412 619
imp 574 620
imp 567 621
all 622
all 623
all 624
all 625
imp 292 457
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
imp 602 650
imp 585 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 419 658
imp 377 659
all 660
all 661
all 662
all 663
+ 246 1
s 231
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
= 169 586
imp 680 89
all 681
imp 682 89
* 168 593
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
imp 699 292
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
= 665 690
imp 717 89
all 718
imp 719 89
v n11
* 246 721
s 722
= 169 723
imp 724 89
all 725
imp 726 89
v n12
* 1 723
+ 729 17
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
v n9
* 246 738
s 739
= 7 740
imp 741 89
all 742
imp 743 89
v n10
* 1 740
+ 746 5
= 745 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 744 752
imp 753 89
+ 5 17
s 755
+ 756 1
s 246
* 758 738
s 759
= 757 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 755
= 745 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
imp 754 773
imp 737 774
imp 720 775
all 776
all 777
all 778
= 224 225
imp 780 89
all 781
imp 782 89
* 223 690
s 784
= 665 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 112
= 738 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
* 223 586
s 799
= 169 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 17
= 593 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
s 223
* 814 586
s 815
= 7 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 5
= 593 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
= 1 755
imp 829 830
imp 813 831
imp 798 832
imp 783 833
imp 779 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
= 665 127
imp 845 89
all 846
imp 847 89
* 246 593
s 849
= 169 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 17
= 690 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
= 7 473
imp 864 89
all 865
imp 866 89
* 1 473
+ 868 5
= 586 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 758 225
s 877
= 757 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 755
= 586 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
imp 876 891
imp 863 892
imp 848 893
all 894
all 895
all 896
* 51 17
s 898
= 341 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 0
= 112 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
= 169 112
imp 913 89
all 914
imp 915 89
= 8 51
imp 917 89
all 918
imp 919 89
imp 602 920
imp 916 921
all 922
all 923
= 225 643
imp 925 89
all 926
imp 927 89
imp 928 89
imp 641 929
imp 930 89
imp 931 204
imp 468 932
all 933
all 934
imp 924 935
imp 912 936
imp 897 937
all 938
all 939
all 940
all 941
all 942
= 113 127
imp 944 89
all 945
imp 946 89
= 169 473
imp 948 89
all 949
imp 950 89
+ 868 17
= 586 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 951 957
imp 958 89
* 6 586
s 960
= 169 961
imp 962 89
all 963
imp 964 89
* 1 961
+ 966 17
= 593 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 965 972
imp 973 89
imp 974 89
imp 457 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 204 980
imp 959 981
imp 947 982
all 983
all 984
all 985
imp 924 986
imp 912 987
imp 897 988
all 989
all 990
all 991
all 992
all 993
s 51
+ 995 1
* 6 225
s 997
= 996 998
imp 999 89
all 1000
imp 1001 89
* 1 998
+ 1003 51
= 586 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1002 1009
imp 1010 89
imp 1011 89
= 341 998
imp 1013 89
all 1014
imp 1015 89
+ 1003 0
= 586 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1016 1022
imp 1023 89
imp 1012 1024
imp 219 1025
all 1026
= 1 5
* 6 593
s 1029
= 996 1030
imp 1031 89
all 1032
imp 1033 89
* 1 1030
+ 1035 51
= 690 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1034 1041
imp 1042 89
imp 512 1043
all 1044
imp 1028 1045
imp 1045 1028
imp 1047 89
imp 1046 1048
imp 1049 89
= 341 1030
imp 1051 89
all 1052
imp 1053 89
+ 1035 0
= 690 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1054 1060
imp 1061 89
imp 512 1062
all 1063
imp 191 1064
imp 1064 191
imp 1066 89
imp 1065 1067
imp 1068 89
imp 1069 89
imp 1050 1070
imp 1071 89
imp 931 1072
imp 468 1073
all 1074
all 1075
imp 1027 1076
imp 924 1077
imp 912 1078
imp 897 1079
all 1080
all 1081
all 1082
all 1083
all 1084
imp 848 775
all 1086
all 1087
all 1088
* 51 586
s 1090
= 341 1091
imp 1092 89
all 1093
imp 1094 89
* 1 1091
+ 1096 0
= 593 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1095 1102
imp 1103 89
= 7 850
imp 1105 89
all 1106
imp 1107 89
+ 855 5
= 690 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1108 1114
imp 1115 89
imp 1116 917
imp 737 1117
imp 848 1118
all 1119
all 1120
all 1121
= 169 740
imp 1123 89
all 1124
imp 1125 89
+ 746 17
= 745 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1126 1132
imp 1133 89
imp 876 201
imp 1134 1135
imp 947 1136
all 1137
all 1138
all 1139
imp 1122 1140
imp 912 1141
imp 1104 1142
imp 897 1143
imp 1089 1144
all 1145
all 1146
all 1147
all 1148
all 1149
all 1150
all 1151
all 1152
all 1153
imp 1154 89
imp 1085 1155
imp 1156 89
imp 1157 89
imp 943 1158
imp 1159 89
imp 1160 89
imp 716 1161
imp 1162 89
hyp
mp 716 1164 1164
s 168
* 1166 127
s 1167
= 7 1168
imp 1169 89
all 1170
imp 1171 89
* 1 1168
+ 1173 5
= 225 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1172 1179
imp 1180 89
= 8 168
imp 1182 89
all 1183
imp 1184 89
imp 1181 1185
imp 916 1186
all 1187
imp 934 1188
all 1189
= 2 17
imp 1191 89
all 1192
imp 1193 89
* 51 112
s 1195
= 7 1196
imp 1197 89
all 1198
imp 1199 89
* 1 1196
+ 1201 5
= 127 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1200 1207
imp 1208 89
= 8 0
imp 1210 89
all 1211
imp 1212 89
imp 1209 1213
imp 1194 1214
all 1215
ind 934
spec 110 1 1164
spec 109 0 1218
= 341 1196
imp 1220 89
all 1221
imp 1222 89
+ 1201 0
= 127 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
* 51 127
s 1232
= 169 1233
imp 1234 89
all 1235
imp 1236 89
* 1 1233
+ 1238 17
= 225 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1237 1244
imp 1245 89
= 7 1233
imp 1247 89
all 1248
imp 1249 89
+ 1238 5
= 225 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1250 1256
imp 1257 89
imp 1258 104
imp 1246 1259
* 51 225
s 1261
= 169 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 17
= 586 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
= 7 1262
imp 1276 89
all 1277
imp 1278 89
+ 1267 5
= 586 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1279 1285
imp 1286 89
imp 1287 104
imp 1275 1288
all 1289
* 246 586
s 1291
= 169 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 17
= 593 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
= 7 1292
imp 1306 89
all 1307
imp 1308 89
+ 1297 5
= 593 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 1317 104
imp 1305 1318
all 1319
all 1320
= 690 314
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 312 1326
imp 1327 89
= 690 326
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 325 1333
imp 1334 89
imp 1335 104
imp 1328 1336
all 1337
all 1338
all 1339
spec 339 112 1164
spec 1340 17 1341
spec 1321 0 1342
spec 1290 1 1343
spec 1260 0 1344
mp 1209 1345 1164
mp 1231 1346 1164
mp 191 1219 1347
intro 1348
intro 1349
gen 1350
mp 1216 1217 1351
imp 1116 89
all 1353
* 168 690
s 1355
= 7 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 5
= 738 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
= 745 285
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 283 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
all 1382
spec 368 586 1164
spec 1383 225 1384
spec 1372 5 1385
= 25 246
imp 1387 89
all 1388
imp 1389 89
= 7 800
imp 1391 89
all 1392
imp 1393 89
+ 805 5
= 593 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1394 1400
imp 1401 89
imp 1402 89
all 1403
imp 699 89
all 1405
imp 1406 89
= 738 285
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 283 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
all 1417
spec 368 225 1164
spec 1418 127 1419
spec 1407 17 1420
= 113 223
imp 1422 89
all 1423
imp 1424 89
= 17 13
= 8 226
imp 1427 89
all 1428
imp 1429 89
= 1 112
refl 17
law 1432
subst 1431 17 13 1164 1433
+ 17 112
+ 1435 1
= 1436 5
imp 1437 89
all 1438
imp 1439 89
+ 112 51
+ 127 51
= 1442 1
+ 51 112
= 1 223
= 223 1
+ 1 127
= 128 1447
spec 15 112 1164
spec 1448 51 1449
= 1 1442
+ 112 0
s 1452
+ 127 0
s 1454
= 1455 193
add0 112
law 1457
refl 1453
law 1459
subst 1456 1452 112 1458 1460
addS 112 0
law 1462
subst 1443 1453 246 1461 1463
refl 1441
law 1465
subst 1451 1441 246 1464 1466
subst 1446 1441 1444 1450 1467
refl 246
law 1469
subst 1445 246 1444 1468 1470
subst 1443 1444 246 1471 1450
= 25 51
imp 1473 89
all 1474
imp 1475 89
= 25 225
imp 1477 89
all 1478
imp 1479 89
= 1436 549
imp 1481 89
all 1482
imp 1483 89
imp 121 1484
imp 1480 1485
= 113 586
imp 1487 89
all 1488
imp 1489 89
+ 112 17
+ 1491 1
+ 586 5
= 1492 1493
imp 1494 89
all 1495
imp 1496 89
imp 108 1497
imp 1490 1498
all 1499
spec 144 1 1164
spec 143 112 1501
spec 1500 5 1502
spec 1486 51 1503
= 128 225
imp 1505 89
all 1506
imp 1507 89
+ 225 1
= 1509 586
imp 1510 89
all 1511
imp 1512 89
* 226 593
s 1514
= 7 1515
imp 1516 89
all 1517
imp 1518 89
* 1 1515
+ 1520 5
= 690 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1519 1526
imp 1527 89
= 8 225
imp 1529 89
all 1530
imp 1531 89
imp 1528 1532
imp 1513 1533
spec 1534 1 1164
= 128 223
imp 1536 89
all 1537
imp 1538 89
= 1509 226
imp 1540 89
all 1541
imp 1542 89
+ 226 1
= 1544 5
imp 1545 89
all 1546
imp 1547 89
= 1509 5
imp 1549 89
all 1550
imp 1551 89
imp 1548 1552
imp 1543 1553
+ 586 1
= 1555 17
imp 1556 89
all 1557
imp 1558 89
= 1555 5
imp 1560 89
all 1561
imp 1562 89
imp 108 1563
imp 1559 1564
all 1565
spec 125 112 1164
spec 1566 246 1567
spec 1554 127 1568
spec 102 112 1164
mp 1539 1569 1570
mp 783 1571 1164
mp 1508 1535 1572
mp 1402 1573 1164
mp 457 1504 1574
= 169 785
imp 1576 89
all 1577
imp 1578 89
+ 790 17
= 738 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1579 1585
imp 1586 89
= 1544 586
imp 1588 89
all 1589
imp 1590 89
* 226 738
s 1592
= 7 1593
imp 1594 89
all 1595
imp 1596 89
* 1 1593
+ 1598 5
= 745 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1597 1604
imp 1605 89
imp 1606 920
imp 1591 1607
= 169 593
imp 1609 89
all 1610
imp 1611 89
* 168 745
s 1613
= 7 1614
imp 1615 89
all 1616
imp 1617 89
* 1 1614
+ 1619 5
= 721 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1618 1625
imp 1626 89
imp 1627 920
imp 1612 1628
all 1629
spec 1630 112 1164
spec 1608 5 1631
mp 783 1632 1164
mp 1587 1633 1164
mp 1476 1575 1634
subst 1440 1441 246 1472 1635
subst 1430 13 17 1434 1636
intro 1637
= 665 816
imp 1639 89
all 1640
imp 1641 89
+ 821 112
= 593 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1642 1648
imp 1649 89
= 665 738
imp 1651 89
all 1652
imp 1653 89
* 246 728
s 1655
= 169 1656
imp 1657 89
all 1658
imp 1659 89
v n13
* 1 1656
+ 1662 17
= 1661 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1660 1668
imp 1669 89
* 246 745
s 1671
= 7 1672
imp 1673 89
all 1674
imp 1675 89
* 1 1672
+ 1677 5
= 721 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1676 1683
imp 1684 89
* 758 745
s 1686
= 757 1687
imp 1688 89
all 1689
imp 1690 89
* 1 1687
+ 1692 755
= 721 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1691 1698
imp 1699 89
imp 1685 1700
imp 1670 1701
imp 1654 1702
all 1703
all 1704
all 1705
= 665 1593
imp 1707 89
all 1708
imp 1709 89
+ 1598 112
= 745 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1710 1716
imp 1717 89
= 169 1515
imp 1719 89
all 1720
imp 1721 89
+ 1520 17
= 690 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1722 1728
imp 1729 89
s 226
* 1731 593
s 1732
= 7 1733
imp 1734 89
all 1735
imp 1736 89
* 1 1733
+ 1738 5
= 690 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
imp 1746 830
imp 1730 1747
imp 1718 1748
imp 1591 1749
imp 1706 1750
= 665 745
imp 1752 89
all 1753
imp 1754 89
* 246 1661
s 1756
= 169 1757
imp 1758 89
all 1759
imp 1760 89
v n14
* 1 1757
+ 1763 17
= 1762 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1761 1769
imp 1770 89
= 7 723
imp 1772 89
all 1773
imp 1774 89
+ 729 5
= 728 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1775 1781
imp 1782 89
* 758 721
s 1784
= 757 1785
imp 1786 89
all 1787
imp 1788 89
* 1 1785
+ 1790 755
= 728 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1789 1796
imp 1797 89
imp 1783 1798
imp 1771 1799
imp 1755 1800
all 1801
all 1802
all 1803
s 586
+ 1805 1
= 1806 593
imp 1807 89
all 1808
imp 1809 89
* 1805 745
s 1811
= 224 1812
imp 1813 89
all 1814
imp 1815 89
* 1 1812
+ 1817 127
= 721 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1816 1823
imp 1824 89
* 1805 690
s 1826
= 169 1827
imp 1828 89
all 1829
imp 1830 89
* 1 1827
+ 1832 17
= 738 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1831 1838
imp 1839 89
s 1805
* 1841 690
s 1842
= 7 1843
imp 1844 89
all 1845
imp 1846 89
* 1 1843
+ 1848 5
= 738 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1847 1854
imp 1855 89
+ 5 112
= 1 1857
imp 1856 1858
imp 1840 1859
imp 1825 1860
imp 1810 1861
imp 1804 1862
all 1863
= 665 721
imp 1865 89
all 1866
imp 1867 89
* 246 1762
s 1869
= 169 1870
imp 1871 89
all 1872
imp 1873 89
v n15
* 1 1870
+ 1876 17
= 1875 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1874 1882
imp 1883 89
= 7 1656
imp 1885 89
all 1886
imp 1887 89
+ 1662 5
= 1661 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1888 1894
imp 1895 89
* 758 728
s 1897
= 757 1898
imp 1899 89
all 1900
imp 1901 89
* 1 1898
+ 1903 755
= 1661 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1902 1909
imp 1910 89
imp 1896 1911
imp 1884 1912
imp 1868 1913
all 1914
all 1915
all 1916
s 593
+ 1918 1
= 1919 690
imp 1920 89
all 1921
imp 1922 89
* 1918 721
s 1924
= 665 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 112
= 728 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
* 1918 738
s 1939
= 169 1940
imp 1941 89
all 1942
imp 1943 89
* 1 1940
+ 1945 17
= 745 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
s 1918
* 1954 738
s 1955
= 7 1956
imp 1957 89
all 1958
imp 1959 89
* 1 1956
+ 1961 5
= 745 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1960 1967
imp 1968 89
imp 1969 830
imp 1953 1970
imp 1938 1971
imp 1923 1972
imp 1917 1973
all 1974
all 1975
= 665 728
imp 1977 89
all 1978
imp 1979 89
* 246 1875
s 1981
= 169 1982
imp 1983 89
all 1984
imp 1985 89
v n16
* 1 1982
+ 1988 17
= 1987 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1986 1994
imp 1995 89
= 7 1757
imp 1997 89
all 1998
imp 1999 89
+ 1763 5
= 1762 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 2000 2006
imp 2007 89
* 758 1661
s 2009
= 757 2010
imp 2011 89
all 2012
imp 2013 89
* 1 2010
+ 2015 755
= 1762 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2014 2021
imp 2022 89
imp 2008 2023
imp 1996 2024
imp 1980 2025
all 2026
all 2027
all 2028
= 224 738
imp 2030 89
all 2031
imp 2032 89
* 223 728
s 2034
= 665 2035
imp 2036 89
all 2037
imp 2038 89
* 1 2035
+ 2040 112
= 1661 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2039 2046
imp 2047 89
* 223 745
s 2049
= 169 2050
imp 2051 89
all 2052
imp 2053 89
* 1 2050
+ 2055 17
= 721 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2054 2061
imp 2062 89
* 814 745
s 2064
= 7 2065
imp 2066 89
all 2067
imp 2068 89
* 1 2065
+ 2070 5
= 721 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 2069 2076
imp 2077 89
imp 2078 830
imp 2063 2079
imp 2048 2080
imp 2033 2081
imp 2029 2082
all 2083
all 2084
all 2085
* 246 1987
s 2087
= 169 2088
imp 2089 89
all 2090
imp 2091 89
v n17
* 1 2088
+ 2094 17
= 2093 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2092 2100
imp 2101 89
= 7 1870
imp 2103 89
all 2104
imp 2105 89
+ 1876 5
= 1875 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2106 2112
imp 2113 89
* 758 1762
s 2115
= 757 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 755
= 1875 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
imp 2114 2129
imp 2102 2130
imp 720 2131
all 2132
all 2133
all 2134
* 223 1661
s 2136
= 665 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 112
= 1762 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
* 223 721
s 2151
= 169 2152
imp 2153 89
all 2154
imp 2155 89
* 1 2152
+ 2157 17
= 728 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2156 2163
imp 2164 89
* 814 721
s 2166
= 7 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 5
= 728 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
imp 2180 830
imp 2165 2181
imp 2150 2182
imp 783 2183
imp 2135 2184
all 2185
all 2186
all 2187
all 2188
* 246 2093
s 2190
= 169 2191
imp 2192 89
all 2193
imp 2194 89
v n18
* 1 2191
+ 2197 17
= 2196 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2195 2203
imp 2204 89
= 1987 747
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 744 2210
imp 2211 89
= 1987 766
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 764 2217
imp 2218 89
imp 2212 2219
imp 2205 2220
imp 720 2221
all 2222
all 2223
all 2224
* 223 1762
s 2226
= 665 2227
imp 2228 89
all 2229
imp 2230 89
* 1 2227
+ 2232 112
= 1875 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2231 2238
imp 2239 89
= 1661 806
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 804 2245
imp 2246 89
= 1661 822
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 820 2252
imp 2253 89
imp 2254 830
imp 2247 2255
imp 2240 2256
imp 783 2257
imp 2225 2258
all 2259
all 2260
all 2261
all 2262
all 2263
* 246 2196
s 2265
= 169 2266
imp 2267 89
all 2268
imp 2269 89
v n19
* 1 2266
+ 2272 17
= 2271 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2270 2278
imp 2279 89
imp 2280 774
imp 720 2281
all 2282
all 2283
all 2284
* 223 1875
s 2286
= 665 2287
imp 2288 89
all 2289
imp 2290 89
* 1 2287
+ 2292 112
= 1987 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2291 2298
imp 2299 89
imp 2300 832
imp 783 2301
imp 2285 2302
all 2303
all 2304
all 2305
all 2306
all 2307
all 2308
v n20
= 2310 730
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 727 2315
imp 2316 89
imp 2317 774
imp 720 2318
all 2319
all 2320
all 2321
= 2093 791
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 789 2327
imp 2328 89
imp 2329 832
imp 783 2330
imp 2322 2331
all 2332
all 2333
all 2334
all 2335
all 2336
all 2337
all 2338
spec 843 690 1164
spec 2339 593 2340
spec 2309 586 2341
spec 2264 225 2342
spec 2189 127 2343
spec 2086 112 2344
spec 1976 5 2345
spec 1864 1 2346
spec 1751 17 2347
mp 779 2348 1164
mp 783 2349 1164
mp 1587 2350 1164
mp 1402 2351 1164
mp 1650 2352 1164
mp 1426 1638 2353
mp 1425 1164 2354
intro 2355
gen 2356
mp 1404 1421 2357
intro 2358
dne 2359
mp 1390 1164 2360
intro 2361
gen 2362
mp 1354 1386 2363
intro 2364
dne 2365
intro 2366
intro 2367
gen 2368
intro 2369
gen 2370
mp 1190 1352 2371
intro 2372
intro 2373
intro 2374
gen 2375
gen 2376
gen 2377
gen 2378
gen 2379
mp 943 1164 2380
= 1 6
imp 263 1043
all 2383
imp 2382 2384
imp 2384 2382
imp 2386 89
imp 2385 2387
imp 2388 89
imp 263 1062
all 2390
imp 191 2391
imp 2391 191
imp 2393 89
imp 2392 2394
imp 2395 89
imp 2396 89
imp 2389 2397
imp 2398 89
imp 1181 2399
imp 916 2400
all 2401
imp 1075 2402
all 2403
= 7 0
imp 2405 89
all 2406
imp 2407 89
= 996 961
imp 2409 89
all 2410
imp 2411 89
+ 966 51
= 593 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2412 2418
imp 2419 89
imp 2408 2420
all 2421
imp 191 2422
imp 2422 191
imp 2424 89
imp 2423 2425
imp 2426 89
= 341 961
imp 2428 89
all 2429
imp 2430 89
+ 966 0
= 593 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2431 2437
imp 2438 89
imp 2408 2439
all 2440
imp 191 2441
imp 2441 191
imp 2443 89
imp 2442 2444
imp 2445 89
imp 2446 89
imp 2427 2447
imp 2448 89
imp 1209 2449
imp 1194 2450
all 2451
ind 1075
spec 181 1 1164
= 169 0
imp 2455 89
all 2456
imp 2457 89
imp 97 186
imp 2458 2459
= 665 17
imp 2461 89
all 2462
imp 2463 89
= 665 5
imp 2465 89
all 2466
imp 2467 89
imp 108 2468
imp 2464 2469
all 2470
spec 125 193 1164
spec 2471 0 2472
spec 2460 1 2473
mp 2408 2474 1164
spec 97 1 1164
mp 97 2475 2476
mp 180 2454 2477
intro 2478
dne 2479
intro 2480
gen 2481
intro 2482
mp 2423 1164 2483
intro 1164
mp 2424 2484 2485
intro 2486
mp 2427 1164 2487
mp 2442 1164 2483
mp 2443 2489 2485
intro 2490
mp 2446 2488 2491
intro 2492
intro 2493
mp 191 2494 1347
intro 2495
intro 2496
gen 2497
mp 2452 2453 2498
imp 876 89
all 2500
imp 602 89
all 2502
imp 2503 89
= 690 285
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 283 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
all 2514
spec 368 127 1164
spec 2515 112 2516
spec 2504 5 2517
= 5 168
= 7 223
imp 2520 89
all 2521
imp 2522 89
* 6 690
s 2524
= 996 2525
imp 2526 89
all 2527
imp 2528 89
* 1 2525
+ 2530 51
= 738 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
imp 2523 2538
all 2539
imp 2519 2540
imp 2540 2519
imp 2542 89
imp 2541 2543
imp 2544 89
= 5 0
= 341 2525
imp 2547 89
all 2548
imp 2549 89
+ 2530 0
= 738 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 2523 2558
all 2559
imp 2546 2560
imp 2560 2546
imp 2562 89
imp 2561 2563
imp 2564 89
imp 2565 89
imp 2545 2566
imp 2567 89
= 1 17
= 7 127
imp 2570 89
all 2571
imp 2572 89
imp 2573 2538
all 2574
imp 2569 2575
imp 2575 2569
imp 2577 89
imp 2576 2578
imp 2579 89
imp 2573 2558
all 2581
imp 191 2582
imp 2582 191
imp 2584 89
imp 2583 2585
imp 2586 89
imp 2587 89
imp 2580 2588
imp 2589 89
= 996 850
imp 2591 89
all 2592
imp 2593 89
+ 855 51
= 690 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2594 2600
imp 2601 89
imp 2602 89
= 341 850
imp 2604 89
all 2605
imp 2606 89
+ 855 0
= 690 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2607 2613
imp 2614 89
+ 1 0
= 5 2616
= 665 112
imp 2618 89
all 2619
imp 2620 89
spec 181 17 1164
= 665 246
imp 2623 89
all 2624
imp 2625 89
= 224 223
imp 2627 89
all 2628
imp 2629 89
= 224 5
imp 2631 89
all 2632
imp 2633 89
imp 2634 2634
imp 2630 2635
= 1544 17
imp 2637 89
all 2638
imp 2639 89
imp 108 1548
imp 2640 2641
all 2642
spec 125 168 1164
spec 2643 168 2644
spec 2636 17 2645
spec 92 168 1164
mp 2626 2646 2647
+ 5 0
= 2649 1
refl 5
law 2651
subst 2569 5 2616 1164 2652
subst 2650 5 168 1164 2653
= 1 2649
add0 1
law 2656
refl 2616
law 2658
subst 2655 2616 1 2657 2659
subst 104 2616 168 2654 2660
subst 457 1 168 2661 1164
mp 2621 2648 2662
mp 2621 2622 2663
intro 2664
dne 2665
intro 2666
mp 2541 1164 2667
= 0 51
= 341 51
imp 2670 89
all 2671
imp 2672 89
= 0 1
imp 2674 89
imp 377 2675
spec 189 0 1164
spec 2676 51 2677
spec 92 51 1164
mp 2673 2678 2679
= 341 785
imp 2681 89
all 2682
imp 2683 89
+ 790 0
= 738 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2684 2690
imp 2691 89
= 7 785
imp 2693 89
all 2694
imp 2695 89
+ 790 5
= 738 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
imp 2704 2674
imp 2692 2705
= 169 1593
imp 2707 89
all 2708
imp 2709 89
+ 1598 17
= 745 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2710 2716
imp 2717 89
imp 1606 104
imp 2718 2719
all 2720
= 169 1672
imp 2722 89
all 2723
imp 2724 89
+ 1677 17
= 721 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
imp 1685 104
imp 2733 2734
all 2735
all 2736
= 728 314
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 312 2742
imp 2743 89
= 728 326
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 325 2749
imp 2750 89
imp 2751 104
imp 2744 2752
all 2753
all 2754
all 2755
spec 339 593 1164
spec 2756 586 2757
spec 2737 17 2758
spec 2721 0 2759
spec 2706 51 2760
mp 2615 2761 1164
spec 2539 17 1164
mp 2626 2763 2647
mp 2602 2762 2764
mp 2669 2680 2765
intro 2766
dne 2767
intro 2768
mp 2542 2668 2769
intro 2770
mp 2545 1164 2771
imp 1431 89
= 7 225
imp 2774 89
all 2775
imp 2776 89
* 6 738
s 2778
= 341 2779
imp 2780 89
all 2781
imp 2782 89
* 1 2779
+ 2784 0
= 745 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2783 2790
imp 2791 89
imp 2777 2792
spec 2793 1 1164
spec 210 1 1164
spec 209 112 2795
spec 400 1 1164
spec 399 112 2797
mp 2523 2798 1164
mp 457 2796 2799
mp 2773 2800 1164
mp 2573 2794 2801
mp 2558 1164 2802
intro 2803
refl 1
law 2805
subst 1028 1 112 1164 2806
subst 2792 112 1 2807 1164
mp 2558 1164 2808
intro 2809
mp 2773 2804 2810
intro 2811
dne 2812
intro 2813
gen 2814
intro 2815
mp 2583 1164 1164
intro 2817
intro 2818
mp 2586 1164 2819
intro 2820
dne 2821
mp 191 2822 1164
mp 2582 2816 2823
intro 2824
subst 2650 5 0 1164 2653
subst 104 2616 0 2826 2660
mp 191 2825 2827
intro 2828
mp 2561 1164 2829
= 2616 0
subst 1028 1 0 1164 2806
add0 0
law 2833
subst 2831 0 1 2832 2834
subst 191 2616 5 2653 2835
intro 2836
mp 2584 1164 1164
intro 2838
intro 2839
mp 2586 1164 2840
intro 2841
dne 2842
mp 2582 2843 1164
mp 191 2837 2844
intro 2845
= 7 226
imp 2847 89
all 2848
imp 2849 89
imp 2850 2792
spec 2851 1 1164
imp 1552 186
imp 585 2853
spec 2471 112 2472
spec 2854 246 2855
mp 2573 2856 1164
mp 1539 2857 1570
mp 2523 2852 2858
intro 2859
gen 2860
mp 2582 2846 2861
intro 2862
mp 2562 2830 2863
intro 2864
mp 2565 2772 2865
intro 2866
intro 2867
= 169 878
imp 2869 89
all 2870
imp 2871 89
+ 883 17
= 586 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2872 2878
imp 2879 89
= 665 593
imp 2881 89
all 2882
imp 2883 89
* 246 690
s 2885
= 7 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 5
= 738 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
* 758 690
s 2900
= 757 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 755
= 738 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
imp 2899 2914
imp 2733 2915
imp 2884 2916
all 2917
all 2918
all 2919
imp 829 2655
imp 813 2921
imp 2692 2922
imp 783 2923
imp 779 2924
= 341 1593
imp 2926 89
all 2927
imp 2928 89
+ 1598 0
= 745 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2936 89
imp 1746 2655
imp 1730 2938
imp 2937 2939
imp 1591 2940
imp 1706 2941
all 2942
= 665 1812
imp 2944 89
all 2945
imp 2946 89
+ 1817 112
= 721 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2947 2953
imp 2954 89
imp 1856 830
imp 1840 2956
imp 2955 2957
imp 1810 2958
imp 1804 2959
all 2960
all 2961
= 224 690
imp 2963 89
all 2964
imp 2965 89
= 665 2152
imp 2967 89
all 2968
imp 2969 89
+ 2157 112
= 728 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2970 2976
imp 2977 89
* 223 738
s 2979
= 169 2980
imp 2981 89
all 2982
imp 2983 89
* 1 2980
+ 2985 17
= 745 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2984 2991
imp 2992 89
* 814 738
s 2994
= 7 2995
imp 2996 89
all 2997
imp 2998 89
* 1 2995
+ 3000 5
= 745 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 2999 3006
imp 3007 89
imp 3008 830
imp 2993 3009
imp 2978 3010
imp 2966 3011
imp 1917 3012
all 3013
all 3014
all 3015
imp 720 2025
all 3017
all 3018
all 3019
imp 783 2081
imp 3020 3021
all 3022
all 3023
all 3024
all 3025
= 1875 747
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 744 3031
imp 3032 89
= 1875 766
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 764 3038
imp 3039 89
imp 3033 3040
imp 2102 3041
imp 720 3042
all 3043
all 3044
all 3045
= 728 806
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 804 3051
imp 3052 89
= 728 822
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 820 3058
imp 3059 89
imp 3060 830
imp 3053 3061
imp 2150 3062
imp 783 3063
imp 3046 3064
all 3065
all 3066
all 3067
all 3068
all 3069
imp 2205 774
imp 720 3071
all 3072
all 3073
all 3074
imp 2240 832
imp 783 3076
imp 3075 3077
all 3078
all 3079
all 3080
all 3081
all 3082
all 3083
= 2271 730
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 727 3089
imp 3090 89
imp 3091 774
imp 720 3092
all 3093
all 3094
all 3095
= 1987 791
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 789 3101
imp 3102 89
imp 3103 832
imp 783 3104
imp 3096 3105
all 3106
all 3107
all 3108
all 3109
all 3110
all 3111
all 3112
spec 843 593 1164
spec 3113 586 3114
spec 3084 225 3115
spec 3070 127 3116
spec 3026 112 3117
spec 3016 17 3118
spec 2962 0 3119
spec 2943 1 3120
spec 2925 5 3121
mp 2920 3122 1164
mp 848 3123 1164
mp 2615 3124 1164
mp 876 3125 1164
mp 2880 3126 1164
mp 2617 2868 3127
intro 3128
imp 2538 89
imp 3130 2558
imp 2777 3131
spec 3132 17 1164
mp 848 3133 1164
mp 2603 3134 1164
mp 2615 3129 3135
mp 2568 1164 3136
intro 3137
+ 1 51
= 5 3139
= 996 2779
imp 3141 89
all 3142
imp 3143 89
+ 2784 51
= 745 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 2777 3152
spec 3153 1 1164
mp 2573 3154 2801
mp 2538 1164 3155
intro 3156
subst 3152 112 1 2807 1164
mp 2538 1164 3158
intro 3159
mp 2773 3157 3160
intro 3161
dne 3162
intro 3163
gen 3164
intro 3165
mp 2576 1164 1164
intro 3167
intro 3168
mp 2579 1164 3169
intro 3170
dne 3171
mp 2569 3172 1164
mp 2575 3166 3173
intro 3174
+ 17 51
= 3139 3176
= 8 113
= 5 112
imp 3178 3179
spec 40 1 1164
spec 39 17 3181
spec 3180 51 3182
+ 5 51
= 3184 1
= 17 1
= 246 1
+ 51 17
= 1 1441
+ 1 112
= 113 3190
spec 15 17 1164
spec 3191 51 3192
refl 3176
law 3194
subst 3189 3176 3188 3193 3195
= 1441 1
+ 17 0
s 3198
= 1453 193
add0 17
law 3201
refl 3199
law 3203
subst 3200 3198 17 3202 3204
addS 17 0
law 3206
subst 3197 3199 168 3205 3207
subst 3189 3176 168 3208 3195
subst 3187 3176 3188 3193 3209
subst 3187 3188 3176 3196 3210
subst 3186 168 3176 3211 1164
subst 2569 5 3139 1164 2652
subst 3185 5 3176 3212 3213
mp 3177 3183 3214
mp 2569 3175 3215
intro 3216
mp 2541 1164 3217
= 1 246
= 3139 246
subst 1028 1 17 1164 2806
refl 168
law 3222
subst 3219 168 3188 3210 3223
subst 3197 3188 168 3224 3193
subst 3220 17 1 3221 3225
subst 3219 3139 5 3213 3226
intro 3227
mp 2577 1164 1164
intro 3229
intro 3230
mp 2579 1164 3231
intro 3232
dne 3233
mp 2575 3234 1164
mp 2569 3228 3235
intro 3236
imp 2850 3152
spec 3238 1 1164
mp 2523 3239 2858
intro 3240
gen 3241
mp 2575 3237 3242
intro 3243
mp 2542 3218 3244
intro 3245
mp 2545 1164 3246
= 341 0
imp 3248 89
all 3249
imp 3250 89
spec 181 0 1164
+ 3184 1
= 3253 0
imp 3254 89
all 3255
imp 3256 89
= 341 3184
imp 3258 89
all 3259
imp 3260 89
= 341 3176
imp 3262 89
all 3263
imp 3264 89
+ 3176 1
= 3266 5
imp 3267 89
all 3268
imp 3269 89
imp 3270 377
imp 3265 3271
imp 108 377
imp 373 3273
all 3274
spec 125 51 1164
spec 3275 3139 3276
spec 3272 0 3277
= 6 1
= 1 3184
spec 15 1 1164
spec 14 51 3281
refl 3139
law 3283
subst 3280 3139 341 3282 3284
s 2616
s 2649
= 3287 193
refl 3286
law 3289
subst 3288 2616 1 2657 3290
addS 1 0
law 3292
subst 3185 3286 193 3291 3293
subst 3280 3139 193 3294 3284
subst 3279 3139 341 3282 3295
subst 3279 341 3139 3285 3296
spec 345 1 1164
subst 377 193 3139 3297 3298
mp 3261 3278 3299
= 3139 0
imp 3185 3270
spec 110 3139 1164
spec 3302 0 3303
subst 3185 5 0 1164 3213
mp 3301 3304 3305
mp 3257 3300 3306
mp 3251 3252 3307
intro 3308
dne 3309
intro 3310
mp 2561 1164 3311
spec 2559 17 1164
mp 2626 3313 2647
mp 2615 2761 3314
mp 2602 3315 1164
mp 2669 2680 3316
intro 3317
dne 3318
intro 3319
mp 2562 3312 3320
intro 3321
mp 2565 3247 3322
intro 3323
intro 3324
= 996 785
imp 3326 89
all 3327
imp 3328 89
+ 790 51
= 738 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3329 3335
imp 3336 89
imp 829 3280
imp 813 3338
imp 3337 3339
imp 783 3340
imp 779 3341
= 996 1593
imp 3343 89
all 3344
imp 3345 89
+ 1598 51
= 745 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3346 3352
imp 3353 89
imp 1746 3280
imp 1730 3355
imp 3354 3356
imp 1591 3357
imp 1706 3358
all 3359
spec 2962 51 3119
spec 3360 1 3361
spec 3342 5 3362
mp 2920 3363 1164
mp 848 3364 1164
mp 2602 3365 1164
mp 876 3366 1164
mp 2880 3367 1164
mp 3140 3325 3368
mp 2568 1164 3369
intro 3370
mp 2603 3138 3371
intro 3372
dne 3373
intro 3374
mp 2587 1164 1164
intro 3376
intro 3377
mp 2589 1164 3378
intro 3379
dne 3380
mp 2587 3375 3381
intro 3382
mp 2580 1164 1164
intro 3384
intro 3385
mp 2589 1164 3386
intro 3387
dne 3388
mp 2580 3383 3389
intro 3390
all 3153
imp 1431 3392
imp 3392 1431
imp 3394 89
imp 3393 3395
imp 3396 89
all 2793
imp 191 3398
imp 3398 191
imp 3400 89
imp 3399 3401
imp 3402 89
imp 3403 89
imp 3397 3404
imp 3405 89
imp 1402 3406
imp 1508 3407
spec 3408 1 1164
= 113 246
imp 3410 89
all 3411
imp 3412 89
imp 2634 635
imp 1539 3414
= 1509 17
imp 3416 89
all 3417
imp 3418 89
imp 108 1552
imp 3419 3420
all 3421
spec 125 17 1164
spec 3422 168 3423
spec 3415 112 3424
spec 102 17 1164
mp 3413 3425 3426
mp 848 3427 1164
mp 947 3409 3428
mp 876 3429 1164
mp 2590 3391 3430
intro 3431
imp 1402 457
imp 1508 3433
= 25 586
imp 3435 89
all 3436
imp 3437 89
imp 699 204
imp 3438 3439
all 3440
* 168 738
s 3442
= 7 3443
imp 3444 89
all 3445
imp 3446 89
* 1 3443
+ 3448 5
= 745 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3447 3454
imp 3455 89
imp 3456 920
imp 683 3457
all 3458
all 3459
= 341 1262
imp 3461 89
all 3462
imp 3463 89
+ 1267 0
= 586 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3464 3470
imp 3471 89
imp 916 1628
all 3473
all 3474
imp 1369 204
imp 468 3476
all 3477
all 3478
imp 3475 3479
imp 1104 3480
imp 1089 3481
= 721 869
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 867 3487
imp 3488 89
= 721 884
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 882 3494
imp 3495 89
imp 3489 3496
imp 1670 3497
imp 848 3498
all 3499
all 3500
all 3501
= 690 905
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 903 3507
imp 3508 89
* 168 721
s 3510
= 7 3511
imp 3512 89
all 3513
imp 3514 89
* 1 3511
+ 3516 5
= 728 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3515 3522
imp 3523 89
imp 3524 920
imp 916 3525
all 3526
all 3527
= 745 643
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 641 3533
imp 3534 89
imp 3535 204
imp 468 3536
all 3537
all 3538
imp 3528 3539
imp 3509 3540
imp 3502 3541
all 3542
imp 1771 892
imp 848 3544
all 3545
all 3546
all 3547
* 168 728
s 3549
= 7 3550
imp 3551 89
all 3552
imp 3553 89
* 1 3550
+ 3555 5
= 1661 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3554 3561
imp 3562 89
imp 3563 920
imp 916 3564
all 3565
all 3566
imp 3567 935
imp 912 3568
imp 3548 3569
all 3570
all 3571
= 1875 856
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 854 3577
imp 3578 89
imp 3579 892
imp 848 3580
all 3581
all 3582
all 3583
= 1762 595
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 592 3589
imp 3590 89
imp 3591 920
imp 916 3592
all 3593
all 3594
imp 3595 935
imp 912 3596
imp 3584 3597
all 3598
all 3599
all 3600
spec 942 593 1164
spec 3601 586 3602
spec 3572 225 3603
spec 3543 127 3604
spec 3482 112 3605
mp 2920 3606 1164
mp 3472 3607 1164
mp 3460 3608 1164
spec 3441 17 3609
spec 3434 1 3610
mp 947 3611 3428
mp 876 3612 1164
mp 412 3432 3613
mp 2568 1164 3614
intro 3615
gen 3616
mp 2501 2518 3617
intro 3618
dne 3619
intro 3620
intro 3621
gen 3622
intro 3623
gen 3624
mp 2404 2499 3625
intro 3626
intro 3627
intro 3628
intro 3629
gen 3630
gen 3631
gen 3632
gen 3633
gen 3634
mp 1085 1164 3635
= 169 760
imp 3637 89
all 3638
imp 3639 89
+ 765 17
= 745 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3640 3646
imp 3647 89
= 7 878
imp 3649 89
all 3650
imp 3651 89
+ 883 5
= 586 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3652 3658
imp 3659 89
imp 3660 1182
imp 3648 3661
imp 848 3662
all 3663
all 3664
imp 1139 3665
all 3666
= 2 112
imp 3668 89
all 3669
imp 3670 89
* 51 690
s 3672
= 169 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 17
= 738 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
imp 1258 1210
imp 3686 3687
imp 3671 3688
all 3689
all 3690
ind 1139
= 13 0
subst 2569 5 0 1164 2652
= 2 0
subst 3695 0 1 2832 2834
subst 3693 0 5 3694 3696
intro 3697
= 341 1233
imp 3699 89
all 3700
imp 3701 89
+ 1238 0
= 225 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3702 3708
imp 3709 89
= 169 1091
imp 3711 89
all 3712
imp 3713 89
+ 1096 17
= 593 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3714 3720
imp 3721 89
= 7 1091
imp 3723 89
all 3724
imp 3725 89
+ 1096 5
= 593 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3726 3732
imp 3733 89
imp 3734 104
imp 3722 3735
all 3736
imp 1116 104
imp 863 3738
all 3739
all 3740
= 738 314
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 312 3746
imp 3747 89
= 738 326
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 325 3753
imp 3754 89
imp 3755 104
imp 3748 3756
all 3757
all 3758
all 3759
spec 339 127 1164
spec 3760 112 3761
spec 3741 0 3762
spec 3737 1 3763
spec 1289 0 3764
mp 1258 3765 1164
mp 3710 3766 1164
mp 191 3698 3767
intro 3768
= 341 3673
imp 3770 89
all 3771
imp 3772 89
+ 3678 0
= 738 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3773 3779
imp 3780 89
* 51 738
s 3782
= 665 3783
imp 3784 89
all 3785
imp 3786 89
* 1 3783
+ 3788 112
= 745 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3787 3794
imp 3795 89
= 7 3783
imp 3797 89
all 3798
imp 3799 89
+ 3788 5
= 745 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3800 3806
imp 3807 89
imp 3808 3186
imp 3796 3809
* 51 745
s 3811
= 169 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 17
= 721 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
= 7 3812
imp 3826 89
all 3827
imp 3828 89
+ 3817 5
= 721 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3829 3835
imp 3836 89
imp 3837 104
imp 3825 3838
all 3839
imp 1783 104
imp 737 3841
all 3842
all 3843
= 1661 314
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 312 3849
imp 3850 89
= 1661 326
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 325 3856
imp 3857 89
imp 3858 104
imp 3851 3859
all 3860
all 3861
all 3862
spec 339 690 1164
spec 3863 593 3864
spec 3844 0 3865
spec 3840 5 3866
spec 3810 0 3867
mp 3686 3868 1164
mp 3781 3869 1164
mp 2546 3769 3870
intro 3871
intro 3872
intro 3873
gen 3874
gen 3875
mp 3691 3692 3876
= 7 2035
imp 3878 89
all 3879
imp 3880 89
+ 2040 5
= 1661 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3881 3887
imp 3888 89
imp 3889 89
all 3890
* 168 1661
s 3892
= 7 3893
imp 3894 89
all 3895
imp 3896 89
* 1 3893
+ 3898 5
= 1762 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3897 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
= 1875 285
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 283 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
all 3919
spec 368 721 1164
spec 3920 745 3921
spec 3909 17 3922
= 18 246
imp 1606 89
all 3925
imp 1627 89
all 3927
imp 3928 89
= 728 285
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 283 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
all 3939
spec 368 690 1164
spec 3940 593 3941
spec 3929 112 3942
= 1491 223
* 1805 728
s 3945
= 7 3946
imp 3947 89
all 3948
imp 3949 89
* 1 3946
+ 3951 5
= 1661 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3950 3957
imp 3958 89
imp 3959 89
all 3960
spec 3909 127 3922
+ 127 112
= 3963 226
= 7 1940
imp 3965 89
all 3966
imp 3967 89
+ 1945 5
= 745 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3968 3974
imp 3975 89
imp 3976 89
all 3977
spec 3929 225 3942
+ 225 127
= 3980 1805
= 8 586
= 1491 51
= 225 1857
= 127 42
+ 586 225
= 3986 1
+ 1857 42
+ 17 127
+ 3989 1857
= 3990 1
+ 8 1491
+ 18 3963
= 3993 1
+ 586 1491
+ 593 1
= 3996 1918
= 1 3963
refl 1491
law 3999
subst 3998 1491 51 1164 4000
+ 593 51
= 4002 1
+ 51 586
= 1 1918
= 1918 1
+ 586 51
+ 1 593
= 3996 4008
spec 15 586 1164
spec 4009 51 4010
= 1 4002
+ 586 0
s 4013
+ 593 0
s 4015
= 4016 193
add0 586
law 4018
refl 4014
law 4020
subst 4017 4013 586 4019 4021
addS 586 0
law 4023
subst 4003 4014 1805 4022 4024
refl 4007
law 4026
subst 4012 4007 1805 4025 4027
subst 4006 4007 4004 4011 4028
refl 1805
law 4030
subst 4005 1805 4004 4029 4031
subst 4003 4004 1805 4032 4011
subst 3997 51 1491 4001 4033
+ 1 3963
+ 593 3963
= 4035 4036
= 1 18
refl 8
law 4039
subst 4038 8 586 1164 4040
refl 3995
law 4042
subst 4037 586 8 4041 4043
subst 3994 3995 1805 4034 4044
+ 5 1435
+ 1 4046
= 1 3993
+ 13 1435
+ 755 1
= 4050 31
spec 23 1 1164
spec 22 5 4052
spec 4051 1435 4053
+ 13 1491
+ 755 3963
= 4056 4050
spec 1448 17 1449
refl 4055
law 4059
subst 4057 1491 1435 4058 4060
= 3993 4035
= 25 42
spec 15 5 1164
spec 4063 1 4064
refl 3992
law 4066
subst 4062 8 13 4065 4067
subst 3994 4055 4049 4061 4068
subst 3994 4049 4047 4054 4069
subst 4048 3992 4047 4070 4067
+ 1 1435
+ 5 4072
+ 112 8
+ 5 113
= 4074 4075
all 4076
spec 34 5 1164
spec 4077 1 4078
spec 32 1435 4079
+ 112 42
+ 5 4081
+ 127 1857
+ 17 4083
= 4084 25
= 4083 1
+ 1 1491
+ 5 3963
= 4088 8
refl 4087
law 4090
subst 4089 1491 1435 4058 4091
+ 127 8
+ 5 128
= 4093 4094
+ 225 8
+ 5 1509
= 4096 4097
all 4098
spec 34 112 1164
spec 4099 1 4100
spec 4095 17 4101
subst 4086 4087 4072 4092 4102
refl 4082
law 4104
subst 4085 4081 4072 4103 4105
+ 3989 1
+ 17 128
= 4107 4108
= 159 4074
all 4110
spec 23 5 1164
spec 4111 112 4112
spec 4109 42 4113
subst 3991 4082 4073 4106 4114
subst 3991 4073 4047 4080 4115
subst 3991 4047 3992 4071 4116
subst 3991 3992 1805 4045 4117
+ 1 225
= 4119 3990
= 1 586
refl 225
law 4122
subst 4121 225 1857 1164 4123
= 4107 3990
= 1 225
refl 127
law 4127
subst 4126 127 42 1164 4128
refl 3988
law 4130
subst 4125 42 127 4129 4131
subst 4120 1857 225 4124 4132
subst 3987 3988 1805 4118 4133
intro 4134
= 1544 1956
imp 4136 89
all 4137
imp 4138 89
+ 1961 225
= 745 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4139 4145
imp 4146 89
s 690
+ 4148 1
= 4149 738
imp 4150 89
all 4151
imp 4152 89
* 4148 728
s 4154
= 224 4155
imp 4156 89
all 4157
imp 4158 89
* 1 4155
+ 4160 127
= 1661 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4159 4166
imp 4167 89
* 4148 745
s 4169
= 169 4170
imp 4171 89
all 4172
imp 4173 89
* 1 4170
+ 4175 17
= 721 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4174 4181
imp 4182 89
s 4148
* 4184 745
s 4185
= 7 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 5
= 721 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
imp 4199 1858
imp 4183 4200
imp 4168 4201
imp 4153 4202
imp 2029 4203
= 665 1661
imp 4205 89
all 4206
imp 4207 89
imp 4208 2131
all 4209
all 4210
all 4211
s 738
+ 4213 1
= 4214 745
imp 4215 89
all 4216
imp 4217 89
* 4213 1661
s 4219
= 1544 4220
imp 4221 89
all 4222
imp 4223 89
* 1 4220
+ 4225 225
= 1762 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 4224 4231
imp 4232 89
* 4213 721
s 4234
= 169 4235
imp 4236 89
all 4237
imp 4238 89
* 1 4235
+ 4240 17
= 728 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4239 4246
imp 4247 89
s 4213
* 4249 721
s 4250
= 7 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 5
= 728 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
+ 5 127
= 1 4265
imp 4264 4266
imp 4248 4267
imp 4233 4268
imp 4218 4269
imp 4212 4270
all 4271
= 665 1762
imp 4273 89
all 4274
imp 4275 89
= 7 1982
imp 4277 89
all 4278
imp 4279 89
+ 1988 5
= 1987 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4280 4286
imp 4287 89
* 758 1875
s 4289
= 757 4290
imp 4291 89
all 4292
imp 4293 89
* 1 4290
+ 4295 755
= 1987 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4294 4301
imp 4302 89
imp 4288 4303
imp 2205 4304
imp 4276 4305
all 4306
all 4307
all 4308
s 745
+ 4310 1
= 4311 721
imp 4312 89
all 4313
imp 4314 89
* 4310 1762
s 4316
= 665 4317
imp 4318 89
all 4319
imp 4320 89
* 1 4317
+ 4322 112
= 1875 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4321 4328
imp 4329 89
* 4310 728
s 4331
= 169 4332
imp 4333 89
all 4334
imp 4335 89
* 1 4332
+ 4337 17
= 1661 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4336 4343
imp 4344 89
s 4310
* 4346 728
s 4347
= 7 4348
imp 4349 89
all 4350
imp 4351 89
* 1 4348
+ 4353 5
= 1661 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4352 4359
imp 4360 89
imp 4361 830
imp 4345 4362
imp 4330 4363
imp 4315 4364
imp 4309 4365
all 4366
all 4367
= 665 1875
imp 4369 89
all 4370
imp 4371 89
= 7 2088
imp 4373 89
all 4374
imp 4375 89
+ 2094 5
= 2093 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4376 4382
imp 4383 89
* 758 1987
s 4385
= 757 4386
imp 4387 89
all 4388
imp 4389 89
* 1 4386
+ 4391 755
= 2093 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 4390 4397
imp 4398 89
imp 4384 4399
imp 2280 4400
imp 4372 4401
all 4402
all 4403
all 4404
= 224 728
imp 4406 89
all 4407
imp 4408 89
= 169 2137
imp 4410 89
all 4411
imp 4412 89
+ 2142 17
= 1762 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4413 4419
imp 4420 89
* 814 1661
s 4422
= 7 4423
imp 4424 89
all 4425
imp 4426 89
* 1 4423
+ 4428 5
= 1762 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4427 4434
imp 4435 89
imp 4436 830
imp 4421 4437
imp 2300 4438
imp 4409 4439
imp 4405 4440
all 4441
all 4442
all 4443
* 246 2271
s 4445
= 169 4446
imp 4447 89
all 4448
imp 4449 89
* 1 4446
+ 4451 17
= 2310 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4450 4457
imp 4458 89
= 7 2191
imp 4460 89
all 4461
imp 4462 89
+ 2197 5
= 2196 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
* 758 2093
s 4472
= 757 4473
imp 4474 89
all 4475
imp 4476 89
* 1 4473
+ 4478 755
= 2196 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4477 4484
imp 4485 89
imp 4471 4486
imp 4459 4487
imp 720 4488
all 4489
all 4490
all 4491
* 223 1987
s 4493
= 665 4494
imp 4495 89
all 4496
imp 4497 89
* 1 4494
+ 4499 112
= 2093 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4498 4505
imp 4506 89
= 169 2227
imp 4508 89
all 4509
imp 4510 89
+ 2232 17
= 1875 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4518 89
* 814 1762
s 4520
= 7 4521
imp 4522 89
all 4523
imp 4524 89
* 1 4521
+ 4526 5
= 1875 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4525 4532
imp 4533 89
imp 4534 830
imp 4519 4535
imp 4507 4536
imp 783 4537
imp 4492 4538
all 4539
all 4540
all 4541
all 4542
* 246 2310
s 4544
= 169 4545
imp 4546 89
all 4547
imp 4548 89
v n21
* 1 4545
+ 4551 17
= 4550 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4549 4557
imp 4558 89
= 2271 747
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 744 4564
imp 4565 89
= 2271 766
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 764 4571
imp 4572 89
imp 4566 4573
imp 4559 4574
imp 720 4575
all 4576
all 4577
all 4578
* 223 2093
s 4580
= 665 4581
imp 4582 89
all 4583
imp 4584 89
* 1 4581
+ 4586 112
= 2196 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4585 4592
imp 4593 89
= 1987 806
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 804 4599
imp 4600 89
= 1987 822
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 820 4606
imp 4607 89
imp 4608 830
imp 4601 4609
imp 4594 4610
imp 783 4611
imp 4579 4612
all 4613
all 4614
all 4615
all 4616
all 4617
* 246 4550
s 4619
= 169 4620
imp 4621 89
all 4622
imp 4623 89
v n22
* 1 4620
+ 4626 17
= 4625 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4624 4632
imp 4633 89
imp 4634 774
imp 720 4635
all 4636
all 4637
all 4638
* 223 2196
s 4640
= 665 4641
imp 4642 89
all 4643
imp 4644 89
* 1 4641
+ 4646 112
= 2271 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4645 4652
imp 4653 89
imp 4654 832
imp 783 4655
imp 4639 4656
all 4657
all 4658
all 4659
all 4660
all 4661
all 4662
v n23
= 4664 730
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 727 4669
imp 4670 89
imp 4671 774
imp 720 4672
all 4673
all 4674
all 4675
= 2310 791
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 789 4681
imp 4682 89
imp 4683 832
imp 783 4684
imp 4676 4685
all 4686
all 4687
all 4688
all 4689
all 4690
all 4691
all 4692
spec 843 721 1164
spec 4693 745 4694
spec 4663 738 4695
spec 4618 690 4696
spec 4543 593 4697
spec 4444 586 4698
spec 4368 17 4699
spec 4272 1 4700
spec 4204 127 4701
mp 1917 4702 1164
mp 1923 4703 1164
mp 1938 4704 1164
mp 3976 4705 1164
mp 4147 4706 1164
mp 3985 4135 4707
intro 4708
* 1954 1661
s 4710
= 1806 4711
imp 4712 89
all 4713
imp 4714 89
* 1 4711
+ 4716 586
= 1762 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4715 4722
imp 4723 89
* 1918 1661
s 4725
= 169 4726
imp 4727 89
all 4728
imp 4729 89
* 1 4726
+ 4731 17
= 1762 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4730 4737
imp 4738 89
* 1918 1875
s 4740
= 224 4741
imp 4742 89
all 4743
imp 4744 89
* 1 4741
+ 4746 127
= 1987 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4745 4752
imp 4753 89
imp 1868 4401
all 4755
all 4756
all 4757
imp 1980 4488
all 4759
all 4760
all 4761
* 4148 1987
s 4763
= 1544 4764
imp 4765 89
all 4766
imp 4767 89
* 1 4764
+ 4769 225
= 2093 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4768 4775
imp 4776 89
* 4148 1762
s 4778
= 665 4779
imp 4780 89
all 4781
imp 4782 89
* 1 4779
+ 4784 112
= 1875 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4783 4790
imp 4791 89
* 4184 1762
s 4793
= 7 4794
imp 4795 89
all 4796
imp 4797 89
* 1 4794
+ 4799 5
= 1875 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4798 4805
imp 4806 89
= 1 3989
imp 4807 4808
imp 4792 4809
imp 4777 4810
imp 4153 4811
imp 4762 4812
= 7 2266
imp 4814 89
all 4815
imp 4816 89
+ 2272 5
= 2271 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4817 4823
imp 4824 89
* 758 2196
s 4826
= 757 4827
imp 4828 89
all 4829
imp 4830 89
* 1 4827
+ 4832 755
= 2271 4833
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4831 4838
imp 4839 89
imp 4825 4840
imp 4559 4841
imp 4208 4842
all 4843
all 4844
all 4845
* 4213 2093
s 4847
= 1806 4848
imp 4849 89
all 4850
imp 4851 89
* 1 4848
+ 4853 586
= 2196 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4852 4859
imp 4860 89
* 4213 1875
s 4862
= 169 4863
imp 4864 89
all 4865
imp 4866 89
* 1 4863
+ 4868 17
= 1987 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4867 4874
imp 4875 89
* 4249 1875
s 4877
= 7 4878
imp 4879 89
all 4880
imp 4881 89
* 1 4878
+ 4883 5
= 1987 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4882 4889
imp 4890 89
+ 5 225
= 1 4892
imp 4891 4893
imp 4876 4894
imp 4861 4895
imp 4218 4896
imp 4846 4897
all 4898
= 7 4446
imp 4900 89
all 4901
imp 4902 89
+ 4451 5
= 2310 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4903 4909
imp 4910 89
* 758 2271
s 4912
= 757 4913
imp 4914 89
all 4915
imp 4916 89
* 1 4913
+ 4918 755
= 2310 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 4917 4924
imp 4925 89
imp 4911 4926
imp 4634 4927
imp 4276 4928
all 4929
all 4930
all 4931
* 4310 2196
s 4933
= 665 4934
imp 4935 89
all 4936
imp 4937 89
* 1 4934
+ 4939 112
= 2271 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4938 4945
imp 4946 89
* 4310 1987
s 4948
= 169 4949
imp 4950 89
all 4951
imp 4952 89
* 1 4949
+ 4954 17
= 2093 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4953 4960
imp 4961 89
* 4346 1987
s 4963
= 7 4964
imp 4965 89
all 4966
imp 4967 89
* 1 4964
+ 4969 5
= 2093 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4968 4975
imp 4976 89
imp 4977 830
imp 4962 4978
imp 4947 4979
imp 4315 4980
imp 4932 4981
all 4982
all 4983
* 246 4625
s 4985
= 169 4986
imp 4987 89
all 4988
imp 4989 89
* 1 4986
+ 4991 17
= 4664 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4990 4997
imp 4998 89
= 7 4545
imp 5000 89
all 5001
imp 5002 89
+ 4551 5
= 4550 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5003 5009
imp 5010 89
* 758 2310
s 5012
= 757 5013
imp 5014 89
all 5015
imp 5016 89
* 1 5013
+ 5018 755
= 4550 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5017 5024
imp 5025 89
imp 5011 5026
imp 4999 5027
imp 4372 5028
all 5029
all 5030
all 5031
* 223 2271
s 5033
= 665 5034
imp 5035 89
all 5036
imp 5037 89
* 1 5034
+ 5039 112
= 2310 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 5038 5045
imp 5046 89
= 169 4581
imp 5048 89
all 5049
imp 5050 89
+ 4586 17
= 2196 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5051 5057
imp 5058 89
* 814 2093
s 5060
= 7 5061
imp 5062 89
all 5063
imp 5064 89
* 1 5061
+ 5066 5
= 2196 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5065 5072
imp 5073 89
imp 5074 830
imp 5059 5075
imp 5047 5076
imp 4409 5077
imp 5032 5078
all 5079
all 5080
all 5081
* 246 4664
s 5083
= 169 5084
imp 5085 89
all 5086
imp 5087 89
v n24
* 1 5084
+ 5090 17
= 5089 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5088 5096
imp 5097 89
= 7 4620
imp 5099 89
all 5100
imp 5101 89
+ 4626 5
= 4625 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
* 758 4550
s 5111
= 757 5112
imp 5113 89
all 5114
imp 5115 89
* 1 5112
+ 5117 755
= 4625 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5116 5123
imp 5124 89
imp 5110 5125
imp 5098 5126
imp 720 5127
all 5128
all 5129
all 5130
* 223 2310
s 5132
= 665 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 112
= 4550 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
= 169 4641
imp 5147 89
all 5148
imp 5149 89
+ 4646 17
= 2271 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5150 5156
imp 5157 89
* 814 2196
s 5159
= 7 5160
imp 5161 89
all 5162
imp 5163 89
* 1 5160
+ 5165 5
= 2271 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5164 5171
imp 5172 89
imp 5173 830
imp 5158 5174
imp 5146 5175
imp 783 5176
imp 5131 5177
all 5178
all 5179
all 5180
all 5181
* 246 5089
s 5183
= 169 5184
imp 5185 89
all 5186
imp 5187 89
v n25
* 1 5184
+ 5190 17
= 5189 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 5188 5196
imp 5197 89
= 4664 747
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 744 5203
imp 5204 89
= 4664 766
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 764 5210
imp 5211 89
imp 5205 5212
imp 5198 5213
imp 720 5214
all 5215
all 5216
all 5217
* 223 4550
s 5219
= 665 5220
imp 5221 89
all 5222
imp 5223 89
* 1 5220
+ 5225 112
= 4625 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5224 5231
imp 5232 89
= 2310 806
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 804 5238
imp 5239 89
= 2310 822
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 820 5245
imp 5246 89
imp 5247 830
imp 5240 5248
imp 5233 5249
imp 783 5250
imp 5218 5251
all 5252
all 5253
all 5254
all 5255
all 5256
* 246 5189
s 5258
= 169 5259
imp 5260 89
all 5261
imp 5262 89
v n26
* 1 5259
+ 5265 17
= 5264 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5263 5271
imp 5272 89
imp 5273 774
imp 720 5274
all 5275
all 5276
all 5277
* 223 4625
s 5279
= 665 5280
imp 5281 89
all 5282
imp 5283 89
* 1 5280
+ 5285 112
= 4664 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5284 5291
imp 5292 89
imp 5293 832
imp 783 5294
imp 5278 5295
all 5296
all 5297
all 5298
all 5299
all 5300
all 5301
v n27
= 5303 730
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 727 5308
imp 5309 89
imp 5310 774
imp 720 5311
all 5312
all 5313
all 5314
= 5089 791
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 789 5320
imp 5321 89
imp 5322 832
imp 783 5323
imp 5315 5324
all 5325
all 5326
all 5327
all 5328
all 5329
all 5330
all 5331
spec 843 1875 1164
spec 5332 1762 5333
spec 5302 1661 5334
spec 5257 728 5335
spec 5182 593 5336
spec 5082 586 5337
spec 4984 112 5338
spec 4899 5 5339
spec 4813 225 5340
mp 4758 5341 1164
mp 1923 5342 1164
mp 4754 5343 1164
mp 4739 5344 1164
mp 4724 5345 1164
mp 3984 4709 5346
intro 5347
= 7 4155
imp 5349 89
all 5350
imp 5351 89
+ 4160 5
= 1661 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
= 128 51
imp 5360 5361
imp 4777 5362
imp 4153 5363
= 169 4848
imp 5365 89
all 5366
imp 5367 89
+ 4853 17
= 2196 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5368 5374
imp 5375 89
= 7 4220
imp 5377 89
all 5378
imp 5379 89
+ 4225 5
= 1762 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5380 5386
imp 5387 89
imp 5388 917
imp 5376 5389
imp 4218 5390
all 5391
imp 2114 917
imp 2280 5393
imp 1868 5394
all 5395
all 5396
spec 5397 586 1164
spec 5392 112 5398
spec 5364 17 5399
mp 1923 5400 1164
mp 4754 5401 1164
mp 1938 5402 1164
mp 3983 5348 5403
intro 5404
= 3996 690
imp 5406 89
all 5407
imp 5408 89
+ 690 1
= 5410 738
imp 5411 89
all 5412
imp 5413 89
= 7 4170
imp 5415 89
all 5416
imp 5417 89
+ 4175 5
= 721 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5418 5424
imp 5425 89
= 25 593
imp 5426 5427
imp 4792 5428
imp 5414 5429
+ 738 1
= 5431 745
imp 5432 89
all 5433
imp 5434 89
= 7 4235
imp 5436 89
all 5437
imp 5438 89
+ 4240 5
= 728 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5439 5445
imp 5446 89
= 8 690
imp 5447 5448
imp 4876 5449
imp 5435 5450
all 5451
spec 5452 5 1164
spec 5430 1 5453
imp 3997 89
all 5455
imp 5456 89
= 5410 4148
imp 5458 89
all 5459
imp 5460 89
= 4149 5
imp 5462 89
all 5463
imp 5464 89
= 5410 5
imp 5466 89
all 5467
imp 5468 89
imp 5465 5469
imp 5461 5470
= 5431 17
imp 5472 89
all 5473
imp 5474 89
= 5431 5
imp 5476 89
all 5477
imp 5478 89
imp 108 5479
imp 5475 5480
all 5481
spec 125 586 1164
spec 5482 1805 5483
spec 5471 593 5484
spec 102 586 1164
mp 5457 5485 5486
mp 1923 5487 1164
mp 5409 5454 5488
mp 4739 5489 1164
mp 3976 5490 1164
mp 3982 5405 5491
mp 3981 1164 5492
intro 5493
gen 5494
mp 3978 3979 5495
intro 5496
dne 5497
mp 3964 1164 5498
intro 5499
gen 5500
mp 3961 3962 5501
intro 5502
dne 5503
mp 3944 1164 5504
intro 5505
gen 5506
mp 3926 3943 5507
intro 5508
dne 5509
mp 3924 1164 5510
intro 5511
gen 5512
mp 3891 3923 5513
intro 5514
dne 5515
intro 5516
intro 5517
intro 5518
gen 5519
gen 5520
intro 5521
gen 5522
mp 3667 3877 5523
intro 5524
intro 5525
intro 5526
intro 5527
intro 5528
gen 5529
gen 5530
gen 5531
gen 5532
gen 5533
gen 5534
gen 5535
gen 5536
gen 5537
mp 1154 3636 5538
intro 5539
mp 1157 2381 5540
intro 5541
mp 1160 1165 5542
intro 5543
mp 1163 1164 5544
= 8 223
imp 5546 89
all 5547
imp 5548 89
imp 5549 975
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 204 5554
imp 2880 5555
imp 848 5556
all 5557
all 5558
imp 985 5559
all 5560
= 169 998
imp 5562 89
all 5563
imp 5564 89
+ 1003 17
= 586 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5565 5571
imp 5572 89
imp 5573 89
imp 1213 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 204 5579
imp 1246 5580
imp 3671 5581
all 5582
all 5583
ind 985
imp 3695 89
all 5586
imp 5587 89
imp 1258 89
imp 5588 5589
imp 5590 89
spec 5577 0 1164
spec 92 0 1164
mp 5588 1164 5593
subst 1287 0 1 2832 1164
mp 1258 5594 5595
intro 5596
mp 5591 5592 5597
intro 5598
intro 5599
spec 214 1 1164
spec 213 0 5601
subst 108 5 0 1164 1164
mp 1213 5602 5603
mp 97 5604 2476
mp 191 5600 5605
intro 5606
= 665 1262
imp 5608 89
all 5609
imp 5610 89
+ 1267 112
= 586 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5611 5617
imp 5618 89
imp 1287 3186
imp 5619 5620
spec 3737 5 3763
spec 5621 0 5622
mp 1246 5623 1164
mp 3710 5624 1164
mp 2546 5607 5625
intro 5626
intro 5627
intro 5628
gen 5629
gen 5630
mp 5584 5585 5631
= 665 1030
imp 5633 89
all 5634
imp 5635 89
+ 1035 112
= 690 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5636 5642
imp 5643 89
imp 5644 89
imp 1430 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
= 8 1805
imp 5651 89
all 5652
imp 5653 89
= 224 2525
imp 5655 89
all 5656
imp 5657 89
+ 2530 127
= 738 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5658 5664
imp 5665 89
imp 5666 89
imp 5654 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
= 112 8
imp 117 89
= 128 168
imp 5675 89
all 5676
imp 5677 89
= 112 17
= 1544 226
imp 5680 89
all 5681
imp 5682 89
= 665 1733
imp 5684 89
all 5685
imp 5686 89
+ 1738 112
= 690 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5687 5693
imp 5694 89
imp 5695 89
imp 5683 5696
imp 5697 89
spec 5670 223 1164
spec 92 223 1164
mp 5683 1164 5700
subst 1856 112 17 1164 1164
mp 5695 5701 5702
intro 5703
mp 5698 5699 5704
intro 5705
intro 5706
= 127 1
imp 1532 5708
imp 1552 5709
spec 214 112 1164
spec 5710 17 5711
= 1509 246
imp 5713 89
all 5714
imp 5715 89
imp 2468 1552
imp 5716 5717
spec 1566 6 1567
spec 5718 17 5719
mp 5678 5720 1164
imp 635 89
imp 5722 2573
spec 221 17 1164
spec 5723 5 5724
mp 5674 5725 1164
mp 916 5721 5726
mp 132 5712 5727
mp 947 5728 1164
mp 5679 5707 5729
intro 5730
= 8 246
imp 5732 89
all 5733
imp 5734 89
= 1 127
refl 112
law 5737
subst 5736 112 8 1164 5738
= 1492 5
imp 5740 89
all 5741
imp 5742 89
= 3176 1
+ 51 5
= 1 168
= 168 1
spec 4063 51 4064
= 1 3176
= 3199 193
add0 5
law 5751
refl 3287
law 5753
subst 5750 2649 5 5752 5754
addS 5 0
law 5756
subst 5744 3287 6 5755 5757
refl 3184
law 5759
subst 5749 3184 6 5758 5760
subst 5747 3184 5745 5748 5761
refl 6
law 5763
subst 5746 6 5745 5762 5764
subst 5744 5745 6 5765 5748
= 25 17
imp 5767 89
all 5768
imp 5769 89
= 113 112
imp 5771 89
all 5772
imp 5773 89
= 1492 135
imp 5775 89
all 5776
imp 5777 89
imp 108 5778
imp 5774 5779
= 128 127
imp 5781 89
all 5782
imp 5783 89
+ 127 5
= 134 5785
imp 5786 89
all 5787
imp 5788 89
imp 108 5789
imp 5784 5790
all 5791
= 1509 112
imp 5793 89
all 5794
imp 5795 89
+ 225 17
+ 5797 1
= 5798 135
imp 5799 89
all 5800
imp 5801 89
imp 108 5802
imp 5796 5803
all 5804
all 5805
spec 144 5 1164
spec 5806 5 5807
spec 5792 1 5808
spec 5780 51 5809
spec 92 5 1164
mp 5770 5810 5811
= 7 1812
imp 5813 89
all 5814
imp 5815 89
+ 1817 5
= 721 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5816 5822
imp 5823 89
imp 5824 920
imp 1810 5825
= 169 690
imp 5827 89
all 5828
imp 5829 89
imp 5830 3525
all 5831
spec 5832 127 1164
spec 5826 1 5833
mp 1591 5834 1164
mp 1606 5835 1164
mp 920 5812 5836
subst 5743 3184 6 5766 5837
subst 5735 8 112 5739 5838
mp 5678 5731 5839
mp 5672 1164 5840
intro 5841
imp 3982 89
all 5843
imp 5844 89
imp 5845 5667
imp 5846 89
imp 5847 89
all 5848
= 1555 593
imp 5850 89
all 5851
imp 5852 89
= 665 1827
imp 5854 89
all 5855
imp 5856 89
+ 1832 112
= 738 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5857 5863
imp 5864 89
= 8 593
imp 5866 89
all 5867
imp 5868 89
= 169 2779
imp 5870 89
all 5871
imp 5872 89
+ 2784 17
= 745 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5873 5879
imp 5880 89
imp 5881 89
imp 5869 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 412 5887
imp 5865 5888
imp 5853 5889
imp 5448 89
all 5891
imp 5892 89
* 6 745
s 5894
= 169 5895
imp 5896 89
all 5897
imp 5898 89
* 1 5895
+ 5900 17
= 721 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5899 5906
imp 5907 89
imp 5908 89
imp 5893 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 204 5914
imp 1953 5915
imp 5409 5916
all 5917
spec 5918 5 1164
spec 5890 17 5919
= 1555 1805
imp 5921 89
all 5922
imp 5923 89
= 1806 5
imp 5925 89
all 5926
imp 5927 89
imp 5928 1563
imp 5924 5929
= 3996 17
imp 5931 89
all 5932
imp 5933 89
= 3996 5
imp 5935 89
all 5936
imp 5937 89
imp 108 5938
imp 5934 5939
all 5940
spec 125 127 1164
spec 5941 223 5942
spec 5930 225 5943
spec 102 127 1164
mp 1543 5944 5945
mp 1591 5946 1164
mp 1513 5920 5947
mp 1730 5948 1164
mp 117 5949 1164
= 8 1918
imp 5951 89
all 5952
imp 5953 89
= 1544 2779
imp 5955 89
all 5956
imp 5957 89
+ 2784 225
= 745 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5958 5964
imp 5965 89
imp 5966 89
imp 5954 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
spec 5970 1 1164
imp 5427 89
all 5974
imp 5975 89
imp 5938 108
imp 5976 5977
spec 125 1 1164
spec 124 225 5979
spec 5978 226 5980
mp 5845 5981 1164
spec 102 225 1164
mp 5924 5982 5983
mp 5654 1164 5984
mp 5666 5985 1164
intro 5986
mp 5669 5973 5987
intro 5988
intro 5989
mp 5666 1164 1164
intro 5991
intro 5992
mp 5846 1164 5993
intro 5994
dne 5995
mp 5666 5990 5996
intro 5997
mp 5845 1164 1164
intro 5999
intro 6000
mp 5846 1164 6001
intro 6002
dne 6003
mp 5845 5998 6004
intro 6005
mp 5847 6006 1164
mp 5972 1164 6007
intro 6008
gen 6009
mp 5849 5950 6010
intro 6011
dne 6012
mp 5672 1164 6013
intro 6014
mp 5674 5842 6015
intro 6016
dne 6017
intro 6018
s 18
+ 6020 1
= 6021 1733
imp 6022 89
all 6023
imp 6024 89
+ 1738 18
= 690 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6025 6031
imp 6032 89
= 224 1733
imp 6034 89
all 6035
imp 6036 89
+ 1738 127
= 690 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6037 6043
imp 6044 89
= 1544 1843
imp 6046 89
all 6047
imp 6048 89
+ 1848 225
= 738 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6049 6055
imp 6056 89
imp 1856 5708
imp 6057 6058
= 169 1956
imp 6060 89
all 6061
imp 6062 89
+ 1961 17
= 745 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6063 6069
imp 6070 89
imp 1969 104
imp 6071 6072
all 6073
spec 2737 223 2758
spec 6074 112 6075
spec 6059 8 6076
mp 6045 6077 1164
= 169 1812
imp 6079 89
all 6080
imp 6081 89
+ 1817 17
= 721 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6082 6088
imp 6089 89
= 7 1827
imp 6091 89
all 6092
imp 6093 89
+ 1832 5
= 738 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6101 89
= 757 1843
imp 6103 89
all 6104
imp 6105 89
+ 1848 755
= 738 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6106 6112
imp 6113 89
imp 6102 6114
imp 6090 6115
imp 1810 6116
= 169 1925
imp 6118 89
all 6119
imp 6120 89
+ 1930 17
= 728 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6121 6127
imp 6128 89
= 757 1956
imp 6130 89
all 6131
imp 6132 89
+ 1961 755
= 745 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 6133 6139
imp 6140 89
imp 3976 6141
imp 6129 6142
imp 1923 6143
all 6144
spec 1705 127 1164
spec 6145 1 6146
spec 6117 5 6147
mp 1591 6148 1164
mp 1606 6149 1164
mp 1730 6150 1164
mp 6033 6078 6151
mp 5673 6019 6152
mp 5672 1164 6153
intro 6154
gen 6155
mp 3926 3943 6156
intro 6157
dne 6158
mp 5650 1164 6159
intro 6160
gen 6161
mp 1404 1421 6162
intro 6163
dne 6164
intro 6165
intro 6166
intro 6167
gen 6168
gen 6169
intro 6170
gen 6171
mp 5561 5632 6172
intro 6173
intro 6174
intro 6175
gen 6176
gen 6177
gen 6178
gen 6179
gen 6180
mp 994 5545 6181
intro 6182
intro 6183
mp 943 6184 2380
intro 6185
s 1435
+ 6187 1
= 6188 816
imp 6189 89
all 6190
imp 6191 89
+ 821 1435
= 593 6193
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 6192 6198
imp 6199 89
= 169 1733
imp 6201 89
all 6202
imp 6203 89
+ 1738 17
= 690 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6204 6210
imp 6211 89
imp 1746 104
imp 6212 6213
= 169 1843
imp 6215 89
all 6216
imp 6217 89
+ 1848 17
= 738 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6218 6224
imp 6225 89
imp 1856 104
imp 6226 6227
all 6228
imp 754 104
imp 1134 6230
all 6231
all 6232
= 721 314
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 312 6238
imp 6239 89
= 721 326
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 325 6245
imp 6246 89
imp 6247 104
imp 6240 6248
all 6249
all 6250
all 6251
spec 339 586 1164
spec 6252 225 6253
spec 6233 246 6254
spec 6229 1 6255
spec 6214 755 6256
mp 829 6257 1164
= 224 1593
imp 6259 89
all 6260
imp 6261 89
+ 1598 127
= 745 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6262 6268
imp 6269 89
s 4265
+ 6271 1
= 6272 1733
imp 6273 89
all 6274
imp 6275 89
+ 1738 4265
= 690 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6276 6282
imp 6283 89
imp 1528 6284
imp 6270 6285
imp 1591 6286
all 6117
spec 778 112 1164
spec 6288 17 6289
spec 6287 5 6290
mp 783 6291 1164
mp 798 6292 1164
mp 813 6293 1164
mp 6200 6258 6294
intro 6295
intro 6296
intro 6297
intro 6298
intro 6299
gen 6300
gen 6301
gen 6302
gen 6303
gen 6304
gen 6305
gen 6306
gen 6307
gen 6308
mp 844 6186 6309
intro 6310
imp 457 416
imp 377 6312
all 6313
= 5798 5
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6314 6319
imp 6320 89
imp 6321 89
imp 377 6322
imp 6323 89
imp 6324 89
all 6325
+ 586 112
+ 6327 1
= 6328 5
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 419 6333
imp 6334 89
imp 6335 89
imp 377 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
spec 429 113 1164
spec 6341 5 6342
* 226 5
s 6344
= 224 6345
imp 6346 89
all 6347
imp 6348 89
* 1 6345
+ 6350 127
= 17 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6349 6356
imp 6357 89
imp 1369 292
imp 1612 6359
all 6360
all 6361
imp 6362 89
imp 6358 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 699 650
imp 683 6372
all 6373
all 6374
imp 6375 89
all 6376
imp 1532 416
imp 377 6378
all 6379
imp 1369 650
imp 1612 6381
all 6382
all 6383
imp 6384 89
all 6385
imp 6386 89
imp 1563 6387
imp 6380 6388
imp 377 6389
imp 3456 650
imp 585 6391
all 6392
all 6393
imp 6394 89
all 6395
imp 6396 89
imp 5938 6397
imp 419 6398
imp 377 6399
all 6400
= 721 595
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 592 6406
imp 6407 89
imp 6408 650
imp 585 6409
all 6410
all 6411
imp 6412 89
all 6413
imp 6414 89
imp 5469 6415
imp 419 6416
imp 377 6417
all 6418
all 6419
spec 663 127 1164
spec 6420 112 6421
spec 6401 17 6422
spec 6390 1 6423
mp 377 6424 1164
mp 6314 6425 1164
= 1509 5797
imp 6427 89
all 6428
imp 6429 89
= 1555 6327
imp 6431 89
all 6432
imp 6433 89
imp 6332 1563
imp 6434 6435
spec 5941 5785 5942
spec 6436 1 6437
= 5785 5785
spec 6428 5 1164
refl 5785
law 6441
mp 6439 6440 6442
intro 6443
mp 6430 6438 6444
mp 6318 6445 1164
mp 1552 6426 6446
* 1805 5
s 6448
= 1544 6449
imp 6450 89
all 6451
imp 6452 89
* 1 6449
+ 6454 225
= 17 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
imp 3456 292
imp 5830 6463
all 6464
all 6465
imp 6466 89
imp 6462 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
* 226 112
s 6476
= 224 6477
imp 6478 89
all 6479
imp 6480 89
* 1 6477
+ 6482 127
= 5 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
= 7 470
imp 6491 89
all 6492
imp 6493 89
* 1 470
+ 6495 5
= 127 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6494 6501
imp 6502 89
= 112 6496
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6494 6508
imp 6509 89
imp 6503 6510
imp 1612 6511
all 6512
all 6513
imp 6514 89
imp 6490 6515
imp 6516 89
imp 6517 89
all 6518
imp 1532 505
imp 377 6520
all 6521
imp 5845 571
imp 377 6523
all 6524
* 1805 127
s 6526
= 169 6527
imp 6528 89
all 6529
imp 6530 89
* 1 6527
+ 6532 17
= 5 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6531 6538
imp 6539 89
= 225 595
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 592 6545
imp 6546 89
imp 6547 609
imp 5830 6548
all 6549
all 6550
imp 6551 89
imp 6540 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 412 6557
imp 6525 6558
imp 567 6559
imp 412 461
imp 377 6561
all 6562
= 5 952
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 951 6568
imp 6569 89
= 586 692
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 689 6575
imp 6576 89
= 112 692
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 689 6582
imp 6583 89
imp 6577 6584
imp 585 6585
all 6586
all 6587
imp 6588 89
imp 6570 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 457 6594
imp 6563 6595
imp 453 6596
all 6597
spec 625 1 1164
spec 624 5 6599
spec 6598 112 6600
spec 6560 17 6601
mp 373 6602 1164
mp 6522 6603 1164
= 6328 17
imp 6605 89
all 6606
imp 6607 89
= 113 6327
imp 6609 89
all 6610
imp 6611 89
+ 593 127
= 128 6613
imp 6614 89
all 6615
imp 6616 89
+ 6613 1
= 6618 5
imp 6619 89
all 6620
imp 6621 89
imp 6622 635
imp 6617 6623
spec 3422 5797 3423
spec 6624 5 6625
+ 17 225
= 6627 5797
spec 6610 225 1164
spec 3191 225 3192
mp 6628 6629 6630
intro 6631
mp 6612 6626 6632
mp 6608 6633 1164
mp 117 6604 6634
* 1918 5
s 6636
= 1806 6637
imp 6638 89
all 6639
imp 6640 89
* 1 6637
+ 6642 586
= 17 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6641 6648
imp 6649 89
= 169 738
imp 6651 89
all 6652
imp 6653 89
imp 1627 292
imp 6654 6655
all 6656
all 6657
imp 6658 89
imp 6650 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
spec 6665 1 1164
imp 1369 6510
imp 1612 6669
all 6670
all 6671
imp 6672 89
imp 6490 6673
imp 6674 89
spec 6470 17 1164
mp 6490 1164 1164
= 225 1310
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 1309 6682
imp 6683 89
= 127 1310
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 1309 6689
imp 6690 89
imp 6684 6691
imp 720 6692
= 225 692
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 689 6698
imp 6699 89
imp 6577 6700
imp 6654 6701
all 6702
spec 6703 5 1164
spec 6693 1 6704
mp 1612 6705 1164
imp 754 6684
imp 720 6707
imp 1627 6577
imp 6654 6709
all 6710
spec 6711 5 1164
spec 6708 1 6712
mp 1612 6713 1164
mp 1369 6714 1164
mp 6503 6706 6715
intro 6716
intro 6717
gen 6718
gen 6719
mp 6672 6677 6720
intro 6721
mp 6675 6676 6722
intro 6723
mp 6472 6668 6724
intro 6725
intro 6726
mp 6514 1164 1164
intro 6728
intro 6729
mp 6516 1164 6730
intro 6731
dne 6732
mp 6514 6727 6733
intro 6734
intro 6677
intro 6736
mp 6516 1164 6737
intro 6738
dne 6739
mp 6490 6735 6740
intro 6741
mp 6517 6742 1164
mp 6667 1164 6743
intro 6744
gen 6745
mp 6519 6635 6746
intro 6747
dne 6748
mp 6475 1164 6749
intro 6750
gen 6751
mp 6377 6447 6752
intro 6753
dne 6754
intro 6755
mp 6318 1164 1164
intro 6757
intro 6758
mp 6320 1164 6759
intro 6760
dne 6761
mp 6318 6756 6762
intro 6763
mp 6314 1164 1164
intro 6765
intro 6766
mp 6320 1164 6767
intro 6768
dne 6769
mp 6314 6764 6770
intro 6771
mp 6321 1164 1164
intro 6773
intro 6774
mp 6323 1164 6775
intro 6776
dne 6777
mp 6321 6772 6778
intro 6779
mp 377 1164 1164
intro 6781
intro 6782
mp 6323 1164 6783
intro 6784
dne 6785
mp 377 6780 6786
intro 6787
mp 6324 6788 1164
mp 6371 1164 6789
intro 6790
gen 6791
mp 6326 6343 6792
intro 6793
dne 6794
gen 6795
gen 6796
gen 6797
gen 6798
mp 716 6311 6799
intro 6800
= 169 127
imp 6802 89
all 6803
imp 6804 89
imp 699 6510
imp 6805 6806
all 6807
all 6808
imp 6809 89
all 6810
imp 6811 89
imp 412 6812
all 6813
spec 6813 5 1164
mp 5770 6815 5811
intro 6816
= 169 223
imp 6818 89
all 6819
imp 6820 89
imp 6821 6806
all 6822
all 6823
imp 6824 89
all 6825
imp 6826 89
imp 512 6827
imp 6813 6828
all 6829
imp 2458 651
all 6831
all 6832
imp 6833 89
all 6834
imp 6835 89
imp 1194 6836
ind 6813
= 586 6496
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6494 6843
imp 6844 89
= 0 285
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 283 6850
imp 6851 89
imp 6845 6852
imp 2458 6853
all 6854
all 6855
spec 6834 0 1164
= 169 17
imp 6858 89
all 6859
imp 6860 89
spec 181 5 1164
= 665 0
imp 6863 89
all 6864
imp 6865 89
imp 97 2468
imp 6866 6867
= 224 17
imp 6869 89
all 6870
imp 6871 89
imp 108 2634
imp 6872 6873
all 6874
spec 125 6 1164
spec 6875 0 6876
spec 6868 5 6877
mp 2458 6878 1164
spec 97 5 1164
mp 1194 6879 6880
mp 6861 6862 6881
intro 6882
dne 6883
intro 6884
intro 6885
gen 6886
gen 6887
mp 6856 6857 6888
intro 6889
intro 6890
mp 6837 6838 6891
mp 412 1164 1164
= 169 226
imp 6894 89
all 6895
imp 6896 89
imp 1369 609
imp 6897 6898
all 6899
all 6900
imp 6901 89
all 6902
imp 6903 89
imp 1317 89
all 6905
spec 1407 5 1420
= 169 1805
imp 6908 89
all 6909
imp 6910 89
imp 3456 6584
imp 6911 6912
all 6913
all 6914
imp 6915 89
all 6916
imp 6917 89
* 223 225
s 6919
= 169 6920
imp 6921 89
all 6922
imp 6923 89
* 1 6920
+ 6925 17
= 5 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6924 6931
imp 6932 89
imp 6700 6584
imp 683 6934
all 6935
all 6936
imp 6937 89
imp 6933 6938
imp 6939 89
imp 6940 89
all 6941
= 341 225
imp 6943 89
all 6944
imp 6945 89
= 59 586
imp 6947 89
all 6948
imp 6949 89
imp 1532 6950
imp 377 6951
all 6952
* 226 586
s 6954
= 169 6955
imp 6956 89
all 6957
imp 6958 89
* 1 6955
+ 6960 17
= 5 6961
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
imp 6959 6966
imp 6967 89
= 586 1362
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 1360 6973
imp 6974 89
= 112 1362
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 1360 6980
imp 6981 89
imp 6975 6982
imp 1612 6983
all 6984
all 6985
imp 6986 89
imp 6968 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 1532 6992
imp 6953 6993
imp 6946 6994
= 341 586
imp 6996 89
all 6997
imp 6998 89
= 59 593
imp 7000 89
all 7001
imp 7002 89
imp 412 7003
imp 377 7004
all 7005
= 5 856
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 854 7011
imp 7012 89
= 593 3449
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 3447 7018
imp 7019 89
= 112 3449
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 3447 7025
imp 7026 89
imp 7020 7027
imp 585 7028
all 7029
all 7030
imp 7031 89
imp 7013 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 5845 7037
imp 7006 7038
imp 6999 7039
all 7040
= 690 595
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 592 7046
imp 7047 89
imp 7048 609
imp 585 7049
all 7050
all 7051
imp 7052 89
imp 581 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 412 7058
imp 574 7059
imp 567 7060
all 7061
all 7062
spec 625 5 1164
spec 7063 112 7064
spec 7041 17 7065
spec 6995 1 7066
mp 453 7067 1164
imp 5869 6950
imp 377 7069
spec 7070 1 1164
mp 377 7071 1164
= 128 586
imp 7073 89
all 7074
imp 7075 89
imp 1552 108
imp 1480 7077
spec 124 112 5979
spec 7078 225 7079
mp 457 7080 1164
mp 7076 7081 1164
mp 5845 7072 7082
intro 7083
intro 7084
gen 7085
mp 464 7068 7086
= 3996 127
imp 7088 89
all 7089
imp 7090 89
= 25 690
imp 7092 89
all 7093
imp 7094 89
imp 5469 108
imp 7095 7096
spec 124 586 5979
spec 7097 112 7098
* 223 593
s 7100
= 7 7101
imp 7102 89
all 7103
imp 7104 89
* 1 7101
+ 7106 5
= 690 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7105 7112
imp 7113 89
imp 7114 5893
= 8 738
imp 7116 89
all 7117
imp 7118 89
imp 1369 7119
all 7120
= 8 745
imp 7122 89
all 7123
imp 7124 89
imp 1379 7125
all 7126
all 7127
spec 630 586 1164
spec 7128 225 7129
spec 7121 17 7130
spec 7115 1 7131
mp 1317 7132 1164
mp 5869 7099 7133
mp 7091 7134 1164
mp 457 7087 7135
= 169 1918
imp 7137 89
all 7138
imp 7139 89
imp 1627 6982
imp 7140 7141
all 7142
all 7143
imp 7144 89
all 7145
imp 7146 89
spec 7145 1 1164
= 5 225
imp 7149 89
= 586 2892
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 2890 7155
imp 7156 89
= 127 2892
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 2890 7162
imp 7163 89
imp 7157 7164
imp 2884 7165
= 225 3449
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 3447 7171
imp 7172 89
imp 7020 7173
imp 5830 7174
all 7175
spec 7176 5 1164
spec 7166 1 7177
mp 683 7178 1164
imp 1685 7157
imp 2884 7180
imp 3524 7020
imp 5830 7182
all 7183
spec 7184 5 1164
spec 7181 1 7185
mp 683 7186 1164
mp 3456 7187 1164
mp 6700 7179 7188
intro 7189
imp 3186 89
imp 7191 2468
imp 121 7192
spec 210 5 1164
spec 7193 225 7194
= 665 6
imp 7196 89
all 7197
imp 7198 89
imp 7199 121
spec 400 5 1164
spec 7200 225 7201
mp 6911 7202 1164
mp 3438 7195 7203
mp 7150 7204 1164
mp 683 7190 7205
mp 6584 1164 7206
intro 7207
= 169 2525
imp 7209 89
all 7210
imp 7211 89
+ 2530 17
= 127 7213
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
imp 7212 7218
imp 7219 89
subst 2569 5 225 1164 2652
* 1805 738
s 7222
= 7 7223
imp 7224 89
all 7225
imp 7226 89
* 1 7223
+ 7228 5
= 745 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7227 7234
imp 7235 89
* 1918 690
s 7237
= 7 7238
imp 7239 89
all 7240
imp 7241 89
* 1 7238
+ 7243 5
= 127 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7242 7249
imp 7250 89
= 224 7223
imp 7252 89
all 7253
imp 7254 89
+ 7228 127
= 745 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7255 7261
imp 7262 89
* 1918 745
s 7264
= 1544 7265
imp 7266 89
all 7267
imp 7268 89
* 1 7265
+ 7270 225
= 721 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7269 7276
imp 7277 89
= 7 7265
imp 7279 89
all 7280
imp 7281 89
+ 7270 5
= 721 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7282 7288
imp 7289 89
imp 7290 5708
imp 7278 7291
* 4148 721
s 7293
= 169 7294
imp 7295 89
all 7296
imp 7297 89
* 1 7294
+ 7299 17
= 728 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7298 7305
imp 7306 89
= 7 7294
imp 7308 89
all 7309
imp 7310 89
+ 7299 5
= 728 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7311 7317
imp 7318 89
imp 7319 104
imp 7307 7320
all 7321
imp 1896 104
imp 1670 7323
all 7324
all 7325
= 1762 314
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 312 7331
imp 7332 89
= 1762 326
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 325 7338
imp 7339 89
imp 7340 104
imp 7333 7341
all 7342
all 7343
all 7344
spec 339 738 1164
spec 7345 690 7346
spec 7326 225 7347
spec 7322 112 7348
spec 7292 1 7349
mp 7263 7350 1164
mp 7236 7351 1164
subst 7251 112 1 7352 1164
intro 7353
subst 4121 225 5 7221 4123
subst 5908 5 225 7355 1164
mp 7236 7354 7356
subst 7220 225 5 7221 7357
mp 6584 1164 7358
intro 7359
mp 7150 7208 7360
intro 7361
dne 7362
intro 7363
intro 7364
gen 7365
gen 7366
mp 6915 7148 7367
intro 7368
intro 7369
mp 6937 1164 1164
intro 7371
intro 7372
mp 6939 1164 7373
intro 7374
dne 7375
mp 6937 7370 7376
intro 7377
mp 6933 1164 1164
intro 7379
intro 7380
mp 6939 1164 7381
intro 7382
dne 7383
mp 6933 7378 7384
intro 7385
mp 6940 7386 1164
mp 7147 1164 7387
intro 7388
gen 7389
mp 6942 7136 7390
intro 7391
dne 7392
mp 6918 1164 7393
intro 7394
gen 7395
mp 6906 6907 7396
intro 7397
dne 7398
mp 6904 1164 7399
intro 7400
gen 7401
mp 6811 6893 7402
intro 7403
dne 7404
intro 7405
= 25 168
imp 7407 89
all 7408
imp 7409 89
imp 186 108
imp 7410 7411
spec 124 193 5979
spec 7412 17 7413
spec 102 1 1164
mp 102 7414 7415
mp 512 7416 1164
mp 412 7406 7417
intro 7418
intro 7419
gen 7420
mp 6830 6892 7421
mp 6814 6817 7422
intro 7423
intro 7424
intro 7425
gen 7426
gen 7427
gen 7428
gen 7429
mp 664 6801 7430
intro 7431
mp 289 1164 1164
intro 7433
intro 7434
mp 291 1164 7435
intro 7436
dne 7437
+ 5 284
= 7439 127
spec 1478 284 1164
* 5 308
+ 17 7442
= 7443 1
subst 4126 127 285 1164 4128
spec 4063 284 4064
subst 7444 285 127 7445 7446
mp 7440 7441 7447
intro 7448
mp 1480 1164 7449
intro 7450
gen 7451
mp 288 7438 7452
intro 7453
dne 7454
intro 7455
gen 7456
gen 7457
gen 7458
gen 7459
mp 631 7432 7460
intro 7461
* 998 1
* 6920 17
s 7464
= 7463 7465
imp 7466 89
all 7467
imp 7468 89
imp 2573 7469
all 7470
imp 7471 89
all 7472
imp 204 461
imp 377 7474
all 7475
* 961 1
* 1292 17
s 7478
= 7477 7479
imp 7480 89
all 7481
imp 7482 89
imp 512 7483
all 7484
imp 7485 89
all 7486
imp 7487 89
imp 7476 7488
imp 453 7489
spec 529 17 1164
spec 7490 5 7491
mp 567 7492 1164
mp 574 7493 1164
= 665 6920
imp 7495 89
all 7496
imp 7497 89
+ 6925 112
= 5 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7498 7504
imp 7505 89
imp 699 6584
imp 683 7507
all 7508
all 7509
imp 7510 89
imp 7506 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
* 308 5
s 7517
* 307 225
+ 7519 17
* 7518 7520
+ 225 7521
= 7522 314
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 312 7527
imp 7528 89
* 6955 112
s 7530
* 6954 593
+ 7532 127
* 7531 7533
+ 593 7534
= 7535 595
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 592 7540
imp 7541 89
imp 602 7542
imp 585 7543
all 7544
all 7545
imp 7546 89
imp 7529 7547
imp 7548 89
s 293
* 278 127
+ 7551 5
* 7550 7552
+ 127 7553
spec 7514 7554 1164
= 25 307
imp 7556 89
all 7557
imp 7558 89
imp 121 7199
spec 175 5 1164
spec 7560 278 7561
= 128 307
imp 7563 89
all 7564
imp 7565 89
= 25 127
imp 7567 89
all 7568
imp 7569 89
= 113 225
imp 7571 89
all 7572
imp 7573 89
imp 1552 121
imp 7574 7575
= 128 17
imp 7577 89
all 7578
imp 7579 89
imp 108 635
imp 7580 7581
all 7582
spec 125 5 1164
spec 7583 112 7584
spec 7576 278 7585
mp 7570 7586 1164
+ 1232 1
= 7588 307
imp 7589 89
all 7590
imp 7591 89
= 128 1232
imp 7593 89
all 7594
imp 7595 89
= 1509 1261
imp 7597 89
all 7598
imp 7599 89
+ 1261 1
= 7601 5
imp 7602 89
all 7603
imp 7604 89
imp 7605 1552
imp 7600 7606
spec 1566 1195 1567
spec 7607 278 7608
= 112 1195
imp 5708 1552
spec 110 112 1164
spec 7611 1195 7612
= 1 1232
spec 56 112 1164
refl 1195
law 7616
subst 7614 1195 112 7615 7617
mp 7610 7613 7618
mp 7596 7609 7619
= 341 246
imp 7621 89
all 7622
imp 7623 89
= 341 223
imp 7625 89
all 7626
imp 7627 89
= 7601 231
imp 7629 89
all 7630
imp 7631 89
imp 1552 7632
imp 7628 7633
= 341 226
imp 7635 89
all 7636
imp 7637 89
+ 898 1
= 7639 6344
imp 7640 89
all 7641
imp 7642 89
imp 108 7643
imp 7638 7644
all 7645
= 7639 148
imp 7647 89
all 7648
imp 7649 89
imp 108 7650
imp 567 7651
all 7652
all 7653
spec 157 51 1164
spec 7654 168 7655
spec 7646 112 7656
spec 7634 112 7657
spec 345 17 1164
mp 7624 7658 7659
spec 92 112 1164
mp 5784 7660 7661
mp 7592 7620 7662
mp 7566 7587 7663
mp 7559 7562 7664
mp 312 1164 7665
* 1 7552
+ 7667 127
* 7668 279
+ 7669 5
= 7554 7670
spec 7524 7668 1164
s 544
* 7673 7520
+ 225 7674
* 1 7520
+ 7676 225
* 7677 308
+ 7678 17
= 7675 7679
* 6920 1
s 7681
* 6919 586
+ 7683 5
* 7682 7684
+ 586 7685
* 1 7684
+ 7687 586
* 7688 6920
+ 7689 5
= 7686 7690
all 7691
* 6955 1
s 7693
* 6954 17
+ 7695 5
* 7694 7696
+ 17 7697
* 1 7696
+ 7699 17
* 7700 6955
+ 7701 5
= 7698 7702
all 7703
all 7704
spec 542 278 1164
spec 7705 127 7706
spec 7692 5 7707
spec 7680 1 7708
mp 7671 7672 7709
intro 7710
mp 7526 7666 7711
intro 7712
mp 7529 1164 7713
* 588 1
= 7715 7534
imp 7716 89
all 7717
imp 7718 89
* 850 1
= 7720 5
imp 7721 89
all 7722
imp 7723 89
+ 690 5
= 7725 856
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 854 7730
imp 7731 89
imp 7724 7732
imp 863 7733
+ 7683 112
* 7465 7735
* 785 1
= 7737 5
imp 7738 89
all 7739
imp 7740 89
+ 738 5
= 7742 1580
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 1579 7747
imp 7748 89
imp 7741 7749
imp 1587 7750
all 7751
* 740 1
= 7753 5
imp 7754 89
all 7755
imp 7756 89
+ 745 5
= 7758 1127
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 1126 7763
imp 7764 89
imp 7757 7765
imp 1134 7766
all 7767
all 7768
+ 721 5
= 7770 314
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 312 7775
imp 7776 89
imp 548 7777
imp 6240 7778
all 7779
all 7780
all 7781
spec 562 586 1164
spec 7782 225 7783
spec 7769 5 7784
spec 7752 1 7785
spec 7734 7736 7786
mp 602 7787 1164
= 7715 7531
imp 7789 89
all 7790
imp 7791 89
* 1805 593
s 7793
* 7794 127
s 7795
= 7720 7796
imp 7797 89
all 7798
imp 7799 89
* 7796 5
= 7720 7801
imp 7802 89
all 7803
imp 7804 89
imp 7800 7805
= 7737 17
imp 7807 89
all 7808
imp 7809 89
= 7737 69
imp 7811 89
all 7812
imp 7813 89
imp 7810 7814
all 7815
spec 397 998 1164
spec 7816 7465 7817
spec 7806 7735 7818
= 7 586
imp 7820 89
all 7821
imp 7822 89
* 1030 1
= 7824 7796
imp 7825 89
all 7826
imp 7827 89
imp 7823 7828
spec 7829 5 1164
mp 585 7830 1164
mp 7792 7819 7831
mp 7719 7788 7832
intro 7833
intro 7834
gen 7835
gen 7836
mp 7546 7714 7837
intro 7838
mp 7549 7555 7839
intro 7840
mp 7516 1164 7841
intro 7842
gen 7843
mp 7473 7494 7844
intro 7845
dne 7846
intro 7847
intro 7848
intro 7849
gen 7850
gen 7851
gen 7852
gen 7853
mp 626 7462 7854
intro 7855
mp 312 1164 1164
intro 7857
intro 7858
mp 320 1164 7859
intro 7860
dne 7861
mp 312 1164 7862
mp 318 1164 1164
intro 7864
intro 7865
mp 320 1164 7866
intro 7867
dne 7868
+ 586 17
= 7870 7499
imp 7871 89
all 7872
imp 7873 89
= 7681 17
imp 7875 89
all 7876
+ 593 112
+ 6960 127
= 7878 7879
imp 7880 89
all 7881
imp 7882 89
* 8 6920
+ 7884 112
= 7870 7885
spec 7881 8 1164
* 18 6955
+ 7888 127
= 3190 7889
* 5 6920
+ 7891 112
= 1 593
refl 586
law 7894
subst 7893 586 7892 1164 7895
* 17 6955
+ 7897 127
+ 7898 1
= 7899 7889
* 6955 5
= 1 7901
refl 7681
law 7903
subst 7902 7681 17 1164 7904
subst 1431 17 7681 7905 1433
+ 7898 7901
= 7907 1
* 127 225
* 1 7909
* 1 225
* 5 7909
* 5 225
+ 7913 112
+ 7912 7914
+ 5 7915
+ 7911 7916
+ 7910 7917
+ 1 7918
= 1 7889
= 7889 1
+ 7912 7913
+ 5 7922
+ 7911 7923
+ 7910 7924
+ 1 7925
+ 7926 112
* 225 586
* 5 7928
* 5 586
* 17 7928
* 17 586
+ 7931 7932
+ 17 7933
+ 7930 7934
+ 7929 7935
+ 5 7936
+ 7937 127
= 7938 1
+ 7925 112
+ 1 7940
+ 7936 127
+ 5 7942
= 7943 8
= 7942 1
+ 7924 112
+ 7910 7946
+ 7935 127
+ 7929 7948
+ 7929 1
= 7949 7950
= 7948 1
+ 7923 112
+ 7911 7953
+ 7934 127
+ 7930 7955
+ 7930 1
= 7956 7957
= 7955 1
+ 7922 112
+ 5 7960
+ 7933 127
+ 17 7962
= 7963 25
+ 7933 1
+ 7932 1
+ 7931 7966
= 7965 7967
* 586 593
* 112 7969
+ 7970 5
+ 7971 1
+ 7970 8
= 7972 7973
all 7974
spec 23 7912 1164
spec 7975 7913 7976
spec 7968 112 7977
refl 7961
law 7979
subst 7964 7960 7915 7978 7980
+ 7934 1
+ 17 7965
= 7982 7983
spec 4111 7922 4112
spec 7984 112 7985
subst 7959 7961 7916 7981 7986
refl 7954
law 7988
subst 7958 7953 7916 7987 7989
+ 7935 1
+ 7930 7982
= 7991 7992
* 17 593
+ 7994 5
+ 7995 1
+ 7994 8
= 7996 7997
all 7998
spec 23 7911 1164
spec 7999 7923 8000
spec 7993 112 8001
subst 7952 7954 7917 7990 8002
refl 7947
law 8004
subst 7951 7946 7917 8003 8005
+ 7936 1
+ 7929 7991
= 8007 8008
* 17 7969
+ 8010 5
+ 8011 1
+ 8010 8
= 8012 8013
all 8014
spec 23 7910 1164
spec 8015 7924 8016
spec 8009 112 8017
subst 7945 7947 7918 8006 8018
refl 7941
law 8020
subst 7944 7940 7918 8019 8021
+ 7937 1
+ 5 8007
= 8023 8024
spec 22 7925 4052
spec 8025 112 8026
subst 7939 7941 7919 8022 8027
= 7889 1447
= 7888 1
+ 7909 225
+ 51 8031
* 13 8032
+ 7928 586
+ 51 8034
* 755 8035
= 8036 1
+ 7910 7911
+ 1 8038
+ 8039 7923
+ 7929 7930
+ 5 8041
+ 8042 7934
= 8043 1
+ 8038 7923
+ 1 8045
+ 8041 7934
+ 5 8047
= 8048 8
+ 8041 1
+ 7929 7957
= 8050 8051
spec 8015 7911 8016
spec 8052 7923 8053
refl 8046
law 8055
subst 8049 8045 7925 8054 8056
+ 8042 1
+ 5 8050
= 8058 8059
spec 22 8038 4052
spec 8060 7923 8061
subst 8044 8046 7926 8057 8062
* 1 8032
* 5 8032
+ 8064 8065
* 5 8035
* 17 8035
+ 8067 8068
= 8069 1
+ 8039 8065
+ 8042 8068
= 8072 8058
= 8068 1
* 5 51
* 5 8031
+ 8075 8076
* 17 51
* 17 8034
+ 8078 8079
= 8080 1
+ 5 8076
+ 17 8079
= 8083 25
+ 7928 1
* 17 8085
+ 7931 70
= 8086 8087
* 112 8
+ 148 386
= 8089 8090
all 8091
spec 74 5 1164
spec 8092 7909 8093
spec 8088 225 8094
refl 8082
law 8096
subst 8084 8076 7922 8095 8097
+ 1 8079
= 8080 8099
spec 53 5 1164
refl 8077
law 8102
subst 8100 8075 5 8101 8103
subst 8081 8082 7923 8098 8104
* 17 341
+ 8078 70
= 8106 8107
spec 8092 51 8093
spec 8108 8031 8109
subst 8074 8077 7923 8105 8110
refl 8071
law 8112
subst 8073 8065 7923 8111 8113
+ 1 8068
= 8069 8115
= 8067 1
* 1 8031
+ 52 8118
* 5 8034
+ 8075 8120
= 8121 1
+ 1 8118
+ 5 8120
= 8124 8
* 5 8085
+ 7929 59
= 8126 8127
spec 74 1 1164
spec 73 7909 8129
spec 8128 225 8130
refl 8123
law 8132
subst 8125 8118 8038 8131 8133
+ 1 8120
= 8121 8135
spec 53 1 1164
refl 8119
law 8138
subst 8136 52 1 8137 8139
subst 8122 8123 8039 8134 8140
* 5 341
+ 8075 59
= 8142 8143
spec 73 51 8129
spec 8144 8031 8145
subst 8117 8119 8039 8141 8146
refl 8066
law 8148
subst 8116 8064 8039 8147 8149
subst 8070 8071 8040 8114 8150
* 755 1
+ 59 70
= 8152 8153
spec 80 1 1164
spec 79 5 8155
spec 8154 8032 8156
subst 8037 8066 8040 8151 8157
subst 8037 8040 7926 8063 8158
* 13 6920
* 755 6955
= 8161 8152
= 6955 1
+ 8031 51
+ 8034 51
= 8165 1
+ 51 225
+ 7909 8167
+ 7928 341
+ 51 8085
= 8169 8170
+ 7969 8
+ 7969 1
+ 5 8173
= 8172 8174
all 8175
spec 34 7909 1164
spec 8176 51 8177
spec 8171 225 8178
+ 225 51
+ 7909 8180
+ 7928 4007
= 8182 8085
+ 1 586
= 1555 8184
spec 15 225 1164
spec 8185 51 8186
refl 8181
law 8188
subst 8183 8180 8167 8187 8189
+ 8034 1
+ 7928 1555
= 8191 8192
+ 7969 5
+ 8194 1
= 8195 8172
all 8196
spec 23 7909 1164
spec 8197 225 8198
spec 8193 51 8199
subst 8166 8181 8168 8190 8200
subst 8166 8168 8032 8179 8201
s 8031
= 1 8165
+ 8031 0
s 8205
+ 8034 0
s 8207
= 8208 193
add0 8031
law 8210
refl 8206
law 8212
subst 8209 8205 8031 8211 8213
addS 8031 0
law 8215
subst 8166 8206 8203 8214 8216
refl 8164
law 8218
subst 8204 8164 8203 8217 8219
= 6955 193
= 6954 1
+ 51 127
* 8223 225
* 8167 586
= 8225 1
+ 225 7909
spec 8185 7909 8186
+ 1261 7909
+ 1090 7928
+ 1 7928
= 8230 8231
spec 56 225 1164
refl 8229
law 8234
subst 8232 1261 225 8233 8235
* 8167 1
* 225 1
+ 55 8238
= 8237 8239
* 5745 1
+ 55 59
= 8241 8242
all 8243
spec 80 51 1164
spec 8244 127 8245
spec 8240 225 8246
subst 8226 8229 8227 8236 8247
subst 8226 8227 8031 8228 8248
* 1 586
= 6954 8250
= 226 1
= 1509 4119
spec 15 127 1164
spec 8253 51 8254
= 1 8180
= 8180 1
+ 225 0
s 8258
= 8259 193
add0 127
law 8261
refl 1455
law 8263
subst 8260 1454 127 8262 8264
addS 127 0
law 8266
subst 8257 1455 223 8265 8267
refl 1442
law 8269
subst 8256 1442 223 8268 8270
subst 8252 1442 8223 8255 8271
refl 6919
law 8273
subst 8251 223 8223 8272 8274
subst 8222 8224 8031 8249 8275
refl 6920
law 8277
subst 8221 6919 8031 8276 8278
subst 8163 8203 8164 8220 8279
subst 8163 8164 8032 8202 8280
refl 8160
law 8282
subst 8162 6920 8032 8281 8283
= 7888 6960
refl 7884
law 8286
subst 8285 8 13 4065 8287
subst 8030 8160 8033 8284 8288
subst 8030 8033 7926 8159 8289
refl 7885
law 8291
subst 8029 7884 7926 8290 8292
subst 7921 7927 7919 8028 8293
subst 7920 7885 7919 8294 8292
+ 7916 8039
+ 7932 127
+ 7931 8297
+ 17 8298
+ 8299 8042
= 8300 1
+ 7911 7915
+ 7910 8302
+ 1 8303
+ 5 8304
+ 7930 8298
+ 7929 8306
+ 5 8307
+ 17 8308
= 8309 1
+ 5 8303
+ 1 8311
+ 17 8307
+ 5 8313
= 8314 8
= 8313 1
+ 5 8302
+ 7910 8317
+ 17 8306
+ 7929 8319
= 8320 7950
+ 17 7957
+ 7930 25
= 8322 8323
spec 4077 7911 4078
spec 8324 7915 8325
refl 8318
law 8327
subst 8321 8317 7917 8326 8328
+ 17 7950
+ 7929 25
= 8330 8331
spec 4077 7910 4078
spec 8332 8302 8333
subst 8316 8318 7918 8329 8334
refl 8312
law 8336
subst 8315 8311 7918 8335 8337
spec 32 8303 4079
subst 8310 8312 7919 8338 8339
+ 7915 8039
+ 5 8341
+ 8298 8042
+ 17 8343
= 8344 25
= 8343 1
+ 7911 7914
+ 7910 8347
+ 1 8348
+ 7912 8349
+ 7930 8297
+ 7929 8351
+ 5 8352
+ 7931 8353
= 8354 1
+ 7912 8348
+ 1 8356
+ 7931 8352
+ 5 8358
= 8359 8
= 8358 1
+ 7912 8347
+ 7910 8362
+ 7931 8351
+ 7929 8364
= 8365 7950
+ 7931 7957
+ 7931 1
+ 7930 8368
= 8367 8369
+ 7970 1
+ 5 8371
= 7973 8372
all 8373
spec 34 7912 1164
spec 8374 7911 8375
spec 8370 7914 8376
refl 8363
law 8378
subst 8366 8362 8302 8377 8379
+ 7931 7950
+ 7929 8368
= 8381 8382
spec 8374 7910 8375
spec 8383 8347 8384
subst 8361 8363 8303 8380 8385
refl 8357
law 8387
subst 8360 8356 8303 8386 8388
+ 7931 8
+ 5 8368
= 8390 8391
spec 8374 1 8375
spec 8392 8348 8393
subst 8355 8357 8304 8389 8394
+ 7914 8039
+ 7912 8396
+ 8297 8042
+ 7931 8398
= 8399 8368
= 8398 1
+ 7911 112
+ 7910 8402
+ 1 8403
+ 7913 8404
+ 7930 127
+ 7929 8406
+ 5 8407
+ 7932 8408
= 8409 1
+ 7913 8403
+ 1 8411
+ 7932 8407
+ 5 8413
= 8414 8
= 8413 1
+ 7913 8402
+ 7910 8417
+ 7932 8406
+ 7929 8419
= 8420 7950
+ 7932 7957
+ 7930 7966
= 8422 8423
* 112 593
+ 8425 8
+ 8425 1
+ 5 8427
= 8426 8428
all 8429
spec 34 7913 1164
spec 8430 7911 8431
spec 8424 112 8432
refl 8418
law 8434
subst 8421 8417 8347 8433 8435
+ 7932 7950
+ 7929 7966
= 8437 8438
spec 8430 7910 8431
spec 8439 8402 8440
subst 8416 8418 8348 8436 8441
refl 8412
law 8443
subst 8415 8411 8348 8442 8444
+ 7932 8
+ 5 7966
= 8446 8447
spec 8430 1 8431
spec 8448 8403 8449
subst 8410 8412 8349 8445 8450
+ 112 8039
+ 7913 8452
+ 127 8042
+ 7932 8454
= 8455 7966
= 8454 1
+ 112 8038
+ 1 8458
+ 127 8041
+ 5 8460
= 8461 8
= 8460 1
+ 112 7911
+ 7910 8464
+ 127 7930
+ 7929 8466
= 8467 7950
spec 1448 7911 1449
refl 8465
law 8470
subst 8468 8464 8402 8469 8471
+ 127 7950
+ 7929 128
= 8473 8474
spec 4099 7910 4100
spec 8475 7911 8476
subst 8463 8465 8403 8472 8477
refl 8459
law 8479
subst 8462 8458 8403 8478 8480
spec 4095 8038 4101
subst 8457 8459 8404 8481 8482
refl 8453
law 8484
subst 8456 8452 8404 8483 8485
+ 8297 1
+ 7932 128
= 8487 8488
+ 8425 5
+ 8490 1
= 8491 8426
all 8492
spec 23 7913 1164
spec 8493 112 8494
spec 8489 8039 8495
subst 8401 8453 8405 8486 8496
subst 8401 8405 8349 8451 8497
refl 8397
law 8499
subst 8400 8396 8349 8498 8500
+ 8298 1
+ 7931 8487
= 8502 8503
spec 7975 7914 7976
spec 8504 8039 8505
subst 8346 8397 8350 8501 8506
subst 8346 8350 8304 8395 8507
refl 8342
law 8509
subst 8345 8341 8304 8508 8510
+ 8299 1
+ 17 8502
= 8512 8513
spec 4111 7915 4112
spec 8514 8039 8515
subst 8301 8342 8305 8511 8516
subst 8301 8305 7919 8340 8517
+ 7916 7681
+ 8299 7901
= 8520 8512
= 7901 1
* 8032 1
* 8035 5
= 8524 1
* 8031 1
+ 55 8526
* 51 5
* 8034 5
+ 8528 8529
= 8530 1
+ 1 8526
+ 5 8529
= 8533 8
= 8529 1
* 7909 1
+ 8536 8238
* 7928 5
* 586 5
+ 8538 8539
= 8540 1
+ 7910 8238
+ 7929 8539
= 8543 7950
* 586 1
= 8545 8250
spec 66 225 1164
spec 8546 1 8547
refl 8542
law 8549
subst 8544 8238 7911 8548 8550
+ 1 8539
= 8540 8552
= 8538 1
* 127 7911
* 225 7930
= 8556 1
* 1 127
* 8558 225
* 7913 1
* 5 8238
= 8560 8561
spec 86 1 1164
spec 85 127 8563
spec 8562 225 8564
* 127 1
* 8566 225
* 225 5
* 8568 586
= 8569 8250
= 8238 7911
spec 66 127 1164
spec 8571 1 8572
refl 8567
law 8574
subst 8570 8566 8558 8573 8575
= 1 8569
* 8568 1
* 225 59
= 8578 8579
* 8539 1
* 586 59
= 8581 8582
all 8583
spec 86 127 1164
spec 8584 1 8585
spec 8580 225 8586
subst 8577 8567 8555 8587 8575
subst 8557 8567 8559 8576 8588
subst 8557 8559 7910 8565 8589
* 127 8238
* 225 8539
= 8592 8238
refl 8591
law 8594
subst 8593 8238 7911 8548 8595
* 7928 1
* 225 8545
= 8597 8598
spec 8584 225 8585
spec 8599 1 8600
subst 8554 8591 8555 8596 8601
subst 8554 8555 7910 8590 8602
refl 8537
law 8604
subst 8553 8536 7910 8603 8605
subst 8541 8542 8038 8551 8606
* 8034 1
+ 8597 8545
= 8608 8609
* 8194 1
* 7969 1
+ 8612 59
= 8611 8613
all 8614
spec 80 7909 1164
spec 8615 225 8616
spec 8610 1 8617
subst 8535 8537 8038 8607 8618
refl 8532
law 8620
subst 8534 8526 8038 8619 8621
+ 1 8529
= 8530 8623
spec 56 1 1164
refl 8527
law 8626
subst 8624 55 1 8625 8627
subst 8531 8532 8039 8622 8628
* 8035 1
+ 55 8608
= 8630 8631
spec 8244 8031 8245
spec 8632 1 8633
subst 8525 8527 8039 8629 8634
= 7901 64
subst 8636 6920 8032 8281 7904
subst 8522 8523 8039 8635 8637
refl 8519
law 8639
subst 8521 7681 8039 8638 8640
+ 1 7901
= 7907 8642
= 7898 1
= 7898 1447
= 7897 1
= 7897 70
refl 7891
law 8648
subst 8647 6920 8032 8281 8649
subst 8646 8065 7923 8111 8650
refl 7892
law 8652
subst 8645 7891 7923 8651 8653
subst 8644 7953 7916 7987 8654
+ 7892 7681
refl 8656
law 8657
subst 8643 7892 7916 8655 8658
subst 7908 8519 8296 8641 8659
subst 7908 8296 7919 8518 8660
subst 7908 7919 7885 8295 8661
subst 7900 7681 17 7906 8662
subst 7890 7892 586 7896 8663
mp 7886 7887 8664
intro 8665
mp 7883 1164 8666
intro 8667
gen 8668
mp 7877 1164 8669
intro 8670
dne 8671
mp 7874 1164 8672
intro 8673
gen 8674
mp 317 7869 8675
intro 8676
dne 8677
mp 553 7863 8678
intro 8679
intro 8680
intro 8681
gen 8682
gen 8683
gen 8684
gen 8685
gen 8686
mp 563 7856 8687
intro 8688
* 127 112
+ 8690 17
* 666 8691
+ 112 8692
= 8693 1
* 5 112
* 1 8695
* 17 112
* 1 8697
* 112 112
* 17 8699
* 1 8700
+ 17 8697
+ 5 8702
+ 8701 8703
+ 8698 8704
+ 8696 8705
+ 64 8706
* 5 8691
+ 8708 112
* 8709 223
+ 8710 17
= 1 8711
= 8711 1
+ 8701 8702
+ 8698 8714
+ 8696 8715
+ 64 8716
+ 8717 5
* 5 17
* 17 127
* 5 8720
* 112 127
* 5 8722
* 127 127
* 112 8724
* 5 8725
+ 112 8722
+ 8726 8727
+ 8723 8728
+ 8721 8729
+ 8719 8730
+ 8731 17
= 8732 1
+ 8716 5
+ 64 8734
+ 8730 17
+ 8719 8736
+ 8719 1
= 8737 8738
= 8736 1
+ 8715 5
+ 8696 8741
+ 8729 17
+ 8721 8743
+ 8721 1
= 8744 8745
= 8743 1
+ 8714 5
+ 8698 8748
+ 8728 17
+ 8723 8750
+ 8723 1
= 8751 8752
= 8750 1
+ 8702 5
+ 8701 8755
+ 8727 17
+ 8726 8757
+ 8726 1
= 8758 8759
= 8757 1
+ 5 8697
+ 17 8762
+ 112 25
+ 17 113
= 8764 8765
all 4095
spec 34 17 1164
spec 8767 5 8768
spec 8766 8697 8769
+ 8697 5
+ 17 8771
+ 8722 17
+ 112 8773
= 8774 113
+ 8722 1
+ 1 8722
= 8776 8777
spec 15 8697 1164
spec 8778 5 8779
refl 8772
law 8781
subst 8775 8771 8762 8780 8782
+ 8727 1
+ 112 8776
= 8784 8785
+ 5785 1
= 8787 4093
all 8788
spec 23 17 1164
spec 8789 8697 8790
spec 8786 5 8791
subst 8761 8772 8763 8783 8792
subst 8761 8763 8703 8770 8793
refl 8756
law 8795
subst 8760 8755 8703 8794 8796
+ 8728 1
+ 8726 8784
= 8798 8799
* 225 225
* 127 8801
* 17 8802
+ 8803 5
+ 8804 1
+ 8803 8
= 8805 8806
all 8807
spec 23 8701 1164
spec 8808 8702 8809
spec 8800 5 8810
subst 8754 8756 8704 8797 8811
refl 8749
law 8813
subst 8753 8748 8704 8812 8814
+ 8729 1
+ 8723 8798
= 8816 8817
* 17 7909
+ 8819 5
+ 8820 1
+ 8819 8
= 8821 8822
all 8823
spec 23 8698 1164
spec 8824 8714 8825
spec 8818 5 8826
subst 8747 8749 8705 8815 8827
refl 8742
law 8829
subst 8746 8741 8705 8828 8830
+ 8730 1
+ 8721 8816
= 8832 8833
* 112 225
* 17 8835
+ 8836 5
+ 8837 1
+ 8836 8
= 8838 8839
all 8840
spec 23 8696 1164
spec 8841 8715 8842
spec 8834 5 8843
subst 8740 8742 8706 8831 8844
refl 8735
law 8846
subst 8739 8734 8706 8845 8847
+ 8731 1
+ 8719 8832
= 8849 8850
+ 8771 1
+ 8697 8
= 8852 8853
all 8854
spec 23 64 1164
spec 8855 8716 8856
spec 8851 5 8857
subst 8733 8735 8707 8848 8858
= 8711 42
= 8710 1
+ 8698 17
+ 64 8862
* 8863 1444
+ 8723 112
+ 8719 8865
* 8866 8223
= 8867 1
+ 64 8696
+ 8869 8715
+ 8719 8721
+ 8871 1
+ 8719 8745
= 8872 8873
spec 8855 8696 8856
spec 8874 8715 8875
* 64 1444
* 8862 1444
+ 8877 8878
* 8719 8223
* 8865 8223
+ 8880 8881
= 8882 1
+ 8869 8878
+ 8871 8881
= 8885 8872
= 8881 1
+ 8698 8701
+ 8888 8702
+ 8723 8726
+ 8890 1
+ 8723 8759
= 8891 8892
spec 8824 8701 8825
spec 8893 8702 8894
* 8698 1444
* 17 1444
+ 8896 8897
* 8723 8223
* 112 8223
+ 8899 8900
= 8901 1
+ 8888 8897
+ 8890 8900
= 8904 8891
= 8900 1
+ 8078 8697
* 112 51
+ 8908 8722
= 8909 8777
spec 53 17 1164
refl 8907
law 8912
subst 8910 8078 17 8911 8913
* 112 341
+ 8908 386
= 8915 8916
* 127 8
* 127 5
+ 8919 8566
= 8918 8920
all 8921
spec 74 17 1164
spec 8922 51 8923
spec 8917 112 8924
subst 8906 8907 8702 8914 8925
refl 8903
law 8927
subst 8905 8897 8702 8926 8928
+ 1 8900
= 8901 8930
= 8899 1
* 8698 51
* 8698 112
+ 8933 8934
* 8723 51
* 8723 127
+ 8936 8937
= 8938 1
+ 8698 8934
+ 8723 8937
= 8941 8752
= 8937 1
* 8697 112
* 1 8944
* 8722 127
* 5 8946
= 8947 59
* 8722 1
* 112 8566
= 8949 8950
* 8919 1
* 127 59
= 8952 8953
all 8954
spec 86 17 1164
spec 8955 112 8956
spec 8951 112 8957
refl 8945
law 8959
subst 8948 8944 8700 8958 8960
* 8723 1
* 5 8949
= 8962 8963
spec 85 8697 8563
spec 8964 112 8965
subst 8943 8945 8701 8961 8966
refl 8940
law 8968
subst 8942 8934 8701 8967 8969
+ 1 8937
= 8938 8971
spec 53 8698 1164
refl 8935
law 8974
subst 8972 8933 8698 8973 8975
subst 8939 8940 8888 8970 8976
* 8723 341
+ 8936 8962
= 8978 8979
* 8819 8
* 8819 5
* 8819 1
+ 8982 8983
= 8981 8984
all 8985
spec 74 8698 1164
spec 8986 51 8987
spec 8980 112 8988
subst 8932 8935 8888 8977 8989
refl 8898
law 8991
subst 8931 8896 8888 8990 8992
subst 8902 8903 8889 8929 8993
* 8865 1
+ 8962 386
= 8995 8996
* 8820 1
+ 8983 59
= 8998 8999
all 9000
spec 80 8698 1164
spec 9001 17 9002
spec 8997 1444 9003
subst 8887 8898 8889 8994 9004
subst 8887 8889 8715 8895 9005
refl 8884
law 9007
subst 8886 8878 8715 9006 9008
+ 1 8881
= 8882 9010
= 8880 1
* 64 51
* 64 112
+ 9013 9014
* 8719 51
* 8719 127
+ 9016 9017
= 9018 1
+ 64 9014
+ 8719 9017
= 9021 8738
* 8719 1
* 5 70
= 9023 9024
spec 85 5 8563
spec 9025 112 9026
refl 9020
law 9028
subst 9022 9014 8696 9027 9029
+ 1 9017
= 9018 9031
spec 53 64 1164
refl 9015
law 9034
subst 9032 9013 64 9033 9035
subst 9019 9020 8869 9030 9036
* 8719 341
+ 9016 9023
= 9038 9039
* 8697 8
* 8697 5
* 8697 1
+ 9042 9043
= 9041 9044
all 9045
spec 74 64 1164
spec 9046 51 9047
spec 9040 112 9048
subst 9012 9015 8869 9037 9049
refl 8879
law 9051
subst 9011 8877 8869 9050 9052
subst 8883 8884 8870 9009 9053
* 8866 1
+ 9023 8995
= 9055 9056
* 8771 1
+ 9043 59
= 9058 9059
all 9060
spec 80 64 1164
spec 9061 8862 9062
spec 9057 1444 9063
subst 8868 8879 8870 9054 9064
subst 8868 8870 8717 8876 9065
* 8863 246
* 8866 223
= 9068 9055
refl 9067
law 9070
subst 9069 246 1444 1468 9071
* 1 223
= 8710 9073
= 8709 1
+ 64 8698
+ 9076 17
+ 8719 8723
+ 9078 1
+ 8719 8752
= 9079 9080
spec 8855 8698 8856
spec 9081 17 9082
= 8709 3190
= 8708 1
* 1 8762
* 5 25
+ 8719 59
= 9087 9088
spec 73 5 8129
spec 9089 8697 9090
= 8708 59
= 8691 1
= 8691 42
= 8566 8558
spec 66 112 1164
spec 9095 17 9096
refl 532
law 9098
subst 9094 442 8697 9097 9099
subst 9093 8771 8762 8780 9100
refl 535
law 9102
subst 9092 532 8762 9101 9103
subst 9085 9086 9076 9091 9104
refl 536
law 9106
subst 9084 535 9076 9105 9107
subst 9075 9077 8863 9083 9108
refl 537
law 9110
subst 9074 536 8863 9109 9111
subst 8861 9067 8864 9072 9112
subst 8861 8864 8717 9066 9113
refl 538
law 9115
subst 8860 537 8717 9114 9116
subst 8713 8718 8707 8859 9117
subst 8712 538 8707 9118 9116
+ 8701 8762
+ 8698 9120
+ 8696 9121
+ 64 9122
+ 17 9123
+ 17 8722
+ 8726 9125
+ 8723 9126
+ 8721 9127
+ 8719 9128
+ 112 9129
= 9130 1
+ 17 9122
+ 64 9132
+ 112 9128
+ 8719 9134
= 9135 8738
= 9134 1
+ 17 9121
+ 8696 9138
+ 112 9127
+ 8721 9140
= 9141 8745
= 9140 1
+ 17 9120
+ 8698 9144
+ 112 9126
+ 8723 9146
= 9147 8752
= 9146 1
+ 8701 8763
+ 112 9125
+ 8726 9151
= 9152 8759
refl 9150
law 9154
subst 9153 8763 8703 8770 9155
+ 112 8759
+ 8726 113
= 9157 9158
spec 8767 8701 8768
spec 9159 8762 9160
subst 9149 9150 8704 9156 9161
refl 9145
law 9163
subst 9148 9144 8704 9162 9164
+ 112 8752
+ 8723 113
= 9166 9167
spec 8767 8698 8768
spec 9168 9120 9169
subst 9143 9145 8705 9165 9170
refl 9139
law 9172
subst 9142 9138 8705 9171 9173
+ 112 8745
+ 8721 113
= 9175 9176
spec 8767 8696 8768
spec 9177 9121 9178
subst 9137 9139 8706 9174 9179
refl 9133
law 9181
subst 9136 9132 8706 9180 9182
+ 112 8738
+ 8719 113
= 9184 9185
spec 8767 64 8768
spec 9186 9122 9187
subst 9131 9133 8707 9183 9188
= 8693 113
= 8692 1
* 1 112
+ 1 9192
+ 51 9193
* 9194 8762
* 5 127
+ 5 9196
+ 51 9197
* 9198 9125
= 9199 1
+ 8696 8888
+ 64 9201
+ 8762 9202
+ 8721 8890
+ 8719 9204
+ 9125 9205
= 9206 1
+ 8701 8697
+ 8698 9208
+ 8696 9209
+ 64 9210
+ 5 9211
+ 8726 8722
+ 8723 9213
+ 8721 9214
+ 8719 9215
+ 17 9216
= 9217 1
+ 5 9210
+ 64 9219
+ 17 9215
+ 8719 9221
= 9222 8738
= 9221 1
+ 5 9209
+ 8696 9225
+ 17 9214
+ 8721 9227
= 9228 8745
= 9227 1
+ 5 9208
+ 8698 9231
+ 17 9213
+ 8723 9233
= 9234 8752
+ 17 8759
+ 8726 25
= 9236 9237
spec 4077 8701 4078
spec 9238 8697 9239
refl 9232
law 9241
subst 9235 9231 9120 9240 9242
+ 17 8752
+ 8723 25
= 9244 9245
spec 4077 8698 4078
spec 9246 9208 9247
subst 9230 9232 9121 9243 9248
refl 9226
law 9250
subst 9229 9225 9121 9249 9251
+ 17 8745
+ 8721 25
= 9253 9254
spec 4077 8696 4078
spec 9255 9209 9256
subst 9224 9226 9122 9252 9257
refl 9220
law 9259
subst 9223 9219 9122 9258 9260
+ 17 8738
+ 8719 25
= 9262 9263
spec 4077 64 4078
spec 9264 9210 9265
subst 9218 9220 9123 9261 9266
+ 8697 9202
+ 5 9268
+ 8722 9205
+ 17 9270
= 9271 25
= 9270 1
+ 8697 9201
+ 64 9274
+ 8722 9204
+ 8719 9276
= 9277 8738
= 9276 1
+ 8697 8888
+ 8696 9280
+ 8722 8890
+ 8721 9282
= 9283 8745
= 9282 1
+ 8697 8701
+ 8698 9286
+ 8722 8726
+ 8723 9288
= 9289 8752
spec 8778 8701 8779
refl 9287
law 9292
subst 9290 9286 9208 9291 9293
+ 8722 8752
+ 8723 8776
= 9295 9296
+ 7909 8
+ 7909 1
+ 5 9299
= 9298 9300
all 9301
spec 34 8697 1164
spec 9302 8698 9303
spec 9297 8701 9304
subst 9285 9287 9209 9294 9305
refl 9281
law 9307
subst 9284 9280 9209 9306 9308
+ 8722 8745
+ 8721 8776
= 9310 9311
spec 9302 8696 9303
spec 9312 8888 9313
subst 9279 9281 9210 9309 9314
refl 9275
law 9316
subst 9278 9274 9210 9315 9317
+ 8722 8738
+ 8719 8776
= 9319 9320
spec 9302 64 9303
spec 9321 9201 9322
subst 9273 9275 9211 9318 9323
refl 9269
law 9325
subst 9272 9268 9211 9324 9326
+ 9125 1
+ 17 8776
= 9328 9329
spec 4111 8697 4112
spec 9330 9202 9331
subst 9207 9269 9212 9327 9332
subst 9207 9212 9123 9267 9333
* 51 8762
* 9193 8762
+ 9335 9336
* 51 9125
* 9197 9125
+ 9338 9339
= 9340 1
+ 8762 9336
+ 9125 9339
= 9343 9328
= 9339 1
+ 8696 8701
+ 9076 9346
+ 8721 8726
+ 9078 9348
= 9349 1
+ 8698 9346
+ 64 9351
+ 8723 9348
+ 8719 9353
= 9354 8738
+ 8723 8745
+ 8721 8752
= 9356 9357
+ 8819 1
+ 5 9359
= 8822 9360
all 9361
spec 34 8698 1164
spec 9362 8696 9363
spec 9358 8701 9364
refl 9352
law 9366
subst 9355 9351 9201 9365 9367
spec 9081 9346 9082
subst 9350 9352 9202 9368 9369
* 9192 8762
+ 9086 9371
* 5 9125
* 9196 9125
+ 9373 9374
= 9375 1
+ 9076 9371
+ 9078 9374
= 9378 9079
= 9374 1
* 9192 5
* 9192 8697
+ 9381 9382
* 9196 17
* 9196 8722
+ 9384 9385
= 9386 1
+ 8696 9382
+ 8721 9385
= 9389 8745
= 9385 1
* 112 8697
* 1 9392
* 127 8722
* 5 9394
= 9395 59
= 9394 1
* 442 112
* 8690 127
= 9399 8558
refl 9398
law 9401
subst 9400 442 8697 9097 9402
= 1 9399
* 8690 1
* 127 386
= 9405 9406
all 8580
spec 86 112 1164
spec 9408 17 9409
spec 9407 112 9410
subst 9404 9398 9392 9411 9402
subst 9397 9398 8944 9403 9412
subst 9397 8944 8700 8958 9413
refl 9393
law 9415
subst 9396 9392 8700 9414 9416
* 9196 1
* 5 8566
= 9418 9419
spec 85 112 8563
spec 9420 8697 9421
subst 9391 9393 8701 9417 9422
refl 9388
law 9424
subst 9390 9382 8701 9423 9425
+ 1 9385
= 9386 9427
= 9384 1
* 1 148
* 5 146
= 9431 59
spec 9095 5 9096
refl 9430
law 9434
subst 9432 148 8695 9433 9435
spec 9420 5 9421
subst 9429 9430 8696 9436 9437
refl 9383
law 9439
subst 9428 9381 8696 9438 9440
subst 9387 9388 9346 9426 9441
* 9196 25
+ 9384 9418
= 9443 9444
* 17 225
* 9446 8
* 9446 5
* 9446 1
+ 9448 9449
= 9447 9450
all 9451
spec 74 9192 1164
spec 9452 5 9453
spec 9445 8697 9454
subst 9380 9383 9346 9442 9455
refl 9377
law 9457
subst 9379 9371 9346 9456 9458
+ 1 9374
= 9375 9460
refl 9372
law 9462
subst 9461 9086 9076 9091 9463
subst 9376 9377 9347 9459 9464
* 9197 1
+ 59 9418
= 9466 9467
spec 79 9192 8155
spec 9468 8762 9469
subst 9345 9372 9347 9465 9470
subst 9345 9347 9202 9370 9471
refl 9342
law 9473
subst 9344 9336 9202 9472 9474
+ 1 9339
= 9340 9476
= 9338 1
* 51 8697
+ 8528 9479
* 51 8722
+ 898 9481
= 9482 1
+ 5 9479
+ 17 9481
= 9485 25
spec 56 8697 1164
refl 9484
law 9488
subst 9486 9479 8697 9487 9489
+ 1 9481
= 9482 9491
spec 56 5 1164
refl 9480
law 9494
subst 9492 8528 5 9493 9495
subst 9483 9484 8762 9490 9496
* 51 25
+ 898 55
= 9498 9499
* 51 8
+ 8528 55
= 9501 9502
all 9503
spec 74 51 1164
spec 9504 5 9505
spec 9500 8697 9506
subst 9478 9480 8762 9497 9507
refl 9337
law 9509
subst 9477 9335 8762 9508 9510
subst 9341 9342 9203 9475 9511
* 9198 1
+ 55 9466
= 9513 9514
spec 8244 9193 8245
spec 9515 8762 9516
subst 9200 9337 9203 9512 9517
subst 9200 9203 9123 9334 9518
* 9194 532
* 9198 8691
= 9521 9513
refl 9520
law 9523
subst 9522 532 8762 9101 9524
* 1 8691
= 8692 9526
= 666 1
+ 9193 51
+ 9197 51
= 9530 1
+ 51 9192
+ 1 9532
+ 5 341
+ 51 8
= 9534 9535
spec 34 1 1164
spec 33 51 9537
spec 9536 9192 9538
+ 9192 51
+ 1 9540
+ 9196 51
+ 5 9542
= 9543 8
+ 9196 1
+ 1 9196
= 9545 9546
spec 15 9192 1164
spec 9547 51 9548
refl 9541
law 9550
subst 9544 9540 9532 9549 9551
+ 9197 1
+ 5 9545
= 9553 9554
spec 22 9192 4052
spec 9555 51 9556
subst 9531 9541 9533 9552 9557
subst 9531 9533 9194 9539 9558
s 9193
= 1 9530
+ 9193 0
s 9562
+ 9197 0
s 9564
= 9565 193
add0 9193
law 9567
refl 9563
law 9569
subst 9566 9562 9193 9568 9570
addS 9193 0
law 9572
subst 9531 9563 9560 9571 9573
refl 9529
law 9575
subst 9561 9529 9560 9574 9576
= 666 193
= 231 1
* 1444 1
* 8223 5
= 9581 1
+ 55 386
+ 8528 8919
= 9584 1
+ 1 386
+ 5 8919
= 9587 8
spec 9095 1 9096
refl 9586
law 9590
subst 9588 386 9192 9589 9591
+ 1 8919
= 9584 9593
refl 9583
law 9595
subst 9594 55 1 8625 9596
subst 9585 9586 9193 9592 9597
* 8223 1
+ 55 8566
= 9599 9600
spec 8244 112 8245
spec 9601 1 9602
subst 9582 9583 9193 9598 9603
= 231 64
refl 251
law 9606
subst 9605 246 1444 1468 9607
subst 9579 9580 9193 9604 9608
refl 531
law 9610
subst 9578 251 9193 9609 9611
subst 9528 9560 9529 9577 9612
subst 9528 9529 9194 9559 9613
refl 533
law 9615
subst 9527 531 9194 9614 9616
subst 9191 9520 9195 9525 9617
subst 9191 9195 9123 9519 9618
refl 534
law 9620
subst 9190 533 9123 9619 9621
subst 8694 9124 8707 9189 9622
subst 8694 8707 538 9119 9623
gen 9624
gen 9625
gen 9626
gen 9627
mp 543 8689 9628
intro 9629
imp 512 7469
all 9631
imp 9632 89
all 9633
imp 9634 89
imp 204 9635
all 9636
spec 9636 1 1164
spec 92 1 1164
mp 92 9638 9639
intro 9640
imp 263 7469
all 9642
imp 9643 89
all 9644
imp 9645 89
imp 219 9646
imp 9636 9647
all 9648
imp 2408 521
all 9650
imp 9651 89
all 9652
imp 9653 89
imp 97 9654
ind 9636
* 6 112
s 9657
* 9658 1
* 279 0
s 9660
= 9659 9661
imp 9662 89
all 9663
imp 9664 89
imp 2408 9665
all 9666
spec 9652 0 1164
mp 9667 9668 2482
intro 9669
intro 9670
mp 9655 9656 9671
spec 7412 5 7413
mp 102 9673 7415
mp 219 9674 1164
mp 204 1164 9675
* 6955 17
s 9677
= 7477 9678
imp 9679 89
all 9680
imp 9681 89
imp 2523 9682
all 9683
imp 9684 89
all 9685
imp 9686 89
* 473 5
= 9688 7682
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
* 588 5
= 9695 7694
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 2573 9702
imp 5784 9703
imp 6953 9704
imp 6946 9705
imp 5845 7003
imp 377 9707
all 9708
* 685 5
s 7720
= 9710 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 219 9718
imp 1480 9719
imp 9709 9720
imp 6999 9721
all 9722
= 341 593
imp 9724 89
all 9725
imp 9726 89
= 59 690
imp 9728 89
all 9729
imp 9730 89
imp 457 9731
imp 377 9732
all 9733
* 1356 5
* 2886 1
s 9736
= 9735 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 219 9744
imp 468 9745
imp 9734 9746
imp 9727 9747
all 9748
all 9749
spec 489 112 1164
spec 9750 17 9751
spec 9723 17 9752
spec 9706 5 9753
mp 453 9754 1164
mp 464 9755 1164
spec 92 17 1164
mp 5774 9756 9757
mp 916 9758 1164
* 7794 17
s 9760
= 7824 9761
imp 9762 89
all 9763
imp 9764 89
imp 2850 9765
all 9766
imp 9767 89
all 9768
imp 9769 89
= 7 1805
imp 9771 89
all 9772
imp 9773 89
* 2525 1
* 7238 17
s 9776
= 9775 9777
imp 9778 89
all 9779
imp 9780 89
imp 9774 9781
all 9782
imp 9783 89
all 9784
imp 9785 89
* 127 9761
+ 9787 17
* 7794 9788
s 9789
= 7824 9790
imp 9791 89
all 9792
imp 9793 89
imp 2850 9794
all 9795
* 17 7682
+ 9797 1
spec 9784 9798 1164
* 1356 1
= 9800 5
imp 9801 89
all 9802
imp 9803 89
s 7901
* 7531 9805
* 112 9805
+ 9807 5
* 6955 9808
s 9809
= 1 9790
* 7794 1
s 9812
* 127 9813
+ 9814 1
* 7794 9815
s 9816
* 7796 9813
= 9817 9818
* 7238 1
s 9820
* 5 9821
+ 9822 1
* 7238 9823
s 9824
* 7238 5
s 9826
* 9827 9821
= 9825 9828
all 9829
spec 500 6955 1164
spec 9830 112 9831
spec 9819 5 9832
refl 9810
law 9834
subst 9811 9810 9806 9833 9835
imp 5736 89
* 7796 9761
= 7824 9838
imp 9839 89
all 9840
imp 9841 89
* 7238 225
s 9843
= 9800 9844
imp 9845 89
all 9846
imp 9847 89
* 9844 5
= 9800 9849
imp 9850 89
all 9851
imp 9852 89
imp 9848 9853
= 7753 17
imp 9855 89
all 9856
imp 9857 89
= 7753 69
imp 9859 89
all 9860
imp 9861 89
imp 9858 9862
all 9863
* 193 586
s 9865
spec 397 9866 1164
spec 9864 7531 9867
spec 9854 9805 9868
= 9775 9844
imp 9870 89
all 9871
imp 9872 89
imp 7823 9873
spec 9874 1 1164
spec 209 127 2795
spec 399 127 2797
mp 2850 9877 1164
mp 1532 9876 9878
mp 9837 9879 1164
mp 2777 9875 9880
mp 7828 9869 9881
mp 9842 1164 9882
intro 9883
* 7238 112
s 9885
* 9844 9886
= 9775 9887
imp 9888 89
all 9889
imp 9890 89
subst 1028 1 127 1164 2806
* 1827 1
= 9893 5
imp 9894 89
all 9895
imp 9896 89
* 9805 7531
= 1 9838
* 7796 1
* 1 7796
= 9900 9901
spec 66 7531 1164
spec 9902 9805 9903
refl 9806
law 9905
subst 9899 9806 9898 9904 9906
* 1515 1
= 9908 9761
imp 9909 89
all 9910
imp 9911 89
= 9893 9886
imp 9913 89
all 9914
imp 9915 89
* 9886 5
= 9893 9917
imp 9918 89
all 9919
imp 9920 89
imp 9916 9921
* 1940 1
= 9923 17
imp 9924 89
all 9925
imp 9926 89
= 9923 69
imp 9928 89
all 9929
imp 9930 89
imp 9927 9931
all 9932
spec 397 800 1164
spec 9933 9805 9934
spec 9922 7531 9935
* 800 17
= 9937 9805
spec 9910 17 1164
mp 9938 9939 1164
intro 9940
mp 9912 9936 9941
subst 9897 9898 9806 9907 9942
subst 9891 127 1 9892 9943
mp 9842 1164 9944
intro 9945
mp 9837 9884 9946
intro 9947
dne 9948
subst 9804 9806 9810 9836 9949
intro 9950
gen 9951
mp 9796 9799 9952
intro 9953
mp 9786 1164 9954
intro 9955
gen 9956
mp 9691 1164 9957
intro 9958
dne 9959
mp 9770 1164 9960
intro 9961
gen 9962
mp 9694 9759 9963
intro 9964
dne 9965
mp 9687 1164 9966
intro 9967
gen 9968
mp 9634 9676 9969
intro 9970
dne 9971
intro 9972
intro 9973
gen 9974
mp 9649 9672 9975
mp 9637 9641 9976
intro 9977
intro 9978
gen 9979
gen 9980
mp 530 9630 9981
intro 9982
s 148
* 17 9984
+ 9985 5
* 112 9986
s 9987
= 9988 1
* 17 17
* 5 9990
* 1 9991
* 1 17
+ 9993 8719
+ 9992 9994
+ 51 9995
s 442
* 9997 9984
= 1 9998
= 9998 1
+ 51 8719
+ 51 9993
* 10001 10002
+ 51 8697
+ 51 8695
* 10004 10005
= 10006 1
+ 9992 8719
+ 10002 10008
* 5 8700
+ 10010 8697
+ 10005 10011
= 10012 1
+ 9993 10008
+ 51 10014
+ 8695 10011
+ 51 10016
= 10017 341
+ 10010 1
+ 8695 10019
+ 8695 1
+ 10010 10021
= 10020 10022
+ 8720 8
+ 8720 1
+ 5 10025
= 10024 10026
all 10027
spec 34 9993 1164
spec 10028 9992 10029
spec 10023 8719 10030
refl 10015
law 10032
subst 10018 10014 9995 10031 10033
+ 10005 1
+ 51 10021
= 10035 10036
+ 5745 1
= 10038 9535
all 10039
spec 23 51 1164
spec 10040 9993 10041
spec 10037 10008 10042
subst 10013 10015 9996 10034 10043
* 51 10002
* 8719 10002
+ 10045 10046
* 51 10005
* 8697 10005
+ 10048 10049
= 10050 1
+ 10002 10046
+ 10005 10049
= 10053 10035
= 10049 1
+ 8719 9992
+ 8697 1
+ 1 8697
= 10057 10058
spec 15 8719 1164
spec 10059 9992 10060
* 8719 9993
+ 9016 10062
* 8697 51
* 8697 8695
+ 10064 10065
= 10066 1
+ 8719 10062
+ 8697 10065
= 10069 10057
= 10065 1
* 1 9990
* 5 10072
* 5 8699
* 17 10074
= 10075 1
* 64 9990
spec 9025 9990 9026
* 59 9990
* 69 8699
* 1 8699
= 10080 10081
= 70 9993
spec 66 5 1164
spec 10083 1 10084
refl 10079
law 10086
subst 10082 59 64 10085 10087
= 1 10080
* 148 1
* 112 59
= 10090 10091
all 10092
spec 86 5 1164
spec 10093 1 10094
spec 84 9990 10095
subst 10089 10079 10073 10096 10087
subst 10076 10079 10077 10088 10097
subst 10076 10077 9992 10078 10098
* 17 9993
* 5 10100
* 112 8695
* 17 10102
= 10103 70
= 10102 1
* 9993 17
* 8695 1
* 5 386
= 10107 10108
spec 85 17 8563
spec 10109 17 10110
* 70 17
* 148 112
= 10113 9192
= 386 9192
spec 66 17 1164
spec 10115 1 10116
refl 10112
law 10118
subst 10114 70 9993 10117 10119
= 1 10113
spec 8955 1 8956
spec 10092 17 10122
subst 10121 10112 10100 10123 10119
subst 10105 10112 10106 10120 10124
subst 10105 10106 10072 10111 10125
refl 10101
law 10127
subst 10104 10100 10072 10126 10128
* 17 386
= 9043 10130
spec 10093 17 10094
spec 10131 9993 10132
subst 10071 10101 10073 10129 10133
subst 10071 10073 9992 10099 10134
refl 10068
law 10136
subst 10070 10062 9992 10135 10137
+ 1 10065
= 10066 10139
spec 53 8719 1164
refl 10063
law 10142
subst 10140 9016 8719 10141 10143
subst 10067 10068 10056 10138 10144
* 8697 341
+ 10064 9043
= 10146 10147
* 8722 8
* 8722 5
+ 10150 8949
= 10149 10151
all 10152
spec 74 8719 1164
spec 10153 51 10154
spec 10148 9993 10155
subst 10055 10063 10056 10145 10156
subst 10055 10056 10008 10061 10157
refl 10052
law 10159
subst 10054 10046 10008 10158 10160
+ 1 10049
= 10050 10162
= 10048 1
* 51 51
* 51 9993
+ 10165 10166
* 51 8695
+ 10165 10168
= 10169 1
+ 51 10166
+ 51 10168
= 10172 341
spec 56 9993 1164
refl 10171
law 10175
subst 10173 10166 9993 10174 10176
+ 1 10168
= 10169 10178
spec 56 51 1164
refl 10167
law 10181
subst 10179 10165 51 10180 10182
subst 10170 10171 10002 10177 10183
* 51 341
+ 10165 55
= 10185 10186
spec 9504 51 9505
spec 10187 9993 10188
subst 10164 10167 10002 10184 10189
refl 10047
law 10191
subst 10163 10045 10002 10190 10192
subst 10051 10052 10009 10161 10193
* 10004 1
+ 55 9043
= 10195 10196
spec 8244 8719 8245
spec 10197 10002 10198
subst 10007 10047 10009 10194 10199
subst 10007 10009 9996 10044 10200
* 10001 491
* 10004 9984
= 10203 10195
= 9984 1
+ 9993 51
+ 1 8695
= 10021 10207
spec 15 9993 1164
spec 10208 51 10209
s 9993
+ 8695 51
= 1 10212
= 10212 1
+ 9993 0
s 10215
+ 8695 0
s 10217
= 10218 193
add0 9993
law 10220
refl 10216
law 10222
subst 10219 10215 9993 10221 10223
addS 9993 0
law 10225
subst 10214 10216 10211 10224 10226
refl 10206
law 10228
subst 10213 10206 10211 10227 10229
= 9984 193
refl 491
law 10232
subst 10231 70 9993 10117 10233
subst 10205 10211 10206 10230 10234
subst 10205 10206 10002 10210 10235
refl 10202
law 10237
subst 10204 491 10002 10236 10238
* 1 9984
= 9998 10240
= 9997 1
+ 8719 51
spec 10059 51 10060
s 8719
+ 8697 51
= 1 10246
= 10246 1
+ 8719 0
s 10249
+ 8697 0
s 10251
= 10252 193
add0 8719
law 10254
refl 10250
law 10256
subst 10253 10249 8719 10255 10257
addS 8719 0
law 10259
subst 10248 10250 10245 10258 10260
refl 10243
law 10262
subst 10247 10243 10245 10261 10263
= 9997 193
spec 10115 5 10116
refl 496
law 10267
subst 10265 69 8719 10266 10268
subst 10242 10245 10243 10264 10269
subst 10242 10243 10001 10244 10270
refl 497
law 10272
subst 10241 496 10001 10271 10273
subst 10000 10202 10003 10239 10274
subst 10000 10003 9996 10201 10275
subst 9999 497 9996 10276 10273
+ 9995 51
+ 8695 8697
+ 10010 10279
+ 10280 51
= 10281 1
+ 51 9994
+ 9992 10283
+ 10010 341
+ 51 10019
= 10285 10286
* 17 8725
+ 10288 8
+ 10288 1
+ 5 10290
= 10289 10291
all 10292
spec 34 9992 1164
spec 10293 51 10294
spec 10287 9994 10295
+ 9994 51
+ 9992 10297
+ 10279 51
+ 10010 10299
= 10300 10019
= 10299 1
+ 9993 10001
+ 8695 341
= 10304 10036
spec 10028 51 10029
spec 10305 8719 10306
+ 9993 10243
+ 8695 10246
= 10309 10021
refl 10308
law 10311
subst 10310 10243 10001 10244 10312
+ 10279 1
+ 8695 10057
= 10314 10315
+ 8720 5
+ 10317 1
= 10318 10024
all 10319
spec 23 9993 1164
spec 10320 8719 10321
spec 10316 51 10322
subst 10302 10308 10303 10313 10323
subst 10302 10303 10283 10307 10324
refl 10298
law 10326
subst 10301 10297 10283 10325 10327
+ 10280 1
+ 10010 10314
= 10329 10330
+ 10288 5
+ 10332 1
= 10333 10289
all 10334
spec 23 9992 1164
spec 10335 9994 10336
spec 10331 51 10337
subst 10282 10298 10284 10328 10338
subst 10282 10284 9996 10296 10339
s 9995
= 1 10281
+ 9995 0
s 10343
+ 10280 0
s 10345
= 10346 193
add0 9995
law 10348
refl 10344
law 10350
subst 10347 10343 9995 10349 10351
addS 9995 0
law 10353
subst 10282 10344 10341 10352 10354
refl 10278
law 10356
subst 10342 10278 10341 10355 10357
= 9988 193
= 9987 1
* 1 8719
+ 10361 5
+ 1 10362
* 17 10363
* 5 8697
+ 10365 17
+ 5 10366
* 112 10367
= 10368 1
* 17 10362
+ 70 10370
* 112 10366
+ 148 10372
= 10373 1
+ 9993 10370
+ 8695 10372
= 10376 10021
= 10372 1
* 17 10361
+ 10379 69
* 112 10365
+ 10381 442
= 10382 1
+ 9992 69
+ 10010 442
= 10385 10019
refl 10384
law 10387
subst 10386 69 8719 10266 10388
+ 1 442
= 10382 10390
= 10381 1
* 17 8719
* 1 10393
* 5 9392
= 10395 59
= 9392 1
* 8719 17
spec 10131 17 10132
* 69 17
= 9398 9192
refl 10400
law 10402
subst 10401 69 8719 10266 10403
= 1 9398
* 442 1
* 112 70
= 10406 10407
spec 8955 5 8956
spec 10408 17 10409
subst 10405 10400 10393 10410 10403
subst 10397 10400 10398 10404 10411
subst 10397 10398 9991 10399 10412
refl 10394
law 10414
subst 10396 10393 9991 10413 10415
* 9993 8719
spec 10109 8719 10110
* 70 8719
* 148 8697
= 10420 8698
refl 10419
law 10422
subst 10421 70 9993 10117 10423
= 1 10420
spec 10092 8719 10122
subst 10425 10419 10379 10426 10423
subst 10392 10419 10417 10424 10427
subst 10392 10417 10394 10418 10428
subst 10392 10394 9992 10416 10429
refl 10380
law 10431
subst 10391 10379 9992 10430 10432
subst 10383 10384 10008 10389 10433
+ 10365 1
* 112 10435
+ 10381 386
= 10436 10437
spec 8922 10361 8923
spec 10438 5 10439
subst 10378 10380 10008 10434 10440
refl 10375
law 10442
subst 10377 10370 10008 10441 10443
+ 1 10372
= 10373 10445
refl 10371
law 10447
subst 10446 70 9993 10117 10448
subst 10374 10375 10014 10444 10449
spec 8922 1 8923
spec 8091 10362 10451
subst 10369 10371 10014 10450 10452
subst 10369 10014 9995 10031 10453
= 9987 386
= 9986 1
+ 10362 1
+ 10366 5
= 10458 1
+ 10361 13
+ 10365 8
+ 5 10435
= 10461 10462
* 17 8722
+ 10464 8
+ 10464 1
+ 5 10466
= 10465 10467
all 10468
spec 34 10361 1164
spec 10469 1 10470
spec 10463 5 10471
+ 10361 8
+ 10365 18
= 10474 10435
refl 10473
law 10476
subst 10475 8 13 4065 10477
+ 10366 1
+ 10365 25
= 10479 10480
+ 10464 5
+ 10482 1
= 10483 10465
all 10484
spec 23 10361 1164
spec 10485 5 10486
spec 10481 1 10487
subst 10459 10473 10460 10478 10488
subst 10459 10460 10363 10472 10489
= 9986 13
= 9985 1
* 5 10002
* 17 10005
= 10494 1
+ 5 10361
spec 4063 10361 4064
* 5 9993
+ 8075 10498
* 17 8695
+ 8078 10500
= 10501 1
+ 5 10498
+ 17 10500
= 10504 25
= 10500 1
* 64 17
spec 9025 17 9026
* 59 17
* 69 112
= 10510 9192
refl 10509
law 10512
subst 10511 59 64 10085 10513
= 1 10510
spec 84 17 10095
subst 10515 10509 10498 10516 10513
subst 10506 10509 10507 10514 10517
subst 10506 10507 10361 10508 10518
refl 10503
law 10520
subst 10505 10498 10361 10519 10521
+ 1 10500
= 10501 10523
refl 10499
law 10525
subst 10524 8075 5 8101 10526
subst 10502 10503 10496 10522 10527
spec 8108 9993 8109
subst 10495 10499 10496 10528 10529
subst 10495 10496 10362 10497 10530
= 9985 70
refl 492
law 10533
subst 10532 491 10002 10236 10534
subst 10492 10493 10362 10531 10535
refl 493
law 10537
subst 10491 492 10362 10536 10538
subst 10456 10457 10363 10490 10539
refl 494
law 10541
subst 10455 493 10363 10540 10542
subst 10360 10364 9995 10454 10543
refl 495
law 10545
subst 10359 494 9995 10544 10546
subst 9989 10341 10278 10358 10547
subst 9989 10278 9996 10340 10548
subst 9989 9996 497 10277 10549
gen 10550
gen 10551
gen 10552
mp 501 9983 10553
intro 10554
* 1292 5
* 800 1
s 10557
= 10556 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
= 58 225
imp 10566 89
all 10567
spec 6952 193 1164
mp 345 10569 3298
imp 635 186
imp 6805 10571
spec 2471 17 2472
spec 10572 112 10573
+ 193 5
= 10575 17
spec 510 5 1164
+ 6 17
= 10578 1
+ 51 13
+ 168 5
= 1 10581
= 10581 1
+ 3188 5
= 10584 1
+ 51 18
= 10586 341
refl 9535
law 10588
subst 10587 8 13 4065 10589
+ 3188 1
+ 51 25
= 10591 10592
spec 10040 5 10041
spec 10593 1 10594
subst 10585 9535 10580 10590 10595
= 10581 13
refl 7
law 10598
subst 10597 6 5745 5762 10599
subst 10583 10038 10580 10596 10600
subst 10582 7 10580 10601 10599
+ 341 5
spec 10040 1 10041
spec 10039 5 10604
= 10578 42
refl 10575
law 10607
subst 10606 193 341 3296 10608
subst 10579 10603 10580 10605 10609
subst 10579 10580 7 10602 10610
subst 10579 7 17 1164 10611
mp 10576 10577 10612
intro 10613
mp 512 10574 10614
mp 947 10615 1164
mp 2573 10570 10616
* 7101 5
s 9908
= 10618 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
* 1292 1
* 1291 1291
* 1291 10628
s 10629
= 10627 10630
imp 10631 89
all 10632
= 341 1291
imp 10634 89
all 10635
imp 10636 89
spec 440 469 1164
= 341 231
imp 10639 89
all 10640
imp 10641 89
imp 377 10642
imp 7628 10643
spec 384 168 1164
spec 10644 225 10645
mp 7624 10646 7659
mp 6999 10647 1164
mp 10637 10638 10648
* 226 690
s 10650
* 10651 5
s 9893
= 10652 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
* 223 17
* 223 7100
* 10661 10662
+ 10663 5
* 7101 10664
= 10665 10619
imp 10666 89
all 10667
imp 10668 89
* 246 5
* 246 1291
* 10670 10671
+ 10672 1
spec 10658 10673 1164
* 1292 10673
* 800 10672
s 10676
= 10675 10677
spec 10667 10672 1164
= 10665 1
* 1292 10672
+ 10681 10627
* 7101 10663
+ 10683 10618
= 10684 1
+ 10681 10630
* 7100 7100
* 7100 10687
s 10688
+ 10683 10689
= 10690 1
* 587 10672
s 10692
+ 10681 10693
* 849 10663
s 10695
+ 10683 10696
= 10697 1
+ 1292 587
* 10699 10672
s 10700
+ 7101 849
* 10702 10663
s 10703
* 1 10663
s 10705
= 10704 10706
= 1 1515
= 1515 1
+ 246 168
* 10710 586
s 10711
+ 223 246
* 10713 593
s 10714
= 10715 1
+ 1291 587
s 10717
= 1 10702
+ 7101 1
+ 7100 1
s 10721
= 10720 10722
spec 11 1291 1164
spec 10723 587 10724
refl 10699
law 10726
subst 10719 10699 10718 10725 10727
= 10715 193
* 10713 1
+ 234 251
= 10730 10731
+ 226 5
* 10733 1
* 226 1
+ 10735 59
= 10734 10736
all 10737
spec 80 246 1164
spec 10738 168 10739
spec 10732 586 10740
refl 10712
law 10742
subst 10729 10711 10717 10741 10743
subst 10716 10718 10699 10728 10744
* 1 593
s 10746
= 1515 10747
+ 246 17
s 10749
= 1 10713
addS 246 17
law 10752
refl 10710
law 10754
subst 10751 10710 10750 10753 10755
= 226 193
+ 223 112
= 1 10758
refl 10749
law 10760
subst 10759 10749 127 1164 10761
refl 223
law 10763
subst 10757 127 10749 10762 10764
subst 8252 10750 10710 10756 10765
refl 800
law 10767
subst 10748 223 10710 10766 10768
subst 10709 10712 10699 10745 10769
subst 10708 800 10699 10770 10768
refl 10701
law 10772
subst 10707 10699 800 10771 10773
+ 10681 10692
s 10775
+ 10683 10695
s 10777
= 10778 193
= 1 10703
* 10702 1
* 7101 1
* 849 1
+ 10782 10783
= 10781 10784
+ 10651 5
* 10786 1
* 10651 1
+ 10788 59
= 10787 10789
all 10790
spec 80 1292 1164
spec 10791 587 10792
spec 10785 10672 10793
refl 10700
law 10795
subst 10780 10700 10775 10794 10796
refl 10776
law 10798
subst 10779 10775 10700 10797 10799
addS 10681 10692
law 10801
subst 10698 10776 10701 10800 10802
subst 10698 10701 10677 10774 10803
+ 10683 193
= 10690 10805
= 1 10695
= 10695 1
* 168 10670
* 586 10671
* 10809 10810
* 593 10662
* 1 10812
= 10813 10688
* 246 10661
= 1 10815
= 10815 1
* 168 5
* 246 10818
* 246 17
* 223 10820
= 10821 234
refl 10819
law 10823
subst 10822 10818 586 1164 10824
+ 10365 8695
+ 8719 10826
+ 5 10827
= 1 10821
= 10821 1
+ 5 8719
* 1444 10831
* 8223 8702
= 10833 1
+ 10831 10826
+ 8702 1
+ 17 10057
= 10836 10837
spec 4111 8719 4112
spec 10838 10826 10839
* 51 10831
* 112 10831
+ 10841 10842
* 51 8702
* 127 8702
+ 10844 10845
= 10846 1
+ 10831 10842
+ 8702 10845
= 10849 10836
= 10845 1
+ 8695 10365
+ 1 8720
= 10025 10853
spec 15 8695 1164
spec 10854 10365 10855
* 112 8719
+ 148 10857
* 127 8697
+ 146 10859
= 10860 1
+ 8695 10857
+ 8720 10859
= 10863 10025
= 10859 1
* 5 442
* 17 8690
= 10867 70
refl 10866
law 10869
subst 10868 442 8697 9097 10870
* 8695 17
* 8720 1
* 17 8566
= 10873 10874
spec 10093 112 10094
spec 10875 17 10876
* 148 17
* 146 112
= 10879 9192
refl 10878
law 10881
subst 10880 148 8695 9433 10882
= 1 10879
* 146 1
* 127 70
= 10885 10886
spec 9408 5 9409
spec 10887 17 10888
subst 10884 10878 10857 10889 10882
subst 10865 10878 10872 10883 10890
subst 10865 10872 10866 10877 10891
subst 10865 10866 10365 10871 10892
refl 10862
law 10894
subst 10864 10857 10365 10893 10895
+ 1 10859
= 10860 10897
refl 10858
law 10899
subst 10898 148 8695 9433 10900
subst 10861 10862 10852 10896 10901
* 127 25
+ 146 8566
= 10903 10904
* 225 8
+ 8568 8238
= 10906 10907
all 10908
spec 74 112 1164
spec 10909 5 10910
spec 10905 8719 10911
subst 10851 10858 10852 10902 10912
subst 10851 10852 10826 10856 10913
refl 10848
law 10915
subst 10850 10842 10826 10914 10916
+ 1 10845
= 10846 10918
= 10844 1
* 51 8719
+ 8528 10921
+ 898 9479
= 10923 1
+ 5 10921
+ 17 9479
= 10926 25
spec 56 8719 1164
refl 10925
law 10929
subst 10927 10921 8719 10928 10930
+ 1 9479
= 10923 10932
refl 10922
law 10934
subst 10933 8528 5 9493 10935
subst 10924 10925 10831 10931 10936
spec 9500 8719 9506
subst 10920 10922 10831 10937 10938
refl 10843
law 10940
subst 10919 10841 10831 10939 10941
subst 10847 10848 10835 10917 10942
spec 9601 10831 9602
subst 10834 10843 10835 10943 10944
subst 10834 10835 10828 10840 10945
* 1444 10818
* 8223 10820
= 10948 9599
= 10820 1
* 3188 5
* 1444 17
= 10952 1
+ 8528 69
+ 898 442
= 10955 1
+ 5 69
+ 17 442
= 10958 25
refl 10957
law 10960
subst 10959 69 8719 10266 10961
= 10955 10390
refl 10954
law 10964
subst 10963 8528 5 9493 10965
subst 10956 10957 10831 10962 10966
= 9580 9583
spec 8244 17 8245
spec 10968 5 10969
subst 10953 10954 10831 10967 10970
= 10820 9993
refl 10818
law 10973
subst 10972 168 3188 3210 10974
subst 10950 10951 10831 10971 10975
refl 10947
law 10977
subst 10949 10818 10831 10976 10978
* 1 10820
= 10821 10980
subst 10981 246 1444 1468 10824
subst 10830 10947 10832 10979 10982
subst 10830 10832 10828 10946 10983
subst 10829 10819 10828 10984 10824
+ 5 8695
* 3188 10986
+ 17 8720
* 1444 10988
= 10989 1
+ 8719 10365
+ 10986 10991
+ 8697 10464
+ 10988 10993
= 10994 1
+ 8695 10991
+ 5 10996
+ 8720 10993
+ 17 10998
= 10999 25
= 10998 1
+ 8719 10852
+ 8720 10464
+ 8697 11003
= 11004 10057
refl 11002
law 11006
subst 11005 10852 10826 10856 11007
+ 8720 10057
+ 8697 10025
= 11009 11010
+ 8835 8
+ 8835 1
+ 5 11013
= 11012 11014
all 11015
spec 34 8695 1164
spec 11016 8719 11017
spec 11011 10365 11018
subst 11001 11002 10827 11008 11019
refl 10997
law 11021
subst 11000 10996 10827 11020 11022
+ 10988 1
+ 17 10025
= 11024 11025
spec 4111 8695 4112
spec 11026 10991 11027
subst 10995 10997 10828 11023 11028
* 51 10986
* 17 10986
+ 11030 11031
* 51 10988
* 112 10988
+ 11033 11034
= 11035 1
+ 10986 11031
+ 10988 11034
= 11038 11024
= 11034 1
+ 69 10500
* 112 8720
+ 442 11042
= 11043 1
+ 8719 10500
+ 8697 11042
= 11046 10057
= 11042 1
* 8719 112
spec 10131 112 10132
* 442 127
= 11051 8558
refl 10510
law 11053
subst 11052 69 8719 10266 11054
= 1 11051
spec 10408 112 10409
subst 11056 10510 10500 11057 11054
subst 11048 10510 11049 11055 11058
subst 11048 11049 10365 11050 11059
refl 11045
law 11061
subst 11047 10500 10365 11060 11062
+ 1 11042
= 11043 11064
refl 11041
law 11066
subst 11065 69 8719 10266 11067
subst 11044 11045 10991 11063 11068
* 112 25
+ 442 386
= 11070 11071
spec 8922 5 8923
spec 11072 8695 11073
subst 11040 11041 10991 11069 11074
refl 11037
law 11076
subst 11039 11031 10991 11075 11077
+ 1 11034
= 11035 11079
= 11033 1
+ 8528 10168
* 51 8720
+ 898 11083
= 11084 1
+ 5 10168
+ 17 11083
= 11087 25
spec 56 8695 1164
refl 11086
law 11090
subst 11088 10168 8695 11089 11091
+ 1 11083
= 11084 11093
refl 11082
law 11095
subst 11094 8528 5 9493 11096
subst 11085 11086 10986 11092 11097
spec 9500 8695 9506
subst 11081 11082 10986 11098 11099
refl 11032
law 11101
subst 11080 11030 10986 11100 11102
subst 11036 11037 10992 11078 11103
spec 10968 10986 10969
subst 10990 11032 10992 11104 11105
subst 10990 10992 10828 11029 11106
* 3188 10670
* 1444 10661
= 11109 9580
= 10661 1
* 1444 5
* 8223 17
= 11113 1
+ 8528 148
+ 898 146
= 11116 1
+ 5 148
+ 17 146
= 11119 25
refl 11118
law 11121
subst 11120 148 8695 9433 11122
+ 1 146
= 11116 11124
refl 11115
law 11126
subst 11125 8528 5 9493 11127
subst 11117 11118 10986 11123 11128
spec 9601 5 9602
subst 11114 11115 10986 11129 11130
= 10661 9993
refl 10670
law 11133
subst 11132 246 1444 1468 11134
subst 11111 11112 10986 11131 11135
refl 11108
law 11137
subst 11110 10670 10986 11136 11138
* 1 10661
= 10815 11140
refl 10809
law 11142
subst 11141 168 3188 3210 11143
subst 10817 11108 10987 11139 11144
subst 10817 10987 10828 11107 11145
subst 10817 10828 10819 10985 11146
subst 10817 10819 1291 10825 11147
subst 10816 10809 1291 11148 11143
* 7100 1
= 11150 10688
= 1 10812
= 10812 1
* 586 246
* 11154 1291
* 593 223
* 11156 7100
* 1 7100
= 11157 11158
* 593 1
= 11160 10746
spec 66 586 1164
spec 11161 246 11162
refl 11155
law 11164
subst 11159 11154 1291 11163 11165
= 1 11157
* 11156 1
* 593 234
= 11168 11169
* 690 5
* 11171 1
* 690 59
= 11172 11173
all 11174
spec 86 586 1164
spec 11175 246 11176
spec 11170 1291 11177
subst 11167 11155 10810 11178 11165
subst 11153 11155 10628 11166 11179
refl 10810
law 11181
subst 11152 10810 10628 11180 11182
refl 10629
law 11184
subst 11151 10628 10810 11183 11185
subst 10814 1291 10809 11149 11186
* 10661 1
* 849 11188
* 10815 11160
= 11189 11190
* 784 59
* 690 1
* 231 11193
= 11192 11194
all 11195
* 226 17
* 11197 59
* 6344 70
= 11198 11199
all 11200
all 11201
spec 448 168 1164
spec 11202 586 11203
spec 11196 10670 11204
spec 11191 10671 11205
subst 10808 10811 10629 11187 11206
refl 10692
law 11208
subst 10807 10692 10629 11207 11209
refl 10686
law 11211
subst 10806 10629 10692 11210 11212
subst 10691 10694 10677 10804 11213
+ 10683 1
= 10684 11215
refl 10682
law 11217
subst 11216 10627 10630 1164 11218
subst 10685 10686 10677 11214 11219
+ 10663 1
* 7101 11221
+ 10683 10782
= 11222 11223
* 10651 8
+ 10652 10788
= 11225 11226
all 11227
spec 74 1292 1164
spec 11228 10672 11229
spec 11224 1 11230
subst 10680 10682 10677 11220 11231
mp 10678 10679 11232
intro 11233
mp 10669 10674 11234
intro 11235
mp 10660 1164 11236
intro 11237
gen 11238
mp 10633 10649 11239
intro 11240
dne 11241
mp 10626 1164 11242
intro 11243
gen 11244
mp 10568 10617 11245
intro 11246
dne 11247
mp 10565 1164 11248
intro 11249
gen 11250
mp 218 1164 11251
intro 11252
dne 11253
intro 11254
intro 11255
intro 11256
intro 11257
gen 11258
gen 11259
gen 11260
gen 11261
mp 490 10555 11262
intro 11263
* 8690 69
= 11265 1
* 112 83
* 112 69
* 127 11268
= 11269 1
* 112 9024
* 146 148
= 1 11272
spec 10887 70 10888
refl 444
law 11275
subst 11273 444 11271 11274 11276
= 11269 8566
= 11268 1
* 17 148
= 1 11280
= 11280 1
= 11280 70
refl 9024
law 11284
subst 11283 70 9993 10117 11285
subst 11282 10498 10361 10519 11286
subst 11281 9024 10361 11287 11285
* 17 64
= 10857 1
* 1 69
= 10866 59
refl 11291
law 11293
subst 11292 69 8719 10266 11294
* 9993 5
spec 10109 5 10110
* 70 5
= 10878 9993
refl 11298
law 11300
subst 11299 70 9993 10117 11301
= 1 10878
spec 10092 5 10122
subst 11303 11298 11289 11304 11301
subst 11290 11298 11296 11302 11305
subst 11290 11296 11291 11297 11306
subst 11290 11291 10361 11295 11307
= 11268 386
refl 83
law 11310
subst 11309 59 64 10085 11311
subst 11279 11289 10361 11308 11312
subst 11279 10361 9024 11288 11313
refl 11267
law 11315
subst 11278 83 9024 11314 11316
subst 11270 11271 444 11277 11317
spec 9407 59 9410
subst 11266 11267 444 11318 11319
gen 11320
gen 11321
gen 11322
gen 11323
mp 449 11264 11324
intro 11325
spec 431 1 1164
mp 377 11327 1164
* 168 1
* 17 9990
s 11330
= 11329 11331
imp 11332 89
all 11333
imp 11334 89
s 59
* 6 11336
= 11337 435
spec 11333 11336 1164
s 64
* 193 11340
* 1 1
* 1 11342
s 11343
= 11341 11344
subst 2569 5 193 1164 2652
s 6
* 6 5
s 11348
* 11347 11349
= 11350 1
+ 11342 11343
+ 11342 11352
+ 11342 11353
+ 1 11354
+ 1 11355
+ 1 11356
+ 51 11357
+ 51 11358
* 193 193
* 193 11360
s 11361
* 6 6
* 6 11363
s 11364
= 1 11365
= 11365 1
+ 11358 51
+ 433 434
+ 433 11369
+ 433 11370
+ 5 11371
+ 5 11372
+ 5 11373
+ 51 11374
+ 11375 51
= 11376 1
+ 11357 51
+ 51 11378
+ 11374 51
+ 51 11380
= 11381 341
= 11380 1
+ 51 11356
+ 1 11384
spec 9536 11356 9538
+ 11356 51
+ 1 11387
+ 11373 51
+ 5 11389
= 11390 8
= 11389 1
+ 51 11355
+ 1 11393
spec 9536 11355 9538
+ 11355 51
+ 1 11396
+ 11372 51
+ 5 11398
= 11399 8
= 11398 1
+ 51 11354
+ 1 11402
spec 9536 11354 9538
+ 11354 51
+ 1 11405
+ 11371 51
+ 5 11407
= 11408 8
= 11407 1
+ 51 11353
+ 11342 11411
+ 433 341
+ 433 1
+ 51 11414
= 11413 11415
+ 9990 8
+ 9990 1
+ 5 11418
= 11417 11419
all 11420
spec 34 11342 1164
spec 11421 51 11422
spec 11416 11353 11423
+ 11353 51
+ 11342 11425
+ 11370 51
+ 433 11427
= 11428 11414
= 11427 1
+ 51 11352
+ 11342 11431
spec 11416 11352 11423
+ 11352 51
+ 11342 11434
+ 11369 51
+ 433 11436
= 11437 11414
= 11436 1
+ 51 11343
+ 11342 11440
spec 11416 11343 11423
+ 11343 51
+ 11342 11443
+ 434 51
+ 433 11445
= 11446 11414
+ 434 1
+ 1 434
= 11448 11449
spec 15 11343 1164
spec 11450 51 11451
refl 11444
law 11453
subst 11447 11443 11440 11452 11454
+ 11369 1
+ 433 11448
= 11456 11457
+ 9990 5
+ 11459 1
= 11460 11417
all 11461
spec 23 11342 1164
spec 11462 11343 11463
spec 11458 51 11464
subst 11439 11444 11441 11455 11465
subst 11439 11441 11431 11442 11466
refl 11435
law 11468
subst 11438 11434 11431 11467 11469
+ 11370 1
+ 433 11456
= 11471 11472
spec 11462 11352 11463
spec 11473 51 11474
subst 11430 11435 11432 11470 11475
subst 11430 11432 11411 11433 11476
refl 11426
law 11478
subst 11429 11425 11411 11477 11479
+ 11371 1
+ 433 11471
= 11481 11482
spec 11462 11353 11463
spec 11483 51 11484
subst 11410 11426 11412 11480 11485
subst 11410 11412 11402 11424 11486
refl 11406
law 11488
subst 11409 11405 11402 11487 11489
+ 11372 1
+ 5 11481
= 11491 11492
spec 22 11354 4052
spec 11493 51 11494
subst 11401 11406 11403 11490 11495
subst 11401 11403 11393 11404 11496
refl 11397
law 11498
subst 11400 11396 11393 11497 11499
+ 11373 1
+ 5 11491
= 11501 11502
spec 22 11355 4052
spec 11503 51 11504
subst 11392 11397 11394 11500 11505
subst 11392 11394 11384 11395 11506
refl 11388
law 11508
subst 11391 11387 11384 11507 11509
+ 11374 1
+ 5 11501
= 11511 11512
spec 22 11356 4052
spec 11513 51 11514
subst 11383 11388 11385 11510 11515
subst 11383 11385 11358 11386 11516
refl 11379
law 11518
subst 11382 11378 11358 11517 11519
+ 11375 1
+ 51 11511
= 11521 11522
spec 10040 11357 10041
spec 11523 51 11524
subst 11377 11379 11359 11520 11525
s 11358
= 1 11376
+ 11358 0
s 11529
+ 11375 0
s 11531
= 11532 193
add0 11358
law 11534
refl 11530
law 11536
subst 11533 11529 11358 11535 11537
addS 11358 0
law 11539
subst 11377 11530 11527 11538 11540
refl 11368
law 11542
subst 11528 11368 11527 11541 11543
= 11365 193
= 11364 1
+ 1 11342
+ 1 11547
+ 51 11548
* 341 11549
+ 5 433
+ 5 11551
+ 51 11552
* 5745 11553
= 11554 1
+ 1 11353
+ 11549 11556
+ 5 11370
+ 11553 11558
= 11559 1
+ 11548 11556
+ 51 11561
+ 11552 11558
+ 51 11563
= 11564 341
= 11563 1
+ 11547 11556
+ 1 11567
+ 11551 11558
+ 5 11569
= 11570 8
= 11569 1
+ 11342 11556
+ 1 11573
+ 433 11558
+ 5 11575
= 11576 8
+ 433 8
+ 5 11414
= 11578 11579
spec 11421 1 11422
spec 11580 11353 11581
refl 11574
law 11583
subst 11577 11573 11355 11582 11584
+ 11551 1
= 11586 11579
spec 22 11342 4052
spec 11587 11556 11588
subst 11572 11574 11356 11585 11589
refl 11568
law 11591
subst 11571 11567 11356 11590 11592
+ 11552 1
+ 5 11586
= 11594 11595
spec 22 11547 4052
spec 11596 11556 11597
subst 11566 11568 11357 11593 11598
refl 11562
law 11600
subst 11565 11561 11357 11599 11601
+ 11553 1
+ 51 11594
= 11603 11604
spec 10040 11548 10041
spec 11605 11556 11606
subst 11560 11562 11358 11602 11607
* 51 11549
* 1 11549
+ 11609 11610
* 51 11553
* 5 11553
+ 11612 11613
= 11614 1
+ 11549 11610
+ 11553 11613
= 11617 11603
= 11613 1
* 1 11548
+ 52 11620
* 5 11552
+ 8075 11622
= 11623 1
+ 1 11620
+ 5 11622
= 11626 8
= 11622 1
* 1 11547
+ 11342 11629
* 5 11551
+ 433 11631
= 11632 11414
* 5 8
+ 433 59
= 11634 11635
spec 73 1 8129
spec 11636 11342 11637
refl 11630
law 11639
subst 11633 11629 11352 11638 11640
spec 11636 11547 11637
subst 11628 11630 11353 11641 11642
refl 11625
law 11644
subst 11627 11620 11353 11643 11645
+ 1 11622
= 11623 11647
refl 11621
law 11649
subst 11648 52 1 8137 11650
subst 11624 11625 11556 11646 11651
spec 8144 11548 8145
subst 11619 11621 11556 11652 11653
refl 11616
law 11655
subst 11618 11610 11556 11654 11656
+ 1 11613
= 11614 11658
= 11612 1
* 51 11548
+ 10165 11661
* 51 11552
+ 10165 11663
= 11664 1
+ 51 11661
+ 51 11663
= 11667 341
= 11663 1
* 51 11547
+ 55 11670
* 51 11551
+ 8528 11672
= 11673 1
+ 1 11670
+ 5 11672
= 11676 8
= 11672 1
* 51 11342
+ 55 11679
* 51 433
+ 8528 11681
= 11682 1
+ 1 11679
+ 5 11681
= 11685 8
spec 56 11342 1164
refl 11684
law 11688
subst 11686 11679 11342 11687 11689
+ 1 11681
= 11682 11691
refl 11680
law 11693
subst 11692 55 1 8625 11694
subst 11683 11684 11547 11690 11695
spec 9504 1 9505
spec 9503 11342 11697
subst 11678 11680 11547 11696 11698
refl 11675
law 11700
subst 11677 11670 11547 11699 11701
+ 1 11672
= 11673 11703
refl 11671
law 11705
subst 11704 55 1 8625 11706
subst 11674 11675 11548 11702 11707
spec 9503 11547 11697
subst 11669 11671 11548 11708 11709
refl 11666
law 11711
subst 11668 11661 11548 11710 11712
+ 1 11663
= 11664 11714
refl 11662
law 11716
subst 11715 10165 51 10180 11717
subst 11665 11666 11549 11713 11718
spec 10187 11548 10188
subst 11660 11662 11549 11719 11720
refl 11611
law 11722
subst 11659 11609 11549 11721 11723
subst 11615 11616 11557 11657 11724
spec 8244 1 8245
spec 8243 11549 11726
subst 11555 11611 11557 11725 11727
subst 11555 11557 11358 11608 11728
* 341 11360
* 5745 11363
= 11731 8241
= 11363 1
* 341 341
* 5745 5745
= 11735 1
+ 341 11547
spec 10039 11547 10604
* 1 341
+ 10185 11739
* 51 5745
* 5 5745
+ 11741 11742
= 11743 1
+ 341 11739
+ 5745 11742
= 11746 10038
= 11742 1
+ 52 11342
+ 8075 433
+ 1 433
= 11750 11751
refl 11749
law 11753
subst 11752 52 1 8137 11754
spec 8144 1 8145
subst 11748 11749 11547 11755 11756
refl 11745
law 11758
subst 11747 11739 11547 11757 11759
+ 1 11742
= 11743 11761
= 11741 1
+ 10165 8528
= 11764 1
+ 51 55
+ 51 8528
= 11767 341
refl 11766
law 11769
subst 11768 55 1 8625 11770
+ 1 8528
= 11764 11772
refl 10186
law 11774
subst 11773 10165 51 10180 11775
subst 11765 11766 341 11771 11776
spec 10187 1 10188
subst 11763 10186 341 11777 11778
refl 11740
law 11780
subst 11762 10185 341 11779 11781
subst 11744 11745 11737 11760 11782
spec 8243 341 11726
subst 11736 11740 11737 11783 11784
subst 11736 11737 11549 11738 11785
* 341 193
* 5745 6
= 11788 8241
refl 11787
law 11790
subst 11789 193 341 3296 11791
* 1 6
= 11363 11793
refl 11360
law 11795
subst 11794 193 341 3296 11796
subst 11733 11787 11734 11792 11797
subst 11733 11734 11549 11786 11798
refl 11730
law 11800
subst 11732 11360 11549 11799 11801
* 1 11363
= 11364 11803
refl 11361
law 11805
subst 11804 193 341 3296 11806
subst 11546 11730 11550 11802 11807
subst 11546 11550 11358 11729 11808
refl 11362
law 11810
subst 11545 11361 11358 11809 11811
subst 11367 11527 11368 11544 11812
subst 11367 11368 11359 11526 11813
subst 11366 11362 11359 11814 11811
+ 51 341
+ 51 11547
* 11816 11817
+ 51 5745
+ 51 11551
* 11819 11820
= 11821 1
+ 1 11556
+ 51 11823
+ 11817 11824
+ 5 11558
+ 51 11826
+ 11820 11827
= 11828 1
+ 11547 11824
+ 51 11830
+ 11551 11827
+ 51 11832
= 11833 341
= 11832 1
+ 11342 11824
+ 1 11836
+ 433 11827
+ 5 11838
= 11839 8
= 11838 1
+ 11342 11823
+ 51 11842
+ 433 11826
+ 51 11844
= 11845 341
= 11844 1
spec 11580 11556 11581
subst 11847 11574 11356 11585 11848
refl 11843
law 11850
subst 11846 11842 11356 11849 11851
spec 11416 11823 11423
subst 11841 11843 11384 11852 11853
refl 11837
law 11855
subst 11840 11836 11384 11854 11856
spec 11587 11824 11588
subst 11835 11837 11385 11857 11858
subst 11835 11385 11358 11386 11859
refl 11831
law 11861
subst 11834 11830 11358 11860 11862
+ 11820 1
+ 51 11586
= 11864 11865
spec 10040 11547 10041
spec 11866 11824 11867
subst 11829 11831 11359 11863 11868
* 51 11817
* 341 11817
+ 11870 11871
* 51 11820
* 5745 11820
+ 11873 11874
= 11875 1
+ 11817 11871
+ 11820 11874
= 11878 11864
= 11874 1
+ 1 11352
+ 11817 11881
+ 5 11369
+ 11820 11883
= 11884 1
+ 11547 11881
+ 51 11886
+ 11551 11883
+ 51 11888
= 11889 341
= 11888 1
+ 11342 11881
+ 1 11892
+ 433 11883
+ 5 11894
= 11895 8
spec 11580 11352 11581
refl 11893
law 11898
subst 11896 11892 11556 11897 11899
spec 11587 11881 11588
subst 11891 11893 11823 11900 11901
refl 11887
law 11903
subst 11890 11886 11823 11902 11904
spec 11866 11881 11867
subst 11885 11887 11824 11905 11906
* 1 11817
+ 11870 11908
* 5 11820
+ 11873 11910
= 11911 1
+ 11817 11908
+ 11820 11910
= 11914 11864
= 11910 1
+ 52 11629
+ 8075 11631
= 11918 1
+ 1 11629
+ 5 11631
= 11921 8
refl 11920
law 11923
subst 11922 11629 11352 11638 11924
+ 1 11631
= 11918 11926
refl 11917
law 11928
subst 11927 52 1 8137 11929
subst 11919 11920 11881 11925 11930
spec 8144 11547 8145
subst 11916 11917 11881 11931 11932
refl 11913
law 11934
subst 11915 11908 11881 11933 11935
+ 1 11910
= 11911 11937
= 11873 1
+ 10165 11670
+ 10165 11672
= 11941 1
+ 51 11670
+ 51 11672
= 11944 341
refl 11943
law 11946
subst 11945 11670 11547 11699 11947
= 11941 11703
refl 11940
law 11950
subst 11949 10165 51 10180 11951
subst 11942 11943 11817 11948 11952
spec 10187 11547 10188
subst 11939 11940 11817 11953 11954
refl 11909
law 11956
subst 11938 11870 11817 11955 11957
subst 11912 11913 11882 11936 11958
spec 8243 11817 11726
subst 11880 11909 11882 11959 11960
subst 11880 11882 11824 11907 11961
refl 11877
law 11963
subst 11879 11871 11824 11962 11964
+ 1 11874
= 11875 11966
refl 11872
law 11968
subst 11967 11870 11817 11955 11969
subst 11876 11877 11825 11965 11970
* 11819 1
+ 55 8241
= 11972 11973
spec 8244 341 8245
spec 11974 11817 11975
subst 11822 11872 11825 11971 11976
subst 11822 11825 11359 11869 11977
* 193 1
s 11979
* 11816 11980
* 11819 11349
= 11982 11972
= 11349 1
+ 11547 51
+ 11551 51
= 11986 1
+ 51 11342
+ 1 11988
spec 9536 11342 9538
+ 11342 51
+ 1 11991
+ 433 51
+ 5 11993
= 11994 8
= 11414 11751
spec 15 11342 1164
spec 11996 51 11997
refl 11992
law 11999
subst 11995 11991 11988 11998 12000
spec 11587 51 11588
subst 11987 11992 11989 12001 12002
subst 11987 11989 11817 11990 12003
s 11547
= 1 11986
+ 11547 0
s 12007
+ 11551 0
s 12009
= 12010 193
add0 11547
law 12012
refl 12008
law 12014
subst 12011 12007 11547 12013 12015
addS 11547 0
law 12017
subst 11987 12008 12005 12016 12018
refl 11985
law 12020
subst 12006 11985 12005 12019 12021
= 11349 193
= 11348 1
* 341 1
* 5745 5
= 12026 1
+ 55 11342
+ 8528 433
= 12029 11751
refl 12028
law 12031
subst 12030 55 1 8625 12032
spec 8243 1 11726
subst 12027 12028 11547 12033 12034
= 11348 64
refl 11979
law 12037
subst 12036 193 341 3296 12038
subst 12024 12025 11547 12035 12039
refl 11980
law 12041
subst 12023 11979 11547 12040 12042
subst 11984 12005 11985 12022 12043
subst 11984 11985 11817 12004 12044
refl 11981
law 12046
subst 11983 11980 11817 12045 12047
* 1 11349
= 11350 12049
s 193
= 11347 1
+ 341 51
+ 5745 51
= 12054 1
+ 51 3139
+ 51 3184
= 12057 341
refl 12056
law 12059
subst 12058 3139 341 3282 12060
spec 10039 51 10604
subst 12055 12056 11816 12061 12062
s 341
= 1 12054
+ 341 0
s 12066
+ 5745 0
s 12068
= 12069 193
add0 341
law 12071
refl 12067
law 12073
subst 12070 12066 341 12072 12074
addS 341 0
law 12076
subst 12055 12067 12064 12075 12077
refl 12053
law 12079
subst 12065 12053 12064 12078 12080
= 11347 193
refl 12051
law 12083
subst 12082 193 341 3296 12084
subst 12052 12064 12053 12081 12085
subst 12052 12053 11816 12063 12086
* 12051 11980
refl 12088
law 12089
subst 12050 12051 11816 12087 12090
subst 11351 11981 11818 12048 12091
subst 11351 11818 11359 11978 12092
subst 11351 11359 11362 11815 12093
subst 11345 193 5 11346 12094
mp 11338 11339 12095
intro 12096
mp 11335 1164 12097
intro 12098
gen 12099
mp 196 11328 12100
intro 12101
dne 12102
intro 12103
gen 12104
mp 441 11326 12105
intro 12106
spec 198 1 1164
spec 2676 1 2677
mp 377 12109 1164
mp 2674 12110 2832
intro 12111
mp 192 12108 12112
intro 12113
gen 12114
mp 432 12107 12115
intro 12116
imp 5735 416
imp 377 12118
all 12119
imp 12120 420
imp 12121 89
imp 12122 89
imp 377 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 428 12128
all 12129
imp 1213 416
imp 377 12131
all 12132
imp 12133 200
imp 12134 89
imp 12135 89
imp 377 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
ind 428
= 59 168
imp 12143 89
all 12144
imp 12145 89
imp 1213 12146
imp 377 12147
all 12148
imp 102 89
imp 12149 12150
imp 12151 89
imp 12152 89
imp 345 12153
imp 12154 89
spec 12139 193 1164
mp 345 1164 3298
spec 3275 1 3276
spec 3274 0 12158
mp 377 12159 1164
mp 1213 12160 1164
mp 3251 3252 12161
intro 12162
dne 12163
intro 12164
intro 12165
gen 12166
mp 12149 1164 12167
mp 102 12168 7415
intro 12169
mp 12152 12157 12170
intro 12171
mp 12155 12156 12172
intro 12173
mp 12141 12142 12174
imp 5549 416
imp 377 12176
all 12177
imp 12178 5722
imp 12179 89
imp 12180 89
imp 377 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
* 5 168
= 341 12187
imp 12188 89
all 12189
imp 12190 89
* 17 246
= 59 12192
imp 12193 89
all 12194
imp 12195 89
imp 5735 12196
imp 377 12197
all 12198
= 113 12187
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12199 12204
imp 12205 89
imp 12206 89
imp 12191 12207
imp 12208 89
spec 12184 11793 1164
= 341 168
imp 12211 89
all 12212
imp 12213 89
spec 384 1 1164
spec 383 6 12215
mp 377 12216 1164
spec 345 5 1164
mp 12214 12217 12218
mp 12191 1164 12219
imp 5746 89
= 70 112
imp 12222 89
all 12223
imp 12224 89
= 70 148
imp 12226 89
all 12227
imp 12228 89
imp 12225 12229
spec 397 1 1164
spec 396 5 12231
spec 12230 168 12232
imp 457 505
imp 377 12234
spec 12235 1 1164
mp 377 12236 1164
spec 399 17 2797
spec 209 168 2795
mp 5735 12239 1164
mp 12221 12240 1164
mp 263 12238 12241
mp 412 12237 12242
mp 416 12233 12243
mp 12196 1164 12244
intro 12245
= 64 12187
spec 12194 5 1164
= 9993 12192
subst 1028 1 168 1164 2806
* 1 246
= 251 12251
spec 66 168 1164
spec 12252 5 12253
subst 12249 168 1 12250 12254
mp 12247 12248 12255
intro 12256
mp 12196 1164 12257
intro 12258
mp 12221 12246 12259
intro 12260
dne 12261
intro 12262
intro 12263
gen 12264
mp 12199 1164 12265
= 8 12187
imp 12267 89
all 12268
imp 12269 89
spec 3422 1 3423
spec 7582 11793 12271
mp 121 12272 1164
spec 407 1 1164
spec 406 6 12274
mp 12214 12275 12218
mp 12270 12273 12276
mp 12203 12266 12277
intro 12278
mp 12206 12220 12279
intro 12280
mp 12209 12210 12281
intro 12282
intro 12283
mp 121 1164 1164
intro 12285
intro 12286
mp 421 1164 12287
intro 12288
dne 12289
mp 121 12284 12290
intro 12291
mp 419 1164 1164
intro 12293
intro 12294
mp 421 1164 12295
intro 12296
dne 12297
mp 419 12292 12298
intro 12299
mp 422 1164 1164
intro 12301
intro 12302
mp 424 1164 12303
intro 12304
dne 12305
mp 422 12300 12306
intro 12307
mp 424 1164 6783
intro 12309
dne 12310
mp 377 12308 12311
intro 12312
mp 425 12313 1164
mp 12186 1164 12314
intro 12315
gen 12316
mp 427 1164 12317
intro 12318
dne 12319
intro 12320
gen 12321
mp 12130 12175 12322
gen 12323
mp 430 12117 12324
intro 12325
+ 8078 1
= 12327 69
imp 12328 89
all 12329
imp 12330 89
= 25 8078
imp 12332 89
all 12333
imp 12334 89
= 113 8908
imp 12336 89
all 12337
imp 12338 89
+ 8908 1
= 12340 5
imp 12341 89
all 12342
imp 12343 89
imp 12344 121
imp 12339 12345
spec 7583 8075 7584
spec 12346 59 12347
= 5 8075
imp 3186 121
spec 110 5 1164
spec 12350 8075 12351
= 1 8078
refl 8075
law 12354
subst 12353 8075 5 8101 12355
mp 12349 12352 12356
mp 12335 12348 12357
= 12340 148
imp 12359 89
all 12360
imp 12361 89
imp 377 12362
imp 5774 12363
= 147 8919
imp 12365 89
all 12366
imp 12367 89
imp 108 12368
imp 5784 12369
all 12370
* 225 17
+ 12372 1
= 12373 148
imp 12374 89
all 12375
imp 12376 89
imp 108 12377
imp 5796 12378
all 12379
all 12380
spec 157 5 1164
spec 12381 5 12382
spec 12371 51 12383
spec 12364 1 12384
mp 5770 12385 5811
mp 377 12386 1164
mp 12331 12358 12387
intro 12388
gen 12389
gen 12390
mp 408 12326 12391
intro 12392
= 3266 3184
imp 12394 89
all 12395
imp 12396 89
= 8787 18
imp 12398 89
all 12399
imp 12400 89
imp 12401 7580
all 12402
spec 166 5 1164
spec 12403 1 12404
spec 164 51 12405
= 169 3184
imp 12407 89
all 12408
imp 12409 89
= 3266 168
imp 12411 89
all 12412
imp 12413 89
+ 1441 1
= 12415 246
imp 12416 89
all 12417
imp 12418 89
= 12415 5
imp 12420 89
all 12421
imp 12422 89
imp 2468 12423
imp 12419 12424
+ 1442 1
= 12426 17
imp 12427 89
all 12428
imp 12429 89
= 12426 5
imp 12431 89
all 12432
imp 12433 89
imp 108 12434
imp 12430 12435
all 12436
spec 125 3184 1164
spec 12437 6 12438
spec 12425 3139 12439
= 3184 6
imp 5744 12423
spec 110 3184 1164
spec 12442 6 12443
mp 12441 12444 5766
mp 12414 12440 12445
= 7 3184
imp 12447 89
all 12448
imp 12449 89
= 665 168
imp 12451 89
all 12452
imp 12453 89
imp 186 2468
imp 12454 12455
spec 6875 193 6876
spec 12456 3139 12457
mp 173 12458 1164
= 193 3139
imp 3279 186
spec 110 193 1164
spec 12461 3139 12462
mp 12460 12463 3297
mp 12450 12459 12464
mp 12410 12446 12465
mp 12397 12406 12466
intro 12467
gen 12468
gen 12469
mp 401 12393 12470
intro 12471
= 8566 442
imp 12473 89
all 12474
imp 12475 89
* 112 64
= 12477 69
spec 12474 64 1164
* 127 8719
= 12480 1
* 386 5
* 8919 17
= 12483 9993
refl 12482
law 12485
subst 12484 386 17 1164 12486
= 1 12483
spec 9408 1 9409
spec 8954 5 12489
subst 12488 12482 12477 12490 12486
subst 12481 12482 69 12487 12491
mp 12478 12479 12492
intro 12493
mp 12476 1164 12494
intro 12495
gen 12496
mp 389 1164 12497
intro 12498
dne 12499
intro 12500
gen 12501
gen 12502
gen 12503
mp 398 12472 12504
intro 12505
+ 10165 1
= 12507 69
imp 12508 89
all 12509
imp 12510 89
= 341 10165
imp 12512 89
all 12513
imp 12514 89
= 12507 5
imp 12516 89
all 12517
imp 12518 89
imp 12519 377
imp 12515 12520
spec 3275 10165 3276
spec 12521 59 12522
= 51 10165
= 51 1
imp 12525 377
spec 110 51 1164
spec 12526 10165 12527
= 1 10165
refl 10165
law 12530
subst 12529 10165 51 10180 12531
mp 12524 12528 12532
mp 12515 12523 12533
= 12507 148
imp 12535 89
all 12536
imp 12537 89
imp 377 12538
imp 567 12539
= 7639 8919
imp 12541 89
all 12542
imp 12543 89
imp 108 12544
imp 453 12545
all 12546
spec 7654 5 7655
spec 12547 51 12548
spec 12540 1 12549
mp 373 12550 1164
mp 377 12551 1164
mp 12511 12534 12552
intro 12553
intro 12554
gen 12555
gen 12556
mp 385 12506 12557
intro 12558
imp 301 89
all 12560
+ 544 5
= 12562 17
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
imp 325 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
* 193 5
spec 357 12573 1164
spec 12572 17 12574
imp 333 89
all 12576
imp 12577 89
spec 12576 1 1164
= 12562 225
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
imp 325 12584
imp 12585 89
imp 12586 333
* 470 1
+ 12588 5
= 12589 586
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 6494 12594
imp 12595 89
imp 12596 6845
all 12597
= 294 593
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 283 12603
imp 12604 89
= 593 285
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
imp 283 12610
imp 12611 89
imp 12605 12612
all 12613
all 12614
spec 362 112 1164
spec 12615 17 12616
spec 12598 5 12617
spec 12587 1 12618
mp 301 12619 1164
mp 292 12579 12620
intro 12621
mp 12578 1164 12622
intro 12623
gen 12624
mp 12561 12575 12625
intro 12626
dne 12627
gen 12628
gen 12629
gen 12630
mp 369 12559 12631
intro 12632
mp 283 1164 1164
intro 12634
intro 12635
mp 300 1164 12636
intro 12637
dne 12638
mp 283 1164 12639
mp 298 1164 1164
intro 12641
intro 12642
mp 300 1164 12643
intro 12644
dne 12645
spec 316 1 1164
= 225 1
+ 7517 17
= 12649 42
= 544 313
spec 66 279 1164
spec 12651 1 12652
refl 294
law 12654
subst 12650 293 284 12653 12655
= 1 12649
subst 12657 294 127 1164 12655
subst 12648 294 285 12656 12658
mp 286 12647 12659
intro 12660
mp 318 1164 12661
intro 12662
gen 12663
mp 297 12646 12664
intro 12665
dne 12666
mp 289 12640 12667
intro 12668
intro 12669
gen 12670
gen 12671
gen 12672
gen 12673
mp 363 12633 12674
intro 12675
= 264 168
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 263 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 356 12686
all 12687
= 7 168
imp 12689 89
all 12690
imp 12691 89
+ 11329 5
= 12693 0
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
imp 12692 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
ind 356
+ 58 0
= 12705 0
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 345 12710
imp 12711 89
spec 12701 0 1164
* 193 0
+ 12714 0
= 12715 0
spec 12707 0 1164
* 6 0
+ 12718 0
= 12719 1
mul0 193
law 12721
add0 12714
law 12723
subst 12720 12714 0 12722 12724
mp 12716 12717 12725
intro 12726
mp 12709 12157 12727
intro 12728
mp 12712 12713 12729
intro 12730
mp 12703 12704 12731
+ 234 5
= 12733 246
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 2523 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
mp 350 1164 1164
intro 12744
intro 12745
mp 352 1164 12746
intro 12747
dne 12748
+ 10735 5
= 12750 223
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
imp 2850 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
= 6 246
imp 12761 89
+ 1166 1
= 12763 223
imp 12764 89
all 12765
imp 12766 89
+ 234 168
= 12768 246
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
imp 12767 12773
imp 12774 89
spec 12758 6 1164
imp 5747 89
+ 758 1
= 12778 5
imp 12779 89
all 12780
imp 12781 89
imp 12777 12782
imp 2468 12783
spec 210 6 1164
spec 12784 246 12785
mp 6821 12786 1164
mp 12762 12787 1164
mp 12767 1164 12788
+ 251 6
= 12790 168
spec 12770 1 1164
+ 231 168
= 12793 1
s 264
+ 231 17
s 12796
= 12797 193
refl 12795
law 12799
subst 12798 264 17 1164 12800
addS 251 5
law 12802
subst 12794 12795 168 12801 12803
mp 12791 12792 12804
intro 12805
mp 12772 12789 12806
intro 12807
mp 12775 12776 12808
intro 12809
mp 12760 1164 12810
intro 12811
+ 234 0
= 12813 246
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 7628 12818
imp 12819 89
spec 12758 0 1164
spec 345 112 1164
mp 7628 1164 12822
* 246 193
+ 12824 0
= 12825 168
spec 12815 193 1164
* 223 6
+ 12828 0
= 12829 1
+ 251 246
+ 231 223
= 12832 1
+ 64 1
+ 64 168
= 12834 12835
subst 5746 6 246 1164 5764
subst 1445 246 6 12837 1470
+ 58 6
refl 12839
law 12840
subst 12836 6 246 12838 12841
subst 12833 12790 168 12804 12842
mulS 246 1
law 12844
add0 12824
law 12846
subst 12830 12824 12831 12845 12847
subst 12830 12831 168 12843 12848
mp 12826 12827 12849
intro 12850
mp 12817 12823 12851
intro 12852
mp 12820 12821 12853
intro 12854
mp 12760 1164 12855
intro 12856
mp 12762 12812 12857
intro 12858
dne 12859
mp 12760 1164 12860
intro 12861
gen 12862
mp 349 12749 12863
intro 12864
dne 12865
intro 12866
mp 263 1164 1164
intro 12868
intro 12869
mp 352 1164 12870
intro 12871
dne 12872
mp 263 12867 12873
mp 12743 1164 12874
intro 12875
gen 12876
mp 355 1164 12877
intro 12878
dne 12879
intro 12880
gen 12881
mp 12688 12732 12882
gen 12883
mp 358 12676 12884
intro 12885
imp 97 345
spec 175 0 1164
spec 12887 1 12888
mp 97 12889 2476
gen 12890
mp 346 12886 12891
intro 12892
+ 544 17
= 12894 225
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 312 12899
imp 12900 89
+ 7681 112
= 12902 586
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 7498 12907
imp 12908 89
= 7 6920
imp 12910 89
all 12911
imp 12912 89
+ 7681 5
= 12914 586
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
imp 12913 12919
imp 12920 89
imp 12921 3186
imp 12909 12922
+ 7693 17
= 12924 593
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 6959 12929
imp 12930 89
= 7 6955
imp 12932 89
all 12933
imp 12934 89
+ 7693 5
= 12936 593
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
imp 12935 12941
imp 12942 89
imp 12943 104
imp 12931 12944
all 12945
= 252 690
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 250 12951
imp 12952 89
= 264 690
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 263 12958
imp 12959 89
imp 12960 104
imp 12953 12961
all 12962
all 12963
spec 276 127 1164
spec 12964 278 12965
spec 12946 5 12966
spec 12923 1 12967
+ 6925 5
= 586 12969
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 12913 12974
imp 12975 89
imp 12976 12921
+ 7715 5
= 12978 593
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 592 12983
imp 12984 89
imp 602 12985
all 12986
= 294 690
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
imp 283 12992
imp 12993 89
imp 2511 12994
all 12995
all 12996
spec 305 127 1164
spec 12997 112 12998
spec 12987 17 12999
spec 12977 5 13000
mp 321 13001 1164
mp 12901 12968 13002
spec 12977 1 13000
mp 333 13004 1164
mp 12586 13003 13005
intro 13006
intro 13007
gen 13008
gen 13009
gen 13010
gen 13011
gen 13012
mp 340 12893 13013
intro 13014
mp 291 1164 12636
intro 13016
dne 13017
mp 283 1164 13018
spec 12896 1 1164
= 12649 1
subst 13021 285 127 7445 12656
mp 295 13020 13022
intro 13023
mp 12898 1164 13024
intro 13025
gen 13026
mp 288 7438 13027
intro 13028
dne 13029
mp 298 13019 13030
intro 13031
intro 13032
gen 13033
gen 13034
gen 13035
gen 13036
mp 306 13015 13037
intro 13038
imp 236 89
all 13040
= 232 12796
= 1447 3190
= 127 112
imp 13043 13044
= 4119 13
= 225 5
imp 13046 13047
all 13048
spec 46 112 1164
spec 13049 17 13050
spec 13045 231 13051
+ 11197 127
= 13053 1
= 586 1
+ 10735 112
+ 11197 112
= 13056 13057
imp 412 3186
imp 121 13059
spec 214 5 1164
spec 13060 1 13061
= 665 226
imp 13063 89
all 13064
imp 13065 89
= 224 1805
imp 13067 89
all 13068
imp 13069 89
+ 6344 112
= 13071 586
+ 10735 127
= 13073 586
imp 13074 204
imp 13072 13075
imp 13070 13076
= 1544 1918
imp 13078 89
all 13079
imp 13080 89
+ 6448 127
= 13082 593
* 1805 1
+ 13084 225
= 13085 593
imp 13086 204
imp 13083 13087
imp 13081 13088
all 13089
= 1806 4148
imp 13091 89
all 13092
imp 13093 89
+ 6636 225
= 13095 690
* 1918 1
+ 13097 17
= 13098 690
imp 13099 204
imp 13096 13100
imp 13094 13101
all 13102
all 13103
= 224 4213
imp 13105 89
all 13106
imp 13107 89
* 4148 5
+ 13109 112
= 13110 738
* 4148 1
+ 13112 17
= 13113 738
imp 13114 204
imp 13111 13115
imp 13108 13116
all 13117
all 13118
all 13119
= 232 745
= 235 745
imp 13122 204
imp 13121 13123
imp 230 13124
all 13125
all 13126
all 13127
all 13128
spec 244 225 1164
spec 13129 127 13130
spec 13120 17 13131
spec 13104 112 13132
spec 13090 1 13133
spec 13077 5 13134
mp 13066 13135 1164
mp 236 13136 1164
mp 233 13137 1164
mp 108 13062 13138
= 1544 1805
imp 13140 89
all 13141
imp 13142 89
= 13053 586
= 13056 586
imp 13145 412
imp 13144 13146
imp 13143 13147
= 1806 1918
imp 13149 89
all 13150
imp 13151 89
+ 6448 225
= 13153 593
+ 13084 127
= 13155 593
imp 13156 204
imp 13154 13157
imp 13152 13158
all 13159
= 1919 4148
imp 13161 89
all 13162
imp 13163 89
+ 6636 586
= 13165 690
imp 13166 13100
imp 13164 13167
all 13168
all 13169
spec 13120 112 13131
spec 13170 17 13171
spec 13160 5 13172
spec 13148 1 13173
mp 230 13174 1164
mp 233 13175 1164
mp 236 13176 1164
mp 204 13139 13177
subst 2569 5 1 13178 2652
subst 1028 1 5 13179 2806
refl 12796
law 13181
subst 13058 5 1 13180 13182
= 1 13071
refl 235
law 13185
subst 13184 235 225 1164 13186
subst 13055 235 12796 13183 13187
subst 13054 225 12796 13188 1164
mp 13042 13052 13189
mp 5679 1164 13190
intro 13191
gen 13192
mp 13041 1164 13193
intro 13194
dne 13195
mp 37 1164 13196
intro 13197
gen 13198
mp 255 1164 13199
intro 13200
dne 13201
intro 13202
mp 268 1164 1164
intro 13204
intro 13205
mp 270 1164 13206
intro 13207
dne 13208
mp 268 13203 13209
intro 13210
mp 270 1164 12870
intro 13212
dne 13213
mp 263 13211 13214
intro 13215
mp 271 13216 1164
intro 13217
mp 256 1164 1164
intro 13219
intro 13220
mp 258 1164 13221
intro 13222
dne 13223
mp 256 13218 13224
intro 13225
mp 250 1164 1164
intro 13227
intro 13228
mp 258 1164 13229
intro 13230
dne 13231
mp 250 13226 13232
intro 13233
mp 259 13234 1164
intro 13235
intro 13236
gen 13237
gen 13238
gen 13239
gen 13240
mp 277 13039 13241
intro 13242
s 13053
+ 13244 1
= 13245 13053
imp 13246 89
all 13247
imp 13248 89
spec 181 232 1164
+ 13071 1
= 13251 13053
imp 13252 89
all 13253
imp 13254 89
= 13245 13071
imp 13256 89
all 13257
imp 13258 89
* 1805 112
+ 13260 225
s 13261
+ 13262 1
* 1805 17
+ 13264 127
= 13263 13265
imp 13266 89
all 13267
imp 13268 89
+ 13265 1
= 13270 5
imp 13271 89
all 13272
imp 13273 89
= 13263 5
imp 13275 89
all 13276
imp 13277 89
imp 13274 13278
imp 13269 13279
* 1918 127
+ 13281 586
s 13282
+ 13283 1
= 13284 17
imp 13285 89
all 13286
imp 13287 89
= 13284 5
imp 13289 89
all 13290
imp 13291 89
imp 108 13292
imp 13288 13293
all 13294
s 232
spec 125 13296 1164
spec 13295 235 13297
spec 13280 232 13298
+ 11197 226
+ 13300 1
= 13301 13071
imp 13302 89
all 13303
imp 13304 89
= 13245 13300
imp 13306 89
all 13307
imp 13308 89
+ 13260 1805
= 13263 13310
imp 13311 89
all 13312
imp 13313 89
+ 13310 1
= 13315 5
imp 13316 89
all 13317
imp 13318 89
imp 13319 13278
imp 13314 13320
spec 13295 12832 13297
spec 13321 235 13322
+ 11197 223
+ 13324 1
= 13325 13300
imp 13326 89
all 13327
imp 13328 89
= 13245 13324
imp 13330 89
all 13331
imp 13332 89
+ 13260 226
= 13263 13334
imp 13335 89
all 13336
imp 13337 89
+ 13334 1
= 13339 5
imp 13340 89
all 13341
imp 13342 89
imp 13343 13278
imp 13338 13344
+ 231 246
spec 13295 13346 13297
spec 13345 12832 13347
= 13296 13346
= 13244 1
imp 13350 13278
spec 110 13296 1164
spec 13351 13346 13352
= 1 13324
addS 231 112
law 13355
refl 13346
law 13357
subst 13354 13346 13296 13356 13358
mp 13349 13353 13359
mp 13333 13348 13360
+ 11197 1
= 13362 11197
imp 13363 89
all 13364
imp 13365 89
+ 13260 1
= 13367 13260
imp 13368 89
all 13369
imp 13370 89
+ 13260 5
= 13339 13372
imp 13373 89
all 13374
imp 13375 89
imp 1548 13376
imp 13371 13377
+ 13281 1
= 13379 13281
imp 13380 89
all 13381
imp 13382 89
+ 13281 17
+ 13384 1
+ 13281 5
= 13385 13386
imp 13387 89
all 13388
imp 13389 89
imp 108 13390
imp 13383 13391
all 13392
* 4148 225
+ 13394 1
= 13395 112
imp 13396 89
all 13397
imp 13398 89
+ 13394 17
+ 13400 1
= 13401 135
imp 13402 89
all 13403
imp 13404 89
imp 108 13405
imp 13399 13406
all 13407
all 13408
spec 144 231 1164
spec 13409 231 13410
spec 13393 246 13411
spec 13378 223 13412
spec 92 231 1164
mp 13366 13413 13414
mp 230 13415 1164
mp 13329 13361 13416
mp 13309 13323 13417
+ 6344 1
= 13419 13071
imp 13420 89
all 13421
imp 13422 89
= 13301 6344
imp 13424 89
all 13425
imp 13426 89
= 13315 13264
imp 13428 89
all 13429
imp 13430 89
+ 13264 1
= 13432 5
imp 13433 89
all 13434
imp 13435 89
imp 13436 13319
imp 13431 13437
+ 13281 1918
+ 13439 1
= 13440 17
imp 13441 89
all 13442
imp 13443 89
= 13440 5
imp 13445 89
all 13446
imp 13447 89
imp 108 13448
imp 13444 13449
all 13450
spec 125 12832 1164
spec 13451 234 13452
spec 13438 235 13453
* 226 168
+ 13455 1
= 13456 6344
imp 13457 89
all 13458
imp 13459 89
= 13301 13455
imp 13461 89
all 13462
imp 13463 89
* 1805 246
= 13315 13465
imp 13466 89
all 13467
imp 13468 89
+ 13465 1
= 13470 5
imp 13471 89
all 13472
imp 13473 89
imp 13474 13319
imp 13469 13475
spec 13451 12828 13452
spec 13476 234 13477
= 12832 12828
= 13300 1
imp 13480 13319
spec 110 12832 1164
spec 13481 12828 13482
= 1 13455
mulS 223 5
law 13485
refl 12828
law 13487
subst 13484 12828 12832 13486 13488
mp 13479 13483 13489
mp 13464 13478 13490
= 1806 1805
imp 13492 89
all 13493
imp 13494 89
= 13470 6448
imp 13496 89
all 13497
imp 13498 89
imp 2468 13499
imp 13495 13500
= 1919 1918
imp 13502 89
all 13503
imp 13504 89
* 1918 17
+ 13506 1
= 13507 6636
imp 13508 89
all 13509
imp 13510 89
imp 108 13511
imp 13505 13512
all 13513
= 4149 112
imp 13515 89
all 13516
imp 13517 89
* 4148 17
+ 13519 1
= 13520 148
imp 13521 89
all 13522
imp 13523 89
imp 108 13524
imp 13518 13525
all 13526
all 13527
spec 157 223 1164
spec 13528 223 13529
spec 13514 6 13530
spec 13501 1 13531
mp 5683 13532 5700
mp 186 13533 1164
mp 13460 13491 13534
mp 13427 13454 13535
= 235 235
spec 13421 17 1164
mp 13537 13538 13186
intro 13539
mp 13423 13536 13540
mp 13305 13418 13541
mp 13259 13299 13542
= 235 232
= 13071 1
imp 13545 13274
spec 110 235 1164
spec 13546 232 13547
= 1 13053
refl 232
law 13550
subst 13549 232 225 1164 13551
subst 13545 225 232 13552 1164
mp 13544 13548 13553
mp 13255 13543 13554
mp 13249 13250 13555
intro 13556
imp 204 89
spec 221 1 1164
spec 220 5 13559
mp 13558 13560 1164
mp 186 13557 13561
intro 13562
dne 13563
intro 13564
intro 13565
intro 13566
gen 13567
gen 13568
gen 13569
gen 13570
gen 13571
gen 13572
mp 245 13243 13573
intro 13574
imp 1028 89
spec 209 5 2795
imp 420 412
spec 206 5 1164
spec 13578 1 13579
mp 200 13580 1164
mp 204 13577 13581
spec 12350 1 12351
subst 1028 1 5 1164 2806
mp 104 13583 13584
mp 108 1164 13585
intro 13586
mp 13576 13582 13587
intro 13588
gen 13589
gen 13590
mp 222 13575 13591
intro 13592
spec 6875 1 6876
spec 2470 5 13594
spec 7193 1 7194
mp 108 13596 1164
mp 187 13597 1164
mp 186 13595 13598
mp 204 13599 1164
mp 6861 6862 13600
intro 13601
dne 13602
intro 13603
intro 13604
gen 13605
gen 13606
mp 215 13593 13607
intro 13608
mp 192 12108 1164
= 224 112
imp 13611 89
all 13612
imp 13613 89
spec 13612 1 1164
+ 223 5
= 13616 1
= 1 133
refl 135
law 13619
subst 13618 135 17 1164 13620
subst 1431 17 135 13621 1433
= 13616 128
+ 51 3190
+ 112 193
+ 127 6
= 1 13626
= 13626 1
+ 112 341
+ 127 5745
= 13630 1
+ 51 113
+ 51 5785
= 13633 341
spec 1448 1 1449
refl 13632
law 13636
subst 13634 113 3190 13635 13637
+ 127 341
+ 51 128
= 13639 13640
spec 4099 51 4100
spec 13641 1 13642
subst 13631 13632 13624 13638 13643
= 13626 128
refl 13625
law 13646
subst 13645 193 341 3296 13647
subst 13628 13629 13624 13644 13648
subst 13627 13625 13624 13649 13647
+ 1444 1
+ 8223 5
= 13652 1
+ 8223 1
= 13654 13640
spec 10040 112 10041
spec 13655 1 13656
subst 13653 13632 13624 13638 13657
= 13616 13
refl 665
law 13660
subst 13659 246 1444 1468 13661
subst 13617 13651 13624 13658 13662
subst 13617 13624 13625 13650 13663
subst 13623 193 5 11346 13664
subst 13617 135 17 13622 13665
mp 2461 13615 13666
intro 13667
mp 13614 1164 13668
intro 13669
gen 13670
mp 196 13610 13671
intro 13672
dne 13673
mp 2464 1164 13674
intro 13675
= 112 1
= 112 113
= 1 1452
refl 3198
law 13680
subst 13679 3198 17 3202 13681
subst 13678 0 1 2832 13682
subst 13677 25 5 1164 13683
mp 37 1164 13684
intro 13685
dne 13686
mp 2464 1164 13687
intro 13688
mp 192 13676 13689
intro 13690
dne 13691
mp 2464 1164 13692
intro 13693
gen 13694
mp 107 1164 13695
intro 13696
dne 13697
intro 13698
intro 13699
gen 13700
gen 13701
mp 211 13609 13702
intro 13703
imp 186 89
imp 13705 1185
all 13706
imp 206 13707
all 13708
imp 97 89
imp 13710 1213
all 13711
ind 206
mp 97 1164 2476
intro 13714
dne 13715
intro 13716
gen 13717
mp 13712 13713 13718
spec 175 1 1164
spec 174 17 13720
imp 5722 457
spec 13722 1 1164
= 224 6
imp 13724 89
all 13725
imp 13726 89
imp 635 13727
spec 175 17 1164
spec 13728 1 13729
mp 121 13730 1164
subst 2634 193 5 11346 13731
mp 2464 1164 13732
intro 13733
mp 420 13723 13734
mp 412 13721 13735
subst 5549 193 5 11346 13736
mp 1390 1164 13737
intro 13738
gen 13739
mp 196 13610 13740
intro 13741
dne 13742
mp 1185 1164 13743
intro 13744
spec 97 6 1164
subst 5735 0 1 2832 13746
mp 1185 1164 13747
intro 13748
mp 192 13745 13749
intro 13750
dne 13751
intro 13752
gen 13753
intro 13754
gen 13755
mp 13709 13719 13756
mp 207 13704 13757
intro 13758
= 193 0
imp 13760 89
= 6 193
imp 13762 89
all 13763
imp 13764 89
imp 13761 13765
imp 198 13766
all 13767
= 0 0
imp 13769 89
= 0 193
imp 13771 89
all 13772
imp 13773 89
imp 13770 13774
ind 198
refl 0
law 13777
mp 13769 1164 13778
intro 13779
dne 13780
intro 13781
mp 13775 13776 13782
= 193 193
spec 13763 1 1164
refl 193
law 13786
mp 13784 13785 13787
intro 13788
intro 13789
intro 13790
gen 13791
mp 13768 13783 13792
mp 199 13759 13793
intro 13794
mp 186 13595 1164
spec 109 5 1218
subst 2569 5 1 1164 2652
mp 1028 13797 13798
mp 204 13796 13799
mp 6861 6862 13800
intro 13801
intro 13802
gen 13803
gen 13804
mp 190 13795 13805
intro 13806
nz 1
law 13808
+ 5 193
= 13810 2649
+ 1 6
= 13812 2616
= 6 0
imp 13813 13814
+ 1 168
= 13816 13
= 168 5
imp 13817 13818
all 13819
spec 46 193 1164
spec 13820 0 13821
spec 13815 5 13822
+ 17 6
= 13824 1
= 1 3198
refl 2649
law 13827
subst 13826 2649 5 5752 13828
subst 10583 5 2649 13829 1164
+ 17 5745
= 13831 1
+ 17 341
= 13833 10592
spec 4077 51 4078
spec 13834 1 13835
subst 13832 9535 10580 10590 13836
= 13824 25
refl 13810
law 13839
subst 13838 193 341 3296 13840
subst 13825 9534 10580 13837 13841
subst 13825 10580 7 10602 13842
subst 13825 7 2649 13830 13843
mp 13811 13823 13844
mp 13760 13809 13845
mp 89 1164 13846
intro 13847
gen 13848
mp 179 1164 13849
intro 13850
dne 13851
intro 13852
gen 13853
mp 182 13807 13854
intro 13855
spec 12452 1 1164
+ 246 5
= 13858 193
= 1 135
refl 25
law 13861
subst 13860 25 5 1164 13862
subst 2569 5 25 13863 2652
= 13858 1
+ 51 42
s 25
s 135
= 1 13868
= 13868 1
+ 42 51
+ 1857 51
= 13872 1
+ 1 3188
spec 9536 17 9538
+ 1 3176
+ 5 1441
= 13877 8
refl 13876
law 13879
subst 13878 3176 3188 3193 13880
+ 1857 1
= 13882 4075
spec 22 17 4052
spec 13883 51 13884
subst 13873 13876 13874 13881 13885
subst 13873 13874 13866 13875 13886
s 42
= 1 13872
+ 42 0
s 13890
+ 1857 0
s 13892
= 13893 193
add0 42
law 13895
refl 13891
law 13897
subst 13894 13890 42 13896 13898
addS 42 0
law 13900
subst 13873 13891 13888 13899 13901
refl 13871
law 13903
subst 13889 13871 13888 13902 13904
= 13868 193
spec 3191 1 3192
refl 13867
law 13908
subst 13906 25 42 13907 13909
subst 13870 13888 13871 13905 13910
subst 13870 13871 13866 13887 13911
subst 13869 13867 13866 13912 13909
+ 1444 5
= 13914 1
+ 51 135
= 13916 341
refl 10592
law 13918
subst 13917 25 42 13907 13919
= 13651 13632
spec 10040 17 10041
spec 13921 1 13922
subst 13915 10592 13866 13920 13923
= 13858 13
refl 169
law 13926
subst 13925 168 3188 3210 13927
subst 13865 10591 13866 13924 13928
subst 13865 13866 13867 13913 13929
subst 13859 25 5 13864 13930
mp 170 13857 13931
intro 13932
mp 12454 1164 13933
intro 13934
gen 13935
mp 107 1164 13936
intro 13937
dne 13938
intro 13939
gen 13940
gen 13941
mp 176 13856 13942
intro 13943
spec 130 1 1164
+ 113 5
= 13946 18
= 8787 113
= 5785 112
imp 13948 13949
= 5798 8
= 5797 5
imp 13951 13952
all 13953
spec 40 113 1164
spec 13954 17 13955
spec 13950 5 13956
+ 5785 17
= 13958 1
+ 1 1857
+ 133 5
= 1 13961
= 13961 1
+ 3989 5
= 13964 1
+ 5 3190
spec 32 112 4079
+ 17 5785
= 13968 25
refl 4075
law 13970
subst 13969 113 3190 13635 13971
spec 4109 1 4113
subst 13965 4075 13966 13972 13973
subst 13965 13966 13960 13967 13974
= 13961 13
spec 1448 5 1449
refl 159
law 13978
subst 13976 135 1857 13977 13979
subst 13963 13882 13960 13975 13980
subst 13962 159 13960 13981 13979
+ 3190 5
+ 4265 17
= 13984 1
+ 1 135
+ 5 133
= 13987 8
refl 13986
law 13989
subst 13988 135 1857 13977 13990
+ 4265 1
= 13992 4094
spec 22 112 4052
spec 13993 5 13994
subst 13985 13986 13960 13991 13995
= 13958 42
refl 13946
law 13998
subst 13997 113 3190 13635 13999
subst 13959 13983 13960 13996 14000
subst 13959 13960 159 13982 14001
subst 13959 159 18 1164 14002
mp 13947 13957 14003
mp 114 13945 14004
intro 14005
mp 132 1164 14006
intro 14007
gen 14008
mp 162 1164 14009
intro 14010
dne 14011
intro 14012
gen 14013
gen 14014
gen 14015
mp 167 13944 14016
intro 14017
* 225 112
+ 14019 1
= 14020 146
imp 14021 89
all 14022
imp 14023 89
* 586 127
+ 14025 1
= 14026 14019
imp 14027 89
all 14028
imp 14029 89
+ 8695 8566
+ 14019 14031
= 14032 146
spec 14028 14031 1164
+ 8720 64
+ 14025 14035
= 14036 9192
= 1 7870
refl 549
law 14039
subst 14038 549 127 1164 14040
subst 4126 127 549 14041 4128
* 7870 5
+ 8720 14043
+ 14025 14044
* 7870 1
= 14045 14046
= 1 5785
refl 113
law 14049
subst 14048 113 17 1164 14050
subst 1431 17 113 14051 1433
= 14045 1
+ 8695 8835
+ 7911 14054
+ 64 14055
* 549 113
* 7870 5785
= 1 14058
= 14058 1
* 4892 3190
+ 17 586
* 14062 4265
= 14063 1
+ 64 8695
+ 7911 8835
+ 14065 14066
+ 8719 8720
* 127 586
+ 7930 14069
+ 14068 14070
= 14071 1
+ 8695 14066
+ 64 14073
+ 8720 14070
+ 8719 14075
= 14076 8738
+ 8720 7957
+ 7930 10025
= 14078 14079
spec 11016 7911 11017
spec 14080 8835 14081
refl 14074
law 14083
subst 14077 14073 14055 14082 14084
+ 14068 1
+ 8719 10025
= 14086 14087
spec 8855 8695 8856
spec 14088 14066 14089
subst 14072 14074 14056 14085 14090
* 5 3190
* 225 3190
+ 14092 14093
* 17 4265
* 586 4265
+ 14095 14096
= 14097 1
+ 14065 14093
+ 14068 14096
= 14100 14086
= 14096 1
+ 8238 14019
+ 8539 14025
= 14104 1
+ 7911 14019
+ 7930 14025
= 14107 7957
spec 8546 112 8547
refl 14106
law 14110
subst 14108 14019 8835 14109 14111
+ 1 14025
= 14104 14113
refl 14103
law 14115
subst 14114 8238 7911 8548 14116
subst 14105 14106 14066 14112 14117
* 586 8
+ 8539 8545
= 14119 14120
* 593 8
* 593 5
+ 14123 11160
= 14122 14124
all 14125
spec 74 225 1164
spec 14126 1 14127
spec 14121 112 14128
subst 14102 14103 14066 14118 14129
refl 14099
law 14131
subst 14101 14093 14066 14130 14132
+ 1 14096
= 14097 14134
= 14095 1
+ 59 8695
+ 69 8720
= 14138 10853
refl 14137
law 14140
subst 14139 59 64 10085 14141
spec 8092 1 8093
spec 72 112 14143
subst 14136 14137 14065 14142 14144
refl 14094
law 14146
subst 14135 14092 14065 14145 14147
subst 14098 14099 14067 14133 14148
* 14062 1
+ 70 8545
= 14150 14151
* 135 1
+ 386 59
= 14153 14154
all 14155
spec 80 5 1164
spec 14156 225 14157
spec 14152 3190 14158
subst 14064 14094 14067 14149 14159
subst 14064 14067 14056 14091 14160
* 4892 113
* 14062 5785
= 14163 14150
refl 14162
law 14165
subst 14164 113 3190 13635 14166
* 1 5785
= 14058 14168
spec 8185 5 8186
refl 14057
law 14171
subst 14169 549 4892 14170 14172
subst 14060 14162 14061 14167 14173
subst 14060 14061 14056 14161 14174
subst 14059 14057 14056 14175 14172
+ 7911 8695
+ 64 14177
+ 8835 14178
+ 7930 8720
+ 8719 14180
+ 14069 14181
= 14182 1
+ 8835 14177
+ 64 14184
+ 14069 14180
+ 8719 14186
= 14187 8738
= 14186 1
+ 8835 8695
+ 7911 14190
+ 14069 8720
+ 7930 14192
= 14193 7957
+ 14069 1
+ 1 14069
= 14195 14196
spec 15 8835 1164
spec 14197 8695 14198
refl 14191
law 14200
subst 14194 14190 14054 14199 14201
+ 14069 7957
+ 7930 14195
= 14203 14204
* 225 593
+ 14206 8
+ 14206 1
+ 5 14208
= 14207 14209
all 14210
spec 34 8835 1164
spec 14211 7911 14212
spec 14205 8695 14213
subst 14189 14191 14055 14202 14214
refl 14185
law 14216
subst 14188 14184 14055 14215 14217
+ 14069 8738
+ 8719 14195
= 14219 14220
spec 14211 64 14212
spec 14221 14177 14222
subst 14183 14185 14056 14218 14223
* 549 1
+ 8695 14225
+ 8835 14226
+ 14069 14044
= 14228 14195
= 14044 1
+ 64 7911
+ 8695 14231
+ 8719 7930
+ 8720 14233
= 14234 1
+ 8695 7911
+ 64 14236
+ 8720 7930
+ 8719 14238
= 14239 8738
spec 10854 7911 10855
refl 14237
law 14242
subst 14240 14236 14177 14241 14243
+ 8720 8738
= 14245 14087
spec 11016 64 11017
spec 14246 7911 14247
subst 14235 14237 14178 14244 14248
= 14044 10025
= 14043 1
* 4892 1
* 14062 5
= 14253 1
+ 59 8238
+ 69 8539
= 14256 1
+ 64 8238
+ 8719 8539
= 14259 8738
refl 14258
law 14261
subst 14260 8238 7911 8548 14262
= 14256 8552
refl 14255
law 14265
subst 14264 59 64 10085 14266
subst 14257 14258 14231 14263 14267
spec 14152 1 14158
subst 14254 14255 14231 14268 14269
= 14043 64
refl 14225
law 14272
subst 14271 549 4892 14170 14273
subst 14251 14252 14231 14270 14274
refl 14226
law 14276
subst 14250 14225 14231 14275 14277
subst 14230 14232 14178 14249 14278
refl 14227
law 14280
subst 14229 14226 14178 14279 14281
+ 1 14044
= 14045 14283
+ 14019 14226
refl 14285
law 14286
subst 14284 14019 8835 14109 14287
subst 14053 14227 14179 14282 14288
subst 14053 14179 14056 14224 14289
subst 14053 14056 14057 14176 14290
subst 14047 113 17 14052 14291
subst 14037 549 127 14042 14292
mp 14033 14034 14293
intro 14294
mp 14030 1164 14295
intro 14296
gen 14297
mp 116 1164 14298
intro 14299
dne 14300
mp 14024 1164 14301
intro 14302
gen 14303
mp 131 1164 14304
intro 14305
dne 14306
intro 14307
intro 14308
gen 14309
gen 14310
gen 14311
gen 14312
mp 158 14018 14313
intro 14314
+ 225 112
+ 14316 1
= 14317 133
imp 14318 89
all 14319
imp 14320 89
+ 586 127
+ 14322 1
= 14323 14316
imp 14324 89
all 14325
imp 14326 89
+ 14316 8
= 14328 133
spec 14325 8 1164
+ 14322 18
= 14331 3190
+ 7870 1
= 14331 14333
= 14331 1
+ 112 225
+ 5 14336
+ 1 14337
+ 549 113
+ 7870 5785
= 1 14340
= 14340 1
+ 4892 3190
+ 14062 4265
= 14344 1
+ 1 14336
+ 5 14346
spec 32 14336 4079
+ 225 3190
+ 5 14349
+ 586 4265
+ 17 14351
= 14352 25
= 14351 1
+ 1 14316
+ 5 14322
= 14356 8
spec 8185 112 8186
refl 14355
law 14359
subst 14357 14316 14336 14358 14360
+ 586 8
+ 5 1555
= 14362 14363
+ 593 8
+ 5 3996
= 14365 14366
all 14367
spec 34 225 1164
spec 14368 1 14369
spec 14364 112 14370
subst 14354 14355 14346 14361 14371
refl 14350
law 14373
subst 14353 14349 14346 14372 14374
+ 14062 1
+ 17 1555
= 14376 14377
spec 4111 225 4112
spec 14378 3190 14379
subst 14345 14350 14347 14375 14380
subst 14345 14347 14338 14348 14381
+ 4892 113
+ 14062 5785
= 14384 14376
refl 14383
law 14386
subst 14385 113 3190 13635 14387
+ 1 5785
= 14340 14389
refl 14339
law 14391
subst 14390 549 4892 14170 14392
subst 14342 14383 14343 14388 14393
subst 14342 14343 14338 14382 14394
subst 14341 14339 14338 14395 14392
+ 14336 13
+ 127 586
+ 14398 755
= 14399 1
+ 1 4892
+ 112 14401
+ 5 14062
+ 127 14403
= 14404 1
+ 112 4892
+ 1 14406
+ 127 14062
+ 5 14408
= 14409 8
+ 127 25
= 14411 4108
spec 4099 5 4100
spec 14412 225 14413
refl 14407
law 14415
subst 14410 14406 14337 14414 14416
spec 4095 4892 4101
subst 14405 14407 14338 14417 14418
+ 225 13
+ 112 14420
+ 586 755
+ 127 14422
= 14423 128
= 14422 1
+ 1 549
+ 5 7870
= 14427 8
refl 14426
law 14429
subst 14428 549 4892 14170 14430
spec 14364 5 14370
subst 14425 14426 14401 14431 14432
refl 14421
law 14434
subst 14424 14420 14401 14433 14435
+ 14398 1
+ 127 1555
= 14437 14438
+ 549 1
= 14440 4096
all 14441
spec 23 112 1164
spec 14442 225 14443
spec 14439 13 14444
subst 14400 14421 14402 14436 14445
subst 14400 14402 14338 14419 14446
+ 14336 8
+ 14398 18
= 14449 14437
refl 14448
law 14451
subst 14450 8 13 4065 14452
+ 1 18
= 14331 14454
refl 14328
law 14456
subst 14455 14316 14336 14358 14457
subst 14335 14448 14397 14453 14458
subst 14335 14397 14338 14447 14459
subst 14335 14338 14339 14396 14460
subst 14334 113 17 14052 14461
subst 14332 549 127 14042 14462
mp 14329 14330 14463
intro 14464
mp 14327 1164 14465
intro 14466
gen 14467
mp 116 1164 14468
intro 14469
dne 14470
mp 14321 1164 14471
intro 14472
gen 14473
mp 131 1164 14474
intro 14475
dne 14476
intro 14477
intro 14478
gen 14479
gen 14480
gen 14481
gen 14482
mp 145 14315 14483
intro 14484
= 4093 17
spec 5794 8 1164
+ 225 18
= 14488 1
= 14488 13
= 1 5797
subst 14491 5785 112 1164 6442
subst 5736 112 5785 14492 5738
+ 1 4265
+ 5797 5
= 1 14495
= 14495 1
+ 6627 5
= 14498 1
+ 5 1447
spec 32 127 4079
+ 17 549
= 14502 25
spec 8253 1 8254
refl 4094
law 14505
subst 14503 128 1447 14504 14506
+ 6627 1
+ 17 1509
= 14508 14509
spec 4111 127 4112
spec 14510 1 14511
subst 14499 4094 14500 14507 14512
subst 14499 14500 14494 14501 14513
= 14495 13
spec 8253 5 8254
refl 8787
law 14517
subst 14515 5785 4265 14516 14518
subst 14497 13992 14494 14514 14519
subst 14496 8787 14494 14520 14518
+ 127 13
+ 225 755
= 14523 1
+ 5 5797
= 14525 8
refl 14389
law 14527
subst 14526 5785 4265 14516 14528
all 14364
spec 34 127 1164
spec 14530 1 14531
spec 4098 5 14532
subst 14524 14389 14494 14529 14533
= 14488 1509
refl 4093
law 14536
subst 14535 8 13 4065 14537
subst 14489 14522 14494 14534 14538
subst 14489 14494 8787 14521 14539
subst 14490 5785 112 14493 14540
subst 14489 113 17 14052 14541
mp 14486 14487 14542
intro 14543
mp 5796 1164 14544
intro 14545
gen 14546
mp 116 1164 14547
intro 14548
dne 14549
mp 7580 1164 14550
intro 14551
gen 14552
mp 116 1164 14553
intro 14554
dne 14555
intro 14556
intro 14557
gen 14558
gen 14559
gen 14560
mp 126 14485 14561
intro 14562
spec 106 0 1164
= 3198 1
subst 14565 5 1 1164 5752
mp 2650 14564 14566
intro 14567
intro 14568
gen 14569
gen 14570
mp 111 14563 14571
intro 14572
= 3139 193
spec 100 51 1164
subst 2382 193 341 3296 13787
subst 3185 341 193 14576 3282
mp 14574 14575 14577
intro 14578
gen 14579
mp 103 14573 14580
intro 14581
spec 95 1 1164
spec 3 1 1164
mp 3 14583 14584
intro 14585
gen 14586
mp 98 14582 14587
intro 14588
= 2616 1
spec 90 0 1164
mp 14590 14591 2657
intro 14592
gen 14593
mp 93 14589 14594
intro 14595
* 69 193
* 5 193
* 17 14598
= 14597 14599
imp 84 14600
all 14601
* 59 0
* 1 0
* 5 14604
= 14603 14605
ind 84
* 69 0
= 14608 1
* 5 0
* 17 0
= 14611 70
= 1 14610
mul0 1
law 14614
refl 14604
law 14616
subst 14613 14604 0 14615 14617
refl 14610
law 14619
subst 14612 0 14604 14618 14620
= 1 14611
mul0 5
law 14623
subst 14622 14610 0 14624 14620
subst 2674 14610 14605 14621 14625
mul0 59
law 14627
subst 14609 0 14605 14626 14628
mp 14606 14607 14629
* 442 6
= 14631 1
+ 82 69
* 442 5
+ 14634 442
= 14635 1
+ 83 69
+ 11268 442
= 14638 1
+ 59 5
* 17 14640
+ 69 17
* 112 14642
= 14643 386
* 17 6
= 1 14645
mulS 5 1
law 14647
refl 14598
law 14649
subst 14646 14598 14640 14648 14650
refl 14641
law 14652
subst 14644 14640 14598 14651 14653
= 1 14643
+ 69 1
* 112 14656
+ 11268 386
= 14657 14658
spec 8922 59 8923
spec 14659 5 14660
subst 14655 14641 14637 14661 14653
subst 14639 14641 14599 14654 14662
= 14635 10390
refl 14633
law 14665
subst 14664 82 83 1164 14666
subst 14636 14637 14599 14663 14667
mulS 69 1
law 14669
subst 14632 14633 14599 14668 14670
intro 14671
gen 14672
mp 14602 14630 14673
gen 14674
gen 14675
mp 87 14596 14676
intro 14677
* 1491 5
= 14679 1
* 1 18
* 5 1491
= 14682 1
+ 9993 64
+ 8695 8719
= 14685 1
+ 70 64
+ 148 8719
+ 148 1
= 14688 14689
spec 66 1 1164
spec 65 5 14691
refl 14687
law 14693
subst 14690 64 59 14692 14694
+ 1 8719
= 14685 14696
spec 65 17 14691
refl 14684
law 14699
subst 14697 9993 70 14698 14700
subst 14686 14687 77 14695 14701
* 5 113
+ 8695 59
= 14703 14704
spec 73 17 8129
spec 14705 5 14706
subst 14683 14684 77 14702 14707
* 1491 1
* 1 1491
= 14709 14710
spec 66 18 1164
spec 14711 1 14712
subst 14680 14681 77 14708 14713
gen 14714
gen 14715
gen 14716
mp 81 14678 14717
intro 14718
* 17 13810
* 17 193
+ 69 14721
= 14720 14722
imp 72 14723
all 14724
* 5 2616
+ 59 14610
= 14726 14727
ind 72
* 17 2649
= 14730 1
= 69 1
+ 59 0
+ 69 0
= 14734 14656
refl 14733
law 14736
subst 14735 0 14610 14625 14737
= 1 14734
add0 59
law 14740
subst 14739 14733 59 14741 14737
subst 14732 14733 14727 14738 14742
= 14730 70
refl 14726
law 14745
subst 14744 2616 1 2657 14746
subst 14731 59 14727 14743 14747
mp 14728 14729 14748
* 112 13824
= 14750 1
* 17 9
* 112 6020
= 14753 1
+ 68 17
* 112 18
+ 14756 112
= 14757 1
+ 71 17
+ 442 148
+ 14760 112
= 14761 1
+ 70 17
+ 69 14763
+ 148 112
+ 442 14765
+ 442 1
= 14766 14767
* 112 6
= 1 14769
mulS 17 1
law 14771
refl 14721
law 14773
subst 14770 14721 14763 14772 14774
refl 14764
law 14776
subst 14768 14763 14721 14775 14777
+ 14760 1
+ 442 14689
= 14779 14780
+ 8690 5
+ 14782 1
+ 8690 8
= 14783 14784
all 14785
spec 23 69 1164
spec 14786 70 14787
spec 14781 17 14788
subst 14762 14764 14722 14778 14789
= 14757 3190
refl 14755
law 14792
subst 14791 68 71 1164 14793
subst 14758 14759 14722 14790 14794
mulS 17 8
law 14796
subst 14754 14755 14722 14795 14797
= 14750 386
addS 5 1
law 14800
refl 14720
law 14802
subst 14799 13810 9 14801 14803
subst 14751 14752 14722 14798 14804
intro 14805
gen 14806
mp 14725 14749 14807
gen 14808
gen 14809
mp 75 14719 14810
intro 14811
= 14598 12573
imp 65 14813
all 14814
= 14604 48
ind 65
= 14610 1
* 0 5
= 1 14819
spec 49 1 1164
refl 48
law 14822
subst 14820 48 0 14821 14823
subst 14818 0 48 14824 14615
mp 14816 14817 14825
= 14645 1
= 14642 1
+ 64 5
* 6 17
= 1 14830
spec 62 1 1164
spec 61 5 14832
refl 12573
law 14834
subst 14831 12573 14829 14833 14835
= 14642 42
refl 14640
law 14838
subst 14837 59 64 1164 14839
subst 14828 14829 12573 14836 14840
subst 14827 14640 12573 14841 14648
intro 14842
gen 14843
mp 14815 14826 14844
gen 14845
mp 67 14812 14846
intro 14847
* 6 193
+ 14598 193
= 14849 14850
imp 61 14851
all 14852
+ 14604 0
= 12714 14854
ind 61
= 12718 1
+ 14610 0
= 1 14858
add0 14604
law 14860
refl 14854
law 14862
subst 14859 14854 14604 14861 14863
subst 2674 14604 14854 14864 14618
subst 14857 0 14854 14865 12722
mp 14855 14856 14866
* 168 6
= 14868 1
+ 10818 168
= 14870 1
+ 60 6
+ 69 5
+ 14873 168
= 14874 1
+ 60 5
s 14876
+ 14873 17
s 14878
= 14879 1
+ 14640 1
s 14881
+ 14642 5
s 14883
= 14884 1
+ 14640 193
+ 14642 6
= 14887 13812
refl 14886
law 14889
subst 14888 14640 14598 14651 14890
= 1 14887
addS 14640 1
law 14893
subst 14892 14886 14882 14894 14890
subst 14885 14886 14850 14891 14895
= 14879 193
+ 14873 1
+ 14656 5
= 14898 14899
+ 532 1
+ 14767 5
= 14901 14902
all 14903
spec 29 59 1164
spec 14904 1 14905
spec 14900 5 14906
refl 14877
law 14908
subst 14897 14876 14881 14907 14909
subst 14880 14882 14850 14896 14910
addS 60 5
law 14912
subst 14875 14877 14850 14911 14913
= 14870 13816
subst 14915 58 60 1164 12841
subst 14871 14872 14850 14914 14916
mulS 6 1
law 14918
subst 14869 12839 14850 14917 14919
intro 14920
gen 14921
mp 14853 14867 14922
gen 14923
mp 63 14848 14924
intro 14925
* 51 193
= 14927 193
imp 56 14928
all 14929
* 51 0
= 14931 0
ind 56
mul0 51
law 14934
mp 14932 14933 14935
* 51 6
= 14937 1
+ 55 51
+ 8528 51
= 14940 1
+ 55 0
s 14942
+ 8528 0
s 14944
= 14945 1
s 55
s 8528
= 14948 193
refl 14947
law 14950
subst 14949 55 1 1164 14951
= 14945 193
add0 55
law 14954
refl 14943
law 14956
subst 14953 14942 55 14955 14957
subst 14946 14947 193 14952 14958
addS 55 0
law 14960
subst 14941 14943 193 14959 14961
mulS 51 1
law 14963
subst 14938 14939 193 14962 14964
intro 14965
gen 14966
mp 14930 14936 14967
mp 57 14926 14968
intro 14969
= 8075 1
+ 14604 1
+ 14610 5
= 14973 1
= 14973 13
refl 14972
law 14976
subst 14975 14604 0 14615 14977
subst 14974 2 1 14584 14978
mulS 1 0
law 14980
subst 14971 14972 1 14979 14981
gen 14982
mp 54 14970 14983
intro 14984
* 0 193
= 14986 0
imp 49 14987
all 14988
* 0 0
= 14990 0
ind 49
mul0 0
law 14993
mp 14991 14992 14994
* 0 6
= 14996 1
+ 48 0
+ 14819 0
= 14999 1
add0 48
law 15001
subst 15000 48 0 1164 15002
mulS 0 1
law 15004
subst 14997 14998 0 15003 15005
intro 15006
gen 15007
mp 14989 14995 15008
mp 50 14985 15009
intro 15010
= 113 25
imp 15012 5679
= 128 8
= 127 5
imp 15014 15015
all 15016
spec 40 17 1164
spec 15017 5 15018
spec 15013 1 15019
= 135 1
= 1857 1
spec 14 5 3281
subst 15022 13 8 15023 1164
subst 15021 42 8 15024 13907
mp 36 15020 15025
intro 15026
gen 15027
gen 15028
gen 15029
mp 47 15011 15030
intro 15031
+ 17 193
= 15033 13810
imp 15034 37
imp 38 15035
all 15036
= 2649 2616
imp 15038 104
ind 38
subst 14565 2616 1 2657 1164
subst 3186 2649 1 15041 13829
intro 15042
mp 15039 15040 15043
= 13867 9
inj 25 8
law 15046
+ 112 6
= 15048 1
subst 15049 13810 9 14801 1164
= 1 15048
addS 17 1
law 15052
refl 15033
law 15054
subst 15051 15033 13867 15053 15055
subst 13870 15033 9 15050 15056
mp 15045 15047 15057
mp 36 1164 15058
intro 15059
intro 15060
gen 15061
mp 15037 15044 15062
gen 15063
gen 15064
mp 41 15032 15065
intro 15066
+ 112 18
= 15068 1
+ 1491 5
= 15070 1
= 1436 8765
spec 4111 17 4112
spec 15072 1 15073
= 15070 13
spec 3191 5 3192
refl 19
law 15077
subst 15075 18 755 15076 15078
subst 15071 4050 31 15074 15079
= 1 15070
= 1492 8764
spec 8789 5 8790
spec 15082 1 15083
subst 15081 19 20 15084 15078
subst 15069 19 31 15080 15085
gen 15086
gen 15087
gen 15088
mp 35 15067 15089
intro 15090
+ 17 13
+ 135 17
= 1 15093
spec 8789 1 8790
spec 4110 5 15095
refl 26
law 15097
subst 15094 26 15092 15096 15098
= 15068 113
refl 20
law 15101
subst 15100 8 13 4065 15102
subst 15069 15092 26 15099 15103
subst 15071 20 26 15104 15084
gen 15105
gen 15106
gen 15107
mp 30 15091 15108
intro 15109
+ 18 193
+ 17 13810
= 15111 15112
imp 21 15113
all 15114
+ 8 0
+ 5 2616
= 15116 15117
ind 21
+ 18 0
= 15120 1
= 18 25
subst 15122 1 2616 2660 4040
add0 8
law 15124
subst 15121 8 15117 15123 15125
mp 15118 15119 15126
+ 1491 6
= 15128 1
s 19
s 15070
= 15131 1
s 20
s 15068
= 15134 1
+ 17 9
+ 112 6020
= 15137 113
= 1 13824
subst 15139 13810 9 14801 13840
refl 15136
law 15141
subst 15138 9 13810 15140 15142
= 1 15137
addS 17 8
law 15145
subst 15144 15136 15133 15146 15142
subst 15135 15136 15112 15143 15147
= 15131 193
refl 15130
law 15150
subst 15149 19 20 1164 15151
subst 15132 15133 15112 15148 15152
addS 18 1
law 15154
subst 15129 15130 15112 15153 15155
intro 15156
gen 15157
mp 15115 15127 15158
gen 15159
gen 15160
mp 24 15110 15161
intro 15162
= 13810 10575
imp 14 15164
all 15165
= 2616 2
ind 14
+ 0 5
= 1 15169
refl 2
law 15171
subst 15170 2 1 14584 15172
subst 2650 1 2 15173 2657
mp 15167 15168 15174
= 6020 1
s 13
= 1 10578
spec 11 1 1164
spec 10 5 15179
subst 15178 10575 15177 15180 10608
= 6020 193
refl 9
law 15183
subst 15182 8 13 1164 15184
subst 15176 15177 10575 15181 15185
subst 13825 9 10575 15186 14801
intro 15187
gen 15188
mp 15166 15175 15189
gen 15190
mp 16 15163 15191
intro 15192
+ 6 193
s 13810
= 15194 15195
imp 10 15196
all 15197
+ 193 0
= 15199 3286
ind 10
+ 6 0
= 15202 1
subst 13762 1 2616 2660 13787
add0 193
law 15205
subst 15203 193 3286 15204 15206
mp 15200 15201 15207
+ 168 6
= 15209 1
s 7
s 10581
= 15212 1
s 9
s 6020
= 15215 193
refl 15214
law 15217
subst 15216 9 13810 15140 15218
= 15212 193
refl 15211
law 15221
subst 15220 7 9 1164 15222
subst 15213 15214 15195 15219 15223
addS 6 1
law 15225
subst 15210 15211 15195 15224 15226
intro 15227
gen 15228
mp 15198 15208 15229
gen 15230
mp 12 15193 15231
intro 15232
+ 0 193
= 15234 193
imp 3 15235
all 15236
+ 0 0
= 15238 0
ind 3
mp 15239 15240 2834
+ 0 6
= 15242 1
s 2
s 15169
= 15245 193
refl 15244
law 15247
subst 15246 2 1 1164 15248
addS 0 1
law 15250
subst 15243 15244 193 15249 15251
intro 15252
gen 15253
mp 15237 15241 15254
mp 4 15233 15255"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (Nat.succ 0)) → False)) → False))))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (Nat.succ 0)) → False)) → False))))) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False)))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((((((n6 = n5) → (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False)))) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False))) → (n6 = n5)) → False)) → False) → (((((n6 = 0) → (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)) → False)) → False) → False)) → False)))) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)) → False)) → False) → False)) → False))) → (n6 = 0)) → False)) → False) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n11 + n10))) → False)) → False) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + (n11 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((n10 + n11) = (Nat.succ 0)))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → ((n10 + n11) = n9))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (Nat.succ 0)) → False)) → False))))) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, (((n8 + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n8) * n3))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = (Nat.succ 0))))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = n5)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = (Nat.succ 0))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0))))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → ((((n6 = n5) → (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0)))))))) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))))) → (n6 = n5))) ∧ (((n6 = 0) → (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0))))))) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)))))) → (n6 = 0))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n11 + n10))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + (n11 + n10))))))))))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → ((n10 + n11) = (Nat.succ 0)))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → ((n10 + n11) = n9)))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = (Nat.succ 0))))))) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, ((n5 + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → ((∃ n8 : Nat, ((n7 + n8) = n6)) → (∃ n8 : Nat, ((∃ n9 : Nat, ((n8 + n9) = n5)) ∧ ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n8) * n3))) + n7))))))))))))))))))))) :=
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
