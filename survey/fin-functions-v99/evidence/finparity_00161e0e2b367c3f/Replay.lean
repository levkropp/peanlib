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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 2 2
= 0 10
imp 11 6
all 12
imp 13 6
v n3
= 3 15
imp 16 6
all 17
imp 18 6
+ 4 4
v n4
* 21 0
+ 20 22
* 21 2
+ 15 24
= 23 25
imp 26 6
all 27
imp 28 6
imp 29 6
all 30
imp 31 6
imp 32 6
imp 19 33
imp 34 6
imp 35 6
all 36
imp 37 6
imp 14 38
imp 9 39
all 40
all 41
z
s 43
s 44
* 45 2
+ 46 44
= 0 47
imp 48 6
all 49
imp 50 6
* 45 4
+ 52 44
+ 53 22
= 54 25
imp 55 6
all 56
imp 57 6
imp 58 6
all 59
imp 60 6
imp 61 6
imp 19 62
imp 63 6
imp 64 6
all 65
imp 66 6
imp 51 67
imp 9 68
all 69
all 70
= 4 47
imp 72 6
all 73
imp 74 6
imp 75 38
imp 9 76
all 77
all 78
imp 75 67
imp 9 80
all 81
all 82
= 4 10
imp 84 6
all 85
imp 86 6
imp 38 14
imp 87 88
all 89
all 90
imp 67 51
imp 87 92
all 93
all 94
v n5
= 96 43
= 15 45
imp 97 98
+ 44 2
v n6
= 100 101
imp 102 6
all 103
imp 104 6
s 21
+ 106 2
= 107 101
imp 108 6
all 109
imp 110 6
* 101 2
+ 112 21
= 113 45
imp 114 6
all 115
imp 116 6
imp 117 6
imp 111 118
imp 119 6
imp 105 120
imp 121 6
imp 99 122
imp 123 6
= 4 44
imp 97 125
s 15
+ 127 2
= 128 101
imp 129 6
all 130
imp 131 6
+ 112 15
= 133 44
imp 134 6
all 135
imp 136 6
imp 137 6
imp 132 138
imp 139 6
imp 105 140
imp 141 6
imp 126 142
imp 143 6
* 15 21
= 0 145
imp 97 146
s 4
+ 148 2
= 149 101
imp 150 6
all 151
imp 152 6
+ 112 4
* 21 96
= 154 155
imp 156 6
all 157
imp 158 6
imp 159 6
imp 153 160
imp 161 6
imp 105 162
imp 163 6
imp 147 164
imp 165 6
+ 0 4
= 2 167
imp 97 168
= 3 101
imp 170 6
all 171
imp 172 6
+ 112 0
+ 4 15
= 174 175
imp 176 6
all 177
imp 178 6
imp 179 6
imp 173 180
imp 181 6
imp 105 182
imp 183 6
imp 169 184
imp 185 6
v n7
* 187 0
+ 4 188
* 45 101
+ 190 44
* 187 2
+ 191 192
= 189 193
imp 194 6
all 195
imp 196 6
imp 197 6
all 198
imp 199 6
imp 186 200
imp 166 201
imp 144 202
imp 124 203
all 204
all 205
all 206
all 207
all 208
all 209
= 15 43
= 0 44
imp 211 212
= 100 21
imp 214 6
all 215
imp 216 6
= 149 21
imp 218 6
all 219
imp 220 6
+ 24 4
= 222 44
imp 223 6
all 224
imp 225 6
imp 226 6
imp 221 227
imp 228 6
imp 217 229
imp 230 6
imp 213 231
imp 232 6
+ 4 0
= 2 234
imp 211 235
= 3 21
imp 237 6
all 238
imp 239 6
+ 24 0
+ 15 4
= 241 242
imp 243 6
all 244
imp 245 6
imp 246 6
imp 240 247
imp 248 6
imp 217 249
imp 250 6
imp 236 251
imp 252 6
* 96 0
+ 4 254
+ 21 44
* 96 2
+ 256 257
= 255 258
imp 259 6
all 260
imp 261 6
imp 262 6
all 263
imp 264 6
imp 253 265
imp 233 266
all 267
all 268
all 269
all 270
= 15 10
imp 272 6
all 273
imp 274 6
+ 4 22
+ 15 44
+ 277 24
= 276 278
imp 279 6
all 280
imp 281 6
imp 282 6
all 283
imp 284 6
imp 14 75
imp 75 14
imp 287 6
imp 286 288
imp 289 6
imp 285 290
imp 275 291
all 292
all 293
all 294
imp 51 87
imp 87 51
imp 297 6
imp 296 298
imp 299 6
imp 285 300
imp 275 301
all 302
all 303
all 304
= 4 43
= 2 0
imp 306 307
= 100 15
imp 309 6
all 310
imp 311 6
* 15 2
+ 313 0
= 314 4
imp 315 6
all 316
imp 317 6
imp 318 6
imp 19 319
imp 320 6
imp 312 321
imp 322 6
imp 308 323
imp 324 6
= 149 15
imp 326 6
all 327
imp 328 6
imp 329 307
imp 325 330
all 331
all 332
all 333
= 0 43
= 2 4
imp 335 336
= 100 4
imp 338 6
all 339
imp 340 6
* 4 2
+ 342 0
= 343 15
imp 344 6
all 345
imp 346 6
imp 347 6
imp 9 348
imp 349 6
imp 341 350
imp 351 6
imp 337 352
imp 353 6
* 15 0
+ 4 355
+ 21 313
= 356 357
imp 358 6
all 359
imp 360 6
imp 361 6
all 362
imp 363 6
imp 354 364
all 365
all 366
all 367
imp 14 6
imp 369 51
imp 51 369
imp 371 6
imp 370 372
imp 373 6
all 374
imp 51 6
imp 376 14
imp 14 376
imp 378 6
imp 377 379
imp 380 6
all 381
= 45 43
imp 383 307
= 100 45
imp 385 6
all 386
imp 387 6
= 3 45
imp 389 6
all 390
imp 391 6
+ 46 0
= 393 4
imp 394 6
all 395
imp 396 6
imp 397 6
imp 392 398
imp 399 6
imp 388 400
imp 401 6
imp 384 402
imp 403 6
= 2 43
imp 404 405
all 406
imp 14 407
imp 407 14
imp 409 6
imp 408 410
imp 411 6
all 412
= 2 44
imp 404 414
all 415
imp 51 416
imp 416 51
imp 418 6
imp 417 419
imp 420 6
all 421
imp 422 6
imp 413 423
imp 424 6
imp 425 6
imp 382 426
imp 427 6
imp 428 6
imp 375 429
imp 430 6
imp 431 6
imp 368 432
imp 433 6
imp 434 6
imp 334 435
imp 436 6
imp 437 6
imp 305 438
imp 439 6
imp 440 6
imp 295 441
imp 442 6
imp 443 6
imp 271 444
imp 445 6
imp 446 6
imp 210 447
imp 448 6
imp 449 6
imp 95 450
imp 451 6
imp 452 6
imp 91 453
imp 454 6
imp 455 6
imp 83 456
imp 457 6
imp 458 6
imp 79 459
imp 460 6
imp 461 6
imp 71 462
imp 463 6
imp 464 6
imp 42 465
imp 466 6"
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
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
= 17 0
= 5 0
imp 270 271
= 221 117
imp 273 89
all 274
imp 275 89
= 7 132
imp 277 89
all 278
imp 279 89
* 117 17
+ 281 1
= 282 132
imp 283 89
imp 280 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 276 289
imp 290 89
imp 272 291
imp 292 89
imp 260 293
all 294
all 295
all 296
all 297
imp 271 196
= 221 17
imp 300 89
all 301
imp 302 89
imp 303 263
imp 304 89
imp 299 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
= 1 117
imp 270 313
* 117 1
+ 315 5
= 316 132
imp 317 89
all 318
imp 319 89
imp 320 89
imp 255 321
imp 322 89
imp 276 323
imp 324 89
imp 314 325
imp 326 89
imp 260 327
all 328
all 329
all 330
all 331
= 1 17
imp 271 333
= 7 17
imp 335 89
all 336
imp 337 89
+ 70 5
= 339 117
imp 340 89
all 341
imp 342 89
imp 343 89
imp 338 344
imp 345 89
imp 303 346
imp 347 89
imp 334 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
imp 178 113
all 356
all 357
s 51
= 359 0
= 1 5
imp 360 361
= 221 359
imp 363 89
all 364
imp 365 89
= 7 359
imp 367 89
all 368
imp 369 89
* 359 1
+ 371 5
= 372 17
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 366 379
imp 380 89
imp 362 381
imp 382 89
= 1 51
imp 197 384
imp 383 385
all 386
all 387
+ 1 1
= 5 389
imp 390 89
all 391
imp 392 89
= 371 5
imp 394 89
all 395
imp 396 89
imp 393 397
imp 397 393
imp 399 89
imp 398 400
imp 401 89
all 402
= 8 0
imp 404 89
all 405
imp 406 89
imp 407 196
all 408
= 315 17
imp 410 89
all 411
imp 412 89
= 315 18
imp 414 89
all 415
imp 416 89
= 315 5
imp 418 89
all 419
imp 420 89
imp 417 421
imp 413 422
all 423
all 424
all 425
imp 417 413
imp 421 427
all 428
all 429
all 430
+ 17 153
+ 0 315
= 432 433
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 70 5
imp 441 89
all 442
imp 443 89
imp 440 444
all 445
all 446
* 132 5
+ 117 448
* 132 1
+ 17 450
= 449 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
+ 17 448
+ 117 450
= 459 460
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 458 467
all 468
all 469
all 470
imp 205 338
all 472
all 473
s 132
+ 475 1
v n5
s 477
= 476 478
imp 479 89
all 480
imp 481 89
* 475 5
+ 483 117
= 484 477
* 475 1
+ 486 17
= 487 477
imp 488 209
imp 485 489
imp 482 490
all 491
all 492
all 493
all 494
all 495
all 496
+ 233 1
= 498 477
imp 499 89
all 500
imp 501 89
* 132 117
+ 503 17
= 504 477
imp 505 89
imp 502 506
imp 507 89
= 7 477
imp 509 89
all 510
imp 511 89
+ 448 1
= 513 477
imp 514 89
imp 512 515
imp 516 89
= 117 5
= 17 1
imp 519 89
imp 518 520
imp 521 89
imp 517 522
imp 508 523
all 524
all 525
all 526
all 527
all 528
all 529
imp 327 260
imp 293 531
imp 276 532
all 533
all 534
all 535
all 536
imp 327 257
imp 293 538
all 539
all 540
all 541
all 542
+ 132 315
= 432 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 350 551
all 552
all 553
all 554
= 25 69
imp 556 89
all 557
imp 558 89
imp 225 559
all 560
all 561
imp 197 113
imp 444 563
all 564
all 565
+ 17 132
* 477 5
+ 567 568
+ 17 117
* 477 1
+ 570 571
= 569 572
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
+ 132 568
+ 117 571
= 580 581
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 579 588
all 589
all 590
all 591
all 592
imp 588 579
all 594
all 595
all 596
all 597
imp 444 440
all 599
all 600
+ 117 17
+ 602 450
= 449 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 421
imp 421 610
imp 612 89
imp 611 613
imp 614 89
all 615
all 616
all 617
+ 570 1
= 619 5
imp 620 89
all 621
imp 622 89
imp 191 623
imp 458 624
all 625
all 626
all 627
+ 5 117
= 174 629
imp 630 89
all 631
imp 632 89
imp 633 113
imp 458 634
all 635
all 636
all 637
= 174 117
imp 639 89
all 640
imp 641 89
imp 255 109
imp 642 643
imp 458 644
all 645
all 646
all 647
+ 117 568
+ 17 571
= 649 650
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
= 580 650
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 657 664
imp 588 665
all 666
all 667
all 668
all 669
+ 17 315
= 432 671
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
all 678
all 679
* 0 5
+ 117 681
+ 17 48
= 682 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 109
imp 109 690
imp 692 89
imp 691 693
imp 694 89
all 695
all 696
= 132 0
= 5 117
imp 698 699
= 221 477
imp 701 89
all 702
imp 703 89
= 174 477
imp 705 89
all 706
imp 707 89
+ 571 17
= 709 132
imp 710 89
all 711
imp 712 89
imp 713 89
imp 708 714
imp 715 89
imp 704 716
imp 717 89
imp 700 718
imp 719 89
imp 698 333
+ 571 5
= 722 117
imp 723 89
all 724
imp 725 89
imp 726 89
imp 512 727
imp 728 89
imp 704 729
imp 730 89
imp 721 731
imp 732 89
v n6
* 734 5
+ 477 735
* 734 1
+ 132 737
= 736 738
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 109
imp 109 745
imp 747 89
imp 746 748
imp 749 89
imp 733 750
imp 720 751
all 752
all 753
all 754
all 755
all 756
imp 270 699
+ 315 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 642 764
imp 765 89
imp 276 766
imp 767 89
imp 758 768
imp 769 89
imp 327 109
imp 770 771
all 772
all 773
all 774
all 775
= 339 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 338 781
imp 782 89
imp 303 783
imp 784 89
imp 299 785
imp 786 89
imp 787 196
all 788
all 789
= 70 117
imp 791 89
all 792
imp 793 89
imp 196 794
imp 794 196
imp 796 89
imp 795 797
imp 798 89
imp 350 799
all 800
all 801
all 802
+ 132 69
+ 117 70
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 271 313
= 339 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 338 818
imp 819 89
imp 303 820
imp 821 89
imp 813 822
imp 823 89
imp 824 333
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 383 196
all 832
imp 393 833
imp 833 393
imp 835 89
imp 834 836
imp 837 89
all 838
imp 393 89
imp 383 384
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
* 359 5
+ 849 51
= 371 850
imp 851 89
all 852
all 853
imp 853 89
imp 855 89
all 856
= 850 389
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
+ 371 51
= 5 864
imp 865 89
all 866
imp 867 89
imp 840 868
imp 868 840
imp 870 89
imp 869 871
imp 872 89
all 873
= 51 389
imp 875 89
all 876
imp 877 89
imp 878 89
+ 117 849
+ 17 371
= 880 881
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
imp 887 89
= 17 389
imp 889 89
all 890
imp 891 89
imp 892 393
imp 393 892
imp 894 89
imp 893 895
imp 896 89
imp 888 897
imp 897 888
imp 899 89
imp 898 900
imp 901 89
all 902
all 903
+ 138 568
+ 602 571
= 905 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 588
all 914
all 915
all 916
all 917
imp 588 913
all 919
all 920
all 921
all 922
= 18 389
imp 924 89
all 925
imp 926 89
imp 927 897
imp 897 927
imp 929 89
imp 928 930
imp 931 89
all 932
all 933
+ 5 51
= 935 389
imp 936 89
all 937
imp 938 89
imp 939 840
imp 840 939
imp 941 89
imp 940 942
imp 943 89
all 944
= 450 117
imp 946 89
all 947
imp 948 89
imp 458 657
imp 949 950
all 951
all 952
all 953
all 954
s 153
+ 956 1
= 957 69
imp 958 89
all 959
imp 960 89
= 498 17
imp 962 89
all 963
imp 964 89
imp 961 965
all 966
all 967
all 968
= 476 117
imp 970 89
all 971
imp 972 89
s 138
+ 974 1
= 975 140
imp 976 89
all 977
imp 978 89
imp 113 979
imp 973 980
all 981
all 982
all 983
all 984
imp 868 89
imp 986 393
imp 393 986
imp 988 89
imp 987 989
imp 990 89
all 991
+ 117 735
+ 17 737
= 993 994
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
+ 477 117
+ 1002 735
+ 138 737
= 1003 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1001 1011
imp 745 1012
all 1013
all 1014
all 1015
all 1016
all 1017
+ 151 568
+ 281 571
= 1019 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 588 1027
all 1028
all 1029
all 1030
all 1031
+ 17 17
+ 1033 448
= 1034 460
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 255 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 393 1047
imp 338 1048
all 1049
all 1050
* 359 17
+ 1052 51
+ 1053 448
= 1054 460
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 255 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 868 1067
imp 338 1068
all 1069
all 1070
= 117 389
imp 1072 89
all 1073
imp 1074 89
+ 117 51
+ 1076 450
= 459 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
= 17 864
imp 1085 89
all 1086
imp 1087 89
imp 393 1088
imp 1088 393
imp 1090 89
imp 1089 1091
imp 1092 89
imp 1084 1093
imp 1075 1094
all 1095
all 1096
all 1097
imp 1088 1047
imp 338 1099
all 1100
all 1101
imp 1088 1067
imp 338 1103
all 1104
all 1105
imp 1047 393
imp 892 1107
all 1108
all 1109
imp 1067 868
imp 892 1111
all 1112
all 1113
= 477 0
= 117 359
imp 1115 1116
= 221 734
imp 1118 89
all 1119
imp 1120 89
= 476 734
imp 1122 89
all 1123
imp 1124 89
+ 737 132
= 1126 359
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1125 1131
imp 1132 89
imp 1121 1133
imp 1134 89
imp 1117 1135
imp 1136 89
= 17 51
imp 1115 1138
= 498 734
imp 1140 89
all 1141
imp 1142 89
+ 737 117
= 1144 51
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1143 1149
imp 1150 89
imp 1121 1151
imp 1152 89
imp 1139 1153
imp 1154 89
* 117 132
= 5 1156
imp 1115 1157
= 174 734
imp 1159 89
all 1160
imp 1161 89
+ 737 17
* 132 477
= 1163 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1162 1169
imp 1170 89
imp 1121 1171
imp 1172 89
imp 1158 1173
imp 1174 89
+ 5 17
= 1 1176
imp 1115 1177
= 7 734
imp 1179 89
all 1180
imp 1181 89
+ 737 5
= 1183 570
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1182 1188
imp 1189 89
imp 1121 1190
imp 1191 89
imp 1178 1192
imp 1193 89
v n7
* 1195 5
+ 17 1196
* 359 734
+ 1198 51
* 1195 1
+ 1199 1200
= 1197 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1194 1208
imp 1175 1209
imp 1155 1210
imp 1137 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
= 117 0
= 5 51
imp 1219 1220
= 221 132
imp 1222 89
all 1223
imp 1224 89
= 174 132
imp 1226 89
all 1227
imp 1228 89
+ 450 17
= 1230 51
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1229 1235
imp 1236 89
imp 1225 1237
imp 1238 89
imp 1221 1239
imp 1240 89
= 1 18
imp 1219 1242
+ 450 5
= 1244 602
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 280 1249
imp 1250 89
imp 1225 1251
imp 1252 89
imp 1243 1253
imp 1254 89
+ 17 568
+ 132 51
+ 1257 571
= 1256 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1255 1265
imp 1241 1266
all 1267
all 1268
all 1269
all 1270
imp 868 892
imp 892 868
imp 1273 89
imp 1272 1274
imp 1275 89
imp 1084 1276
imp 1075 1277
all 1278
all 1279
all 1280
imp 270 361
= 316 17
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 255 1287
imp 1288 89
imp 276 1289
imp 1290 89
imp 1282 1291
imp 1292 89
imp 642 361
imp 1293 1294
all 1295
all 1296
all 1297
imp 868 842
imp 842 868
imp 1300 89
imp 1299 1301
imp 1302 89
all 1303
imp 1304 89
imp 839 1305
imp 1306 89
imp 1307 89
imp 992 1308
imp 1309 89
imp 1310 89
imp 874 1311
imp 1312 89
imp 1313 89
imp 555 1314
imp 1315 89
imp 1316 89
imp 1298 1317
imp 1318 89
imp 1319 89
imp 1281 1320
imp 1321 89
imp 1322 89
imp 1098 1323
imp 1324 89
imp 1325 89
imp 1271 1326
imp 1327 89
imp 1328 89
imp 1218 1329
imp 1330 89
imp 1331 89
imp 1114 1332
imp 1333 89
imp 1334 89
imp 1110 1335
imp 1336 89
imp 1337 89
imp 1106 1338
imp 1339 89
imp 1340 89
imp 1102 1341
imp 1342 89
imp 1343 89
imp 1071 1344
imp 1345 89
hyp
+ 1033 568
+ 132 571
= 1348 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 280 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
spec 1360 1 1347
= 7 173
imp 1364 89
all 1365
imp 1366 89
= 174 233
imp 1368 89
all 1369
imp 1370 89
= 498 5
imp 1372 89
all 1373
imp 1374 89
imp 1375 191
imp 1371 1376
imp 113 1375
imp 965 1378
all 1379
spec 130 198 1347
spec 1380 6 1381
spec 1377 17 1382
spec 180 1 1347
spec 179 5 1384
= 389 5
spec 207 1 1347
refl 5
law 1388
subst 333 5 389 1347 1389
mp 1386 1387 1390
intro 1391
mp 209 1385 1392
mp 1367 1383 1393
mp 642 1394 1347
mp 255 1347 1395
+ 5 5
* 117 0
+ 1397 1398
= 1399 671
imp 1400 89
all 1401
imp 1402 89
spec 1039 0 1347
* 17 0
+ 389 1405
+ 5 1405
= 1406 1407
spec 1401 0 1347
= 1399 1
= 1397 1
+ 17 1398
= 1 1412
= 1412 1
+ 5 0
add0 5
law 1416
= 1412 25
mul0 17
law 1419
refl 1407
law 1421
subst 1418 1405 0 1420 1422
subst 1414 1415 5 1417 1423
subst 1413 1407 5 1424 1422
subst 1411 5 1407 1425 1390
+ 389 0
add0 389
law 1428
+ 1397 1
= 1399 1430
refl 1406
law 1432
subst 1431 1405 0 1420 1433
subst 1410 1427 389 1429 1434
subst 1410 389 1407 1426 1435
mp 1408 1409 1436
intro 1437
mp 1403 1404 1438
intro 1439
mp 1041 1396 1440
intro 1441
mp 1044 1363 1442
intro 1443
mp 1362 1347 1444
intro 1445
gen 1446
mp 392 1347 1447
intro 1448
dne 1449
intro 1450
intro 1451
gen 1452
gen 1453
mp 1051 1347 1454
+ 1053 568
= 1456 1349
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 280 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
spec 1467 1 1347
+ 1 51
+ 1 1471
= 1472 5
spec 207 1471 1347
+ 5 935
= 1475 1
subst 333 5 864 1347 1389
+ 51 389
= 1 850
= 850 1
+ 389 51
+ 1397 51
= 1482 1
+ 1 221
+ 5 221
+ 51 8
= 1485 1486
spec 34 1 1347
spec 33 51 1488
spec 1487 1 1489
= 1475 8
spec 15 1 1347
spec 14 51 1492
refl 1472
law 1494
subst 1491 1471 221 1493 1495
+ 5 8
= 1430 1497
spec 23 1 1347
spec 22 1 1499
spec 1498 51 1500
subst 1483 1472 1484 1496 1501
subst 1483 1484 1478 1490 1502
= 850 1471
= 849 1
+ 51 51
* 1506 1
* 1506 5
= 1508 1
+ 55 55
* 51 5
+ 1511 1511
= 1512 1
+ 1 55
+ 5 1511
= 1515 8
spec 56 1 1347
refl 1514
law 1518
subst 1516 55 1 1517 1519
+ 1 1511
= 1512 1521
refl 1510
law 1523
subst 1522 55 1 1517 1524
subst 1513 1514 389 1520 1525
= 1507 1510
+ 51 5
* 1528 1
+ 55 59
= 1529 1530
all 1531
spec 80 51 1347
spec 1532 51 1533
spec 1527 1 1534
subst 1509 1510 389 1526 1535
= 849 64
= 1 1506
= 1506 1
+ 51 0
s 1540
= 1541 198
add0 51
law 1543
refl 1541
law 1545
subst 1542 1540 51 1544 1546
addS 51 0
law 1548
subst 1539 1541 359 1547 1549
refl 1506
law 1551
subst 1538 1506 359 1550 1552
refl 371
law 1554
subst 1537 359 1506 1553 1555
subst 1505 1507 389 1536 1556
refl 864
law 1558
subst 1504 371 389 1557 1559
subst 1480 1481 1478 1503 1560
subst 1479 864 1478 1561 1559
subst 1476 1484 1478 1490 1496
subst 1476 1478 864 1562 1563
subst 1476 864 5 1477 1564
mp 1473 1474 1565
intro 1566
mp 209 1385 1567
mp 1367 1383 1568
mp 642 1569 1347
mp 255 1347 1570
+ 850 1398
= 1572 671
imp 1573 89
all 1574
imp 1575 89
spec 1059 0 1347
+ 864 1405
= 1578 1407
spec 1574 0 1347
= 1572 1
subst 1480 5 1407 1425 1477
+ 1478 0
add0 1478
law 1584
+ 1478 1405
+ 51 1397
+ 1587 1398
+ 1587 1
= 1588 1589
refl 1586
law 1591
subst 1590 1405 0 1420 1592
+ 1 1398
= 1572 1594
refl 1578
law 1596
subst 1595 864 1478 1561 1597
subst 1581 1586 1583 1593 1598
subst 1581 1583 1478 1585 1599
subst 1581 1478 864 1562 1600
subst 1581 864 1407 1582 1601
mp 1579 1580 1602
intro 1603
mp 1576 1577 1604
intro 1605
mp 1061 1571 1606
intro 1607
mp 1064 1470 1608
intro 1609
mp 1469 1347 1610
intro 1611
gen 1612
mp 867 1347 1613
intro 1614
dne 1615
intro 1616
intro 1617
gen 1618
gen 1619
mp 1071 1347 1620
imp 892 89
imp 1622 1088
imp 1088 1622
imp 1624 89
imp 1623 1625
spec 873 5 1347
mp 1623 1347 1347
intro 1628
intro 1629
mp 1626 1627 1630
intro 1631
dne 1632
mp 1622 1633 1347
+ 1033 735
+ 477 737
= 1635 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 512 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
+ 13 51
+ 1650 1650
= 1651 570
+ 1176 51
s 1653
+ 1654 1
= 1655 132
imp 1656 89
all 1657
imp 1658 89
+ 570 51
+ 1660 1660
+ 1661 568
= 1662 1349
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1659 1670
imp 1671 89
spec 1647 1650 1347
* 1653 359
s 1674
+ 1675 1
* 132 359
= 1676 1677
imp 1678 89
all 1679
imp 1680 89
* 1660 5
s 1682
+ 1683 1
= 1684 568
imp 1685 89
all 1686
imp 1687 89
s 1660
+ 1689 1
= 1690 477
imp 1691 89
all 1692
imp 1693 89
imp 1688 1694
+ 117 132
+ 1696 51
* 1697 5
s 1698
+ 1699 1
= 1700 69
imp 1701 89
all 1702
imp 1703 89
s 1697
+ 1705 1
= 1706 17
imp 1707 89
all 1708
imp 1709 89
imp 1704 1710
all 1711
spec 968 1650 1347
spec 1712 117 1713
spec 1695 359 1714
* 477 359
= 7 1716
imp 1717 89
all 1718
imp 1719 89
* 1650 359
+ 1653 1653
= 1722 1
+ 1 1397
+ 1 1724
+ 51 1725
+ 51 1726
= 1 1674
= 1674 1
+ 51 13
* 1730 1506
+ 51 1176
* 1732 1506
= 1733 1
+ 1506 1725
+ 1506 1
+ 51 221
= 1736 1737
+ 1528 1
= 1739 1486
all 1740
spec 23 51 1347
spec 1741 51 1742
spec 1738 1725 1743
* 51 1506
* 13 1506
+ 1745 1746
* 1176 1506
+ 1745 1748
= 1749 1
+ 1506 1746
+ 1506 1748
= 1752 1736
= 1748 1
+ 389 1397
spec 1498 1397 1500
* 1 1506
* 5 1506
+ 1757 1758
* 17 1506
+ 1758 1760
= 1761 1
+ 389 1758
+ 1397 1760
= 1764 1430
= 1760 1
* 5 51
+ 1767 1767
* 17 51
+ 1769 1769
= 1770 1
+ 5 1767
+ 17 1769
= 1773 25
spec 53 5 1347
refl 1772
law 1776
subst 1774 1767 5 1775 1777
+ 1 1769
= 1770 1779
refl 1768
law 1781
subst 1780 1767 5 1775 1782
subst 1771 1772 1397 1778 1783
* 17 221
+ 1769 70
= 1785 1786
* 117 8
+ 153 315
= 1788 1789
all 1790
spec 74 5 1347
spec 1791 51 1792
spec 1787 51 1793
subst 1766 1768 1397 1784 1794
refl 1763
law 1796
subst 1765 1758 1397 1795 1797
+ 1 1760
= 1761 1799
= 1758 1
+ 52 52
= 1768 1
+ 1 52
= 1772 8
spec 53 1 1347
refl 1804
law 1807
subst 1805 52 1 1806 1808
+ 1 1767
= 1768 1810
refl 1802
law 1812
subst 1811 52 1 1806 1813
subst 1803 1804 389 1809 1814
* 5 221
+ 1767 59
= 1816 1817
spec 74 1 1347
spec 73 51 1819
spec 1818 51 1820
subst 1801 1802 389 1815 1821
refl 1759
law 1823
subst 1800 1757 389 1822 1824
subst 1762 1763 1755 1798 1825
* 1176 1
+ 59 70
= 1827 1828
spec 80 1 1347
spec 79 5 1830
spec 1829 1506 1831
subst 1754 1759 1755 1826 1832
subst 1754 1755 1725 1756 1833
refl 1751
law 1835
subst 1753 1746 1725 1834 1836
+ 1 1748
= 1749 1838
= 1745 1
* 51 51
+ 1841 1841
= 1842 1
+ 51 1841
= 1844 221
spec 56 51 1347
refl 1844
law 1847
subst 1845 1841 51 1846 1848
+ 1 1841
= 1842 1850
refl 1842
law 1852
subst 1851 1841 51 1846 1853
subst 1843 1844 1506 1849 1854
* 51 221
+ 1841 55
= 1856 1857
* 51 8
+ 1511 55
= 1859 1860
all 1861
spec 74 51 1347
spec 1862 51 1863
spec 1858 51 1864
subst 1840 1842 1506 1855 1865
refl 1747
law 1867
subst 1839 1745 1506 1866 1868
subst 1750 1751 1735 1837 1869
* 1732 1
+ 55 1827
= 1871 1872
spec 1532 13 1533
spec 1873 1506 1874
subst 1734 1747 1735 1870 1875
subst 1734 1735 1727 1744 1876
* 1730 359
* 1732 359
= 1879 1871
refl 1878
law 1881
subst 1880 359 1506 1553 1882
* 1 359
= 1674 1884
= 1653 1
+ 1 1528
spec 1487 5 1489
+ 1 935
+ 17 51
+ 5 1890
= 1891 8
= 25 42
spec 15 5 1347
spec 1893 51 1894
refl 1889
law 1896
subst 1892 935 1528 1895 1897
+ 1176 1
= 1899 31
spec 22 5 1499
spec 1900 51 1901
subst 1886 1889 1887 1898 1902
subst 1886 1887 1730 1888 1903
refl 1721
law 1905
subst 1885 1650 1730 1904 1906
subst 1729 1878 1731 1883 1907
subst 1729 1731 1727 1877 1908
subst 1728 1721 1727 1909 1906
+ 1730 1730
+ 1732 1732
= 1912 1
+ 13 1730
+ 51 1914
+ 1176 1732
+ 51 1916
= 1917 221
= 1916 1
+ 51 1724
+ 1 1920
spec 1487 1724 1489
+ 5 1730
+ 1 1923
+ 17 1732
+ 5 1925
= 1926 8
= 1925 1
+ 5 13
+ 51 1929
+ 17 1176
+ 51 1931
= 1932 221
+ 117 8
+ 5 118
= 1934 1935
all 1936
spec 34 5 1347
spec 1937 1 1938
spec 32 5 1939
refl 1930
law 1941
subst 1933 1929 1724 1940 1942
+ 17 221
+ 51 25
= 1944 1945
spec 1937 51 1938
spec 1946 13 1947
subst 1928 1930 1920 1943 1948
refl 1924
law 1950
subst 1927 1923 1920 1949 1951
spec 1900 1730 1901
subst 1919 1924 1921 1952 1953
subst 1919 1921 1726 1922 1954
refl 1915
law 1956
subst 1918 1914 1726 1955 1957
+ 1732 1
+ 51 1899
= 1959 1960
spec 1741 13 1742
spec 1961 1730 1962
subst 1913 1915 1727 1958 1963
+ 1730 1650
+ 1732 1653
= 1966 1959
refl 1965
law 1968
subst 1967 1650 1730 1904 1969
+ 1 1653
= 1722 1971
refl 1651
law 1973
subst 1972 1650 1730 1904 1974
subst 1723 1965 1911 1970 1975
subst 1723 1911 1727 1964 1976
subst 1723 1727 1721 1910 1977
s 1661
+ 1979 1
= 1980 5
imp 1981 89
all 1982
imp 1983 89
+ 117 117
* 117 359
= 1 1677
= 1677 1
* 117 1506
* 132 1506
= 1990 1
* 117 51
+ 1992 1992
* 132 51
+ 1994 1994
= 1995 1
+ 117 1992
+ 132 1994
= 1998 133
spec 53 117 1347
refl 1997
law 2001
subst 1999 1992 117 2000 2002
+ 1 1994
= 1995 2004
refl 1993
law 2006
subst 2005 1992 117 2000 2007
subst 1996 1997 1985 2003 2008
* 132 221
+ 1994 450
= 2010 2011
* 477 8
+ 568 571
= 2013 2014
all 2015
spec 74 117 1347
spec 2016 51 2017
spec 2012 51 2018
subst 1991 1993 1985 2009 2019
= 1677 450
refl 1986
law 2022
subst 2021 359 1506 1553 2023
subst 1988 1989 1985 2020 2024
subst 1987 1986 1985 2025 2023
+ 477 477
= 7 2027
imp 2028 89
all 2029
imp 2030 89
= 1 1722
subst 2032 1651 570 1347 1974
= 133 132
imp 2034 89
all 2035
imp 2036 89
= 498 132
imp 2038 89
all 2039
imp 2040 89
= 476 477
imp 2042 89
all 2043
imp 2044 89
+ 477 1
= 2046 5
imp 2047 89
all 2048
imp 2049 89
+ 132 477
s 2051
+ 2052 1
+ 477 5
= 2053 2054
imp 2055 89
all 2056
imp 2057 89
imp 2050 2058
imp 2045 2059
+ 478 1
= 2061 734
imp 2062 89
all 2063
imp 2064 89
+ 477 17
s 2066
+ 2067 1
+ 734 5
= 2068 2069
imp 2070 89
all 2071
imp 2072 89
imp 113 2073
imp 2065 2074
all 2075
s 734
+ 2077 1
= 2078 117
imp 2079 89
all 2080
imp 2081 89
+ 734 17
s 2083
+ 2084 1
= 2085 140
imp 2086 89
all 2087
imp 2088 89
imp 113 2089
imp 2082 2090
all 2091
all 2092
spec 984 17 1347
spec 2093 117 2094
spec 2076 117 2095
spec 2060 117 2096
mp 2041 2097 1347
spec 97 117 1347
mp 2037 2098 2099
subst 2031 570 1651 2033 2100
subst 1984 1985 1986 2026 2101
subst 1720 1651 1721 1978 2102
mp 1681 1715 2103
mp 1659 1347 2104
* 132 0
+ 1722 2106
= 2107 460
imp 2108 89
all 2109
imp 2110 89
spec 1667 0 1347
+ 1651 1398
+ 17 1992
= 2113 2114
spec 2109 51 1347
= 2107 1
+ 117 1994
= 1 2118
= 2118 118
refl 2114
law 2121
subst 2120 1992 117 2000 2122
subst 2119 2114 570 2123 2122
subst 1723 570 2114 2124 1347
subst 2032 1651 1727 1977 1974
+ 1727 0
add0 1727
law 2128
+ 1727 1398
+ 5 1033
+ 5 2131
+ 51 2132
+ 51 2133
+ 2134 2106
+ 2134 1
= 2135 2136
mul0 117
law 2138
refl 2130
law 2140
subst 2137 1398 0 2139 2141
+ 1 2106
= 2107 2143
refl 2113
law 2145
subst 2144 1651 1727 1977 2146
subst 2117 2130 2127 2142 2147
subst 2117 2127 1727 2129 2148
subst 2117 1727 1651 2126 2149
subst 2117 1651 2114 2125 2150
mp 2115 2116 2151
intro 2152
mp 2111 2112 2153
intro 2154
mp 1669 2105 2155
intro 2156
mp 1672 1673 2157
intro 2158
intro 2159
+ 1 132
= 1722 2161
refl 17
law 2163
subst 313 17 864 1347 2164
+ 850 1
= 1722 2166
= 1 132
refl 117
law 2169
subst 2168 117 850 1347 2170
+ 864 850
+ 850 1053
= 1 2173
= 2173 1
+ 1478 1587
+ 51 1033
+ 1587 2177
= 2178 1
+ 389 1587
+ 51 2180
+ 1397 2177
+ 51 2182
= 2183 221
= 2182 1
+ 1 1587
+ 1 2186
+ 5 2177
+ 5 2188
= 2189 8
spec 1487 1397 1489
refl 2187
law 2192
subst 2190 2186 1920 2191 2193
spec 1498 1587 1500
subst 2185 2187 1921 2194 2195
subst 2185 1921 1726 1922 2196
refl 2181
law 2198
subst 2184 2180 1726 2197 2199
+ 51 1430
= 1589 2201
spec 1741 389 1742
spec 2202 1587 2203
subst 2179 2181 1727 2200 2204
+ 1478 850
+ 1587 1053
= 2207 1589
= 1053 1
+ 1033 51
= 2210 1
+ 5 1528
spec 1946 5 1947
+ 17 1890
= 2214 25
refl 1475
law 2216
subst 2215 935 1528 1895 2217
+ 1033 1
+ 17 25
= 2219 2220
= 164 1934
all 2222
spec 23 5 1347
spec 2223 5 2224
spec 2221 51 2225
subst 2211 1475 2212 2218 2226
subst 2211 2212 1587 2213 2227
= 1053 1471
= 1052 1
* 1506 17
= 2231 1
* 51 17
+ 2233 2233
= 2234 1
+ 17 2233
= 2236 25
spec 56 5 1347
refl 1515
law 2239
subst 2237 1511 5 2238 2240
+ 1 2233
= 2234 2242
refl 1512
law 2244
subst 2243 1511 5 2238 2245
subst 2235 1515 1397 2241 2246
spec 1527 5 1534
subst 2232 1512 1397 2247 2248
* 1 17
= 1052 2250
refl 849
law 2252
subst 2251 359 1506 1553 2253
subst 2230 1508 1397 2249 2254
refl 850
law 2256
subst 2229 849 1397 2255 2257
subst 2209 1482 1587 2228 2258
refl 2206
law 2260
subst 2208 850 1587 2259 2261
+ 1 1053
= 2173 2263
refl 2172
law 2265
subst 2264 864 1478 1561 2266
subst 2175 2206 2176 2262 2267
subst 2175 2176 1727 2205 2268
subst 2174 2172 1727 2269 2266
subst 1723 1727 2172 2270 1977
subst 2167 850 117 2171 2271
subst 2162 864 17 2165 2272
mp 1652 2160 2273
mp 1649 1347 2274
intro 2275
gen 2276
mp 1087 1634 2277
intro 2278
dne 2279
mp 1362 1347 2280
intro 2281
gen 2282
mp 1087 1347 2283
intro 2284
dne 2285
mp 1047 1347 2286
intro 2287
= 1348 581
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 280 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 393 2301
imp 255 2302
spec 1050 5 1347
spec 2303 1 2304
mp 338 2305 1347
mp 393 2306 1347
mp 1047 1347 2307
intro 2308
mp 840 2288 2309
intro 2310
dne 2311
intro 2312
intro 2313
gen 2314
gen 2315
mp 1102 1347 2316
imp 1088 89
imp 2318 892
imp 892 2318
imp 2320 89
imp 2319 2321
spec 991 5 1347
mp 2319 1347 1347
intro 2324
intro 2325
mp 2322 2323 2326
intro 2327
dne 2328
mp 2318 2329 1347
+ 1053 735
= 2331 1636
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 512 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
* 359 13
+ 2345 51
= 2346 570
s 1176
+ 2348 1
= 2349 132
imp 2350 89
all 2351
imp 2352 89
* 359 570
+ 2354 51
+ 2355 568
= 2356 1349
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2353 2364
imp 2365 89
spec 2342 13 1347
* 1176 359
s 2368
+ 2369 1
= 2370 1677
imp 2371 89
all 2372
imp 2373 89
* 570 5
s 2375
+ 2376 1
= 2377 568
imp 2378 89
all 2379
imp 2380 89
s 570
+ 2382 1
= 2383 477
imp 2384 89
all 2385
imp 2386 89
imp 2381 2387
* 1696 5
s 2389
+ 2390 1
= 2391 69
imp 2392 89
all 2393
imp 2394 89
s 1696
+ 2396 1
= 2397 17
imp 2398 89
all 2399
imp 2400 89
imp 2395 2401
all 2402
spec 968 13 1347
spec 2403 117 2404
spec 2388 359 2405
+ 13 13
* 13 359
+ 1176 1176
= 2409 1
= 1 2368
= 2368 1
= 2368 1827
refl 2408
law 2414
subst 2413 359 1506 1553 2415
subst 2412 1746 1725 1834 2416
subst 2411 2408 1725 2417 2415
+ 1 1929
+ 5 1931
= 2420 8
refl 2419
law 2422
subst 2421 1929 1724 1940 2423
spec 1900 13 1901
subst 2410 2419 1725 2424 2425
subst 2410 1725 2408 2418 2426
+ 570 570
s 2428
+ 2429 1
= 2430 5
imp 2431 89
all 2432
imp 2433 89
* 359 1176
+ 2435 51
s 2436
+ 2437 1
+ 132 132
= 2438 2439
imp 2440 89
all 2441
imp 2442 89
s 2409
+ 2444 1
= 2445 2437
imp 2446 89
all 2447
imp 2448 89
s 2355
= 2430 2450
imp 2451 89
all 2452
imp 2453 89
+ 2450 1
= 2455 5
imp 2456 89
all 2457
imp 2458 89
imp 2459 2434
imp 2454 2460
+ 1696 1696
s 2462
+ 2463 1
= 2464 17
imp 2465 89
all 2466
imp 2467 89
= 2464 5
imp 2469 89
all 2470
imp 2471 89
imp 113 2472
imp 2468 2473
all 2474
s 2346
s 2407
spec 130 2477 1347
spec 2475 2476 2478
spec 2461 1985 2479
+ 2409 1
= 2481 2436
imp 2482 89
all 2483
imp 2484 89
+ 2428 1
= 2486 5
imp 2487 89
all 2488
imp 2489 89
= 2430 6
imp 2491 89
all 2492
imp 2493 89
imp 2490 2494
spec 180 2407 1347
spec 2495 2346 2496
+ 2407 51
= 2498 2346
spec 2483 51 1347
+ 2409 51
= 2501 1
= 1 2436
= 2436 1
+ 1725 51
+ 2132 51
= 2506 1
+ 1724 51
+ 1 2508
+ 2131 51
+ 5 2510
= 2511 8
= 2510 1
+ 1 1482
+ 5 2210
= 2515 8
refl 2514
law 2517
subst 2516 1482 1587 2228 2518
+ 2131 1
+ 5 2219
= 2520 2521
spec 22 1397 1499
spec 2522 51 2523
subst 2513 2514 2186 2519 2524
subst 2513 2186 1920 2191 2525
refl 2509
law 2527
subst 2512 2508 1920 2526 2528
+ 2132 1
+ 5 2520
= 2530 2531
spec 22 1724 1499
spec 2532 51 2533
subst 2507 2509 1921 2529 2534
subst 2507 1921 1726 1922 2535
= 2436 1471
= 2435 1
* 1506 13
* 1506 1176
= 2540 1
* 51 13
+ 2542 2542
* 51 1176
+ 2544 2544
= 2545 1
+ 13 2542
+ 1176 2544
= 2548 1899
= 2544 1
+ 55 1511
+ 1511 2233
= 2552 1
+ 5 2233
= 2554 8
refl 1521
law 2556
subst 2555 1511 5 2238 2557
= 2552 2242
refl 2551
law 2560
subst 2559 55 1 1517 2561
subst 2553 1521 13 2558 2562
spec 1862 1 1863
spec 1861 5 2564
subst 2550 2551 13 2563 2565
refl 2547
law 2567
subst 2549 2542 13 2566 2568
+ 1 2544
= 2545 2570
refl 2543
law 2572
subst 2571 2542 13 2566 2573
subst 2546 2547 2407 2569 2574
spec 1527 13 1534
subst 2541 2543 2407 2575 2576
subst 2541 2407 1725 2426 2577
* 1 1176
= 2435 2579
refl 2345
law 2581
subst 2580 359 1506 1553 2582
subst 2538 2539 1725 2578 2583
refl 2346
law 2585
subst 2537 2345 1725 2584 2586
subst 2504 2505 1726 2536 2587
subst 2503 2346 1726 2588 2586
= 2501 1471
refl 2498
law 2591
subst 2590 2407 1725 2426 2592
subst 2502 2505 1726 2536 2593
subst 2502 1726 2346 2589 2594
mp 2499 2500 2595
intro 2596
mp 2485 2497 2597
mp 2449 2480 2598
subst 2503 2346 570 1347 2586
subst 2031 570 2346 2600 2100
mp 2443 2599 2601
subst 2434 1985 1986 2026 2602
subst 1720 2407 2408 2427 2603
mp 2374 2406 2604
mp 2353 1347 2605
+ 2436 2106
= 2607 460
imp 2608 89
all 2609
imp 2610 89
spec 2361 0 1347
+ 2346 1398
= 2613 2114
spec 2609 51 1347
= 2607 1
subst 2504 570 2114 2124 1347
+ 1726 0
add0 1726
law 2619
+ 1726 1398
+ 2133 2106
+ 2133 1
= 2622 2623
refl 2621
law 2625
subst 2624 1398 0 2139 2626
= 2607 2143
refl 2613
law 2629
subst 2628 2346 1726 2588 2630
subst 2616 2621 2618 2627 2631
subst 2616 2618 1726 2620 2632
subst 2616 1726 2346 2589 2633
subst 2616 2346 2114 2617 2634
mp 2614 2615 2635
intro 2636
mp 2611 2612 2637
intro 2638
mp 2363 2606 2639
intro 2640
mp 2366 2367 2641
intro 2642
intro 2643
= 2436 2161
subst 313 17 389 1347 2164
= 2436 1430
+ 389 850
+ 1397 1053
= 1 2649
= 2649 1
= 2649 1430
refl 2648
law 2653
subst 2652 850 1587 2259 2654
subst 2651 2180 1726 2197 2655
subst 2650 2648 1726 2656 2654
subst 2504 1726 2648 2657 2588
subst 2647 850 117 2171 2658
subst 2645 389 17 2646 2659
mp 2347 2644 2660
mp 2344 1347 2661
intro 2662
gen 2663
mp 891 2330 2664
intro 2665
dne 2666
mp 1469 1347 2667
intro 2668
gen 2669
mp 1087 1347 2670
intro 2671
dne 2672
mp 1067 1347 2673
intro 2674
= 1456 581
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 280 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 868 2688
imp 255 2689
spec 1070 5 1347
spec 2690 1 2691
mp 338 2692 1347
mp 868 2693 1347
mp 1067 1347 2694
intro 2695
mp 986 2675 2696
intro 2697
dne 2698
intro 2699
intro 2700
gen 2701
gen 2702
mp 1106 1347 2703
= 1397 389
imp 2705 89
all 2706
imp 2707 89
imp 2708 892
imp 892 2708
imp 2710 89
imp 2709 2711
+ 1033 849
+ 117 371
= 2713 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2712 89
imp 2721 2722
imp 2722 2721
imp 2724 89
imp 2723 2725
+ 1985 849
= 2727 881
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
= 1033 389
imp 2735 89
all 2736
imp 2737 89
imp 2738 393
imp 393 2738
imp 2740 89
imp 2739 2741
imp 2742 89
imp 2734 2743
imp 2743 2734
imp 2745 89
imp 2744 2746
imp 2747 89
spec 903 389 1347
spec 2748 5 2749
mp 2723 1347 1347
intro 2751
intro 2752
mp 2726 2750 2753
intro 2754
dne 2755
= 371 117
imp 2757 89
all 2758
imp 2759 89
= 371 132
imp 2761 89
all 2762
imp 2763 89
+ 1985 568
= 2765 650
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 2734
imp 2764 2773
= 371 477
imp 2775 89
all 2776
imp 2777 89
imp 1001 888
imp 2778 2779
all 2780
imp 458 888
imp 2760 2782
all 2783
all 2784
spec 954 359 1347
spec 2785 17 2786
spec 2781 389 2787
spec 2774 5 2788
imp 1075 2760
imp 2760 1075
imp 2791 89
imp 2790 2792
spec 402 17 1347
mp 2790 1347 1347
intro 2795
intro 2796
mp 2793 2794 2797
intro 2798
dne 2799
mp 1075 2800 1347
mp 2760 2789 2801
mp 1041 2802 1347
mp 2721 2756 2803
mp 2709 1347 1347
intro 2805
intro 2806
mp 2712 2804 2807
intro 2808
dne 2809
= 389 389
spec 2706 1 1347
refl 389
law 2813
mp 2811 2812 2814
intro 2815
mp 2708 2810 2816
intro 2817
mp 1041 1347 1347
intro 2819
intro 2820
mp 1043 1347 2821
intro 2822
dne 2823
mp 1041 2818 2824
intro 2825
mp 255 1347 1347
intro 2827
intro 2828
mp 1043 1347 2829
intro 2830
dne 2831
mp 255 2826 2832
intro 2833
mp 1044 2834 1347
mp 892 1347 2835
intro 2836
gen 2837
mp 1046 1347 2838
intro 2839
dne 2840
intro 2841
intro 2842
gen 2843
gen 2844
mp 1110 1347 2845
= 850 864
imp 2847 89
all 2848
imp 2849 89
imp 862 2850
imp 2850 862
imp 2852 89
imp 2851 2853
spec 873 864 1347
mp 2852 1347 1347
intro 2856
intro 2857
mp 2854 2855 2858
intro 2859
dne 2860
= 864 864
spec 2848 1 1347
mp 2862 2863 1559
intro 2864
mp 2850 2861 2865
imp 861 892
imp 892 861
imp 2868 89
imp 2867 2869
+ 1053 849
= 2871 2714
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2870 89
imp 2878 2879
imp 2879 2878
imp 2881 89
imp 2880 2882
* 359 117
+ 2884 51
+ 2885 849
= 2886 881
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
= 1053 389
imp 2894 89
all 2895
imp 2896 89
imp 2897 393
imp 393 2897
imp 2899 89
imp 2898 2900
imp 2901 89
imp 2893 2902
imp 2902 2893
imp 2904 89
imp 2903 2905
imp 2906 89
spec 903 864 1347
spec 2907 5 2908
mp 2880 1347 1347
intro 2910
intro 2911
mp 2883 2909 2912
intro 2913
dne 2914
+ 2885 568
= 2916 650
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 2893
imp 2764 2924
spec 2781 864 2787
spec 2925 5 2926
mp 2760 2927 2801
mp 1061 2928 1347
mp 2878 2915 2929
mp 2868 1347 1347
intro 2931
intro 2932
mp 2870 2930 2933
intro 2934
dne 2935
mp 892 2936 1347
mp 861 2866 2937
intro 2938
mp 1622 1633 2939
intro 2940
mp 1061 1347 1347
intro 2942
intro 2943
mp 1063 1347 2944
intro 2945
dne 2946
mp 1061 2941 2947
intro 2948
mp 1063 1347 2829
intro 2950
dne 2951
mp 255 2949 2952
intro 2953
mp 1064 2954 1347
mp 1088 1347 2955
intro 2956
gen 2957
mp 1066 1347 2958
intro 2959
dne 2960
intro 2961
intro 2962
gen 2963
gen 2964
mp 1114 1347 2965
+ 1696 1196
= 2967 1201
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
+ 1696 1200
= 1197 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
v n8
* 2983 5
+ 117 2984
* 2983 1
+ 2051 2986
= 2985 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
+ 2051 2984
+ 17 2986
= 2995 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
= 2985 2996
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3003 3010
imp 2994 3011
* 359 132
+ 3013 51
v n9
* 3015 5
+ 132 3016
* 3015 1
+ 117 3018
= 3017 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
+ 117 3016
+ 17 3018
= 3027 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
= 3017 3028
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3035 3042
imp 3026 3043
all 3044
v n10
* 3046 5
+ 132 3047
* 3046 1
+ 117 3049
= 3048 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
+ 117 3047
+ 17 3049
= 3058 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
= 3048 3059
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3066 3073
imp 3057 3074
all 3075
all 3076
spec 669 477 1347
spec 3077 1 3078
spec 3045 1176 3079
spec 3012 3014 3080
= 734 0
= 1 570
imp 3082 3083
= 221 1195
imp 3085 89
all 3086
imp 3087 89
= 7 1195
imp 3089 89
all 3090
imp 3091 89
+ 1200 5
= 3093 1696
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3088 3100
imp 3101 89
imp 3084 3102
imp 3103 89
+ 17 2984
= 3105 2987
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3104 3112
= 1 1696
imp 271 3114
= 339 2051
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 338 3120
imp 3121 89
imp 303 3122
imp 3123 89
imp 3115 3124
imp 3125 89
+ 477 734
+ 3127 315
= 432 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3126 3135
all 3136
spec 554 1176 1347
spec 3137 477 3138
spec 3113 1 3139
mp 1194 3140 1347
mp 2982 3081 3141
+ 132 1196
+ 51 1200
= 3143 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
+ 117 1196
+ 1198 1200
= 3152 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
+ 132 2984
* 359 1195
+ 3162 2986
= 3161 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
+ 477 2984
= 3171 2996
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
+ 3162 17
+ 3179 2986
= 2995 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3178 3187
imp 3170 3188
+ 477 3016
* 359 2983
+ 3191 3018
= 3190 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
+ 1002 3016
+ 3191 17
+ 3201 3018
= 3200 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3035 3209
imp 3199 3210
all 3211
+ 734 3047
+ 132 3049
= 3213 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
+ 734 117
+ 3222 3047
+ 138 3049
= 3223 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3066 3231
imp 3221 3232
all 3233
all 3234
v n11
* 3236 5
+ 477 3237
* 3236 1
+ 132 3239
= 3238 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
+ 117 3237
+ 17 3239
= 3248 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
+ 1002 3237
+ 138 3239
= 3257 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3256 3265
imp 3247 3266
all 3267
all 3268
all 3269
spec 1017 477 1347
spec 3270 5 3271
spec 3235 3013 3272
spec 3212 17 3273
spec 3189 51 3274
* 477 734
+ 3276 1196
= 3277 3153
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
+ 3276 1200
= 3152 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
* 734 1195
+ 3293 2986
= 3161 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
+ 3293 2984
= 3302 2996
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
= 3161 2996
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3309 3316
imp 3301 3317
= 3190 3019
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
= 3190 3028
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3035 3332
imp 3325 3333
all 3334
spec 3077 5 3078
spec 3335 1156 3336
spec 3318 3013 3337
= 1 1164
imp 3082 3339
= 3093 3276
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3092 3345
imp 3346 89
imp 3088 3347
imp 3348 89
imp 3340 3349
imp 3350 89
= 3105 3294
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3351 3358
= 1 3276
imp 271 3360
= 339 3293
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 338 3366
imp 3367 89
imp 303 3368
imp 3369 89
imp 3361 3370
imp 3371 89
* 1195 2983
+ 3373 315
= 432 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3372 3381
all 3382
spec 554 1156 1347
spec 3383 477 3384
spec 3359 5 3385
mp 1175 3386 1347
mp 3292 3338 3387
+ 477 1196
+ 359 1200
= 3389 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
+ 734 2984
+ 359 2986
= 3398 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
* 734 17
+ 3407 2984
+ 1052 2986
= 3408 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3406 3416
+ 1195 3016
= 3418 3019
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
* 1195 17
+ 3426 3016
+ 281 3018
= 3427 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3425 3435
all 3436
+ 151 3047
+ 281 3049
= 3438 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3057 3446
all 3447
all 3448
spec 1031 477 1347
spec 3449 117 3450
spec 3437 359 3451
spec 3417 132 3452
= 1 359
imp 3082 3454
= 3093 359
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3092 3460
imp 3461 89
imp 3088 3462
imp 3463 89
imp 3455 3464
imp 3465 89
= 3105 3399
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3466 3473
imp 271 3454
= 339 359
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 338 3480
imp 3481 89
imp 303 3482
imp 3483 89
imp 3475 3484
imp 3485 89
+ 359 315
= 432 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3486 3494
all 3495
spec 554 359 1347
spec 3496 477 3497
spec 3474 117 3498
mp 1137 3499 1347
mp 3397 3453 3500
mp 3284 3388 3501
mp 3160 3275 3502
imp 3082 384
= 3093 51
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3092 3509
imp 3510 89
imp 3088 3511
imp 3512 89
imp 3504 3513
imp 3514 89
+ 51 2986
= 3105 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3515 3523
imp 271 384
= 339 51
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 338 3530
imp 3531 89
imp 303 3532
imp 3533 89
imp 3525 3534
imp 3535 89
+ 51 315
= 432 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3536 3544
all 3545
spec 554 51 1347
spec 3546 477 3547
spec 3524 17 3548
mp 1155 3549 1347
mp 3151 3503 3550
mp 2974 3142 3551
intro 3552
intro 3553
intro 3554
intro 3555
gen 3556
gen 3557
gen 3558
gen 3559
gen 3560
gen 3561
mp 1218 1347 3562
+ 132 117
+ 3564 568
= 3565 1258
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
+ 3564 571
= 1256 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
+ 477 132
+ 3581 737
= 993 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
+ 3581 735
= 3590 994
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 1001
imp 3589 3598
+ 117 1200
= 3143 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
+ 17 1200
= 3152 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
= 3143 3608
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3615 3622
imp 3607 3623
all 3624
+ 117 2986
= 3161 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3010 3316
imp 3633 3634
all 3635
all 3636
spec 669 117 1347
spec 3637 1 3638
spec 3625 18 3639
spec 3599 1890 3640
= 1 602
imp 698 3642
= 722 3564
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 512 3648
imp 3649 89
imp 704 3650
imp 3651 89
imp 3643 3652
imp 3653 89
+ 17 735
= 3655 3582
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3654 3662
= 1 3564
imp 271 3664
= 339 3581
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 338 3670
imp 3671 89
imp 303 3672
imp 3673 89
imp 3665 3674
imp 3675 89
+ 734 477
+ 3677 315
= 432 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3676 3685
all 3686
spec 554 18 1347
spec 3687 117 3688
spec 3663 1 3689
mp 1255 3690 1347
mp 3580 3641 3691
+ 51 571
= 649 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
+ 132 735
+ 51 737
= 3701 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
+ 567 735
+ 1890 737
= 3710 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3709 3718
= 3389 3600
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
+ 17 477
+ 3727 1196
+ 570 1200
= 3728 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3726 3736
all 3737
+ 567 2984
+ 570 2986
= 3739 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3633 3747
all 3748
all 3749
spec 597 117 1347
spec 3750 5 3751
spec 3738 51 3752
spec 3719 17 3753
imp 698 384
= 722 51
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 512 3760
imp 3761 89
imp 704 3762
imp 3763 89
imp 3755 3764
imp 3765 89
= 3655 3702
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3766 3773
spec 3546 117 3547
spec 3774 5 3775
mp 1241 3776 1347
mp 3700 3754 3777
mp 3572 3692 3778
intro 3779
intro 3780
gen 3781
gen 3782
gen 3783
gen 3784
mp 1271 1347 3785
= 1890 389
imp 3787 89
all 3788
imp 3789 89
imp 3790 1622
imp 1622 3790
imp 3792 89
imp 3791 3793
spec 944 5 1347
mp 3791 1347 1347
intro 3796
intro 3797
mp 3794 3795 3798
intro 3799
dne 3800
imp 393 3790
imp 3790 393
imp 3803 89
imp 3802 3804
+ 17 849
+ 1076 371
= 3806 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3805 89
imp 3814 3815
imp 3815 3814
imp 3817 89
imp 3816 3818
spec 903 1 1347
spec 902 935 3820
mp 3816 1347 1347
intro 3822
intro 3823
mp 3819 3821 3824
intro 3825
dne 3826
imp 657 888
imp 2764 3828
spec 2781 1 2787
spec 3829 935 3830
mp 2760 3831 2801
mp 1084 3832 1347
mp 3814 3827 3833
mp 3802 1347 1347
intro 3835
intro 3836
mp 3805 3834 3837
intro 3838
dne 3839
mp 393 3840 1347
mp 3790 3801 3841
mp 1622 1633 3842
intro 3843
mp 1089 1347 3844
mp 3803 1347 1347
intro 3846
intro 3847
mp 3805 3834 3848
intro 3849
dne 3850
mp 3792 1347 1347
intro 3852
intro 3853
mp 3794 3795 3854
intro 3855
dne 3856
mp 1624 1347 1347
intro 3858
intro 3859
mp 1626 1627 3860
intro 3861
dne 3862
mp 1088 3863 1347
mp 1622 3857 3864
mp 3790 3851 3865
intro 3866
mp 1090 3845 3867
intro 3868
intro 3869
intro 3870
gen 3871
gen 3872
gen 3873
mp 1098 1347 3874
spec 873 1 1347
mp 870 1347 1347
intro 3877
intro 3878
mp 872 3876 3879
intro 3880
dne 3881
mp 868 3882 1347
= 132 389
imp 3884 89
all 3885
imp 3886 89
= 117 864
imp 3888 89
all 3889
imp 3890 89
imp 393 3891
imp 3891 393
imp 3893 89
imp 3892 3894
imp 3895 89
imp 1265 3896
imp 3887 3897
= 477 389
imp 3899 89
all 3900
imp 3901 89
+ 1076 737
= 3655 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 1093
imp 3902 3911
all 3912
spec 1097 17 1347
spec 3913 5 3914
spec 3898 1 3915
mp 1075 3916 1347
mp 1084 3917 1347
mp 1090 1347 1347
intro 3919
intro 3920
mp 1092 3918 3921
intro 3922
dne 3923
mp 1088 3924 1347
mp 393 3883 3925
intro 3926
mp 2318 2329 3927
intro 3928
mp 1272 1347 3929
mp 869 1347 1347
intro 3931
intro 3932
mp 872 3876 3933
intro 3934
dne 3935
mp 892 3864 1347
intro 3937
mp 1089 1347 1347
intro 3939
intro 3940
mp 1092 3918 3941
intro 3942
dne 3943
mp 393 3944 1347
mp 1088 3938 3945
intro 3946
mp 840 3936 3947
intro 3948
mp 1273 3930 3949
intro 3950
intro 3951
intro 3952
gen 3953
gen 3954
gen 3955
mp 1281 1347 3956
= 5 5
imp 270 3958
= 759 17
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 642 3964
imp 3965 89
imp 276 3966
imp 3967 89
imp 3959 3968
imp 3969 89
= 5 17
imp 1219 3971
= 1230 117
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 1229 3977
imp 3978 89
imp 1225 3979
imp 3980 89
imp 3972 3981
imp 3982 89
imp 1219 333
= 1244 117
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 280 3989
imp 3990 89
imp 1225 3991
imp 3992 89
imp 3984 3993
imp 3994 89
imp 3995 109
imp 3983 3996
imp 698 313
= 722 132
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 512 4003
imp 4004 89
imp 704 4005
imp 4006 89
imp 3998 4007
imp 4008 89
imp 4009 109
imp 720 4010
all 4011
= 5 132
imp 270 4013
= 759 477
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 642 4019
imp 4020 89
imp 276 4021
imp 4022 89
imp 4014 4023
imp 4024 89
imp 270 2168
= 316 477
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 255 4031
imp 4032 89
imp 276 4033
imp 4034 89
imp 4026 4035
imp 4036 89
imp 4037 109
imp 4025 4038
all 4039
all 4040
spec 775 5 1347
spec 4041 17 4042
spec 4012 1 4043
spec 3997 5 4044
mp 1293 4045 1347
intro 1389
mp 3959 1347 4047
mp 642 1347 1347
+ 1405 5
= 4050 5
spec 3961 0 1347
+ 1398 17
= 4053 1
+ 0 5
spec 3 5 1347
= 4053 42
refl 4050
law 4058
subst 4057 1405 0 1420 4059
subst 4054 4055 5 4056 4060
mp 4051 4052 4061
intro 4062
mp 3963 4049 4063
intro 4064
intro 4065
mp 3967 4048 4066
intro 4067
mp 3970 4046 4068
intro 4069
intro 4070
gen 4071
gen 4072
gen 4073
mp 1298 1347 4074
imp 270 196
+ 153 1
= 4077 132
imp 4078 89
imp 280 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 276 4084
imp 4085 89
imp 4076 4086
imp 4087 89
imp 4088 89
all 4089
= 256 477
imp 4091 89
imp 255 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 303 4097
imp 4098 89
imp 299 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
spec 311 17 1347
spec 4104 5 4105
+ 477 450
= 449 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
spec 4112 1 1347
+ 5 70
+ 117 1405
= 4116 4117
spec 546 0 1347
= 432 1
+ 153 17
= 4121 1
+ 132 1398
= 1 4123
= 4123 1
+ 117 0
add0 117
law 4127
= 4123 133
refl 4117
law 4130
subst 4129 1405 0 1420 4131
subst 4125 4126 117 4128 4132
subst 4124 4117 117 4133 4131
imp 1219 271
= 152 477
imp 4136 89
imp 512 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 1225 4142
imp 4143 89
imp 4135 4144
imp 4145 89
imp 1219 2168
= 1244 477
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 280 4152
imp 4153 89
imp 1225 4154
imp 4155 89
imp 4147 4156
imp 4157 89
imp 4158 4078
imp 4146 4159
imp 698 271
* 477 17
+ 4162 1
= 4163 734
imp 4164 89
imp 1182 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 704 4170
imp 4171 89
imp 4161 4172
imp 4173 89
= 1 477
imp 698 4175
= 722 734
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 512 4181
imp 4182 89
imp 704 4183
imp 4184 89
imp 4176 4185
imp 4186 89
imp 4187 514
imp 4174 4188
all 4189
= 282 1195
imp 4191 89
imp 280 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 276 4197
imp 4198 89
imp 272 4199
imp 4200 89
= 1 734
imp 270 4202
= 316 1195
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 255 4208
imp 4209 89
imp 276 4210
imp 4211 89
imp 4203 4212
imp 4213 89
= 256 734
imp 4214 4215
imp 4201 4216
all 4217
all 4218
spec 542 117 1347
spec 4219 17 4220
spec 4190 1 4221
spec 4160 5 4222
mp 4088 4223 1347
mp 770 4224 1347
subst 4122 117 4117 4134 4225
+ 2250 5
= 1 4121
= 4121 42
* 1 117
= 315 4230
spec 66 17 1347
spec 4231 1 4232
refl 339
law 4234
subst 4229 70 2250 4233 4235
subst 4228 339 4227 4236 4235
+ 5 2250
spec 1893 2250 1894
= 432 25
refl 4116
law 4241
subst 4240 70 2250 4233 4242
subst 4120 4238 4227 4239 4243
subst 4120 4227 339 4237 4244
subst 4120 339 4117 4226 4245
mp 4118 4119 4246
intro 4247
mp 548 4115 4248
intro 4249
mp 4114 1347 4250
intro 4251
gen 4252
mp 4090 4106 4253
intro 4254
dne 4255
intro 4256
gen 4257
gen 4258
gen 4259
mp 555 1347 4260
imp 360 196
+ 849 1
= 4263 17
imp 4264 89
imp 370 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 366 4270
imp 4271 89
imp 4262 4272
imp 4273 89
imp 4274 89
all 4275
spec 311 1 1347
spec 310 359 4277
imp 360 333
= 372 117
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 370 4284
imp 4285 89
imp 366 4286
imp 4287 89
imp 4279 4288
imp 4289 89
imp 4290 89
all 4291
imp 824 89
all 4293
imp 4294 89
spec 354 5 1347
spec 4295 359 4296
= 17 850
spec 3889 5 1347
= 1 1053
imp 360 271
+ 1052 1
= 4302 117
imp 4303 89
imp 370 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 366 4309
imp 4310 89
imp 4301 4311
imp 4312 89
imp 360 270
+ 2884 1
= 4315 132
imp 4316 89
imp 370 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 366 4322
imp 4323 89
imp 4314 4324
imp 4325 89
imp 360 313
= 372 132
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 370 4332
imp 4333 89
imp 366 4334
imp 4335 89
imp 4327 4336
imp 4337 89
imp 4338 4303
imp 4326 4339
= 4302 477
imp 4341 89
imp 370 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 366 4347
imp 4348 89
imp 4301 4349
imp 4350 89
imp 360 2168
= 372 477
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 370 4357
imp 4358 89
imp 366 4359
imp 4360 89
imp 4352 4361
imp 4362 89
= 4263 132
imp 4363 4364
imp 4351 4365
all 4366
= 282 734
imp 4368 89
imp 280 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 276 4374
imp 4375 89
imp 272 4376
imp 4377 89
imp 270 4175
= 316 734
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 255 4384
imp 4385 89
imp 276 4386
imp 4387 89
imp 4379 4388
imp 4389 89
imp 4390 4091
imp 4378 4391
all 4392
all 4393
spec 542 17 1347
spec 4394 359 4395
spec 4367 5 4396
spec 4340 1 4397
mp 4313 4398 1347
mp 4290 4399 1347
= 1053 4302
imp 4338 384
imp 1075 89
all 4402
imp 4403 4404
imp 4404 4403
imp 4406 89
imp 4405 4407
spec 847 17 1347
mp 4405 1347 1347
intro 4410
intro 4411
mp 4408 4409 4412
intro 4413
dne 4414
mp 4403 4415 1347
spec 4402 1 4416
mp 4290 4417 1347
refl 1
law 4419
subst 361 1 51 4418 4420
subst 4401 51 1 4421 2257
subst 2209 4263 17 4400 4422
subst 4300 850 17 4423 2257
mp 4298 4299 4424
intro 4425
mp 3891 1347 4426
intro 4427
gen 4428
mp 4292 4297 4429
intro 4430
dne 4431
mp 1088 1347 4432
intro 4433
gen 4434
mp 4276 4278 4435
intro 4436
dne 4437
intro 4438
mp 869 1347 4439
spec 862 1 1347
subst 840 864 5 1477 4441
mp 1622 1347 4442
intro 4443
gen 4444
mp 867 1347 4445
intro 4446
dne 4447
intro 4448
mp 870 4440 4449
intro 4450
gen 4451
mp 874 1347 4452
mp 840 3936 1347
mp 868 1347 4454
intro 4455
dne 4456
intro 4457
mp 987 1347 4458
mp 393 3883 1347
intro 4460
intro 4461
mp 988 4459 4462
intro 4463
gen 4464
mp 992 1347 4465
+ 0 371
= 3806 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
+ 117 69
+ 0 70
= 4475 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 350 196
all 4484
imp 225 4485
imp 4483 4486
spec 830 1 1347
spec 829 0 4488
spec 4487 359 4489
imp 397 4474
spec 600 359 1347
spec 4491 1 4492
spec 402 1 1347
mp 398 1347 1347
intro 4495
intro 4496
mp 401 4494 4497
intro 4498
dne 4499
mp 393 4500 1347
mp 397 4493 4501
mp 4474 4490 4502
= 1506 359
spec 364 51 1347
refl 359
law 4506
subst 3454 359 1506 1553 4507
mp 4504 4505 4508
intro 4509
mp 366 4503 4510
intro 4511
mp 834 1347 4512
mp 399 1347 1347
intro 4514
intro 4515
mp 401 4494 4516
intro 4517
dne 4518
imp 4474 397
spec 446 359 1347
spec 4520 1 4521
imp 383 89
all 4523
spec 354 1 1347
spec 353 359 4525
= 880 4467
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
+ 132 849
= 4534 881
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4290 196
spec 4542 1 1347
mp 383 4543 1347
= 3806 2714
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 888 4551
all 4552
spec 470 359 1347
spec 4553 1 4554
spec 4552 5 4555
+ 132 371
= 3806 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4290 4564
+ 477 315
= 432 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 824 4573
all 4574
spec 554 5 1347
spec 4575 359 4576
spec 4565 1 4577
mp 383 4578 1347
mp 4551 4556 4579
subst 4541 1 0 4544 4580
mp 4533 1347 4581
intro 4582
gen 4583
mp 4524 4526 4584
intro 4585
dne 4586
mp 4474 4522 4587
mp 397 4519 4588
intro 4589
mp 835 4513 4590
intro 4591
gen 4592
mp 839 1347 4593
spec 847 1 1347
mp 843 1347 1347
intro 4596
intro 4597
mp 846 4595 4598
intro 4599
dne 4600
mp 840 4601 3883
intro 4602
mp 1299 1347 4603
mp 844 1347 1347
intro 4605
intro 4606
mp 846 4595 4607
intro 4608
dne 4609
mp 842 4610 1347
mp 840 3936 4611
intro 4612
mp 1300 4604 4613
intro 4614
gen 4615
mp 1304 4594 4616
intro 4617
mp 1307 4466 4618
intro 4619
mp 1310 4453 4620
intro 4621
mp 1313 4261 4622
intro 4623
mp 1316 4075 4624
intro 4625
mp 1319 3957 4626
intro 4627
mp 1322 3875 4628
intro 4629
mp 1325 3786 4630
intro 4631
mp 1328 3563 4632
intro 4633
mp 1331 2966 4634
intro 4635
mp 1334 2846 4636
intro 4637
mp 1337 2704 4638
intro 4639
mp 1340 2317 4640
intro 4641
mp 1343 1621 4642
intro 4643
mp 1346 1455 4644
intro 4645
intro 4646
mp 1098 4647 3874
intro 4648
mp 1071 4649 1620
intro 4650
mp 1051 4651 1454
intro 4652
* 477 117
+ 4654 735
+ 503 737
= 4655 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
* 734 132
+ 4664 1196
* 477 132
+ 4666 1200
= 4665 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
* 734 281
+ 4654 4675
= 4676 4656
imp 4677 89
all 4678
imp 4679 89
spec 4672 69 1347
* 477 69
+ 151 4682
* 477 70
+ 281 4684
= 4683 4685
spec 4678 70 1347
= 4676 1
* 580 17
+ 477 3407
* 4690 117
= 4691 1
* 581 17
* 3701 117
= 4694 1
* 17 477
* 1 4696
* 17 117
+ 4697 4698
* 734 153
+ 503 4700
= 1 4701
= 4701 1
+ 4698 4697
+ 1156 1
+ 1 1156
= 4705 4706
spec 15 4698 1347
spec 4707 4697 4708
+ 4698 4684
+ 1156 4700
= 4711 4705
= 4700 1
* 477 2250
* 5 117
* 734 4715
= 4716 1
* 1 4162
* 734 117
* 5 4719
= 4720 59
* 1 734
= 737 4722
spec 66 477 1347
spec 4723 17 4724
refl 4718
law 4726
subst 4721 4162 4696 4725 4727
* 1 477
* 4729 17
* 5 734
* 4731 1
* 5 737
= 4732 4733
spec 86 1 1347
spec 85 477 4735
spec 4734 17 4736
* 571 17
* 735 117
= 4739 4230
spec 4723 1 4724
refl 4738
law 4742
subst 4740 571 4729 4741 4743
= 1 4739
* 735 1
* 734 59
= 4746 4747
* 1196 1
* 1195 59
= 4749 4750
all 4751
spec 86 477 1347
spec 4752 1 4753
spec 4748 17 4754
subst 4745 4738 4714 4755 4743
subst 4717 4738 4730 4744 4756
subst 4717 4730 4718 4737 4757
subst 4717 4718 4697 4728 4758
= 4700 737
refl 4684
law 4761
subst 4760 70 2250 4233 4762
subst 4713 4714 4697 4759 4763
refl 4710
law 4765
subst 4712 4684 4697 4764 4766
+ 1 4700
= 4701 4768
* 1 132
= 450 4770
spec 66 117 1347
spec 4771 17 4772
refl 4685
law 4774
subst 4769 281 4698 4773 4775
subst 4703 4710 4704 4767 4776
subst 4703 4704 4699 4709 4777
subst 4702 4685 4699 4778 4775
+ 4729 117
* 4780 17
+ 4731 132
* 4782 117
= 4783 1
+ 4730 281
* 4731 117
+ 4786 503
= 4787 1
+ 4697 281
* 117 734
* 5 4790
+ 4791 503
+ 4791 1
= 4792 4793
refl 4789
law 4795
subst 4794 281 4698 4773 4796
+ 1 503
= 4787 4798
= 4786 1
subst 4800 4718 4697 4728 4737
refl 4785
law 4802
subst 4799 4730 4697 4801 4803
subst 4788 4789 4699 4797 4804
* 4782 1
+ 4732 450
= 4806 4807
* 17 1195
+ 4809 5
* 4810 1
* 4809 1
+ 4812 59
= 4811 4813
all 4814
spec 80 4729 1347
spec 4815 117 4816
spec 4808 17 4817
subst 4784 4785 4699 4805 4818
= 4694 4230
= 3701 1
+ 117 4729
= 133 2161
spec 15 117 1347
spec 4823 4729 4824
= 3701 133
refl 581
law 4827
subst 4826 571 4729 4741 4828
subst 4821 4822 4780 4825 4829
refl 4693
law 4831
subst 4820 581 4780 4830 4832
subst 4695 4781 4699 4819 4833
subst 4695 4699 4685 4779 4834
= 4691 4230
refl 4689
law 4837
subst 4836 580 581 1347 4838
subst 4692 4693 4685 4835 4839
* 5 4696
* 17 132
+ 4841 4842
= 1 4691
* 5 477
+ 4845 132
* 4846 17
* 17 734
+ 4848 477
* 4849 117
= 4850 1
* 4845 17
+ 4852 151
* 4848 117
+ 4854 4654
= 4855 1
+ 4841 151
* 17 4790
+ 4858 4654
+ 4858 1
= 4859 4860
= 571 4729
spec 66 132 1347
spec 4862 17 4863
refl 4857
law 4865
subst 4861 151 4842 4864 4866
+ 1 4654
= 4855 4868
= 4854 1
* 5 4162
* 17 4719
= 4872 70
refl 4871
law 4874
subst 4873 4162 4696 4725 4875
* 4848 1
* 17 737
= 4877 4878
* 153 1
* 117 59
= 4880 4881
all 4882
spec 86 5 1347
spec 4883 477 4884
spec 4879 17 4885
subst 4870 4871 4841 4876 4886
refl 4853
law 4888
subst 4869 4852 4841 4887 4889
subst 4856 4857 4843 4867 4890
* 4849 1
+ 4877 571
= 4892 4893
* 117 1195
+ 4895 5
* 4896 1
* 4895 1
+ 4898 59
= 4897 4899
all 4900
spec 80 4845 1347
spec 4901 132 4902
spec 4894 17 4903
subst 4851 4853 4843 4891 4904
= 4690 1
+ 132 4845
+ 1 477
= 2046 4908
spec 15 132 1347
spec 4909 4845 4910
= 4690 2046
spec 4723 5 4724
refl 580
law 4914
subst 4912 568 4845 4913 4915
subst 4906 4907 4846 4911 4916
subst 4836 580 4846 4917 4838
subst 4692 4847 4843 4905 4918
subst 4844 4689 4843 4919 4838
+ 4842 4841
* 117 477
+ 4922 1
+ 1 4922
= 4923 4924
spec 15 4842 1347
spec 4925 4841 4926
+ 4842 4682
+ 4922 4675
= 4929 4923
= 4675 1
* 5 17
* 477 4932
* 734 4698
= 4934 1
* 568 17
* 3407 117
= 4937 4230
refl 4936
law 4939
subst 4938 568 4845 4913 4940
= 1 4937
* 3407 1
* 734 70
= 4943 4944
spec 4752 5 4753
spec 4945 17 4946
subst 4942 4936 4933 4947 4940
subst 4935 4936 4852 4941 4948
subst 4935 4852 4871 4886 4949
subst 4935 4871 4841 4876 4950
= 4675 737
spec 4231 5 4232
refl 4682
law 4954
subst 4952 69 4932 4953 4955
subst 4931 4933 4841 4951 4956
refl 4928
law 4958
subst 4930 4682 4841 4957 4959
+ 1 4675
= 4676 4961
refl 4683
law 4963
subst 4962 151 4842 4864 4964
subst 4688 4928 4921 4960 4965
subst 4688 4921 4843 4927 4966
subst 4688 4843 4689 4920 4967
subst 4688 4689 4685 4840 4968
mp 4686 4687 4969
intro 4970
mp 4680 4681 4971
intro 4972
mp 4674 1347 4973
intro 4974
gen 4975
mp 584 1347 4976
intro 4977
dne 4978
mp 4663 1347 4979
intro 4980
gen 4981
mp 587 1347 4982
intro 4983
dne 4984
intro 4985
gen 4986
gen 4987
gen 4988
gen 4989
mp 1032 4653 4990
intro 4991
+ 3564 735
= 4993 1004
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
+ 3564 737
= 1003 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
+ 734 132
+ 5009 1196
+ 3581 1200
= 5010 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
+ 3581 1196
= 5019 3608
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
= 5010 3608
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5026 5033
imp 5018 5034
+ 1195 477
+ 5036 2984
= 5037 3626
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
= 5037 2996
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 3010 5051
imp 5044 5052
all 5053
all 3045
spec 669 132 1347
spec 5055 140 5056
spec 5054 18 5057
spec 5035 25 5058
+ 734 1196
+ 477 1200
= 5060 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
+ 2083 1196
+ 2066 1200
= 5069 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5068 5077
+ 1195 2984
= 5079 3626
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
+ 1195 17
+ 5087 2984
+ 602 2986
= 5088 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5086 5096
all 5097
+ 138 3016
+ 602 3018
= 5099 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 3026 5107
all 5108
all 5109
spec 922 132 1347
spec 5110 117 5111
spec 5098 17 5112
spec 5078 5 5113
mp 745 5114 1347
mp 5008 5059 5115
+ 567 1196
= 5117 3729
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 3607 5124
= 3171 3626
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
+ 3727 2984
= 5133 3740
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5132 5140
all 5141
+ 567 3016
+ 570 3018
= 5143 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 3026 5151
all 5152
all 5153
spec 597 132 1347
spec 5154 5 5155
spec 5142 1 5156
spec 5125 17 5157
mp 1001 5158 1347
mp 5000 5116 5159
intro 5160
intro 5161
gen 5162
gen 5163
gen 5164
gen 5165
gen 5166
mp 1018 4992 5167
intro 5168
mp 992 5169 4465
intro 5170
+ 475 17
+ 5172 1
= 5173 140
imp 5174 89
all 5175
imp 5176 89
= 975 5172
imp 5178 89
all 5179
imp 5180 89
s 1002
+ 5182 1
+ 478 117
= 5183 5184
imp 5185 89
all 5186
imp 5187 89
+ 5184 1
= 5189 5
imp 5190 89
all 5191
imp 5192 89
= 5183 5
imp 5194 89
all 5195
imp 5196 89
imp 5193 5197
imp 5188 5198
s 5009
+ 5200 1
= 5201 17
imp 5202 89
all 5203
imp 5204 89
= 5201 5
imp 5206 89
all 5207
imp 5208 89
imp 113 5209
imp 5205 5210
all 5211
+ 233 5
s 140
spec 130 5214 1347
spec 5212 5213 5215
spec 5199 25 5216
= 5214 5213
= 974 1
imp 5219 5197
spec 115 5214 1347
spec 5220 5213 5221
= 1 5172
s 133
= 476 5224
spec 11 117 1347
spec 5225 5 5226
refl 5213
law 5228
subst 5223 5213 5214 5227 5229
mp 5218 5222 5230
mp 5181 5217 5231
= 2061 132
imp 5233 89
all 5234
imp 5235 89
+ 132 5
= 5189 5237
imp 5238 89
all 5239
imp 5240 89
imp 126 5241
imp 5236 5242
= 2078 477
imp 5244 89
all 5245
imp 5246 89
+ 2077 17
+ 5248 1
= 5249 2054
imp 5250 89
all 5251
imp 5252 89
imp 113 5253
imp 5247 5254
all 5255
s 1195
+ 5257 1
= 5258 117
imp 5259 89
all 5260
imp 5261 89
+ 5257 17
+ 5263 1
= 5264 140
imp 5265 89
all 5266
imp 5267 89
imp 113 5268
imp 5262 5269
all 5270
all 5271
spec 149 233 1347
spec 5272 17 5273
spec 5256 5 5274
spec 5243 1 5275
mp 973 5276 1347
mp 113 5277 1347
mp 5177 5232 5278
intro 5279
intro 5280
gen 5281
gen 5282
gen 5283
gen 5284
mp 985 5171 5285
intro 5286
= 25 117
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 126 89
imp 5293 255
spec 473 5 1347
spec 5294 17 5295
= 957 153
imp 5297 89
all 5298
imp 5299 89
spec 186 70 1347
= 256 153
imp 5302 89
all 5303
imp 5304 89
s 151
+ 5306 1
= 5307 281
imp 5308 89
all 5309
imp 5310 89
= 282 5
imp 5312 89
all 5313
imp 5314 89
= 5307 5
imp 5316 89
all 5317
imp 5318 89
imp 5315 5319
imp 5311 5320
s 4654
+ 5322 1
= 5323 17
imp 5324 89
all 5325
imp 5326 89
= 5323 5
imp 5328 89
all 5329
imp 5330 89
imp 113 5331
imp 5327 5332
all 5333
s 70
spec 130 5335 1347
spec 5334 59 5336
spec 5321 70 5337
mp 961 5338 1347
= 118 132
imp 5340 89
all 5341
imp 5342 89
= 282 448
imp 5344 89
all 5345
imp 5346 89
imp 113 5347
imp 5343 5348
= 133 477
imp 5350 89
all 5351
imp 5352 89
= 152 568
imp 5354 89
all 5355
imp 5356 89
imp 113 5357
imp 5353 5358
all 5359
= 2046 117
imp 5361 89
all 5362
imp 5363 89
= 4163 153
imp 5365 89
all 5366
imp 5367 89
imp 113 5368
imp 5364 5369
all 5370
all 5371
spec 162 5 1347
spec 5372 17 5373
spec 5360 1 5374
spec 5349 1 5375
mp 5291 5376 1347
spec 97 1 1347
mp 97 5377 5378
mp 5305 5339 5379
mp 5300 5301 5380
intro 5381
mp 5292 5296 5382
intro 5383
gen 5384
gen 5385
gen 5386
mp 969 5287 5387
intro 5388
+ 117 737
= 3701 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
+ 132 1200
= 3389 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
+ 477 2986
= 3398 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
* 1195 281
+ 477 5414
= 5415 5398
imp 5416 89
all 5417
imp 5418 89
spec 5411 69 1347
* 734 69
+ 132 5421
+ 117 4944
= 5422 5423
spec 5417 70 1347
= 5415 1
* 3407 5
+ 132 5427
* 1195 117
* 5429 17
+ 477 5430
= 5431 1
+ 117 4943
* 5429 5
+ 132 5434
= 5435 1
* 1 4848
+ 5437 117
* 1195 153
+ 132 5439
= 1 5440
= 5440 1
+ 117 5437
spec 4823 5437 4824
= 5440 133
= 5439 1
* 734 2250
* 1195 4715
= 5448 1
* 1 3407
* 5 5429
= 5451 59
* 1 1195
= 1200 5453
spec 66 734 1347
spec 5454 17 5455
refl 5450
law 5457
subst 5452 3407 4848 5456 5458
* 4722 17
* 5 1195
* 5461 1
* 5 1200
= 5462 5463
spec 85 734 4735
spec 5464 17 5465
* 737 17
* 1196 117
= 5468 4230
spec 5454 1 5455
refl 5467
law 5471
subst 5469 737 4722 5470 5472
= 1 5468
* 2984 1
* 2983 59
= 5475 5476
all 5477
spec 86 734 1347
spec 5478 1 5479
spec 4751 17 5480
subst 5474 5467 5447 5481 5472
subst 5449 5467 5460 5473 5482
subst 5449 5460 5450 5466 5483
subst 5449 5450 5437 5459 5484
= 5439 1200
refl 4944
law 5487
subst 5486 70 2250 4233 5488
subst 5446 5447 5437 5485 5489
refl 5423
law 5491
subst 5445 4944 5437 5490 5492
subst 5442 5443 5438 5444 5493
subst 5441 5423 5438 5494 5492
= 5435 133
= 5434 1
* 4895 5
= 5498 1
* 17 4722
* 117 5461
= 5501 1
* 2250 734
* 4715 1
* 5 315
= 5504 5505
spec 85 17 4735
spec 5506 734 5507
* 70 734
* 153 1195
= 5510 5453
refl 5509
law 5512
subst 5511 70 2250 4233 5513
= 1 5510
* 448 1
* 132 59
= 5516 5517
all 5518
spec 86 17 1347
spec 5519 1 5520
spec 4882 734 5521
subst 5515 5509 5500 5522 5513
subst 5502 5509 5503 5514 5523
subst 5502 5503 5437 5508 5524
* 117 1196
= 5526 315
refl 4878
law 5528
subst 5527 737 4722 5470 5529
* 117 1200
= 4898 5531
spec 5519 734 5520
spec 5532 1 5533
subst 5499 4878 5500 5530 5534
subst 5499 5500 5437 5525 5535
= 5434 64
refl 4943
law 5538
subst 5537 3407 4848 5456 5539
subst 5497 4877 5437 5536 5540
refl 5433
law 5542
subst 5496 4943 5437 5541 5543
subst 5436 5443 5438 5444 5544
subst 5436 5438 5423 5495 5545
+ 132 64
= 3701 5547
= 1 5429
refl 3407
law 5550
subst 5549 3407 477 1347 5551
subst 5548 477 3407 5552 4828
subst 4821 5433 5423 5546 5553
subst 4906 581 5423 5554 1347
+ 477 2250
= 5431 5556
refl 5428
law 5558
subst 5557 3407 477 1347 5559
subst 5432 580 5423 5555 5560
* 5 4848
+ 5562 132
= 1 5431
+ 132 5562
spec 4909 5562 4910
= 5431 2046
= 5430 1
* 4848 5
* 4895 17
= 5570 1
* 17 4731
* 117 4809
= 5573 1
* 4932 734
* 4698 1
* 17 315
= 5576 5577
spec 4883 17 4884
spec 5578 734 5579
* 69 734
* 281 1195
= 5582 5453
refl 5581
law 5584
subst 5583 69 4932 4953 5585
= 1 5582
* 281 1
* 117 70
= 5588 5589
spec 5519 5 5520
spec 5590 734 5591
subst 5587 5581 5572 5592 5585
subst 5574 5581 5575 5586 5593
subst 5574 5575 5562 5580 5594
* 17 735
* 117 3426
= 5597 315
spec 5454 5 5455
refl 5596
law 5600
subst 5598 735 4731 5599 5601
spec 5532 5 5533
subst 5571 5596 5572 5602 5603
subst 5571 5572 5562 5595 5604
= 5430 2250
refl 5427
law 5607
subst 5606 3407 4848 5456 5608
subst 5568 5569 5562 5605 5609
subst 5567 5427 5562 5610 5559
subst 5432 5565 5563 5566 5611
subst 5564 5428 5563 5612 5559
= 5415 2046
= 5414 1
* 734 4932
* 1195 4698
= 5617 1
* 5 3407
* 17 5429
= 5620 70
refl 5619
law 5622
subst 5621 3407 4848 5456 5623
* 4731 17
* 17 1200
= 4812 5626
spec 4883 734 4884
spec 5627 17 5628
* 735 17
* 3426 117
= 5631 4230
refl 5630
law 5633
subst 5632 735 4731 5599 5634
= 1 5631
* 3426 1
* 1195 70
= 5637 5638
spec 5478 5 5479
spec 5639 17 5640
subst 5636 5630 5616 5641 5634
subst 5618 5630 5625 5635 5642
subst 5618 5625 5619 5629 5643
subst 5618 5619 5562 5624 5644
= 5414 1200
refl 5421
law 5647
subst 5646 69 4932 4953 5648
subst 5615 5616 5562 5645 5649
refl 5422
law 5651
subst 5614 5421 5562 5650 5652
subst 5426 5565 5563 5566 5653
subst 5426 5563 5428 5613 5654
subst 5426 5428 5423 5561 5655
mp 5424 5425 5656
intro 5657
mp 5419 5420 5658
intro 5659
mp 5413 1347 5660
intro 5661
gen 5662
mp 584 1347 5663
intro 5664
dne 5665
mp 5405 1347 5666
intro 5667
gen 5668
mp 587 1347 5669
intro 5670
dne 5671
mp 5397 1347 5672
intro 5673
gen 5674
mp 948 1347 5675
intro 5676
dne 5677
intro 5678
intro 5679
gen 5680
gen 5681
gen 5682
gen 5683
mp 955 5389 5684
intro 5685
imp 393 878
imp 878 393
imp 5688 89
imp 5687 5689
imp 5690 89
imp 939 5691
imp 5691 939
imp 5693 89
imp 5692 5694
spec 933 1 1347
spec 932 51 5696
mp 5692 1347 1347
intro 5698
intro 5699
mp 5695 5697 5700
intro 5701
dne 5702
mp 939 5703 1347
mp 5687 1347 1347
intro 5705
intro 5706
mp 5690 5704 5707
intro 5708
dne 5709
mp 393 5710 1347
mp 878 1347 5711
intro 5712
intro 5713
mp 940 1347 5714
mp 5693 1347 1347
intro 5716
intro 5717
mp 5695 5697 5718
intro 5719
dne 5720
mp 393 1347 1347
intro 5722
dne 5723
intro 5724
mp 5687 1347 5725
mp 878 1347 1347
intro 5727
dne 5728
intro 5729
mp 5688 5726 5730
intro 5731
mp 5691 5721 5732
intro 5733
mp 941 5715 5734
intro 5735
gen 5736
mp 945 5686 5737
intro 5738
imp 1075 393
imp 393 1075
imp 5741 89
imp 5740 5742
imp 5743 89
imp 4541 5744
imp 5744 4541
imp 5746 89
imp 5745 5747
imp 5748 89
spec 903 5 1347
spec 5749 1 5750
mp 898 1347 1347
intro 5752
intro 5753
mp 901 5751 5754
intro 5755
dne 5756
+ 602 849
+ 1033 371
= 5758 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
+ 138 849
+ 602 371
= 5767 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
= 4534 2714
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5775 5782
+ 2066 849
= 5784 5768
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
+ 477 849
= 5792 2714
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5791 5799
all 5800
all 5783
all 5802
spec 917 359 1347
spec 5803 5 5804
spec 5801 1 5805
spec 5783 1 5806
+ 0 849
= 5808 5759
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
= 5758 4467
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
+ 3564 849
= 5823 4467
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
= 5808 881
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
= 5823 881
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5837 5844
imp 5830 5845
+ 3581 849
= 5847 2714
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
= 5847 881
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 888 5861
imp 5854 5862
all 5863
imp 888 4541
imp 5782 5865
all 5866
all 5867
spec 669 359 1347
spec 5868 8 5869
spec 5864 0 5870
spec 5846 389 5871
= 371 18
imp 5873 89
all 5874
imp 5875 89
spec 4491 8 4492
imp 927 5876
imp 5876 927
imp 5879 89
imp 5878 5880
spec 402 8 1347
mp 5878 1347 1347
intro 5883
intro 5884
mp 5881 5882 5885
intro 5886
dne 5887
mp 927 5888 1347
mp 5876 5877 5889
mp 5822 5872 5890
= 2713 4467
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
+ 1985 371
= 3806 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 2734 5906
spec 4553 389 4554
spec 5907 0 5908
= 371 1397
imp 5910 89
all 5911
imp 5912 89
spec 4491 389 4492
imp 2708 5913
imp 5913 2708
imp 5916 89
imp 5915 5917
spec 402 389 1347
mp 5915 1347 1347
intro 5920
intro 5921
mp 5918 5919 5922
intro 5923
dne 5924
mp 2708 5925 2816
mp 5913 5914 5926
mp 5898 5909 5927
mp 5815 5891 5928
mp 5766 5807 5929
mp 888 5757 5930
intro 5931
mp 928 1347 5932
mp 5879 1347 1347
intro 5934
intro 5935
mp 5881 5882 5936
intro 5937
dne 5938
spec 4520 8 4521
= 5823 5899
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 2734 5844
imp 5947 5948
spec 5864 389 5870
spec 5949 0 5950
imp 5782 5775
imp 5799 5791
all 5953
all 5952
all 5955
spec 922 359 1347
spec 5956 5 5957
spec 5954 1 5958
spec 5952 1 5959
mp 899 1347 1347
intro 5961
intro 5962
mp 901 5751 5963
intro 5964
dne 5965
mp 897 5966 1347
mp 888 5960 5967
mp 5766 5951 5968
mp 5898 5969 5927
mp 5822 5940 5970
mp 5876 5939 5971
intro 5972
mp 929 5933 5973
intro 5974
gen 5975
gen 5976
mp 934 5739 5977
intro 5978
+ 1002 3407
= 5980 5001
imp 5981 89
all 5982
imp 5983 89
spec 5016 5 1347
spec 5982 1 1347
= 5980 1
+ 580 17
+ 4690 117
= 5989 1
+ 581 17
+ 3701 117
= 5992 1
+ 4729 570
= 1 4993
= 4993 1
+ 570 4729
+ 1696 4731
= 5998 1
+ 17 4780
+ 4731 1
+ 117 6001
+ 4731 118
= 6002 6003
+ 132 8
+ 5 133
= 6005 6006
all 6007
spec 34 17 1347
spec 6008 4729 6009
spec 6004 117 6010
+ 17 4822
+ 132 4731
+ 117 6013
= 6014 118
refl 6012
law 6016
subst 6015 4822 4780 4825 6017
+ 1696 1
+ 117 133
= 6019 6020
+ 5237 1
= 6022 6005
all 6023
spec 23 17 1347
spec 6024 117 6025
spec 6021 4729 6026
subst 5999 6012 6000 6018 6027
subst 5999 6000 5994 6011 6028
+ 1696 735
= 6030 6019
refl 572
law 6032
subst 6031 571 4729 4741 6033
+ 1 735
= 4993 6035
spec 4823 17 4824
refl 906
law 6038
subst 6036 602 570 6037 6039
subst 5996 572 5997 6034 6040
subst 5996 5997 5994 6029 6041
subst 5995 906 5994 6042 6039
+ 4780 17
+ 4782 117
= 6045 1
+ 4729 602
+ 4731 3564
= 6048 6001
refl 6047
law 6050
subst 6049 602 570 6037 6051
+ 4782 1
+ 4731 133
= 6053 6054
+ 4810 1
+ 4809 8
= 6056 6057
all 6058
spec 23 4729 1347
spec 6059 117 6060
spec 6055 17 6061
subst 6046 6047 5994 6052 6062
+ 1 117
= 5992 6064
refl 5991
law 6066
subst 6065 581 4780 4830 6067
subst 5993 6044 5994 6063 6068
subst 5993 5994 906 6043 6069
= 5989 6064
refl 5988
law 6072
subst 6071 580 581 1347 6073
subst 5990 5991 906 6070 6074
+ 4845 567
= 1 5989
+ 4846 17
+ 4849 117
= 6079 1
+ 4845 138
+ 4848 1002
+ 4848 1
= 6082 6083
spec 4909 17 4910
refl 6081
law 6086
subst 6084 138 567 6085 6087
+ 4849 1
+ 4848 2046
= 6089 6090
+ 4896 1
+ 4895 8
= 6092 6093
all 6094
spec 23 4845 1347
spec 6095 132 6096
spec 6091 17 6097
subst 6080 6081 6076 6088 6098
subst 6071 580 4846 4917 6073
subst 5990 6078 6076 6099 6100
subst 6077 5988 6076 6101 6073
+ 567 4845
+ 117 477
+ 6104 4848
= 6105 1
+ 17 4846
+ 117 6083
+ 4848 118
= 6108 6109
spec 6008 4845 6009
spec 6110 132 6111
+ 17 4907
+ 477 4848
+ 117 6114
= 6115 118
refl 6113
law 6117
subst 6116 4907 4846 4911 6118
+ 6104 1
+ 117 2046
= 6120 6121
spec 6024 132 6025
spec 6122 4845 6123
subst 6106 6113 6107 6119 6124
subst 6106 6107 6076 6112 6125
+ 6104 3407
= 6127 6120
refl 569
law 6129
subst 6128 568 4845 4913 6130
+ 1 3407
= 5980 6132
refl 905
law 6134
subst 6133 138 567 6085 6135
subst 5987 569 6103 6131 6136
subst 5987 6103 6076 6126 6137
subst 5987 6076 5988 6102 6138
subst 5987 5988 906 6075 6139
mp 907 5986 6140
intro 6141
mp 5984 5985 6142
intro 6143
mp 5018 1347 6144
intro 6145
gen 6146
mp 584 1347 6147
intro 6148
dne 6149
mp 5008 1347 6150
intro 6151
gen 6152
mp 587 1347 6153
intro 6154
dne 6155
intro 6156
gen 6157
gen 6158
gen 6159
gen 6160
mp 923 5979 6161
intro 6162
= 4690 738
imp 6164 89
all 6165
imp 6166 89
spec 5066 5 1347
spec 6165 1 1347
+ 17 580
+ 17 581
= 6170 6171
+ 1 4690
+ 1 3701
= 6173 6174
= 4690 3701
imp 6175 6176
+ 734 5429
+ 1 6178
= 6179 13
= 6178 5
imp 6180 6181
all 6182
spec 46 580 1347
spec 6183 581 6184
spec 6177 17 6185
+ 117 4690
= 6187 1
+ 117 3701
= 1 6189
= 6189 1
= 6189 118
refl 6171
law 6193
subst 6192 581 4780 4830 6194
subst 6191 6000 5994 6011 6195
subst 6190 6171 5994 6196 6194
subst 5996 5994 6171 6197 6042
subst 5987 906 6171 6198 1347
= 1 5980
subst 6200 905 6076 6138 6135
= 6187 118
refl 6170
law 6203
subst 6202 580 4846 4917 6204
subst 6188 6107 6076 6112 6205
subst 6188 6076 905 6201 6206
subst 6188 905 6171 6199 6207
mp 6172 6186 6208
mp 582 6169 6209
intro 6210
mp 6167 6168 6211
intro 6212
mp 5068 1347 6213
intro 6214
gen 6215
mp 909 1347 6216
intro 6217
dne 6218
mp 745 1347 6219
intro 6220
gen 6221
mp 912 1347 6222
intro 6223
dne 6224
intro 6225
gen 6226
gen 6227
gen 6228
gen 6229
mp 918 6163 6230
intro 6231
= 880 4557
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 4541 888
imp 6239 6240
spec 5868 1 5869
spec 5867 5 6242
spec 6241 0 6243
imp 4541 4564
spec 4553 5 4554
spec 6245 1 6246
mp 888 6247 1347
mp 4551 6244 6248
= 371 17
imp 6250 89
all 6251
imp 6252 89
spec 4491 5 4492
imp 892 6253
imp 6253 892
imp 6256 89
imp 6255 6257
spec 402 5 1347
mp 6255 1347 1347
intro 6260
intro 6261
mp 6258 6259 6262
intro 6263
dne 6264
mp 892 6265 1347
mp 6253 6254 6266
mp 4533 6249 6267
mp 4474 4522 6268
mp 397 4519 6269
intro 6270
mp 893 1347 6271
mp 6256 1347 1347
intro 6273
intro 6274
mp 6258 6259 6275
intro 6276
dne 6277
spec 4520 5 4521
= 5792 881
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 888 6286
imp 5799 6287
all 6288
spec 5868 5 5869
spec 6289 1 6290
spec 5866 0 6291
mp 4551 4556 6248
mp 888 6292 6293
mp 4474 6294 4502
mp 4533 6279 6295
mp 6253 6278 6296
intro 6297
mp 894 6272 6298
intro 6299
intro 6300
mp 898 1347 6301
+ 51 849
= 6303 881
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
+ 51 371
= 880 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
= 4534 6311
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6310 4541
imp 6325 6326
spec 6289 51 6290
spec 6327 1 6328
spec 4552 17 4555
+ 477 371
= 3806 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 4338 6338
imp 271 2168
= 339 477
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 338 6345
imp 6346 89
imp 303 6347
imp 6348 89
imp 6340 6349
imp 6350 89
+ 734 315
= 432 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6351 6359
all 6360
spec 554 17 1347
spec 6361 359 6362
spec 6339 1 6363
mp 4290 6364 1347
mp 4564 6330 6365
subst 6286 1 51 4418 6366
mp 6325 1347 6367
intro 6368
gen 6369
mp 4292 4297 6370
intro 6371
dne 6372
mp 6318 6329 6373
= 3806 6311
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
spec 4552 51 4555
imp 4290 384
all 6383
imp 1622 6384
imp 6384 1622
imp 6386 89
imp 6385 6387
spec 847 5 1347
mp 6385 1347 1347
intro 6390
intro 6391
mp 6388 6389 6392
intro 6393
dne 6394
imp 1075 892
imp 892 1075
imp 6397 89
imp 6396 6398
mp 6397 1347 1347
intro 6400
intro 6401
mp 6399 1347 6402
intro 6403
dne 6404
mp 892 6405 1347
mp 1075 1347 6406
intro 6407
mp 1622 6395 6408
spec 6383 1 6409
mp 383 6410 1347
subst 4541 1 51 6411 4580
mp 6318 1347 6412
intro 6413
gen 6414
mp 4524 4526 6415
intro 6416
dne 6417
mp 6381 6382 6418
mp 6310 6374 6419
mp 888 1347 6420
intro 6421
= 4534 4467
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 5837 4541
imp 6429 6430
spec 6289 0 6290
spec 6431 1 6432
mp 4533 6433 6267
spec 4552 0 4555
mp 893 1347 1347
intro 6436
intro 6437
mp 896 1347 6438
intro 6439
dne 6440
mp 892 6441 1347
mp 393 4500 6442
mp 397 4493 6443
mp 4474 6435 6444
mp 5837 6434 6445
mp 888 1347 6446
intro 6447
mp 1622 6422 6448
intro 6449
dne 6450
intro 6451
mp 899 6302 6452
intro 6453
gen 6454
gen 6455
mp 904 6232 6456
intro 6457
imp 360 384
= 372 51
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 370 6464
imp 6465 89
imp 366 6466
imp 6467 89
imp 6459 6468
imp 6469 89
imp 6470 384
all 6471
imp 879 6472
imp 6472 879
imp 6474 89
imp 6473 6475
spec 847 51 1347
mp 6474 1347 1347
intro 6478
intro 6479
mp 6476 6477 6480
intro 6481
dne 6482
+ 359 1
= 6484 359
imp 6485 89
all 6486
imp 6487 89
= 6303 6311
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
+ 51 69
+ 51 70
= 6496 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
= 6484 5
imp 6505 89
all 6506
imp 6507 89
imp 3536 384
all 6509
imp 6508 6510
imp 6504 6511
= 6496 805
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 3536 333
all 6520
imp 191 6521
imp 6519 6522
all 6523
spec 830 51 1347
spec 6524 51 6525
spec 6512 359 6526
= 3806 881
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
spec 679 359 1347
spec 6534 51 6535
mp 6495 6527 6536
+ 359 0
= 6538 359
spec 6486 0 1347
= 6538 1
+ 1506 0
add0 1506
law 6543
+ 1 0
= 6538 6545
refl 6538
law 6547
subst 6546 359 1506 1553 6548
subst 6541 6542 1506 6544 6549
subst 6541 1506 359 4508 6550
mp 6539 6540 6551
intro 6552
mp 6488 6537 6553
mp 6472 6483 6554
mp 879 6458 6555
intro 6556
mp 874 6557 4452
intro 6558
spec 856 1 1347
imp 861 855
imp 855 861
imp 6562 89
imp 6561 6563
spec 402 864 1347
mp 6561 1347 1347
intro 6566
intro 6567
mp 6564 6565 6568
intro 6569
dne 6570
mp 861 6571 1347
mp 855 6560 6572
intro 6573
gen 6574
mp 863 6559 6575
intro 6576
= 371 1053
imp 6578 89
spec 853 5 1347
spec 6579 1 6580
mp 851 6581 1347
mp 89 1347 6582
intro 6583
gen 6584
mp 853 1347 6585
intro 6586
dne 6587
intro 6588
gen 6589
mp 857 6577 6590
intro 6591
imp 209 89
s 1053
+ 6594 1
= 6595 1053
imp 6596 89
all 6597
imp 6598 89
spec 186 850 1347
+ 1053 1
= 6601 1053
imp 6602 89
all 6603
imp 6604 89
s 2885
+ 6606 1
= 6607 2885
imp 6608 89
all 6609
imp 6610 89
+ 2885 1
= 6612 5
imp 6613 89
all 6614
imp 6615 89
= 6607 5
imp 6617 89
all 6618
imp 6619 89
imp 6616 6620
imp 6611 6621
s 3014
+ 6623 1
= 6624 17
imp 6625 89
all 6626
imp 6627 89
= 6624 5
imp 6629 89
all 6630
imp 6631 89
imp 113 6632
imp 6628 6633
all 6634
s 850
spec 130 6636 1347
spec 6635 850 6637
spec 6622 850 6638
* 359 173
+ 6640 1
= 6641 1053
imp 6642 89
all 6643
imp 6644 89
= 6595 6640
imp 6646 89
all 6647
imp 6648 89
* 359 233
= 6607 6650
imp 6651 89
all 6652
imp 6653 89
+ 6650 1
= 6655 5
imp 6656 89
all 6657
imp 6658 89
imp 6659 6620
imp 6654 6660
* 359 6
spec 6635 6662 6637
spec 6661 850 6663
= 6636 6662
= 6594 1
imp 6666 6620
spec 115 6636 1347
spec 6667 6662 6668
+ 51 1587
= 1 6640
= 6640 1
* 1506 1528
+ 51 17
* 1506 6674
= 6675 1
+ 1528 1528
+ 6674 6674
= 6678 1
+ 51 2212
+ 17 6674
+ 51 6681
= 6682 221
refl 6680
law 6684
subst 6683 2212 1587 2213 6685
+ 6674 1
= 6687 1945
spec 1741 5 1742
spec 6688 1528 6689
subst 6679 6680 6670 6686 6690
* 51 1528
+ 6692 6692
* 51 6674
+ 6694 6694
= 6695 1
+ 1528 6692
+ 6674 6694
= 6698 6687
= 6694 1
+ 1841 1511
+ 1841 2233
= 6702 1
+ 51 1511
+ 51 2233
= 6705 221
refl 6704
law 6707
subst 6706 1511 5 2238 6708
= 6702 2242
refl 6701
law 6711
subst 6710 1841 51 1846 6712
subst 6703 6704 1528 6709 6713
spec 1858 5 1864
subst 6700 6701 1528 6714 6715
refl 6697
law 6717
subst 6699 6692 1528 6716 6718
+ 1 6694
= 6695 6720
refl 6693
law 6722
subst 6721 6692 1528 6716 6723
subst 6696 6697 6677 6719 6724
spec 1527 1528 1534
subst 6676 6693 6677 6725 6726
subst 6676 6677 6670 6691 6727
* 1506 6
* 1506 173
= 6730 1507
= 173 1
= 1 1890
= 1890 1
s 1415
+ 17 0
s 6736
= 6737 198
refl 6735
law 6739
subst 6738 1415 5 1417 6740
addS 5 0
law 6742
subst 6734 6735 6 6741 6743
refl 935
law 6745
subst 6733 935 6 6744 6746
subst 6732 935 1528 1895 6747
refl 6729
law 6749
subst 6731 6 1528 6748 6750
* 1 173
= 6640 6752
refl 6662
law 6754
subst 6753 359 1506 1553 6755
subst 6672 6729 6673 6751 6756
subst 6672 6673 6670 6728 6757
subst 6671 6662 6670 6758 6755
+ 1587 51
+ 2177 51
= 6761 1
+ 51 1482
+ 51 2210
= 6764 221
refl 6763
law 6766
subst 6765 1482 1587 2228 6767
+ 2177 1
+ 51 2219
= 6769 6770
spec 1741 1397 1742
spec 6771 51 6772
subst 6762 6763 6670 6768 6773
s 1587
= 1 6761
+ 1587 0
s 6777
+ 2177 0
s 6779
= 6780 198
add0 1587
law 6782
refl 6778
law 6784
subst 6781 6777 1587 6783 6785
addS 1587 0
law 6787
subst 6762 6778 6775 6786 6788
refl 6760
law 6790
subst 6776 6760 6775 6789 6791
= 6594 198
refl 6636
law 6794
subst 6793 850 1587 2259 6795
subst 6666 6775 6760 6792 6796
subst 6666 6760 6670 6774 6797
subst 6666 6670 6662 6759 6798
mp 6665 6669 6799
mp 6649 6664 6800
= 4263 1053
imp 6802 89
all 6803
imp 6804 89
= 6641 849
imp 6806 89
all 6807
imp 6808 89
= 6655 1052
imp 6810 89
all 6811
imp 6812 89
= 4302 5
imp 6814 89
all 6815
imp 6816 89
imp 6817 6659
imp 6813 6818
* 359 475
+ 6820 1
= 6821 17
imp 6822 89
all 6823
imp 6824 89
= 6821 5
imp 6826 89
all 6827
imp 6828 89
imp 113 6829
imp 6825 6830
all 6831
spec 130 6662 1347
spec 6832 371 6833
spec 6819 850 6834
= 6655 849
imp 6836 89
all 6837
imp 6838 89
imp 1375 6839
imp 6488 6840
= 4302 849
imp 6842 89
all 6843
imp 6844 89
imp 113 6845
imp 6488 6846
all 6847
= 6484 117
imp 6849 89
all 6850
imp 6851 89
= 4302 153
imp 6853 89
all 6854
imp 6855 89
imp 113 6856
imp 6852 6857
all 6858
all 6859
spec 162 359 1347
spec 6860 359 6861
spec 6848 6 6862
spec 6841 1 6863
spec 97 359 1347
mp 6488 6864 6865
spec 473 1 1347
spec 472 5 6867
mp 6593 6868 1347
mp 191 6866 6869
mp 6809 6835 6870
imp 1505 6817
spec 115 371 1347
spec 6872 850 6873
mp 851 6874 1347
mp 6805 6871 6875
mp 6645 6801 6876
mp 6599 6639 6877
spec 97 850 1347
mp 6605 6878 6879
mp 6599 6600 6880
mp 89 1347 6881
intro 6882
s 1052
+ 6884 1
= 6885 1052
imp 6886 89
all 6887
imp 6888 89
spec 186 849 1347
= 4302 1052
imp 6891 89
all 6892
imp 6893 89
s 2884
+ 6895 1
= 6896 2884
imp 6897 89
all 6898
imp 6899 89
= 4315 5
imp 6901 89
all 6902
imp 6903 89
= 6896 5
imp 6905 89
all 6906
imp 6907 89
imp 6904 6908
imp 6900 6909
s 3013
+ 6911 1
= 6912 17
imp 6913 89
all 6914
imp 6915 89
= 6912 5
imp 6917 89
all 6918
imp 6919 89
imp 113 6920
imp 6916 6921
all 6922
s 849
spec 130 6924 1347
spec 6923 849 6925
spec 6910 849 6926
= 4263 1052
imp 6928 89
all 6929
imp 6930 89
= 6885 849
imp 6932 89
all 6933
imp 6934 89
= 6896 1052
imp 6936 89
all 6937
imp 6938 89
imp 6817 6908
imp 6939 6940
spec 6923 371 6925
spec 6941 849 6942
= 6924 371
= 6884 1
imp 6945 6908
spec 115 6924 1347
spec 6946 371 6947
= 1 849
subst 6949 371 850 1347 1555
subst 4300 850 1587 2259 2257
s 1397
= 1 2210
+ 1397 0
s 6954
+ 1033 0
s 6956
= 6957 198
add0 1397
law 6959
refl 6955
law 6961
subst 6958 6954 1397 6960 6962
addS 1397 0
law 6964
subst 2211 6955 6952 6963 6965
refl 1482
law 6967
subst 6953 1482 6952 6966 6968
= 6884 198
refl 6924
law 6971
subst 6970 849 1397 2255 6972
subst 6945 6952 1482 6969 6973
subst 6945 1482 1587 2228 6974
subst 6945 1587 850 6951 6975
subst 6945 850 371 6950 6976
mp 6944 6948 6977
mp 6935 6943 6978
spec 6848 1 6862
spec 6847 5 6980
mp 6488 6981 6865
mp 209 6982 1347
mp 6931 6979 6983
mp 6889 6927 6984
spec 97 849 1347
mp 6894 6985 6986
mp 6889 6890 6987
mp 89 1347 6988
intro 6989
mp 6593 6883 6990
intro 6991
dne 6992
intro 6993
gen 6994
gen 6995
mp 854 6592 6996
intro 6997
imp 4290 385
spec 387 5 1347
spec 6999 1 7000
mp 383 7001 1347
imp 196 6253
imp 6253 196
imp 7004 89
imp 7003 7005
imp 196 2760
imp 2760 196
imp 7008 89
imp 7007 7009
imp 7010 89
imp 4290 7011
= 70 132
imp 7013 89
all 7014
imp 7015 89
imp 196 7016
imp 7016 196
imp 7018 89
imp 7017 7019
imp 7020 89
imp 824 7021
all 7022
spec 802 5 1347
spec 7023 359 7024
spec 7012 1 7025
mp 383 7026 1347
mp 7003 1347 1347
intro 7028
intro 7029
mp 7006 7027 7030
intro 7031
dne 7032
mp 196 7033 1347
mp 6253 6278 7034
mp 892 1347 7035
intro 7036
mp 197 7002 7037
intro 7038
gen 7039
intro 7040
mp 843 1347 7041
= 0 51
= 221 51
imp 7044 89
all 7045
imp 7046 89
= 0 1
imp 7048 89
imp 225 7049
spec 194 0 1347
spec 7050 51 7051
spec 231 0 1347
mp 7047 7052 7053
spec 6383 1 1347
mp 383 7055 1347
all 4542
imp 892 7057
imp 7057 892
imp 7059 89
imp 7058 7060
spec 838 5 1347
mp 7058 1347 1347
intro 7063
intro 7064
mp 7061 7062 7065
intro 7066
dne 7067
mp 892 7068 1347
spec 4542 1 7069
mp 383 7070 1347
subst 361 1 0 7071 4420
subst 7048 1 51 7056 7072
mp 7043 7054 7073
mp 89 1347 7074
intro 7075
gen 7076
mp 4524 4526 7077
intro 7078
dne 7079
intro 7080
intro 7081
mp 844 7042 7082
intro 7083
gen 7084
mp 848 6998 7085
intro 7086
mp 839 7087 4593
intro 7088
imp 280 109
imp 1229 7090
imp 657 7091
all 7092
spec 647 5 1347
spec 7093 1 7094
spec 645 17 7095
+ 477 153
= 7097 544
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
+ 734 450
= 449 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
+ 734 448
= 7113 451
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 458
imp 7112 7121
= 3701 994
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 1001 7129
imp 5397 7130
all 7131
all 7132
spec 669 5 1347
spec 7133 1 7134
spec 667 117 7135
spec 7122 17 7136
= 459 7105
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 4037 7144
imp 271 4175
= 339 734
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 338 7151
imp 7152 89
imp 303 7153
imp 7154 89
imp 7146 7155
imp 7156 89
+ 1195 315
= 432 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7157 7165
all 7166
spec 554 117 1347
spec 7167 5 7168
spec 7145 1 7169
mp 824 7170 1347
mp 4573 7137 7171
mp 7104 7172 1347
mp 551 7096 7173
mp 821 1347 1347
intro 7175
intro 7176
mp 823 1347 7177
intro 7178
dne 7179
= 221 233
imp 7181 89
all 7182
imp 7183 89
= 221 475
imp 7185 89
all 7186
imp 7187 89
= 476 5
imp 7189 89
all 7190
imp 7191 89
imp 7192 225
imp 7188 7193
imp 113 225
imp 303 7195
all 7196
spec 130 51 1347
spec 7197 173 7198
spec 7194 5 7199
= 2 117
imp 7201 89
all 7202
imp 7203 89
imp 102 231
spec 180 0 1347
spec 7205 17 7206
spec 102 17 1347
mp 7204 7207 7208
mp 7184 7200 7209
mp 965 7210 1347
mp 303 7180 7211
mp 338 1347 1347
intro 7213
intro 7214
mp 819 7212 7215
intro 7216
dne 7217
mp 338 7174 7218
mp 965 7219 1347
intro 7220
gen 7221
intro 7222
intro 7223
gen 7224
gen 7225
gen 7226
mp 831 7089 7227
intro 7228
+ 132 153
= 7230 433
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
+ 0 450
= 459 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 421
spec 446 5 1347
spec 7246 17 7247
+ 477 448
= 7249 451
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
= 1256 581
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 657 7263
all 7264
spec 470 5 1347
spec 7265 1 7266
spec 468 17 7267
= 459 4107
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 327 7275
spec 6361 5 6362
spec 7276 1 7277
mp 350 7278 1347
mp 551 7268 7279
subst 7256 1 0 1347 7280
mp 7237 7248 7281
intro 7282
mp 795 1347 7283
= 316 0
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 255 7289
imp 7290 89
imp 276 7291
imp 7292 89
imp 4076 7293
imp 7294 89
imp 7295 89
all 7296
imp 787 89
all 7298
imp 7299 89
spec 354 0 1347
spec 7300 5 7301
imp 1219 196
= 1244 0
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 280 7308
imp 7309 89
imp 1225 7310
imp 7311 89
imp 7303 7312
imp 7313 89
imp 7314 196
spec 789 17 1347
spec 7315 1 7316
mp 7295 7317 1347
= 7249 7238
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 109
imp 109 7325
imp 7327 89
imp 7326 7328
= 17 132
imp 1219 7330
+ 450 117
= 7332 477
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 2041 7337
imp 7338 89
imp 1225 7339
imp 7340 89
imp 7331 7341
imp 7342 89
+ 734 568
+ 0 571
= 7344 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 519
imp 519 7352
imp 7354 89
imp 7353 7355
imp 7356 89
imp 7314 7357
imp 7343 7358
= 5 477
imp 698 7360
= 709 734
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 708 7366
imp 7367 89
imp 704 7368
imp 7369 89
imp 7361 7370
imp 7371 89
imp 698 196
= 722 0
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 512 7378
imp 7379 89
imp 704 7380
imp 7381 89
imp 7373 7382
imp 7383 89
+ 1195 735
+ 0 737
= 7385 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 109
imp 109 7393
imp 7395 89
imp 7394 7396
imp 7397 89
imp 7384 7398
imp 7372 7399
all 7400
= 5 734
imp 1115 7402
= 1163 1195
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 1162 7408
imp 7409 89
imp 1121 7410
imp 7411 89
imp 7403 7412
imp 7413 89
imp 1115 333
= 1183 117
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 1182 7420
imp 7421 89
imp 1121 7422
imp 7423 89
imp 7415 7424
imp 7425 89
+ 2983 1196
= 7427 5398
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 109
imp 109 7434
imp 7436 89
imp 7435 7437
imp 7438 89
imp 7426 7439
imp 7414 7440
all 7441
all 7442
imp 3082 699
= 174 1195
imp 7445 89
all 7446
imp 7447 89
+ 1200 17
= 7449 132
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 7448 7454
imp 7455 89
imp 3088 7456
imp 7457 89
imp 7444 7458
imp 7459 89
imp 3082 333
= 3093 117
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 3092 7466
imp 7467 89
imp 3088 7468
imp 7469 89
imp 7461 7470
imp 7471 89
+ 132 2986
= 3171 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 109
imp 109 7480
imp 7482 89
imp 7481 7483
imp 7484 89
imp 7472 7485
imp 7460 7486
all 7487
all 7488
all 7489
spec 756 17 1347
spec 7490 117 7491
spec 7443 0 7492
spec 7401 5 7493
spec 7359 1 7494
mp 770 7495 1347
mp 7295 7496 1347
mp 7326 1347 1347
intro 7498
intro 7499
mp 7329 7497 7500
intro 7501
dne 7502
= 315 132
imp 7504 89
all 7505
imp 7506 89
= 450 5
imp 7508 89
all 7509
imp 7510 89
= 1256 7345
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7511 7518
spec 600 17 1347
spec 7519 117 7520
mp 7507 7521 1347
mp 7325 7503 7522
subst 519 1 0 7318 7523
mp 271 1347 7524
intro 7525
gen 7526
mp 7297 7302 7527
intro 7528
dne 7529
intro 7530
mp 796 7284 7531
intro 7532
intro 7533
gen 7534
gen 7535
gen 7536
mp 803 7229 7537
intro 7538
= 0 0
imp 271 7540
+ 70 0
= 7542 0
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 303 7547
imp 7548 89
imp 303 7549
imp 7550 89
imp 7541 7551
imp 7552 89
= 759 0
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 642 7558
imp 7559 89
imp 276 7560
imp 7561 89
imp 272 7562
imp 7563 89
imp 7295 109
imp 7564 7565
= 1230 0
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 1229 7571
imp 7572 89
imp 1225 7573
imp 7574 89
imp 4135 7575
imp 7576 89
imp 7314 109
imp 7577 7578
all 7579
all 7566
all 7581
spec 775 0 1347
spec 7582 5 7583
spec 7580 1 7584
spec 7566 0 7585
mp 787 7586 1347
refl 0
law 7588
intro 7589
mp 7541 1347 7590
mp 303 1347 1347
* 5 0
+ 7593 0
= 7594 0
spec 7544 0 1347
+ 1405 0
= 7597 1
+ 0 0
add0 0
law 7600
= 7597 6545
mul0 5
law 7603
refl 7594
law 7605
subst 7602 7593 0 7604 7606
subst 7598 7599 0 7601 7607
mp 7595 7596 7608
intro 7609
mp 7546 7592 7610
intro 7611
intro 7612
mp 7550 7591 7613
intro 7614
mp 7553 7587 7615
intro 7616
gen 7617
gen 7618
mp 790 7539 7619
intro 7620
imp 270 89
imp 2041 761
imp 7623 89
= 1230 477
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 1229 7629
imp 7630 89
= 117 17
imp 502 7626
imp 7633 89
imp 7632 89
imp 109 7635
+ 448 117
= 7637 477
imp 7638 89
imp 2045 7639
imp 7640 89
+ 4162 132
= 7642 734
imp 7643 89
imp 2065 7644
imp 7645 89
+ 568 1
= 7647 734
imp 7648 89
imp 1182 7649
imp 7650 89
= 132 1
imp 7652 89
imp 37 7653
imp 7654 89
imp 7651 7655
imp 7646 7656
= 2078 1195
imp 7658 89
all 7659
imp 7660 89
+ 4719 477
= 7662 1195
imp 7663 89
imp 7661 7664
imp 7665 89
+ 735 1
= 7667 1195
imp 7668 89
imp 3092 7669
imp 7670 89
= 477 1
imp 7672 89
imp 518 7673
imp 7674 89
imp 7671 7675
imp 7666 7676
all 7677
= 498 2983
imp 7679 89
all 7680
imp 7681 89
* 1195 132
+ 7683 17
= 7684 2983
imp 7685 89
imp 7682 7686
imp 7687 89
= 7 2983
imp 7689 89
all 7690
imp 7691 89
+ 1196 1
= 7693 2983
imp 7694 89
imp 7692 7695
imp 7696 89
= 132 5
imp 7698 520
imp 7699 89
imp 7697 7700
imp 7688 7701
all 7702
all 7703
= 498 3015
imp 7705 89
all 7706
imp 7707 89
* 2983 117
+ 7709 17
= 7710 3015
imp 7711 89
imp 7708 7712
imp 7713 89
= 7 3015
imp 7715 89
all 7716
imp 7717 89
+ 2984 1
= 7719 3015
imp 7720 89
imp 7718 7721
imp 7722 89
imp 7723 522
imp 7714 7724
all 7725
all 7726
all 7727
= 504 3046
imp 7729 89
imp 502 7730
imp 7731 89
= 513 3046
imp 7733 89
imp 512 7734
imp 7735 89
imp 7736 522
imp 7732 7737
all 7738
all 7739
all 7740
all 7741
spec 529 477 1347
spec 7742 132 7743
spec 7728 5 7744
spec 7704 117 7745
spec 7678 1 7746
spec 7657 17 7747
mp 7641 7748 1347
mp 7634 7749 1347
mp 7632 1347 1347
intro 7751
intro 7752
mp 7636 7750 7753
intro 7754
dne 7755
intro 7756
mp 502 1347 1347
mp 7625 7758 1347
intro 7759
mp 7634 7757 7760
mp 7632 1347 7761
intro 7762
gen 7763
mp 7627 1347 7764
intro 7765
dne 7766
intro 7767
mp 7628 1347 1347
intro 7769
intro 7770
mp 7630 1347 7771
intro 7772
dne 7773
mp 7628 7768 7774
intro 7775
mp 1229 1347 1347
intro 7777
intro 7778
mp 7630 1347 7779
intro 7780
dne 7781
mp 1229 7776 7782
intro 7783
imp 1219 4013
imp 1225 7631
imp 7786 89
imp 7785 7787
mp 7786 1347 1347
intro 7789
intro 7790
mp 7788 1347 7791
intro 7792
dne 7793
= 0 117
imp 7795 89
= 2 132
imp 7797 89
all 7798
imp 7799 89
imp 7049 225
imp 102 7801
spec 215 0 1347
spec 7802 117 7803
spec 102 117 1347
mp 7800 7804 7805
subst 196 0 117 1347 7589
mp 1219 1347 7807
intro 7808
mp 7796 7806 7809
mp 1225 7794 7810
mp 7631 7784 7811
intro 7812
mp 2041 1347 1347
mp 760 7814 1347
intro 7815
mp 7624 7813 7816
mp 37 1347 7817
intro 7818
gen 7819
mp 762 1347 7820
intro 7821
dne 7822
intro 7823
mp 763 1347 1347
intro 7825
intro 7826
mp 765 1347 7827
intro 7828
dne 7829
mp 763 7824 7830
intro 7831
intro 4049
intro 7833
mp 765 1347 7834
intro 7835
dne 7836
mp 642 7832 7837
intro 7838
mp 767 1347 1347
intro 7840
intro 7841
mp 769 1347 7842
intro 7843
dne 7844
= 0 17
imp 7846 89
spec 7802 17 7803
mp 7204 7848 7208
subst 196 0 17 1347 7589
mp 270 1347 7850
intro 7851
mp 7847 7849 7852
mp 276 7845 7853
mp 766 7839 7854
mp 109 1347 7855
intro 7856
mp 314 1347 1347
intro 7858
intro 7859
mp 326 1347 7860
intro 7861
dne 7862
mp 270 7863 1347
subst 361 1 117 7864 4420
mp 758 1347 1347
intro 7866
intro 7867
mp 769 1347 7868
intro 7869
dne 7870
mp 270 7871 1347
subst 519 117 1 7865 7872
mp 109 1347 7873
intro 7874
mp 7622 7857 7875
intro 7876
dne 7877
intro 7878
intro 7879
gen 7880
gen 7881
gen 7882
gen 7883
mp 776 7621 7884
intro 7885
imp 698 89
imp 1182 519
imp 1143 7888
imp 3622 7889
imp 3092 109
imp 7448 7891
imp 3010 7892
all 7893
spec 647 132 1347
spec 7894 5 7895
spec 7890 1 7896
= 736 994
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
= 993 1636
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
+ 734 1200
= 3143 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
= 5060 3608
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7926 3622
imp 7919 7927
imp 3010 3178
imp 5132 7929
all 7930
spec 5055 5 5056
spec 7931 117 7932
spec 7928 1 7933
imp 1115 2168
= 1183 477
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 1182 7940
imp 7941 89
imp 1121 7942
imp 7943 89
imp 7935 7944
imp 7945 89
= 1197 7912
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7946 7953
spec 7167 132 7168
spec 7954 5 7955
mp 720 7956 1347
mp 7911 7934 7957
= 3389 3608
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 7926
imp 5068 7966
= 5079 2996
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 3010 7974
imp 5086 7975
all 7976
spec 5055 117 5056
spec 7977 17 7978
spec 7967 1 7979
mp 745 7980 1347
= 3655 738
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
= 1197 3600
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 3615 7995
= 3105 3626
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 3010 8003
all 8004
spec 470 132 1347
spec 8005 1 8006
spec 7996 17 8007
imp 1115 313
= 1183 132
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 1182 8014
imp 8015 89
imp 1121 8016
imp 8017 89
imp 8009 8018
imp 8019 89
= 1197 5061
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8020 8027
spec 6361 132 6362
spec 8028 1 8029
mp 733 8030 1347
mp 7988 8008 8031
mp 7129 7981 8032
mp 7904 7958 8033
mp 1001 7897 8034
mp 717 1347 1347
intro 8036
intro 8037
mp 719 1347 8038
intro 8039
dne 8040
= 0 132
imp 8042 89
= 2 477
imp 8044 89
all 8045
imp 8046 89
spec 7802 132 7803
spec 102 132 1347
mp 8047 8048 8049
subst 196 0 132 1347 7589
mp 698 1347 8051
intro 8052
mp 8043 8050 8053
mp 704 8041 8054
mp 708 1347 1347
intro 8056
intro 8057
mp 715 8055 8058
intro 8059
dne 8060
mp 708 8035 8061
mp 730 1347 1347
intro 8063
intro 8064
mp 732 1347 8065
intro 8066
dne 8067
mp 704 8068 8054
mp 512 1347 1347
intro 8070
intro 8071
mp 728 8069 8072
intro 8073
dne 8074
mp 512 8062 8075
mp 109 1347 8076
intro 8077
mp 721 1347 1347
intro 8079
intro 8080
mp 732 1347 8081
intro 8082
dne 8083
mp 698 8084 1347
subst 361 1 17 8085 4420
+ 477 681
+ 132 48
= 8087 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 7632
imp 7632 8095
imp 8097 89
imp 8096 8098
+ 734 681
= 8100 683
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 7652
imp 7652 8107
imp 8109 89
imp 8108 8110
imp 8111 89
spec 696 117 1347
spec 8112 17 8113
mp 8096 1347 1347
intro 8115
intro 8116
mp 8099 8114 8117
intro 8118
dne 8119
+ 734 69
+ 477 70
= 8121 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
subst 8129 132 0 1347 1347
mp 8095 8120 8130
subst 7652 17 1 8086 8131
mp 700 1347 1347
intro 8133
intro 8134
mp 719 1347 8135
intro 8136
dne 8137
mp 698 8138 1347
subst 519 117 1 8132 8139
mp 109 1347 8140
intro 8141
mp 7887 8078 8142
intro 8143
dne 8144
intro 8145
mp 746 1347 8146
= 993 738
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
= 736 5390
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
= 5060 5398
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 3622 7926
imp 8168 8169
spec 7977 5 7978
spec 8170 17 8171
= 1197 5398
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 3622 8179
spec 8005 5 8006
spec 8180 117 8181
mp 7911 8182 7957
mp 8161 8172 8183
subst 333 5 1 1347 1389
subst 8027 1 5 8185 8031
mp 8154 8184 8186
intro 8187
mp 747 8147 8188
intro 8189
intro 8190
intro 8191
gen 8192
gen 8193
gen 8194
gen 8195
gen 8196
mp 757 7886 8197
intro 8198
* 0 17
+ 132 8200
= 8201 1
= 682 1
add0 17
law 8204
= 682 118
spec 49 1 1347
refl 683
law 8208
subst 8206 48 0 8207 8209
subst 8203 6736 17 8205 8210
subst 8202 683 17 8211 1347
= 1 8201
= 8201 133
spec 49 5 1347
refl 682
law 8216
subst 8214 681 0 8215 8217
subst 8202 4126 117 4128 8218
subst 8213 682 117 8219 8217
subst 7652 682 17 8212 8220
mp 7632 1347 8221
intro 8222
gen 8223
mp 686 1347 8224
intro 8225
dne 8226
mp 37 1347 8227
intro 8228
gen 8229
mp 689 1347 8230
intro 8231
dne 8232
intro 8233
mp 691 1347 8234
+ 132 681
= 8236 683
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
+ 17 681
= 8244 683
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
spec 679 0 1347
spec 8251 5 8252
subst 8243 5 1 1347 8253
intro 8254
mp 692 8235 8255
intro 8256
gen 8257
gen 8258
mp 697 8199 8259
intro 8260
= 1407 4116
imp 8262 89
all 8263
imp 8264 89
spec 676 0 1347
+ 1 7593
= 8267 8267
spec 8263 0 1347
refl 8267
law 8270
mp 8268 8269 8271
intro 8272
mp 8265 8266 8273
intro 8274
gen 8275
gen 8276
mp 680 8261 8277
intro 8278
= 5079 5406
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
+ 2983 3016
+ 734 3018
= 8287 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
* 2983 138
+ 1195 8296
= 8297 5406
imp 8298 89
all 8299
imp 8300 89
spec 8293 140 1347
* 1195 140
+ 734 8303
* 1195 25
+ 132 8305
= 8304 8306
spec 8299 25 1347
= 8297 1
+ 6178 1196
* 2983 132
+ 1195 8311
* 2983 17
+ 8312 8313
= 8314 1
+ 477 3426
+ 8316 1196
+ 734 7709
+ 8318 8313
= 8319 1
+ 3389 3426
+ 734 8313
+ 8322 7709
= 8323 1
+ 5398 3426
+ 3171 7709
= 8326 1
+ 4809 132
+ 5453 8328
* 2983 140
+ 477 8330
= 1 8331
= 8331 1
+ 5453 4809
+ 132 8334
* 5 2983
* 117 2983
+ 8336 8337
+ 477 8338
= 8339 1
+ 132 4809
+ 5453 8341
+ 477 8337
+ 8336 8343
+ 8336 1
= 8344 8345
spec 4909 4809 4910
refl 8342
law 8348
subst 8346 8341 8328 8347 8349
+ 477 8345
+ 8336 2046
= 8351 8352
+ 734 8
+ 734 1
+ 5 8355
= 8354 8356
all 8357
spec 34 132 1347
spec 8358 5453 8359
spec 8353 4809 8360
subst 8340 8342 8329 8350 8361
= 8331 2046
= 8330 1
* 1195 42
* 2983 629
= 8366 1
+ 1200 3426
+ 2984 7709
= 8369 1
+ 5453 3426
+ 8336 7709
= 8372 8345
* 1 2983
= 2986 8374
spec 66 1195 1347
spec 8375 17 8376
refl 8371
law 8378
subst 8373 3426 4809 8377 8379
+ 1 7709
= 8369 8381
spec 8375 1 8376
refl 8368
law 8384
subst 8382 1200 5453 8383 8385
subst 8370 8371 8334 8380 8386
* 2983 8
+ 2984 2986
= 8388 8389
* 3015 8
+ 3016 3018
= 8391 8392
all 8393
spec 74 1195 1347
spec 8394 1 8395
spec 8390 17 8396
subst 8367 8368 8334 8387 8397
= 8330 2986
= 118 6064
spec 15 17 1347
spec 8400 1 8401
refl 8305
law 8403
subst 8399 25 42 8402 8404
subst 8364 8365 8334 8398 8405
refl 8306
law 8407
subst 8363 8305 8334 8406 8408
subst 8333 8335 8329 8362 8409
subst 8332 8306 8329 8410 8408
+ 5453 132
+ 8412 4809
+ 8336 477
+ 8414 8337
= 8415 1
+ 8414 1
= 8417 8352
* 17 3015
+ 8419 5
+ 8420 1
+ 8419 8
= 8421 8422
all 8423
spec 23 5453 1347
spec 8424 132 8425
spec 8418 4809 8426
subst 8416 8342 8329 8350 8427
+ 8412 3426
+ 8414 7709
= 8430 8417
refl 8429
law 8432
subst 8431 3426 4809 8377 8433
= 8326 8381
= 3171 1
+ 132 5453
spec 4909 5453 4910
= 3171 2046
refl 5398
law 8440
subst 8439 1200 5453 8383 8441
subst 8436 8437 8412 8438 8442
refl 8325
law 8444
subst 8435 5398 8412 8443 8445
subst 8327 8429 8413 8434 8446
subst 8327 8413 8329 8428 8447
subst 8327 8329 8306 8411 8448
= 8323 8381
refl 8321
law 8451
subst 8450 3389 5398 1347 8452
subst 8324 8325 8306 8449 8453
+ 4809 477
+ 5461 8455
= 1 8323
+ 5461 477
+ 8458 4809
* 17 2983
+ 8460 734
+ 8461 8337
= 8462 1
+ 477 4809
+ 5461 8464
+ 734 8337
+ 8460 8466
+ 8460 1
= 8467 8468
+ 1 734
= 8355 8470
spec 15 477 1347
spec 8471 4809 8472
refl 8465
law 8474
subst 8469 8464 8455 8473 8475
+ 8461 1
+ 8460 8355
= 8477 8478
* 117 3015
+ 8480 5
+ 8481 1
+ 8480 8
= 8482 8483
all 8484
spec 23 5461 1347
spec 8485 477 8486
spec 8479 4809 8487
subst 8463 8465 8456 8476 8488
+ 8458 3426
+ 8461 7709
= 8491 8477
refl 8490
law 8493
subst 8492 3426 4809 8377 8494
= 8322 1
+ 477 5461
spec 8471 5461 8472
= 8322 8355
spec 8375 5 8376
refl 3389
law 8501
subst 8499 1196 5461 8500 8502
subst 8496 8497 8458 8498 8503
subst 8450 3389 8458 8504 8452
subst 8324 8490 8459 8495 8505
subst 8324 8459 8456 8489 8506
subst 8457 8321 8456 8507 8452
+ 8455 5461
+ 8337 734
+ 8510 8460
= 8511 1
+ 4809 8458
+ 8337 8468
+ 8337 1
+ 8460 8515
= 8514 8516
* 132 3015
+ 8518 8
+ 8518 1
+ 5 8520
= 8519 8521
all 8522
spec 34 4809 1347
spec 8523 5461 8524
spec 8517 477 8525
+ 4809 8497
+ 734 8460
+ 8337 8528
= 8529 8515
refl 8527
law 8531
subst 8530 8497 8458 8498 8532
+ 8510 1
+ 8337 8355
= 8534 8535
+ 8518 5
+ 8537 1
= 8538 8519
all 8539
spec 23 4809 1347
spec 8540 477 8541
spec 8536 5461 8542
subst 8512 8527 8513 8533 8543
subst 8512 8513 8456 8526 8544
+ 8455 1196
+ 8510 8313
= 8547 8534
refl 8546
law 8549
subst 8548 1196 5461 8500 8550
+ 1 8313
= 8319 8552
= 8318 1
= 8318 8355
refl 8316
law 8556
subst 8555 3426 4809 8377 8557
subst 8554 8464 8455 8473 8558
refl 8317
law 8560
subst 8553 8316 8455 8559 8561
subst 8320 8546 8509 8551 8562
subst 8320 8509 8456 8545 8563
subst 8320 8456 8321 8508 8564
subst 8320 8321 8306 8454 8565
= 8314 8552
refl 8310
law 8568
subst 8567 6178 8316 1347 8569
subst 8315 8317 8306 8566 8570
+ 4895 734
+ 5461 8572
= 1 8314
+ 8572 5461
* 132 2983
+ 8576 1195
+ 8577 8460
= 8578 1
+ 5461 734
+ 4895 8580
+ 8576 8468
+ 8576 1
+ 8460 8583
= 8582 8584
* 477 3015
+ 8586 8
+ 8586 1
+ 5 8588
= 8587 8589
all 8590
spec 34 4895 1347
spec 8591 5461 8592
spec 8585 734 8593
+ 734 5461
+ 4895 8595
+ 1195 8460
+ 8576 8597
= 8598 8583
+ 1195 1
+ 1 1195
= 8600 8601
spec 15 734 1347
spec 8602 5461 8603
refl 8596
law 8605
subst 8599 8595 8580 8604 8606
+ 8577 1
+ 8576 8600
= 8608 8609
+ 8586 5
+ 8611 1
= 8612 8587
all 8613
spec 23 4895 1347
spec 8614 734 8615
spec 8610 5461 8616
subst 8579 8596 8581 8607 8617
subst 8579 8581 8573 8594 8618
+ 8572 1196
+ 8577 8313
= 8621 8608
refl 8620
law 8623
subst 8622 1196 5461 8500 8624
= 8312 1
+ 734 4895
spec 8602 4895 8603
= 8312 8600
spec 8375 117 8376
refl 6178
law 8631
subst 8629 5429 4895 8630 8632
subst 8626 8627 8572 8628 8633
subst 8567 6178 8572 8634 8569
subst 8315 8620 8575 8625 8635
subst 8315 8575 8573 8619 8636
subst 8574 8310 8573 8637 8569
+ 5461 4895
+ 734 8639
+ 8460 8576
+ 1195 8641
= 8642 1
+ 5461 8627
+ 1195 8576
+ 8460 8645
= 8646 8468
refl 8644
law 8648
subst 8647 8627 8572 8628 8649
+ 1195 8468
+ 8460 8600
= 8651 8652
+ 2983 8
+ 2983 1
+ 5 8655
= 8654 8656
all 8657
spec 34 734 1347
spec 8658 5461 8659
spec 8653 4895 8660
subst 8643 8644 8573 8650 8661
= 8297 8600
= 8296 1
* 1195 629
* 2983 567
= 8666 1
+ 1196 5429
+ 8313 8311
= 8669 1
+ 5461 5429
+ 8460 8311
= 8672 8468
refl 8671
law 8674
subst 8673 5429 4895 8630 8675
+ 1 8311
= 8669 8677
refl 8668
law 8679
subst 8678 1196 5461 8500 8680
subst 8670 8671 8639 8676 8681
* 2983 25
+ 8313 2986
= 8683 8684
spec 8394 5 8395
spec 8685 117 8686
subst 8667 8668 8639 8682 8687
= 8296 2986
spec 4823 5 4824
refl 8303
law 8691
subst 8689 140 629 8690 8692
subst 8664 8665 8639 8688 8693
refl 8304
law 8695
subst 8663 8303 8639 8694 8696
subst 8309 8640 8573 8662 8697
subst 8309 8573 8310 8638 8698
subst 8309 8310 8306 8571 8699
mp 8307 8308 8700
intro 8701
mp 8301 8302 8702
intro 8703
mp 8295 1347 8704
intro 8705
gen 8706
mp 5401 1347 8707
intro 8708
dne 8709
mp 8286 1347 8710
intro 8711
gen 8712
mp 5404 1347 8713
intro 8714
dne 8715
mp 8168 1347 8716
intro 8717
gen 8718
mp 584 1347 8719
intro 8720
dne 8721
mp 8161 1347 8722
intro 8723
gen 8724
mp 587 1347 8725
intro 8726
dne 8727
intro 8728
intro 8729
gen 8730
gen 8731
gen 8732
gen 8733
mp 670 8279 8734
intro 8735
= 8 117
imp 8737 89
all 8738
imp 8739 89
imp 8740 519
imp 126 8741
spec 219 5 1347
spec 8742 1 8743
+ 5 132
= 498 8745
imp 8746 89
all 8747
imp 8748 89
imp 8749 126
imp 664 8750
+ 5 477
= 174 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 113
imp 1001 8757
all 8758
spec 637 17 1347
spec 8759 5 8760
spec 8751 1 8761
mp 458 8762 1347
= 118 629
imp 8764 89
all 8765
imp 8766 89
= 133 5
imp 8768 89
all 8769
imp 8770 89
imp 8771 1375
imp 2041 8772
= 476 17
imp 8774 89
all 8775
imp 8776 89
imp 113 7192
imp 8777 8778
all 8779
spec 130 6 1347
spec 8780 17 8781
spec 8773 42 8782
mp 642 8783 1347
spec 8765 1 1347
mp 1893 8785 8402
intro 8786
mp 8767 8784 8787
mp 633 8763 8788
mp 113 8744 8789
= 7 570
imp 8791 89
all 8792
imp 8793 89
= 174 8745
imp 8795 89
all 8796
imp 8797 89
imp 8798 113
imp 657 8799
spec 8759 1 8760
spec 8800 5 8801
= 1256 1349
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 664 8809
= 3655 5390
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 1001 8817
all 8818
spec 470 17 1347
spec 8819 5 8820
spec 8810 1 8821
mp 458 8822 1347
mp 467 8802 8823
= 118 570
imp 8825 89
all 8826
imp 8827 89
imp 8771 191
imp 1229 8829
spec 1380 17 1381
spec 8830 1176 8831
mp 255 8832 1347
= 18 1176
spec 8826 5 1347
spec 8400 5 8401
mp 8834 8835 8836
intro 8837
mp 8828 8833 8838
mp 8794 8824 8839
mp 209 8790 8840
intro 8841
intro 8842
intro 8843
gen 8844
gen 8845
gen 8846
mp 648 8736 8847
intro 8848
= 174 17
imp 8850 89
all 8851
imp 8852 89
spec 186 5 1347
+ 629 1
= 8855 17
imp 8856 89
all 8857
imp 8858 89
= 498 567
imp 8860 89
all 8861
imp 8862 89
+ 567 1
= 8864 5
imp 8865 89
all 8866
imp 8867 89
imp 8868 1375
imp 8863 8869
spec 8780 42 8781
spec 8870 5 8871
mp 633 8872 1347
imp 191 8868
imp 657 8874
+ 3727 1
= 8876 5
imp 8877 89
all 8878
imp 8879 89
imp 191 8880
imp 1001 8881
all 8882
spec 627 17 1347
spec 8883 1 8884
spec 8875 5 8885
mp 467 8886 8823
spec 5294 1 5295
mp 205 8888 1347
mp 338 8887 8889
mp 8859 8873 8890
mp 8853 8854 8891
intro 8892
dne 8893
intro 8894
intro 8895
gen 8896
gen 8897
gen 8898
mp 638 8849 8899
intro 8900
= 25 173
imp 8902 89
all 8903
imp 8904 89
= 118 233
imp 8906 89
all 8907
imp 8908 89
imp 1375 126
imp 8909 8910
= 133 17
imp 8912 89
all 8913
imp 8914 89
imp 113 8771
imp 8915 8916
all 8917
spec 130 5 1347
spec 8918 6 8919
spec 8911 1 8920
spec 107 5 1347
mp 8905 8921 8922
mp 191 8923 1347
= 6019 17
imp 8925 89
all 8926
imp 8927 89
= 164 17
imp 8929 89
all 8930
imp 8931 89
= 6019 140
imp 8933 89
all 8934
imp 8935 89
+ 2051 1
= 8937 138
imp 8938 89
all 8939
imp 8940 89
= 139 5
imp 8942 89
all 8943
imp 8944 89
= 8937 5
imp 8946 89
all 8947
imp 8948 89
imp 8945 8949
imp 8941 8950
+ 3127 1
= 8952 17
imp 8953 89
all 8954
imp 8955 89
= 8952 5
imp 8957 89
all 8958
imp 8959 89
imp 113 8960
imp 8956 8961
all 8962
spec 130 570 1347
spec 8963 25 8964
spec 8951 5 8965
= 118 117
imp 8967 89
all 8968
imp 8969 89
= 8937 5237
imp 8971 89
all 8972
imp 8973 89
imp 2050 8974
imp 2037 8975
= 2046 477
imp 8977 89
all 8978
imp 8979 89
+ 2066 1
= 8981 2054
imp 8982 89
all 8983
imp 8984 89
imp 113 8985
imp 8980 8986
all 8987
= 8355 117
imp 8989 89
all 8990
imp 8991 89
+ 2083 1
= 8993 140
imp 8994 89
all 8995
imp 8996 89
imp 113 8997
imp 8992 8998
all 8999
all 9000
spec 149 17 1347
spec 9001 17 9002
spec 8988 117 9003
spec 8976 1 9004
spec 97 17 1347
mp 8970 9005 9006
= 571 5
imp 9008 89
all 9009
imp 9010 89
imp 197 2050
imp 9011 9012
spec 565 117 1347
spec 9013 1 9014
+ 138 571
= 580 9016
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 7511
imp 7511 9023
imp 9025 89
imp 9024 9026
+ 2066 737
= 736 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 9011
imp 9011 9035
imp 9037 89
imp 9036 9038
imp 9039 89
+ 602 1200
= 3152 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
= 737 5
imp 9049 89
all 9050
imp 9051 89
imp 9048 9052
imp 9052 9048
imp 9054 89
imp 9053 9055
imp 9056 89
all 9057
spec 617 117 1347
spec 9058 17 9059
spec 9040 1 9060
mp 9024 1347 1347
intro 9062
intro 9063
mp 9027 9061 9064
intro 9065
dne 9066
= 1 140
refl 25
law 9069
subst 9068 25 5 1347 9070
subst 7904 5 25 9071 1347
mp 9023 9067 9072
mp 7511 9015 9073
mp 197 9074 1347
mp 8771 9007 9075
mp 8936 8966 9076
= 140 1
imp 9078 8945
spec 115 25 1347
spec 9079 5 9080
mp 110 9081 1347
mp 8932 9077 9082
intro 9083
= 117 1
imp 9085 89
imp 7192 9086
spec 194 17 1347
spec 9087 5 9088
mp 965 9089 1347
= 4126 1
= 4126 118
subst 361 1 0 1347 4420
refl 6736
law 9094
subst 9092 0 1 9093 9095
subst 9091 25 5 1347 9096
= 1 4126
subst 9098 6736 17 8205 9095
subst 9085 6736 5 9097 9099
mp 37 9090 9100
intro 9101
mp 197 9084 9102
mp 8928 1347 9103
intro 9104
gen 9105
mp 112 8924 9106
intro 9107
dne 9108
intro 9109
intro 9110
gen 9111
gen 9112
gen 9113
mp 628 8901 9114
intro 9115
imp 7518 7511
spec 446 17 1347
spec 9117 1 9118
+ 602 448
+ 4126 450
= 9120 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
+ 570 568
+ 6736 571
= 9129 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
= 649 7345
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9137 9144
+ 570 737
= 3710 9146
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 5397
all 9154
imp 5124 3607
all 9156
all 9157
spec 592 17 1347
spec 9158 1 9159
spec 9155 0 9160
spec 9145 5 9161
= 3565 650
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
= 1 6736
refl 1415
law 9171
subst 9170 1415 5 1417 9172
refl 8
law 9174
spec 8810 8 8821
mp 610 9176 1347
subst 8809 8 8 9175 9177
subst 9169 5 1415 9173 9178
mp 9128 9162 9179
mp 7245 9119 9180
intro 9181
mp 611 1347 9182
= 9120 460
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 9169 3580
spec 8819 8 8820
spec 9191 5 9192
+ 132 0
+ 9194 571
= 1256 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9144 9137
imp 5397 9153
all 9204
all 5125
all 9206
spec 597 17 1347
spec 9207 1 9208
spec 9205 0 9209
spec 9203 5 9210
spec 7519 1 7520
mp 421 9212 1347
mp 7245 9211 9213
subst 9202 8 8 9175 9214
subst 9169 1415 5 1417 9215
mp 9190 9193 9216
intro 9217
mp 612 9183 9218
intro 9219
gen 9220
gen 9221
gen 9222
mp 618 9116 9223
intro 9224
= 449 7238
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
= 1412 433
imp 9233 89
all 9234
imp 9235 89
spec 9230 0 1347
= 1407 4476
spec 9234 1 1347
= 153 1
+ 0 153
= 1 9241
= 9241 1
+ 0 2250
spec 3 2250 1347
= 9241 2
refl 4476
law 9247
subst 9246 70 2250 4233 9248
subst 9243 9244 2250 9245 9249
subst 9242 4476 2250 9250 9248
subst 9240 2250 4476 9251 4233
= 1 153
refl 70
law 9254
subst 9253 70 5 1347 9255
subst 519 70 4476 9252 9256
subst 1414 5 4476 9257 1424
mp 9238 9239 9258
intro 9259
mp 9236 9237 9260
intro 9261
mp 9232 1347 9262
intro 9263
gen 9264
mp 443 1347 9265
intro 9266
dne 9267
intro 9268
gen 9269
gen 9270
mp 601 9225 9271
intro 9272
+ 6104 735
+ 1696 737
= 9274 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
+ 132 734
+ 9283 1196
+ 2051 1200
= 9284 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
= 6127 9275
imp 9293 89
all 9294
imp 9295 89
spec 9290 5 1347
spec 9294 1 1347
= 6127 1
= 1 6030
= 6030 1
subst 9301 5997 5994 6029 6034
subst 9300 572 5994 9302 6033
subst 6191 5994 572 9303 6196
subst 6202 580 581 1347 6204
subst 6188 6171 572 9304 9305
= 1 6187
subst 9307 6170 6076 6206 6204
subst 9299 6103 6076 6126 6131
subst 9299 6076 6170 9308 9309
subst 9299 6170 572 9306 9310
mp 573 9298 9311
intro 9312
mp 9296 9297 9313
intro 9314
mp 9292 1347 9315
intro 9316
gen 9317
mp 584 1347 9318
intro 9319
dne 9320
mp 9282 1347 9321
intro 9322
gen 9323
mp 587 1347 9324
intro 9325
dne 9326
intro 9327
gen 9328
gen 9329
gen 9330
gen 9331
mp 598 9273 9332
intro 9333
subst 9301 5994 6171 6197 9302
subst 9299 572 6171 9335 1347
= 1 6127
subst 9337 569 6076 9309 6130
subst 6188 6076 569 9338 6206
subst 6188 569 6171 9336 9339
mp 6172 6186 9340
mp 582 6169 9341
intro 9342
mp 6167 6168 9343
intro 9344
mp 5068 1347 9345
intro 9346
gen 9347
mp 575 1347 9348
intro 9349
dne 9350
mp 745 1347 9351
intro 9352
gen 9353
mp 578 1347 9354
intro 9355
dne 9356
intro 9357
gen 9358
gen 9359
gen 9360
gen 9361
mp 593 9334 9362
intro 9363
= 4077 17
imp 9365 89
all 9366
imp 9367 89
= 118 153
imp 9369 89
all 9370
imp 9371 89
= 133 151
imp 9373 89
all 9374
imp 9375 89
= 152 5
imp 9377 89
all 9378
imp 9379 89
imp 9380 8771
imp 9376 9381
= 2046 17
imp 9383 89
all 9384
imp 9385 89
imp 113 2050
imp 9386 9387
all 9388
spec 130 17 1347
spec 9389 70 9390
spec 9382 5 9391
= 133 448
imp 9393 89
all 9394
imp 9395 89
imp 225 9396
spec 561 17 1347
spec 9397 1 9398
spec 7802 1 7803
spec 102 1 1347
mp 102 9400 9401
subst 196 0 1 1347 7589
mp 196 1347 9403
intro 9404
mp 7049 9402 9405
mp 225 9399 9406
mp 9372 9392 9407
imp 9240 9380
spec 115 70 1347
spec 9409 5 9410
mp 441 9411 1347
mp 9368 9408 9412
intro 9413
= 153 315
subst 9415 1 0 1347 9255
subst 9240 1405 0 1420 9416
subst 519 70 0 9417 9256
mp 271 1347 9418
intro 9419
mp 197 9414 9420
mp 122 1347 9421
intro 9422
gen 9423
mp 443 1347 9424
intro 9425
dne 9426
intro 9427
intro 9428
gen 9429
gen 9430
mp 566 9364 9431
intro 9432
+ 1769 1
= 9434 69
imp 9435 89
all 9436
imp 9437 89
= 25 1769
imp 9439 89
all 9440
imp 9441 89
= 118 1992
imp 9443 89
all 9444
imp 9445 89
+ 1992 1
= 9447 5
imp 9448 89
all 9449
imp 9450 89
imp 9451 126
imp 9446 9452
spec 8918 1767 8919
spec 9453 59 9454
= 5 1767
imp 519 126
spec 115 5 1347
spec 9457 1767 9458
= 1 1769
refl 1767
law 9461
subst 9460 1767 5 1775 9462
mp 9456 9459 9463
mp 9442 9455 9464
= 25 17
imp 9466 89
all 9467
imp 9468 89
= 9447 153
imp 9470 89
all 9471
imp 9472 89
imp 225 9473
imp 8970 9474
= 152 448
imp 9476 89
all 9477
imp 9478 89
imp 113 9479
imp 2037 9480
all 9481
spec 5372 5 5373
spec 9482 51 9483
spec 9475 1 9484
spec 97 5 1347
mp 9469 9485 9486
mp 225 9487 1347
mp 9438 9465 9488
intro 9489
gen 9490
gen 9491
mp 562 9433 9492
intro 9493
mp 555 9494 4260
intro 9495
imp 1219 270
+ 503 1
= 9498 477
imp 9499 89
imp 512 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 1225 9505
imp 9506 89
imp 9497 9507
imp 9508 89
imp 4158 286
imp 9509 9510
imp 1225 9511
imp 4187 517
imp 4174 9513
imp 704 9514
all 9515
imp 4215 89
imp 255 9517
imp 9518 89
imp 4214 9519
imp 4201 9520
imp 276 9521
all 9522
all 9523
spec 536 117 1347
spec 9524 17 9525
spec 9516 5 9526
spec 9512 1 9527
mp 276 9528 7853
mp 293 9529 1347
mp 327 9530 1347
mp 257 1347 1347
intro 9532
intro 9533
mp 259 9531 9534
intro 9535
dne 9536
mp 257 1347 9537
intro 9538
+ 281 5
= 9540 1
spec 3 1 1347
= 9540 13
= 281 1
= 281 2250
refl 69
law 9546
subst 9545 17 0 1347 9547
subst 9544 681 0 8215 9548
refl 256
law 9550
subst 9543 69 0 9549 9551
subst 9541 2 1 9542 9552
subst 9541 1 117 7864 9553
mp 257 1347 9554
intro 9555
mp 7622 9539 9556
intro 9557
dne 9558
intro 9559
intro 9560
gen 9561
gen 9562
gen 9563
gen 9564
mp 543 9496 9565
intro 9566
mp 290 1347 1347
intro 9568
intro 9569
mp 292 1347 9570
intro 9571
dne 9572
mp 276 9573 1347
= 9540 132
imp 9575 89
imp 1229 9576
imp 9577 89
+ 4666 1
= 9579 734
imp 9580 89
imp 1182 9581
imp 9582 89
imp 3971 89
imp 9085 9584
+ 503 5
= 9586 477
imp 9587 89
imp 708 9588
imp 9589 89
+ 4666 17
= 9591 734
imp 9592 89
imp 1143 9593
imp 9594 89
imp 7651 7700
imp 9595 9596
= 476 1195
imp 9598 89
all 9599
imp 9600 89
* 734 477
+ 9602 117
= 9603 1195
imp 9604 89
imp 9601 9605
imp 9606 89
= 477 5
imp 9608 9086
imp 9609 89
imp 7671 9610
imp 9607 9611
all 9612
* 1195 734
+ 9614 17
= 9615 2983
imp 9616 89
imp 7682 9617
imp 9618 89
= 734 5
imp 9620 520
imp 9621 89
imp 7697 9622
imp 9619 9623
all 9624
all 9625
spec 7728 117 7744
spec 9626 5 9627
spec 9613 1 9628
spec 9597 17 9629
mp 9590 9630 1347
mp 7634 9631 1347
mp 3971 1347 1347
intro 9633
intro 9634
mp 9585 9632 9635
intro 9636
dne 9637
subst 9583 5 17 9638 1347
intro 9639
mp 7634 9640 7760
mp 508 1347 9641
intro 9642
gen 9643
mp 7627 1347 9644
intro 9645
dne 9646
intro 9647
mp 7628 9648 7774
intro 9649
mp 1229 9650 7782
intro 9651
mp 1225 7794 1347
mp 7631 9652 9653
intro 9654
mp 283 1347 1347
intro 9656
intro 9657
mp 285 1347 9658
intro 9659
dne 9660
mp 283 9655 9661
intro 9662
mp 280 1347 1347
intro 9664
intro 9665
mp 285 1347 9666
intro 9667
dne 9668
mp 280 9663 9669
intro 9670
mp 286 9671 1347
mp 9578 1347 9672
intro 9673
gen 9674
mp 288 9574 9675
intro 9676
dne 9677
intro 9678
intro 9679
intro 9680
gen 9681
gen 9682
gen 9683
gen 9684
mp 537 9567 9685
intro 9686
= 477 198
imp 9688 89
all 9689
spec 226 132 1347
spec 7194 132 7199
mp 7184 9692 7209
intro 7758
intro 9694
mp 507 1347 9695
intro 9696
dne 9697
mp 502 9693 9698
mp 704 9691 9699
= 132 17
imp 518 89
imp 9701 9702
imp 9703 89
= 476 6
imp 9705 89
all 9706
imp 9707 89
* 198 132
+ 9709 117
= 9710 734
imp 9711 89
imp 9708 9712
imp 9713 89
* 198 17
+ 9715 5
= 9716 734
imp 9717 89
imp 178 9718
imp 9719 89
= 118 477
imp 9721 89
all 9722
imp 9723 89
= 8355 5
imp 9725 89
all 9726
imp 9727 89
= 8 734
imp 9729 89
all 9730
imp 9731 89
imp 9732 7672
imp 9728 9733
spec 219 132 1347
spec 9734 17 9735
= 498 173
imp 9737 89
all 9738
imp 9739 89
* 6 117
+ 9741 17
= 9742 1195
+ 58 132
= 9744 1195
= 8 132
imp 9746 89
all 9747
imp 9748 89
imp 9745 9749
imp 9743 9750
imp 9740 9751
= 476 233
imp 9753 89
all 9754
imp 9755 89
* 173 5
+ 9757 117
= 9758 2983
* 173 1
+ 9760 477
= 9761 2983
imp 9762 209
imp 9759 9763
imp 9756 9764
all 9765
= 2061 475
imp 9767 89
all 9768
imp 9769 89
* 233 5
+ 9771 132
= 9772 3015
+ 238 17
= 9774 3015
imp 9775 209
imp 9773 9776
imp 9770 9777
all 9778
all 9779
= 484 3046
= 487 3046
imp 9782 209
imp 9781 9783
imp 482 9784
all 9785
all 9786
all 9787
= 484 3236
= 487 3236
imp 9790 209
imp 9789 9791
imp 482 9792
all 9793
all 9794
all 9795
all 9796
spec 496 734 1347
spec 9797 1 9798
spec 9788 5 9799
spec 9780 117 9800
spec 9766 17 9801
spec 9752 132 9802
mp 178 9803 1347
mp 9717 9804 1347
mp 9711 9805 1347
mp 5364 9736 9806
= 2061 173
imp 9808 89
all 9809
imp 9810 89
* 6 477
+ 9812 132
= 9813 1195
+ 58 17
= 9815 1195
imp 9816 9732
imp 9814 9817
imp 9811 9818
= 2078 233
imp 9820 89
all 9821
imp 9822 89
+ 9757 477
= 9824 2983
+ 9760 117
= 9826 2983
imp 9827 209
imp 9825 9828
imp 9823 9829
all 9830
= 5258 475
imp 9832 89
all 9833
imp 9834 89
+ 9771 734
= 9836 3015
imp 9837 9776
imp 9835 9838
all 9839
all 9840
spec 9788 117 9799
spec 9841 5 9842
spec 9831 132 9843
spec 9819 17 9844
mp 9708 9845 1347
mp 9711 9846 1347
mp 9717 9847 1347
mp 9724 9807 9848
mp 9701 1347 9849
+ 9709 5
= 9710 9851
= 2161 42
imp 9853 9701
= 4908 13
imp 9855 9608
all 9856
spec 46 117 1347
spec 9857 5 9858
spec 9854 9709 9859
= 9813 1
= 1195 1
= 9742 9815
refl 132
law 9864
subst 4175 132 17 9849 9865
refl 9716
law 9867
subst 9863 17 132 9866 9868
= 1 9742
subst 9870 9716 734 1347 9868
subst 9862 9716 9851 9869 9871
subst 9861 734 9851 9872 1347
mp 9852 9860 9873
mp 518 9850 9874
intro 9875
intro 9876
mp 9717 1347 1347
intro 9878
intro 9879
mp 9719 1347 9880
intro 9881
dne 9882
mp 9717 9877 9883
intro 9884
mp 178 1347 1347
intro 9886
intro 9887
mp 9719 1347 9888
intro 9889
dne 9890
mp 178 9885 9891
intro 9892
+ 4230 17
= 9894 1195
imp 9895 89
imp 1375 9896
imp 9897 89
subst 9898 477 198 1347 1347
mp 9720 9893 9899
intro 9900
mp 9711 1347 1347
intro 9902
intro 9903
mp 9713 1347 9904
intro 9905
dne 9906
mp 9711 9901 9907
intro 9908
mp 9708 1347 1347
intro 9910
intro 9911
mp 9713 1347 9912
intro 9913
dne 9914
mp 9708 9909 9915
intro 9916
= 2061 5
imp 9918 89
all 9919
imp 9920 89
+ 4729 132
= 9922 1195
imp 9923 89
imp 9921 9924
imp 9925 89
subst 9926 477 198 1347 1347
mp 9714 9917 9927
mp 9704 1347 9928
intro 9929
gen 9930
mp 9690 9700 9931
intro 9932
dne 9933
intro 9934
intro 9935
gen 9936
gen 9937
gen 9938
gen 9939
gen 9940
gen 9941
mp 530 9687 9942
intro 9943
* 478 17
+ 9945 132
s 9946
+ 9947 1
= 9948 9946
imp 9949 89
all 9950
imp 9951 89
spec 186 484 1347
* 478 5
+ 9954 117
+ 9955 1
= 9956 9946
imp 9957 89
all 9958
imp 9959 89
= 9948 9955
imp 9961 89
all 9962
imp 9963 89
* 2077 117
+ 9965 477
s 9966
+ 9967 1
* 2077 17
+ 9969 132
= 9968 9970
imp 9971 89
all 9972
imp 9973 89
+ 9970 1
= 9975 5
imp 9976 89
all 9977
imp 9978 89
= 9968 5
imp 9980 89
all 9981
imp 9982 89
imp 9979 9983
imp 9974 9984
* 5257 132
+ 9986 734
s 9987
+ 9988 1
= 9989 17
imp 9990 89
all 9991
imp 9992 89
= 9989 5
imp 9994 89
all 9995
imp 9996 89
imp 113 9997
imp 9993 9998
all 9999
s 484
spec 130 10001 1347
spec 10000 487 10002
spec 9985 484 10003
+ 9945 478
+ 10005 1
= 10006 9955
imp 10007 89
all 10008
imp 10009 89
= 9948 10005
imp 10011 89
all 10012
imp 10013 89
+ 9965 2077
= 9968 10015
imp 10016 89
all 10017
imp 10018 89
+ 10015 1
= 10020 5
imp 10021 89
all 10022
imp 10023 89
imp 10024 9983
imp 10019 10025
+ 483 475
spec 10000 10027 10002
spec 10026 487 10028
+ 9945 475
+ 10030 1
= 10031 10005
imp 10032 89
all 10033
imp 10034 89
= 9948 10030
imp 10036 89
all 10037
imp 10038 89
+ 9965 478
= 9968 10040
imp 10041 89
all 10042
imp 10043 89
+ 10040 1
= 10045 5
imp 10046 89
all 10047
imp 10048 89
imp 10049 9983
imp 10044 10050
+ 483 233
spec 10000 10052 10002
spec 10051 10027 10053
= 10001 10052
= 9947 1
imp 10056 9983
spec 115 10001 1347
spec 10057 10052 10058
= 1 10030
addS 483 117
law 10061
refl 10052
law 10063
subst 10060 10052 10001 10062 10064
mp 10055 10059 10065
mp 10039 10054 10066
+ 9945 1
= 10068 9945
imp 10069 89
all 10070
imp 10071 89
+ 9965 1
= 10073 9965
imp 10074 89
all 10075
imp 10076 89
+ 9965 5
= 10045 10078
imp 10079 89
all 10080
imp 10081 89
imp 9921 10082
imp 10077 10083
+ 9986 1
= 10085 9986
imp 10086 89
all 10087
imp 10088 89
+ 9986 17
+ 10090 1
+ 9986 5
= 10091 10092
imp 10093 89
all 10094
imp 10095 89
imp 113 10096
imp 10089 10097
all 10098
s 2983
* 10100 477
+ 10101 1
= 10102 117
imp 10103 89
all 10104
imp 10105 89
+ 10101 17
+ 10107 1
= 10108 140
imp 10109 89
all 10110
imp 10111 89
imp 113 10112
imp 10106 10113
all 10114
all 10115
spec 149 483 1347
spec 10116 483 10117
spec 10099 233 10118
spec 10084 475 10119
spec 97 483 1347
mp 10072 10120 10121
mp 482 10122 1347
mp 10035 10067 10123
mp 10014 10029 10124
+ 9954 1
= 10126 9955
imp 10127 89
all 10128
imp 10129 89
= 10006 9954
imp 10131 89
all 10132
imp 10133 89
= 10020 9969
imp 10135 89
all 10136
imp 10137 89
+ 9969 1
= 10139 5
imp 10140 89
all 10141
imp 10142 89
imp 10143 10024
imp 10138 10144
+ 9986 5257
+ 10146 1
= 10147 17
imp 10148 89
all 10149
imp 10150 89
= 10147 5
imp 10152 89
all 10153
imp 10154 89
imp 113 10155
imp 10151 10156
all 10157
spec 130 10027 1347
spec 10158 486 10159
spec 10145 487 10160
* 478 173
+ 10162 1
= 10163 9954
imp 10164 89
all 10165
imp 10166 89
= 10006 10162
imp 10168 89
all 10169
imp 10170 89
* 2077 233
= 10020 10172
imp 10173 89
all 10174
imp 10175 89
+ 10172 1
= 10177 5
imp 10178 89
all 10179
imp 10180 89
imp 10181 10024
imp 10176 10182
* 475 6
spec 10158 10184 10159
spec 10183 486 10185
= 10027 10184
= 10005 1
imp 10188 10024
spec 115 10027 1347
spec 10189 10184 10190
= 1 10162
mulS 475 5
law 10193
refl 10184
law 10195
subst 10192 10184 10027 10194 10196
mp 10187 10191 10197
mp 10171 10186 10198
= 2061 478
imp 10200 89
all 10201
imp 10202 89
= 2078 2077
imp 10204 89
all 10205
imp 10206 89
* 2077 5
= 10177 10208
imp 10209 89
all 10210
imp 10211 89
imp 1375 10212
imp 10207 10213
= 5258 5257
imp 10215 89
all 10216
imp 10217 89
* 5257 17
+ 10219 1
* 5257 5
= 10220 10221
imp 10222 89
all 10223
imp 10224 89
imp 113 10225
imp 10218 10226
all 10227
+ 10100 1
= 10229 117
imp 10230 89
all 10231
imp 10232 89
* 10100 17
+ 10234 1
= 10235 153
imp 10236 89
all 10237
imp 10238 89
imp 113 10239
imp 10233 10240
all 10241
all 10242
spec 162 475 1347
spec 10243 475 10244
spec 10228 6 10245
spec 10214 1 10246
spec 97 475 1347
mp 10203 10247 10248
mp 191 10249 1347
mp 10167 10199 10250
mp 10134 10161 10251
= 487 487
spec 10128 17 1347
refl 487
law 10255
mp 10253 10254 10256
intro 10257
mp 10130 10252 10258
mp 10010 10125 10259
mp 9964 10004 10260
= 487 484
= 9955 1
imp 10263 9979
spec 115 487 1347
spec 10264 484 10265
= 1 9946
refl 484
law 10268
subst 10267 484 477 1347 10269
subst 10263 477 484 10270 1347
mp 10262 10266 10271
mp 9960 10261 10272
mp 9952 9953 10273
intro 10274
mp 191 10275 6869
intro 10276
dne 10277
intro 10278
intro 10279
intro 10280
gen 10281
gen 10282
gen 10283
gen 10284
gen 10285
gen 10286
mp 497 9944 10287
intro 10288
imp 361 89
spec 215 1 1347
spec 214 5 10291
imp 5293 8740
spec 211 5 1347
spec 10293 1 10294
mp 205 10295 1347
mp 209 10292 10296
spec 9457 1 9458
subst 361 1 5 1347 4420
mp 109 10298 10299
mp 113 1347 10300
intro 10301
mp 10290 10297 10302
intro 10303
gen 10304
gen 10305
mp 474 10289 10306
intro 10307
= 649 1349
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
= 3701 1636
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
spec 10320 1 1347
= 451 449
spec 10310 5 1347
+ 132 4162
= 1 10326
refl 449
law 10328
subst 10327 449 451 1347 10329
mp 10324 10325 10330
intro 10331
mp 10312 10323 10332
intro 10333
mp 10322 1347 10334
intro 10335
gen 10336
mp 454 1347 10337
intro 10338
dne 10339
mp 10315 1347 10340
intro 10341
gen 10342
mp 457 1347 10343
intro 10344
dne 10345
intro 10346
gen 10347
gen 10348
gen 10349
mp 471 10308 10350
intro 10351
+ 117 151
= 450 10353
imp 10354 89
all 10355
imp 10356 89
= 450 151
imp 10358 89
all 10359
imp 10360 89
= 571 5237
imp 10362 89
all 10363
imp 10364 89
= 571 132
imp 10366 89
all 10367
imp 10368 89
imp 10365 10369
imp 9011 10370
= 737 18
imp 10372 89
all 10373
imp 10374 89
= 737 17
imp 10376 89
all 10377
imp 10378 89
imp 10375 10379
imp 9052 10380
all 10381
spec 430 117 1347
spec 10382 17 10383
spec 10371 153 10384
= 153 153
spec 10359 5 1347
refl 153
law 10388
mp 10386 10387 10389
intro 10390
mp 10361 10385 10391
= 315 432
spec 10355 1 1347
= 448 1
= 1 10353
refl 432
law 10397
subst 10396 432 433 1347 10398
+ 0 448
= 1 10400
= 10400 1
+ 0 4230
spec 3 4230 1347
= 10400 2
spec 4771 1 4772
refl 433
law 10407
subst 10405 315 4230 10406 10408
subst 10402 10403 4230 10404 10409
subst 10401 433 4230 10410 10408
subst 10395 4230 433 10411 10406
subst 10395 433 432 10399 10412
mp 10393 10394 10413
intro 10414
mp 10357 10392 10415
mp 949 1347 10416
intro 10417
gen 10418
mp 436 1347 10419
intro 10420
dne 10421
mp 413 1347 10422
intro 10423
gen 10424
mp 439 1347 10425
intro 10426
dne 10427
intro 10428
gen 10429
gen 10430
mp 447 10352 10431
intro 10432
= 315 1176
imp 10434 89
all 10435
imp 10436 89
= 450 17
imp 10438 89
all 10439
imp 10440 89
= 450 18
imp 10442 89
all 10443
imp 10444 89
imp 10445 7511
imp 10441 10446
= 571 17
imp 10448 89
all 10449
imp 10450 89
= 571 18
imp 10452 89
all 10453
imp 10454 89
imp 10455 9011
imp 10451 10456
all 10457
spec 425 17 1347
spec 10458 1 10459
spec 10447 5 10460
mp 421 10461 1347
spec 1893 1 1894
subst 7511 8 13 10463 1347
mp 10437 10462 10464
intro 10465
intro 10466
gen 10467
gen 10468
gen 10469
mp 431 10433 10470
intro 10471
= 450 602
imp 10473 89
all 10474
= 571 117
imp 10476 89
all 10477
imp 10478 89
+ 3564 1
= 10480 132
imp 10481 89
all 10482
imp 10483 89
subst 313 17 0 1347 2164
spec 92 132 1347
subst 9052 0 17 10485 10486
intro 10487
= 118 0
imp 10489 89
all 10490
imp 10491 89
spec 408 17 1347
+ 0 132
= 6019 10494
imp 10495 89
all 10496
imp 10497 89
= 6022 4055
imp 10499 89
all 10500
imp 10501 89
= 133 0
imp 10503 89
all 10504
imp 10505 89
imp 10502 10506
+ 2054 1
= 10508 18
imp 10509 89
all 10510
imp 10511 89
imp 10512 9386
all 10513
spec 171 17 1347
spec 10514 0 10515
spec 10507 117 10516
= 10480 10494
imp 10518 89
all 10519
imp 10520 89
= 6019 3564
imp 10522 89
all 10523
imp 10524 89
= 8937 3581
imp 10526 89
all 10527
imp 10528 89
+ 3581 1
= 10530 5
imp 10531 89
all 10532
imp 10533 89
imp 10534 8949
imp 10529 10535
+ 0 117
spec 8963 602 8964
spec 10536 10537 10538
= 570 602
= 1696 1
imp 10541 8949
spec 115 570 1347
spec 10542 602 10543
refl 602
law 10545
subst 3664 602 570 6037 10546
mp 10540 10544 10547
mp 10525 10539 10548
= 133 10494
imp 10550 89
all 10551
imp 10552 89
= 10530 477
imp 10554 89
all 10555
imp 10556 89
imp 2050 10534
imp 10557 10558
+ 3677 1
= 10560 17
imp 10561 89
all 10562
imp 10563 89
= 10560 5
imp 10565 89
all 10566
imp 10567 89
imp 113 10568
imp 10564 10569
all 10570
spec 130 602 1347
spec 10571 117 10572
spec 10559 10537 10573
mp 10484 10574 1347
= 117 10537
imp 7652 2050
spec 115 117 1347
spec 10577 10537 10578
= 1 10494
spec 3 117 1347
refl 10537
law 10582
subst 10580 10537 117 10581 10583
mp 10576 10579 10584
mp 10553 10575 10585
mp 10521 10549 10586
mp 10498 10517 10587
mp 10492 10493 10588
mp 270 10488 10589
intro 10590
= 7647 132
imp 10592 89
all 10593
imp 10594 89
= 10480 568
imp 10596 89
all 10597
imp 10598 89
= 10530 3407
imp 10600 89
all 10601
imp 10602 89
+ 3407 1
= 10604 5
imp 10605 89
all 10606
imp 10607 89
imp 10608 10534
imp 10603 10609
spec 10571 450 10572
spec 10610 117 10611
= 602 450
= 3564 1
imp 10614 10534
spec 115 602 1347
spec 10615 450 10616
= 1 568
refl 450
law 10619
subst 10618 450 602 1347 10620
mp 10613 10617 10621
mp 10599 10612 10622
= 4163 132
imp 10624 89
all 10625
imp 10626 89
= 7647 4162
imp 10628 89
all 10629
imp 10630 89
= 10604 4719
imp 10632 89
all 10633
imp 10634 89
+ 4719 1
= 10636 5
imp 10637 89
all 10638
imp 10639 89
imp 10640 10608
imp 10635 10641
+ 5429 1
= 10643 17
imp 10644 89
all 10645
imp 10646 89
= 10643 5
imp 10648 89
all 10649
imp 10650 89
imp 113 10651
imp 10647 10652
all 10653
spec 130 450 1347
spec 10654 448 10655
spec 10642 117 10656
= 8355 734
imp 10658 89
all 10659
imp 10660 89
= 10604 735
imp 10662 89
all 10663
imp 10664 89
imp 113 10665
imp 10661 10666
= 8600 1195
imp 10668 89
all 10669
imp 10670 89
+ 3426 1
= 10672 1196
imp 10673 89
all 10674
imp 10675 89
imp 113 10676
imp 10671 10677
all 10678
= 8655 117
imp 10680 89
all 10681
imp 10682 89
+ 8313 1
= 10684 153
imp 10685 89
all 10686
imp 10687 89
imp 113 10688
imp 10683 10689
all 10690
all 10691
spec 162 132 1347
spec 10692 132 10693
spec 10679 1 10694
spec 10667 5 10695
spec 97 132 1347
mp 8980 10696 10697
mp 209 10698 10296
mp 10631 10657 10699
= 448 117
= 4162 1
imp 10702 10640
spec 115 448 1347
spec 10703 117 10704
mp 10701 10705 1347
mp 10627 10700 10706
mp 10595 10623 10707
mp 10484 10591 10708
mp 10479 1347 10709
intro 10710
= 737 132
imp 10712 89
all 10713
imp 10714 89
spec 10713 1 1347
= 1349 3564
= 6035 2161
= 735 132
imp 10718 10719
+ 1 3426
= 10721 13
= 3426 5
imp 10722 10723
all 10724
spec 46 571 1347
spec 10725 117 10726
spec 10720 132 10727
= 736 1
+ 4162 571
+ 4719 735
= 10731 1
* 477 25
* 734 140
= 10734 1
= 10734 737
refl 10733
law 10737
subst 10736 25 5 1347 10738
subst 10735 568 3564 1347 10739
= 1 10734
* 734 118
+ 4719 737
= 10742 10743
* 1195 8
+ 1196 1200
= 10745 10746
all 10747
spec 74 477 1347
spec 10748 17 10749
spec 10744 1 10750
subst 10741 10733 10730 10751 10738
subst 10732 10733 3564 10740 10752
= 736 6035
= 1 4719
refl 4162
law 10756
subst 10755 4162 132 1347 10757
refl 1349
law 10759
subst 10754 132 4162 10758 10760
subst 10729 10730 3564 10753 10761
mp 10717 10728 10762
mp 10476 10716 10763
intro 10764
mp 10715 1347 10765
intro 10766
gen 10767
mp 112 1347 10768
intro 10769
dne 10770
mp 10479 1347 10771
intro 10772
mp 205 10711 10773
intro 10774
dne 10775
mp 10479 1347 10776
intro 10777
gen 10778
mp 10475 1347 10779
intro 10780
dne 10781
mp 10441 1347 10782
intro 10783
gen 10784
mp 412 1347 10785
intro 10786
dne 10787
intro 10788
intro 10789
gen 10790
gen 10791
gen 10792
mp 426 10472 10793
intro 10794
spec 219 1 1347
spec 218 0 10796
mp 407 10797 1347
mp 102 10798 9401
intro 10799
gen 10800
mp 409 10795 10801
intro 10802
spec 6251 1 1347
subst 1505 389 5 1390 1557
mp 394 10804 10805
intro 10806
mp 6253 1347 10807
intro 10808
gen 10809
mp 392 1347 10810
intro 10811
dne 10812
intro 10813
mp 398 1347 10814
spec 890 1 1347
subst 6949 371 5 1347 1555
subst 519 371 389 1557 10817
mp 390 10816 10818
intro 10819
mp 892 1347 10820
intro 10821
gen 10822
mp 396 1347 10823
intro 10824
dne 10825
intro 10826
mp 399 10815 10827
intro 10828
gen 10829
mp 403 10803 10830
intro 10831
= 8 51
imp 10833 89
all 10834
imp 10835 89
spec 218 51 10796
spec 357 1 1347
spec 356 51 10838
mp 380 1347 1347
intro 10840
intro 10841
mp 382 1347 10842
intro 10843
dne 10844
spec 231 51 1347
mp 366 10845 10846
mp 370 1347 1347
intro 10848
intro 10849
mp 378 10847 10850
intro 10851
dne 10852
mp 370 10839 10853
mp 10836 10837 10854
mp 225 10855 9406
intro 10856
intro 10857
gen 10858
gen 10859
mp 388 10832 10860
intro 10861
+ 1890 1
= 10863 935
imp 10864 89
all 10865
imp 10866 89
= 6022 18
imp 10868 89
all 10869
imp 10870 89
imp 10871 8915
all 10872
spec 171 5 1347
spec 10873 1 10874
spec 169 51 10875
= 174 935
imp 10877 89
all 10878
imp 10879 89
= 10863 173
imp 10881 89
all 10882
imp 10883 89
+ 1076 1
= 10885 233
imp 10886 89
all 10887
imp 10888 89
= 10885 5
imp 10890 89
all 10891
imp 10892 89
imp 1375 10893
imp 10889 10894
+ 1257 1
= 10896 17
imp 10897 89
all 10898
imp 10899 89
= 10896 5
imp 10901 89
all 10902
imp 10903 89
imp 113 10904
imp 10900 10905
all 10906
spec 130 935 1347
spec 10907 6 10908
spec 10895 1471 10909
= 935 6
imp 6734 10893
spec 115 935 1347
spec 10912 6 10913
= 1 173
refl 6
law 10916
subst 10915 6 1528 6748 10917
subst 6734 1528 6 10918 1895
mp 10911 10914 10919
mp 10884 10910 10920
= 7 935
imp 10922 89
all 10923
imp 10924 89
imp 191 1375
imp 9740 10926
spec 8780 198 8781
spec 10927 1471 10928
mp 178 10929 1347
= 198 1471
= 6 1
imp 10932 191
spec 115 198 1347
spec 10933 1471 10934
= 1 935
refl 1471
law 10937
subst 10936 1471 221 1493 10938
= 935 1
s 6545
= 6735 198
add0 1
law 10943
refl 10941
law 10945
subst 10942 6545 1 10944 10946
addS 1 0
law 10948
subst 10940 10941 198 10947 10949
subst 10936 1471 198 10950 10938
subst 10932 1471 221 1493 10951
subst 10932 221 1471 10939 10952
mp 10931 10935 10953
mp 10925 10930 10954
mp 10880 10921 10955
mp 10867 10876 10956
intro 10957
gen 10958
gen 10959
mp 358 10862 10960
intro 10961
= 256 132
imp 10963 89
imp 255 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 225 10972
spec 268 5 1347
spec 10973 1 10974
mp 225 10975 9406
imp 327 89
all 10977
imp 10978 89
imp 4158 89
all 10980
imp 10981 89
spec 10980 1 1347
imp 286 4158
imp 517 4187
all 10985
imp 9519 4214
all 10987
all 10988
spec 331 117 1347
spec 10989 17 10990
spec 10986 5 10991
spec 10984 1 10992
mp 260 10993 1347
mp 327 10983 10994
intro 10995
mp 10982 1347 10996
intro 10997
gen 10998
mp 262 1347 10999
intro 11000
dne 11001
mp 10979 1347 11002
intro 11003
gen 11004
mp 265 10976 11005
intro 11006
dne 11007
mp 353 1347 11008
intro 11009
imp 196 3958
+ 59 17
= 11012 17
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 191 11017
imp 11018 89
imp 225 11019
imp 11020 89
imp 11011 11021
imp 11022 89
spec 351 5 1347
mp 11011 1347 4047
spec 7050 1 7051
mp 225 11026 1347
mp 7048 11027 9093
intro 11028
dne 11029
intro 11030
mp 11020 11025 11031
intro 11032
mp 11023 11024 11033
intro 11034
mp 353 1347 11035
intro 11036
mp 197 11010 11037
intro 11038
dne 11039
gen 11040
gen 11041
mp 355 10962 11042
intro 11043
spec 7050 17 7051
= 221 173
imp 11046 89
all 11047
imp 11048 89
imp 191 225
imp 11049 11050
spec 7197 198 7198
spec 11051 17 11052
spec 7205 1 7206
mp 102 11054 9401
mp 231 11053 11055
mp 259 1347 2829
intro 11057
dne 11058
mp 255 11056 11059
mp 276 11045 11060
mp 7846 11061 10485
intro 11062
dne 11063
intro 11064
mp 314 1347 11065
mp 255 1347 11059
spec 318 5 1347
mp 259 1347 9534
intro 11069
dne 11070
mp 257 11068 11071
intro 11072
mp 320 11067 11073
intro 11074
intro 11075
mp 324 11066 11076
intro 11077
intro 11078
gen 11079
gen 11080
gen 11081
gen 11082
mp 332 11044 11083
intro 11084
imp 4090 89
imp 517 89
all 11087
imp 11088 89
imp 1225 11089
imp 11090 89
imp 7303 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
spec 11094 5 1347
imp 286 9509
imp 517 4174
all 11099
imp 9519 4201
all 11101
all 11102
spec 297 117 1347
spec 11103 17 11104
spec 11100 5 11105
spec 11098 1 11106
mp 260 11107 1347
mp 293 11097 11108
intro 11109
mp 11096 1347 11110
intro 11111
gen 11112
mp 262 1347 11113
intro 11114
dne 11115
mp 11086 1347 11116
intro 11117
gen 11118
mp 265 10976 11119
intro 11120
dne 11121
mp 310 1347 11122
intro 11123
imp 196 7540
+ 7593 1
= 11126 17
imp 11127 89
imp 338 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 225 11133
imp 11134 89
imp 11125 11135
imp 11136 89
spec 308 0 1347
mp 11125 1347 7590
mp 11134 11139 11031
intro 11140
mp 11137 11138 11141
intro 11142
mp 310 1347 11143
intro 11144
mp 197 11124 11145
intro 11146
dne 11147
gen 11148
gen 11149
mp 312 11085 11150
intro 11151
mp 272 1347 11065
spec 287 1 1347
mp 260 11154 1347
intro 11155
intro 11156
mp 290 11153 11157
intro 11158
intro 11159
gen 11160
gen 11161
gen 11162
gen 11163
mp 298 11152 11164
intro 11165
spec 226 1 1347
mp 225 11167 1347
imp 4084 89
all 11169
imp 11170 89
imp 4097 89
all 11172
imp 11173 89
subst 333 5 198 1347 1389
+ 9760 5
= 11176 132
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 1367 11181
imp 11182 89
imp 11183 89
all 11184
spec 250 1 1347
spec 249 17 11186
= 7 475
imp 11188 89
all 11189
imp 11190 89
+ 9771 1
= 11192 477
imp 11193 89
imp 11191 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
= 7 478
imp 11203 89
all 11204
imp 11205 89
+ 483 1
= 11207 734
imp 11208 89
imp 11206 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
spec 11215 1 1347
imp 1371 11178
imp 11219 89
spec 11197 5 1347
mp 1371 1347 1347
mp 11177 11222 1347
intro 11223
mp 11220 11221 11224
intro 11225
mp 11199 11218 11226
intro 11227
mp 11217 1347 11228
intro 11229
gen 11230
mp 11179 1347 11231
intro 11232
dne 11233
intro 11234
mp 11180 1347 1347
intro 11236
intro 11237
mp 11182 1347 11238
intro 11239
dne 11240
mp 11180 11235 11241
intro 11242
mp 1367 1347 1347
intro 11244
intro 11245
mp 11182 1347 11246
intro 11247
dne 11248
mp 1367 11243 11249
intro 11250
mp 11183 11251 1347
mp 11202 1347 11252
intro 11253
gen 11254
mp 11185 11187 11255
intro 11256
dne 11257
subst 11174 198 5 11175 11258
mp 11171 1347 11259
intro 11260
gen 11261
mp 201 11168 11262
intro 11263
dne 11264
intro 11265
gen 11266
gen 11267
mp 269 11166 11268
intro 11269
= 239 173
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
imp 237 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 249 11280
all 11281
= 11176 0
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 1367 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
ind 249
+ 58 0
= 11294 0
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 231 11299
imp 11300 89
spec 11290 0 1347
spec 231 1 1347
mp 231 1347 11303
* 198 0
+ 11305 0
= 11306 0
spec 11296 0 1347
* 6 0
+ 11309 0
= 11310 1
mul0 198
law 11312
add0 11305
law 11314
subst 11311 11305 0 11313 11315
mp 11307 11308 11316
intro 11317
mp 11298 11304 11318
intro 11319
mp 11301 11302 11320
intro 11321
mp 11292 11293 11322
+ 486 5
= 11324 233
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
imp 11191 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
mp 243 1347 1347
intro 11335
intro 11336
mp 245 1347 11337
intro 11338
dne 11339
* 478 1
+ 11341 5
= 11342 475
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11206 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
= 6 233
imp 11353 89
s 173
+ 11355 1
= 11356 475
imp 11357 89
all 11358
imp 11359 89
+ 486 173
= 11361 233
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 11360 11366
imp 11367 89
spec 11350 6 1347
= 174 475
imp 11370 89
all 11371
imp 11372 89
imp 6732 89
s 233
+ 11375 1
= 11376 5
imp 11377 89
all 11378
imp 11379 89
imp 11374 11380
imp 1375 11381
spec 215 6 1347
spec 11382 233 11383
mp 11373 11384 1347
mp 11354 11385 1347
mp 11360 1347 11386
+ 238 6
= 11388 173
spec 11363 1 1347
+ 483 173
= 11391 1
s 239
+ 483 17
s 11394
= 11395 198
refl 11393
law 11397
subst 11396 239 17 1347 11398
addS 238 5
law 11400
subst 11392 11393 173 11399 11401
mp 11389 11390 11402
intro 11403
mp 11365 11387 11404
intro 11405
mp 11368 11369 11406
intro 11407
mp 11352 1347 11408
intro 11409
+ 486 0
= 11411 233
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 7188 11416
imp 11417 89
spec 11350 0 1347
spec 231 117 1347
mp 7188 1347 11420
* 233 198
+ 11422 0
= 11423 173
spec 11413 198 1347
+ 10184 0
= 11426 1
+ 238 233
= 10027 1
+ 64 1
+ 64 173
= 11430 11431
= 1 475
subst 10915 6 233 1347 10917
refl 233
law 11435
subst 11433 233 6 11434 11436
+ 58 6
refl 11438
law 11439
subst 11432 6 233 11437 11440
subst 11429 11388 173 11402 11441
mulS 233 1
law 11443
add0 11422
law 11445
subst 11427 11422 11428 11444 11446
subst 11427 11428 173 11442 11447
mp 11424 11425 11448
intro 11449
mp 11415 11421 11450
intro 11451
mp 11418 11419 11452
intro 11453
mp 11352 1347 11454
intro 11455
mp 11354 11410 11456
intro 11457
dne 11458
mp 11352 1347 11459
intro 11460
gen 11461
mp 242 11340 11462
intro 11463
dne 11464
intro 11465
mp 237 1347 1347
intro 11467
intro 11468
mp 245 1347 11469
intro 11470
dne 11471
mp 237 11466 11472
mp 11334 1347 11473
intro 11474
gen 11475
mp 248 1347 11476
intro 11477
dne 11478
intro 11479
gen 11480
mp 11282 11323 11481
gen 11482
mp 251 11270 11483
intro 11484
gen 11055
mp 232 11485 11486
intro 11487
spec 203 1 1347
mp 197 11489 11029
intro 11490
gen 11491
mp 227 11488 11492
intro 11493
spec 8780 1 8781
spec 1379 5 11495
imp 520 1375
imp 126 11497
spec 215 5 1347
spec 11498 1 11499
mp 113 11500 1347
mp 192 11501 1347
mp 191 11496 11502
mp 209 11503 1347
mp 8853 8854 11504
intro 11505
dne 11506
intro 11507
intro 11508
gen 11509
gen 11510
mp 220 11494 11511
intro 11512
mp 197 11489 1347
spec 971 1 1347
+ 475 5
= 11516 1
= 1 138
refl 140
law 11519
subst 11518 140 17 1347 11520
subst 313 17 140 11521 2164
= 11516 133
+ 51 6064
+ 117 198
+ 132 6
= 1 11526
= 11526 1
+ 117 221
+ 132 1528
= 11530 1
+ 51 118
+ 51 5237
= 11533 221
spec 4823 1 4824
refl 11532
law 11536
subst 11534 118 6064 11535 11537
+ 132 221
+ 51 133
= 11539 11540
+ 477 8
+ 5 2046
= 11542 11543
all 11544
spec 34 117 1347
spec 11545 51 11546
spec 11541 1 11547
subst 11531 11532 11524 11538 11548
= 11526 133
refl 11525
law 11551
subst 11550 198 221 10952 11552
subst 11528 11529 11524 11549 11553
subst 11527 11525 11524 11554 11552
+ 51 117
+ 11556 1
+ 51 132
+ 11558 5
= 11559 1
+ 11558 1
= 11561 11540
spec 1741 117 1742
spec 11562 1 11563
subst 11560 11532 11524 11538 11564
= 11516 13
= 475 1
spec 4823 51 4824
= 1 1257
= 1257 1
s 4126
s 9194
= 11572 198
refl 11571
law 11574
subst 11573 4126 117 4128 11575
addS 117 0
law 11577
subst 11570 11571 233 11576 11578
refl 1076
law 11580
subst 11569 1076 233 11579 11581
subst 11567 1076 11556 11568 11582
refl 498
law 11584
subst 11566 233 11556 11583 11585
subst 11517 11557 11524 11565 11586
subst 11517 11524 11525 11555 11587
subst 11523 198 5 11175 11588
subst 11517 140 17 11522 11589
mp 962 11515 11590
intro 11591
mp 973 1347 11592
intro 11593
gen 11594
mp 201 11514 11595
intro 11596
dne 11597
mp 965 1347 11598
intro 11599
= 117 118
subst 11601 0 1 9093 9099
subst 9085 25 5 1347 11602
mp 37 1347 11603
intro 11604
dne 11605
mp 965 1347 11606
intro 11607
mp 197 11600 11608
intro 11609
dne 11610
mp 965 1347 11611
intro 11612
gen 11613
mp 112 1347 11614
intro 11615
dne 11616
intro 11617
intro 11618
gen 11619
gen 11620
mp 216 11513 11621
intro 11622
imp 191 89
= 8 173
imp 11625 89
all 11626
imp 11627 89
imp 11624 11628
all 11629
imp 211 11630
all 11631
imp 102 89
imp 11633 407
all 11634
ind 211
mp 102 1347 9401
intro 11637
dne 11638
intro 11639
gen 11640
mp 11635 11636 11641
= 25 233
imp 11643 89
all 11644
imp 11645 89
= 8 475
imp 11647 89
all 11648
imp 11649 89
spec 179 17 1384
imp 8771 89
imp 11652 9749
spec 11653 1 1347
imp 8771 9708
spec 180 17 1347
spec 11655 1 11656
mp 126 11657 1347
subst 7192 198 5 11175 11658
mp 965 1347 11659
intro 11660
mp 5293 11654 11661
mp 8740 11651 11662
subst 11650 198 5 11175 11663
mp 11646 1347 11664
intro 11665
gen 11666
mp 201 11514 11667
intro 11668
dne 11669
mp 11628 1347 11670
intro 11671
= 8 233
imp 11673 89
all 11674
imp 11675 89
spec 102 6 1347
subst 11676 0 1 9093 11677
mp 11628 1347 11678
intro 11679
mp 197 11672 11680
intro 11681
dne 11682
intro 11683
gen 11684
intro 11685
gen 11686
mp 11632 11642 11687
mp 212 11623 11688
intro 11689
= 198 0
imp 11691 89
= 6 198
imp 11693 89
all 11694
imp 11695 89
imp 11692 11696
imp 203 11697
all 11698
imp 7540 89
= 0 198
imp 11701 89
all 11702
imp 11703 89
imp 11700 11704
ind 203
mp 7540 1347 7589
intro 11707
dne 11708
intro 11709
mp 11705 11706 11710
= 198 198
spec 11694 1 1347
refl 198
law 11714
mp 11712 11713 11715
intro 11716
intro 11717
intro 11718
gen 11719
mp 11699 11711 11720
mp 204 11690 11721
intro 11722
mp 191 11496 1347
spec 115 1 1347
spec 114 5 11725
mp 361 11726 8185
mp 209 11724 11727
mp 8853 8854 11728
intro 11729
intro 11730
gen 11731
gen 11732
mp 195 11723 11733
intro 11734
nz 1
law 11736
+ 5 198
= 11738 1415
+ 1 6
= 11740 6545
= 6 0
imp 11741 11742
+ 1 173
= 11744 13
= 173 5
imp 11745 11746
all 11747
spec 46 198 1347
spec 11748 0 11749
spec 11743 5 11750
+ 17 6
= 11752 1
+ 173 5
= 11754 1
subst 11755 5 1415 9173 1347
= 1 11754
+ 6674 5
= 11758 1
+ 51 18
= 11760 221
refl 1486
law 11762
subst 11761 8 13 10463 11763
spec 6688 1 6689
subst 11759 1486 1730 11764 11765
= 11754 13
refl 7
law 11768
subst 11767 6 1528 6748 11769
subst 11755 1739 1730 11766 11770
subst 11757 7 1730 11771 11769
+ 17 1528
= 11773 1
spec 1946 1 1947
subst 11774 1486 1730 11764 11775
= 11752 25
refl 11738
law 11778
subst 11777 198 221 10952 11779
subst 11753 1485 1730 11776 11780
subst 11753 1730 7 11772 11781
subst 11753 7 1415 11756 11782
mp 11739 11751 11783
mp 11691 11737 11784
mp 89 1347 11785
intro 11786
gen 11787
mp 184 1347 11788
intro 11789
dne 11790
intro 11791
gen 11792
mp 187 11735 11793
intro 11794
spec 9738 1 1347
= 5213 198
subst 333 5 25 9071 1389
= 5213 1
+ 51 42
s 25
= 1 5214
= 5214 1
+ 42 51
+ 629 51
= 11805 1
+ 1 6674
spec 1487 17 1489
+ 1 1890
+ 5 1076
= 11810 8
spec 8400 51 8401
refl 11809
law 11813
subst 11811 1890 6674 11812 11814
= 8855 1935
spec 22 17 1499
spec 11816 51 11817
subst 11806 11809 11807 11815 11818
subst 11806 11807 11800 11808 11819
s 42
= 1 11805
+ 42 0
s 11823
+ 629 0
s 11825
= 11826 198
add0 42
law 11828
refl 11824
law 11830
subst 11827 11823 42 11829 11831
addS 42 0
law 11833
subst 11806 11824 11821 11832 11834
refl 11804
law 11836
subst 11822 11804 11821 11835 11837
= 5214 198
refl 11801
law 11840
subst 11839 25 42 8402 11841
subst 11803 11821 11804 11838 11842
subst 11803 11804 11800 11820 11843
subst 11802 11801 11800 11844 11841
+ 11556 5
= 11846 1
+ 51 140
= 11848 221
refl 1945
law 11850
subst 11849 25 42 8402 11851
= 11557 11532
spec 1741 17 1742
spec 11853 1 11854
subst 11847 1945 11800 11852 11855
= 5213 13
= 233 1
= 1 1076
= 1076 1
= 11571 198
refl 6737
law 11862
subst 11861 6736 17 8205 11863
addS 17 0
law 11865
subst 11860 6737 173 11864 11866
refl 1890
law 11868
subst 11859 1890 173 11867 11869
subst 11858 1890 6674 11812 11870
refl 174
law 11872
subst 11857 173 6674 11871 11873
subst 11799 6687 11800 11856 11874
subst 11799 11800 11801 11845 11875
subst 11797 25 5 11798 11876
mp 175 11796 11877
intro 11878
mp 9740 1347 11879
intro 11880
gen 11881
mp 112 1347 11882
intro 11883
dne 11884
intro 11885
gen 11886
gen 11887
mp 181 11795 11888
intro 11889
spec 135 1 1347
+ 118 5
= 11892 18
= 6022 118
= 5237 117
imp 11894 11895
= 8981 8
= 2066 5
imp 11897 11898
all 11899
spec 40 118 1347
spec 11900 17 11901
spec 11896 5 11902
+ 5237 17
= 11904 1
+ 1 629
+ 138 5
= 1 11907
= 11907 1
+ 567 5
= 11910 1
+ 5 6064
spec 32 117 1939
+ 17 5237
= 11914 25
refl 1935
law 11916
subst 11915 118 6064 11535 11917
+ 17 133
= 8864 11919
spec 2223 117 2224
spec 11920 1 11921
subst 11911 1935 11912 11918 11922
subst 11911 11912 11906 11913 11923
= 11907 13
refl 164
law 11926
subst 11925 140 629 8690 11927
subst 11909 8855 11906 11924 11928
subst 11908 164 11906 11929 11927
+ 6064 5
+ 8745 17
= 11932 1
+ 1 140
+ 5 138
= 11935 8
refl 11934
law 11937
subst 11936 140 629 8690 11938
+ 8745 1
= 11940 6006
spec 22 117 1499
spec 11941 5 11942
subst 11933 11934 11906 11939 11943
= 11904 42
refl 11892
law 11946
subst 11945 118 6064 11535 11947
subst 11905 11931 11906 11944 11948
subst 11905 11906 164 11930 11949
subst 11905 164 18 1347 11950
mp 11893 11903 11951
mp 119 11891 11952
intro 11953
mp 137 1347 11954
intro 11955
gen 11956
mp 167 1347 11957
intro 11958
dne 11959
intro 11960
gen 11961
gen 11962
gen 11963
mp 172 11890 11964
intro 11965
+ 4654 1
= 11967 151
imp 11968 89
all 11969
imp 11970 89
+ 4664 1
= 11972 4654
imp 11973 89
all 11974
imp 11975 89
+ 4715 450
+ 4654 11977
= 11978 151
spec 11974 11977 1347
+ 4842 64
+ 4664 11981
= 11982 4230
= 1 2083
refl 2054
law 11985
subst 11984 2054 132 1347 11986
subst 4175 132 2054 11987 9865
* 2083 5
+ 4842 11989
+ 4664 11990
* 2083 1
= 11991 11992
= 1 5237
refl 118
law 11995
subst 11994 118 17 1347 11996
subst 313 17 118 11997 2164
= 11991 1
+ 4715 4922
+ 4729 12000
+ 64 12001
* 2054 118
* 2083 5237
= 1 12004
= 12004 1
* 8752 6064
+ 17 734
* 12008 8745
= 12009 1
+ 64 4715
+ 4729 4922
+ 12011 12012
+ 4932 4842
* 132 734
+ 4731 12015
+ 12014 12016
= 12017 1
+ 4715 12012
+ 64 12019
+ 4842 12016
+ 4932 12021
+ 4932 1
= 12022 12023
+ 4842 6001
+ 4842 1
+ 4731 12026
= 12025 12027
+ 4922 8
+ 5 4923
= 12029 12030
all 12031
spec 34 4715 1347
spec 12032 4729 12033
spec 12028 4922 12034
refl 12020
law 12036
subst 12024 12019 12001 12035 12037
+ 12014 1
+ 4932 12026
= 12039 12040
+ 4698 5
+ 12042 1
+ 4698 8
= 12043 12044
all 12045
spec 23 64 1347
spec 12046 4715 12047
spec 12041 12012 12048
subst 12018 12020 12002 12038 12049
* 5 6064
* 477 6064
+ 12051 12052
* 17 8745
* 734 8745
+ 12054 12055
= 12056 1
+ 12011 12052
+ 12014 12055
= 12059 12039
= 12055 1
+ 571 4654
+ 735 4664
= 12063 1
+ 4729 4654
+ 4731 4664
= 12066 6001
spec 4723 117 4724
refl 12065
law 12069
subst 12067 4654 4922 12068 12070
+ 1 4664
= 12063 12072
refl 12062
law 12074
subst 12073 571 4729 4741 12075
subst 12064 12065 12012 12071 12076
* 734 8
+ 735 737
= 12078 12079
spec 10748 1 10749
spec 12080 117 12081
subst 12061 12062 12012 12077 12082
refl 12058
law 12084
subst 12060 12052 12012 12083 12085
+ 1 12055
= 12056 12087
= 12054 1
+ 59 4715
+ 69 4842
+ 1 4842
= 12091 12092
= 70 2250
spec 66 5 1347
spec 12094 1 12095
refl 12090
law 12097
subst 12093 59 64 12096 12098
spec 1791 1 1792
spec 72 117 12100
subst 12089 12090 12011 12099 12101
refl 12053
law 12103
subst 12088 12051 12011 12102 12104
subst 12057 12058 12013 12086 12105
* 12008 1
+ 70 737
= 12107 12108
* 140 1
+ 315 59
= 12110 12111
all 12112
spec 80 5 1347
spec 12113 477 12114
spec 12109 6064 12115
subst 12010 12053 12013 12106 12116
subst 12010 12013 12002 12050 12117
* 8752 118
* 12008 5237
= 12120 12107
refl 12119
law 12122
subst 12121 118 6064 11535 12123
* 1 5237
= 12004 12125
spec 8471 5 8472
refl 12003
law 12128
subst 12126 2054 8752 12127 12129
subst 12006 12119 12007 12124 12130
subst 12006 12007 12002 12118 12131
subst 12005 12003 12002 12132 12129
+ 4729 4715
+ 64 12134
+ 4922 12135
+ 4731 4842
+ 4932 12137
+ 12015 12138
= 12139 1
+ 4922 12134
+ 64 12141
+ 12015 12137
+ 4932 12143
= 12144 12023
= 12143 1
+ 4922 4715
+ 4729 12147
+ 12015 4842
+ 4731 12149
= 12150 6001
+ 12015 1
+ 1 12015
= 12152 12153
spec 15 4922 1347
spec 12154 4715 12155
refl 12148
law 12157
subst 12151 12147 12000 12156 12158
+ 12015 6001
+ 4731 12152
= 12160 12161
* 477 1195
+ 12163 8
+ 12163 1
+ 5 12165
= 12164 12166
all 12167
spec 34 4922 1347
spec 12168 4729 12169
spec 12162 4715 12170
subst 12146 12148 12001 12159 12171
refl 12142
law 12173
subst 12145 12141 12001 12172 12174
+ 12015 12023
+ 4932 12152
= 12176 12177
spec 12168 64 12169
spec 12178 12134 12179
subst 12140 12142 12002 12175 12180
* 2054 1
+ 4715 12182
+ 4922 12183
+ 12015 11990
= 12185 12152
= 11990 1
+ 64 4729
+ 4715 12188
+ 4932 4731
+ 4842 12190
= 12191 1
+ 4715 4729
+ 64 12193
+ 4842 4731
+ 4932 12195
= 12196 12023
= 12026 12092
spec 15 4715 1347
spec 12198 4729 12199
refl 12194
law 12201
subst 12197 12193 12134 12200 12202
+ 4842 12023
= 12204 12040
spec 12032 64 12033
spec 12205 4729 12206
subst 12192 12194 12135 12203 12207
= 11990 12026
= 11989 1
* 8752 1
* 12008 5
= 12212 1
+ 59 571
+ 69 735
= 12215 1
+ 64 571
+ 4932 735
= 12218 12023
refl 12217
law 12220
subst 12219 571 4729 4741 12221
= 12215 6035
refl 12214
law 12224
subst 12223 59 64 12096 12225
subst 12216 12217 12188 12222 12226
spec 12109 1 12115
subst 12213 12214 12188 12227 12228
= 11989 64
refl 12182
law 12231
subst 12230 2054 8752 12127 12232
subst 12210 12211 12188 12229 12233
refl 12183
law 12235
subst 12209 12182 12188 12234 12236
subst 12187 12189 12135 12208 12237
refl 12184
law 12239
subst 12186 12183 12135 12238 12240
+ 1 11990
= 11991 12242
+ 4654 12183
refl 12244
law 12245
subst 12243 4654 4922 12068 12246
subst 11999 12184 12136 12241 12247
subst 11999 12136 12002 12181 12248
subst 11999 12002 12003 12133 12249
subst 11993 118 17 11998 12250
subst 11983 2054 132 11988 12251
mp 11979 11980 12252
intro 12253
mp 11976 1347 12254
intro 12255
gen 12256
mp 121 1347 12257
intro 12258
dne 12259
mp 11971 1347 12260
intro 12261
gen 12262
mp 136 1347 12263
intro 12264
dne 12265
intro 12266
intro 12267
gen 12268
gen 12269
gen 12270
gen 12271
mp 163 11966 12272
intro 12273
+ 1002 1
= 12275 138
imp 12276 89
all 12277
imp 12278 89
+ 5009 1
= 12280 1002
imp 12281 89
all 12282
imp 12283 89
+ 1002 8
= 12285 138
spec 12282 8 1347
+ 5009 18
= 12288 6064
= 12288 8993
= 12288 1
+ 5 6104
+ 1 12292
+ 2054 118
+ 2083 5237
= 1 12295
= 12295 1
+ 8752 6064
+ 12008 8745
= 12299 1
+ 1 6104
+ 5 12301
spec 32 6104 1939
+ 477 6064
+ 5 12304
+ 734 8745
+ 17 12306
= 12307 25
= 12306 1
+ 1 1002
+ 5 5009
= 12311 8
spec 8471 117 8472
refl 12310
law 12314
subst 12312 1002 6104 12313 12315
+ 1195 8
+ 5 8600
= 12317 12318
all 12319
spec 34 477 1347
spec 12320 1 12321
spec 8357 117 12322
subst 12309 12310 12301 12316 12323
refl 12305
law 12325
subst 12308 12304 12301 12324 12326
+ 12008 1
+ 17 8355
= 12328 12329
spec 2223 477 2224
spec 12330 6064 12331
subst 12300 12305 12302 12327 12332
subst 12300 12302 12293 12303 12333
+ 8752 118
+ 12008 5237
= 12336 12328
refl 12335
law 12338
subst 12337 118 6064 11535 12339
+ 1 5237
= 12295 12341
refl 12294
law 12343
subst 12342 2054 8752 12127 12344
subst 12297 12335 12298 12340 12345
subst 12297 12298 12293 12334 12346
subst 12296 12294 12293 12347 12344
+ 6104 13
+ 9283 1176
= 12350 1
+ 1 8752
+ 117 12352
+ 5 12008
+ 132 12354
= 12355 1
+ 117 8752
+ 1 12357
+ 132 12008
+ 5 12359
= 12360 8
+ 132 25
= 12362 11919
spec 11545 5 11546
spec 12363 477 12364
refl 12358
law 12366
subst 12361 12357 12292 12365 12367
spec 11545 1 11546
spec 6007 8752 12369
subst 12356 12358 12293 12368 12370
+ 477 13
+ 117 12372
+ 734 1176
+ 132 12374
= 12375 133
= 12374 1
+ 1 2054
+ 5 2083
= 12379 8
refl 12378
law 12381
subst 12380 2054 8752 12127 12382
spec 8357 5 12322
subst 12377 12378 12352 12383 12384
refl 12373
law 12386
subst 12376 12372 12352 12385 12387
+ 9283 1
+ 132 8355
= 12389 12390
= 10508 11542
all 12392
spec 23 117 1347
spec 12393 477 12394
spec 12391 13 12395
subst 12351 12373 12353 12388 12396
subst 12351 12353 12293 12371 12397
+ 6104 8
+ 9283 18
= 12400 12389
refl 12399
law 12402
subst 12401 8 13 10463 12403
+ 1 18
= 12288 12405
refl 12285
law 12407
subst 12406 1002 6104 12313 12408
subst 12291 12399 12349 12404 12409
subst 12291 12349 12293 12398 12410
subst 12291 12293 12294 12348 12411
subst 12290 118 17 11998 12412
subst 12289 2054 132 11988 12413
mp 12286 12287 12414
intro 12415
mp 12284 1347 12416
intro 12417
gen 12418
mp 121 1347 12419
intro 12420
dne 12421
mp 12279 1347 12422
intro 12423
gen 12424
mp 136 1347 12425
intro 12426
dne 12427
intro 12428
intro 12429
gen 12430
gen 12431
gen 12432
gen 12433
mp 150 12274 12434
intro 12435
= 6005 17
spec 5362 8 1347
+ 477 18
= 12439 1
= 12439 13
= 1 2066
refl 5237
law 12443
subst 12442 5237 117 1347 12444
subst 2168 117 5237 12445 2170
+ 1 8745
+ 2066 5
= 1 12448
= 12448 1
+ 3727 5
= 12451 1
+ 5 2161
spec 32 132 1939
+ 17 2054
= 12455 25
spec 4909 1 4910
refl 6006
law 12458
subst 12456 133 2161 12457 12459
+ 17 2046
= 8876 12461
spec 2223 132 2224
spec 12462 1 12463
subst 12452 6006 12453 12460 12464
subst 12452 12453 12447 12454 12465
= 12448 13
spec 4909 5 4910
refl 6022
law 12469
subst 12467 5237 8745 12468 12470
subst 12450 11940 12447 12466 12471
subst 12449 6022 12447 12472 12470
+ 132 13
+ 477 1176
= 12475 1
+ 5 2066
= 12477 8
refl 12341
law 12479
subst 12478 5237 8745 12468 12480
spec 8358 1 8359
spec 11544 5 12482
subst 12476 12341 12447 12481 12483
= 12439 2046
refl 6005
law 12486
subst 12485 8 13 10463 12487
subst 12440 12474 12447 12484 12488
subst 12440 12447 6022 12473 12489
subst 12441 5237 117 12446 12490
subst 12440 118 17 11998 12491
mp 12437 12438 12492
intro 12493
mp 5364 1347 12494
intro 12495
gen 12496
mp 121 1347 12497
intro 12498
dne 12499
mp 8915 1347 12500
intro 12501
gen 12502
mp 121 1347 12503
intro 12504
dne 12505
intro 12506
intro 12507
gen 12508
gen 12509
gen 12510
mp 131 12436 12511
intro 12512
= 1415 1
spec 111 0 1347
= 6736 1
subst 12516 5 1 1347 1417
mp 12514 12515 12517
intro 12518
intro 12519
gen 12520
gen 12521
mp 116 12513 12522
intro 12523
= 1471 198
spec 105 51 1347
= 1 6
subst 12527 198 221 10952 11715
subst 10940 221 198 12528 1493
mp 12525 12526 12529
intro 12530
gen 12531
mp 108 12524 12532
intro 12533
spec 100 1 1347
mp 3 12535 9542
intro 12536
gen 12537
mp 103 12534 12538
intro 12539
= 6545 1
spec 95 0 1347
mp 12541 12542 10944
intro 12543
gen 12544
mp 98 12540 12545
intro 12546
* 1 0
= 12548 0
spec 90 0 1347
mul0 1
law 12551
mp 12549 12550 12552
intro 12553
gen 12554
mp 93 12547 12555
intro 12556
* 69 198
* 5 198
* 17 12559
= 12558 12560
imp 84 12561
all 12562
* 59 0
* 5 12548
= 12564 12565
ind 84
* 69 0
= 12568 1
= 1405 70
= 1 7593
refl 12548
law 12572
subst 12571 12548 0 12552 12573
refl 7593
law 12575
subst 12570 0 12548 12574 12576
= 1 1405
subst 12578 7593 0 7604 12576
subst 7048 7593 12565 12577 12579
mul0 59
law 12581
subst 12569 0 12565 12580 12582
mp 12566 12567 12583
* 281 6
= 12585 1
+ 82 69
* 281 5
+ 12588 281
= 12589 1
+ 83 69
* 117 69
+ 12592 281
= 12593 1
+ 59 5
* 17 12595
+ 69 17
* 117 12597
= 12598 315
* 17 6
= 1 12600
mulS 5 1
law 12602
refl 12559
law 12604
subst 12601 12559 12595 12603 12605
refl 12596
law 12607
subst 12599 12595 12559 12606 12608
= 1 12598
* 117 256
+ 12592 315
= 12611 12612
* 132 8
+ 448 450
= 12614 12615
all 12616
spec 74 17 1347
spec 12617 59 12618
spec 12613 5 12619
subst 12610 12596 12591 12620 12608
subst 12594 12596 12560 12609 12621
+ 1 281
= 12589 12623
refl 12587
law 12625
subst 12624 82 83 1347 12626
subst 12590 12591 12560 12622 12627
mulS 69 1
law 12629
subst 12586 12587 12560 12628 12630
intro 12631
gen 12632
mp 12563 12584 12633
gen 12634
gen 12635
mp 87 12557 12636
intro 12637
* 602 5
= 12639 1
* 1 18
* 5 602
= 12642 1
+ 2250 64
+ 4715 4932
= 12645 1
+ 70 64
+ 153 4932
= 12648 4077
spec 66 1 1347
spec 65 5 12650
refl 12647
law 12652
subst 12649 64 59 12651 12653
+ 1 4932
= 12645 12655
spec 65 17 12650
refl 12644
law 12658
subst 12656 2250 70 12657 12659
subst 12646 12647 77 12654 12660
* 5 118
+ 4715 59
= 12662 12663
spec 73 17 1819
spec 12664 5 12665
subst 12643 12644 77 12661 12666
* 602 1
* 1 602
= 12668 12669
spec 66 18 1347
spec 12670 1 12671
subst 12640 12641 77 12667 12672
gen 12673
gen 12674
gen 12675
mp 81 12638 12676
intro 12677
* 17 11738
* 17 198
+ 69 12680
= 12679 12681
imp 72 12682
all 12683
* 5 6545
+ 59 7593
= 12685 12686
ind 72
* 17 1415
= 12689 1
= 69 1
+ 59 0
+ 69 0
= 12693 256
refl 12692
law 12695
subst 12694 0 7593 12579 12696
= 1 12693
add0 59
law 12699
subst 12698 12692 59 12700 12696
subst 12691 12692 12686 12697 12701
= 12689 70
refl 12685
law 12704
subst 12703 6545 1 10944 12705
subst 12690 59 12686 12702 12706
mp 12687 12688 12707
* 117 11752
= 12709 1
* 17 9
s 18
* 117 12712
= 12713 1
+ 68 17
* 117 18
+ 12716 117
= 12717 1
+ 71 17
+ 281 153
+ 12720 117
= 12721 1
+ 70 17
+ 69 12723
+ 153 117
+ 281 12725
= 12726 282
* 117 6
= 1 12728
mulS 17 1
law 12730
refl 12680
law 12732
subst 12729 12680 12723 12731 12733
refl 12724
law 12735
subst 12727 12723 12680 12734 12736
+ 12720 1
+ 281 4077
= 12738 12739
+ 9586 1
+ 503 8
= 12741 12742
all 12743
spec 23 69 1347
spec 12744 70 12745
spec 12740 17 12746
subst 12722 12724 12681 12737 12747
= 12717 6064
refl 12715
law 12750
subst 12749 68 71 1347 12751
subst 12718 12719 12681 12748 12752
mulS 17 8
law 12754
subst 12714 12715 12681 12753 12755
= 12709 315
addS 5 1
law 12758
refl 12679
law 12760
subst 12757 11738 9 12759 12761
subst 12710 12711 12681 12756 12762
intro 12763
gen 12764
mp 12684 12708 12765
gen 12766
gen 12767
mp 75 12678 12768
intro 12769
* 198 5
= 12559 12771
imp 65 12772
all 12773
= 12548 48
ind 65
= 7593 1
= 1 681
refl 48
law 12779
subst 12778 48 0 8207 12780
subst 12777 0 48 12781 12552
mp 12775 12776 12782
= 12600 1
= 12597 1
+ 64 5
* 6 17
= 1 12787
spec 62 1 1347
spec 61 5 12789
refl 12771
law 12791
subst 12788 12771 12786 12790 12792
= 12597 42
refl 12595
law 12795
subst 12794 59 64 1347 12796
subst 12785 12786 12771 12793 12797
subst 12784 12595 12771 12798 12603
intro 12799
gen 12800
mp 12774 12783 12801
gen 12802
mp 67 12770 12803
intro 12804
* 6 198
+ 12559 198
= 12806 12807
imp 61 12808
all 12809
+ 12548 0
= 11305 12811
ind 61
= 11309 1
= 1 7594
add0 12548
law 12816
refl 12811
law 12818
subst 12815 12811 12548 12817 12819
subst 7048 12548 12811 12820 12574
subst 12814 0 12811 12821 11313
mp 12812 12813 12822
* 173 6
= 12824 1
+ 9757 173
= 12826 1
+ 60 6
+ 69 5
+ 12829 173
= 12830 1
+ 60 5
s 12832
+ 12829 17
s 12834
= 12835 1
+ 12595 1
s 12837
+ 12597 5
s 12839
= 12840 1
+ 12595 198
+ 12597 6
= 12843 11740
refl 12842
law 12845
subst 12844 12595 12559 12606 12846
= 1 12843
addS 12595 1
law 12849
subst 12848 12842 12838 12850 12846
subst 12841 12842 12807 12847 12851
= 12835 198
+ 12829 1
+ 256 5
= 12854 12855
+ 9540 1
+ 282 5
= 12857 12858
all 12859
spec 29 59 1347
spec 12860 1 12861
spec 12856 5 12862
refl 12833
law 12864
subst 12853 12832 12837 12863 12865
subst 12836 12838 12807 12852 12866
addS 60 5
law 12868
subst 12831 12833 12807 12867 12869
= 12826 11744
subst 12871 58 60 1347 11440
subst 12827 12828 12807 12870 12872
mulS 6 1
law 12874
subst 12825 11438 12807 12873 12875
intro 12876
gen 12877
mp 12810 12823 12878
gen 12879
mp 63 12805 12880
intro 12881
* 51 198
= 12883 198
imp 56 12884
all 12885
* 51 0
= 12887 0
ind 56
mul0 51
law 12890
mp 12888 12889 12891
* 51 6
= 12893 1
+ 55 51
+ 1511 51
= 12896 1
+ 55 0
s 12898
+ 1511 0
s 12900
= 12901 1
s 55
s 1511
= 12904 198
refl 12903
law 12906
subst 12905 55 1 1347 12907
= 12901 198
add0 55
law 12910
refl 12899
law 12912
subst 12909 12898 55 12911 12913
subst 12902 12903 198 12908 12914
addS 55 0
law 12916
subst 12897 12899 198 12915 12917
mulS 51 1
law 12919
subst 12894 12895 198 12918 12920
intro 12921
gen 12922
mp 12886 12892 12923
mp 57 12882 12924
intro 12925
= 1767 1
+ 12548 1
+ 7593 5
= 12929 1
= 12929 13
refl 12928
law 12932
subst 12931 12548 0 12552 12933
subst 12930 2 1 9542 12934
mulS 1 0
law 12936
subst 12927 12928 1 12935 12937
gen 12938
mp 54 12926 12939
intro 12940
* 0 198
= 12942 0
imp 49 12943
all 12944
* 0 0
= 12946 0
ind 49
mul0 0
law 12949
mp 12947 12948 12950
* 0 6
= 12952 1
+ 48 0
+ 681 0
= 12955 1
add0 48
law 12957
subst 12956 48 0 1347 12958
mulS 0 1
law 12960
subst 12953 12954 0 12959 12961
intro 12962
gen 12963
mp 12945 12951 12964
mp 50 12941 12965
intro 12966
= 118 25
imp 12968 7632
= 133 8
imp 12970 7698
all 12971
spec 40 17 1347
spec 12972 5 12973
spec 12969 1 12974
= 629 1
spec 14 5 1492
subst 12976 13 8 12977 1347
subst 9078 42 8 12978 8402
mp 36 12975 12979
intro 12980
gen 12981
gen 12982
gen 12983
mp 47 12967 12984
intro 12985
+ 17 198
= 12987 11738
imp 12988 37
imp 38 12989
all 12990
= 1415 6545
imp 12992 109
ind 38
subst 12516 6545 1 10944 1347
subst 519 1415 1 12995 9173
intro 12996
mp 12993 12994 12997
= 11801 9
inj 25 8
law 13000
+ 117 6
= 13002 1
subst 13003 11738 9 12759 1347
= 1 13002
addS 17 1
law 13006
refl 12987
law 13008
subst 13005 12987 11801 13007 13009
subst 11803 12987 9 13004 13010
mp 12999 13001 13011
mp 36 1347 13012
intro 13013
intro 13014
gen 13015
mp 12991 12998 13016
gen 13017
gen 13018
mp 41 12986 13019
intro 13020
+ 117 18
= 13022 1
+ 602 5
= 13024 1
+ 17 118
= 619 13026
spec 2223 17 2224
spec 13027 1 13028
= 13024 13
refl 19
law 13031
subst 13030 18 1176 8836 13032
subst 13025 1899 31 13029 13033
= 1 13024
+ 602 1
+ 117 25
= 13036 13037
spec 6024 5 6025
spec 13038 1 13039
subst 13035 19 20 13040 13032
subst 13023 19 31 13034 13041
gen 13042
gen 13043
gen 13044
mp 35 13021 13045
intro 13046
+ 17 13
+ 140 17
= 1 13049
spec 6024 1 6025
spec 2222 5 13051
refl 26
law 13053
subst 13050 26 13048 13052 13054
= 13022 118
refl 20
law 13057
subst 13056 8 13 10463 13058
subst 13023 13048 26 13055 13059
subst 13025 20 26 13060 13040
gen 13061
gen 13062
gen 13063
mp 30 13047 13064
intro 13065
+ 18 198
+ 17 11738
= 13067 13068
imp 21 13069
all 13070
+ 8 0
+ 5 6545
= 13072 13073
ind 21
+ 18 0
= 13076 1
= 18 25
= 1 1415
refl 6545
law 13080
subst 13079 6545 1 10944 13081
subst 13078 1 6545 13082 9175
add0 8
law 13084
subst 13077 8 13073 13083 13085
mp 13074 13075 13086
+ 602 6
= 13088 1
s 19
s 13024
= 13091 1
s 20
s 13022
= 13094 1
+ 17 9
+ 117 12712
= 13097 118
= 1 11752
subst 13099 11738 9 12759 11779
refl 13096
law 13101
subst 13098 9 11738 13100 13102
= 1 13097
addS 17 8
law 13105
subst 13104 13096 13093 13106 13102
subst 13095 13096 13068 13103 13107
= 13091 198
refl 13090
law 13110
subst 13109 19 20 1347 13111
subst 13092 13093 13068 13108 13112
addS 18 1
law 13114
subst 13089 13090 13068 13113 13115
intro 13116
gen 13117
mp 13071 13087 13118
gen 13119
gen 13120
mp 24 13066 13121
intro 13122
+ 198 5
= 11738 13124
imp 14 13125
all 13126
= 6545 2
ind 14
= 1 4055
refl 2
law 13131
subst 13130 2 1 9542 13132
subst 12514 1 2 13133 10944
mp 13128 13129 13134
= 12712 1
s 13
+ 6 17
= 1 13138
spec 11 1 1347
spec 10 5 13140
refl 13124
law 13142
subst 13139 13124 13137 13141 13143
= 12712 198
refl 9
law 13146
subst 13145 8 13 1347 13147
subst 13136 13137 13124 13144 13148
subst 11753 9 13124 13149 12759
intro 13150
gen 13151
mp 13127 13135 13152
gen 13153
mp 16 13123 13154
intro 13155
+ 6 198
s 11738
= 13157 13158
imp 10 13159
all 13160
+ 198 0
= 13162 10941
ind 10
+ 6 0
= 13165 1
subst 11693 1 6545 13082 11715
add0 198
law 13168
subst 13166 198 10941 13167 13169
mp 13163 13164 13170
+ 173 6
= 13172 1
s 7
s 11754
= 13175 1
s 9
s 12712
= 13178 198
refl 13177
law 13180
subst 13179 9 11738 13100 13181
= 13175 198
refl 13174
law 13184
subst 13183 7 9 1347 13185
subst 13176 13177 13158 13182 13186
addS 6 1
law 13188
subst 13173 13174 13158 13187 13189
intro 13190
gen 13191
mp 13161 13171 13192
gen 13193
mp 12 13156 13194
intro 13195
+ 0 198
= 13197 198
imp 3 13198
all 13199
= 7599 0
ind 3
mp 13201 13202 7601
+ 0 6
= 13204 1
s 2
s 4055
= 13207 198
refl 13206
law 13209
subst 13208 2 1 1347 13210
addS 0 1
law 13212
subst 13205 13206 198 13211 13213
intro 13214
gen 13215
mp 13200 13203 13216
mp 4 13196 13217"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 + n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 + n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 + n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 = 0) → (n2 = (Nat.succ (Nat.succ 0)))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (Nat.succ 0))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n3) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = (n2 * n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n4) = (n2 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (n4 + n3))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = (n4 + n3)) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) + (n0 * n7))) → False)) → False) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = 0) → (n2 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (n1 + n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((n1 + (Nat.succ 0)) + (n0 * n5))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + (n0 * n3)) = ((n1 + (Nat.succ 0)) + (n0 * n4))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False) → ((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False)) → ((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + (n0 * n3)) = ((n1 + (Nat.succ 0)) + (n0 * n4))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, ((n1 = (n3 + n3)) → False)) → False)) → ((((∀ n3 : Nat, ((n1 = (n3 + n3)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + (n1 * n3)) = (n0 + (n1 * n4))) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False)) → ((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False)) → False)) → False)) → ((((∀ n0 : Nat, ((((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → False) → ((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False)) → ((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0))) → ((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False)) → False)) → False)) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n2 + n2) + (n0 * n3)) = (n1 + (n0 * n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)) + (n0 * n3)) = (n1 + (n0 * n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n2 + n2) + (n0 * n3)) = (n1 + (n0 * n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)) + (n0 * n3)) = (n1 + (n0 * n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n0 = (n2 + n2))) → ((∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n2 + n2) + (n0 * n3)) = (n1 + (n0 * n4))))))) → (∃ n2 : Nat, (n1 = (n2 + n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n0 = (n2 + n2))) → ((∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)) + (n0 * n3)) = (n1 + (n0 * n4))))))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 = 0) → (n2 = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n2) = (Nat.succ (Nat.succ 0))))))) → ((((n0 = 0) → (n3 = (Nat.succ 0))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n3) = (Nat.succ 0)))))) → ((((n0 = 0) → (n4 = (n2 * n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n4) = (n2 * n1)))))) → ((((n0 = 0) → (n5 = (n4 + n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = (n4 + n3)))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) + (n0 * n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = (Nat.succ 0)))))) → ((((n0 = 0) → (n3 = (n1 + n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n1 + n2)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((n1 + (Nat.succ 0)) + (n0 * n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (n0 = (n3 + n3))) → ((∃ n3 : Nat, (∃ n4 : Nat, ((n2 + (n0 * n3)) = ((n1 + (Nat.succ 0)) + (n0 * n4))))) → (((∃ n3 : Nat, (n2 = (n3 + n3))) → (∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → (∃ n3 : Nat, (n2 = (n3 + n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (n0 = (n3 + n3))) → ((∃ n3 : Nat, (∃ n4 : Nat, ((n2 + (n0 * n3)) = ((n1 + (Nat.succ 0)) + (n0 * n4))))) → (((∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → (∃ n3 : Nat, (n1 = (n3 + n3)))) ∧ ((∃ n3 : Nat, (n1 = (n3 + n3))) → (∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = n1))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + (n1 * n3)) = (n0 + (n1 * n4))))))))) ∧ ((∀ n0 : Nat, (((((∃ n1 : Nat, (n0 = (n1 + n1))) → False) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) ∧ (∃ n1 : Nat, (n0 = (n1 + n1))))) → False)) ∧ ((∀ n0 : Nat, (((((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → False) → (∃ n1 : Nat, (n0 = (n1 + n1)))) → ((∃ n1 : Nat, (n0 = (n1 + n1))) ∧ (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → False)) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (n0 = (n1 + n1))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = 0)))) ∧ ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = 0))) → (∃ n1 : Nat, (n0 = (n1 + n1)))))) ∧ (∀ n0 : Nat, (((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0))))) ∧ ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))))))))))))))))))) :=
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
