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
  peanis_table% "z
s 0
= 1 0
v n0
= 3 0
imp 2 4
+ 1 3
= 6 1
bot
imp 7 8
all 9
imp 10 8
v n1
s 12
+ 13 3
= 14 1
imp 15 8
all 16
imp 17 8
* 1 12
+ 19 3
= 20 1
imp 21 8
imp 18 22
imp 23 8
imp 24 8
all 25
imp 26 8
imp 11 27
imp 28 8
imp 5 29
imp 30 8
* 3 1
= 32 1
imp 31 33
all 34"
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
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 161 8
imp 175 95
all 176
imp 177 95
imp 105 95
imp 178 179
all 180
all 181
= 0 1
imp 183 95
s 0
= 8 185
imp 186 95
all 187
imp 188 95
imp 184 189
all 190
imp 109 95
= 11 20
imp 193 95
all 194
imp 195 95
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
imp 196 105
imp 109 204
all 205
all 206
+ 57 0
= 208 8
imp 209 95
all 210
imp 211 95
imp 212 189
all 213
= 208 9
imp 215 95
all 216
imp 217 95
all 218
s 113
= 10 220
imp 221 95
all 222
imp 223 95
* 220 0
+ 225 8
= 226 20
imp 227 95
all 228
imp 229 95
imp 230 95
imp 224 231
imp 232 95
imp 233 95
all 234
imp 235 95
all 236
all 237
= 10 113
imp 239 95
all 240
imp 241 95
+ 75 0
= 243 113
imp 244 95
imp 242 245
imp 246 95
imp 247 95
all 248
imp 249 95
imp 250 95
all 251
imp 252 95
imp 212 253
all 254
all 255
= 20 1
= 0 113
imp 257 258
= 208 113
imp 260 95
all 261
imp 262 95
* 113 0
+ 264 8
= 265 128
imp 266 95
all 267
imp 268 95
imp 269 95
imp 242 270
imp 271 95
imp 263 272
imp 273 95
imp 259 274
imp 275 95
imp 247 276
all 277
all 278
all 279
all 280
= 8 1
= 0 20
imp 282 283
= 208 20
imp 285 95
all 286
imp 287 95
= 10 20
imp 289 95
all 290
imp 291 95
+ 76 8
= 293 113
imp 294 95
all 295
imp 296 95
imp 297 95
imp 292 298
imp 299 95
imp 288 300
imp 301 95
imp 284 302
imp 303 95
imp 304 95
all 305
imp 306 95
all 307
all 308
imp 192 292
all 310
all 311
s 128
+ 313 0
v n5
s 315
= 314 316
imp 317 95
all 318
imp 319 95
* 313 8
+ 321 113
= 322 315
* 313 0
+ 324 20
= 325 315
imp 326 196
imp 323 327
imp 320 328
all 329
all 330
all 331
all 332
all 333
all 334
+ 220 0
= 336 315
imp 337 95
all 338
imp 339 95
* 128 113
+ 341 20
= 342 315
imp 343 95
imp 340 344
imp 345 95
= 10 315
imp 347 95
all 348
imp 349 95
* 128 8
+ 351 0
= 352 315
imp 353 95
imp 350 354
imp 355 95
= 113 8
= 20 0
imp 358 95
imp 357 359
imp 360 95
imp 356 361
imp 346 362
all 363
all 364
all 365
all 366
all 367
all 368
imp 257 282
= 10 128
imp 371 95
all 372
imp 373 95
* 113 20
+ 375 0
= 376 128
imp 377 95
imp 374 378
imp 379 95
imp 380 95
all 381
imp 382 95
imp 263 383
imp 384 95
imp 370 385
imp 386 95
imp 276 247
imp 387 388
imp 263 389
all 390
all 391
all 392
all 393
imp 276 244
imp 387 395
all 396
all 397
all 398
all 399
imp 282 183
imp 288 250
imp 402 95
imp 401 403
imp 404 95
all 245
imp 406 95
imp 405 407
all 408
all 409
all 410
+ 113 20
= 412 11
imp 358 413
imp 357 414
all 415
all 416
all 417
all 418
= 185 208
all 420
* 1 20
+ 422 0
= 8 423
imp 105 424
all 425
all 426
all 427
v n6
+ 429 315
= 430 20
+ 128 113
= 432 8
* 429 0
+ 434 128
* 315 0
+ 436 113
+ 435 437
= 438 293
imp 433 439
imp 431 440
all 441
all 442
all 443
all 444
all 445
all 446
all 447
imp 178 95
imp 449 196
all 450
all 451
= 375 65
imp 358 453
imp 357 454
all 455
all 456
all 457
all 458
* 315 128
= 460 20
* 315 113
= 462 8
* 128 0
+ 464 113
* 315 465
= 466 293
imp 463 467
imp 461 468
all 469
all 470
all 471
all 472
all 473
all 474
* 57 8
+ 476 0
= 477 57
imp 478 95
all 479
imp 480 95
= 57 1
imp 482 183
= 208 57
imp 484 95
all 485
imp 486 95
= 10 57
imp 488 95
all 489
imp 490 95
imp 491 479
imp 492 95
imp 493 95
all 494
imp 495 95
imp 487 496
hyp
* 8 57
= 499 57
* 20 57
= 208 501
imp 502 95
all 503
imp 504 95
+ 501 0
= 506 57
imp 507 95
all 508
imp 509 95
* 113 57
+ 511 0
= 512 8
imp 513 95
all 514
imp 515 95
= 11 511
imp 517 95
all 518
imp 519 95
= 501 0
imp 520 521
imp 516 522
spec 206 499 498
spec 523 57 524
s 57
+ 526 0
= 527 501
imp 528 95
all 529
imp 530 95
imp 531 95
= 527 8
imp 533 95
all 534
imp 535 95
imp 536 95
= 11 57
imp 538 95
all 539
imp 540 95
imp 537 541
spec 451 57 498
spec 542 499 543
+ 57 501
s 545
+ 546 0
= 547 545
imp 548 95
all 549
imp 550 95
+ 57 499
spec 173 552 498
* 57 20
+ 554 526
+ 555 0
= 556 545
imp 557 95
all 558
imp 559 95
= 547 555
imp 561 95
all 562
imp 563 95
+ 57 511
s 565
+ 566 0
* 57 113
+ 568 526
= 567 569
imp 570 95
all 571
imp 572 95
+ 569 0
= 574 8
imp 575 95
all 576
imp 577 95
= 567 8
imp 579 95
all 580
imp 581 95
imp 578 582
imp 573 583
* 128 57
+ 57 585
s 586
+ 587 0
= 588 20
imp 589 95
all 590
imp 591 95
= 588 8
imp 593 95
all 594
imp 595 95
imp 109 596
imp 592 597
all 598
+ 476 526
s 552
spec 126 601 498
spec 599 600 602
spec 584 552 603
+ 601 1
= 605 600
spec 562 1 498
+ 546 1
= 608 0
+ 54 600
= 0 555
= 555 0
+ 476 1
+ 54 613
* 1 8
+ 615 526
+ 54 616
+ 614 617
+ 613 616
= 619 600
+ 1 1
= 621 1
+ 554 1
+ 422 526
+ 623 624
= 625 555
+ 54 623
+ 54 624
+ 627 628
+ 54 555
= 629 630
imp 626 631
imp 622 632
+ 568 1
* 1 113
+ 635 526
+ 634 636
= 637 8
+ 54 634
+ 54 636
+ 639 640
+ 54 8
= 641 642
imp 638 643
imp 622 644
all 645
= 621 20
* 57 128
+ 648 1
* 1 128
+ 650 526
+ 649 651
= 652 8
+ 54 649
+ 54 651
+ 654 655
= 656 293
imp 653 657
imp 647 658
all 659
all 660
* 57 315
+ 662 1
+ 663 113
= 664 8
+ 54 663
+ 54 113
+ 666 667
= 668 293
imp 665 669
imp 647 670
all 671
all 672
all 673
+ 54 128
+ 675 667
= 676 293
imp 433 677
imp 647 678
all 679
all 680
all 681
all 682
+ 1 315
= 684 20
+ 675 437
= 686 293
imp 433 687
imp 685 688
all 689
all 690
all 691
all 692
all 693
spec 447 1 498
spec 694 1 695
spec 683 613 696
spec 674 616 697
spec 661 1 698
spec 646 600 699
spec 633 0 700
spec 3 1 498
mp 622 701 702
+ 1 526
= 704 526
+ 57 1
= 706 57
+ 61 1
+ 54 526
+ 708 709
+ 61 526
= 710 711
imp 705 712
imp 707 713
= 704 8
+ 61 8
= 710 716
imp 715 717
imp 707 718
all 719
= 706 20
= 710 293
imp 715 722
imp 721 723
all 724
all 725
+ 1 113
= 727 8
+ 708 667
= 729 293
imp 728 730
imp 721 731
all 732
all 733
all 734
+ 61 128
+ 736 667
= 737 293
imp 433 738
imp 721 739
all 740
all 741
all 742
all 743
+ 57 315
= 745 20
+ 736 437
= 747 293
imp 433 748
imp 746 749
all 750
all 751
all 752
all 753
all 754
spec 447 57 498
spec 755 1 756
spec 744 1 757
spec 735 526 758
spec 726 57 759
spec 720 526 760
spec 714 8 761
spec 3 57 498
mp 707 762 763
spec 6 526 498
mp 705 764 765
mp 620 703 766
= 526 617
= 476 614
+ 615 623
= 554 770
= 526 0
+ 770 0
= 555 773
imp 772 774
imp 771 775
= 568 8
= 569 11
imp 772 778
imp 777 779
all 780
= 648 8
+ 648 20
= 783 11
imp 358 784
imp 782 785
all 786
all 787
spec 418 476 498
spec 788 526 789
spec 781 614 790
spec 776 617 791
= 554 0
* 57 614
* 57 613
= 795 613
* 57 1
= 797 1
* 57 623
= 799 623
* 57 627
= 801 627
imp 800 802
imp 798 803
* 57 634
= 805 8
* 57 639
= 807 642
imp 806 808
imp 798 809
all 810
= 797 20
* 57 649
= 813 8
* 57 654
= 815 293
imp 814 816
imp 812 817
all 818
all 819
* 57 667
= 821 293
imp 777 822
imp 812 823
all 824
all 825
all 826
= 648 20
* 57 465
= 829 293
imp 777 830
imp 828 831
all 832
all 833
all 834
all 835
spec 474 57 498
spec 836 1 837
spec 827 613 838
spec 820 1 839
spec 811 613 840
spec 804 0 841
spec 52 57 498
mp 798 842 843
* 57 57
= 845 57
* 57 708
= 847 708
imp 798 848
imp 846 849
= 797 8
= 847 716
imp 851 852
imp 846 853
all 854
= 845 20
= 847 293
imp 851 857
imp 856 858
all 859
all 860
+ 61 113
* 57 862
= 863 293
imp 777 864
imp 856 865
all 866
all 867
all 868
spec 836 57 837
spec 869 1 870
spec 861 57 871
spec 855 1 872
spec 850 8 873
spec 59 57 498
mp 846 874 875
mp 798 876 843
mp 796 844 877
= 8 614
= 57 57
= 554 61
imp 358 881
imp 880 882
= 57 8
= 113 0
= 568 65
imp 885 886
imp 884 887
all 888
= 554 65
imp 358 890
imp 884 891
all 892
all 893
spec 458 57 498
spec 894 8 895
spec 889 57 896
spec 883 614 897
refl 57
law 899
mp 880 898 900
= 0 770
= 770 0
+ 1 8
spec 6 8 498
+ 1 613
+ 1 623
= 907 5
= 623 0
+ 8 1
add0 8
law 911
= 623 2
spec 62 8 498
refl 613
law 915
subst 913 476 8 914 916
subst 909 910 8 912 917
refl 906
law 919
subst 908 613 8 918 920
+ 0 623
= 770 922
spec 55 0 498
refl 614
law 925
subst 923 54 1 924 926
subst 903 906 904 921 927
subst 903 904 8 905 928
subst 902 614 8 929 926
mp 879 901 930
subst 793 794 614 878 931
mp 769 792 932
+ 57 57
= 934 0
+ 615 57
+ 54 936
+ 937 937
+ 936 936
= 939 616
+ 422 57
+ 941 941
= 942 624
+ 54 941
+ 944 944
= 945 628
imp 943 946
imp 622 947
+ 635 57
+ 949 949
= 950 8
+ 54 949
+ 952 952
= 953 642
imp 951 954
imp 622 955
all 956
+ 650 57
+ 958 958
= 959 8
+ 54 958
+ 961 961
= 962 293
imp 960 963
imp 647 964
all 965
all 966
* 1 315
+ 968 57
+ 969 113
= 970 8
+ 54 969
+ 972 667
= 973 293
imp 971 974
imp 647 975
all 976
all 977
all 978
spec 683 936 696
spec 979 936 980
spec 967 1 981
spec 957 616 982
spec 948 0 983
mp 622 984 702
= 934 526
+ 54 57
+ 987 987
= 988 709
imp 986 989
imp 622 990
= 934 8
= 988 642
imp 992 993
imp 622 994
all 995
= 988 293
imp 992 997
imp 647 998
all 999
all 1000
+ 57 113
= 1002 8
+ 987 667
= 1004 293
imp 1003 1005
imp 647 1006
all 1007
all 1008
all 1009
spec 683 57 696
spec 1010 57 1011
spec 1001 1 1012
spec 996 526 1013
spec 991 8 1014
mp 622 1015 702
s 706
= 1017 185
refl 1017
law 1019
subst 1018 706 57 763 1020
addS 57 1
law 1022
subst 935 1017 526 1021 1023
mp 986 1016 1024
mp 940 985 1025
= 57 937
+ 615 941
= 57 1028
= 57 0
+ 1028 0
= 934 1031
imp 1030 1032
imp 1029 1033
= 934 11
imp 1030 1035
imp 884 1036
all 1037
+ 57 20
= 1039 11
imp 358 1040
imp 884 1041
all 1042
all 1043
spec 418 57 498
spec 1044 57 1045
spec 1038 937 1046
spec 1034 937 1047
= 57 936
+ 615 0
= 57 1050
imp 1030 1051
spec 427 0 498
spec 426 57 1053
spec 1052 936 1054
= 57 423
imp 1030 1056
+ 635 0
= 8 1058
imp 105 1059
all 1060
spec 427 8 498
spec 1061 57 1062
spec 1057 57 1063
mp 880 1064 900
mp 1049 1055 1065
mp 1027 1048 1066
mp 1027 1067 1066
subst 935 938 617 1026 1068
spec 420 57 498
subst 772 934 617 1069 1070
mp 768 933 1071
subst 612 618 610 767 1072
refl 600
law 1074
subst 611 600 610 1073 1075
+ 615 1
+ 54 1077
+ 610 1078
+ 600 1077
= 1080 600
+ 422 1
+ 555 1082
= 1083 555
+ 54 1082
+ 630 1085
= 1086 630
imp 1084 1087
imp 622 1088
+ 635 1
+ 569 1090
= 1091 8
+ 54 569
+ 54 1090
+ 1093 1094
= 1095 642
imp 1092 1096
imp 622 1097
all 1098
+ 648 526
+ 650 1
+ 1100 1101
= 1102 8
+ 54 1100
+ 54 1101
+ 1104 1105
= 1106 293
imp 1103 1107
imp 647 1108
all 1109
all 1110
+ 662 526
+ 1112 113
= 1113 8
+ 54 1112
+ 1115 667
= 1116 293
imp 1114 1117
imp 647 1118
all 1119
all 1120
all 1121
spec 683 600 696
spec 1122 1077 1123
spec 1111 1 1124
spec 1099 600 1125
spec 1089 0 1126
mp 622 1127 702
+ 526 1
= 1129 526
+ 54 1
+ 711 1131
= 1132 711
imp 1130 1133
imp 707 1134
= 1129 8
= 1132 716
imp 1136 1137
imp 707 1138
all 1139
= 1132 293
imp 1136 1141
imp 721 1142
all 1143
all 1144
+ 526 113
= 1146 8
+ 711 667
= 1148 293
imp 1147 1149
imp 721 1150
all 1151
all 1152
all 1153
spec 744 526 757
spec 1154 1 1155
spec 1145 57 1156
spec 1140 526 1157
spec 1135 8 1158
mp 707 1159 763
spec 3 526 498
mp 1130 1160 1161
mp 1081 1128 1162
= 1 1078
= 601 610
+ 615 555
= 546 1166
= 1 0
+ 1166 0
= 608 1169
imp 1168 1170
imp 1167 1171
= 566 8
+ 566 1
= 1174 11
imp 1168 1175
imp 1173 1176
all 1177
= 587 8
+ 587 20
= 1180 11
imp 358 1181
imp 1179 1182
all 1183
all 1184
spec 418 601 498
spec 1185 1 1186
spec 1178 610 1187
spec 1172 1078 1188
= 546 0
+ 57 552
+ 57 545
= 1192 0
+ 476 57
+ 54 1194
+ 937 1195
+ 936 1194
= 1197 600
+ 554 57
+ 941 1199
= 1200 555
+ 54 1199
+ 944 1202
= 1203 630
imp 1201 1204
imp 622 1205
+ 568 57
+ 949 1207
= 1208 8
+ 54 1207
+ 952 1210
= 1211 642
imp 1209 1212
imp 622 1213
all 1214
+ 648 57
+ 958 1216
= 1217 8
+ 54 1216
+ 961 1219
= 1220 293
imp 1218 1221
imp 647 1222
all 1223
all 1224
spec 979 1194 980
spec 1225 1 1226
spec 1215 600 1227
spec 1206 0 1228
mp 622 1229 702
+ 1 57
= 1231 57
+ 61 57
+ 987 1233
= 1234 711
imp 986 1235
imp 1232 1236
= 1234 716
imp 992 1238
imp 1232 1239
all 1240
= 1231 20
= 1234 293
imp 992 1243
imp 1242 1244
all 1245
all 1246
+ 987 862
= 1248 293
imp 1003 1249
imp 1242 1250
all 1251
all 1252
all 1253
+ 675 862
= 1255 293
imp 433 1256
imp 1242 1257
all 1258
all 1259
all 1260
all 1261
spec 694 57 695
spec 1262 57 1263
spec 1254 57 1264
spec 1247 57 1265
spec 1241 526 1266
spec 1237 8 1267
spec 6 57 498
mp 1232 1268 1269
mp 986 1270 1024
mp 1198 1230 1271
= 552 1195
= 545 0
= 1192 1031
imp 1274 1275
imp 1029 1276
= 565 0
+ 57 565
= 1279 11
imp 1278 1280
imp 884 1281
all 1282
spec 1044 552 1045
spec 1283 937 1284
spec 1277 1195 1285
mp 1027 1286 1066
+ 937 614
+ 936 613
= 1289 1194
+ 941 623
= 1291 1199
+ 944 627
= 1293 1202
imp 1292 1294
imp 622 1295
+ 949 634
= 1297 8
+ 952 639
= 1299 642
imp 1298 1300
imp 622 1301
all 1302
+ 958 649
= 1304 8
+ 961 654
= 1306 293
imp 1305 1307
imp 647 1308
all 1309
all 1310
spec 979 613 980
spec 1311 1 1312
spec 1303 1194 1313
spec 1296 0 1314
mp 622 1315 702
+ 987 708
= 1317 1233
imp 707 1318
imp 1232 1319
= 706 8
= 1317 716
imp 1321 1322
imp 1232 1323
all 1324
= 1317 293
imp 1321 1326
imp 1242 1327
all 1328
all 1329
spec 1254 1 1264
spec 1330 57 1331
spec 1325 57 1332
spec 1320 8 1333
mp 1232 1334 1269
mp 707 1335 763
mp 1290 1316 1336
= 499 614
= 545 1031
imp 521 1339
imp 1029 1340
= 511 0
= 565 11
imp 1342 1343
imp 884 1344
all 1345
spec 1044 499 1045
spec 1346 937 1347
spec 1341 614 1348
mp 1027 1349 1066
* 0 20
= 76 1351
spec 72 8 498
spec 1352 57 1353
subst 521 476 614 932 1354
mp 1338 1350 1355
subst 1274 1288 1195 1337 1356
mp 1273 1287 1357
subst 1193 1196 610 1272 1358
spec 420 552 498
subst 1190 1191 610 1359 1360
mp 1165 1189 1361
= 1 1077
= 1 1050
imp 1168 1364
spec 426 1 1053
spec 1365 1077 1366
= 1 1
= 1 423
imp 1168 1369
spec 1061 1 1062
spec 1370 1 1371
refl 1
law 1373
mp 1368 1372 1374
mp 1363 1367 1375
mp 1164 1362 1376
subst 609 1079 610 1163 1377
subst 609 610 600 1076 1378
mp 606 607 1379
intro 1380
mp 564 604 1381
+ 554 0
= 1383 57
imp 1384 95
all 1385
imp 1386 95
+ 568 0
= 1388 57
imp 1389 95
all 1390
imp 1391 95
+ 57 8
= 574 1393
imp 1394 95
all 1395
imp 1396 95
imp 536 1397
imp 1392 1398
+ 648 0
= 1400 57
imp 1401 95
all 1402
imp 1403 95
+ 783 0
= 1405 1393
imp 1406 95
all 1407
imp 1408 95
imp 109 1409
imp 1404 1410
all 1411
+ 662 0
= 1413 113
imp 1414 95
all 1415
imp 1416 95
+ 662 20
+ 1418 0
= 1419 136
imp 1420 95
all 1421
imp 1422 95
imp 109 1423
imp 1417 1424
all 1425
all 1426
spec 145 476 498
spec 1427 57 1428
spec 1412 526 1429
spec 1399 499 1430
mp 1387 1431 498
mp 531 1432 498
mp 560 1382 1433
mp 551 553 1434
intro 1435
mp 532 544 1436
mp 510 525 1437
s 501
+ 1439 0
= 1440 57
imp 1441 95
all 1442
imp 1443 95
imp 1444 95
s 511
+ 1446 0
= 1447 8
imp 1448 95
all 1449
imp 1450 95
imp 1451 95
imp 1452 520
spec 451 499 498
spec 1453 57 1454
+ 554 8
+ 57 1456
+ 1457 57
s 1458
+ 1459 0
= 1460 1458
imp 1461 95
all 1462
imp 1463 95
+ 57 477
+ 1465 57
spec 173 1466 498
+ 9 57
+ 1468 1439
+ 1469 0
= 1470 1458
imp 1471 95
all 1472
imp 1473 95
= 1460 1469
imp 1475 95
all 1476
imp 1477 95
+ 568 20
+ 57 1479
+ 1480 57
s 1481
+ 1482 0
+ 160 57
+ 1484 1446
= 1483 1485
imp 1486 95
all 1487
imp 1488 95
+ 1485 0
= 1490 8
imp 1491 95
all 1492
imp 1493 95
= 1483 8
imp 1495 95
all 1496
imp 1497 95
imp 1494 1498
imp 1489 1499
+ 648 113
+ 57 1501
+ 1502 57
s 1503
+ 1504 0
= 1505 20
imp 1506 95
all 1507
imp 1508 95
= 1505 8
imp 1510 95
all 1511
imp 1512 95
imp 109 1513
imp 1509 1514
all 1515
+ 185 57
s 499
+ 1517 1518
s 1466
spec 126 1520 498
spec 1516 1519 1521
spec 1500 1466 1522
+ 1520 1
= 1524 1519
spec 1476 1 498
+ 1459 1
= 1527 0
s 526
+ 476 1529
+ 61 1530
= 0 1469
= 1469 0
+ 61 616
+ 1534 1195
+ 616 1194
= 1536 1530
+ 624 1199
+ 554 1529
= 1538 1539
+ 61 624
+ 1541 1202
+ 61 1539
= 1542 1543
imp 1540 1544
imp 707 1545
+ 636 1207
= 1547 8
+ 61 636
+ 1549 1210
= 1550 716
imp 1548 1551
imp 707 1552
all 1553
+ 651 1216
= 1555 8
+ 61 651
+ 1557 1219
= 1558 293
imp 1556 1559
imp 721 1560
all 1561
all 1562
+ 968 526
+ 1564 113
= 1565 8
+ 61 1564
+ 1567 667
= 1568 293
imp 1566 1569
imp 721 1570
all 1571
all 1572
all 1573
spec 744 616 757
spec 1574 1194 1575
spec 1563 57 1576
spec 1554 1530 1577
spec 1546 0 1578
mp 707 1579 763
+ 526 57
= 1581 1529
+ 709 1233
+ 61 1529
= 1583 1584
imp 1582 1585
imp 1232 1586
= 1581 8
= 1583 716
imp 1588 1589
imp 1232 1590
all 1591
= 1583 293
imp 1588 1593
imp 1242 1594
all 1595
all 1596
+ 709 862
= 1598 293
imp 1147 1599
imp 1242 1600
all 1601
all 1602
all 1603
spec 1262 526 1263
spec 1604 57 1605
spec 1597 57 1606
spec 1592 1529 1607
spec 1587 8 1608
mp 1232 1609 1269
= 1581 0
s 1129
= 1612 185
refl 1612
law 1614
subst 1613 1129 526 1161 1615
addS 526 1
law 1617
subst 1611 1612 1529 1616 1618
mp 1582 1610 1619
mp 1537 1580 1620
= 1518 1195
= 1517 1534
+ 476 624
= 1468 1624
= 1439 0
+ 1624 0
= 1469 1627
imp 1626 1628
imp 1625 1629
= 1484 8
= 1446 0
= 1485 11
imp 1632 1633
imp 1631 1634
all 1635
+ 220 57
= 1637 8
+ 1637 20
= 1639 11
imp 358 1640
imp 1638 1641
all 1642
all 1643
spec 418 1517 498
spec 1644 1518 1645
spec 1636 1534 1646
spec 1630 1195 1647
= 1468 0
+ 61 936
+ 1650 937
+ 61 941
+ 1652 944
= 1653 1541
imp 943 1654
imp 707 1655
+ 61 949
+ 1657 952
= 1658 716
imp 951 1659
imp 707 1660
all 1661
+ 61 958
+ 1663 961
= 1664 293
imp 960 1665
imp 721 1666
all 1667
all 1668
+ 61 969
+ 1670 667
= 1671 293
imp 971 1672
imp 721 1673
all 1674
all 1675
all 1676
spec 744 936 757
spec 1677 936 1678
spec 1669 57 1679
spec 1662 616 1680
spec 1656 0 1681
mp 707 1682 763
mp 940 1683 1025
= 185 1650
+ 476 941
= 9 1686
+ 1686 0
= 1468 1688
imp 1030 1689
imp 1687 1690
= 160 8
= 1484 11
imp 1030 1693
imp 1692 1694
all 1695
= 220 8
+ 220 20
= 1698 11
imp 358 1699
imp 1697 1700
all 1701
all 1702
spec 418 185 498
spec 1703 57 1704
spec 1696 1650 1705
spec 1691 937 1706
= 9 0
= 1393 0
+ 61 1077
+ 937 1710
+ 936 1077
= 1712 936
+ 941 1082
= 1714 941
+ 61 1082
+ 944 1716
= 1717 1652
imp 1715 1718
imp 1232 1719
+ 949 1090
= 1721 8
+ 61 1090
+ 952 1723
= 1724 716
imp 1722 1725
imp 1232 1726
all 1727
+ 958 1101
= 1729 8
+ 61 1101
+ 961 1731
= 1732 293
imp 1730 1733
imp 1242 1734
all 1735
all 1736
+ 972 862
= 1738 293
imp 971 1739
imp 1242 1740
all 1741
all 1742
all 1743
spec 1262 936 1263
spec 1744 1077 1745
spec 1737 57 1746
spec 1728 936 1747
spec 1720 0 1748
mp 1232 1749 1269
+ 987 1131
= 1751 987
imp 707 1752
imp 622 1753
= 1751 642
imp 1321 1755
imp 622 1756
all 1757
= 1751 293
imp 1321 1759
imp 647 1760
all 1761
all 1762
spec 1010 1 1011
spec 1763 1 1764
spec 1758 57 1765
spec 1754 8 1766
mp 622 1767 702
mp 707 1768 763
mp 1713 1750 1769
= 0 1710
= 1393 1031
imp 105 1772
imp 1029 1773
spec 1044 0 1045
spec 1043 937 1775
spec 1774 1710 1776
mp 1027 1777 1066
+ 476 1082
= 0 1779
= 1779 0
add0 0
law 1782
+ 0 1077
+ 8 1082
= 1785 11
= 1082 0
add0 1
law 1788
= 1082 2
spec 55 8 498
refl 1077
law 1792
subst 1790 615 1 1791 1793
subst 1787 621 1 1789 1794
refl 1784
law 1796
subst 1786 1077 1 1795 1797
+ 0 1082
= 1779 1799
spec 62 0 498
refl 1710
law 1802
subst 1800 61 0 1801 1803
subst 1781 1784 2 1798 1804
subst 1781 2 0 1783 1805
subst 1780 1710 0 1806 1803
mp 1771 1778 1807
subst 1709 1711 1650 1770 1808
spec 420 0 498
subst 1708 208 1650 1809 1810
mp 1685 1707 1811
mp 1027 1812 1066
subst 1649 1651 1534 1684 1813
mp 1623 1648 1814
spec 420 499 498
subst 1626 552 1195 1357 1816
mp 1622 1815 1817
subst 1533 1535 1531 1621 1818
refl 1519
law 1820
subst 1532 1519 1531 1819 1821
+ 1531 1078
+ 1530 1077
= 1824 1530
+ 1539 1082
= 1826 1539
+ 1543 1085
= 1828 1543
imp 1827 1829
imp 707 1830
+ 568 1529
+ 1832 1090
= 1833 8
+ 61 1832
+ 1835 1094
= 1836 716
imp 1834 1837
imp 707 1838
all 1839
+ 648 1529
+ 1841 1101
= 1842 8
+ 61 1841
+ 1844 1105
= 1845 293
imp 1843 1846
imp 721 1847
all 1848
all 1849
+ 662 1529
+ 1851 113
= 1852 8
+ 61 1851
+ 1854 667
= 1855 293
imp 1853 1856
imp 721 1857
all 1858
all 1859
all 1860
spec 744 1530 757
spec 1861 1077 1862
spec 1850 57 1863
spec 1840 1530 1864
spec 1831 0 1865
mp 707 1866 763
+ 1529 1
= 1868 1529
+ 1584 1131
= 1870 1584
imp 1869 1871
imp 707 1872
= 1868 8
= 1870 716
imp 1874 1875
imp 707 1876
all 1877
= 1870 293
imp 1874 1879
imp 721 1880
all 1881
all 1882
+ 1529 113
= 1884 8
+ 1584 667
= 1886 293
imp 1885 1887
imp 721 1888
all 1889
all 1890
all 1891
spec 744 1529 757
spec 1892 1 1893
spec 1883 57 1894
spec 1878 1529 1895
spec 1873 8 1896
mp 707 1897 763
spec 3 1529 498
mp 1869 1898 1899
mp 1825 1867 1900
= 1520 1531
+ 476 1539
= 1459 1903
+ 1903 0
= 1527 1905
imp 1168 1906
imp 1904 1907
= 1482 8
+ 1482 1
= 1910 11
imp 1168 1911
imp 1909 1912
all 1913
= 1504 8
+ 1504 20
= 1916 11
imp 358 1917
imp 1915 1918
all 1919
all 1920
spec 418 1520 498
spec 1921 1 1922
spec 1914 1531 1923
spec 1908 1078 1924
= 1459 0
+ 57 1466
+ 57 1458
= 1928 0
+ 61 600
+ 937 1930
+ 936 600
= 1932 1530
+ 941 555
= 1934 1539
+ 61 555
+ 944 1936
= 1937 1543
imp 1935 1938
imp 1232 1939
+ 949 569
= 1941 8
+ 61 569
+ 952 1943
= 1944 716
imp 1942 1945
imp 1232 1946
all 1947
+ 958 1100
= 1949 8
+ 61 1100
+ 961 1951
= 1952 293
imp 1950 1953
imp 1242 1954
all 1955
all 1956
spec 1744 600 1745
spec 1957 57 1958
spec 1948 1530 1959
spec 1940 0 1960
mp 1232 1961 1269
+ 57 526
= 1963 1529
+ 987 711
= 1965 1584
imp 1964 1966
imp 1232 1967
= 1963 8
= 1965 716
imp 1969 1970
imp 1232 1971
all 1972
= 1965 293
imp 1969 1974
imp 1242 1975
all 1976
all 1977
spec 1254 526 1264
spec 1978 57 1979
spec 1973 1529 1980
spec 1968 8 1981
mp 1232 1982 1269
= 1963 0
+ 0 57
= 208 1985
spec 18 57 498
spec 1986 526 1987
subst 1984 1581 1529 1619 1988
mp 1964 1983 1989
mp 1933 1962 1990
= 1466 1930
= 1458 0
= 1928 1031
imp 1993 1994
imp 1029 1995
= 1481 0
+ 57 1481
= 1998 11
imp 1997 1999
imp 884 2000
all 2001
spec 1044 1466 1045
spec 2002 937 2003
spec 1996 1930 2004
mp 1027 2005 1066
+ 61 1194
+ 2007 937
+ 1194 936
= 2009 600
+ 1199 941
= 2011 555
+ 61 1199
+ 2013 944
= 2014 1936
imp 2012 2015
imp 707 2016
+ 1207 949
= 2018 8
+ 61 1207
+ 2020 952
= 2021 716
imp 2019 2022
imp 707 2023
all 2024
+ 1216 958
= 2026 8
+ 61 1216
+ 2028 961
= 2029 293
imp 2027 2030
imp 721 2031
all 2032
all 2033
+ 662 57
+ 2035 113
= 2036 8
+ 61 2035
+ 2038 667
= 2039 293
imp 2037 2040
imp 721 2041
all 2042
all 2043
all 2044
spec 744 1194 757
spec 2045 936 2046
spec 2034 57 2047
spec 2025 600 2048
spec 2017 0 2049
mp 707 2050 763
+ 1233 987
= 2052 711
imp 986 2053
imp 707 2054
= 2052 716
imp 992 2056
imp 707 2057
all 2058
= 2052 293
imp 992 2060
imp 721 2061
all 2062
all 2063
+ 1233 667
= 2065 293
imp 1003 2066
imp 721 2067
all 2068
all 2069
all 2070
spec 744 57 757
spec 2071 57 2072
spec 2064 57 2073
spec 2059 526 2074
spec 2055 8 2075
mp 707 2076 763
mp 986 2077 1024
mp 2010 2051 2078
= 1465 2007
+ 476 1199
= 1457 2081
+ 2081 0
= 1458 2083
imp 1030 2084
imp 2082 2085
= 1480 8
= 1481 11
imp 1030 2088
imp 2087 2089
all 2090
= 1502 8
+ 1502 20
= 2093 11
imp 358 2094
imp 2092 2095
all 2096
all 2097
spec 418 1465 498
spec 2098 57 2099
spec 2091 2007 2100
spec 2086 937 2101
= 1457 0
+ 61 613
+ 937 2104
+ 61 623
+ 944 2106
= 2107 2013
imp 1292 2108
imp 1232 2109
+ 61 634
+ 952 2111
= 2112 716
imp 1298 2113
imp 1232 2114
all 2115
+ 61 649
+ 961 2117
= 2118 293
imp 1305 2119
imp 1242 2120
all 2121
all 2122
spec 1744 613 1745
spec 2123 57 2124
spec 2116 1194 2125
spec 2110 0 2126
mp 1232 2127 1269
mp 1290 2128 1336
= 477 2104
= 1456 0
= 1457 1031
imp 2131 2132
imp 1029 2133
= 1479 0
= 1480 11
imp 2135 2136
imp 884 2137
all 2138
spec 1044 477 1045
spec 2139 937 2140
spec 2134 2104 2141
mp 1027 2142 1066
+ 614 1710
+ 613 1077
= 2145 613
+ 623 1082
= 2147 623
+ 627 1716
= 2149 2106
imp 2148 2150
imp 1232 2151
+ 634 1090
= 2153 8
+ 639 1723
= 2155 716
imp 2154 2156
imp 1232 2157
all 2158
+ 649 1101
= 2160 8
+ 654 1731
= 2162 293
imp 2161 2163
imp 1242 2164
all 2165
all 2166
+ 666 862
= 2168 293
imp 665 2169
imp 1242 2170
all 2171
all 2172
all 2173
spec 1262 613 1263
spec 2174 1077 2175
spec 2167 57 2176
spec 2159 613 2177
spec 2152 0 2178
mp 1232 2179 1269
+ 708 1131
= 2181 708
imp 622 2182
imp 707 2183
= 621 8
= 2181 716
imp 2185 2186
imp 707 2187
all 2188
= 2181 293
imp 2185 2190
imp 721 2191
all 2192
all 2193
spec 735 1 758
spec 2194 57 2195
spec 2189 1 2196
spec 2184 8 2197
mp 707 2198 763
mp 622 2199 702
mp 2146 2180 2200
= 1456 773
imp 105 2202
imp 771 2203
= 1479 11
imp 358 2205
imp 777 2206
all 2207
spec 788 0 789
spec 2208 614 2209
spec 2204 1710 2210
mp 769 2211 932
mp 1771 2212 1807
subst 2131 2144 2104 2201 2213
mp 2130 2143 2214
subst 2103 2105 2007 2129 2215
mp 2080 2102 2216
mp 1027 2217 1066
subst 1993 2008 1930 2079 2218
mp 1992 2006 2219
subst 1929 1931 1531 1991 2220
spec 420 1466 498
subst 1926 1927 1531 2221 2222
mp 1902 1925 2223
mp 1164 2224 1376
subst 1528 1823 1531 1901 2225
subst 1528 1531 1519 1822 2226
mp 1525 1526 2227
intro 2228
mp 1478 1523 2229
+ 1468 0
= 2231 1457
imp 2232 95
all 2233
imp 2234 95
+ 1484 0
= 2236 1480
imp 2237 95
all 2238
imp 2239 95
+ 1480 8
= 1490 2241
imp 2242 95
all 2243
imp 2244 95
imp 1451 2245
imp 2240 2246
+ 1637 0
= 2248 1502
imp 2249 95
all 2250
imp 2251 95
+ 1639 0
+ 1502 8
= 2253 2254
imp 2255 95
all 2256
imp 2257 95
imp 109 2258
imp 2252 2259
all 2260
+ 313 57
+ 2262 0
= 2263 113
imp 2264 95
all 2265
imp 2266 95
+ 2262 20
+ 2268 0
= 2269 136
imp 2270 95
all 2271
imp 2272 95
imp 109 2273
imp 2267 2274
all 2275
all 2276
spec 145 1517 498
spec 2277 1465 2278
spec 2261 1518 2279
spec 2247 57 2280
= 208 1456
imp 2282 95
all 2283
imp 2284 95
= 161 57
imp 2286 95
all 2287
imp 2288 95
= 2236 1393
imp 2290 95
all 2291
imp 2292 95
imp 212 2293
imp 2289 2294
= 336 57
imp 2296 95
all 2297
imp 2298 95
+ 1698 0
= 2300 1393
imp 2301 95
all 2302
imp 2303 95
imp 109 2304
imp 2299 2305
all 2306
= 314 113
imp 2308 95
all 2309
imp 2310 95
+ 313 20
+ 2312 0
= 2313 136
imp 2314 95
all 2315
imp 2316 95
imp 109 2317
imp 2311 2318
all 2319
all 2320
spec 145 185 498
spec 2321 57 2322
spec 2307 57 2323
spec 2295 477 2324
mp 491 2325 498
= 57 477
imp 1030 212
spec 111 57 498
spec 2328 477 2329
= 0 1456
refl 477
law 2332
subst 2331 477 57 498 2333
mp 2327 2330 2334
mp 2285 2326 2335
mp 2235 2281 2336
mp 1444 2337 498
mp 1474 2230 2338
mp 1464 1467 2339
intro 2340
mp 1445 1455 2341
mp 505 1438 2342
intro 2343
mp 478 498 498
intro 2345
intro 2346
mp 492 498 2347
intro 2348
dne 2349
mp 478 2344 2350
intro 2351
mp 491 498 498
intro 2353
intro 2354
mp 492 498 2355
intro 2356
dne 2357
mp 491 2352 2358
mp 500 498 2359
intro 2360
gen 2361
mp 495 498 2362
intro 2363
dne 2364
intro 2365
= 208 1
imp 2367 95
all 2368
imp 2369 95
imp 2370 95
imp 212 95
imp 2372 491
spec 311 57 498
spec 2373 1 2374
spec 173 1 498
imp 212 212
imp 487 2377
imp 109 212
imp 288 2379
all 2380
spec 126 57 498
spec 2381 57 2382
spec 2378 1 2383
spec 485 1 498
= 706 0
= 0 57
spec 1052 57 1054
mp 880 2388 900
subst 2387 57 987 2389 900
spec 1754 0 1766
mp 622 2391 702
mp 707 2392 763
= 1 1131
= 57 987
+ 936 0
= 706 2396
imp 1168 2397
imp 1049 2398
= 706 11
imp 1168 2400
imp 884 2401
all 2402
spec 1044 1 1045
spec 2403 987 2404
spec 2399 1131 2405
mp 2395 2406 2389
spec 1365 1 1366
mp 1368 2408 1374
mp 2394 2407 2409
subst 2386 1751 987 2393 2410
spec 420 1 498
subst 1030 706 987 2411 2412
mp 2395 2406 2413
mp 2394 2414 2409
subst 2386 1751 987 2393 2415
subst 2386 987 57 2390 2416
mp 707 2385 2417
intro 2418
mp 487 2384 2419
mp 2370 2420 498
mp 2370 2376 2421
intro 2422
mp 2371 2375 2423
mp 487 498 2424
mp 496 2366 2425
intro 2426
imp 497 95
imp 483 2428
mp 497 498 498
intro 2430
intro 2431
mp 2429 498 2432
intro 2433
dne 2434
mp 497 2427 2435
intro 2436
mp 483 498 498
intro 2438
intro 2439
mp 2429 498 2440
intro 2441
dne 2442
mp 483 2437 2443
intro 2444
imp 2429 95
imp 2446 481
= 243 57
imp 2448 95
imp 242 2449
imp 2450 95
imp 2451 95
all 2452
imp 2453 95
imp 288 2454
imp 2455 95
imp 401 2456
imp 2457 95
all 2449
imp 2459 95
imp 2458 2460
all 2461
spec 410 57 498
spec 2462 57 2463
spec 2447 0 2464
mp 2446 2465 498
mp 481 2445 2466
intro 2467
gen 2468
intro 2469
* 315 8
+ 2471 128
* 429 2472
= 2473 0
* 460 0
+ 2475 462
* 429 315
* 2477 8
* 429 128
+ 2478 2479
= 2480 0
+ 76 462
+ 149 2479
+ 149 0
= 2483 2484
refl 2482
law 2486
subst 2485 462 8 498 2487
+ 70 2479
= 2480 2489
refl 2476
law 2491
subst 2490 460 20 498 2492
subst 2481 2482 293 2488 2493
* 128 315
* 0 2495
* 113 315
+ 2496 2497
= 0 2480
+ 2496 462
* 315 429
* 8 2501
+ 2502 2479
+ 2502 0
= 2503 2504
* 0 429
= 434 2506
spec 72 315 498
spec 2507 113 2508
refl 2500
law 2510
subst 2505 462 2497 2509 2511
+ 0 2479
= 2480 2513
= 2478 0
* 2495 0
* 2501 8
= 2517 0
* 0 315
* 128 2519
* 8 429
* 315 2521
= 2522 0
* 0 128
* 2524 315
* 8 315
* 2526 0
* 8 436
= 2527 2528
spec 92 0 498
spec 91 128 2530
spec 2529 315 2531
* 464 315
* 2471 429
= 2534 2506
= 436 2519
spec 72 128 498
spec 2536 0 2537
refl 2533
law 2539
subst 2535 464 2524 2538 2540
= 0 2534
* 2471 0
* 315 65
= 2543 2544
* 429 8
* 2546 0
* 429 65
= 2547 2548
all 2549
spec 92 128 498
spec 2550 0 2551
spec 2545 315 2552
subst 2542 2533 2520 2553 2540
subst 2523 2533 2525 2541 2554
subst 2523 2525 2496 2532 2555
* 128 436
* 315 2546
= 2558 436
spec 2507 0 2508
refl 2557
law 2561
subst 2559 436 2519 2560 2562
* 2501 0
* 315 434
= 2564 2565
spec 2550 315 2551
spec 2566 0 2567
subst 2518 2557 2520 2563 2568
subst 2518 2520 2496 2556 2569
= 2478 70
spec 2507 128 2508
refl 2475
law 2573
subst 2571 460 2495 2572 2574
subst 2515 2516 2496 2570 2575
subst 2514 2475 2496 2576 2492
subst 2481 2500 2498 2512 2577
subst 2499 2476 2498 2578 2492
+ 2524 113
* 315 2580
+ 2526 128
* 429 2582
= 2583 0
* 315 2524
+ 2585 462
* 429 2526
+ 2587 2479
= 2588 0
= 2588 2513
= 2587 0
* 0 460
* 8 2477
= 2593 65
refl 2592
law 2595
subst 2594 460 2495 2572 2596
* 2519 128
* 2521 0
* 8 434
= 2599 2600
spec 91 315 2530
spec 2601 128 2602
* 436 128
* 2546 315
= 2605 2519
refl 2604
law 2607
subst 2606 436 2519 2560 2608
= 0 2605
v n7
* 2611 8
* 2612 0
* 2611 65
= 2613 2614
all 2615
spec 92 315 498
spec 2616 0 2617
spec 2549 128 2618
subst 2610 2604 2585 2619 2608
subst 2591 2604 2598 2609 2620
subst 2591 2598 2592 2603 2621
subst 2591 2592 2496 2597 2622
refl 2586
law 2624
subst 2590 2585 2496 2623 2625
subst 2589 2500 2498 2512 2626
+ 2526 0
* 429 2628
+ 2587 434
= 2629 2630
* 2611 11
* 2611 0
+ 2612 2633
= 2632 2634
all 2635
spec 80 315 498
spec 2636 2524 2637
spec 2631 113 2638
subst 2584 2586 2498 2627 2639
= 2473 434
+ 0 128
= 2472 2642
refl 465
law 2644
subst 2643 464 2524 2538 2645
refl 466
law 2647
subst 2641 465 2580 2646 2648
subst 2474 2581 2498 2640 2649
subst 2474 2498 2476 2579 2650
subst 2474 2476 293 2494 2651
intro 2652
intro 2653
gen 2654
gen 2655
gen 2656
gen 2657
gen 2658
gen 2659
mp 475 2470 2660
intro 2661
= 341 0
* 8 20
* 20 113
= 2665 76
refl 2664
law 2667
subst 2666 20 0 498 2668
* 0 113
= 341 2670
refl 375
law 2672
subst 2671 113 8 498 2673
subst 2663 2664 65 2669 2674
intro 2675
intro 2676
gen 2677
gen 2678
gen 2679
gen 2680
mp 459 2662 2681
intro 2682
imp 196 95
spec 311 0 498
spec 310 8 2685
mp 2684 2686 498
mp 178 498 2687
intro 2688
dne 2689
intro 2690
gen 2691
gen 2692
mp 452 2683 2693
intro 2694
+ 2612 315
+ 2546 128
+ 2696 2697
= 2698 0
* 430 0
+ 2700 432
+ 2611 429
* 2702 8
+ 315 128
+ 2703 2704
= 2705 0
+ 76 432
+ 149 2704
= 2708 2484
refl 2707
law 2710
subst 2709 432 8 498 2711
+ 70 2704
= 2705 2713
refl 2701
law 2715
subst 2714 430 20 498 2716
subst 2706 2707 293 2712 2717
+ 113 128
+ 2506 2719
+ 2519 2720
= 0 2705
+ 2519 2506
+ 2723 2719
* 8 2611
+ 2521 2725
+ 2726 0
+ 2725 0
+ 2521 2728
= 2727 2729
* 20 2611
+ 2731 8
+ 2732 0
+ 2731 11
= 2733 2734
all 2735
spec 26 2519 498
spec 2736 2506 2737
spec 2730 2719 2738
+ 2723 432
+ 2726 2704
= 2741 2727
+ 315 0
+ 0 315
= 2743 2744
spec 18 128 498
spec 2745 113 2746
refl 2740
law 2748
subst 2742 432 2719 2747 2749
+ 0 2704
= 2705 2751
= 2703 0
+ 315 429
* 2754 0
+ 429 2611
* 2756 8
= 2757 0
+ 436 434
+ 2546 2612
= 2760 0
+ 2519 434
+ 2521 2612
+ 2521 0
= 2763 2764
* 0 2611
= 2633 2766
spec 72 429 498
spec 2767 0 2768
refl 2762
law 2770
subst 2765 434 2506 2769 2771
+ 0 2612
= 2760 2773
refl 2759
law 2775
subst 2774 436 2519 2560 2776
subst 2761 2762 2723 2772 2777
* 2756 0
+ 434 2633
= 2779 2780
+ 2611 8
* 2782 0
+ 2633 65
= 2783 2784
all 2785
spec 86 315 498
spec 2786 429 2787
spec 2781 0 2788
subst 2758 2759 2723 2778 2789
= 2703 70
+ 2611 0
+ 0 2611
= 2792 2793
spec 18 429 498
spec 2794 315 2795
refl 2700
law 2797
subst 2791 430 2754 2796 2798
subst 2753 2755 2723 2790 2799
subst 2752 2700 2723 2800 2716
subst 2706 2740 2724 2750 2801
subst 2706 2724 2721 2739 2802
subst 2722 2701 2721 2803 2716
+ 2506 128
+ 2519 113
+ 2805 2806
+ 2725 315
+ 2521 128
+ 2808 2809
= 2810 0
+ 2519 2719
+ 2506 2812
+ 2725 2764
= 2814 2729
v n8
* 20 2816
+ 2817 11
+ 2817 0
+ 8 2819
= 2818 2820
all 2821
spec 37 2506 498
spec 2822 2519 2823
spec 2815 2719 2824
+ 128 2806
+ 2506 2826
+ 315 2809
+ 2725 2828
= 2829 2728
= 2828 0
+ 2519 432
+ 2521 2704
= 2833 2764
refl 2832
law 2835
subst 2834 432 2719 2747 2836
+ 315 2764
+ 2521 2743
= 2838 2839
+ 429 11
+ 429 0
+ 8 2842
= 2841 2843
all 2844
spec 37 128 498
spec 2845 2519 2846
spec 2840 113 2847
subst 2831 2832 2812 2837 2848
refl 2827
law 2850
subst 2830 2826 2812 2849 2851
+ 2808 0
+ 2725 2743
= 2853 2854
+ 2817 8
+ 2856 0
= 2857 2818
all 2858
spec 26 2506 498
spec 2859 128 2860
spec 2855 2806 2861
subst 2811 2827 2813 2852 2862
subst 2811 2813 2721 2825 2863
+ 2805 437
+ 2808 2697
= 2866 2853
= 2697 2642
refl 437
law 2869
subst 2868 436 2519 2560 2870
refl 2865
law 2872
subst 2867 437 2806 2871 2873
+ 0 2697
= 2698 2875
= 2696 2744
refl 435
law 2878
subst 2877 434 2506 2769 2879
refl 438
law 2881
subst 2876 435 2805 2880 2882
subst 2699 2865 2807 2874 2883
subst 2699 2807 2721 2864 2884
subst 2699 2721 2701 2804 2885
subst 2699 2701 293 2718 2886
intro 2887
intro 2888
gen 2889
gen 2890
gen 2891
gen 2892
gen 2893
gen 2894
gen 2895
mp 448 2695 2896
intro 2897
+ 635 8
= 0 2899
= 2899 0
spec 6 0 498
= 2899 16
spec 55 20 498
refl 423
law 2905
subst 2903 422 1 2904 2906
subst 2901 5 0 2902 2907
subst 2900 423 0 2908 2906
subst 358 0 423 2909 498
intro 2910
gen 2911
gen 2912
gen 2913
mp 428 2898 2914
intro 2915
spec 18 0 498
spec 17 57 2917
+ 8 57
= 0 2919
= 2919 0
s 2
s 910
= 2923 185
refl 2922
law 2925
subst 2924 2 0 1783 2926
addS 0 1
law 2928
subst 2921 2922 185 2927 2929
refl 1985
law 2931
subst 2920 1985 185 2930 2932
subst 1708 1985 208 2918 2933
gen 2934
mp 421 2916 2935
intro 2936
= 432 0
+ 8 20
+ 20 113
= 2940 28
refl 2939
law 2942
subst 2941 20 0 498 2943
+ 0 113
= 432 2945
refl 412
law 2947
subst 2946 113 8 498 2948
subst 2938 2939 11 2944 2949
intro 2950
intro 2951
gen 2952
gen 2953
gen 2954
gen 2955
mp 419 2937 2956
intro 2957
imp 276 95
all 2959
= 0 128
imp 282 2961
= 293 315
imp 2963 95
all 2964
imp 2965 95
imp 2966 95
imp 292 2967
imp 2968 95
imp 288 2969
imp 2970 95
imp 2962 2971
imp 2972 95
imp 2973 95
all 2974
imp 2975 95
spec 308 20 498
spec 2976 8 2977
all 378
imp 2979 95
spec 378 0 498
= 113 1
imp 2982 257
= 208 128
imp 2984 95
all 2985
imp 2986 95
+ 341 0
= 2988 315
imp 2989 95
imp 350 2990
imp 2991 95
imp 2992 95
all 2993
imp 2994 95
imp 2987 2995
imp 2996 95
imp 2983 2997
imp 2998 95
imp 2982 2961
+ 464 8
= 3001 315
imp 3002 95
all 3003
imp 3004 95
imp 3005 95
imp 374 3006
imp 3007 95
imp 2987 3008
imp 3009 95
imp 3000 3010
imp 3011 95
imp 3012 377
imp 2999 3013
= 128 1
imp 3015 282
= 208 315
imp 3017 95
all 3018
imp 3019 95
= 10 429
imp 3021 95
all 3022
imp 3023 95
* 315 20
+ 3025 0
= 3026 429
imp 3027 95
imp 3024 3028
imp 3029 95
imp 3030 95
all 3031
imp 3032 95
imp 3020 3033
imp 3034 95
imp 3016 3035
imp 3036 95
= 0 315
imp 3015 3038
+ 436 8
= 3040 429
imp 3041 95
all 3042
imp 3043 95
imp 3044 95
imp 350 3045
imp 3046 95
imp 3020 3047
imp 3048 95
imp 3039 3049
imp 3050 95
imp 3051 353
imp 3037 3052
all 3053
= 376 2611
imp 3055 95
imp 374 3056
imp 3057 95
imp 3058 95
all 3059
imp 3060 95
imp 263 3061
imp 3062 95
imp 370 3063
imp 3064 95
= 0 429
imp 257 3066
= 265 2611
imp 3068 95
all 3069
imp 3070 95
imp 3071 95
imp 242 3072
imp 3073 95
imp 263 3074
imp 3075 95
imp 3067 3076
imp 3077 95
= 243 429
imp 3078 3079
imp 3065 3080
all 3081
all 3082
spec 399 113 498
spec 3083 20 3084
spec 3054 8 3085
spec 3014 0 3086
mp 387 3087 498
mp 276 3088 498
mp 244 2981 3089
intro 3090
mp 2980 498 3091
intro 3092
gen 3093
mp 2960 2978 3094
intro 3095
dne 3096
intro 3097
gen 3098
gen 3099
gen 3100
mp 411 2958 3101
intro 3102
imp 257 95
imp 3012 380
imp 2999 3105
imp 2987 3106
imp 3051 356
imp 3037 3108
imp 3020 3109
all 3110
imp 3079 95
imp 242 3112
imp 3113 95
imp 3078 3114
imp 3065 3115
imp 263 3116
all 3117
all 3118
spec 393 113 498
spec 3119 20 3120
spec 3111 8 3121
spec 3107 0 3122
= 1 20
imp 3124 95
= 5 113
imp 3126 95
all 3127
imp 3128 95
imp 1168 95
imp 3130 212
imp 103 3131
spec 202 1 498
spec 3132 20 3133
spec 103 20 498
mp 3129 3134 3135
subst 183 1 20 498 1374
mp 257 498 3137
intro 3138
mp 3125 3136 3139
mp 263 3123 3140
mp 387 3141 498
mp 276 3142 498
mp 244 498 498
intro 3144
intro 3145
mp 246 3143 3146
intro 3147
dne 3148
mp 244 498 3149
intro 3150
+ 375 8
= 3152 0
mp 259 498 498
intro 3154
intro 3155
mp 275 498 3156
intro 3157
dne 3158
mp 257 3159 498
= 3152 16
= 375 0
= 375 1351
refl 75
law 3164
subst 3163 20 1 498 3165
subst 3162 615 1 1791 3166
refl 243
law 3168
subst 3161 75 1 3167 3169
subst 3153 5 0 2902 3170
subst 3153 0 113 3160 3171
mp 244 498 3172
intro 3173
mp 3104 3151 3174
intro 3175
dne 3176
intro 3177
intro 3178
gen 3179
gen 3180
gen 3181
gen 3182
mp 400 3103 3183
intro 3184
mp 384 498 498
intro 3186
intro 3187
mp 386 498 3188
intro 3189
dne 3190
mp 263 3191 498
= 161 128
imp 3193 95
all 3194
imp 3195 95
= 3152 128
imp 3197 95
imp 3196 3198
imp 3199 95
+ 464 20
= 3201 315
imp 3202 95
all 3203
imp 3204 95
imp 3205 95
imp 3196 3206
imp 3207 95
imp 340 3203
imp 3209 95
+ 460 0
= 3211 429
imp 3212 95
imp 3024 3213
imp 3214 95
= 8 20
imp 3216 95
imp 885 3217
= 161 315
imp 3219 95
all 3220
imp 3221 95
+ 341 8
= 3223 315
imp 3224 95
imp 3222 3225
imp 3226 95
= 336 429
imp 3228 95
all 3229
imp 3230 95
+ 460 20
= 3232 429
imp 3233 95
imp 3231 3234
imp 3235 95
+ 2471 0
= 3237 429
imp 3238 95
imp 3024 3239
imp 3240 95
= 128 8
imp 3242 359
imp 3243 95
imp 3241 3244
imp 3236 3245
= 314 2611
imp 3247 95
all 3248
imp 3249 95
+ 2477 113
= 3251 2611
imp 3252 95
imp 3250 3253
imp 3254 95
= 10 2611
imp 3256 95
all 3257
imp 3258 95
+ 2546 0
= 3260 2611
imp 3261 95
imp 3259 3262
imp 3263 95
= 315 8
imp 885 95
imp 3265 3266
imp 3267 95
imp 3264 3268
imp 3255 3269
all 3270
= 336 2816
imp 3272 95
all 3273
imp 3274 95
* 2611 429
+ 3276 20
= 3277 2816
imp 3278 95
imp 3275 3279
imp 3280 95
= 10 2816
imp 3282 95
all 3283
imp 3284 95
+ 2612 0
= 3286 2816
imp 3287 95
imp 3285 3288
imp 3289 95
= 429 8
imp 3291 359
imp 3292 95
imp 3290 3293
imp 3281 3294
all 3295
all 3296
v n9
= 336 3298
imp 3299 95
all 3300
imp 3301 95
* 2816 113
+ 3303 20
= 3304 3298
imp 3305 95
imp 3302 3306
imp 3307 95
= 10 3298
imp 3309 95
all 3310
imp 3311 95
* 2816 8
+ 3313 0
= 3314 3298
imp 3315 95
imp 3312 3316
imp 3317 95
imp 3318 361
imp 3308 3319
all 3320
all 3321
all 3322
v n10
= 342 3324
imp 3325 95
imp 340 3326
imp 3327 95
= 352 3324
imp 3329 95
imp 350 3330
imp 3331 95
imp 3332 361
imp 3328 3333
all 3334
all 3335
all 3336
all 3337
spec 368 315 498
spec 3338 128 3339
spec 3323 113 3340
spec 3297 8 3341
spec 3271 0 3342
spec 3246 20 3343
mp 3227 3344 498
mp 3210 3345 498
mp 3216 498 498
intro 3347
intro 3348
mp 3218 3346 3349
intro 3350
dne 3351
subst 3215 8 20 3352 498
intro 3353
mp 340 498 498
mp 3202 3355 498
intro 3356
mp 3210 3354 3357
mp 346 498 3358
intro 3359
gen 3360
mp 3204 498 3361
intro 3362
dne 3363
intro 3364
mp 3205 498 498
intro 3366
intro 3367
mp 3207 498 3368
intro 3369
dne 3370
mp 3205 3365 3371
intro 3372
mp 3196 498 498
intro 3374
intro 3375
mp 3207 498 3376
intro 3377
dne 3378
mp 3196 3373 3379
intro 3380
= 8 128
imp 2982 3382
imp 2987 3208
imp 3384 95
imp 3383 3385
mp 3384 498 498
intro 3387
intro 3388
mp 3386 498 3389
intro 3390
dne 3391
mp 2987 3392 498
mp 3208 3381 3393
intro 3394
mp 377 498 498
intro 3396
intro 3397
mp 379 498 3398
intro 3399
dne 3400
mp 377 3395 3401
intro 3402
mp 374 498 498
intro 3404
intro 3405
mp 379 498 3406
intro 3407
dne 3408
mp 374 3403 3409
intro 3410
mp 380 3411 498
mp 3200 498 3412
intro 3413
gen 3414
mp 382 3192 3415
intro 3416
dne 3417
intro 3418
intro 3419
intro 3420
gen 3421
gen 3422
gen 3423
gen 3424
mp 394 3185 3425
intro 3426
= 315 185
imp 3428 95
all 3429
spec 213 128 498
= 208 220
imp 3432 95
all 3433
imp 3434 95
= 208 313
imp 3436 95
all 3437
imp 3438 95
= 314 8
imp 3440 95
all 3441
imp 3442 95
imp 3443 212
imp 3439 3444
spec 2381 160 2382
spec 3445 128 3446
imp 103 218
spec 167 1 498
spec 3448 20 3449
mp 3129 3450 3135
mp 3435 3447 3451
intro 3355
intro 3453
mp 345 498 3454
intro 3455
dne 3456
mp 340 3452 3457
mp 3020 3431 3458
= 128 20
imp 357 95
imp 3460 3461
imp 3462 95
= 314 9
imp 3464 95
all 3465
imp 3466 95
* 185 128
+ 3468 113
= 3469 429
imp 3470 95
imp 3467 3471
imp 3472 95
* 185 20
+ 3474 8
= 3475 429
imp 3476 95
imp 165 3477
imp 3478 95
= 114 315
imp 3480 95
all 3481
imp 3482 95
= 2743 113
imp 3484 95
all 3485
imp 3486 95
= 2842 8
imp 3488 95
all 3489
imp 3490 95
= 11 429
imp 3492 95
all 3493
imp 3494 95
= 315 0
imp 3495 3496
imp 3491 3497
spec 206 128 498
spec 3498 20 3499
= 336 160
imp 3501 95
all 3502
imp 3503 95
* 9 113
+ 3505 20
= 3506 2611
+ 64 128
= 3508 2611
= 11 128
imp 3510 95
all 3511
imp 3512 95
imp 3509 3513
imp 3507 3514
imp 3504 3515
= 314 220
imp 3517 95
all 3518
imp 3519 95
* 160 8
+ 3521 113
= 3522 2816
* 160 0
+ 3524 315
= 3525 2816
imp 3526 196
imp 3523 3527
imp 3520 3528
all 3529
+ 316 0
= 3531 313
imp 3532 95
all 3533
imp 3534 95
* 220 8
+ 3536 128
= 3537 3298
+ 225 20
= 3539 3298
imp 3540 196
imp 3538 3541
imp 3535 3542
all 3543
all 3544
= 322 3324
= 325 3324
imp 3547 196
imp 3546 3548
imp 320 3549
all 3550
all 3551
all 3552
v n11
= 322 3554
= 325 3554
imp 3556 196
imp 3555 3557
imp 320 3558
all 3559
all 3560
all 3561
all 3562
spec 334 429 498
spec 3563 0 3564
spec 3553 8 3565
spec 3545 113 3566
spec 3530 20 3567
spec 3516 128 3568
mp 165 3569 498
mp 3476 3570 498
mp 3470 3571 498
mp 3487 3500 3572
= 3531 160
imp 3574 95
all 3575
imp 3576 95
* 9 315
+ 3578 128
= 3579 2611
+ 64 20
= 3581 2611
imp 3582 3495
imp 3580 3583
imp 3577 3584
s 429
+ 3586 0
= 3587 220
imp 3588 95
all 3589
imp 3590 95
+ 3521 315
= 3592 2816
+ 3524 113
= 3594 2816
imp 3595 196
imp 3593 3596
imp 3591 3597
all 3598
s 2611
+ 3600 0
= 3601 313
imp 3602 95
all 3603
imp 3604 95
+ 3536 429
= 3606 3298
imp 3607 3541
imp 3605 3608
all 3609
all 3610
spec 3553 113 3565
spec 3611 8 3612
spec 3599 128 3613
spec 3585 20 3614
mp 3467 3615 498
mp 3470 3616 498
mp 3476 3617 498
mp 3483 3573 3618
mp 3460 498 3619
+ 3468 8
= 3469 3621
= 2642 45
imp 3623 3460
= 2744 16
imp 3625 3265
all 3626
spec 49 113 498
spec 3627 8 3628
spec 3624 3468 3629
= 3579 0
= 2611 0
= 3506 3581
refl 128
law 3634
subst 3038 128 20 3619 3635
refl 3475
law 3637
subst 3633 20 128 3636 3638
= 0 3506
subst 3640 3475 429 498 3638
subst 3632 3475 3621 3639 3641
subst 3631 429 3621 3642 498
mp 3622 3630 3643
mp 357 3620 3644
intro 3645
intro 3646
mp 3476 498 498
intro 3648
intro 3649
mp 3478 498 3650
intro 3651
dne 3652
mp 3476 3647 3653
intro 3654
mp 165 498 498
intro 3656
intro 3657
mp 3478 498 3658
intro 3659
dne 3660
mp 165 3655 3661
intro 3662
= 336 8
imp 3664 95
all 3665
imp 3666 95
+ 2670 20
= 3668 2611
imp 3669 95
imp 3667 3670
imp 3671 95
subst 3672 315 185 498 498
mp 3479 3663 3673
intro 3674
mp 3470 498 498
intro 3676
intro 3677
mp 3472 498 3678
intro 3679
dne 3680
mp 3470 3675 3681
intro 3682
mp 3467 498 498
intro 3684
intro 3685
mp 3472 498 3686
intro 3687
dne 3688
mp 3467 3683 3689
intro 3690
= 3531 8
imp 3692 95
all 3693
imp 3694 95
+ 2519 128
= 3696 2611
imp 3697 95
imp 3695 3698
imp 3699 95
subst 3700 315 185 498 498
mp 3473 3691 3701
mp 3463 498 3702
intro 3703
gen 3704
mp 3430 3459 3705
intro 3706
dne 3707
intro 3708
intro 3709
gen 3710
gen 3711
gen 3712
gen 3713
gen 3714
gen 3715
mp 369 3427 3716
intro 3717
* 316 20
+ 3719 128
s 3720
+ 3721 0
= 3722 3720
imp 3723 95
all 3724
imp 3725 95
spec 173 322 498
* 316 8
+ 3728 113
+ 3729 0
= 3730 3720
imp 3731 95
all 3732
imp 3733 95
= 3722 3729
imp 3735 95
all 3736
imp 3737 95
* 3586 113
+ 3739 315
s 3740
+ 3741 0
* 3586 20
+ 3743 128
= 3742 3744
imp 3745 95
all 3746
imp 3747 95
+ 3744 0
= 3749 8
imp 3750 95
all 3751
imp 3752 95
= 3742 8
imp 3754 95
all 3755
imp 3756 95
imp 3753 3757
imp 3748 3758
* 3600 128
+ 3760 429
s 3761
+ 3762 0
= 3763 20
imp 3764 95
all 3765
imp 3766 95
= 3763 8
imp 3768 95
all 3769
imp 3770 95
imp 109 3771
imp 3767 3772
all 3773
s 322
spec 126 3775 498
spec 3774 325 3776
spec 3759 322 3777
+ 3719 316
+ 3779 0
= 3780 3729
imp 3781 95
all 3782
imp 3783 95
= 3722 3779
imp 3785 95
all 3786
imp 3787 95
+ 3739 3586
= 3742 3789
imp 3790 95
all 3791
imp 3792 95
+ 3789 0
= 3794 8
imp 3795 95
all 3796
imp 3797 95
imp 3798 3757
imp 3793 3799
+ 321 313
spec 3774 3801 3776
spec 3800 325 3802
+ 3719 313
+ 3804 0
= 3805 3779
imp 3806 95
all 3807
imp 3808 95
= 3722 3804
imp 3810 95
all 3811
imp 3812 95
+ 3739 316
= 3742 3814
imp 3815 95
all 3816
imp 3817 95
+ 3814 0
= 3819 8
imp 3820 95
all 3821
imp 3822 95
imp 3823 3757
imp 3818 3824
+ 321 220
spec 3774 3826 3776
spec 3825 3801 3827
= 3775 3826
= 3721 0
imp 3830 3757
spec 111 3775 498
spec 3831 3826 3832
= 0 3804
addS 321 113
law 3835
refl 3826
law 3837
subst 3834 3826 3775 3836 3838
mp 3829 3833 3839
mp 3813 3828 3840
+ 3719 0
= 3842 3719
imp 3843 95
all 3844
imp 3845 95
+ 3739 0
= 3847 3739
imp 3848 95
all 3849
imp 3850 95
+ 3739 8
= 3819 3852
imp 3853 95
all 3854
imp 3855 95
imp 3695 3856
imp 3851 3857
+ 3760 0
= 3859 3760
imp 3860 95
all 3861
imp 3862 95
+ 3760 20
+ 3864 0
+ 3760 8
= 3865 3866
imp 3867 95
all 3868
imp 3869 95
imp 109 3870
imp 3863 3871
all 3872
s 2816
* 3874 315
+ 3875 0
= 3876 113
imp 3877 95
all 3878
imp 3879 95
+ 3875 20
+ 3881 0
= 3882 136
imp 3883 95
all 3884
imp 3885 95
imp 109 3886
imp 3880 3887
all 3888
all 3889
spec 145 321 498
spec 3890 321 3891
spec 3873 220 3892
spec 3858 313 3893
spec 98 321 498
mp 3846 3894 3895
mp 320 3896 498
mp 3809 3841 3897
mp 3788 3803 3898
+ 3728 0
= 3900 3729
imp 3901 95
all 3902
imp 3903 95
= 3780 3728
imp 3905 95
all 3906
imp 3907 95
= 3794 3743
imp 3909 95
all 3910
imp 3911 95
+ 3743 0
= 3913 8
imp 3914 95
all 3915
imp 3916 95
imp 3917 3798
imp 3912 3918
+ 3760 3600
+ 3920 0
= 3921 20
imp 3922 95
all 3923
imp 3924 95
= 3921 8
imp 3926 95
all 3927
imp 3928 95
imp 109 3929
imp 3925 3930
all 3931
spec 126 3801 498
spec 3932 324 3933
spec 3919 325 3934
* 316 160
+ 3936 0
= 3937 3728
imp 3938 95
all 3939
imp 3940 95
= 3780 3936
imp 3942 95
all 3943
imp 3944 95
* 3586 220
= 3794 3946
imp 3947 95
all 3948
imp 3949 95
+ 3946 0
= 3951 8
imp 3952 95
all 3953
imp 3954 95
imp 3955 3798
imp 3950 3956
* 313 9
spec 3932 3958 3933
spec 3957 324 3959
= 3801 3958
= 3779 0
imp 3962 3798
spec 111 3801 498
spec 3963 3958 3964
= 0 3936
mulS 313 8
law 3967
refl 3958
law 3969
subst 3966 3958 3801 3968 3970
mp 3961 3965 3971
mp 3945 3960 3972
= 3531 316
imp 3974 95
all 3975
imp 3976 95
= 3587 3586
imp 3978 95
all 3979
imp 3980 95
* 3586 8
= 3951 3982
imp 3983 95
all 3984
imp 3985 95
imp 3667 3986
imp 3981 3987
= 3601 3600
imp 3989 95
all 3990
imp 3991 95
* 3600 20
+ 3993 0
* 3600 8
= 3994 3995
imp 3996 95
all 3997
imp 3998 95
imp 109 3999
imp 3992 4000
all 4001
+ 3874 0
= 4003 113
imp 4004 95
all 4005
imp 4006 95
* 3874 20
+ 4008 0
= 4009 149
imp 4010 95
all 4011
imp 4012 95
imp 109 4013
imp 4007 4014
all 4015
all 4016
spec 158 313 498
spec 4017 313 4018
spec 4002 9 4019
spec 3988 0 4020
spec 98 313 498
mp 3977 4021 4022
mp 178 4023 498
mp 3941 3973 4024
mp 3908 3935 4025
= 325 325
spec 3902 20 498
refl 325
law 4029
mp 4027 4028 4030
intro 4031
mp 3904 4026 4032
mp 3784 3899 4033
mp 3738 3778 4034
= 325 322
= 3729 0
imp 4037 3753
spec 111 325 498
spec 4038 322 4039
= 0 3720
refl 322
law 4042
subst 4041 322 315 498 4043
subst 4037 315 322 4044 498
mp 4036 4040 4045
mp 3734 4035 4046
mp 3726 3727 4047
intro 4048
mp 178 4049 2687
intro 4050
dne 4051
intro 4052
intro 4053
intro 4054
gen 4055
gen 4056
gen 4057
gen 4058
gen 4059
gen 4060
mp 335 3718 4061
intro 4062
= 0 8
imp 4064 95
spec 202 0 498
spec 201 8 4066
imp 122 95
= 11 113
imp 4069 95
all 4070
imp 4071 95
imp 4068 4072
spec 198 8 498
spec 4073 0 4074
mp 192 4075 498
mp 196 4067 4076
imp 358 122
spec 111 8 498
spec 4078 0 4079
refl 0
law 4081
subst 4064 0 8 498 4082
mp 105 4080 4083
mp 109 498 4084
intro 4085
mp 4065 4077 4086
intro 4087
gen 4088
gen 4089
mp 312 4063 4090
intro 4091
= 243 128
imp 4093 95
imp 242 4094
imp 4095 95
imp 4096 95
all 4097
imp 4098 95
imp 4099 95
all 4100
imp 4101 95
imp 212 4102
spec 255 8 498
spec 4103 0 4104
spec 3132 0 3133
spec 103 0 498
mp 103 4106 4107
subst 183 1 0 498 1374
mp 183 498 4109
intro 4110
mp 3130 4108 4111
mp 212 4105 4112
imp 2960 95
imp 3012 95
all 4115
imp 4116 95
spec 4115 0 498
imp 380 3012
imp 356 3051
all 4120
imp 3114 3078
all 4122
all 4123
spec 280 113 498
spec 4124 20 4125
spec 4121 8 4126
spec 4119 0 4127
mp 247 4128 498
mp 276 4118 4129
intro 4130
mp 4117 498 4131
intro 4132
gen 4133
mp 249 498 4134
intro 4135
dne 4136
mp 4114 498 4137
intro 4138
gen 4139
mp 252 4113 4140
intro 4141
dne 4142
mp 307 498 4143
intro 4144
= 8 8
imp 183 4146
+ 65 20
= 4148 20
imp 4149 95
all 4150
imp 4151 95
imp 4152 95
imp 178 4153
imp 4154 95
imp 212 4155
imp 4156 95
imp 4147 4157
imp 4158 95
spec 305 8 498
refl 8
law 4161
intro 4162
mp 4147 498 4163
imp 212 3130
spec 181 1 498
spec 4165 0 4166
mp 212 4167 498
subst 4064 0 1 498 4082
mp 1168 4168 4169
intro 4170
dne 4171
intro 4172
mp 4156 4164 4173
intro 4174
mp 4159 4160 4175
intro 4176
mp 307 498 4177
intro 4178
mp 184 4145 4179
intro 4180
dne 4181
gen 4182
gen 4183
mp 309 4092 4184
intro 4185
spec 4165 20 4166
= 208 160
imp 4188 95
all 4189
imp 4190 95
imp 178 212
imp 4191 4192
spec 2381 185 2382
spec 4193 20 4194
spec 3448 0 3449
mp 103 4196 4107
mp 218 4195 4197
mp 242 498 498
intro 4199
intro 4200
mp 246 498 4201
intro 4202
dne 4203
mp 242 4198 4204
mp 263 4187 4205
refl 20
law 4207
subst 258 20 1 498 4208
mp 3124 4206 4209
intro 4210
dne 4211
intro 4212
mp 259 498 4213
mp 242 498 4204
spec 267 8 498
mp 246 498 3146
intro 4217
dne 4218
mp 244 4216 4219
intro 4220
mp 269 4215 4221
intro 4222
intro 4223
mp 273 4214 4224
intro 4225
intro 4226
gen 4227
gen 4228
gen 4229
gen 4230
mp 281 4186 4231
intro 4232
spec 213 0 498
mp 212 4234 498
= 2484 128
imp 4236 95
imp 374 4237
imp 4238 95
imp 4239 95
all 4240
imp 4241 95
imp 4242 95
all 4243
imp 4244 95
= 243 315
imp 4246 95
imp 242 4247
imp 4248 95
imp 4249 95
all 4250
imp 4251 95
imp 4252 95
all 4253
imp 4254 95
subst 283 8 185 498 4162
= 10 160
imp 4257 95
all 4258
imp 4259 95
+ 3524 8
= 4261 128
imp 4262 95
all 4263
imp 4264 95
imp 4265 95
imp 4260 4266
imp 4267 95
imp 4268 95
all 4269
spec 237 0 498
spec 236 20 4271
= 10 313
imp 4273 95
all 4274
imp 4275 95
+ 3536 0
= 4277 315
imp 4278 95
imp 4276 4279
imp 4280 95
imp 4281 95
all 4282
imp 4283 95
imp 4284 95
all 4285
imp 4286 95
= 10 316
imp 4288 95
all 4289
imp 4290 95
+ 321 0
= 4292 429
imp 4293 95
imp 4291 4294
imp 4295 95
imp 4296 95
all 4297
imp 4298 95
imp 4299 95
all 4300
imp 4301 95
spec 4300 0 498
= 161 220
imp 4304 95
all 4305
imp 4306 95
imp 4307 4263
imp 4308 95
spec 4282 8 498
mp 4307 498 498
mp 4262 4311 498
intro 4312
mp 4309 4310 4313
intro 4314
mp 4284 4303 4315
intro 4316
mp 4302 498 4317
intro 4318
gen 4319
mp 4264 498 4320
intro 4321
dne 4322
intro 4323
mp 4265 498 498
intro 4325
intro 4326
mp 4267 498 4327
intro 4328
dne 4329
mp 4265 4324 4330
intro 4331
mp 4260 498 498
intro 4333
intro 4334
mp 4267 498 4335
intro 4336
dne 4337
mp 4260 4332 4338
intro 4339
mp 4268 4340 498
mp 4287 498 4341
intro 4342
gen 4343
mp 4270 4272 4344
intro 4345
dne 4346
subst 4255 185 8 4256 4347
mp 4245 498 4348
intro 4349
gen 4350
mp 188 4235 4351
intro 4352
dne 4353
intro 4354
gen 4355
gen 4356
mp 256 4233 4357
intro 4358
= 226 160
imp 4360 95
all 4361
imp 4362 95
imp 4363 95
imp 224 4364
imp 4365 95
imp 4366 95
all 4367
imp 4368 95
imp 236 4369
all 4370
= 4261 1
imp 4372 95
all 4373
imp 4374 95
imp 4375 95
imp 4260 4376
imp 4377 95
imp 4378 95
all 4379
imp 4380 95
ind 236
+ 64 1
= 4383 1
imp 4384 95
all 4385
imp 4386 95
imp 4387 95
imp 218 4388
imp 4389 95
spec 4379 1 498
spec 218 0 498
mp 218 498 4392
* 185 1
+ 4394 1
= 4395 1
spec 4385 1 498
* 9 1
+ 4398 1
= 4399 0
mul0 185
law 4401
add0 4394
law 4403
subst 4400 4394 1 4402 4404
mp 4396 4397 4405
intro 4406
mp 4387 4393 4407
intro 4408
mp 4390 4391 4409
intro 4410
mp 4381 4382 4411
+ 324 8
= 4413 220
imp 4414 95
all 4415
imp 4416 95
imp 4417 95
imp 4276 4418
imp 4419 95
imp 4420 95
all 4421
imp 4422 95
mp 230 498 498
intro 4424
intro 4425
mp 232 498 4426
intro 4427
dne 4428
* 316 0
+ 4430 8
= 4431 313
imp 4432 95
all 4433
imp 4434 95
imp 4435 95
imp 4291 4436
imp 4437 95
imp 4438 95
all 4439
imp 4440 95
= 9 220
imp 4442 95
s 160
+ 4444 0
= 4445 313
imp 4446 95
all 4447
imp 4448 95
+ 324 160
= 4450 220
imp 4451 95
all 4452
imp 4453 95
imp 4454 95
imp 4449 4455
imp 4456 95
spec 4439 9 498
= 161 313
imp 4459 95
all 4460
imp 4461 95
= 160 0
imp 4463 95
s 220
+ 4465 0
= 4466 8
imp 4467 95
all 4468
imp 4469 95
imp 4464 4470
imp 3667 4471
spec 202 9 498
spec 4472 220 4473
mp 4462 4474 498
mp 4443 4475 498
mp 4449 498 4476
+ 225 9
= 4478 160
spec 4452 0 498
+ 321 160
= 4481 0
s 226
+ 321 20
s 4484
= 4485 185
refl 4483
law 4487
subst 4486 226 20 498 4488
addS 225 8
law 4490
subst 4482 4483 160 4489 4491
mp 4479 4480 4492
intro 4493
mp 4454 4477 4494
intro 4495
mp 4457 4458 4496
intro 4497
mp 4441 498 4498
intro 4499
+ 324 1
= 4501 220
imp 4502 95
all 4503
imp 4504 95
imp 4505 95
imp 3439 4506
imp 4507 95
spec 4439 1 498
spec 218 113 498
mp 3439 498 4510
* 220 185
+ 4512 1
= 4513 160
spec 4503 185 498
+ 3958 1
= 4516 0
+ 225 220
= 3801 0
+ 70 0
+ 70 160
= 4520 4521
= 0 313
= 0 160
refl 9
law 4525
subst 4524 9 220 498 4526
refl 220
law 4528
subst 4523 220 9 4527 4529
+ 64 9
refl 4531
law 4532
subst 4522 9 220 4530 4533
subst 4519 4478 160 4492 4534
mulS 220 0
law 4536
add0 4512
law 4538
subst 4517 4512 4518 4537 4539
subst 4517 4518 160 4535 4540
mp 4514 4515 4541
intro 4542
mp 4505 4511 4543
intro 4544
mp 4508 4509 4545
intro 4546
mp 4441 498 4547
intro 4548
mp 4443 4500 4549
intro 4550
dne 4551
mp 4441 498 4552
intro 4553
gen 4554
mp 229 4429 4555
intro 4556
dne 4557
intro 4558
mp 224 498 498
intro 4560
intro 4561
mp 232 498 4562
intro 4563
dne 4564
mp 224 4559 4565
mp 4423 498 4566
intro 4567
gen 4568
mp 235 498 4569
intro 4570
dne 4571
intro 4572
gen 4573
mp 4371 4412 4574
gen 4575
mp 238 4359 4576
intro 4577
gen 4197
mp 219 4578 4579
intro 4580
spec 190 0 498
mp 184 4582 4171
intro 4583
gen 4584
mp 214 4581 4585
intro 4586
= 161 20
imp 4588 95
all 4589
imp 4590 95
spec 173 8 498
= 336 20
imp 4593 95
all 4594
imp 4595 95
imp 109 3667
imp 4596 4597
= 314 20
imp 4599 95
all 4600
imp 4601 95
imp 109 3443
imp 4602 4603
all 4604
spec 126 9 498
spec 4605 0 4606
spec 4598 8 4607
imp 359 3667
imp 122 4609
spec 202 8 498
spec 4610 0 4611
mp 109 4612 498
mp 179 4613 498
mp 178 4608 4614
mp 196 4615 498
mp 4591 4592 4616
intro 4617
dne 4618
intro 4619
intro 4620
gen 4621
gen 4622
mp 207 4587 4623
intro 4624
mp 184 4582 498
spec 2309 0 498
+ 313 8
= 4628 0
= 0 134
refl 136
law 4631
subst 4630 136 20 498 4632
subst 258 20 136 4633 4208
= 4628 129
+ 57 2945
+ 113 185
+ 128 9
= 0 4638
= 4638 0
+ 113 208
+ 128 1393
= 4642 0
+ 57 114
+ 128 8
+ 57 4645
= 4646 208
= 129 2642
spec 18 113 498
spec 4648 0 4649
refl 4644
law 4651
subst 4647 114 2945 4650 4652
+ 128 208
+ 57 129
= 4654 4655
+ 315 11
+ 8 2743
= 4657 4658
all 4659
spec 37 113 498
spec 4660 57 4661
spec 4656 0 4662
subst 4643 4644 4636 4653 4663
= 4638 129
refl 4637
law 4666
subst 4665 185 208 2934 4667
subst 4640 4641 4636 4664 4668
subst 4639 4637 4636 4669 4667
+ 1002 0
+ 57 128
+ 4672 8
= 4673 0
+ 4672 0
= 4675 4655
+ 1393 0
+ 57 11
= 4677 4678
all 4679
spec 26 57 498
spec 4680 113 4681
spec 4676 0 4682
subst 4674 4644 4636 4653 4683
= 4628 16
= 313 0
+ 113 57
spec 4648 57 4649
+ 128 57
= 0 4689
= 4689 0
+ 113 1
s 4692
+ 128 1
s 4694
= 4695 185
add0 113
law 4697
refl 4693
law 4699
subst 4696 4692 113 4698 4700
addS 113 1
law 4702
subst 4691 4693 220 4701 4703
refl 4687
law 4705
subst 4690 4687 220 4704 4706
subst 4686 4687 1002 4688 4707
refl 336
law 4709
subst 4685 220 1002 4708 4710
subst 4629 4671 4636 4684 4711
subst 4629 4636 4637 4670 4712
subst 4635 185 8 4256 4713
subst 4629 136 20 4634 4714
mp 4593 4627 4715
intro 4716
mp 2311 498 4717
intro 4718
gen 4719
mp 188 4626 4720
intro 4721
dne 4722
mp 4596 498 4723
intro 4724
= 113 114
= 0 4692
+ 20 1
add0 20
law 4729
refl 4728
law 4731
subst 4727 4728 20 4730 4732
subst 4726 1 0 4169 4733
subst 885 28 8 498 4734
mp 40 498 4735
intro 4736
dne 4737
mp 4596 498 4738
intro 4739
mp 184 4725 4740
intro 4741
dne 4742
mp 4596 498 4743
intro 4744
gen 4745
mp 108 498 4746
intro 4747
dne 4748
intro 4749
intro 4750
gen 4751
gen 4752
mp 203 4625 4753
intro 4754
= 11 160
imp 4756 95
all 4757
imp 4758 95
imp 449 4759
all 4760
imp 198 4761
all 4762
imp 103 95
= 11 1
imp 4765 95
all 4766
imp 4767 95
imp 4764 4768
all 4769
ind 198
mp 103 498 4107
intro 4772
dne 4773
intro 4774
gen 4775
mp 4770 4771 4776
= 28 220
imp 4778 95
all 4779
imp 4780 95
= 11 313
imp 4782 95
all 4783
imp 4784 95
spec 167 0 498
spec 166 20 4786
= 129 8
imp 4788 95
all 4789
imp 4790 95
imp 4791 95
imp 4792 3513
spec 4793 0 498
imp 4791 3467
spec 167 20 498
spec 4795 0 4796
mp 122 4797 498
subst 3443 185 8 4256 4798
mp 4596 498 4799
intro 4800
mp 4068 4794 4801
mp 4072 4787 4802
subst 4785 185 8 4256 4803
mp 4781 498 4804
intro 4805
gen 4806
mp 188 4626 4807
intro 4808
dne 4809
mp 4759 498 4810
intro 4811
= 11 220
imp 4813 95
all 4814
imp 4815 95
spec 103 9 498
subst 4816 1 0 4169 4817
mp 4759 498 4818
intro 4819
mp 184 4812 4820
intro 4821
dne 4822
intro 4823
gen 4824
intro 4825
gen 4826
mp 4763 4777 4827
mp 199 4755 4828
intro 4829
= 185 1
imp 4831 95
= 9 185
imp 4833 95
all 4834
imp 4835 95
imp 4832 4836
imp 190 4837
all 4838
imp 1368 95
= 1 185
imp 4841 95
all 4842
imp 4843 95
imp 4840 4844
ind 190
mp 1368 498 1374
intro 4847
dne 4848
intro 4849
mp 4845 4846 4850
= 185 185
spec 4834 0 498
refl 185
law 4854
mp 4852 4853 4855
intro 4856
intro 4857
intro 4858
gen 4859
mp 4839 4851 4860
mp 191 4830 4861
intro 4862
mp 178 4608 498
spec 111 0 498
spec 110 8 4865
subst 283 8 0 498 4162
mp 4064 4866 4867
mp 196 4864 4868
mp 4591 4592 4869
intro 4870
intro 4871
gen 4872
gen 4873
mp 182 4863 4874
intro 4875
nz 0
law 4877
+ 8 185
= 4879 910
+ 0 9
= 4881 2
= 9 1
imp 4882 4883
+ 0 160
= 4885 16
imp 4886 1692
all 4887
spec 49 185 498
spec 4888 1 4889
spec 4884 8 4890
+ 20 9
= 4892 0
+ 160 8
= 4894 0
= 0 4728
refl 910
law 4897
subst 4896 910 8 912 4898
subst 4895 8 910 4899 498
+ 57 16
= 0 4894
+ 1039 8
= 4903 0
+ 57 21
= 4905 208
= 28 45
spec 18 8 498
spec 4907 0 4908
refl 4678
law 4910
subst 4906 11 16 4909 4911
+ 1039 0
+ 57 28
= 4913 4914
spec 4680 8 4681
spec 4915 0 4916
subst 4904 4678 4901 4912 4917
= 4894 16
spec 4907 57 4908
+ 20 57
= 0 4921
= 4921 0
s 4728
= 4924 185
refl 2923
law 4926
subst 4925 910 8 912 4927
addS 8 1
law 4929
subst 4923 2923 9 4928 4930
refl 2919
law 4932
subst 4922 2919 9 4931 4933
subst 4463 2919 1393 4920 4934
refl 10
law 4936
subst 4919 9 1393 4935 4937
subst 4895 4677 4901 4918 4938
subst 4902 10 4901 4939 4937
+ 8 208
+ 20 1393
= 4942 0
+ 20 208
= 4944 4914
+ 113 11
+ 8 114
= 4946 4947
all 4948
spec 37 8 498
spec 4949 57 4950
spec 4945 0 4951
subst 4943 4678 4901 4912 4952
= 4892 28
refl 4879
law 4955
subst 4954 185 208 2934 4956
subst 4893 4941 4901 4953 4957
subst 4893 4901 10 4940 4958
subst 4893 10 910 4900 4959
mp 4880 4891 4960
mp 4831 4878 4961
mp 95 498 4962
intro 4963
gen 4964
mp 171 498 4965
intro 4966
dne 4967
intro 4968
gen 4969
mp 174 4876 4970
intro 4971
spec 3502 0 498
+ 220 8
= 4974 185
= 0 136
refl 28
law 4977
subst 4976 28 8 498 4978
subst 283 8 28 4979 4162
= 4974 0
+ 57 45
s 28
s 136
= 0 4984
= 4984 0
+ 45 57
+ 8 113
+ 4988 57
= 4989 0
+ 0 1039
= 4941 4678
spec 37 0 498
spec 36 57 4993
spec 4992 20 4994
+ 0 4921
+ 8 4687
= 4997 11
= 114 2945
spec 18 20 498
spec 4999 57 5000
refl 4996
law 5002
subst 4998 4921 1039 5001 5003
+ 4988 0
= 5005 4947
spec 26 0 498
spec 25 20 5007
spec 5006 57 5008
subst 4990 4996 4991 5004 5009
subst 4990 4991 4982 4995 5010
s 45
= 0 4989
+ 45 1
s 5014
+ 4988 1
s 5016
= 5017 185
add0 45
law 5019
refl 5015
law 5021
subst 5018 5014 45 5020 5022
addS 45 1
law 5024
subst 4990 5015 5012 5023 5025
refl 4987
law 5027
subst 5013 4987 5012 5026 5028
= 4984 185
spec 4999 0 5000
refl 4983
law 5032
subst 5030 28 45 5031 5033
subst 4986 5012 4987 5029 5034
subst 4986 4987 4982 5011 5035
subst 4985 4983 4982 5036 5033
+ 1002 8
= 5038 0
+ 57 136
= 5040 208
refl 4914
law 5042
subst 5041 28 45 5031 5043
= 4671 4644
spec 4680 20 4681
spec 5045 0 5046
subst 5039 4914 4982 5044 5047
= 4974 16
= 220 0
= 0 4687
= 4687 0
= 4693 185
refl 4924
law 5054
subst 5053 4728 20 4730 5055
addS 20 1
law 5057
subst 5052 4924 160 5056 5058
refl 4921
law 5060
subst 5051 4921 160 5059 5061
subst 5050 4921 1039 5001 5062
refl 161
law 5064
subst 5049 160 1039 5063 5065
subst 4981 4913 4982 5048 5066
subst 4981 4982 4983 5037 5067
subst 4975 28 8 4980 5068
mp 162 4973 5069
intro 5070
mp 3504 498 5071
intro 5072
gen 5073
mp 108 498 5074
intro 5075
dne 5076
intro 5077
gen 5078
gen 5079
mp 168 4972 5080
intro 5081
+ 462 0
= 5083 147
imp 5084 95
all 5085
imp 5086 95
+ 2479 0
= 5088 462
imp 5089 95
all 5090
imp 5091 95
* 8 113
+ 5093 464
+ 462 5094
= 5095 147
spec 5090 5094 498
* 20 128
+ 5098 70
+ 2479 5099
= 5100 2670
+ 315 8
+ 429 20
= 0 5103
refl 5102
law 5105
subst 5104 5102 128 498 5106
subst 3038 128 5102 5107 3635
* 5103 8
+ 5098 5109
+ 2479 5110
* 5103 0
= 5111 5112
= 0 4645
refl 114
law 5115
subst 5114 114 20 498 5116
subst 258 20 114 5117 4208
= 5111 0
+ 5093 2497
+ 2519 5120
+ 70 5121
* 5102 114
* 5103 4645
= 0 5124
= 5124 0
+ 8 315
* 5127 2945
+ 20 429
+ 8 128
* 5129 5130
= 5131 0
+ 70 5093
+ 2519 2497
+ 5133 5134
+ 2664 5098
* 128 429
+ 2521 5137
+ 5136 5138
= 5139 0
+ 5093 5134
+ 70 5141
+ 5098 5138
+ 2664 5143
+ 2664 0
= 5144 5145
+ 5098 2764
+ 5098 0
+ 2521 5148
= 5147 5149
+ 2497 11
+ 2497 0
+ 8 5152
= 5151 5153
all 5154
spec 37 5093 498
spec 5155 2519 5156
spec 5150 2497 5157
refl 5142
law 5159
subst 5146 5141 5121 5158 5160
+ 5136 0
+ 2664 5148
= 5162 5163
+ 2665 8
+ 5165 0
+ 2665 11
= 5166 5167
all 5168
spec 26 70 498
spec 5169 5093 5170
spec 5164 5134 5171
subst 5140 5142 5122 5161 5172
* 8 2945
* 315 2945
+ 5174 5175
* 20 5130
* 429 5130
+ 5177 5178
= 5179 0
+ 5133 5175
+ 5136 5178
= 5182 5162
= 5178 0
+ 436 462
+ 2546 2479
= 5186 0
+ 2519 462
+ 2521 2479
= 5189 2764
refl 5188
law 5191
subst 5190 462 2497 2509 5192
= 5186 2513
refl 5185
law 5195
subst 5194 436 2519 2560 5196
subst 5187 5188 5134 5193 5197
* 429 11
+ 2546 434
= 5199 5200
spec 2636 0 2637
spec 5201 113 5202
subst 5184 5185 5134 5198 5203
refl 5181
law 5205
subst 5183 5175 5134 5204 5206
+ 0 5178
= 5179 5208
= 5177 0
+ 65 5093
+ 75 5098
+ 0 5098
= 5212 5213
spec 1352 0 1353
refl 5211
law 5216
subst 5214 65 70 5215 5217
* 113 11
+ 149 264
= 5219 5220
all 5221
spec 80 8 498
spec 5222 0 5223
spec 78 113 5224
subst 5210 5211 5133 5218 5225
refl 5176
law 5227
subst 5209 5174 5133 5226 5228
subst 5180 5181 5135 5207 5229
* 5129 0
+ 76 434
= 5231 5232
* 136 0
+ 264 65
= 5234 5235
all 5236
spec 86 8 498
spec 5237 315 5238
spec 5233 2945 5239
subst 5132 5176 5135 5230 5240
subst 5132 5135 5122 5173 5241
* 5127 114
* 5129 4645
= 5244 5231
refl 5243
law 5246
subst 5245 114 2945 4650 5247
* 0 4645
= 5124 5249
+ 0 429
= 2842 5251
spec 18 315 498
spec 5252 8 5253
refl 5123
law 5255
subst 5250 5102 5127 5254 5256
subst 5126 5243 5128 5248 5257
subst 5126 5128 5122 5242 5258
subst 5125 5123 5122 5259 5256
+ 2519 5093
+ 70 5261
+ 2497 5262
+ 2521 5098
+ 2664 5264
+ 5137 5265
= 5266 0
+ 2497 5261
+ 70 5268
+ 5137 5264
+ 2664 5270
= 5271 5145
= 5270 0
+ 2497 5093
+ 2519 5274
+ 5137 5098
+ 2521 5276
= 5277 2764
+ 5137 0
+ 0 5137
= 5279 5280
spec 18 2497 498
spec 5281 5093 5282
refl 5275
law 5284
subst 5278 5274 5120 5283 5285
+ 5137 2764
+ 2521 5279
= 5287 5288
* 315 2611
+ 5290 11
+ 5290 0
+ 8 5292
= 5291 5293
all 5294
spec 37 2497 498
spec 5295 2519 5296
spec 5289 5093 5297
subst 5273 5275 5121 5286 5298
refl 5269
law 5300
subst 5272 5268 5121 5299 5301
+ 5137 5145
+ 2664 5279
= 5303 5304
spec 5295 70 5296
spec 5305 5261 5306
subst 5267 5269 5122 5302 5307
* 5102 0
+ 5093 5309
+ 2497 5310
+ 5137 5110
= 5312 5279
= 5110 0
+ 70 2519
+ 5093 5315
+ 2664 2521
+ 5098 5317
= 5318 0
+ 5093 2519
+ 70 5320
+ 5098 2521
+ 2664 5322
= 5323 5145
= 5148 5213
spec 18 5093 498
spec 5325 2519 5326
refl 5321
law 5328
subst 5324 5320 5261 5327 5329
+ 5098 5145
= 5331 5163
spec 5155 70 5156
spec 5332 2519 5333
subst 5319 5321 5262 5330 5334
= 5110 5148
= 5109 0
* 5127 0
* 5129 8
= 5339 0
+ 65 436
+ 75 2546
= 5342 0
+ 70 436
+ 2664 2546
= 5345 5145
refl 5344
law 5347
subst 5346 436 2519 2560 5348
+ 0 2546
= 5342 5350
refl 5341
law 5352
subst 5351 65 70 5215 5353
subst 5343 5344 5315 5349 5354
spec 5233 0 5239
subst 5340 5341 5315 5355 5356
= 5109 70
refl 5309
law 5359
subst 5358 5102 5127 5254 5360
subst 5337 5338 5315 5357 5361
refl 5310
law 5363
subst 5336 5309 5315 5362 5364
subst 5314 5316 5262 5335 5365
refl 5311
law 5367
subst 5313 5310 5262 5366 5368
+ 0 5110
= 5111 5370
+ 462 5310
refl 5372
law 5373
subst 5371 462 2497 2509 5374
subst 5119 5311 5263 5369 5375
subst 5119 5263 5122 5308 5376
subst 5119 5122 5123 5260 5377
subst 5113 114 20 5118 5378
subst 5101 5102 128 5108 5379
mp 5096 5097 5380
intro 5381
mp 5092 498 5382
intro 5383
gen 5384
mp 117 498 5385
intro 5386
dne 5387
mp 5087 498 5388
intro 5389
gen 5390
mp 132 498 5391
intro 5392
dne 5393
intro 5394
intro 5395
gen 5396
gen 5397
gen 5398
gen 5399
mp 159 5082 5400
intro 5401
+ 315 113
+ 5403 0
= 5404 134
imp 5405 95
all 5406
imp 5407 95
+ 429 128
+ 5409 0
= 5410 5403
imp 5411 95
all 5412
imp 5413 95
+ 5403 11
= 5415 134
spec 5412 11 498
+ 5409 21
= 5418 2945
+ 5103 0
= 5418 5420
= 5418 0
+ 113 315
+ 8 5423
+ 0 5424
+ 5102 114
+ 5103 4645
= 0 5427
= 5427 0
+ 5127 2945
+ 5129 5130
= 5431 0
+ 0 5423
+ 8 5433
spec 4949 0 4950
spec 35 5423 5435
+ 315 2945
+ 8 5437
+ 429 5130
+ 20 5439
= 5440 28
= 5439 0
+ 0 5403
+ 8 5409
= 5444 11
spec 5252 113 5253
refl 5443
law 5447
subst 5445 5403 5423 5446 5448
+ 2611 11
+ 8 2792
= 5450 5451
all 5452
spec 37 315 498
spec 5453 0 5454
spec 2844 113 5455
subst 5442 5443 5433 5449 5456
refl 5438
law 5458
subst 5441 5437 5433 5457 5459
+ 5129 0
+ 20 2842
= 5461 5462
+ 136 0
= 5464 4946
all 5465
spec 26 8 498
spec 5466 315 5467
spec 5463 2945 5468
subst 5432 5438 5434 5460 5469
subst 5432 5434 5425 5436 5470
+ 5127 114
+ 5129 4645
= 5473 5461
refl 5472
law 5475
subst 5474 114 2945 4650 5476
+ 0 4645
= 5427 5478
refl 5426
law 5480
subst 5479 5102 5127 5254 5481
subst 5429 5472 5430 5477 5482
subst 5429 5430 5425 5471 5483
subst 5428 5426 5425 5484 5481
+ 5423 16
+ 128 429
+ 5487 2939
= 5488 0
+ 0 5127
+ 113 5490
+ 8 5129
+ 128 5492
= 5493 0
+ 113 5127
+ 0 5495
+ 128 5129
+ 8 5497
= 5498 11
+ 128 28
+ 20 129
= 5500 5501
spec 4660 8 4661
spec 5502 315 5503
refl 5496
law 5505
subst 5499 5495 5424 5504 5506
+ 128 11
+ 8 129
= 5508 5509
spec 4660 0 4661
spec 5510 5127 5511
subst 5494 5496 5425 5507 5512
+ 315 16
+ 113 5514
+ 429 2939
+ 128 5516
= 5517 129
= 5516 0
+ 0 5102
+ 8 5103
= 5521 11
refl 5520
law 5523
subst 5522 5102 5127 5254 5524
spec 2844 8 5455
subst 5519 5520 5490 5525 5526
refl 5515
law 5528
subst 5518 5514 5490 5527 5529
+ 5487 0
+ 128 2842
= 5531 5532
+ 5102 0
= 5534 4657
all 5535
spec 26 113 498
spec 5536 315 5537
spec 5533 16 5538
subst 5489 5515 5491 5530 5539
subst 5489 5491 5425 5513 5540
+ 5423 11
+ 5487 21
= 5543 5531
refl 5542
law 5545
subst 5544 11 16 4909 5546
+ 0 21
= 5418 5548
refl 5415
law 5550
subst 5549 5403 5423 5446 5551
subst 5422 5542 5486 5547 5552
subst 5422 5486 5425 5541 5553
subst 5422 5425 5426 5485 5554
subst 5421 114 20 5118 5555
subst 5419 5102 128 5108 5556
mp 5416 5417 5557
intro 5558
mp 5414 498 5559
intro 5560
gen 5561
mp 117 498 5562
intro 5563
dne 5564
mp 5408 498 5565
intro 5566
gen 5567
mp 132 498 5568
intro 5569
dne 5570
intro 5571
intro 5572
gen 5573
gen 5574
gen 5575
gen 5576
mp 146 5402 5577
intro 5578
= 129 20
imp 5580 95
all 5581
imp 5582 95
= 5508 20
spec 3485 11 498
+ 315 21
= 5586 0
= 5586 16
+ 315 20
= 0 5589
refl 4645
law 5591
subst 5590 4645 113 498 5592
refl 113
law 5594
subst 2961 113 4645 5593 5595
+ 0 5130
+ 4645 0
+ 5589 8
= 0 5599
= 5599 0
+ 5130 0
+ 20 315
+ 5603 8
= 5604 0
+ 8 2642
spec 35 128 5435
+ 20 5102
= 5608 28
spec 2745 0 2746
refl 5509
law 5611
subst 5609 129 2642 5610 5612
+ 5603 0
+ 20 2743
= 5614 5615
spec 5466 128 5467
spec 5616 0 5617
subst 5605 5509 5606 5613 5618
subst 5605 5606 5597 5607 5619
= 5599 16
spec 2745 8 2746
refl 5598
law 5623
subst 5621 4645 5130 5622 5624
subst 5601 5602 5597 5620 5625
subst 5600 5598 5597 5626 5624
+ 128 16
+ 315 2939
= 5629 0
+ 8 5589
= 5631 11
refl 5478
law 5633
subst 5632 4645 5130 5622 5634
spec 2845 0 2846
spec 4659 8 5636
subst 5630 5478 5597 5635 5637
= 5586 2743
refl 5508
law 5640
subst 5639 11 16 4909 5641
subst 5587 5628 5597 5638 5642
subst 5587 5597 5598 5627 5643
subst 5588 4645 113 5596 5644
subst 5587 114 20 5118 5645
mp 5584 5585 5646
intro 5647
mp 3487 498 5648
intro 5649
gen 5650
mp 117 498 5651
intro 5652
dne 5653
mp 5583 498 5654
intro 5655
gen 5656
mp 117 498 5657
intro 5658
dne 5659
intro 5660
intro 5661
gen 5662
gen 5663
gen 5664
mp 127 5579 5665
intro 5666
= 910 0
spec 107 1 498
= 4728 0
subst 5670 8 0 498 912
mp 5668 5669 5671
intro 5672
intro 5673
gen 5674
gen 5675
mp 112 5667 5676
intro 5677
spec 101 0 498
mp 6 5679 2902
intro 5680
gen 5681
mp 104 5678 5682
intro 5683
spec 96 1 498
mp 3 5685 1783
intro 5686
gen 5687
mp 99 5684 5688
intro 5689
* 75 185
* 8 185
* 20 5692
= 5691 5693
imp 90 5694
all 5695
* 65 1
* 8 51
= 5697 5698
ind 90
* 75 1
= 5701 0
* 8 1
* 20 1
= 5704 76
= 0 5703
mul0 0
law 5707
refl 51
law 5709
subst 5706 51 1 5708 5710
refl 5703
law 5712
subst 5705 1 51 5711 5713
= 0 5704
mul0 8
law 5716
subst 5715 5703 1 5717 5713
subst 1168 5703 5698 5714 5718
mul0 65
law 5720
subst 5702 1 5698 5719 5721
mp 5699 5700 5722
* 375 9
= 5724 0
+ 88 75
* 375 8
+ 5727 375
= 5728 0
+ 89 75
* 113 75
+ 5731 375
= 5732 0
+ 65 8
* 20 5734
+ 75 20
* 113 5736
= 5737 264
* 20 9
= 0 5739
mulS 8 0
law 5741
refl 5692
law 5743
subst 5740 5692 5734 5742 5744
refl 5735
law 5746
subst 5738 5734 5692 5745 5747
= 0 5737
* 113 243
+ 5731 264
= 5750 5751
* 128 11
+ 351 464
= 5753 5754
all 5755
spec 80 20 498
spec 5756 65 5757
spec 5752 8 5758
subst 5749 5735 5730 5759 5747
subst 5733 5735 5693 5748 5760
+ 0 375
= 5728 5762
refl 5726
law 5764
subst 5763 88 89 498 5765
subst 5729 5730 5693 5761 5766
mulS 75 0
law 5768
subst 5725 5726 5693 5767 5769
intro 5770
gen 5771
mp 5696 5723 5772
gen 5773
gen 5774
mp 93 5690 5775
intro 5776
* 412 8
= 5778 0
* 0 21
* 8 412
= 5781 0
+ 1351 70
+ 5093 2664
= 5784 0
+ 76 70
+ 149 2664
= 5787 2484
spec 72 0 498
spec 71 8 5789
refl 5786
law 5791
subst 5788 70 65 5790 5792
+ 0 2664
= 5784 5794
spec 71 20 5789
refl 5783
law 5797
subst 5795 1351 76 5796 5798
subst 5785 5786 83 5793 5799
* 8 114
+ 5093 65
= 5801 5802
spec 80 0 498
spec 79 20 5804
spec 5803 8 5805
subst 5782 5783 83 5800 5806
* 412 0
* 0 412
= 5808 5809
spec 72 21 498
spec 5810 0 5811
subst 5779 5780 83 5807 5812
gen 5813
gen 5814
gen 5815
mp 87 5777 5816
intro 5817
* 20 4879
* 20 185
+ 75 5820
= 5819 5821
imp 78 5822
all 5823
* 8 2
+ 65 5703
= 5825 5826
ind 78
* 20 910
= 5829 0
= 75 0
+ 65 1
+ 75 1
= 5833 243
refl 5832
law 5835
subst 5834 1 5703 5718 5836
= 0 5833
add0 65
law 5839
subst 5838 5832 65 5840 5836
subst 5831 5832 5826 5837 5841
= 5829 76
refl 5825
law 5844
subst 5843 2 0 1783 5845
subst 5830 65 5826 5842 5846
mp 5827 5828 5847
* 113 4892
= 5849 0
* 20 12
s 21
* 113 5852
= 5853 0
+ 74 20
* 113 21
+ 5856 113
= 5857 0
+ 77 20
+ 375 149
+ 5860 113
= 5861 0
+ 76 20
+ 75 5863
+ 149 113
+ 375 5865
= 5866 376
* 113 9
= 0 5868
mulS 20 0
law 5870
refl 5820
law 5872
subst 5869 5820 5863 5871 5873
refl 5864
law 5875
subst 5867 5863 5820 5874 5876
+ 5860 0
+ 375 2484
= 5878 5879
+ 3223 0
+ 341 11
= 5881 5882
all 5883
spec 26 75 498
spec 5884 76 5885
spec 5880 20 5886
subst 5862 5864 5821 5877 5887
= 5857 2945
refl 5855
law 5890
subst 5889 74 77 498 5891
subst 5858 5859 5821 5888 5892
mulS 20 11
law 5894
subst 5854 5855 5821 5893 5895
= 5849 264
addS 8 0
law 5898
refl 5819
law 5900
subst 5897 4879 12 5899 5901
subst 5850 5851 5821 5896 5902
intro 5903
gen 5904
mp 5824 5848 5905
gen 5906
gen 5907
mp 81 5818 5908
intro 5909
* 185 8
= 5692 5911
imp 71 5912
all 5913
= 51 54
ind 71
= 5703 0
= 0 615
refl 54
law 5919
subst 5918 54 1 924 5920
subst 5917 1 54 5921 5708
mp 5915 5916 5922
= 5739 0
= 5736 0
+ 70 8
* 9 20
= 0 5927
spec 68 0 498
spec 67 8 5929
refl 5911
law 5931
subst 5928 5911 5926 5930 5932
= 5736 45
refl 5734
law 5935
subst 5934 65 70 498 5936
subst 5925 5926 5911 5933 5937
subst 5924 5734 5911 5938 5742
intro 5939
gen 5940
mp 5914 5923 5941
gen 5942
mp 73 5910 5943
intro 5944
* 9 185
+ 5692 185
= 5946 5947
imp 67 5948
all 5949
+ 51 1
= 4394 5951
ind 67
= 4398 0
+ 5703 1
= 0 5955
add0 51
law 5957
refl 5951
law 5959
subst 5956 5951 51 5958 5960
subst 1168 51 5951 5961 5711
subst 5954 1 5951 5962 4402
mp 5952 5953 5963
* 160 9
= 5965 0
+ 3521 160
= 5967 0
+ 66 9
+ 75 8
+ 5970 160
= 5971 0
+ 66 8
s 5973
+ 5970 20
s 5975
= 5976 0
+ 5734 0
s 5978
+ 5736 8
s 5980
= 5981 0
+ 5734 185
+ 5736 9
= 5984 4881
refl 5983
law 5986
subst 5985 5734 5692 5745 5987
= 0 5984
addS 5734 0
law 5990
subst 5989 5983 5979 5991 5987
subst 5982 5983 5947 5988 5992
= 5976 185
+ 5970 0
+ 243 8
= 5995 5996
+ 3152 0
+ 376 8
= 5998 5999
all 6000
spec 32 65 498
spec 6001 0 6002
spec 5997 8 6003
refl 5974
law 6005
subst 5994 5973 5978 6004 6006
subst 5977 5979 5947 5993 6007
addS 66 8
law 6009
subst 5972 5974 5947 6008 6010
= 5967 4885
subst 6012 64 66 498 4533
subst 5968 5969 5947 6011 6013
mulS 9 0
law 6015
subst 5966 4531 5947 6014 6016
intro 6017
gen 6018
mp 5950 5964 6019
gen 6020
mp 69 5945 6021
intro 6022
* 57 185
= 6024 185
imp 62 6025
all 6026
ind 62
mul0 57
law 6029
mp 798 6028 6030
* 57 9
= 6032 0
= 1194 0
s 708
s 613
= 6036 0
s 61
s 476
= 6039 185
refl 6038
law 6041
subst 6040 61 0 498 6042
= 6036 185
add0 61
law 6045
refl 6035
law 6047
subst 6044 708 61 6046 6048
subst 6037 6038 185 6043 6049
addS 61 1
law 6051
subst 6034 6035 185 6050 6052
mulS 57 0
law 6054
subst 6033 1233 185 6053 6055
intro 6056
gen 6057
mp 6027 6031 6058
mp 63 6023 6059
intro 6060
= 499 0
+ 51 0
+ 5703 8
= 6064 0
= 6064 16
refl 6063
law 6067
subst 6066 51 1 5708 6068
subst 6065 5 0 2902 6069
mulS 0 1
law 6071
subst 6062 6063 0 6070 6072
gen 6073
mp 60 6061 6074
intro 6075
* 1 185
= 6077 1
imp 55 6078
all 6079
* 1 1
= 6081 1
ind 55
mul0 1
law 6084
mp 6082 6083 6085
* 1 9
= 6087 0
= 1077 0
add0 54
law 6090
subst 6089 54 1 498 6091
mulS 1 0
law 6093
subst 6088 1131 1 6092 6094
intro 6095
gen 6096
mp 6080 6086 6097
mp 56 6076 6098
intro 6099
gen 5708
mp 53 6100 6101
intro 6102
= 114 28
= 113 20
imp 6104 6105
= 129 11
imp 6107 3242
all 6108
spec 43 20 498
spec 6109 8 6110
spec 6106 0 6111
= 136 0
= 4988 0
spec 17 8 2917
subst 6114 16 11 6115 498
subst 6113 45 11 6116 5031
mp 39 6112 6117
intro 6118
gen 6119
gen 6120
gen 6121
mp 50 6103 6122
intro 6123
+ 20 185
= 6125 4879
imp 6126 40
imp 41 6127
all 6128
= 910 2
imp 6130 105
ind 41
subst 5670 2 0 1783 498
subst 358 910 0 6133 4899
intro 6134
mp 6131 6132 6135
= 4983 12
inj 28 11
law 6138
+ 113 9
= 6140 0
subst 6141 4879 12 5899 498
= 0 6140
addS 20 0
law 6144
refl 6125
law 6146
subst 6143 6125 4983 6145 6147
subst 4986 6125 12 6142 6148
mp 6137 6139 6149
mp 39 498 6150
intro 6151
intro 6152
gen 6153
mp 6129 6136 6154
gen 6155
gen 6156
mp 44 6124 6157
intro 6158
+ 113 21
= 6160 0
+ 412 8
= 6162 0
+ 2939 0
+ 2940 0
+ 20 114
= 6165 6166
spec 5466 20 5467
spec 6167 0 6168
= 6162 16
spec 4999 8 5000
refl 22
law 6172
subst 6170 21 2939 6171 6173
subst 6163 6164 34 6169 6174
= 0 6162
+ 412 0
+ 113 28
= 6177 6178
= 5598 5508
all 6180
spec 26 20 498
spec 6181 8 6182
spec 6179 0 6183
subst 6176 22 23 6184 6173
subst 6161 22 34 6175 6185
gen 6186
gen 6187
gen 6188
mp 38 6159 6189
intro 6190
+ 20 16
+ 136 20
= 0 6193
spec 6181 0 6182
spec 5465 8 6195
refl 29
law 6197
subst 6194 29 6192 6196 6198
= 6160 114
refl 23
law 6201
subst 6200 11 16 4909 6202
subst 6161 6192 29 6199 6203
subst 6163 23 29 6204 6184
gen 6205
gen 6206
gen 6207
mp 33 6191 6208
intro 6209
+ 21 185
+ 20 4879
= 6211 6212
imp 24 6213
all 6214
+ 11 1
+ 8 2
= 6216 6217
ind 24
+ 21 1
= 6220 0
= 21 28
= 0 910
refl 2
law 6224
subst 6223 2 0 1783 6225
refl 11
law 6227
subst 6222 0 2 6226 6228
add0 11
law 6230
subst 6221 11 6217 6229 6231
mp 6218 6219 6232
+ 412 9
= 6234 0
s 22
s 6162
= 6237 0
s 23
s 6160
= 6240 0
+ 20 12
+ 113 5852
= 6243 114
= 0 4892
subst 6245 4879 12 5899 4956
refl 6242
law 6247
subst 6244 12 4879 6246 6248
= 0 6243
addS 20 11
law 6251
subst 6250 6242 6239 6252 6248
subst 6241 6242 6212 6249 6253
= 6237 185
refl 6236
law 6256
subst 6255 22 23 498 6257
subst 6238 6239 6212 6254 6258
addS 21 0
law 6260
subst 6235 6236 6212 6259 6261
intro 6262
gen 6263
mp 6215 6233 6264
gen 6265
gen 6266
mp 27 6210 6267
intro 6268
+ 185 8
= 4879 6270
imp 17 6271
all 6272
= 2 5
ind 17
= 0 904
refl 5
law 6277
subst 6276 5 0 2902 6278
subst 5668 0 5 6279 1783
mp 6274 6275 6280
= 5852 0
s 16
+ 9 20
= 0 6284
spec 14 0 498
spec 13 8 6286
refl 6270
law 6288
subst 6285 6270 6283 6287 6289
= 5852 185
refl 12
law 6292
subst 6291 11 16 498 6293
subst 6282 6283 6270 6290 6294
subst 4893 12 6270 6295 5899
intro 6296
gen 6297
mp 6273 6281 6298
gen 6299
mp 19 6269 6300
intro 6301
+ 9 185
s 4879
= 6303 6304
imp 13 6305
all 6306
+ 185 1
= 6308 2922
ind 13
+ 9 1
= 6311 0
subst 4833 0 2 6226 4855
add0 185
law 6314
subst 6312 185 2922 6313 6315
mp 6309 6310 6316
+ 160 9
= 6318 0
s 10
s 4894
= 6321 0
s 12
s 5852
= 6324 185
refl 6323
law 6326
subst 6325 12 4879 6246 6327
= 6321 185
refl 6320
law 6330
subst 6329 10 12 498 6331
subst 6322 6323 6304 6328 6332
addS 9 0
law 6334
subst 6319 6320 6304 6333 6335
intro 6336
gen 6337
mp 6307 6317 6338
gen 6339
mp 15 6302 6340
intro 6341
+ 1 185
= 6343 185
imp 6 6344
all 6345
ind 6
mp 622 6347 1789
+ 1 9
= 6349 0
s 5
s 904
= 6352 185
refl 6351
law 6354
subst 6353 5 0 498 6355
addS 1 0
law 6357
subst 6350 6351 185 6356 6358
intro 6359
gen 6360
mp 6346 6348 6361
mp 7 6342 6362
intro 6363
gen 1783
mp 4 6364 6365"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((Nat.succ 0) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ 0)) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ 0)) → False)) → False) → (((((Nat.succ 0) * n0) + n1) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * (Nat.succ 0)) = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((Nat.succ 0) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ 0))) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ 0))) ∧ ((((Nat.succ 0) * n0) + n1) = (Nat.succ 0)))))) → ((n0 * (Nat.succ 0)) = (Nat.succ 0)))) :=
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
