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
  peanis_table% "v n2
z
s 1
+ 0 2
= 3 1
v n0
v n1
= 5 6
imp 4 7
+ 2 5
v n3
+ 10 2
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 6
+ 17 5
= 18 11
imp 19 13
all 20
imp 21 13
* 11 5
+ 23 6
= 24 0
imp 25 13
all 26
imp 27 13
imp 28 13
imp 22 29
imp 30 13
imp 16 31
imp 32 13
imp 8 33
imp 34 13
s 0
+ 36 5
= 37 10
imp 38 13
all 39
imp 40 13
imp 41 7
imp 35 42
all 43
all 44
all 45"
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
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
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
* 116 20
+ 135 0
* 101 8
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 20
+ 148 0
= 149 9
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 10 8
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 8
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 0 1
imp 171 83
s 0
= 8 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 11 20
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
+ 54 0
= 196 8
imp 197 83
all 198
imp 199 83
imp 200 177
all 201
= 196 9
imp 203 83
all 204
imp 205 83
all 206
s 101
= 10 208
imp 209 83
all 210
imp 211 83
* 208 0
+ 213 8
= 214 20
imp 215 83
all 216
imp 217 83
imp 218 83
imp 212 219
imp 220 83
imp 221 83
all 222
imp 223 83
all 224
all 225
= 10 101
imp 227 83
all 228
imp 229 83
+ 69 0
= 231 101
imp 232 83
imp 230 233
imp 234 83
imp 235 83
all 236
imp 237 83
imp 238 83
all 239
imp 240 83
imp 200 241
all 242
all 243
= 20 1
= 8 1
imp 245 246
= 196 101
imp 248 83
all 249
imp 250 83
= 10 116
imp 252 83
all 253
imp 254 83
* 101 20
+ 256 0
= 257 116
imp 258 83
imp 255 259
imp 260 83
imp 261 83
all 262
imp 263 83
imp 251 264
imp 265 83
imp 247 266
imp 267 83
imp 235 268
all 269
all 270
all 271
all 272
imp 246 171
= 196 20
imp 275 83
all 276
imp 277 83
imp 278 238
imp 279 83
imp 274 280
imp 281 83
imp 282 83
all 283
imp 284 83
all 285
all 286
= 10 20
imp 288 83
all 289
imp 290 83
imp 180 291
all 292
all 293
s 116
+ 295 0
v n5
s 297
= 296 298
imp 299 83
all 300
imp 301 83
* 295 8
+ 303 101
= 304 297
* 295 0
+ 306 20
= 307 297
imp 308 184
imp 305 309
imp 302 310
all 311
all 312
all 313
all 314
all 315
all 316
+ 208 0
= 318 297
imp 319 83
all 320
imp 321 83
* 116 101
+ 323 20
= 324 297
imp 325 83
imp 322 326
imp 327 83
= 10 297
imp 329 83
all 330
imp 331 83
* 116 8
+ 333 0
= 334 297
imp 335 83
imp 332 336
imp 337 83
= 101 8
= 20 0
imp 340 83
imp 339 341
imp 342 83
imp 338 343
imp 328 344
all 345
all 346
all 347
all 348
all 349
all 350
= 0 101
imp 245 352
* 101 0
+ 354 8
= 355 116
imp 356 83
all 357
imp 358 83
imp 359 83
imp 230 360
imp 361 83
imp 251 362
imp 363 83
imp 353 364
imp 365 83
imp 366 235
imp 268 367
imp 251 368
all 369
all 370
all 371
all 372
imp 366 232
imp 268 374
all 375
all 376
all 377
all 378
= 0 20
imp 246 380
+ 70 8
= 382 101
imp 383 83
all 384
imp 385 83
imp 386 83
imp 291 387
imp 388 83
imp 278 389
imp 390 83
imp 381 391
imp 392 83
= 11 101
imp 394 83
all 395
imp 396 83
imp 393 397
all 398
all 399
all 400
= 8 101
imp 245 402
= 149 101
imp 404 83
all 405
imp 406 83
+ 354 20
= 408 116
imp 409 83
all 410
imp 411 83
imp 412 83
imp 407 413
imp 414 83
imp 251 415
imp 416 83
imp 403 417
imp 418 83
imp 366 93
imp 419 420
all 421
all 422
all 423
all 424
+ 101 20
= 426 11
imp 340 427
imp 339 428
all 429
all 430
all 431
all 432
= 173 196
all 434
* 1 20
+ 436 0
= 8 437
imp 93 438
all 439
all 440
all 441
v n6
+ 443 297
= 444 20
+ 116 101
= 446 8
* 443 0
+ 448 116
* 297 0
+ 450 101
+ 449 451
= 452 382
imp 447 453
imp 445 454
all 455
all 456
all 457
all 458
all 459
all 460
all 461
+ 20 54
= 463 1
= 8 8
imp 464 465
+ 101 54
= 196 467
imp 468 83
all 469
imp 470 83
= 149 467
imp 472 83
all 473
imp 474 83
* 467 0
+ 476 20
= 477 20
imp 478 83
all 479
imp 480 83
imp 481 83
imp 475 482
imp 483 83
imp 471 484
imp 485 83
imp 466 486
imp 487 83
= 0 8
imp 464 489
= 10 467
imp 491 83
all 492
imp 493 83
+ 476 8
= 495 20
imp 496 83
all 497
imp 498 83
imp 499 83
imp 494 500
imp 501 83
imp 471 502
imp 503 83
imp 490 504
imp 505 83
= 467 1
= 8 20
imp 507 508
+ 116 54
= 196 510
imp 511 83
all 512
imp 513 83
= 149 510
imp 515 83
all 516
imp 517 83
* 510 0
+ 519 20
= 520 101
imp 521 83
all 522
imp 523 83
imp 524 83
imp 518 525
imp 526 83
imp 514 527
imp 528 83
imp 509 529
imp 530 83
imp 507 380
= 10 510
imp 533 83
all 534
imp 535 83
+ 519 8
= 537 101
imp 538 83
all 539
imp 540 83
imp 541 83
imp 536 542
imp 543 83
imp 514 544
imp 545 83
imp 532 546
imp 547 83
imp 548 93
imp 531 549
= 510 1
imp 551 402
+ 297 54
= 196 553
imp 554 83
all 555
imp 556 83
= 149 553
imp 558 83
all 559
imp 560 83
* 553 0
+ 562 20
= 563 116
imp 564 83
all 565
imp 566 83
imp 567 83
imp 561 568
imp 569 83
imp 557 570
imp 571 83
imp 552 572
imp 573 83
imp 551 352
= 10 553
imp 576 83
all 577
imp 578 83
+ 562 8
= 580 116
imp 581 83
all 582
imp 583 83
imp 584 83
imp 579 585
imp 586 83
imp 557 587
imp 588 83
imp 575 589
imp 590 83
imp 591 93
imp 574 592
all 593
= 8 116
imp 245 595
= 408 297
imp 597 83
all 598
imp 599 83
imp 600 83
imp 407 601
imp 602 83
imp 251 603
imp 604 83
imp 596 605
imp 606 83
= 0 116
imp 245 608
= 355 297
imp 610 83
all 611
imp 612 83
imp 613 83
imp 230 614
imp 615 83
imp 251 616
imp 617 83
imp 609 618
imp 619 83
imp 620 93
imp 607 621
all 622
all 623
hyp
spec 424 8 625
spec 624 463 626
spec 594 0 627
spec 550 8 628
mp 506 629 625
refl 8
law 631
intro 632
mp 466 625 633
+ 467 0
= 635 20
imp 636 83
all 637
imp 638 83
imp 639 83
+ 510 0
= 641 8
imp 642 83
all 643
imp 644 83
imp 645 83
imp 646 536
spec 293 463 625
spec 647 8 648
s 426
+ 650 0
= 651 426
imp 652 83
all 653
imp 654 83
spec 161 21 625
+ 148 467
+ 657 0
= 658 426
imp 659 83
all 660
imp 661 83
= 651 657
imp 663 83
all 664
imp 665 83
s 446
+ 667 0
+ 208 510
= 668 669
imp 670 83
all 671
imp 672 83
+ 669 0
= 674 8
imp 675 83
all 676
imp 677 83
= 668 8
imp 679 83
all 680
imp 681 83
imp 678 682
imp 673 683
+ 297 116
s 685
+ 686 0
= 687 20
imp 688 83
all 689
imp 690 83
= 687 8
imp 692 83
all 693
imp 694 83
imp 97 695
imp 691 696
all 697
+ 9 463
s 21
spec 114 700 625
spec 698 699 701
spec 684 21 702
+ 700 54
= 704 699
spec 664 54 625
+ 650 54
= 707 0
* 54 8
* 54 20
s 54
+ 710 711
+ 709 712
+ 51 713
= 0 657
= 657 0
+ 436 54
+ 709 717
+ 51 718
* 1 8
+ 710 54
+ 720 721
+ 51 722
+ 719 723
+ 718 722
= 725 713
+ 1 1
= 727 1
* 1 101
+ 729 54
+ 710 730
* 54 101
+ 732 54
+ 436 733
+ 731 734
+ 732 711
+ 710 736
= 735 737
+ 51 731
+ 51 734
+ 739 740
+ 51 737
= 741 742
imp 738 743
imp 728 744
* 1 116
+ 746 54
+ 732 747
* 54 116
+ 749 54
+ 729 750
+ 748 751
= 752 8
+ 51 748
+ 51 751
+ 754 755
+ 51 8
= 756 757
imp 753 758
imp 728 759
all 760
= 727 20
* 1 297
+ 763 54
+ 749 764
* 54 297
+ 766 54
+ 746 767
+ 765 768
= 769 8
+ 51 765
+ 51 768
+ 771 772
= 773 382
imp 770 774
imp 762 775
all 776
all 777
* 1 443
+ 779 54
+ 766 780
+ 781 101
= 782 8
+ 51 781
+ 51 101
+ 784 785
= 786 382
imp 783 787
imp 762 788
all 789
all 790
all 791
+ 51 116
+ 793 785
= 794 382
imp 447 795
imp 762 796
all 797
all 798
all 799
all 800
+ 1 297
= 802 20
+ 793 451
= 804 382
imp 447 805
imp 803 806
all 807
all 808
all 809
all 810
all 811
spec 461 1 625
spec 812 1 813
spec 801 718 814
spec 792 722 815
spec 778 1 816
spec 761 713 817
spec 745 0 818
spec 3 1 625
mp 728 819 820
+ 717 721
= 822 712
+ 54 1
= 824 54
+ 730 733
= 826 736
+ 55 730
+ 51 733
+ 828 829
+ 55 736
= 830 831
imp 827 832
imp 825 833
+ 747 750
= 835 8
+ 55 747
+ 51 750
+ 837 838
+ 55 8
= 839 840
imp 836 841
imp 825 842
all 843
= 824 20
+ 764 767
= 846 8
+ 55 764
+ 51 767
+ 848 849
= 850 382
imp 847 851
imp 845 852
all 853
all 854
+ 780 101
= 856 8
+ 55 780
+ 858 785
= 859 382
imp 857 860
imp 845 861
all 862
all 863
all 864
+ 55 116
+ 866 785
= 867 382
imp 447 868
imp 845 869
all 870
all 871
all 872
all 873
+ 54 297
= 875 20
+ 866 451
= 877 382
imp 447 878
imp 876 879
all 880
all 881
all 882
all 883
all 884
spec 461 54 625
spec 885 1 886
spec 874 717 887
spec 865 721 888
spec 855 54 889
spec 844 712 890
spec 834 8 891
spec 3 54 625
mp 825 892 893
+ 54 54
= 895 711
+ 1 54
= 897 54
+ 51 54
+ 55 54
+ 899 900
+ 55 711
= 901 902
imp 896 903
imp 898 904
= 895 8
= 901 840
imp 906 907
imp 898 908
all 909
= 897 20
= 901 382
imp 906 912
imp 911 913
all 914
all 915
+ 54 101
= 917 8
+ 55 101
+ 899 919
= 920 382
imp 918 921
imp 911 922
all 923
all 924
all 925
+ 793 919
= 927 382
imp 447 928
imp 911 929
all 930
all 931
all 932
all 933
spec 812 54 813
spec 934 54 935
spec 926 54 936
spec 916 54 937
spec 910 711 938
spec 905 20 939
spec 6 54 625
mp 898 940 941
= 895 0
s 824
= 944 173
refl 944
law 946
subst 945 824 54 893 947
addS 54 1
law 949
subst 943 944 711 948 950
mp 896 942 951
mp 823 894 952
mp 726 821 953
= 463 723
= 9 719
+ 720 731
= 148 957
= 467 0
+ 957 0
= 657 960
imp 959 961
imp 958 962
= 208 8
= 510 0
= 669 11
imp 965 966
imp 964 967
all 968
= 295 8
+ 295 20
= 971 11
imp 340 972
imp 970 973
all 974
all 975
spec 432 9 625
spec 976 463 977
spec 969 719 978
spec 963 723 979
= 148 0
+ 54 8
+ 54 20
= 983 0
+ 720 717
+ 51 985
+ 436 1
+ 709 987
+ 51 988
+ 986 989
+ 985 988
= 991 718
+ 436 730
+ 729 1
+ 710 994
+ 993 995
= 996 731
+ 51 993
+ 51 995
+ 998 999
= 1000 739
imp 997 1001
imp 728 1002
+ 729 747
+ 746 1
+ 732 1005
+ 1004 1006
= 1007 8
+ 51 1004
+ 51 1006
+ 1009 1010
= 1011 757
imp 1008 1012
imp 728 1013
all 1014
+ 746 764
+ 763 1
+ 749 1017
+ 1016 1018
= 1019 8
+ 51 1016
+ 51 1018
+ 1021 1022
= 1023 382
imp 1020 1024
imp 762 1025
all 1026
all 1027
+ 763 780
+ 1029 101
= 1030 8
+ 51 1029
+ 1032 785
= 1033 382
imp 1031 1034
imp 762 1035
all 1036
all 1037
all 1038
spec 801 985 814
spec 1039 988 1040
spec 1028 1 1041
spec 1015 718 1042
spec 1003 0 1043
mp 728 1044 820
+ 717 987
= 1046 717
+ 730 994
= 1048 730
+ 51 730
+ 55 994
+ 1050 1051
= 1052 828
imp 1049 1053
imp 898 1054
+ 747 1005
= 1056 8
+ 51 747
+ 55 1005
+ 1058 1059
= 1060 840
imp 1057 1061
imp 898 1062
all 1063
+ 764 1017
= 1065 8
+ 51 764
+ 55 1017
+ 1067 1068
= 1069 382
imp 1066 1070
imp 911 1071
all 1072
all 1073
+ 51 780
+ 1075 919
= 1076 382
imp 857 1077
imp 911 1078
all 1079
all 1080
all 1081
spec 934 717 935
spec 1082 987 1083
spec 1074 54 1084
spec 1064 717 1085
spec 1055 8 1086
mp 898 1087 941
+ 51 1
+ 899 1089
= 1090 899
imp 825 1091
imp 728 1092
= 824 8
= 1090 757
imp 1094 1095
imp 728 1096
all 1097
= 1090 382
imp 1094 1099
imp 762 1100
all 1101
all 1102
+ 899 785
= 1104 382
imp 918 1105
imp 762 1106
all 1107
all 1108
all 1109
spec 801 54 814
spec 1110 1 1111
spec 1103 1 1112
spec 1098 54 1113
spec 1093 20 1114
mp 728 1115 820
mp 825 1116 893
mp 1047 1088 1117
mp 992 1045 1118
= 8 989
= 54 986
+ 720 993
= 54 1122
+ 1122 0
= 983 1124
imp 340 1125
imp 1123 1126
= 54 8
= 101 0
= 917 11
imp 1129 1130
imp 1128 1131
all 1132
= 983 11
imp 340 1134
imp 1128 1135
all 1136
all 1137
spec 432 54 625
spec 1138 8 1139
spec 1133 986 1140
spec 1127 989 1141
= 54 985
= 54 0
+ 720 0
= 54 1145
imp 1144 1146
spec 441 0 625
spec 440 54 1148
spec 1147 985 1149
= 54 717
= 54 437
imp 1144 1152
+ 729 0
= 8 1154
imp 93 1155
all 1156
spec 441 8 625
spec 1157 54 1158
spec 1153 717 1159
= 54 54
= 54 1154
imp 1144 1162
+ 746 0
= 8 1164
imp 93 1165
all 1166
spec 441 20 625
spec 1167 54 1168
spec 1163 54 1169
refl 54
law 1171
mp 1161 1170 1172
mp 1151 1160 1173
mp 1143 1150 1174
mp 1121 1142 1175
+ 720 995
= 0 1177
= 1177 0
+ 1 8
spec 6 8 625
+ 1 988
+ 1 995
= 1183 5
= 995 0
+ 8 1
add0 8
law 1187
+ 8 987
+ 20 994
= 1190 28
= 994 0
add0 1
law 1193
= 994 2
spec 52 20 625
refl 987
law 1197
subst 1195 436 1 1196 1198
subst 1192 727 1 1194 1199
refl 1189
law 1201
subst 1191 987 1 1200 1202
+ 0 994
= 995 1204
spec 56 8 625
refl 988
law 1207
subst 1205 709 8 1206 1208
subst 1185 1189 1186 1203 1209
subst 1185 1186 8 1188 1210
refl 1182
law 1212
subst 1184 988 8 1211 1213
+ 0 995
= 1177 1215
spec 52 0 625
refl 989
law 1218
subst 1216 51 1 1217 1219
subst 1179 1182 1180 1214 1220
subst 1179 1180 8 1181 1221
subst 1178 989 8 1222 1219
mp 1120 1176 1223
subst 984 990 719 1119 1224
spec 434 8 625
subst 981 982 719 1225 1226
mp 956 980 1227
+ 710 1
+ 720 1229
+ 51 1230
+ 1231 986
+ 1230 985
= 1233 722
+ 732 1
+ 436 1235
+ 1236 993
= 1237 734
+ 51 1236
+ 1239 998
= 1240 740
imp 1238 1241
imp 728 1242
+ 749 1
+ 729 1244
+ 1245 1004
= 1246 8
+ 51 1245
+ 1248 1009
= 1249 757
imp 1247 1250
imp 728 1251
all 1252
+ 766 1
+ 746 1254
+ 1255 1016
= 1256 8
+ 51 1255
+ 1258 1021
= 1259 382
imp 1257 1260
imp 762 1261
all 1262
all 1263
* 54 443
+ 1265 1
+ 763 1266
+ 1267 101
= 1268 8
+ 51 1267
+ 1270 785
= 1271 382
imp 1269 1272
imp 762 1273
all 1274
all 1275
all 1276
spec 801 1230 814
spec 1277 985 1278
spec 1264 1 1279
spec 1253 722 1280
spec 1243 0 1281
mp 728 1282 820
+ 1229 717
= 1284 721
+ 1235 730
= 1286 733
+ 51 1235
+ 1288 1050
= 1289 829
imp 1287 1290
imp 728 1291
+ 1244 747
= 1293 8
+ 51 1244
+ 1295 1058
= 1296 757
imp 1294 1297
imp 728 1298
all 1299
+ 1254 764
= 1301 8
+ 51 1254
+ 1303 1067
= 1304 382
imp 1302 1305
imp 762 1306
all 1307
all 1308
+ 1266 101
= 1310 8
+ 51 1266
+ 1312 785
= 1313 382
imp 1311 1314
imp 762 1315
all 1316
all 1317
all 1318
spec 801 1229 814
spec 1319 717 1320
spec 1309 1 1321
spec 1300 721 1322
spec 1292 8 1323
mp 728 1324 820
+ 55 1
+ 1326 899
= 1327 900
imp 898 1328
imp 825 1329
= 897 8
= 1327 840
imp 1331 1332
imp 825 1333
all 1334
= 1327 382
imp 1331 1336
imp 845 1337
all 1338
all 1339
+ 1 101
= 1341 8
+ 1326 785
= 1343 382
imp 1342 1344
imp 845 1345
all 1346
all 1347
all 1348
spec 874 1 887
spec 1349 54 1350
spec 1340 54 1351
spec 1335 54 1352
spec 1330 20 1353
mp 825 1354 893
mp 898 1355 941
mp 1285 1325 1356
mp 1234 1283 1357
= 20 1231
+ 720 1236
= 101 1360
+ 1360 0
= 467 1362
imp 1144 1363
imp 1361 1364
= 116 8
= 510 11
imp 1144 1367
imp 1366 1368
all 1369
= 297 8
+ 297 20
= 1372 11
imp 340 1373
imp 1371 1374
all 1375
all 1376
spec 432 20 625
spec 1377 54 1378
spec 1370 1231 1379
spec 1365 986 1380
= 0 1360
= 1360 0
+ 1 20
spec 6 20 625
+ 1 1230
+ 1 1236
= 1387 5
= 1236 0
+ 1 1229
+ 1 1235
= 1391 5
= 1235 0
+ 20 1
add0 20
law 1395
= 1235 2
spec 56 20 625
refl 1229
law 1399
subst 1397 710 20 1398 1400
subst 1393 1394 20 1396 1401
refl 1390
law 1403
subst 1392 1229 20 1402 1404
+ 0 1235
= 1236 1406
spec 52 8 625
refl 1230
law 1409
subst 1407 720 1 1408 1410
subst 1389 1390 1384 1405 1411
subst 1389 1384 20 1385 1412
refl 1386
law 1414
subst 1388 1230 20 1413 1415
+ 0 1236
= 1360 1417
refl 1231
law 1419
subst 1418 51 1 1217 1420
subst 1383 1386 1384 1416 1421
subst 1383 1384 20 1385 1422
subst 1382 1231 20 1423 1420
mp 1359 1381 1424
mp 1121 1425 1175
subst 959 1232 723 1358 1426
mp 955 1228 1427
subst 716 724 714 954 1428
refl 699
law 1430
subst 715 699 714 1429 1431
+ 709 721
+ 51 1433
+ 1434 986
+ 1433 985
= 1436 713
+ 710 733
+ 1438 993
= 1439 737
+ 51 1438
+ 1441 998
= 1442 742
imp 1440 1443
imp 728 1444
+ 732 750
+ 1446 1004
= 1447 8
+ 51 1446
+ 1449 1009
= 1450 757
imp 1448 1451
imp 728 1452
all 1453
+ 749 767
+ 1455 1016
= 1456 8
+ 51 1455
+ 1458 1021
= 1459 382
imp 1457 1460
imp 762 1461
all 1462
all 1463
+ 1265 54
+ 766 1465
+ 1466 101
= 1467 8
+ 51 1466
+ 1469 785
= 1470 382
imp 1468 1471
imp 762 1472
all 1473
all 1474
all 1475
spec 801 1433 814
spec 1476 985 1477
spec 1464 1 1478
spec 1454 713 1479
spec 1445 0 1480
mp 728 1481 820
+ 721 717
= 1483 712
+ 733 730
= 1485 736
+ 55 733
+ 1487 1050
= 1488 831
imp 1486 1489
imp 825 1490
+ 750 747
= 1492 8
+ 55 750
+ 1494 1058
= 1495 840
imp 1493 1496
imp 825 1497
all 1498
+ 767 764
= 1500 8
+ 55 767
+ 1502 1067
= 1503 382
imp 1501 1504
imp 845 1505
all 1506
all 1507
+ 1465 101
= 1509 8
+ 55 1465
+ 1511 785
= 1512 382
imp 1510 1513
imp 845 1514
all 1515
all 1516
all 1517
spec 874 721 887
spec 1518 717 1519
spec 1508 54 1520
spec 1499 712 1521
spec 1491 8 1522
mp 825 1523 893
+ 900 899
= 1525 902
imp 896 1526
imp 825 1527
= 1525 840
imp 906 1529
imp 825 1530
all 1531
= 1525 382
imp 906 1533
imp 845 1534
all 1535
all 1536
+ 900 785
= 1538 382
imp 918 1539
imp 845 1540
all 1541
all 1542
all 1543
spec 874 54 887
spec 1544 54 1545
spec 1537 54 1546
spec 1532 711 1547
spec 1528 20 1548
mp 825 1549 893
mp 896 1550 951
mp 1484 1524 1551
mp 1437 1482 1552
= 700 1434
+ 720 1438
= 650 1555
+ 1555 0
= 707 1557
imp 1144 1558
imp 1556 1559
= 667 8
+ 667 54
= 1562 11
imp 1144 1563
imp 1561 1564
all 1565
= 686 8
+ 686 20
= 1568 11
imp 340 1569
imp 1567 1570
all 1571
all 1572
spec 432 700 625
spec 1573 54 1574
spec 1566 1434 1575
spec 1560 986 1576
= 650 0
+ 54 21
+ 54 426
= 1580 0
+ 709 1229
+ 51 1582
+ 986 1583
+ 985 1582
= 1585 1433
+ 710 1235
+ 993 1587
= 1588 1438
+ 51 1587
+ 998 1590
= 1591 1441
imp 1589 1592
imp 728 1593
+ 732 1244
+ 1004 1595
= 1596 8
+ 51 1595
+ 1009 1598
= 1599 757
imp 1597 1600
imp 728 1601
all 1602
+ 749 1254
+ 1016 1604
= 1605 8
+ 51 1604
+ 1021 1607
= 1608 382
imp 1606 1609
imp 762 1610
all 1611
all 1612
spec 1039 1582 1040
spec 1613 1 1614
spec 1603 1433 1615
spec 1594 0 1616
mp 728 1617 820
+ 717 1229
= 1619 721
+ 730 1235
= 1621 733
+ 55 1235
+ 1050 1623
= 1624 1487
imp 1622 1625
imp 898 1626
+ 747 1244
= 1628 8
+ 55 1244
+ 1058 1630
= 1631 840
imp 1629 1632
imp 898 1633
all 1634
+ 764 1254
= 1636 8
+ 55 1254
+ 1067 1638
= 1639 382
imp 1637 1640
imp 911 1641
all 1642
all 1643
spec 1082 1229 1083
spec 1644 54 1645
spec 1635 721 1646
spec 1627 8 1647
mp 898 1648 941
+ 899 1326
= 1650 900
imp 825 1651
imp 898 1652
= 1650 840
imp 1094 1654
imp 898 1655
all 1656
= 1650 382
imp 1094 1658
imp 911 1659
all 1660
all 1661
spec 926 1 936
spec 1662 54 1663
spec 1657 54 1664
spec 1653 20 1665
mp 898 1666 941
mp 825 1667 893
mp 1620 1649 1668
mp 1586 1618 1669
= 21 1583
= 426 0
= 1580 1124
imp 1672 1673
imp 1123 1674
= 446 0
+ 54 446
= 1677 11
imp 1676 1678
imp 1128 1679
all 1680
spec 1138 21 1139
spec 1681 986 1682
spec 1675 1583 1683
mp 1121 1684 1175
+ 1231 989
+ 1230 988
= 1687 1582
+ 1236 995
= 1689 1587
+ 1239 999
= 1691 1590
imp 1690 1692
imp 728 1693
+ 1245 1006
= 1695 8
+ 1248 1010
= 1697 757
imp 1696 1698
imp 728 1699
all 1700
+ 1255 1018
= 1702 8
+ 1258 1022
= 1704 382
imp 1703 1705
imp 762 1706
all 1707
all 1708
spec 1277 988 1278
spec 1709 1 1710
spec 1701 1582 1711
spec 1694 0 1712
mp 728 1713 820
+ 1229 987
= 1715 1229
+ 1235 994
= 1717 1235
+ 1288 1051
= 1719 1623
imp 1718 1720
imp 898 1721
+ 1244 1005
= 1723 8
+ 1295 1059
= 1725 840
imp 1724 1726
imp 898 1727
all 1728
+ 1254 1017
= 1730 8
+ 1303 1068
= 1732 382
imp 1731 1733
imp 911 1734
all 1735
all 1736
+ 1312 919
= 1738 382
imp 1311 1739
imp 911 1740
all 1741
all 1742
all 1743
spec 934 1229 935
spec 1744 987 1745
spec 1737 54 1746
spec 1729 1229 1747
spec 1722 8 1748
mp 898 1749 941
+ 1326 1089
= 1751 1326
imp 728 1752
imp 825 1753
= 727 8
= 1751 840
imp 1755 1756
imp 825 1757
all 1758
= 1751 382
imp 1755 1760
imp 845 1761
all 1762
all 1763
spec 1349 1 1350
spec 1764 54 1765
spec 1759 1 1766
spec 1754 20 1767
mp 825 1768 893
mp 728 1769 820
mp 1716 1750 1770
mp 1688 1714 1771
= 426 1362
imp 340 1773
imp 1361 1774
= 446 11
imp 1129 1776
imp 1366 1777
all 1778
spec 1377 8 1378
spec 1779 1231 1780
spec 1775 989 1781
mp 1359 1782 1424
mp 1120 1783 1223
subst 1672 1686 1583 1772 1784
mp 1671 1685 1785
subst 1581 1584 1434 1670 1786
spec 434 21 625
subst 1578 1579 1434 1787 1788
mp 1554 1577 1789
mp 1121 1790 1175
subst 708 1435 714 1553 1791
subst 708 714 699 1432 1792
mp 705 706 1793
intro 1794
mp 666 703 1795
= 318 116
imp 1797 83
all 1798
imp 1799 83
+ 116 8
= 674 1801
imp 1802 83
all 1803
imp 1804 83
imp 645 1805
imp 1800 1806
= 296 297
imp 1808 83
all 1809
imp 1810 83
+ 971 0
+ 297 8
= 1812 1813
imp 1814 83
all 1815
imp 1816 83
imp 97 1817
imp 1811 1818
all 1819
+ 298 0
= 1821 101
imp 1822 83
all 1823
imp 1824 83
+ 298 20
+ 1826 0
= 1827 124
imp 1828 83
all 1829
imp 1830 83
imp 97 1831
imp 1825 1832
all 1833
all 1834
spec 133 9 625
spec 1835 20 1836
spec 1820 463 1837
spec 1807 8 1838
mp 407 1839 625
mp 639 1840 625
mp 662 1796 1841
mp 655 656 1842
intro 1843
mp 640 649 1844
mp 475 625 1845
* 463 1
+ 1847 8
= 1848 8
spec 479 1 625
* 467 1
+ 1851 20
= 1852 0
= 1852 45
= 1851 0
* 983 1
mul0 983
law 1857
* 0 1
= 1851 1859
+ 0 101
= 102 1861
spec 18 20 625
spec 1862 54 1863
refl 1847
law 1865
subst 1860 463 983 1864 1866
subst 1855 1856 1 1858 1867
refl 1848
law 1869
subst 1854 1847 1 1868 1870
subst 1853 1180 8 1181 1871
mp 1849 1850 1872
intro 1873
mp 481 1846 1874
intro 1875
intro 1876
mp 485 634 1877
intro 1878
mp 488 630 1879
intro 1880
imp 548 397
imp 246 352
= 382 116
imp 1884 83
all 1885
imp 1886 83
imp 1887 83
imp 291 1888
imp 1889 83
imp 278 1890
imp 1891 83
imp 1883 1892
imp 1893 83
= 11 116
imp 1895 83
all 1896
imp 1897 83
imp 1894 1898
all 1899
spec 400 8 625
spec 1900 463 1901
spec 1882 0 1902
mp 506 1903 625
mp 184 1881 1904
intro 1905
intro 1906
gen 1907
gen 1908
gen 1909
intro 1910
v n7
* 1912 8
+ 1913 297
* 443 8
+ 1915 116
+ 1914 1916
= 1917 0
* 444 0
+ 1919 446
+ 1912 443
* 1921 8
+ 1922 685
= 1923 0
+ 70 446
+ 137 685
+ 137 0
= 1926 1927
refl 1925
law 1929
subst 1928 446 8 625 1930
+ 64 685
= 1923 1932
refl 1920
law 1934
subst 1933 444 20 625 1935
subst 1924 1925 382 1931 1936
* 0 297
* 0 443
+ 101 116
+ 1939 1940
+ 1938 1941
= 0 1923
+ 1938 1939
+ 1944 1940
* 8 443
* 8 1912
+ 1946 1947
+ 1948 0
+ 1947 0
+ 1946 1950
= 1949 1951
* 20 1912
+ 1953 8
+ 1954 0
+ 1953 11
= 1955 1956
all 1957
spec 26 1938 625
spec 1958 1939 1959
spec 1952 1940 1960
+ 1944 446
+ 1948 685
= 1963 1949
+ 297 0
+ 0 297
= 1965 1966
spec 18 116 625
spec 1967 101 1968
refl 1962
law 1970
subst 1964 446 1940 1969 1971
+ 0 685
= 1923 1973
= 1922 0
+ 297 443
* 1976 0
+ 443 1912
* 1978 8
= 1979 0
+ 450 448
+ 1915 1913
= 1982 0
+ 1938 448
+ 1946 1913
+ 1946 0
= 1985 1986
* 1912 0
* 0 1912
= 1988 1989
spec 66 443 625
spec 1990 0 1991
refl 1984
law 1993
subst 1987 448 1939 1992 1994
+ 0 1913
= 1982 1996
= 448 1939
spec 66 297 625
spec 1998 0 1999
refl 1981
law 2001
subst 1997 450 1938 2000 2002
subst 1983 1984 1944 1995 2003
* 1978 0
+ 448 1988
= 2005 2006
+ 1912 8
* 2008 0
+ 1988 59
= 2009 2010
all 2011
spec 80 297 625
spec 2012 443 2013
spec 2007 0 2014
subst 1980 1981 1944 2004 2015
= 1922 64
+ 1912 0
+ 0 1912
= 2018 2019
spec 18 443 625
spec 2020 297 2021
refl 1919
law 2023
subst 2017 444 1976 2022 2024
subst 1975 1977 1944 2016 2025
subst 1974 1919 1944 2026 1935
subst 1924 1962 1945 1972 2027
subst 1924 1945 1942 1961 2028
subst 1943 1920 1942 2029 1935
+ 1939 116
+ 1938 101
+ 2031 2032
+ 1947 297
+ 1946 116
+ 2034 2035
= 2036 0
+ 1938 1940
+ 1939 2038
+ 1947 1986
= 2040 1951
v n8
* 20 2042
+ 2043 11
+ 2043 0
+ 8 2045
= 2044 2046
all 2047
spec 37 1939 625
spec 2048 1938 2049
spec 2041 1940 2050
+ 116 2032
+ 1939 2052
+ 297 2035
+ 1947 2054
= 2055 1950
= 2054 0
+ 1938 446
+ 1946 685
= 2059 1986
refl 2058
law 2061
subst 2060 446 1940 1969 2062
+ 297 1986
+ 1946 1965
= 2064 2065
+ 443 11
+ 443 0
+ 8 2068
= 2067 2069
all 2070
spec 37 116 625
spec 2071 1938 2072
spec 2066 101 2073
subst 2057 2058 2038 2063 2074
refl 2053
law 2076
subst 2056 2052 2038 2075 2077
+ 2034 0
+ 1947 1965
= 2079 2080
+ 2043 8
+ 2082 0
= 2083 2044
all 2084
spec 26 1939 625
spec 2085 116 2086
spec 2081 2032 2087
subst 2037 2053 2039 2078 2088
subst 2037 2039 1942 2051 2089
+ 2031 451
+ 2034 1916
= 2092 2079
+ 0 116
= 1916 2094
refl 451
law 2096
subst 2095 450 1938 2000 2097
refl 2091
law 2099
subst 2093 451 2032 2098 2100
+ 0 1916
= 1917 2102
= 1914 1966
refl 449
law 2105
subst 2104 448 1939 1992 2106
refl 452
law 2108
subst 2103 449 2031 2107 2109
subst 1918 2091 2033 2101 2110
subst 1918 2033 1942 2090 2111
subst 1918 1942 1920 2030 2112
subst 1918 1920 382 1937 2113
intro 2114
intro 2115
gen 2116
gen 2117
gen 2118
gen 2119
gen 2120
gen 2121
gen 2122
mp 462 1911 2123
intro 2124
+ 729 8
= 0 2126
= 2126 0
spec 6 0 625
= 2126 16
refl 437
law 2131
subst 2130 436 1 1196 2132
subst 2128 5 0 2129 2133
subst 2127 437 0 2134 2132
subst 340 0 437 2135 625
intro 2136
gen 2137
gen 2138
gen 2139
mp 442 2125 2140
intro 2141
= 9 0
+ 0 54
spec 18 0 625
spec 17 54 2145
+ 8 54
= 0 2147
= 2147 0
s 2
s 1186
= 2151 173
add0 0
law 2153
refl 2150
law 2155
subst 2152 2 0 2154 2156
addS 0 1
law 2158
subst 2149 2150 173 2157 2159
refl 2144
law 2161
subst 2148 2144 173 2160 2162
subst 2143 2144 196 2146 2163
gen 2164
mp 435 2142 2165
intro 2166
+ 8 20
+ 20 101
= 2169 28
refl 2168
law 2171
subst 2170 20 0 625 2172
= 446 1861
refl 426
law 2175
subst 2174 101 8 625 2176
subst 1676 2168 11 2173 2177
intro 2178
intro 2179
gen 2180
gen 2181
gen 2182
gen 2183
mp 433 2167 2184
intro 2185
imp 245 83
imp 1800 410
imp 2188 83
= 149 116
imp 2190 83
all 2191
imp 2192 83
* 116 0
+ 2194 20
= 2195 297
imp 2196 83
all 2197
imp 2198 83
imp 2199 83
imp 2193 2200
imp 2201 83
= 101 20
imp 322 2197
imp 2204 83
imp 2203 83
imp 93 2206
+ 333 101
= 2208 297
imp 2209 83
imp 1811 2210
imp 2211 83
= 1821 443
imp 2213 83
all 2214
imp 2215 83
* 297 20
+ 2217 116
= 2218 443
imp 2219 83
imp 2216 2220
imp 2221 83
= 10 443
imp 2223 83
all 2224
imp 2225 83
* 297 8
+ 2227 0
= 2228 443
imp 2229 83
imp 2226 2230
imp 2231 83
= 116 0
imp 2233 83
imp 40 2234
imp 2235 83
imp 2232 2236
imp 2222 2237
s 443
+ 2239 0
= 2240 1912
imp 2241 83
all 2242
imp 2243 83
* 443 101
+ 2245 297
= 2246 1912
imp 2247 83
imp 2244 2248
imp 2249 83
= 10 1912
imp 2251 83
all 2252
imp 2253 83
+ 1915 0
= 2255 1912
imp 2256 83
imp 2254 2257
imp 2258 83
= 297 0
imp 2260 83
imp 339 2261
imp 2262 83
imp 2259 2263
imp 2250 2264
all 2265
= 318 2042
imp 2267 83
all 2268
imp 2269 83
* 1912 116
+ 2271 20
= 2272 2042
imp 2273 83
imp 2270 2274
imp 2275 83
= 10 2042
imp 2277 83
all 2278
imp 2279 83
+ 1913 0
= 2281 2042
imp 2282 83
imp 2280 2283
imp 2284 83
imp 1366 341
imp 2286 83
imp 2285 2287
imp 2276 2288
all 2289
all 2290
v n9
= 318 2292
imp 2293 83
all 2294
imp 2295 83
* 2042 101
+ 2297 20
= 2298 2292
imp 2299 83
imp 2296 2300
imp 2301 83
= 10 2292
imp 2303 83
all 2304
imp 2305 83
* 2042 8
+ 2307 0
= 2308 2292
imp 2309 83
imp 2306 2310
imp 2311 83
imp 2312 343
imp 2302 2313
all 2314
all 2315
all 2316
v n10
= 324 2318
imp 2319 83
imp 322 2320
imp 2321 83
= 334 2318
imp 2323 83
imp 332 2324
imp 2325 83
imp 2326 343
imp 2322 2327
all 2328
all 2329
all 2330
all 2331
spec 350 297 625
spec 2332 116 2333
spec 2317 8 2334
spec 2291 101 2335
spec 2266 0 2336
spec 2238 20 2337
mp 2212 2338 625
mp 2205 2339 625
mp 2203 625 625
intro 2341
intro 2342
mp 2207 2340 2343
intro 2344
dne 2345
intro 2346
mp 322 625 625
mp 2196 2348 625
intro 2349
mp 2205 2347 2350
mp 2203 625 2351
intro 2352
gen 2353
mp 2198 625 2354
intro 2355
dne 2356
intro 2357
mp 2199 625 625
intro 2359
intro 2360
mp 2201 625 2361
intro 2362
dne 2363
mp 2199 2358 2364
intro 2365
mp 2193 625 625
intro 2367
intro 2368
mp 2201 625 2369
intro 2370
dne 2371
mp 2193 2366 2372
intro 2373
= 196 116
imp 2375 83
all 2376
imp 2377 83
= 101 1
imp 2379 595
imp 2378 2202
imp 2381 83
imp 2380 2382
mp 2381 625 625
intro 2384
intro 2385
mp 2383 625 2386
intro 2387
dne 2388
= 1 101
imp 2390 83
= 5 116
imp 2392 83
all 2393
imp 2394 83
= 1 0
imp 2396 83
imp 2397 200
imp 91 2398
spec 190 1 625
spec 2399 101 2400
spec 91 101 625
mp 2395 2401 2402
refl 1
law 2404
subst 171 1 101 625 2405
mp 2379 625 2406
intro 2407
mp 2391 2403 2408
mp 2378 2389 2409
mp 2202 2374 2410
intro 2411
mp 1800 625 625
mp 409 2413 625
intro 2414
mp 2189 2412 2415
mp 40 625 2416
intro 2417
gen 2418
mp 411 625 2419
intro 2420
dne 2421
intro 2422
mp 412 625 625
intro 2424
intro 2425
mp 414 625 2426
intro 2427
dne 2428
mp 412 2423 2429
intro 2430
mp 407 625 625
intro 2432
intro 2433
mp 414 625 2434
intro 2435
dne 2436
mp 407 2431 2437
intro 2438
mp 416 625 625
intro 2440
intro 2441
mp 418 625 2442
intro 2443
dne 2444
= 1 20
imp 2446 83
= 5 101
imp 2448 83
all 2449
imp 2450 83
spec 2399 20 2400
spec 91 20 625
mp 2451 2452 2453
subst 171 1 20 625 2405
mp 245 625 2455
intro 2456
mp 2447 2454 2457
mp 251 2445 2458
mp 415 2439 2459
mp 93 625 2460
intro 2461
mp 353 625 625
intro 2463
intro 2464
mp 365 625 2465
intro 2466
dne 2467
mp 245 2468 625
refl 0
law 2470
subst 489 0 101 2469 2471
mp 403 625 625
intro 2473
intro 2474
mp 418 625 2475
intro 2476
dne 2477
mp 245 2478 625
subst 340 101 0 2472 2479
mp 93 625 2480
intro 2481
mp 2187 2462 2482
intro 2483
dne 2484
intro 2485
intro 2486
gen 2487
gen 2488
gen 2489
gen 2490
mp 425 2186 2491
intro 2492
imp 245 171
= 1927 116
imp 2495 83
imp 255 2496
imp 2497 83
imp 2498 83
all 2499
imp 2500 83
imp 251 2501
imp 2502 83
imp 2494 2503
imp 2504 83
imp 2505 83
all 2506
= 231 297
imp 2508 83
imp 230 2509
imp 2510 83
imp 2511 83
all 2512
imp 2513 83
imp 278 2514
imp 2515 83
imp 274 2516
imp 2517 83
imp 2518 83
all 2519
imp 2520 83
spec 286 20 625
spec 2521 8 2522
= 28 116
imp 2524 83
all 2525
imp 2526 83
+ 8 70
= 2528 101
spec 2525 70 625
+ 20 137
= 2531 0
imp 2379 246
= 136 297
imp 2534 83
imp 332 2535
imp 2536 83
imp 2537 83
all 2538
imp 2539 83
imp 2378 2540
imp 2541 83
imp 2533 2542
imp 2543 83
imp 2379 608
+ 2194 8
= 2546 297
imp 2547 83
all 2548
imp 2549 83
imp 2550 83
imp 255 2551
imp 2552 83
imp 2378 2553
imp 2554 83
imp 2545 2555
imp 2556 83
imp 2557 2495
imp 2544 2558
= 116 1
imp 2560 246
= 196 297
imp 2562 83
all 2563
imp 2564 83
+ 2217 0
= 2566 443
imp 2567 83
imp 2226 2568
imp 2569 83
imp 2570 83
all 2571
imp 2572 83
imp 2565 2573
imp 2574 83
imp 2561 2575
imp 2576 83
= 0 297
imp 2560 2578
+ 450 8
= 2580 443
imp 2581 83
all 2582
imp 2583 83
imp 2584 83
imp 332 2585
imp 2586 83
imp 2565 2587
imp 2588 83
imp 2579 2589
imp 2590 83
imp 2591 335
imp 2577 2592
all 2593
= 257 1912
imp 2595 83
imp 255 2596
imp 2597 83
imp 2598 83
all 2599
imp 2600 83
imp 251 2601
imp 2602 83
imp 247 2603
imp 2604 83
= 0 443
imp 245 2606
= 355 1912
imp 2608 83
all 2609
imp 2610 83
imp 2611 83
imp 230 2612
imp 2613 83
imp 251 2614
imp 2615 83
imp 2607 2616
imp 2617 83
= 231 443
imp 2618 2619
imp 2605 2620
all 2621
all 2622
spec 378 101 625
spec 2623 20 2624
spec 2594 0 2625
spec 2559 8 2626
mp 2505 2627 625
mp 419 2628 625
* 0 20
+ 2630 8
+ 137 20
= 0 2632
= 2632 45
* 0 101
= 354 2635
spec 66 20 625
spec 2636 0 2637
refl 382
law 2639
subst 2634 70 2630 2638 2640
subst 2633 382 2631 2641 2640
+ 8 2630
= 28 45
spec 18 8 625
spec 2644 2630 2645
= 2531 28
refl 2528
law 2648
subst 2647 70 2630 2638 2649
subst 2532 2643 2631 2646 2650
subst 2532 2631 382 2642 2651
subst 2532 382 101 2629 2652
mp 2529 2530 2653
intro 2654
mp 2527 625 2655
intro 2656
gen 2657
mp 2507 2523 2658
intro 2659
dne 2660
intro 2661
gen 2662
gen 2663
gen 2664
mp 401 2493 2665
intro 2666
imp 2379 245
+ 323 0
= 2669 297
imp 2670 83
imp 332 2671
imp 2672 83
imp 2673 83
all 2674
imp 2675 83
imp 2378 2676
imp 2677 83
imp 2668 2678
imp 2679 83
imp 2557 261
imp 2680 2681
imp 2378 2682
imp 2591 338
imp 2577 2684
imp 2565 2685
all 2686
imp 2619 83
imp 230 2688
imp 2689 83
imp 2618 2690
imp 2605 2691
imp 251 2692
all 2693
all 2694
spec 372 101 625
spec 2695 20 2696
spec 2687 8 2697
spec 2683 0 2698
mp 251 2699 2458
mp 268 2700 625
mp 366 2701 625
mp 232 625 625
intro 2703
intro 2704
mp 234 2702 2705
intro 2706
dne 2707
mp 232 625 2708
intro 2709
+ 256 8
= 2711 0
= 2711 16
= 256 0
= 256 2630
refl 69
law 2716
subst 2715 20 1 625 2717
subst 2714 720 1 1408 2718
refl 231
law 2720
subst 2713 69 1 2719 2721
subst 2712 5 0 2129 2722
subst 2712 0 101 2469 2723
mp 232 625 2724
intro 2725
mp 2187 2710 2726
intro 2727
dne 2728
intro 2729
intro 2730
gen 2731
gen 2732
gen 2733
gen 2734
mp 379 2667 2735
intro 2736
mp 265 625 625
intro 2738
intro 2739
mp 267 625 2740
intro 2741
dne 2742
mp 251 2743 625
= 2711 116
imp 2745 83
imp 2193 2746
imp 2747 83
* 297 116
+ 2749 0
= 2750 443
imp 2751 83
imp 2226 2752
imp 2753 83
imp 508 83
imp 1129 2755
= 149 297
imp 2757 83
all 2758
imp 2759 83
+ 323 8
= 2761 297
imp 2762 83
imp 2760 2763
imp 2764 83
= 318 443
imp 2766 83
all 2767
imp 2768 83
+ 2749 20
= 2770 443
imp 2771 83
imp 2769 2772
imp 2773 83
imp 2232 2287
imp 2774 2775
= 296 1912
imp 2777 83
all 2778
imp 2779 83
* 443 297
+ 2781 101
= 2782 1912
imp 2783 83
imp 2780 2784
imp 2785 83
imp 1129 83
imp 1371 2787
imp 2788 83
imp 2259 2789
imp 2786 2790
all 2791
* 1912 443
+ 2793 20
= 2794 2042
imp 2795 83
imp 2270 2796
imp 2797 83
= 443 8
imp 2799 341
imp 2800 83
imp 2285 2801
imp 2798 2802
all 2803
all 2804
spec 2317 101 2334
spec 2805 8 2806
spec 2792 0 2807
spec 2776 20 2808
mp 2765 2809 625
mp 2205 2810 625
mp 508 625 625
intro 2812
intro 2813
mp 2756 2811 2814
intro 2815
dne 2816
subst 2754 8 20 2817 625
intro 2818
mp 2205 2819 2350
mp 328 625 2820
intro 2821
gen 2822
mp 2198 625 2823
intro 2824
dne 2825
intro 2826
mp 2199 2827 2364
intro 2828
mp 2193 2829 2372
intro 2830
mp 2378 2389 625
mp 2202 2831 2832
intro 2833
mp 258 625 625
intro 2835
intro 2836
mp 260 625 2837
intro 2838
dne 2839
mp 258 2834 2840
intro 2841
mp 255 625 625
intro 2843
intro 2844
mp 260 625 2845
intro 2846
dne 2847
mp 255 2842 2848
intro 2849
mp 261 2850 625
mp 2748 625 2851
intro 2852
gen 2853
mp 263 2744 2854
intro 2855
dne 2856
intro 2857
intro 2858
intro 2859
gen 2860
gen 2861
gen 2862
gen 2863
mp 373 2737 2864
intro 2865
= 297 173
imp 2867 83
all 2868
spec 201 116 625
= 196 208
imp 2871 83
all 2872
imp 2873 83
= 196 295
imp 2875 83
all 2876
imp 2877 83
= 296 8
imp 2879 83
all 2880
imp 2881 83
imp 2882 200
imp 2878 2883
imp 97 200
imp 278 2885
all 2886
spec 114 54 625
spec 2887 148 2888
spec 2884 116 2889
imp 91 206
spec 155 1 625
spec 2891 20 2892
mp 2451 2893 2453
mp 2874 2890 2894
intro 2348
intro 2896
mp 327 625 2897
intro 2898
dne 2899
mp 322 2895 2900
mp 2565 2870 2901
= 116 20
imp 339 83
imp 2903 2904
imp 2905 83
= 296 9
imp 2907 83
all 2908
imp 2909 83
* 173 116
+ 2911 101
= 2912 443
imp 2913 83
imp 2910 2914
imp 2915 83
* 173 20
+ 2917 8
= 2918 443
imp 2919 83
imp 153 2920
imp 2921 83
= 102 297
imp 2923 83
all 2924
imp 2925 83
= 1965 101
imp 2927 83
all 2928
imp 2929 83
= 2068 8
imp 2931 83
all 2932
imp 2933 83
= 11 443
imp 2935 83
all 2936
imp 2937 83
imp 2938 2260
imp 2934 2939
spec 194 116 625
spec 2940 20 2941
= 318 148
imp 2943 83
all 2944
imp 2945 83
* 9 101
+ 2947 20
= 2948 1912
+ 58 116
= 2950 1912
imp 2951 1898
imp 2949 2952
imp 2946 2953
= 296 208
imp 2955 83
all 2956
imp 2957 83
* 148 8
+ 2959 101
= 2960 2042
* 148 0
+ 2962 297
= 2963 2042
imp 2964 184
imp 2961 2965
imp 2958 2966
all 2967
= 1821 295
imp 2969 83
all 2970
imp 2971 83
* 208 8
+ 2973 116
= 2974 2292
+ 213 20
= 2976 2292
imp 2977 184
imp 2975 2978
imp 2972 2979
all 2980
all 2981
= 304 2318
= 307 2318
imp 2984 184
imp 2983 2985
imp 302 2986
all 2987
all 2988
all 2989
v n11
= 304 2991
= 307 2991
imp 2993 184
imp 2992 2994
imp 302 2995
all 2996
all 2997
all 2998
all 2999
spec 316 443 625
spec 3000 0 3001
spec 2990 8 3002
spec 2982 101 3003
spec 2968 20 3004
spec 2954 116 3005
mp 153 3006 625
mp 2919 3007 625
mp 2913 3008 625
mp 2930 2942 3009
= 1821 148
imp 3011 83
all 3012
imp 3013 83
* 9 297
+ 3015 116
= 3016 1912
+ 58 20
= 3018 1912
imp 3019 2938
imp 3017 3020
imp 3014 3021
= 2240 208
imp 3023 83
all 3024
imp 3025 83
+ 2959 297
= 3027 2042
+ 2962 101
= 3029 2042
imp 3030 184
imp 3028 3031
imp 3026 3032
all 3033
s 1912
+ 3035 0
= 3036 295
imp 3037 83
all 3038
imp 3039 83
+ 2973 443
= 3041 2292
imp 3042 2978
imp 3040 3043
all 3044
all 3045
spec 2990 101 3002
spec 3046 8 3047
spec 3034 116 3048
spec 3022 20 3049
mp 2910 3050 625
mp 2913 3051 625
mp 2919 3052 625
mp 2926 3010 3053
mp 2903 625 3054
+ 2911 8
= 2912 3056
= 2094 45
imp 3058 2903
= 1966 16
imp 3060 1371
all 3061
spec 49 101 625
spec 3062 8 3063
spec 3059 2911 3064
= 3016 0
= 1912 0
= 2948 3018
refl 116
law 3069
subst 2578 116 20 3054 3070
refl 2918
law 3072
subst 3068 20 116 3071 3073
= 0 2948
subst 3075 2918 443 625 3073
subst 3067 2918 3056 3074 3076
subst 3066 443 3056 3077 625
mp 3057 3065 3078
mp 339 3055 3079
intro 3080
intro 3081
mp 2919 625 625
intro 3083
intro 3084
mp 2921 625 3085
intro 3086
dne 3087
mp 2919 3082 3088
intro 3089
mp 153 625 625
intro 3091
intro 3092
mp 2921 625 3093
intro 3094
dne 3095
mp 153 3090 3096
intro 3097
= 318 8
imp 3099 83
all 3100
imp 3101 83
+ 2635 20
= 3103 1912
imp 3104 83
imp 3102 3105
imp 3106 83
subst 3107 297 173 625 625
mp 2922 3098 3108
intro 3109
mp 2913 625 625
intro 3111
intro 3112
mp 2915 625 3113
intro 3114
dne 3115
mp 2913 3110 3116
intro 3117
mp 2910 625 625
intro 3119
intro 3120
mp 2915 625 3121
intro 3122
dne 3123
mp 2910 3118 3124
intro 3125
= 1821 8
imp 3127 83
all 3128
imp 3129 83
+ 1938 116
= 3131 1912
imp 3132 83
imp 3130 3133
imp 3134 83
subst 3135 297 173 625 625
mp 2916 3126 3136
mp 2906 625 3137
intro 3138
gen 3139
mp 2869 2902 3140
intro 3141
dne 3142
intro 3143
intro 3144
gen 3145
gen 3146
gen 3147
gen 3148
gen 3149
gen 3150
mp 351 2866 3151
intro 3152
* 298 20
+ 3154 116
s 3155
+ 3156 0
= 3157 3155
imp 3158 83
all 3159
imp 3160 83
spec 161 304 625
* 298 8
+ 3163 101
+ 3164 0
= 3165 3155
imp 3166 83
all 3167
imp 3168 83
= 3157 3164
imp 3170 83
all 3171
imp 3172 83
* 2239 101
+ 3174 297
s 3175
+ 3176 0
* 2239 20
+ 3178 116
= 3177 3179
imp 3180 83
all 3181
imp 3182 83
+ 3179 0
= 3184 8
imp 3185 83
all 3186
imp 3187 83
= 3177 8
imp 3189 83
all 3190
imp 3191 83
imp 3188 3192
imp 3183 3193
* 3035 116
+ 3195 443
s 3196
+ 3197 0
= 3198 20
imp 3199 83
all 3200
imp 3201 83
= 3198 8
imp 3203 83
all 3204
imp 3205 83
imp 97 3206
imp 3202 3207
all 3208
s 304
spec 114 3210 625
spec 3209 307 3211
spec 3194 304 3212
+ 3154 298
+ 3214 0
= 3215 3164
imp 3216 83
all 3217
imp 3218 83
= 3157 3214
imp 3220 83
all 3221
imp 3222 83
+ 3174 2239
= 3177 3224
imp 3225 83
all 3226
imp 3227 83
+ 3224 0
= 3229 8
imp 3230 83
all 3231
imp 3232 83
imp 3233 3192
imp 3228 3234
+ 303 295
spec 3209 3236 3211
spec 3235 307 3237
+ 3154 295
+ 3239 0
= 3240 3214
imp 3241 83
all 3242
imp 3243 83
= 3157 3239
imp 3245 83
all 3246
imp 3247 83
+ 3174 298
= 3177 3249
imp 3250 83
all 3251
imp 3252 83
+ 3249 0
= 3254 8
imp 3255 83
all 3256
imp 3257 83
imp 3258 3192
imp 3253 3259
+ 303 208
spec 3209 3261 3211
spec 3260 3236 3262
= 3210 3261
= 3156 0
imp 3265 3192
spec 99 3210 625
spec 3266 3261 3267
= 0 3239
addS 303 101
law 3270
refl 3261
law 3272
subst 3269 3261 3210 3271 3273
mp 3264 3268 3274
mp 3248 3263 3275
+ 3154 0
= 3277 3154
imp 3278 83
all 3279
imp 3280 83
+ 3174 0
= 3282 3174
imp 3283 83
all 3284
imp 3285 83
+ 3174 8
= 3254 3287
imp 3288 83
all 3289
imp 3290 83
imp 3130 3291
imp 3286 3292
+ 3195 0
= 3294 3195
imp 3295 83
all 3296
imp 3297 83
+ 3195 20
+ 3299 0
+ 3195 8
= 3300 3301
imp 3302 83
all 3303
imp 3304 83
imp 97 3305
imp 3298 3306
all 3307
s 2042
* 3309 297
+ 3310 0
= 3311 101
imp 3312 83
all 3313
imp 3314 83
+ 3310 20
+ 3316 0
= 3317 124
imp 3318 83
all 3319
imp 3320 83
imp 97 3321
imp 3315 3322
all 3323
all 3324
spec 133 303 625
spec 3325 303 3326
spec 3308 208 3327
spec 3293 295 3328
spec 86 303 625
mp 3281 3329 3330
mp 302 3331 625
mp 3244 3276 3332
mp 3223 3238 3333
+ 3163 0
= 3335 3164
imp 3336 83
all 3337
imp 3338 83
= 3215 3163
imp 3340 83
all 3341
imp 3342 83
= 3229 3178
imp 3344 83
all 3345
imp 3346 83
+ 3178 0
= 3348 8
imp 3349 83
all 3350
imp 3351 83
imp 3352 3233
imp 3347 3353
+ 3195 3035
+ 3355 0
= 3356 20
imp 3357 83
all 3358
imp 3359 83
= 3356 8
imp 3361 83
all 3362
imp 3363 83
imp 97 3364
imp 3360 3365
all 3366
spec 114 3236 625
spec 3367 306 3368
spec 3354 307 3369
* 298 148
+ 3371 0
= 3372 3163
imp 3373 83
all 3374
imp 3375 83
= 3215 3371
imp 3377 83
all 3378
imp 3379 83
* 2239 208
= 3229 3381
imp 3382 83
all 3383
imp 3384 83
+ 3381 0
= 3386 8
imp 3387 83
all 3388
imp 3389 83
imp 3390 3233
imp 3385 3391
* 295 9
spec 3367 3393 3368
spec 3392 306 3394
= 3236 3393
= 3214 0
imp 3397 3233
spec 99 3236 625
spec 3398 3393 3399
= 0 3371
mulS 295 8
law 3402
refl 3393
law 3404
subst 3401 3393 3236 3403 3405
mp 3396 3400 3406
mp 3380 3395 3407
= 1821 298
imp 3409 83
all 3410
imp 3411 83
= 2240 2239
imp 3413 83
all 3414
imp 3415 83
* 2239 8
= 3386 3417
imp 3418 83
all 3419
imp 3420 83
imp 3102 3421
imp 3416 3422
= 3036 3035
imp 3424 83
all 3425
imp 3426 83
* 3035 20
+ 3428 0
* 3035 8
= 3429 3430
imp 3431 83
all 3432
imp 3433 83
imp 97 3434
imp 3427 3435
all 3436
+ 3309 0
= 3438 101
imp 3439 83
all 3440
imp 3441 83
* 3309 20
+ 3443 0
= 3444 137
imp 3445 83
all 3446
imp 3447 83
imp 97 3448
imp 3442 3449
all 3450
all 3451
spec 146 295 625
spec 3452 295 3453
spec 3437 9 3454
spec 3423 0 3455
spec 86 295 625
mp 3412 3456 3457
mp 166 3458 625
mp 3376 3408 3459
mp 3343 3370 3460
= 307 307
spec 3337 20 625
refl 307
law 3464
mp 3462 3463 3465
intro 3466
mp 3339 3461 3467
mp 3219 3334 3468
mp 3173 3213 3469
= 307 304
= 3164 0
imp 3472 3188
spec 99 307 625
spec 3473 304 3474
= 0 3155
refl 304
law 3477
subst 3476 304 297 625 3478
subst 3472 297 304 3479 625
mp 3471 3475 3480
mp 3169 3470 3481
mp 3161 3162 3482
intro 3483
imp 184 83
spec 293 0 625
spec 292 8 3486
mp 3485 3487 625
mp 166 3484 3488
intro 3489
dne 3490
intro 3491
intro 3492
intro 3493
gen 3494
gen 3495
gen 3496
gen 3497
gen 3498
gen 3499
mp 317 3153 3500
intro 3501
imp 489 83
spec 190 0 625
spec 189 8 3504
imp 110 83
imp 3506 397
spec 186 8 625
spec 3507 0 3508
mp 180 3509 625
mp 184 3505 3510
imp 340 110
spec 99 8 625
spec 3512 0 3513
subst 489 0 8 625 2471
mp 93 3514 3515
mp 97 625 3516
intro 3517
mp 3503 3511 3518
intro 3519
gen 3520
gen 3521
mp 294 3502 3522
intro 3523
= 231 116
imp 3525 83
imp 230 3526
imp 3527 83
imp 3528 83
all 3529
imp 3530 83
imp 3531 83
all 3532
imp 3533 83
imp 200 3534
spec 243 8 625
spec 3535 0 3536
spec 2399 0 2400
spec 91 0 625
mp 91 3538 3539
subst 171 1 0 625 2405
mp 171 625 3541
intro 3542
mp 2397 3540 3543
mp 200 3537 3544
imp 2507 83
imp 2379 171
imp 338 83
all 3548
imp 3549 83
imp 2378 3550
imp 3551 83
imp 3547 3552
imp 3553 83
imp 3554 83
all 3555
imp 3556 83
spec 3555 8 625
imp 261 2680
imp 338 2577
all 3560
imp 2690 2605
all 3562
all 3563
spec 272 101 625
spec 3564 20 3565
spec 3561 8 3566
spec 3559 0 3567
mp 235 3568 625
mp 268 3558 3569
intro 3570
mp 3557 625 3571
intro 3572
gen 3573
mp 237 625 3574
intro 3575
dne 3576
mp 3546 625 3577
intro 3578
gen 3579
mp 240 3545 3580
intro 3581
dne 3582
mp 285 625 3583
intro 3584
= 1 1
imp 171 3586
* 8 1
+ 3588 0
= 3589 20
imp 3590 83
imp 291 3591
imp 3592 83
imp 3593 83
all 3594
imp 3595 83
imp 200 3596
imp 3597 83
imp 3587 3598
imp 3599 83
spec 283 1 625
intro 2405
mp 3587 625 3602
imp 200 2397
spec 169 1 625
spec 3604 0 3605
mp 200 3606 625
subst 489 0 1 625 2471
mp 2396 3607 3608
intro 3609
dne 3610
intro 3611
mp 3597 3603 3612
intro 3613
mp 3600 3601 3614
intro 3615
mp 285 625 3616
intro 3617
mp 172 3585 3618
intro 3619
dne 3620
gen 3621
gen 3622
mp 287 3524 3623
intro 3624
spec 3604 20 3605
= 196 148
imp 3627 83
all 3628
imp 3629 83
imp 166 200
imp 3630 3631
spec 2887 173 2888
spec 3632 20 3633
spec 2891 0 2892
mp 91 3635 3539
mp 206 3634 3636
mp 230 625 625
intro 3638
intro 3639
mp 234 625 3640
intro 3641
dne 3642
mp 230 3637 3643
mp 251 3626 3644
refl 20
law 3646
subst 352 20 1 625 3647
mp 2446 3645 3648
intro 3649
dne 3650
intro 3651
mp 247 625 3652
spec 262 0 625
mp 235 3654 625
intro 3655
intro 3656
mp 265 3653 3657
intro 3658
intro 3659
gen 3660
gen 3661
gen 3662
gen 3663
mp 273 3625 3664
intro 3665
spec 201 0 625
mp 200 3667 625
imp 2501 83
all 3669
imp 3670 83
imp 2514 83
all 3672
imp 3673 83
subst 380 8 173 625 632
= 10 148
imp 3676 83
all 3677
imp 3678 83
+ 2962 8
= 3680 116
imp 3681 83
all 3682
imp 3683 83
imp 3684 83
imp 3679 3685
imp 3686 83
imp 3687 83
all 3688
spec 225 0 625
spec 224 20 3690
= 10 295
imp 3692 83
all 3693
imp 3694 83
+ 2973 0
= 3696 297
imp 3697 83
imp 3695 3698
imp 3699 83
imp 3700 83
all 3701
imp 3702 83
imp 3703 83
all 3704
imp 3705 83
= 10 298
imp 3707 83
all 3708
imp 3709 83
+ 303 0
= 3711 443
imp 3712 83
imp 3710 3713
imp 3714 83
imp 3715 83
all 3716
imp 3717 83
imp 3718 83
all 3719
imp 3720 83
spec 3719 0 625
= 149 208
imp 3723 83
all 3724
imp 3725 83
imp 3726 3682
imp 3727 83
spec 3701 8 625
mp 3726 625 625
mp 3681 3730 625
intro 3731
mp 3728 3729 3732
intro 3733
mp 3703 3722 3734
intro 3735
mp 3721 625 3736
intro 3737
gen 3738
mp 3683 625 3739
intro 3740
dne 3741
intro 3742
mp 3684 625 625
intro 3744
intro 3745
mp 3686 625 3746
intro 3747
dne 3748
mp 3684 3743 3749
intro 3750
mp 3679 625 625
intro 3752
intro 3753
mp 3686 625 3754
intro 3755
dne 3756
mp 3679 3751 3757
intro 3758
mp 3687 3759 625
mp 3706 625 3760
intro 3761
gen 3762
mp 3689 3691 3763
intro 3764
dne 3765
subst 3674 173 8 3675 3766
mp 3671 625 3767
intro 3768
gen 3769
mp 176 3668 3770
intro 3771
dne 3772
intro 3773
gen 3774
gen 3775
mp 244 3666 3776
intro 3777
= 214 148
imp 3779 83
all 3780
imp 3781 83
imp 3782 83
imp 212 3783
imp 3784 83
imp 3785 83
all 3786
imp 3787 83
imp 224 3788
all 3789
= 3680 1
imp 3791 83
all 3792
imp 3793 83
imp 3794 83
imp 3679 3795
imp 3796 83
imp 3797 83
all 3798
imp 3799 83
ind 224
+ 58 1
= 3802 1
imp 3803 83
all 3804
imp 3805 83
imp 3806 83
imp 206 3807
imp 3808 83
spec 3798 1 625
spec 206 0 625
mp 206 625 3811
* 173 1
+ 3813 1
= 3814 1
spec 3804 1 625
* 9 1
+ 3817 1
= 3818 0
mul0 173
law 3820
add0 3813
law 3822
subst 3819 3813 1 3821 3823
mp 3815 3816 3824
intro 3825
mp 3806 3812 3826
intro 3827
mp 3809 3810 3828
intro 3829
mp 3800 3801 3830
+ 306 8
= 3832 208
imp 3833 83
all 3834
imp 3835 83
imp 3836 83
imp 3695 3837
imp 3838 83
imp 3839 83
all 3840
imp 3841 83
mp 218 625 625
intro 3843
intro 3844
mp 220 625 3845
intro 3846
dne 3847
* 298 0
+ 3849 8
= 3850 295
imp 3851 83
all 3852
imp 3853 83
imp 3854 83
imp 3710 3855
imp 3856 83
imp 3857 83
all 3858
imp 3859 83
= 9 208
imp 3861 83
s 148
+ 3863 0
= 3864 295
imp 3865 83
all 3866
imp 3867 83
+ 306 148
= 3869 208
imp 3870 83
all 3871
imp 3872 83
imp 3873 83
imp 3868 3874
imp 3875 83
spec 3858 9 625
= 149 295
imp 3878 83
all 3879
imp 3880 83
imp 981 83
s 208
+ 3883 0
= 3884 8
imp 3885 83
all 3886
imp 3887 83
imp 3882 3888
imp 3102 3889
spec 190 9 625
spec 3890 208 3891
mp 3881 3892 625
mp 3862 3893 625
mp 3868 625 3894
+ 213 9
= 3896 148
spec 3871 0 625
+ 303 148
= 3899 0
s 214
+ 303 20
s 3902
= 3903 173
refl 3901
law 3905
subst 3904 214 20 625 3906
addS 213 8
law 3908
subst 3900 3901 148 3907 3909
mp 3897 3898 3910
intro 3911
mp 3873 3895 3912
intro 3913
mp 3876 3877 3914
intro 3915
mp 3860 625 3916
intro 3917
+ 306 1
= 3919 208
imp 3920 83
all 3921
imp 3922 83
imp 3923 83
imp 2878 3924
imp 3925 83
spec 3858 1 625
spec 206 101 625
mp 2878 625 3928
* 208 173
+ 3930 1
= 3931 148
spec 3921 173 625
+ 3393 1
= 3934 0
+ 213 208
= 3236 0
+ 64 0
+ 64 148
= 3938 3939
= 0 295
= 0 148
refl 9
law 3943
subst 3942 9 208 625 3944
refl 208
law 3946
subst 3941 208 9 3945 3947
+ 58 9
refl 3949
law 3950
subst 3940 9 208 3948 3951
subst 3937 3896 148 3910 3952
mulS 208 0
law 3954
add0 3930
law 3956
subst 3935 3930 3936 3955 3957
subst 3935 3936 148 3953 3958
mp 3932 3933 3959
intro 3960
mp 3923 3929 3961
intro 3962
mp 3926 3927 3963
intro 3964
mp 3860 625 3965
intro 3966
mp 3862 3918 3967
intro 3968
dne 3969
mp 3860 625 3970
intro 3971
gen 3972
mp 217 3848 3973
intro 3974
dne 3975
intro 3976
mp 212 625 625
intro 3978
intro 3979
mp 220 625 3980
intro 3981
dne 3982
mp 212 3977 3983
mp 3842 625 3984
intro 3985
gen 3986
mp 223 625 3987
intro 3988
dne 3989
intro 3990
gen 3991
mp 3790 3831 3992
gen 3993
mp 226 3778 3994
intro 3995
gen 3636
mp 207 3996 3997
intro 3998
spec 178 0 625
mp 172 4000 3610
intro 4001
gen 4002
mp 202 3999 4003
intro 4004
= 149 20
imp 4006 83
all 4007
imp 4008 83
spec 161 8 625
= 318 20
imp 4011 83
all 4012
imp 4013 83
imp 97 3102
imp 4014 4015
= 296 20
imp 4017 83
all 4018
imp 4019 83
imp 97 2882
imp 4020 4021
all 4022
spec 114 9 625
spec 4023 0 4024
spec 4016 8 4025
imp 341 3102
imp 110 4027
spec 190 8 625
spec 4028 0 4029
mp 97 4030 625
mp 167 4031 625
mp 166 4026 4032
mp 184 4033 625
mp 4009 4010 4034
intro 4035
dne 4036
intro 4037
intro 4038
gen 4039
gen 4040
mp 195 4005 4041
intro 4042
mp 172 4000 625
= 296 101
imp 4045 83
all 4046
imp 4047 83
spec 4046 0 625
+ 295 8
= 4050 0
= 0 122
refl 124
law 4053
subst 4052 124 20 625 4054
subst 352 20 124 4055 3647
= 4050 117
+ 54 1861
+ 101 173
+ 116 9
= 0 4060
= 4060 0
+ 101 196
+ 116 982
= 4064 0
+ 54 102
+ 54 1801
= 4067 196
= 117 2094
spec 18 101 625
spec 4069 0 4070
refl 4066
law 4072
subst 4068 102 1861 4071 4073
+ 116 196
+ 54 117
= 4075 4076
+ 297 11
+ 8 1965
= 4078 4079
all 4080
spec 37 101 625
spec 4081 54 4082
spec 4077 0 4083
subst 4065 4066 4058 4074 4084
= 4060 117
refl 4059
law 4087
subst 4086 173 196 2164 4088
subst 4062 4063 4058 4085 4089
subst 4061 4059 4058 4090 4088
+ 917 0
+ 54 116
+ 4093 8
= 4094 0
+ 4093 0
= 4096 4076
+ 982 0
+ 54 11
= 4098 4099
all 4100
spec 26 54 625
spec 4101 101 4102
spec 4097 0 4103
subst 4095 4066 4058 4074 4104
= 4050 16
= 295 0
spec 4069 54 4070
= 0 510
+ 101 1
s 4110
+ 116 1
s 4112
= 4113 173
add0 101
law 4115
refl 4111
law 4117
subst 4114 4110 101 4116 4118
addS 101 1
law 4120
subst 965 4111 208 4119 4121
refl 467
law 4123
subst 4109 467 208 4122 4124
subst 4107 467 917 4108 4125
refl 318
law 4127
subst 4106 208 917 4126 4128
subst 4051 4092 4058 4105 4129
subst 4051 4058 4059 4091 4130
subst 4057 173 8 3675 4131
subst 4051 124 20 4056 4132
mp 4011 4049 4133
intro 4134
mp 4048 625 4135
intro 4136
gen 4137
mp 176 4044 4138
intro 4139
dne 4140
mp 4014 625 4141
intro 4142
= 101 102
= 0 4110
refl 1394
law 4146
subst 4145 1394 20 1396 4147
subst 4144 1 0 3608 4148
subst 1129 28 8 625 4149
mp 40 625 4150
intro 4151
dne 4152
mp 4014 625 4153
intro 4154
mp 172 4143 4155
intro 4156
dne 4157
mp 4014 625 4158
intro 4159
gen 4160
mp 96 625 4161
intro 4162
dne 4163
intro 4164
intro 4165
gen 4166
gen 4167
mp 191 4043 4168
intro 4169
imp 166 83
= 11 148
imp 4172 83
all 4173
imp 4174 83
imp 4171 4175
all 4176
imp 186 4177
all 4178
imp 91 83
= 11 1
imp 4181 83
all 4182
imp 4183 83
imp 4180 4184
all 4185
ind 186
mp 91 625 3539
intro 4188
dne 4189
intro 4190
gen 4191
mp 4186 4187 4192
= 28 208
imp 4194 83
all 4195
imp 4196 83
= 11 295
imp 4198 83
all 4199
imp 4200 83
spec 155 0 625
spec 154 20 4202
= 117 8
imp 4204 83
all 4205
imp 4206 83
imp 4207 83
imp 4208 1898
spec 4209 0 625
imp 4207 2910
spec 155 20 625
spec 4211 0 4212
mp 110 4213 625
subst 2882 173 8 3675 4214
mp 4014 625 4215
intro 4216
mp 3506 4210 4217
mp 397 4203 4218
subst 4201 173 8 3675 4219
mp 4197 625 4220
intro 4221
gen 4222
mp 176 4044 4223
intro 4224
dne 4225
mp 4175 625 4226
intro 4227
= 11 208
imp 4229 83
all 4230
imp 4231 83
spec 91 9 625
subst 4232 1 0 3608 4233
mp 4175 625 4234
intro 4235
mp 172 4228 4236
intro 4237
dne 4238
intro 4239
gen 4240
intro 4241
gen 4242
mp 4179 4193 4243
mp 187 4170 4244
intro 4245
= 173 1
imp 4247 83
= 9 173
imp 4249 83
all 4250
imp 4251 83
imp 4248 4252
imp 178 4253
all 4254
imp 3586 83
= 1 173
imp 4257 83
all 4258
imp 4259 83
imp 4256 4260
ind 178
mp 3586 625 2405
intro 4263
dne 4264
intro 4265
mp 4261 4262 4266
= 173 173
spec 4250 0 625
refl 173
law 4270
mp 4268 4269 4271
intro 4272
intro 4273
intro 4274
gen 4275
mp 4255 4267 4276
mp 179 4246 4277
intro 4278
mp 166 4026 625
spec 99 0 625
spec 98 8 4281
subst 380 8 0 625 632
mp 489 4282 4283
mp 184 4280 4284
mp 4009 4010 4285
intro 4286
intro 4287
gen 4288
gen 4289
mp 170 4279 4290
intro 4291
nz 0
law 4293
+ 8 173
= 4295 1186
+ 0 9
= 4297 2
= 9 1
imp 4298 4299
+ 0 148
= 4301 16
= 148 8
imp 4302 4303
all 4304
spec 49 173 625
spec 4305 1 4306
spec 4300 8 4307
+ 20 9
= 4309 0
+ 148 8
= 4311 0
= 0 1394
refl 1186
law 4314
subst 4313 1186 8 1188 4315
subst 4312 8 1186 4316 625
+ 54 16
= 0 4311
+ 983 8
= 4320 0
= 1579 196
spec 2644 0 2645
refl 4099
law 4324
subst 4322 11 16 4323 4325
+ 983 0
+ 54 28
= 4327 4328
spec 4101 8 4102
spec 4329 0 4330
subst 4321 4099 4318 4326 4331
= 4311 16
spec 2644 54 2645
= 0 463
= 463 0
s 1394
= 4337 173
refl 2151
law 4339
subst 4338 1186 8 1188 4340
addS 8 1
law 4342
subst 4336 2151 9 4341 4343
refl 2147
law 4345
subst 4335 2147 9 4344 4346
subst 981 2147 982 4334 4347
refl 10
law 4349
subst 4333 9 982 4348 4350
subst 4312 4098 4318 4332 4351
subst 4319 10 4318 4352 4350
+ 8 196
+ 20 982
= 4355 0
+ 20 196
= 4357 4328
+ 101 11
+ 8 102
= 4359 4360
all 4361
spec 37 8 625
spec 4362 54 4363
spec 4358 0 4364
subst 4356 4099 4318 4326 4365
= 4309 28
refl 4295
law 4368
subst 4367 173 196 2164 4369
subst 4310 4354 4318 4366 4370
subst 4310 4318 10 4353 4371
subst 4310 10 1186 4317 4372
mp 4296 4308 4373
mp 4247 4294 4374
mp 83 625 4375
intro 4376
gen 4377
mp 159 625 4378
intro 4379
dne 4380
intro 4381
gen 4382
mp 162 4292 4383
intro 4384
spec 2944 0 625
+ 208 8
= 4387 173
= 0 124
refl 28
law 4390
subst 4389 28 8 625 4391
subst 380 8 28 4392 632
= 4387 0
+ 54 45
s 28
s 124
= 0 4397
= 4397 0
+ 45 54
+ 8 101
+ 4401 54
= 4402 0
+ 0 983
= 4354 4099
spec 37 0 625
spec 36 54 4406
spec 4405 20 4407
+ 0 463
+ 8 467
= 4410 11
refl 4409
law 4412
subst 4411 463 983 1864 4413
+ 4401 0
= 4415 4360
spec 26 0 625
spec 25 20 4417
spec 4416 54 4418
subst 4403 4409 4404 4414 4419
subst 4403 4404 4395 4408 4420
s 45
= 0 4402
+ 45 1
s 4424
+ 4401 1
s 4426
= 4427 173
add0 45
law 4429
refl 4425
law 4431
subst 4428 4424 45 4430 4432
addS 45 1
law 4434
subst 4403 4425 4422 4433 4435
refl 4400
law 4437
subst 4423 4400 4422 4436 4438
= 4397 173
spec 1862 0 1863
refl 4396
law 4442
subst 4440 28 45 4441 4443
subst 4399 4422 4400 4439 4444
subst 4399 4400 4395 4421 4445
subst 4398 4396 4395 4446 4443
+ 917 8
= 4448 0
+ 54 124
= 4450 196
refl 4328
law 4452
subst 4451 28 45 4441 4453
= 4092 4066
spec 4101 20 4102
spec 4455 0 4456
subst 4449 4328 4395 4454 4457
= 4387 16
= 208 0
= 0 467
= 4111 173
refl 4337
law 4463
subst 4462 1394 20 1396 4464
addS 20 1
law 4466
subst 959 4337 148 4465 4467
refl 463
law 4469
subst 4461 463 148 4468 4470
subst 4460 463 983 1864 4471
refl 149
law 4473
subst 4459 148 983 4472 4474
subst 4394 4327 4395 4458 4475
subst 4394 4395 4396 4447 4476
subst 4388 28 8 4393 4477
mp 150 4386 4478
intro 4479
mp 2946 625 4480
intro 4481
gen 4482
mp 96 625 4483
intro 4484
dne 4485
intro 4486
gen 4487
gen 4488
mp 156 4385 4489
intro 4490
* 297 101
+ 4492 0
= 4493 135
imp 4494 83
all 4495
imp 4496 83
* 443 116
+ 4498 0
= 4499 4492
imp 4500 83
all 4501
imp 4502 83
* 8 101
+ 4504 2194
+ 4492 4505
= 4506 135
spec 4501 4505 625
* 20 116
+ 4509 64
+ 4498 4510
= 4511 2635
+ 443 20
= 0 4513
refl 1813
law 4515
subst 4514 1813 116 625 4516
subst 2578 116 1813 4517 3070
* 4513 8
+ 4509 4519
+ 4498 4520
* 4513 0
= 4521 4522
= 0 1801
refl 102
law 4525
subst 4524 102 20 625 4526
subst 352 20 102 4527 3647
= 4521 0
* 101 297
+ 4504 4530
+ 1938 4531
+ 64 4532
* 1813 102
* 4513 1801
= 0 4535
= 4535 0
+ 8 297
* 4538 1861
+ 20 443
+ 8 116
* 4540 4541
= 4542 0
+ 64 4504
+ 1938 4530
+ 4544 4545
* 8 20
+ 4547 4509
* 116 443
+ 1946 4549
+ 4548 4550
= 4551 0
+ 4504 4545
+ 64 4553
+ 4509 4550
+ 4547 4555
+ 4547 0
= 4556 4557
+ 4509 1986
+ 4509 0
+ 1946 4560
= 4559 4561
+ 4530 11
+ 4530 0
+ 8 4564
= 4563 4565
all 4566
spec 37 4504 625
spec 4567 1938 4568
spec 4562 4530 4569
refl 4554
law 4571
subst 4558 4553 4532 4570 4572
+ 4548 0
+ 4547 4560
= 4574 4575
* 20 101
+ 4577 8
+ 4578 0
+ 4577 11
= 4579 4580
all 4581
spec 26 64 625
spec 4582 4504 4583
spec 4576 4545 4584
subst 4552 4554 4533 4573 4585
* 8 1861
* 297 1861
+ 4587 4588
* 20 4541
* 443 4541
+ 4590 4591
= 4592 0
+ 4544 4588
+ 4548 4591
= 4595 4574
= 4591 0
+ 450 4492
+ 1915 4498
= 4599 0
+ 1938 4492
+ 1946 4498
= 4602 1986
spec 1998 101 1999
refl 4601
law 4605
subst 4603 4492 4530 4604 4606
+ 0 4498
= 4599 4608
refl 4598
law 4610
subst 4609 450 1938 2000 4611
subst 4600 4601 4545 4607 4612
* 443 11
+ 1915 448
= 4614 4615
* 1912 11
+ 1913 1988
= 4617 4618
all 4619
spec 74 297 625
spec 4620 0 4621
spec 4616 101 4622
subst 4597 4598 4545 4613 4623
refl 4594
law 4625
subst 4596 4588 4545 4624 4626
+ 0 4591
= 4592 4628
= 4590 0
+ 59 4504
+ 69 4509
+ 0 4509
= 4632 4633
= 70 2630
spec 66 8 625
spec 4635 0 4636
refl 4631
law 4638
subst 4634 59 64 4637 4639
* 101 11
+ 137 354
= 4641 4642
all 4643
spec 74 8 625
spec 4644 0 4645
spec 72 101 4646
subst 4630 4631 4544 4640 4647
refl 4589
law 4649
subst 4629 4587 4544 4648 4650
subst 4593 4594 4546 4627 4651
* 4540 0
+ 70 448
= 4653 4654
* 124 0
+ 354 59
= 4656 4657
all 4658
spec 80 8 625
spec 4659 297 4660
spec 4655 1861 4661
subst 4543 4589 4546 4652 4662
subst 4543 4546 4533 4586 4663
* 4538 102
* 4540 1801
= 4666 4653
refl 4665
law 4668
subst 4667 102 1861 4071 4669
* 0 1801
= 4535 4671
+ 0 443
= 2068 4673
spec 18 297 625
spec 4674 8 4675
refl 4534
law 4677
subst 4672 1813 4538 4676 4678
subst 4537 4665 4539 4670 4679
subst 4537 4539 4533 4664 4680
subst 4536 4534 4533 4681 4678
+ 1938 4504
+ 64 4683
+ 4530 4684
+ 1946 4509
+ 4547 4686
+ 4549 4687
= 4688 0
+ 4530 4683
+ 64 4690
+ 4549 4686
+ 4547 4692
= 4693 4557
= 4692 0
+ 4530 4504
+ 1938 4696
+ 4549 4509
+ 1946 4698
= 4699 1986
+ 4549 0
+ 0 4549
= 4701 4702
spec 18 4530 625
spec 4703 4504 4704
refl 4697
law 4706
subst 4700 4696 4531 4705 4707
+ 4549 1986
+ 1946 4701
= 4709 4710
* 297 1912
+ 4712 11
+ 4712 0
+ 8 4714
= 4713 4715
all 4716
spec 37 4530 625
spec 4717 1938 4718
spec 4711 4504 4719
subst 4695 4697 4532 4708 4720
refl 4691
law 4722
subst 4694 4690 4532 4721 4723
+ 4549 4557
+ 4547 4701
= 4725 4726
spec 4717 64 4718
spec 4727 4683 4728
subst 4689 4691 4533 4724 4729
* 1813 0
+ 4504 4731
+ 4530 4732
+ 4549 4520
= 4734 4701
= 4520 0
+ 64 1938
+ 4504 4737
+ 4547 1946
+ 4509 4739
= 4740 0
+ 4504 1938
+ 64 4742
+ 4509 1946
+ 4547 4744
= 4745 4557
= 4560 4633
spec 18 4504 625
spec 4747 1938 4748
refl 4743
law 4750
subst 4746 4742 4683 4749 4751
+ 4509 4557
= 4753 4575
spec 4567 64 4568
spec 4754 1938 4755
subst 4741 4743 4684 4752 4756
= 4520 4560
= 4519 0
* 4538 0
* 4540 8
= 4761 0
+ 59 450
+ 69 1915
= 4764 0
+ 64 450
+ 4547 1915
= 4767 4557
refl 4766
law 4769
subst 4768 450 1938 2000 4770
+ 0 1915
= 4764 4772
refl 4763
law 4774
subst 4773 59 64 4637 4775
subst 4765 4766 4737 4771 4776
spec 4655 0 4661
subst 4762 4763 4737 4777 4778
= 4519 64
refl 4731
law 4781
subst 4780 1813 4538 4676 4782
subst 4759 4760 4737 4779 4783
refl 4732
law 4785
subst 4758 4731 4737 4784 4786
subst 4736 4738 4684 4757 4787
refl 4733
law 4789
subst 4735 4732 4684 4788 4790
+ 0 4520
= 4521 4792
+ 4492 4732
refl 4794
law 4795
subst 4793 4492 4530 4604 4796
subst 4529 4733 4685 4791 4797
subst 4529 4685 4533 4730 4798
subst 4529 4533 4534 4682 4799
subst 4523 102 20 4528 4800
subst 4512 1813 116 4518 4801
mp 4507 4508 4802
intro 4803
mp 4503 625 4804
intro 4805
gen 4806
mp 105 625 4807
intro 4808
dne 4809
mp 4497 625 4810
intro 4811
gen 4812
mp 120 625 4813
intro 4814
dne 4815
intro 4816
intro 4817
gen 4818
gen 4819
gen 4820
gen 4821
mp 147 4491 4822
intro 4823
+ 297 101
+ 4825 0
= 4826 122
imp 4827 83
all 4828
imp 4829 83
+ 443 116
+ 4831 0
= 4832 4825
imp 4833 83
all 4834
imp 4835 83
+ 4825 11
= 4837 122
spec 4834 11 625
+ 4831 21
= 4840 1861
+ 4513 0
= 4840 4842
= 4840 0
+ 101 297
+ 8 4845
+ 0 4846
+ 1813 102
+ 4513 1801
= 0 4849
= 4849 0
+ 4538 1861
+ 4540 4541
= 4853 0
+ 0 4845
+ 8 4855
spec 4362 0 4363
spec 35 4845 4857
+ 297 1861
+ 8 4859
+ 443 4541
+ 20 4861
= 4862 28
= 4861 0
+ 0 4825
+ 8 4831
= 4866 11
spec 4674 101 4675
refl 4865
law 4869
subst 4867 4825 4845 4868 4870
+ 1912 11
+ 8 2018
= 4872 4873
all 4874
spec 37 297 625
spec 4875 0 4876
spec 2070 101 4877
subst 4864 4865 4855 4871 4878
refl 4860
law 4880
subst 4863 4859 4855 4879 4881
+ 4540 0
+ 20 2068
= 4883 4884
+ 124 0
= 4886 4359
all 4887
spec 26 8 625
spec 4888 297 4889
spec 4885 1861 4890
subst 4854 4860 4856 4882 4891
subst 4854 4856 4847 4858 4892
+ 4538 102
+ 4540 1801
= 4895 4883
refl 4894
law 4897
subst 4896 102 1861 4071 4898
+ 0 1801
= 4849 4900
refl 4848
law 4902
subst 4901 1813 4538 4676 4903
subst 4851 4894 4852 4899 4904
subst 4851 4852 4847 4893 4905
subst 4850 4848 4847 4906 4903
+ 4845 16
+ 116 443
+ 4909 2168
= 4910 0
+ 0 4538
+ 101 4912
+ 8 4540
+ 116 4914
= 4915 0
+ 101 4538
+ 0 4917
+ 116 4540
+ 8 4919
= 4920 11
+ 116 28
+ 20 117
= 4922 4923
spec 4081 8 4082
spec 4924 297 4925
refl 4918
law 4927
subst 4921 4917 4846 4926 4928
+ 116 11
+ 8 117
= 4930 4931
spec 4081 0 4082
spec 4932 4538 4933
subst 4916 4918 4847 4929 4934
+ 297 16
+ 101 4936
+ 443 2168
+ 116 4938
= 4939 117
= 4938 0
+ 0 1813
+ 8 4513
= 4943 11
refl 4942
law 4945
subst 4944 1813 4538 4676 4946
spec 2070 8 4877
subst 4941 4942 4912 4947 4948
refl 4937
law 4950
subst 4940 4936 4912 4949 4951
+ 4909 0
+ 116 2068
= 4953 4954
+ 1813 0
= 4956 4078
all 4957
spec 26 101 625
spec 4958 297 4959
spec 4955 16 4960
subst 4911 4937 4913 4952 4961
subst 4911 4913 4847 4935 4962
+ 4845 11
+ 4909 21
= 4965 4953
refl 4964
law 4967
subst 4966 11 16 4323 4968
+ 0 21
= 4840 4970
refl 4837
law 4972
subst 4971 4825 4845 4868 4973
subst 4844 4964 4908 4969 4974
subst 4844 4908 4847 4963 4975
subst 4844 4847 4848 4907 4976
subst 4843 102 20 4528 4977
subst 4841 1813 116 4518 4978
mp 4838 4839 4979
intro 4980
mp 4836 625 4981
intro 4982
gen 4983
mp 105 625 4984
intro 4985
dne 4986
mp 4830 625 4987
intro 4988
gen 4989
mp 120 625 4990
intro 4991
dne 4992
intro 4993
intro 4994
gen 4995
gen 4996
gen 4997
gen 4998
mp 134 4824 4999
intro 5000
= 117 20
imp 5002 83
all 5003
imp 5004 83
= 4930 20
spec 2928 11 625
+ 297 21
= 5008 0
= 5008 16
= 0 1372
refl 1801
law 5012
subst 5011 1801 101 625 5013
refl 101
law 5015
subst 608 101 1801 5014 5016
+ 0 4541
+ 1801 0
+ 1372 8
= 0 5020
= 5020 0
+ 4541 0
+ 20 297
+ 5024 8
= 5025 0
+ 8 2094
spec 35 116 4857
+ 20 1813
= 5029 28
spec 1967 0 1968
refl 4931
law 5032
subst 5030 117 2094 5031 5033
+ 5024 0
+ 20 1965
= 5035 5036
spec 4888 116 4889
spec 5037 0 5038
subst 5026 4931 5027 5034 5039
subst 5026 5027 5018 5028 5040
= 5020 16
spec 1967 8 1968
refl 5019
law 5044
subst 5042 1801 4541 5043 5045
subst 5022 5023 5018 5041 5046
subst 5021 5019 5018 5047 5045
+ 116 16
+ 297 2168
= 5050 0
+ 8 1372
= 5052 11
refl 4900
law 5054
subst 5053 1801 4541 5043 5055
spec 2071 0 2072
spec 4080 8 5057
subst 5051 4900 5018 5056 5058
= 5008 1965
refl 4930
law 5061
subst 5060 11 16 4323 5062
subst 5009 5049 5018 5059 5063
subst 5009 5018 5019 5048 5064
subst 5010 1801 101 5017 5065
subst 5009 102 20 4528 5066
mp 5006 5007 5067
intro 5068
mp 2930 625 5069
intro 5070
gen 5071
mp 105 625 5072
intro 5073
dne 5074
mp 5005 625 5075
intro 5076
gen 5077
mp 105 625 5078
intro 5079
dne 5080
intro 5081
intro 5082
gen 5083
gen 5084
gen 5085
mp 115 5001 5086
intro 5087
= 1186 0
spec 95 1 625
= 1394 0
subst 5091 8 0 625 1188
mp 5089 5090 5092
intro 5093
intro 5094
gen 5095
gen 5096
mp 100 5088 5097
intro 5098
spec 89 0 625
mp 6 5100 2129
intro 5101
gen 5102
mp 92 5099 5103
intro 5104
spec 84 1 625
mp 3 5106 2154
intro 5107
gen 5108
mp 87 5105 5109
intro 5110
* 426 8
= 5112 0
* 0 21
* 8 426
= 5115 0
+ 2630 64
+ 4504 4547
= 5118 0
+ 70 64
+ 137 4547
= 5121 1927
spec 66 0 625
spec 65 8 5123
refl 5120
law 5125
subst 5122 64 59 5124 5126
+ 0 4547
= 5118 5128
spec 65 20 5123
refl 5117
law 5131
subst 5129 2630 70 5130 5132
subst 5119 5120 77 5127 5133
* 8 102
+ 4504 59
= 5135 5136
spec 74 0 625
spec 73 20 5138
spec 5137 8 5139
subst 5116 5117 77 5134 5140
* 426 0
* 0 426
= 5142 5143
spec 66 21 625
spec 5144 0 5145
subst 5113 5114 77 5141 5146
gen 5147
gen 5148
gen 5149
mp 81 5111 5150
intro 5151
* 20 4295
* 20 173
+ 69 5154
= 5153 5155
imp 72 5156
all 5157
* 8 2
+ 59 3588
= 5159 5160
ind 72
* 20 1186
= 5163 0
= 69 0
+ 59 1
+ 69 1
= 5167 231
* 20 1
= 0 5169
mul0 8
law 5171
refl 3588
law 5173
subst 5170 3588 1 5172 5174
refl 5166
law 5176
subst 5168 1 3588 5175 5177
= 0 5167
add0 59
law 5180
subst 5179 5166 59 5181 5177
subst 5165 5166 5160 5178 5182
= 5163 70
refl 5159
law 5185
subst 5184 2 0 2154 5186
subst 5164 59 5160 5183 5187
mp 5161 5162 5188
* 101 4309
= 5190 0
* 20 12
* 101 700
= 5193 0
+ 68 20
* 101 21
+ 5196 101
= 5197 0
+ 71 20
+ 256 137
+ 5200 101
= 5201 0
+ 70 20
+ 69 5203
+ 137 101
+ 256 5205
= 5206 257
* 101 9
= 0 5208
mulS 20 0
law 5210
refl 5154
law 5212
subst 5209 5154 5203 5211 5213
refl 5204
law 5215
subst 5207 5203 5154 5214 5216
+ 5200 0
+ 256 1927
= 5218 5219
+ 2761 0
+ 323 11
= 5221 5222
all 5223
spec 26 69 625
spec 5224 70 5225
spec 5220 20 5226
subst 5202 5204 5155 5217 5227
= 5197 1861
refl 5195
law 5230
subst 5229 68 71 625 5231
subst 5198 5199 5155 5228 5232
mulS 20 11
law 5234
subst 5194 5195 5155 5233 5235
= 5190 354
addS 8 0
law 5238
refl 5153
law 5240
subst 5237 4295 12 5239 5241
subst 5191 5192 5155 5236 5242
intro 5243
gen 5244
mp 5158 5189 5245
gen 5246
gen 5247
mp 75 5152 5248
intro 5249
* 8 173
* 173 8
= 5251 5252
imp 65 5253
all 5254
= 1859 51
ind 65
= 3588 0
= 0 720
refl 51
law 5260
subst 5259 51 1 1217 5261
mul0 0
law 5263
subst 5258 1 51 5262 5264
mp 5256 5257 5265
* 20 9
= 5267 0
+ 59 8
+ 69 20
= 5270 0
+ 64 8
* 9 20
= 0 5273
spec 62 0 625
spec 61 8 5275
refl 5252
law 5277
subst 5274 5252 5272 5276 5278
= 5270 45
refl 5269
law 5281
subst 5280 59 64 625 5282
subst 5271 5272 5252 5279 5283
mulS 8 0
law 5285
subst 5268 5269 5252 5284 5286
intro 5287
gen 5288
mp 5255 5266 5289
gen 5290
mp 67 5250 5291
intro 5292
* 9 173
+ 5251 173
= 5294 5295
imp 61 5296
all 5297
+ 1859 1
= 3813 5299
ind 61
= 3817 0
+ 3588 1
= 0 5303
add0 1859
law 5305
refl 5299
law 5307
subst 5304 5299 1859 5306 5308
= 0 3588
refl 1859
law 5311
subst 5310 1859 1 5264 5312
subst 2396 1859 5299 5309 5313
subst 5302 1 5299 5314 3821
mp 5300 5301 5315
* 148 9
= 5317 0
+ 2959 148
= 5319 0
+ 60 9
+ 69 8
+ 5322 148
= 5323 0
+ 60 8
s 5325
+ 5322 20
s 5327
= 5328 0
+ 5269 0
s 5330
+ 5270 8
s 5332
= 5333 0
+ 5269 173
+ 5270 9
= 5336 4297
= 0 5267
refl 5251
law 5339
subst 5338 5251 5269 5286 5340
refl 5335
law 5342
subst 5337 5269 5251 5341 5343
= 0 5336
addS 5269 0
law 5346
subst 5345 5335 5331 5347 5343
subst 5334 5335 5295 5344 5348
= 5328 173
+ 5322 0
+ 231 8
= 5351 5352
+ 2711 0
+ 257 8
= 5354 5355
all 5356
spec 32 59 625
spec 5357 0 5358
spec 5353 8 5359
refl 5326
law 5361
subst 5350 5325 5330 5360 5362
subst 5329 5331 5295 5349 5363
addS 60 8
law 5365
subst 5324 5326 5295 5364 5366
= 5319 4301
subst 5368 58 60 625 3951
subst 5320 5321 5295 5367 5369
mulS 9 0
law 5371
subst 5318 3949 5295 5370 5372
intro 5373
gen 5374
mp 5298 5316 5375
gen 5376
mp 63 5293 5377
intro 5378
* 54 173
= 5380 173
imp 56 5381
all 5382
* 54 1
= 5384 1
ind 56
mul0 54
law 5387
mp 5385 5386 5388
* 54 9
= 5390 0
+ 709 54
= 5392 0
s 1326
+ 709 1
s 5395
= 5396 0
s 55
s 709
= 5399 173
refl 5398
law 5401
subst 5400 55 0 625 5402
= 5396 173
add0 55
law 5405
refl 5394
law 5407
subst 5404 1326 55 5406 5408
subst 5397 5398 173 5403 5409
addS 55 1
law 5411
subst 5393 5394 173 5410 5412
mulS 54 0
law 5414
subst 5391 900 173 5413 5415
intro 5416
gen 5417
mp 5383 5389 5418
mp 57 5379 5419
intro 5420
* 1 173
= 5422 1
imp 52 5423
all 5424
* 1 1
= 5426 1
ind 52
mul0 1
law 5429
mp 5427 5428 5430
* 1 9
= 5432 0
+ 720 1
= 5434 0
add0 51
law 5436
subst 5435 51 1 625 5437
mulS 1 0
law 5439
subst 5433 1089 1 5438 5440
intro 5441
gen 5442
mp 5425 5431 5443
mp 53 5421 5444
intro 5445
= 102 28
imp 5447 2203
= 117 11
imp 5449 1366
all 5450
spec 43 20 625
spec 5451 8 5452
spec 5448 0 5453
= 124 0
= 4401 0
spec 17 8 2145
subst 5456 16 11 5457 625
subst 5455 45 11 5458 4441
mp 39 5454 5459
intro 5460
gen 5461
gen 5462
gen 5463
mp 50 5446 5464
intro 5465
+ 20 173
= 5467 4295
imp 5468 40
imp 41 5469
all 5470
= 1186 2
imp 5472 93
ind 41
subst 5091 2 0 2154 625
subst 340 1186 0 5475 4316
intro 5476
mp 5473 5474 5477
= 4396 12
inj 28 11
law 5480
+ 101 9
= 5482 0
subst 5483 4295 12 5239 625
= 0 5482
addS 20 0
law 5486
refl 5467
law 5488
subst 5485 5467 4396 5487 5489
subst 4399 5467 12 5484 5490
mp 5479 5481 5491
mp 39 625 5492
intro 5493
intro 5494
gen 5495
mp 5471 5478 5496
gen 5497
gen 5498
mp 44 5466 5499
intro 5500
+ 101 21
= 5502 0
+ 426 8
= 5504 0
+ 2168 0
+ 2169 0
+ 20 102
= 5507 5508
spec 4888 20 4889
spec 5509 0 5510
= 5504 16
spec 1862 8 1863
refl 22
law 5514
subst 5512 21 2168 5513 5515
subst 5505 5506 34 5511 5516
= 0 5504
+ 426 0
+ 101 28
= 5519 5520
= 5019 4930
all 5522
spec 26 20 625
spec 5523 8 5524
spec 5521 0 5525
subst 5518 22 23 5526 5515
subst 5503 22 34 5517 5527
gen 5528
gen 5529
gen 5530
mp 38 5501 5531
intro 5532
+ 20 16
+ 124 20
= 0 5535
spec 5523 0 5524
spec 4887 8 5537
refl 29
law 5539
subst 5536 29 5534 5538 5540
= 5502 102
refl 23
law 5543
subst 5542 11 16 4323 5544
subst 5503 5534 29 5541 5545
subst 5505 23 29 5546 5526
gen 5547
gen 5548
gen 5549
mp 33 5533 5550
intro 5551
+ 21 173
+ 20 4295
= 5553 5554
imp 24 5555
all 5556
+ 11 1
+ 8 2
= 5558 5559
ind 24
+ 21 1
= 5562 0
= 21 28
= 0 1186
refl 2
law 5566
subst 5565 2 0 2154 5567
refl 11
law 5569
subst 5564 0 2 5568 5570
add0 11
law 5572
subst 5563 11 5559 5571 5573
mp 5560 5561 5574
+ 426 9
= 5576 0
s 22
s 5504
= 5579 0
s 23
s 5502
= 5582 0
+ 20 12
+ 101 700
= 5585 102
= 0 4309
subst 5587 4295 12 5239 4369
refl 5584
law 5589
subst 5586 12 4295 5588 5590
= 0 5585
addS 20 11
law 5593
subst 5592 5584 5581 5594 5590
subst 5583 5584 5554 5591 5595
= 5579 173
refl 5578
law 5598
subst 5597 22 23 625 5599
subst 5580 5581 5554 5596 5600
addS 21 0
law 5602
subst 5577 5578 5554 5601 5603
intro 5604
gen 5605
mp 5557 5575 5606
gen 5607
gen 5608
mp 27 5552 5609
intro 5610
+ 173 8
= 4295 5612
imp 17 5613
all 5614
= 2 5
ind 17
= 0 1180
refl 5
law 5619
subst 5618 5 0 2129 5620
subst 5089 0 5 5621 2154
mp 5616 5617 5622
= 700 0
s 16
+ 9 20
= 0 5626
spec 14 0 625
spec 13 8 5628
refl 5612
law 5630
subst 5627 5612 5625 5629 5631
= 700 173
refl 12
law 5634
subst 5633 11 16 625 5635
subst 5624 5625 5612 5632 5636
subst 4310 12 5612 5637 5239
intro 5638
gen 5639
mp 5615 5623 5640
gen 5641
mp 19 5611 5642
intro 5643
+ 9 173
s 4295
= 5645 5646
imp 13 5647
all 5648
+ 173 1
= 5650 2150
ind 13
+ 9 1
= 5653 0
subst 4249 0 2 5568 4271
add0 173
law 5656
subst 5654 173 2150 5655 5657
mp 5651 5652 5658
+ 148 9
= 5660 0
s 10
s 4311
= 5663 0
s 12
s 700
= 5666 173
refl 5665
law 5668
subst 5667 12 4295 5588 5669
= 5663 173
refl 5662
law 5672
subst 5671 10 12 625 5673
subst 5664 5665 5646 5670 5674
addS 9 0
law 5676
subst 5661 5662 5646 5675 5677
intro 5678
gen 5679
mp 5649 5659 5680
gen 5681
mp 15 5644 5682
intro 5683
+ 1 173
= 5685 173
imp 6 5686
all 5687
ind 6
mp 728 5689 1194
+ 1 9
= 5691 0
s 5
s 1180
= 5694 173
refl 5693
law 5696
subst 5695 5 0 625 5697
addS 1 0
law 5699
subst 5692 5693 173 5698 5700
intro 5701
gen 5702
mp 5688 5690 5703
mp 7 5684 5704
intro 5705
gen 2154
mp 4 5706 5707"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((n0 + (Nat.succ 0)) * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (n0 + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((n0 + (Nat.succ 0)) * n3) + n2) = n1))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)))))) :=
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
