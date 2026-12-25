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
* 1 3
+ 19 12
= 20 0
imp 21 8
all 22
imp 23 8
imp 24 8
imp 18 25
imp 26 8
imp 11 27
imp 28 8
imp 5 29
imp 30 8
v n2
s 32
+ 33 3
= 34 1
imp 35 8
all 36
imp 37 8
= 12 3
imp 38 39
imp 31 40
all 41
all 42"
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
imp 166 83
imp 402 184
all 403
all 404
+ 101 20
= 406 11
imp 340 407
imp 339 408
all 409
all 410
all 411
all 412
= 173 196
all 414
* 1 20
+ 416 0
= 8 417
imp 93 418
all 419
all 420
all 421
v n6
+ 423 297
= 424 20
+ 116 101
= 426 8
* 423 0
+ 428 116
* 297 0
+ 430 101
+ 429 431
= 432 382
imp 427 433
imp 425 434
all 435
all 436
all 437
all 438
all 439
all 440
all 441
= 11 1
imp 443 83
all 444
imp 445 83
imp 397 340
imp 110 447
hyp
spec 194 8 449
spec 448 0 450
imp 291 83
spec 404 0 449
spec 403 8 453
+ 54 20
s 455
+ 456 0
= 457 455
imp 458 83
all 459
imp 460 83
+ 54 8
spec 161 462 449
+ 148 9
+ 464 0
= 465 455
imp 466 83
all 467
imp 468 83
= 457 464
imp 470 83
all 471
imp 472 83
+ 54 101
s 474
+ 475 0
+ 208 148
= 476 477
imp 478 83
all 479
imp 480 83
+ 477 0
= 482 8
imp 483 83
all 484
imp 485 83
= 476 8
imp 487 83
all 488
imp 489 83
imp 486 490
imp 481 491
+ 54 116
s 493
+ 494 0
= 495 20
imp 496 83
all 497
imp 498 83
= 495 8
imp 500 83
all 501
imp 502 83
imp 97 503
imp 499 504
all 505
+ 9 173
s 462
spec 114 508 449
spec 506 507 509
spec 492 462 510
+ 508 0
= 512 507
spec 471 0 449
+ 456 8
= 515 0
* 54 8
s 54
+ 517 518
+ 55 519
= 0 464
= 464 0
+ 517 54
+ 51 523
* 1 8
+ 525 54
+ 55 526
+ 524 527
+ 523 526
= 529 519
+ 1 54
= 531 54
* 54 20
+ 533 54
+ 416 54
+ 534 535
+ 533 518
= 536 537
+ 51 534
+ 55 535
+ 539 540
+ 55 537
= 541 542
imp 538 543
imp 532 544
* 54 101
+ 546 54
* 1 101
+ 548 54
+ 547 549
= 550 8
+ 51 547
+ 55 549
+ 552 553
+ 55 8
= 554 555
imp 551 556
imp 532 557
all 558
= 531 20
* 54 116
+ 561 54
* 1 116
+ 563 54
+ 562 564
= 565 8
+ 51 562
+ 55 564
+ 567 568
= 569 382
imp 566 570
imp 560 571
all 572
all 573
* 54 297
+ 575 54
+ 576 101
= 577 8
+ 51 576
+ 55 101
+ 579 580
= 581 382
imp 578 582
imp 560 583
all 584
all 585
all 586
+ 51 116
+ 588 580
= 589 382
imp 427 590
imp 560 591
all 592
all 593
all 594
all 595
+ 1 297
= 597 20
+ 588 431
= 599 382
imp 427 600
imp 598 601
all 602
all 603
all 604
all 605
all 606
spec 441 1 449
spec 607 54 608
spec 596 523 609
spec 587 526 610
spec 574 54 611
spec 559 519 612
spec 545 0 613
spec 6 54 449
mp 532 614 615
+ 54 54
= 617 518
+ 54 1
= 619 54
+ 55 54
+ 51 54
+ 621 622
+ 55 518
= 623 624
imp 618 625
imp 620 626
= 617 8
= 623 555
imp 628 629
imp 620 630
all 631
= 619 20
= 623 382
imp 628 634
imp 633 635
all 636
all 637
= 474 8
+ 51 101
+ 621 640
= 641 382
imp 639 642
imp 633 643
all 644
all 645
all 646
+ 55 116
+ 648 640
= 649 382
imp 427 650
imp 633 651
all 652
all 653
all 654
all 655
+ 54 297
= 657 20
+ 648 431
= 659 382
imp 427 660
imp 658 661
all 662
all 663
all 664
all 665
all 666
spec 441 54 449
spec 667 1 668
spec 656 54 669
spec 647 54 670
spec 638 54 671
spec 632 518 672
spec 627 8 673
spec 3 54 449
mp 620 674 675
= 617 0
s 619
= 678 173
refl 678
law 680
subst 679 619 54 675 681
addS 54 1
law 683
subst 677 678 518 682 684
mp 618 676 685
mp 530 616 686
= 173 527
= 9 524
+ 525 534
= 148 690
= 9 0
+ 690 0
= 464 693
imp 692 694
imp 691 695
= 208 8
= 148 0
= 477 11
imp 698 699
imp 697 700
all 701
= 295 8
+ 295 20
= 704 11
imp 340 705
imp 703 706
all 707
all 708
spec 412 9 449
spec 709 173 710
spec 702 524 711
spec 696 527 712
= 455 0
+ 51 526
+ 517 1
+ 51 716
+ 715 717
+ 526 716
= 719 523
+ 1 1
= 721 1
+ 533 1
+ 535 723
= 724 534
+ 51 535
+ 51 723
+ 726 727
= 728 539
imp 725 729
imp 722 730
+ 546 1
+ 549 732
= 733 8
+ 51 549
+ 51 732
+ 735 736
+ 51 8
= 737 738
imp 734 739
imp 722 740
all 741
= 721 20
+ 561 1
+ 564 744
= 745 8
+ 51 564
+ 51 744
+ 747 748
= 749 382
imp 746 750
imp 743 751
all 752
all 753
* 1 297
+ 755 54
+ 756 101
= 757 8
+ 51 756
+ 759 640
= 760 382
imp 758 761
imp 743 762
all 763
all 764
all 765
+ 588 640
= 767 382
imp 427 768
imp 743 769
all 770
all 771
all 772
all 773
spec 607 1 608
spec 774 526 775
spec 766 716 776
spec 754 1 777
spec 742 523 778
spec 731 0 779
spec 3 1 449
mp 722 780 781
+ 55 1
+ 622 783
= 784 621
imp 620 785
imp 532 786
= 619 8
= 784 555
imp 788 789
imp 532 790
all 791
= 784 382
imp 788 793
imp 560 794
all 795
all 796
+ 622 580
= 798 382
imp 639 799
imp 560 800
all 801
all 802
all 803
spec 596 54 609
spec 804 1 805
spec 797 54 806
spec 792 54 807
spec 787 8 808
mp 532 809 615
mp 620 810 675
mp 720 782 811
= 8 717
= 54 715
+ 525 535
= 54 815
+ 815 0
= 455 817
imp 340 818
imp 816 819
= 54 8
= 101 0
= 474 11
imp 822 823
imp 821 824
all 825
= 455 11
imp 340 827
imp 821 828
all 829
all 830
spec 412 54 449
spec 831 8 832
spec 826 715 833
spec 820 717 834
= 54 526
= 54 0
+ 525 0
= 54 838
imp 837 839
spec 421 0 449
spec 420 54 841
spec 840 526 842
= 54 54
= 54 417
imp 837 845
+ 548 0
= 8 847
imp 93 848
all 849
spec 421 8 449
spec 850 54 851
spec 846 54 852
refl 54
law 854
mp 844 853 855
mp 836 843 856
mp 814 835 857
+ 525 723
= 0 859
= 859 0
+ 1 8
spec 6 8 449
+ 1 716
+ 1 723
= 865 5
= 723 0
+ 8 1
add0 8
law 869
= 723 2
spec 56 8 449
refl 716
law 873
subst 871 517 8 872 874
subst 867 868 8 870 875
refl 864
law 877
subst 866 716 8 876 878
+ 0 723
= 859 880
spec 52 0 449
refl 717
law 883
subst 881 51 1 882 884
subst 861 864 862 879 885
subst 861 862 8 863 886
subst 860 717 8 887 884
mp 813 858 888
subst 714 718 524 812 889
spec 414 8 449
subst 698 462 524 890 891
mp 689 713 892
= 462 0
+ 525 1
+ 55 895
+ 715 896
+ 526 895
= 898 526
+ 416 1
+ 535 900
= 901 535
+ 55 900
+ 726 903
= 904 540
imp 902 905
imp 532 906
+ 548 1
+ 549 908
= 909 8
+ 55 908
+ 735 911
= 912 555
imp 910 913
imp 532 914
all 915
+ 563 1
+ 564 917
= 918 8
+ 55 917
+ 747 920
= 921 382
imp 919 922
imp 560 923
all 924
all 925
+ 759 580
= 927 382
imp 758 928
imp 560 929
all 930
all 931
all 932
spec 596 526 609
spec 933 895 934
spec 926 54 935
spec 916 526 936
spec 907 0 937
mp 532 938 615
+ 51 1
+ 622 940
= 941 622
imp 620 942
imp 722 943
= 941 738
imp 788 945
imp 722 946
all 947
= 941 382
imp 788 949
imp 743 950
all 951
all 952
+ 622 640
= 954 382
imp 639 955
imp 743 956
all 957
all 958
all 959
spec 774 54 775
spec 960 1 961
spec 953 1 962
spec 948 54 963
spec 944 8 964
mp 722 965 781
mp 620 966 675
mp 899 939 967
= 0 896
= 462 817
imp 93 970
imp 816 971
spec 831 0 832
spec 830 715 973
spec 972 896 974
mp 814 975 857
+ 517 900
= 0 977
= 977 0
add0 0
law 980
+ 0 895
+ 8 900
= 983 11
= 900 0
add0 1
law 986
= 900 2
spec 52 8 449
refl 895
law 990
subst 988 525 1 989 991
subst 985 721 1 987 992
refl 982
law 994
subst 984 895 1 993 995
+ 0 900
= 977 997
spec 56 0 449
refl 896
law 1000
subst 998 55 0 999 1001
subst 979 982 2 996 1002
subst 979 2 0 981 1003
subst 978 896 0 1004 1001
mp 969 976 1005
subst 894 897 527 968 1006
spec 414 0 449
subst 692 196 527 1007 1008
mp 688 893 1009
subst 522 528 520 687 1010
refl 507
law 1012
subst 521 507 520 1011 1013
+ 51 519
+ 1015 896
+ 519 895
= 1017 519
+ 537 900
= 1019 537
+ 51 537
+ 1021 903
= 1022 542
imp 1020 1023
imp 532 1024
+ 546 518
+ 1026 908
= 1027 8
+ 51 1026
+ 1029 911
= 1030 555
imp 1028 1031
imp 532 1032
all 1033
+ 561 518
+ 1035 917
= 1036 8
+ 51 1035
+ 1038 920
= 1039 382
imp 1037 1040
imp 560 1041
all 1042
all 1043
+ 575 518
+ 1045 101
= 1046 8
+ 51 1045
+ 1048 580
= 1049 382
imp 1047 1050
imp 560 1051
all 1052
all 1053
all 1054
spec 596 519 609
spec 1055 895 1056
spec 1044 54 1057
spec 1034 519 1058
spec 1025 0 1059
mp 532 1060 615
+ 518 1
= 1062 518
+ 624 940
= 1064 624
imp 1063 1065
imp 620 1066
= 1062 8
= 1064 555
imp 1068 1069
imp 620 1070
all 1071
= 1064 382
imp 1068 1073
imp 633 1074
all 1075
all 1076
+ 518 101
= 1078 8
+ 624 640
= 1080 382
imp 1079 1081
imp 633 1082
all 1083
all 1084
all 1085
spec 656 518 669
spec 1086 1 1087
spec 1077 54 1088
spec 1072 518 1089
spec 1067 8 1090
mp 620 1091 675
spec 3 518 449
mp 1063 1092 1093
mp 1018 1061 1094
= 508 1015
+ 525 537
= 456 1097
+ 1097 0
= 515 1099
imp 93 1100
imp 1098 1101
= 475 8
+ 475 20
= 1104 11
imp 340 1105
imp 1103 1106
all 1107
= 494 8
+ 494 20
= 1110 11
imp 340 1111
imp 1109 1112
all 1113
all 1114
spec 412 508 449
spec 1115 0 1116
spec 1108 1015 1117
spec 1102 896 1118
= 456 0
+ 54 462
+ 54 455
= 1122 0
+ 715 524
+ 526 523
= 1125 519
+ 535 534
= 1127 537
+ 726 539
= 1129 1021
imp 1128 1130
imp 722 1131
+ 549 547
= 1133 8
+ 735 552
= 1135 738
imp 1134 1136
imp 722 1137
all 1138
+ 564 562
= 1140 8
+ 747 567
= 1142 382
imp 1141 1143
imp 743 1144
all 1145
all 1146
spec 766 523 776
spec 1147 1 1148
spec 1139 519 1149
spec 1132 0 1150
mp 722 1151 781
+ 622 621
= 1153 624
imp 618 1154
imp 532 1155
= 1153 555
imp 628 1157
imp 532 1158
all 1159
= 1153 382
imp 628 1161
imp 560 1162
all 1163
all 1164
spec 804 54 805
spec 1165 54 1166
spec 1160 518 1167
spec 1156 8 1168
mp 532 1169 615
mp 618 1170 685
mp 1126 1152 1171
= 462 524
= 1122 817
imp 714 1174
imp 816 1175
= 474 0
+ 54 474
= 1178 11
imp 1177 1179
imp 821 1180
all 1181
spec 831 462 832
spec 1182 715 1183
spec 1176 524 1184
mp 814 1185 857
mp 1173 1186 890
subst 1123 1124 1015 1172 1187
spec 414 462 449
subst 1120 1121 1015 1188 1189
mp 1096 1119 1190
mp 969 1191 1005
subst 516 1016 520 1095 1192
subst 516 520 507 1014 1193
mp 513 514 1194
intro 1195
mp 473 511 1196
= 149 54
imp 1198 83
all 1199
imp 1200 83
= 318 54
imp 1202 83
all 1203
imp 1204 83
= 482 462
imp 1206 83
all 1207
imp 1208 83
imp 166 1209
imp 1205 1210
= 296 54
imp 1212 83
all 1213
imp 1214 83
+ 704 0
= 1216 462
imp 1217 83
all 1218
imp 1219 83
imp 97 1220
imp 1215 1221
all 1222
+ 298 0
= 1224 101
imp 1225 83
all 1226
imp 1227 83
+ 298 20
+ 1229 0
= 1230 124
imp 1231 83
all 1232
imp 1233 83
imp 97 1234
imp 1228 1235
all 1236
all 1237
spec 133 9 449
spec 1238 54 1239
spec 1223 173 1240
spec 1211 8 1241
mp 1201 1242 449
mp 291 1243 449
mp 469 1197 1244
mp 461 463 1245
intro 1246
mp 452 454 1247
mp 97 451 1248
= 318 8
imp 1250 83
all 1251
imp 1252 83
imp 1253 83
imp 1254 397
spec 404 8 449
spec 1255 0 1256
s 862
+ 1258 0
= 1259 862
imp 1260 83
all 1261
imp 1262 83
spec 161 5 449
+ 8 148
+ 1265 0
= 1266 862
imp 1267 83
all 1268
imp 1269 83
= 1259 1265
imp 1271 83
all 1272
imp 1273 83
+ 1 20
s 1275
+ 1276 0
+ 20 208
= 1277 1278
imp 1279 83
all 1280
imp 1281 83
+ 1278 0
= 1283 8
imp 1284 83
all 1285
imp 1286 83
= 1277 8
imp 1288 83
all 1289
imp 1290 83
imp 1287 1291
imp 1282 1292
+ 1 101
s 1294
+ 1295 0
= 1296 20
imp 1297 83
all 1298
imp 1299 83
= 1296 8
imp 1301 83
all 1302
imp 1303 83
imp 97 1304
imp 1300 1305
all 1306
+ 0 9
s 5
spec 114 1309 449
spec 1307 1308 1310
spec 1293 5 1311
+ 1309 8
= 1313 1308
spec 1272 8 449
+ 1258 20
= 1316 0
+ 55 523
= 0 1265
= 1265 0
+ 896 524
+ 895 523
= 1322 523
+ 900 534
= 1324 534
+ 903 539
+ 55 534
= 1326 1327
imp 1325 1328
imp 620 1329
+ 908 547
= 1331 8
+ 911 552
= 1333 555
imp 1332 1334
imp 620 1335
all 1336
+ 917 562
= 1338 8
+ 920 567
= 1340 382
imp 1339 1341
imp 633 1342
all 1343
all 1344
+ 755 1
+ 1346 101
= 1347 8
+ 55 1346
+ 1349 640
= 1350 382
imp 1348 1351
imp 633 1352
all 1353
all 1354
all 1355
spec 656 895 669
spec 1356 523 1357
spec 1345 54 1358
spec 1337 523 1359
spec 1330 0 1360
mp 620 1361 675
+ 940 621
= 1363 621
imp 532 1364
imp 532 1365
= 531 8
= 1363 555
imp 1367 1368
imp 532 1369
all 1370
= 1363 382
imp 1367 1372
imp 560 1373
all 1374
all 1375
= 1294 8
+ 940 580
= 1378 382
imp 1377 1379
imp 560 1380
all 1381
all 1382
all 1383
spec 596 1 609
spec 1384 54 1385
spec 1376 54 1386
spec 1371 54 1387
spec 1366 8 1388
mp 532 1389 615
mp 532 1390 615
mp 1323 1362 1391
= 8 977
+ 977 0
= 1265 1394
imp 698 1395
imp 1393 1396
= 208 0
= 1278 11
imp 1398 1399
imp 40 1400
all 1401
spec 412 0 449
spec 411 9 1403
spec 1402 896 1404
spec 1397 524 1405
mp 969 1406 1005
mp 689 1407 892
subst 1320 1321 1318 1392 1408
refl 1308
law 1410
subst 1319 1308 1318 1409 1411
+ 527 717
+ 540 727
= 1414 1327
imp 725 1415
imp 620 1416
+ 553 736
= 1418 555
imp 734 1419
imp 620 1420
all 1421
+ 568 748
= 1423 382
imp 746 1424
imp 633 1425
all 1426
all 1427
+ 55 756
+ 1429 640
= 1430 382
imp 758 1431
imp 633 1432
all 1433
all 1434
all 1435
spec 656 526 669
spec 1436 716 1437
spec 1428 54 1438
spec 1422 523 1439
spec 1417 0 1440
mp 620 1441 675
mp 720 1442 811
= 1309 527
+ 517 535
= 1258 1445
+ 1445 0
= 1316 1447
imp 340 1448
imp 1446 1449
= 1276 8
+ 1276 101
= 1452 11
imp 822 1453
imp 1451 1454
all 1455
= 1295 8
+ 1295 20
= 1458 11
imp 340 1459
imp 1457 1460
all 1461
all 1462
spec 412 1309 449
spec 1463 8 1464
spec 1456 527 1465
spec 1450 717 1466
= 1258 0
+ 54 5
+ 54 862
= 1470 0
= 5 896
= 862 0
= 1470 817
imp 1473 1474
imp 816 1475
= 1275 0
+ 54 1275
= 1478 11
imp 1477 1479
imp 821 1480
all 1481
spec 831 5 832
spec 1482 715 1483
spec 1476 896 1484
mp 814 1485 857
+ 51 895
+ 1487 896
+ 895 895
= 1489 895
+ 900 900
= 1491 900
+ 51 900
+ 1493 903
= 1494 903
imp 1492 1495
imp 532 1496
+ 908 908
= 1498 8
+ 51 908
+ 1500 911
= 1501 555
imp 1499 1502
imp 532 1503
all 1504
+ 917 917
= 1506 8
+ 51 917
+ 1508 920
= 1509 382
imp 1507 1510
imp 560 1511
all 1512
all 1513
+ 51 1346
+ 1515 580
= 1516 382
imp 1348 1517
imp 560 1518
all 1519
all 1520
all 1521
spec 596 895 609
spec 1522 895 1523
spec 1514 54 1524
spec 1505 895 1525
spec 1497 0 1526
mp 532 1527 615
+ 940 940
= 1529 940
imp 722 1530
imp 722 1531
= 721 8
= 1529 738
imp 1533 1534
imp 722 1535
all 1536
= 1529 382
imp 1533 1538
imp 743 1539
all 1540
all 1541
+ 940 640
= 1543 382
imp 1377 1544
imp 743 1545
all 1546
all 1547
all 1548
spec 774 1 775
spec 1549 1 1550
spec 1542 1 1551
spec 1537 1 1552
spec 1532 8 1553
mp 722 1554 781
mp 722 1555 781
mp 1490 1528 1556
= 1 1487
+ 525 900
= 1 1559
+ 1559 0
= 862 1561
imp 93 1562
imp 1560 1563
= 1 8
= 1275 11
imp 340 1566
imp 1565 1567
all 1568
all 1569
spec 412 1 449
spec 1570 0 1571
spec 1569 1487 1572
spec 1564 896 1573
= 1 895
= 1 0
= 1 838
imp 1576 1577
spec 420 1 841
spec 1578 895 1579
= 1 1
= 1 417
imp 1576 1582
spec 850 1 851
spec 1583 1 1584
refl 1
law 1586
mp 1581 1585 1587
mp 1575 1580 1588
mp 1558 1574 1589
mp 969 1590 1005
subst 1473 1488 896 1557 1591
mp 1472 1486 1592
subst 1471 897 527 968 1593
spec 414 5 449
subst 1468 1469 527 1594 1595
mp 1444 1467 1596
mp 813 1597 888
subst 1317 1413 1318 1443 1598
subst 1317 1318 1308 1412 1599
mp 1314 1315 1600
intro 1601
mp 1274 1312 1602
= 28 1
imp 1604 83
all 1605
imp 1606 83
= 1283 862
imp 1608 83
all 1609
imp 1610 83
imp 1253 1611
imp 1607 1612
= 102 1
imp 1614 83
all 1615
imp 1616 83
+ 406 0
= 1618 862
imp 1619 83
all 1620
imp 1621 83
imp 97 1622
imp 1617 1623
all 1624
spec 133 0 449
spec 132 1 1626
spec 1625 9 1627
spec 1613 0 1628
mp 446 1629 449
mp 166 1630 449
mp 1270 1603 1631
mp 1263 1264 1632
intro 1633
mp 402 1257 1634
mp 184 1249 1635
intro 1636
= 54 1
imp 1638 171
= 196 54
imp 1640 83
all 1641
imp 1642 83
= 10 54
imp 1644 83
all 1645
imp 1646 83
= 555 1
imp 1648 83
all 1649
imp 1650 83
imp 1651 83
imp 1647 1652
imp 1653 83
imp 1643 1654
imp 1655 83
imp 1639 1656
imp 1657 83
imp 1658 446
= 382 1
imp 1660 83
all 1661
imp 1662 83
imp 1663 83
imp 291 1664
imp 1665 83
imp 278 1666
imp 1667 83
imp 274 1668
imp 1669 83
imp 1670 446
all 1671
spec 400 1 449
spec 1672 54 1673
spec 1659 0 1674
mp 1658 1675 449
mp 446 1637 1676
intro 1677
intro 1678
gen 1679
gen 1680
intro 1681
v n7
* 1683 8
+ 1684 297
* 423 8
+ 1686 116
+ 1685 1687
= 1688 0
* 424 0
+ 1690 426
+ 1683 423
* 1692 8
+ 297 116
+ 1693 1694
= 1695 0
+ 70 426
+ 137 1694
+ 137 0
= 1698 1699
refl 1697
law 1701
subst 1700 426 8 449 1702
+ 64 1694
= 1695 1704
refl 1691
law 1706
subst 1705 424 20 449 1707
subst 1696 1697 382 1703 1708
* 0 297
* 0 423
+ 101 116
+ 1711 1712
+ 1710 1713
= 0 1695
+ 1710 1711
+ 1716 1712
* 8 423
* 8 1683
+ 1718 1719
+ 1720 0
+ 1719 0
+ 1718 1722
= 1721 1723
* 20 1683
+ 1725 8
+ 1726 0
+ 1725 11
= 1727 1728
all 1729
spec 26 1710 449
spec 1730 1711 1731
spec 1724 1712 1732
+ 1716 426
+ 1720 1694
= 1735 1721
+ 297 0
+ 0 297
= 1737 1738
spec 18 116 449
spec 1739 101 1740
refl 1734
law 1742
subst 1736 426 1712 1741 1743
+ 0 1694
= 1695 1745
= 1693 0
+ 297 423
* 1748 0
+ 423 1683
* 1750 8
= 1751 0
+ 430 428
+ 1686 1684
= 1754 0
+ 1710 428
+ 1718 1684
+ 1718 0
= 1757 1758
* 1683 0
* 0 1683
= 1760 1761
spec 66 423 449
spec 1762 0 1763
refl 1756
law 1765
subst 1759 428 1711 1764 1766
+ 0 1684
= 1754 1768
= 428 1711
spec 66 297 449
spec 1770 0 1771
refl 1753
law 1773
subst 1769 430 1710 1772 1774
subst 1755 1756 1716 1767 1775
* 1750 0
+ 428 1760
= 1777 1778
+ 1683 8
* 1780 0
+ 1760 59
= 1781 1782
all 1783
spec 80 297 449
spec 1784 423 1785
spec 1779 0 1786
subst 1752 1753 1716 1776 1787
= 1693 64
+ 1683 0
+ 0 1683
= 1790 1791
spec 18 423 449
spec 1792 297 1793
refl 1690
law 1795
subst 1789 424 1748 1794 1796
subst 1747 1749 1716 1788 1797
subst 1746 1690 1716 1798 1707
subst 1696 1734 1717 1744 1799
subst 1696 1717 1714 1733 1800
subst 1715 1691 1714 1801 1707
+ 1711 116
+ 1710 101
+ 1803 1804
+ 1719 297
+ 1718 116
+ 1806 1807
= 1808 0
+ 1710 1712
+ 1711 1810
+ 1719 1758
= 1812 1723
v n8
* 20 1814
+ 1815 11
+ 1815 0
+ 8 1817
= 1816 1818
all 1819
spec 37 1711 449
spec 1820 1710 1821
spec 1813 1712 1822
+ 116 1804
+ 1711 1824
+ 297 1807
+ 1719 1826
= 1827 1722
= 1826 0
+ 1710 426
+ 1718 1694
= 1831 1758
refl 1830
law 1833
subst 1832 426 1712 1741 1834
+ 297 1758
+ 1718 1737
= 1836 1837
+ 423 11
+ 423 0
+ 8 1840
= 1839 1841
all 1842
spec 37 116 449
spec 1843 1710 1844
spec 1838 101 1845
subst 1829 1830 1810 1835 1846
refl 1825
law 1848
subst 1828 1824 1810 1847 1849
+ 1806 0
+ 1719 1737
= 1851 1852
+ 1815 8
+ 1854 0
= 1855 1816
all 1856
spec 26 1711 449
spec 1857 116 1858
spec 1853 1804 1859
subst 1809 1825 1811 1850 1860
subst 1809 1811 1714 1823 1861
+ 1803 431
+ 1806 1687
= 1864 1851
+ 0 116
= 1687 1866
refl 431
law 1868
subst 1867 430 1710 1772 1869
refl 1863
law 1871
subst 1865 431 1804 1870 1872
+ 0 1687
= 1688 1874
= 1685 1738
refl 429
law 1877
subst 1876 428 1711 1764 1878
refl 432
law 1880
subst 1875 429 1803 1879 1881
subst 1689 1863 1805 1873 1882
subst 1689 1805 1714 1862 1883
subst 1689 1714 1691 1802 1884
subst 1689 1691 382 1709 1885
intro 1886
intro 1887
gen 1888
gen 1889
gen 1890
gen 1891
gen 1892
gen 1893
gen 1894
mp 442 1682 1895
intro 1896
+ 548 8
= 0 1898
= 1898 0
spec 6 0 449
= 1898 16
spec 52 20 449
refl 417
law 1904
subst 1902 416 1 1903 1905
subst 1900 5 0 1901 1906
subst 1899 417 0 1907 1905
subst 340 0 417 1908 449
intro 1909
gen 1910
gen 1911
gen 1912
mp 422 1897 1913
intro 1914
+ 0 54
spec 18 0 449
spec 17 54 1917
+ 8 54
= 0 1919
= 1919 0
s 2
s 868
= 1923 173
refl 1922
law 1925
subst 1924 2 0 981 1926
addS 0 1
law 1928
subst 1921 1922 173 1927 1929
refl 1916
law 1931
subst 1920 1916 173 1930 1932
subst 692 1916 196 1918 1933
gen 1934
mp 415 1915 1935
intro 1936
= 426 0
+ 8 20
+ 20 101
= 1940 28
refl 1939
law 1942
subst 1941 20 0 449 1943
+ 0 101
= 426 1945
refl 406
law 1947
subst 1946 101 8 449 1948
subst 1938 1939 11 1944 1949
intro 1950
intro 1951
gen 1952
gen 1953
gen 1954
gen 1955
mp 413 1937 1956
intro 1957
imp 184 83
spec 293 0 449
spec 292 8 1960
mp 1959 1961 449
mp 166 449 1962
intro 1963
dne 1964
intro 1965
gen 1966
gen 1967
mp 405 1958 1968
intro 1969
imp 245 171
= 1699 116
imp 1972 83
imp 255 1973
imp 1974 83
imp 1975 83
all 1976
imp 1977 83
imp 251 1978
imp 1979 83
imp 1971 1980
imp 1981 83
imp 1982 83
all 1983
= 231 297
imp 1985 83
imp 230 1986
imp 1987 83
imp 1988 83
all 1989
imp 1990 83
imp 278 1991
imp 1992 83
imp 274 1993
imp 1994 83
imp 1995 83
all 1996
imp 1997 83
spec 286 20 449
spec 1998 8 1999
= 28 116
imp 2001 83
all 2002
imp 2003 83
+ 8 70
= 2005 101
spec 2002 70 449
+ 20 137
= 2008 0
= 8 101
imp 245 2010
= 149 101
imp 2012 83
all 2013
imp 2014 83
+ 354 20
= 2016 116
imp 2017 83
all 2018
imp 2019 83
imp 2020 83
imp 2015 2021
imp 2022 83
imp 251 2023
imp 2024 83
imp 2011 2025
imp 2026 83
= 101 1
imp 2028 246
= 196 116
imp 2030 83
all 2031
imp 2032 83
= 136 297
imp 2034 83
imp 332 2035
imp 2036 83
imp 2037 83
all 2038
imp 2039 83
imp 2033 2040
imp 2041 83
imp 2029 2042
imp 2043 83
= 0 116
imp 2028 2045
* 116 0
+ 2047 8
= 2048 297
imp 2049 83
all 2050
imp 2051 83
imp 2052 83
imp 255 2053
imp 2054 83
imp 2033 2055
imp 2056 83
imp 2046 2057
imp 2058 83
imp 2059 1972
imp 2044 2060
= 116 1
imp 2062 246
= 196 297
imp 2064 83
all 2065
imp 2066 83
= 10 423
imp 2068 83
all 2069
imp 2070 83
* 297 20
+ 2072 0
= 2073 423
imp 2074 83
imp 2071 2075
imp 2076 83
imp 2077 83
all 2078
imp 2079 83
imp 2067 2080
imp 2081 83
imp 2063 2082
imp 2083 83
= 0 297
imp 2062 2085
+ 430 8
= 2087 423
imp 2088 83
all 2089
imp 2090 83
imp 2091 83
imp 332 2092
imp 2093 83
imp 2067 2094
imp 2095 83
imp 2086 2096
imp 2097 83
imp 2098 335
imp 2084 2099
all 2100
= 257 1683
imp 2102 83
imp 255 2103
imp 2104 83
imp 2105 83
all 2106
imp 2107 83
imp 251 2108
imp 2109 83
imp 247 2110
imp 2111 83
= 0 423
imp 245 2113
= 355 1683
imp 2115 83
all 2116
imp 2117 83
imp 2118 83
imp 230 2119
imp 2120 83
imp 251 2121
imp 2122 83
imp 2114 2123
imp 2124 83
= 231 423
imp 2125 2126
imp 2112 2127
all 2128
all 2129
spec 378 101 449
spec 2130 20 2131
spec 2101 0 2132
spec 2061 8 2133
mp 1982 2134 449
mp 2027 2135 449
* 0 20
+ 2137 8
+ 137 20
= 0 2139
= 2139 45
* 0 101
= 354 2142
spec 66 20 449
spec 2143 0 2144
refl 382
law 2146
subst 2141 70 2137 2145 2147
subst 2140 382 2138 2148 2147
+ 8 2137
= 28 45
spec 18 8 449
spec 2151 2137 2152
= 2008 28
refl 2005
law 2155
subst 2154 70 2137 2145 2156
subst 2009 2150 2138 2153 2157
subst 2009 2138 382 2149 2158
subst 2009 382 101 2136 2159
mp 2006 2007 2160
intro 2161
mp 2004 449 2162
intro 2163
gen 2164
mp 1984 2000 2165
intro 2166
dne 2167
intro 2168
gen 2169
gen 2170
gen 2171
mp 401 1970 2172
intro 2173
imp 245 83
imp 2028 245
+ 323 0
= 2177 297
imp 2178 83
imp 332 2179
imp 2180 83
imp 2181 83
all 2182
imp 2183 83
imp 2033 2184
imp 2185 83
imp 2176 2186
imp 2187 83
imp 2059 261
imp 2188 2189
imp 2033 2190
imp 2098 338
imp 2084 2192
imp 2067 2193
all 2194
imp 2126 83
imp 230 2196
imp 2197 83
imp 2125 2198
imp 2112 2199
imp 251 2200
all 2201
all 2202
spec 372 101 449
spec 2203 20 2204
spec 2195 8 2205
spec 2191 0 2206
= 1 20
imp 2208 83
= 5 101
imp 2210 83
all 2211
imp 2212 83
imp 1576 83
imp 2214 200
imp 91 2215
spec 190 1 449
spec 2216 20 2217
spec 91 20 449
mp 2213 2218 2219
subst 171 1 20 449 1587
mp 245 449 2221
intro 2222
mp 2209 2220 2223
mp 251 2207 2224
mp 268 2225 449
mp 366 2226 449
mp 232 449 449
intro 2228
intro 2229
mp 234 2227 2230
intro 2231
dne 2232
mp 232 449 2233
intro 2234
+ 256 8
= 2236 0
mp 353 449 449
intro 2238
intro 2239
mp 365 449 2240
intro 2241
dne 2242
mp 245 2243 449
= 2236 16
= 256 0
= 256 2137
refl 69
law 2248
subst 2247 20 1 449 2249
subst 2246 525 1 989 2250
refl 231
law 2252
subst 2245 69 1 2251 2253
subst 2237 5 0 1901 2254
subst 2237 0 101 2244 2255
mp 232 449 2256
intro 2257
mp 2175 2235 2258
intro 2259
dne 2260
intro 2261
intro 2262
gen 2263
gen 2264
gen 2265
gen 2266
mp 379 2174 2267
intro 2268
mp 265 449 449
intro 2270
intro 2271
mp 267 449 2272
intro 2273
dne 2274
mp 251 2275 449
= 149 116
imp 2277 83
all 2278
imp 2279 83
= 2236 116
imp 2281 83
imp 2280 2282
imp 2283 83
+ 2047 20
= 2285 297
imp 2286 83
all 2287
imp 2288 83
imp 2289 83
imp 2280 2290
imp 2291 83
imp 322 2287
imp 2293 83
* 297 116
+ 2295 0
= 2296 423
imp 2297 83
imp 2071 2298
imp 2299 83
= 8 20
imp 2301 83
imp 822 2302
= 149 297
imp 2304 83
all 2305
imp 2306 83
+ 323 8
= 2308 297
imp 2309 83
imp 2307 2310
imp 2311 83
= 318 423
imp 2313 83
all 2314
imp 2315 83
+ 2295 20
= 2317 423
imp 2318 83
imp 2316 2319
imp 2320 83
* 297 8
+ 2322 0
= 2323 423
imp 2324 83
imp 2071 2325
imp 2326 83
= 116 8
imp 2328 341
imp 2329 83
imp 2327 2330
imp 2321 2331
= 296 1683
imp 2333 83
all 2334
imp 2335 83
* 423 297
+ 2337 101
= 2338 1683
imp 2339 83
imp 2336 2340
imp 2341 83
= 10 1683
imp 2343 83
all 2344
imp 2345 83
+ 1686 0
= 2347 1683
imp 2348 83
imp 2346 2349
imp 2350 83
= 297 8
imp 822 83
imp 2352 2353
imp 2354 83
imp 2351 2355
imp 2342 2356
all 2357
= 318 1814
imp 2359 83
all 2360
imp 2361 83
* 1683 423
+ 2363 20
= 2364 1814
imp 2365 83
imp 2362 2366
imp 2367 83
= 10 1814
imp 2369 83
all 2370
imp 2371 83
+ 1684 0
= 2373 1814
imp 2374 83
imp 2372 2375
imp 2376 83
= 423 8
imp 2378 341
imp 2379 83
imp 2377 2380
imp 2368 2381
all 2382
all 2383
v n9
= 318 2385
imp 2386 83
all 2387
imp 2388 83
* 1814 101
+ 2390 20
= 2391 2385
imp 2392 83
imp 2389 2393
imp 2394 83
= 10 2385
imp 2396 83
all 2397
imp 2398 83
* 1814 8
+ 2400 0
= 2401 2385
imp 2402 83
imp 2399 2403
imp 2404 83
imp 2405 343
imp 2395 2406
all 2407
all 2408
all 2409
v n10
= 324 2411
imp 2412 83
imp 322 2413
imp 2414 83
= 334 2411
imp 2416 83
imp 332 2417
imp 2418 83
imp 2419 343
imp 2415 2420
all 2421
all 2422
all 2423
all 2424
spec 350 297 449
spec 2425 116 2426
spec 2410 101 2427
spec 2384 8 2428
spec 2358 0 2429
spec 2332 20 2430
mp 2312 2431 449
mp 2294 2432 449
mp 2301 449 449
intro 2434
intro 2435
mp 2303 2433 2436
intro 2437
dne 2438
subst 2300 8 20 2439 449
intro 2440
mp 322 449 449
mp 2286 2442 449
intro 2443
mp 2294 2441 2444
mp 328 449 2445
intro 2446
gen 2447
mp 2288 449 2448
intro 2449
dne 2450
intro 2451
mp 2289 449 449
intro 2453
intro 2454
mp 2291 449 2455
intro 2456
dne 2457
mp 2289 2452 2458
intro 2459
mp 2280 449 449
intro 2461
intro 2462
mp 2291 449 2463
intro 2464
dne 2465
mp 2280 2460 2466
intro 2467
= 8 116
imp 2028 2469
imp 2033 2292
imp 2471 83
imp 2470 2472
mp 2471 449 449
intro 2474
intro 2475
mp 2473 449 2476
intro 2477
dne 2478
mp 2033 2479 449
mp 2292 2468 2480
intro 2481
mp 258 449 449
intro 2483
intro 2484
mp 260 449 2485
intro 2486
dne 2487
mp 258 2482 2488
intro 2489
mp 255 449 449
intro 2491
intro 2492
mp 260 449 2493
intro 2494
dne 2495
mp 255 2490 2496
intro 2497
mp 261 2498 449
mp 2284 449 2499
intro 2500
gen 2501
mp 263 2276 2502
intro 2503
dne 2504
intro 2505
intro 2506
intro 2507
gen 2508
gen 2509
gen 2510
gen 2511
mp 373 2269 2512
intro 2513
= 297 173
imp 2515 83
all 2516
spec 201 116 449
= 196 208
imp 2519 83
all 2520
imp 2521 83
= 196 295
imp 2523 83
all 2524
imp 2525 83
= 296 8
imp 2527 83
all 2528
imp 2529 83
imp 2530 200
imp 2526 2531
imp 97 200
imp 278 2533
all 2534
spec 114 54 449
spec 2535 148 2536
spec 2532 116 2537
imp 91 206
spec 155 1 449
spec 2539 20 2540
mp 2213 2541 2219
mp 2522 2538 2542
intro 2442
intro 2544
mp 327 449 2545
intro 2546
dne 2547
mp 322 2543 2548
mp 2067 2518 2549
= 116 20
imp 339 83
imp 2551 2552
imp 2553 83
= 296 9
imp 2555 83
all 2556
imp 2557 83
* 173 116
+ 2559 101
= 2560 423
imp 2561 83
imp 2558 2562
imp 2563 83
* 173 20
+ 2565 8
= 2566 423
imp 2567 83
imp 153 2568
imp 2569 83
= 102 297
imp 2571 83
all 2572
imp 2573 83
= 1737 101
imp 2575 83
all 2576
imp 2577 83
= 1840 8
imp 2579 83
all 2580
imp 2581 83
= 11 423
imp 2583 83
all 2584
imp 2585 83
= 297 0
imp 2586 2587
imp 2582 2588
spec 194 116 449
spec 2589 20 2590
= 318 148
imp 2592 83
all 2593
imp 2594 83
* 9 101
+ 2596 20
= 2597 1683
+ 58 116
= 2599 1683
= 11 116
imp 2601 83
all 2602
imp 2603 83
imp 2600 2604
imp 2598 2605
imp 2595 2606
= 296 208
imp 2608 83
all 2609
imp 2610 83
* 148 8
+ 2612 101
= 2613 1814
* 148 0
+ 2615 297
= 2616 1814
imp 2617 184
imp 2614 2618
imp 2611 2619
all 2620
= 1224 295
imp 2622 83
all 2623
imp 2624 83
* 208 8
+ 2626 116
= 2627 2385
+ 213 20
= 2629 2385
imp 2630 184
imp 2628 2631
imp 2625 2632
all 2633
all 2634
= 304 2411
= 307 2411
imp 2637 184
imp 2636 2638
imp 302 2639
all 2640
all 2641
all 2642
v n11
= 304 2644
= 307 2644
imp 2646 184
imp 2645 2647
imp 302 2648
all 2649
all 2650
all 2651
all 2652
spec 316 423 449
spec 2653 0 2654
spec 2643 8 2655
spec 2635 101 2656
spec 2621 20 2657
spec 2607 116 2658
mp 153 2659 449
mp 2567 2660 449
mp 2561 2661 449
mp 2578 2591 2662
= 1224 148
imp 2664 83
all 2665
imp 2666 83
* 9 297
+ 2668 116
= 2669 1683
+ 58 20
= 2671 1683
imp 2672 2586
imp 2670 2673
imp 2667 2674
s 423
+ 2676 0
= 2677 208
imp 2678 83
all 2679
imp 2680 83
+ 2612 297
= 2682 1814
+ 2615 101
= 2684 1814
imp 2685 184
imp 2683 2686
imp 2681 2687
all 2688
s 1683
+ 2690 0
= 2691 295
imp 2692 83
all 2693
imp 2694 83
+ 2626 423
= 2696 2385
imp 2697 2631
imp 2695 2698
all 2699
all 2700
spec 2643 101 2655
spec 2701 8 2702
spec 2689 116 2703
spec 2675 20 2704
mp 2558 2705 449
mp 2561 2706 449
mp 2567 2707 449
mp 2574 2663 2708
mp 2551 449 2709
+ 2559 8
= 2560 2711
= 1866 45
imp 2713 2551
= 1738 16
imp 2715 2352
all 2716
spec 49 101 449
spec 2717 8 2718
spec 2714 2559 2719
= 2669 0
= 1683 0
= 2597 2671
refl 116
law 2724
subst 2085 116 20 2709 2725
refl 2566
law 2727
subst 2723 20 116 2726 2728
= 0 2597
subst 2730 2566 423 449 2728
subst 2722 2566 2711 2729 2731
subst 2721 423 2711 2732 449
mp 2712 2720 2733
mp 339 2710 2734
intro 2735
intro 2736
mp 2567 449 449
intro 2738
intro 2739
mp 2569 449 2740
intro 2741
dne 2742
mp 2567 2737 2743
intro 2744
mp 153 449 449
intro 2746
intro 2747
mp 2569 449 2748
intro 2749
dne 2750
mp 153 2745 2751
intro 2752
+ 2142 20
= 2754 1683
imp 2755 83
imp 1253 2756
imp 2757 83
subst 2758 297 173 449 449
mp 2570 2753 2759
intro 2760
mp 2561 449 449
intro 2762
intro 2763
mp 2563 449 2764
intro 2765
dne 2766
mp 2561 2761 2767
intro 2768
mp 2558 449 449
intro 2770
intro 2771
mp 2563 449 2772
intro 2773
dne 2774
mp 2558 2769 2775
intro 2776
= 1224 8
imp 2778 83
all 2779
imp 2780 83
+ 1710 116
= 2782 1683
imp 2783 83
imp 2781 2784
imp 2785 83
subst 2786 297 173 449 449
mp 2564 2777 2787
mp 2554 449 2788
intro 2789
gen 2790
mp 2517 2550 2791
intro 2792
dne 2793
intro 2794
intro 2795
gen 2796
gen 2797
gen 2798
gen 2799
gen 2800
gen 2801
mp 351 2514 2802
intro 2803
* 298 20
+ 2805 116
s 2806
+ 2807 0
= 2808 2806
imp 2809 83
all 2810
imp 2811 83
spec 161 304 449
* 298 8
+ 2814 101
+ 2815 0
= 2816 2806
imp 2817 83
all 2818
imp 2819 83
= 2808 2815
imp 2821 83
all 2822
imp 2823 83
* 2676 101
+ 2825 297
s 2826
+ 2827 0
* 2676 20
+ 2829 116
= 2828 2830
imp 2831 83
all 2832
imp 2833 83
+ 2830 0
= 2835 8
imp 2836 83
all 2837
imp 2838 83
= 2828 8
imp 2840 83
all 2841
imp 2842 83
imp 2839 2843
imp 2834 2844
* 2690 116
+ 2846 423
s 2847
+ 2848 0
= 2849 20
imp 2850 83
all 2851
imp 2852 83
= 2849 8
imp 2854 83
all 2855
imp 2856 83
imp 97 2857
imp 2853 2858
all 2859
s 304
spec 114 2861 449
spec 2860 307 2862
spec 2845 304 2863
+ 2805 298
+ 2865 0
= 2866 2815
imp 2867 83
all 2868
imp 2869 83
= 2808 2865
imp 2871 83
all 2872
imp 2873 83
+ 2825 2676
= 2828 2875
imp 2876 83
all 2877
imp 2878 83
+ 2875 0
= 2880 8
imp 2881 83
all 2882
imp 2883 83
imp 2884 2843
imp 2879 2885
+ 303 295
spec 2860 2887 2862
spec 2886 307 2888
+ 2805 295
+ 2890 0
= 2891 2865
imp 2892 83
all 2893
imp 2894 83
= 2808 2890
imp 2896 83
all 2897
imp 2898 83
+ 2825 298
= 2828 2900
imp 2901 83
all 2902
imp 2903 83
+ 2900 0
= 2905 8
imp 2906 83
all 2907
imp 2908 83
imp 2909 2843
imp 2904 2910
+ 303 208
spec 2860 2912 2862
spec 2911 2887 2913
= 2861 2912
= 2807 0
imp 2916 2843
spec 99 2861 449
spec 2917 2912 2918
= 0 2890
addS 303 101
law 2921
refl 2912
law 2923
subst 2920 2912 2861 2922 2924
mp 2915 2919 2925
mp 2899 2914 2926
+ 2805 0
= 2928 2805
imp 2929 83
all 2930
imp 2931 83
+ 2825 0
= 2933 2825
imp 2934 83
all 2935
imp 2936 83
+ 2825 8
= 2905 2938
imp 2939 83
all 2940
imp 2941 83
imp 2781 2942
imp 2937 2943
+ 2846 0
= 2945 2846
imp 2946 83
all 2947
imp 2948 83
+ 2846 20
+ 2950 0
+ 2846 8
= 2951 2952
imp 2953 83
all 2954
imp 2955 83
imp 97 2956
imp 2949 2957
all 2958
s 1814
* 2960 297
+ 2961 0
= 2962 101
imp 2963 83
all 2964
imp 2965 83
+ 2961 20
+ 2967 0
= 2968 124
imp 2969 83
all 2970
imp 2971 83
imp 97 2972
imp 2966 2973
all 2974
all 2975
spec 133 303 449
spec 2976 303 2977
spec 2959 208 2978
spec 2944 295 2979
spec 86 303 449
mp 2932 2980 2981
mp 302 2982 449
mp 2895 2927 2983
mp 2874 2889 2984
+ 2814 0
= 2986 2815
imp 2987 83
all 2988
imp 2989 83
= 2866 2814
imp 2991 83
all 2992
imp 2993 83
= 2880 2829
imp 2995 83
all 2996
imp 2997 83
+ 2829 0
= 2999 8
imp 3000 83
all 3001
imp 3002 83
imp 3003 2884
imp 2998 3004
+ 2846 2690
+ 3006 0
= 3007 20
imp 3008 83
all 3009
imp 3010 83
= 3007 8
imp 3012 83
all 3013
imp 3014 83
imp 97 3015
imp 3011 3016
all 3017
spec 114 2887 449
spec 3018 306 3019
spec 3005 307 3020
* 298 148
+ 3022 0
= 3023 2814
imp 3024 83
all 3025
imp 3026 83
= 2866 3022
imp 3028 83
all 3029
imp 3030 83
* 2676 208
= 2880 3032
imp 3033 83
all 3034
imp 3035 83
+ 3032 0
= 3037 8
imp 3038 83
all 3039
imp 3040 83
imp 3041 2884
imp 3036 3042
* 295 9
spec 3018 3044 3019
spec 3043 306 3045
= 2887 3044
= 2865 0
imp 3048 2884
spec 99 2887 449
spec 3049 3044 3050
= 0 3022
mulS 295 8
law 3053
refl 3044
law 3055
subst 3052 3044 2887 3054 3056
mp 3047 3051 3057
mp 3031 3046 3058
= 1224 298
imp 3060 83
all 3061
imp 3062 83
= 2677 2676
imp 3064 83
all 3065
imp 3066 83
* 2676 8
= 3037 3068
imp 3069 83
all 3070
imp 3071 83
imp 1253 3072
imp 3067 3073
= 2691 2690
imp 3075 83
all 3076
imp 3077 83
* 2690 20
+ 3079 0
* 2690 8
= 3080 3081
imp 3082 83
all 3083
imp 3084 83
imp 97 3085
imp 3078 3086
all 3087
+ 2960 0
= 3089 101
imp 3090 83
all 3091
imp 3092 83
* 2960 20
+ 3094 0
= 3095 137
imp 3096 83
all 3097
imp 3098 83
imp 97 3099
imp 3093 3100
all 3101
all 3102
spec 146 295 449
spec 3103 295 3104
spec 3088 9 3105
spec 3074 0 3106
spec 86 295 449
mp 3063 3107 3108
mp 166 3109 449
mp 3027 3059 3110
mp 2994 3021 3111
= 307 307
spec 2988 20 449
refl 307
law 3115
mp 3113 3114 3116
intro 3117
mp 2990 3112 3118
mp 2870 2985 3119
mp 2824 2864 3120
= 307 304
= 2815 0
imp 3123 2839
spec 99 307 449
spec 3124 304 3125
= 0 2806
refl 304
law 3128
subst 3127 304 297 449 3129
subst 3123 297 304 3130 449
mp 3122 3126 3131
mp 2820 3121 3132
mp 2812 2813 3133
intro 3134
mp 166 3135 1962
intro 3136
dne 3137
intro 3138
intro 3139
intro 3140
gen 3141
gen 3142
gen 3143
gen 3144
gen 3145
gen 3146
mp 317 2804 3147
intro 3148
= 0 8
imp 3150 83
spec 190 0 449
spec 189 8 3152
imp 110 83
imp 3154 397
spec 186 8 449
spec 3155 0 3156
mp 180 3157 449
mp 184 3153 3158
imp 340 110
spec 99 8 449
spec 3160 0 3161
refl 0
law 3163
subst 3150 0 8 449 3164
mp 93 3162 3165
mp 97 449 3166
intro 3167
mp 3151 3159 3168
intro 3169
gen 3170
gen 3171
mp 294 3149 3172
intro 3173
= 231 116
imp 3175 83
imp 230 3176
imp 3177 83
imp 3178 83
all 3179
imp 3180 83
imp 3181 83
all 3182
imp 3183 83
imp 200 3184
spec 243 8 449
spec 3185 0 3186
spec 2216 0 2217
spec 91 0 449
mp 91 3188 3189
subst 171 1 0 449 1587
mp 171 449 3191
intro 3192
mp 2214 3190 3193
mp 200 3187 3194
imp 1984 83
imp 2028 171
imp 338 83
all 3198
imp 3199 83
imp 2033 3200
imp 3201 83
imp 3197 3202
imp 3203 83
imp 3204 83
all 3205
imp 3206 83
spec 3205 8 449
imp 261 2188
imp 338 2084
all 3210
imp 2198 2112
all 3212
all 3213
spec 272 101 449
spec 3214 20 3215
spec 3211 8 3216
spec 3209 0 3217
mp 235 3218 449
mp 268 3208 3219
intro 3220
mp 3207 449 3221
intro 3222
gen 3223
mp 237 449 3224
intro 3225
dne 3226
mp 3196 449 3227
intro 3228
gen 3229
mp 240 3195 3230
intro 3231
dne 3232
mp 285 449 3233
intro 3234
imp 171 1581
* 8 1
+ 3237 0
= 3238 20
imp 3239 83
imp 291 3240
imp 3241 83
imp 3242 83
all 3243
imp 3244 83
imp 200 3245
imp 3246 83
imp 3236 3247
imp 3248 83
spec 283 1 449
intro 1587
mp 3236 449 3251
imp 200 2214
spec 169 1 449
spec 3253 0 3254
mp 200 3255 449
subst 3150 0 1 449 3164
mp 1576 3256 3257
intro 3258
dne 3259
intro 3260
mp 3246 3252 3261
intro 3262
mp 3249 3250 3263
intro 3264
mp 285 449 3265
intro 3266
mp 172 3235 3267
intro 3268
dne 3269
gen 3270
gen 3271
mp 287 3174 3272
intro 3273
spec 3253 20 3254
= 196 148
imp 3276 83
all 3277
imp 3278 83
imp 166 200
imp 3279 3280
spec 2535 173 2536
spec 3281 20 3282
spec 2539 0 2540
mp 91 3284 3189
mp 206 3283 3285
mp 230 449 449
intro 3287
intro 3288
mp 234 449 3289
intro 3290
dne 3291
mp 230 3286 3292
mp 251 3275 3293
refl 20
law 3295
subst 352 20 1 449 3296
mp 2208 3294 3297
intro 3298
dne 3299
intro 3300
mp 247 449 3301
spec 262 0 449
mp 235 3303 449
intro 3304
intro 3305
mp 265 3302 3306
intro 3307
intro 3308
gen 3309
gen 3310
gen 3311
gen 3312
mp 273 3274 3313
intro 3314
spec 201 0 449
mp 200 3316 449
imp 1978 83
all 3318
imp 3319 83
imp 1991 83
all 3321
imp 3322 83
refl 8
law 3324
subst 380 8 173 449 3325
= 10 148
imp 3327 83
all 3328
imp 3329 83
+ 2615 8
= 3331 116
imp 3332 83
all 3333
imp 3334 83
imp 3335 83
imp 3330 3336
imp 3337 83
imp 3338 83
all 3339
spec 225 0 449
spec 224 20 3341
= 10 295
imp 3343 83
all 3344
imp 3345 83
+ 2626 0
= 3347 297
imp 3348 83
imp 3346 3349
imp 3350 83
imp 3351 83
all 3352
imp 3353 83
imp 3354 83
all 3355
imp 3356 83
= 10 298
imp 3358 83
all 3359
imp 3360 83
+ 303 0
= 3362 423
imp 3363 83
imp 3361 3364
imp 3365 83
imp 3366 83
all 3367
imp 3368 83
imp 3369 83
all 3370
imp 3371 83
spec 3370 0 449
= 149 208
imp 3374 83
all 3375
imp 3376 83
imp 3377 3333
imp 3378 83
spec 3352 8 449
mp 3377 449 449
mp 3332 3381 449
intro 3382
mp 3379 3380 3383
intro 3384
mp 3354 3373 3385
intro 3386
mp 3372 449 3387
intro 3388
gen 3389
mp 3334 449 3390
intro 3391
dne 3392
intro 3393
mp 3335 449 449
intro 3395
intro 3396
mp 3337 449 3397
intro 3398
dne 3399
mp 3335 3394 3400
intro 3401
mp 3330 449 449
intro 3403
intro 3404
mp 3337 449 3405
intro 3406
dne 3407
mp 3330 3402 3408
intro 3409
mp 3338 3410 449
mp 3357 449 3411
intro 3412
gen 3413
mp 3340 3342 3414
intro 3415
dne 3416
subst 3323 173 8 3326 3417
mp 3320 449 3418
intro 3419
gen 3420
mp 176 3317 3421
intro 3422
dne 3423
intro 3424
gen 3425
gen 3426
mp 244 3315 3427
intro 3428
= 214 148
imp 3430 83
all 3431
imp 3432 83
imp 3433 83
imp 212 3434
imp 3435 83
imp 3436 83
all 3437
imp 3438 83
imp 224 3439
all 3440
= 3331 1
imp 3442 83
all 3443
imp 3444 83
imp 3445 83
imp 3330 3446
imp 3447 83
imp 3448 83
all 3449
imp 3450 83
ind 224
+ 58 1
= 3453 1
imp 3454 83
all 3455
imp 3456 83
imp 3457 83
imp 206 3458
imp 3459 83
spec 3449 1 449
spec 206 0 449
mp 206 449 3462
* 173 1
+ 3464 1
= 3465 1
spec 3455 1 449
* 9 1
+ 3468 1
= 3469 0
mul0 173
law 3471
add0 3464
law 3473
subst 3470 3464 1 3472 3474
mp 3466 3467 3475
intro 3476
mp 3457 3463 3477
intro 3478
mp 3460 3461 3479
intro 3480
mp 3451 3452 3481
+ 306 8
= 3483 208
imp 3484 83
all 3485
imp 3486 83
imp 3487 83
imp 3346 3488
imp 3489 83
imp 3490 83
all 3491
imp 3492 83
mp 218 449 449
intro 3494
intro 3495
mp 220 449 3496
intro 3497
dne 3498
* 298 0
+ 3500 8
= 3501 295
imp 3502 83
all 3503
imp 3504 83
imp 3505 83
imp 3361 3506
imp 3507 83
imp 3508 83
all 3509
imp 3510 83
= 9 208
imp 3512 83
s 148
+ 3514 0
= 3515 295
imp 3516 83
all 3517
imp 3518 83
+ 306 148
= 3520 208
imp 3521 83
all 3522
imp 3523 83
imp 3524 83
imp 3519 3525
imp 3526 83
spec 3509 9 449
= 149 295
imp 3529 83
all 3530
imp 3531 83
imp 698 83
s 208
+ 3534 0
= 3535 8
imp 3536 83
all 3537
imp 3538 83
imp 3533 3539
imp 1253 3540
spec 190 9 449
spec 3541 208 3542
mp 3532 3543 449
mp 3513 3544 449
mp 3519 449 3545
+ 213 9
= 3547 148
spec 3522 0 449
+ 303 148
= 3550 0
s 214
+ 303 20
s 3553
= 3554 173
refl 3552
law 3556
subst 3555 214 20 449 3557
addS 213 8
law 3559
subst 3551 3552 148 3558 3560
mp 3548 3549 3561
intro 3562
mp 3524 3546 3563
intro 3564
mp 3527 3528 3565
intro 3566
mp 3511 449 3567
intro 3568
+ 306 1
= 3570 208
imp 3571 83
all 3572
imp 3573 83
imp 3574 83
imp 2526 3575
imp 3576 83
spec 3509 1 449
spec 206 101 449
mp 2526 449 3579
* 208 173
+ 3581 1
= 3582 148
spec 3572 173 449
+ 3044 1
= 3585 0
+ 213 208
= 2887 0
+ 64 0
+ 64 148
= 3589 3590
= 0 295
= 0 148
refl 9
law 3594
subst 3593 9 208 449 3595
refl 208
law 3597
subst 3592 208 9 3596 3598
+ 58 9
refl 3600
law 3601
subst 3591 9 208 3599 3602
subst 3588 3547 148 3561 3603
mulS 208 0
law 3605
add0 3581
law 3607
subst 3586 3581 3587 3606 3608
subst 3586 3587 148 3604 3609
mp 3583 3584 3610
intro 3611
mp 3574 3580 3612
intro 3613
mp 3577 3578 3614
intro 3615
mp 3511 449 3616
intro 3617
mp 3513 3569 3618
intro 3619
dne 3620
mp 3511 449 3621
intro 3622
gen 3623
mp 217 3499 3624
intro 3625
dne 3626
intro 3627
mp 212 449 449
intro 3629
intro 3630
mp 220 449 3631
intro 3632
dne 3633
mp 212 3628 3634
mp 3493 449 3635
intro 3636
gen 3637
mp 223 449 3638
intro 3639
dne 3640
intro 3641
gen 3642
mp 3441 3482 3643
gen 3644
mp 226 3429 3645
intro 3646
gen 3285
mp 207 3647 3648
intro 3649
spec 178 0 449
mp 172 3651 3259
intro 3652
gen 3653
mp 202 3650 3654
intro 3655
= 149 20
imp 3657 83
all 3658
imp 3659 83
spec 161 8 449
= 318 20
imp 3662 83
all 3663
imp 3664 83
imp 97 1253
imp 3665 3666
= 296 20
imp 3668 83
all 3669
imp 3670 83
imp 97 2530
imp 3671 3672
all 3673
spec 114 9 449
spec 3674 0 3675
spec 3667 8 3676
imp 341 1253
imp 110 3678
spec 190 8 449
spec 3679 0 3680
mp 97 3681 449
mp 167 3682 449
mp 166 3677 3683
mp 184 3684 449
mp 3660 3661 3685
intro 3686
dne 3687
intro 3688
intro 3689
gen 3690
gen 3691
mp 195 3656 3692
intro 3693
mp 172 3651 449
= 296 101
imp 3696 83
all 3697
imp 3698 83
spec 3697 0 449
+ 295 8
= 3701 0
= 0 122
refl 124
law 3704
subst 3703 124 20 449 3705
subst 352 20 124 3706 3296
= 3701 117
+ 54 1945
+ 101 173
+ 116 9
= 0 3711
= 3711 0
+ 101 196
+ 116 462
= 3715 0
+ 54 102
+ 116 8
+ 54 3718
= 3719 196
= 117 1866
spec 18 101 449
spec 3721 0 3722
refl 3717
law 3724
subst 3720 102 1945 3723 3725
+ 116 196
+ 54 117
= 3727 3728
+ 297 11
+ 8 1737
= 3730 3731
all 3732
spec 37 101 449
spec 3733 54 3734
spec 3729 0 3735
subst 3716 3717 3709 3726 3736
= 3711 117
refl 3710
law 3739
subst 3738 173 196 1934 3740
subst 3713 3714 3709 3737 3741
subst 3712 3710 3709 3742 3740
+ 474 0
+ 493 8
= 3745 0
+ 493 0
= 3747 3728
+ 462 0
+ 54 11
= 3749 3750
all 3751
spec 26 54 449
spec 3752 101 3753
spec 3748 0 3754
subst 3746 3717 3709 3726 3755
= 3701 16
= 295 0
+ 101 54
spec 3721 54 3722
+ 116 54
= 0 3761
= 3761 0
+ 101 1
s 3764
+ 116 1
s 3766
= 3767 173
add0 101
law 3769
refl 3765
law 3771
subst 3768 3764 101 3770 3772
addS 101 1
law 3774
subst 3763 3765 208 3773 3775
refl 3759
law 3777
subst 3762 3759 208 3776 3778
subst 3758 3759 474 3760 3779
refl 318
law 3781
subst 3757 208 474 3780 3782
subst 3702 3744 3709 3756 3783
subst 3702 3709 3710 3743 3784
subst 3708 173 8 3326 3785
subst 3702 124 20 3707 3786
mp 3662 3700 3787
intro 3788
mp 3699 449 3789
intro 3790
gen 3791
mp 176 3695 3792
intro 3793
dne 3794
mp 3665 449 3795
intro 3796
= 101 102
= 0 3764
+ 20 1
add0 20
law 3801
refl 3800
law 3803
subst 3799 3800 20 3802 3804
subst 3798 1 0 3257 3805
subst 822 28 8 449 3806
mp 40 449 3807
intro 3808
dne 3809
mp 3665 449 3810
intro 3811
mp 172 3797 3812
intro 3813
dne 3814
mp 3665 449 3815
intro 3816
gen 3817
mp 96 449 3818
intro 3819
dne 3820
intro 3821
intro 3822
gen 3823
gen 3824
mp 191 3694 3825
intro 3826
= 11 148
imp 3828 83
all 3829
imp 3830 83
imp 402 3831
all 3832
imp 186 3833
all 3834
imp 91 83
imp 3836 446
all 3837
ind 186
mp 91 449 3189
intro 3840
dne 3841
intro 3842
gen 3843
mp 3838 3839 3844
= 28 208
imp 3846 83
all 3847
imp 3848 83
= 11 295
imp 3850 83
all 3851
imp 3852 83
spec 155 0 449
spec 154 20 3854
= 117 8
imp 3856 83
all 3857
imp 3858 83
imp 3859 83
imp 3860 2604
spec 3861 0 449
imp 3859 2558
spec 155 20 449
spec 3863 0 3864
mp 110 3865 449
subst 2530 173 8 3326 3866
mp 3665 449 3867
intro 3868
mp 3154 3862 3869
mp 397 3855 3870
subst 3853 173 8 3326 3871
mp 3849 449 3872
intro 3873
gen 3874
mp 176 3695 3875
intro 3876
dne 3877
mp 3831 449 3878
intro 3879
= 11 208
imp 3881 83
all 3882
imp 3883 83
spec 91 9 449
subst 3884 1 0 3257 3885
mp 3831 449 3886
intro 3887
mp 172 3880 3888
intro 3889
dne 3890
intro 3891
gen 3892
intro 3893
gen 3894
mp 3835 3845 3895
mp 187 3827 3896
intro 3897
= 173 1
imp 3899 83
= 9 173
imp 3901 83
all 3902
imp 3903 83
imp 3900 3904
imp 178 3905
all 3906
imp 1581 83
= 1 173
imp 3909 83
all 3910
imp 3911 83
imp 3908 3912
ind 178
mp 1581 449 1587
intro 3915
dne 3916
intro 3917
mp 3913 3914 3918
= 173 173
spec 3902 0 449
refl 173
law 3922
mp 3920 3921 3923
intro 3924
intro 3925
intro 3926
gen 3927
mp 3907 3919 3928
mp 179 3898 3929
intro 3930
mp 166 3677 449
spec 99 0 449
spec 98 8 3933
subst 380 8 0 449 3325
mp 3150 3934 3935
mp 184 3932 3936
mp 3660 3661 3937
intro 3938
intro 3939
gen 3940
gen 3941
mp 170 3931 3942
intro 3943
nz 0
law 3945
+ 8 173
= 3947 868
= 1308 2
= 9 1
imp 3949 3950
+ 0 148
= 3952 16
= 148 8
imp 3953 3954
all 3955
spec 49 173 449
spec 3956 1 3957
spec 3951 8 3958
+ 20 9
= 3960 0
+ 148 8
= 3962 0
= 0 3800
refl 868
law 3965
subst 3964 868 8 870 3966
subst 3963 8 868 3967 449
+ 54 16
= 0 3962
+ 455 8
= 3971 0
+ 54 21
= 3973 196
spec 2151 0 2152
refl 3750
law 3976
subst 3974 11 16 3975 3977
+ 455 0
+ 54 28
= 3979 3980
spec 3752 8 3753
spec 3981 0 3982
subst 3972 3750 3969 3978 3983
= 3962 16
spec 2151 54 2152
+ 20 54
= 0 3987
= 3987 0
s 3800
= 3990 173
refl 1923
law 3992
subst 3991 868 8 870 3993
addS 8 1
law 3995
subst 3989 1923 9 3994 3996
refl 1919
law 3998
subst 3988 1919 9 3997 3999
subst 698 1919 462 3986 4000
refl 10
law 4002
subst 3985 9 462 4001 4003
subst 3963 3749 3969 3984 4004
subst 3970 10 3969 4005 4003
+ 8 196
+ 20 462
= 4008 0
+ 20 196
= 4010 3980
+ 101 11
+ 8 102
= 4012 4013
all 4014
spec 37 8 449
spec 4015 54 4016
spec 4011 0 4017
subst 4009 3750 3969 3978 4018
= 3960 28
refl 3947
law 4021
subst 4020 173 196 1934 4022
subst 3961 4007 3969 4019 4023
subst 3961 3969 10 4006 4024
subst 3961 10 868 3968 4025
mp 3948 3959 4026
mp 3899 3946 4027
mp 83 449 4028
intro 4029
gen 4030
mp 159 449 4031
intro 4032
dne 4033
intro 4034
gen 4035
mp 162 3944 4036
intro 4037
spec 2593 0 449
+ 208 8
= 4040 173
= 0 124
refl 28
law 4043
subst 4042 28 8 449 4044
subst 380 8 28 4045 3325
= 4040 0
+ 54 45
s 28
s 124
= 0 4050
= 4050 0
+ 45 54
+ 8 101
+ 4054 54
= 4055 0
+ 0 455
= 4007 3750
spec 37 0 449
spec 36 54 4059
spec 4058 20 4060
+ 0 3987
+ 8 3759
= 4063 11
= 102 1945
spec 18 20 449
spec 4065 54 4066
refl 4062
law 4068
subst 4064 3987 455 4067 4069
+ 4054 0
= 4071 4013
spec 26 0 449
spec 25 20 4073
spec 4072 54 4074
subst 4056 4062 4057 4070 4075
subst 4056 4057 4048 4061 4076
s 45
= 0 4055
+ 45 1
s 4080
+ 4054 1
s 4082
= 4083 173
add0 45
law 4085
refl 4081
law 4087
subst 4084 4080 45 4086 4088
addS 45 1
law 4090
subst 4056 4081 4078 4089 4091
refl 4053
law 4093
subst 4079 4053 4078 4092 4094
= 4050 173
spec 4065 0 4066
refl 4049
law 4098
subst 4096 28 45 4097 4099
subst 4052 4078 4053 4095 4100
subst 4052 4053 4048 4077 4101
subst 4051 4049 4048 4102 4099
+ 474 8
= 4104 0
+ 54 124
= 4106 196
refl 3980
law 4108
subst 4107 28 45 4097 4109
= 3744 3717
spec 3752 20 3753
spec 4111 0 4112
subst 4105 3980 4048 4110 4113
= 4040 16
= 0 3759
= 3759 0
= 3765 173
refl 3990
law 4119
subst 4118 3800 20 3802 4120
addS 20 1
law 4122
subst 4117 3990 148 4121 4123
refl 3987
law 4125
subst 4116 3987 148 4124 4126
subst 1398 3987 455 4067 4127
refl 149
law 4129
subst 4115 148 455 4128 4130
subst 4047 3979 4048 4114 4131
subst 4047 4048 4049 4103 4132
subst 4041 28 8 4046 4133
mp 150 4039 4134
intro 4135
mp 2595 449 4136
intro 4137
gen 4138
mp 96 449 4139
intro 4140
dne 4141
intro 4142
gen 4143
gen 4144
mp 156 4038 4145
intro 4146
* 297 101
+ 4148 0
= 4149 135
imp 4150 83
all 4151
imp 4152 83
* 423 116
+ 4154 0
= 4155 4148
imp 4156 83
all 4157
imp 4158 83
* 8 101
+ 4160 2047
+ 4148 4161
= 4162 135
spec 4157 4161 449
* 20 116
+ 4165 64
+ 4154 4166
= 4167 2142
+ 297 8
+ 423 20
= 0 4170
refl 4169
law 4172
subst 4171 4169 116 449 4173
subst 2085 116 4169 4174 2725
* 4170 8
+ 4165 4176
+ 4154 4177
* 4170 0
= 4178 4179
= 0 3718
refl 102
law 4182
subst 4181 102 20 449 4183
subst 352 20 102 4184 3296
= 4178 0
* 101 297
+ 4160 4187
+ 1710 4188
+ 64 4189
* 4169 102
* 4170 3718
= 0 4192
= 4192 0
+ 8 297
* 4195 1945
+ 20 423
+ 8 116
* 4197 4198
= 4199 0
+ 64 4160
+ 1710 4187
+ 4201 4202
* 8 20
+ 4204 4165
* 116 423
+ 1718 4206
+ 4205 4207
= 4208 0
+ 4160 4202
+ 64 4210
+ 4165 4207
+ 4204 4212
+ 4204 0
= 4213 4214
+ 4165 1758
+ 4165 0
+ 1718 4217
= 4216 4218
+ 4187 11
+ 4187 0
+ 8 4221
= 4220 4222
all 4223
spec 37 4160 449
spec 4224 1710 4225
spec 4219 4187 4226
refl 4211
law 4228
subst 4215 4210 4189 4227 4229
+ 4205 0
+ 4204 4217
= 4231 4232
* 20 101
+ 4234 8
+ 4235 0
+ 4234 11
= 4236 4237
all 4238
spec 26 64 449
spec 4239 4160 4240
spec 4233 4202 4241
subst 4209 4211 4190 4230 4242
* 8 1945
* 297 1945
+ 4244 4245
* 20 4198
* 423 4198
+ 4247 4248
= 4249 0
+ 4201 4245
+ 4205 4248
= 4252 4231
= 4248 0
+ 430 4148
+ 1686 4154
= 4256 0
+ 1710 4148
+ 1718 4154
= 4259 1758
spec 1770 101 1771
refl 4258
law 4262
subst 4260 4148 4187 4261 4263
+ 0 4154
= 4256 4265
refl 4255
law 4267
subst 4266 430 1710 1772 4268
subst 4257 4258 4202 4264 4269
* 423 11
+ 1686 428
= 4271 4272
* 1683 11
+ 1684 1760
= 4274 4275
all 4276
spec 74 297 449
spec 4277 0 4278
spec 4273 101 4279
subst 4254 4255 4202 4270 4280
refl 4251
law 4282
subst 4253 4245 4202 4281 4283
+ 0 4248
= 4249 4285
= 4247 0
+ 59 4160
+ 69 4165
+ 0 4165
= 4289 4290
= 70 2137
spec 66 8 449
spec 4292 0 4293
refl 4288
law 4295
subst 4291 59 64 4294 4296
* 101 11
+ 137 354
= 4298 4299
all 4300
spec 74 8 449
spec 4301 0 4302
spec 72 101 4303
subst 4287 4288 4201 4297 4304
refl 4246
law 4306
subst 4286 4244 4201 4305 4307
subst 4250 4251 4203 4284 4308
* 4197 0
+ 70 428
= 4310 4311
* 124 0
+ 354 59
= 4313 4314
all 4315
spec 80 8 449
spec 4316 297 4317
spec 4312 1945 4318
subst 4200 4246 4203 4309 4319
subst 4200 4203 4190 4243 4320
* 4195 102
* 4197 3718
= 4323 4310
refl 4322
law 4325
subst 4324 102 1945 3723 4326
* 0 3718
= 4192 4328
+ 0 423
= 1840 4330
spec 18 297 449
spec 4331 8 4332
refl 4191
law 4334
subst 4329 4169 4195 4333 4335
subst 4194 4322 4196 4327 4336
subst 4194 4196 4190 4321 4337
subst 4193 4191 4190 4338 4335
+ 1710 4160
+ 64 4340
+ 4187 4341
+ 1718 4165
+ 4204 4343
+ 4206 4344
= 4345 0
+ 4187 4340
+ 64 4347
+ 4206 4343
+ 4204 4349
= 4350 4214
= 4349 0
+ 4187 4160
+ 1710 4353
+ 4206 4165
+ 1718 4355
= 4356 1758
+ 4206 0
+ 0 4206
= 4358 4359
spec 18 4187 449
spec 4360 4160 4361
refl 4354
law 4363
subst 4357 4353 4188 4362 4364
+ 4206 1758
+ 1718 4358
= 4366 4367
* 297 1683
+ 4369 11
+ 4369 0
+ 8 4371
= 4370 4372
all 4373
spec 37 4187 449
spec 4374 1710 4375
spec 4368 4160 4376
subst 4352 4354 4189 4365 4377
refl 4348
law 4379
subst 4351 4347 4189 4378 4380
+ 4206 4214
+ 4204 4358
= 4382 4383
spec 4374 64 4375
spec 4384 4340 4385
subst 4346 4348 4190 4381 4386
* 4169 0
+ 4160 4388
+ 4187 4389
+ 4206 4177
= 4391 4358
= 4177 0
+ 64 1710
+ 4160 4394
+ 4204 1718
+ 4165 4396
= 4397 0
+ 4160 1710
+ 64 4399
+ 4165 1718
+ 4204 4401
= 4402 4214
= 4217 4290
spec 18 4160 449
spec 4404 1710 4405
refl 4400
law 4407
subst 4403 4399 4340 4406 4408
+ 4165 4214
= 4410 4232
spec 4224 64 4225
spec 4411 1710 4412
subst 4398 4400 4341 4409 4413
= 4177 4217
= 4176 0
* 4195 0
* 4197 8
= 4418 0
+ 59 430
+ 69 1686
= 4421 0
+ 64 430
+ 4204 1686
= 4424 4214
refl 4423
law 4426
subst 4425 430 1710 1772 4427
+ 0 1686
= 4421 4429
refl 4420
law 4431
subst 4430 59 64 4294 4432
subst 4422 4423 4394 4428 4433
spec 4312 0 4318
subst 4419 4420 4394 4434 4435
= 4176 64
refl 4388
law 4438
subst 4437 4169 4195 4333 4439
subst 4416 4417 4394 4436 4440
refl 4389
law 4442
subst 4415 4388 4394 4441 4443
subst 4393 4395 4341 4414 4444
refl 4390
law 4446
subst 4392 4389 4341 4445 4447
+ 0 4177
= 4178 4449
+ 4148 4389
refl 4451
law 4452
subst 4450 4148 4187 4261 4453
subst 4186 4390 4342 4448 4454
subst 4186 4342 4190 4387 4455
subst 4186 4190 4191 4339 4456
subst 4180 102 20 4185 4457
subst 4168 4169 116 4175 4458
mp 4163 4164 4459
intro 4460
mp 4159 449 4461
intro 4462
gen 4463
mp 105 449 4464
intro 4465
dne 4466
mp 4153 449 4467
intro 4468
gen 4469
mp 120 449 4470
intro 4471
dne 4472
intro 4473
intro 4474
gen 4475
gen 4476
gen 4477
gen 4478
mp 147 4147 4479
intro 4480
+ 297 101
+ 4482 0
= 4483 122
imp 4484 83
all 4485
imp 4486 83
+ 423 116
+ 4488 0
= 4489 4482
imp 4490 83
all 4491
imp 4492 83
+ 4482 11
= 4494 122
spec 4491 11 449
+ 4488 21
= 4497 1945
+ 4170 0
= 4497 4499
= 4497 0
+ 101 297
+ 8 4502
+ 0 4503
+ 4169 102
+ 4170 3718
= 0 4506
= 4506 0
+ 4195 1945
+ 4197 4198
= 4510 0
+ 0 4502
+ 8 4512
spec 4015 0 4016
spec 35 4502 4514
+ 297 1945
+ 8 4516
+ 423 4198
+ 20 4518
= 4519 28
= 4518 0
+ 0 4482
+ 8 4488
= 4523 11
spec 4331 101 4332
refl 4522
law 4526
subst 4524 4482 4502 4525 4527
+ 1683 11
+ 8 1790
= 4529 4530
all 4531
spec 37 297 449
spec 4532 0 4533
spec 1842 101 4534
subst 4521 4522 4512 4528 4535
refl 4517
law 4537
subst 4520 4516 4512 4536 4538
+ 4197 0
+ 20 1840
= 4540 4541
+ 124 0
= 4543 4012
all 4544
spec 26 8 449
spec 4545 297 4546
spec 4542 1945 4547
subst 4511 4517 4513 4539 4548
subst 4511 4513 4504 4515 4549
+ 4195 102
+ 4197 3718
= 4552 4540
refl 4551
law 4554
subst 4553 102 1945 3723 4555
+ 0 3718
= 4506 4557
refl 4505
law 4559
subst 4558 4169 4195 4333 4560
subst 4508 4551 4509 4556 4561
subst 4508 4509 4504 4550 4562
subst 4507 4505 4504 4563 4560
+ 4502 16
+ 116 423
+ 4566 1939
= 4567 0
+ 0 4195
+ 101 4569
+ 8 4197
+ 116 4571
= 4572 0
+ 101 4195
+ 0 4574
+ 116 4197
+ 8 4576
= 4577 11
+ 116 28
+ 20 117
= 4579 4580
spec 3733 8 3734
spec 4581 297 4582
refl 4575
law 4584
subst 4578 4574 4503 4583 4585
+ 116 11
+ 8 117
= 4587 4588
spec 3733 0 3734
spec 4589 4195 4590
subst 4573 4575 4504 4586 4591
+ 297 16
+ 101 4593
+ 423 1939
+ 116 4595
= 4596 117
= 4595 0
+ 0 4169
+ 8 4170
= 4600 11
refl 4599
law 4602
subst 4601 4169 4195 4333 4603
spec 1842 8 4534
subst 4598 4599 4569 4604 4605
refl 4594
law 4607
subst 4597 4593 4569 4606 4608
+ 4566 0
+ 116 1840
= 4610 4611
+ 4169 0
= 4613 3730
all 4614
spec 26 101 449
spec 4615 297 4616
spec 4612 16 4617
subst 4568 4594 4570 4609 4618
subst 4568 4570 4504 4592 4619
+ 4502 11
+ 4566 21
= 4622 4610
refl 4621
law 4624
subst 4623 11 16 3975 4625
+ 0 21
= 4497 4627
refl 4494
law 4629
subst 4628 4482 4502 4525 4630
subst 4501 4621 4565 4626 4631
subst 4501 4565 4504 4620 4632
subst 4501 4504 4505 4564 4633
subst 4500 102 20 4185 4634
subst 4498 4169 116 4175 4635
mp 4495 4496 4636
intro 4637
mp 4493 449 4638
intro 4639
gen 4640
mp 105 449 4641
intro 4642
dne 4643
mp 4487 449 4644
intro 4645
gen 4646
mp 120 449 4647
intro 4648
dne 4649
intro 4650
intro 4651
gen 4652
gen 4653
gen 4654
gen 4655
mp 134 4481 4656
intro 4657
= 117 20
imp 4659 83
all 4660
imp 4661 83
= 4587 20
spec 2576 11 449
+ 297 21
= 4665 0
= 4665 16
+ 297 20
= 0 4668
refl 3718
law 4670
subst 4669 3718 101 449 4671
refl 101
law 4673
subst 2045 101 3718 4672 4674
+ 0 4198
+ 3718 0
+ 4668 8
= 0 4678
= 4678 0
+ 4198 0
+ 20 297
+ 4682 8
= 4683 0
+ 8 1866
spec 35 116 4514
+ 20 4169
= 4687 28
spec 1739 0 1740
refl 4588
law 4690
subst 4688 117 1866 4689 4691
+ 4682 0
+ 20 1737
= 4693 4694
spec 4545 116 4546
spec 4695 0 4696
subst 4684 4588 4685 4692 4697
subst 4684 4685 4676 4686 4698
= 4678 16
spec 1739 8 1740
refl 4677
law 4702
subst 4700 3718 4198 4701 4703
subst 4680 4681 4676 4699 4704
subst 4679 4677 4676 4705 4703
+ 116 16
+ 297 1939
= 4708 0
+ 8 4668
= 4710 11
refl 4557
law 4712
subst 4711 3718 4198 4701 4713
spec 1843 0 1844
spec 3732 8 4715
subst 4709 4557 4676 4714 4716
= 4665 1737
refl 4587
law 4719
subst 4718 11 16 3975 4720
subst 4666 4707 4676 4717 4721
subst 4666 4676 4677 4706 4722
subst 4667 3718 101 4675 4723
subst 4666 102 20 4185 4724
mp 4663 4664 4725
intro 4726
mp 2578 449 4727
intro 4728
gen 4729
mp 105 449 4730
intro 4731
dne 4732
mp 4662 449 4733
intro 4734
gen 4735
mp 105 449 4736
intro 4737
dne 4738
intro 4739
intro 4740
gen 4741
gen 4742
gen 4743
mp 115 4658 4744
intro 4745
= 868 0
spec 95 1 449
= 3800 0
subst 4749 8 0 449 870
mp 4747 4748 4750
intro 4751
intro 4752
gen 4753
gen 4754
mp 100 4746 4755
intro 4756
spec 89 0 449
mp 6 4758 1901
intro 4759
gen 4760
mp 92 4757 4761
intro 4762
spec 84 1 449
mp 3 4764 981
intro 4765
gen 4766
mp 87 4763 4767
intro 4768
* 406 8
= 4770 0
* 0 21
* 8 406
= 4773 0
+ 2137 64
+ 4160 4204
= 4776 0
+ 70 64
+ 137 4204
= 4779 1699
spec 66 0 449
spec 65 8 4781
refl 4778
law 4783
subst 4780 64 59 4782 4784
+ 0 4204
= 4776 4786
spec 65 20 4781
refl 4775
law 4789
subst 4787 2137 70 4788 4790
subst 4777 4778 77 4785 4791
* 8 102
+ 4160 59
= 4793 4794
spec 74 0 449
spec 73 20 4796
spec 4795 8 4797
subst 4774 4775 77 4792 4798
* 406 0
* 0 406
= 4800 4801
spec 66 21 449
spec 4802 0 4803
subst 4771 4772 77 4799 4804
gen 4805
gen 4806
gen 4807
mp 81 4769 4808
intro 4809
* 20 3947
* 20 173
+ 69 4812
= 4811 4813
imp 72 4814
all 4815
* 8 2
+ 59 3237
= 4817 4818
ind 72
* 20 868
= 4821 0
= 69 0
+ 59 1
+ 69 1
= 4825 231
* 20 1
= 0 4827
mul0 8
law 4829
refl 3237
law 4831
subst 4828 3237 1 4830 4832
refl 4824
law 4834
subst 4826 1 3237 4833 4835
= 0 4825
add0 59
law 4838
subst 4837 4824 59 4839 4835
subst 4823 4824 4818 4836 4840
= 4821 70
refl 4817
law 4843
subst 4842 2 0 981 4844
subst 4822 59 4818 4841 4845
mp 4819 4820 4846
* 101 3960
= 4848 0
* 20 12
s 21
* 101 4851
= 4852 0
+ 68 20
* 101 21
+ 4855 101
= 4856 0
+ 71 20
+ 256 137
+ 4859 101
= 4860 0
+ 70 20
+ 69 4862
+ 137 101
+ 256 4864
= 4865 257
* 101 9
= 0 4867
mulS 20 0
law 4869
refl 4812
law 4871
subst 4868 4812 4862 4870 4872
refl 4863
law 4874
subst 4866 4862 4812 4873 4875
+ 4859 0
+ 256 1699
= 4877 4878
+ 2308 0
+ 323 11
= 4880 4881
all 4882
spec 26 69 449
spec 4883 70 4884
spec 4879 20 4885
subst 4861 4863 4813 4876 4886
= 4856 1945
refl 4854
law 4889
subst 4888 68 71 449 4890
subst 4857 4858 4813 4887 4891
mulS 20 11
law 4893
subst 4853 4854 4813 4892 4894
= 4848 354
addS 8 0
law 4897
refl 4811
law 4899
subst 4896 3947 12 4898 4900
subst 4849 4850 4813 4895 4901
intro 4902
gen 4903
mp 4816 4847 4904
gen 4905
gen 4906
mp 75 4810 4907
intro 4908
* 8 173
* 173 8
= 4910 4911
imp 65 4912
all 4913
* 0 1
= 4915 51
ind 65
= 3237 0
= 0 525
refl 51
law 4920
subst 4919 51 1 882 4921
mul0 0
law 4923
subst 4918 1 51 4922 4924
mp 4916 4917 4925
* 20 9
= 4927 0
+ 59 8
+ 69 20
= 4930 0
+ 64 8
* 9 20
= 0 4933
spec 62 0 449
spec 61 8 4935
refl 4911
law 4937
subst 4934 4911 4932 4936 4938
= 4930 45
refl 4929
law 4941
subst 4940 59 64 449 4942
subst 4931 4932 4911 4939 4943
mulS 8 0
law 4945
subst 4928 4929 4911 4944 4946
intro 4947
gen 4948
mp 4914 4926 4949
gen 4950
mp 67 4909 4951
intro 4952
* 9 173
+ 4910 173
= 4954 4955
imp 61 4956
all 4957
+ 4915 1
= 3464 4959
ind 61
= 3468 0
+ 3237 1
= 0 4963
add0 4915
law 4965
refl 4959
law 4967
subst 4964 4959 4915 4966 4968
= 0 3237
refl 4915
law 4971
subst 4970 4915 1 4924 4972
subst 1576 4915 4959 4969 4973
subst 4962 1 4959 4974 3472
mp 4960 4961 4975
* 148 9
= 4977 0
+ 2612 148
= 4979 0
+ 60 9
+ 69 8
+ 4982 148
= 4983 0
+ 60 8
s 4985
+ 4982 20
s 4987
= 4988 0
+ 4929 0
s 4990
+ 4930 8
s 4992
= 4993 0
+ 4929 173
+ 4930 9
= 4996 1308
= 0 4927
refl 4910
law 4999
subst 4998 4910 4929 4946 5000
refl 4995
law 5002
subst 4997 4929 4910 5001 5003
= 0 4996
addS 4929 0
law 5006
subst 5005 4995 4991 5007 5003
subst 4994 4995 4955 5004 5008
= 4988 173
+ 4982 0
+ 231 8
= 5011 5012
+ 2236 0
+ 257 8
= 5014 5015
all 5016
spec 32 59 449
spec 5017 0 5018
spec 5013 8 5019
refl 4986
law 5021
subst 5010 4985 4990 5020 5022
subst 4989 4991 4955 5009 5023
addS 60 8
law 5025
subst 4984 4986 4955 5024 5026
= 4979 3952
subst 5028 58 60 449 3602
subst 4980 4981 4955 5027 5029
mulS 9 0
law 5031
subst 4978 3600 4955 5030 5032
intro 5033
gen 5034
mp 4958 4976 5035
gen 5036
mp 63 4953 5037
intro 5038
* 54 173
= 5040 173
imp 56 5041
all 5042
* 54 1
= 5044 1
ind 56
mul0 54
law 5047
mp 5045 5046 5048
* 54 9
= 5050 0
= 523 0
s 783
s 716
= 5054 0
s 55
s 517
= 5057 173
refl 5056
law 5059
subst 5058 55 0 449 5060
= 5054 173
add0 55
law 5063
refl 5053
law 5065
subst 5062 783 55 5064 5066
subst 5055 5056 173 5061 5067
addS 55 1
law 5069
subst 5052 5053 173 5068 5070
mulS 54 0
law 5072
subst 5051 621 173 5071 5073
intro 5074
gen 5075
mp 5043 5049 5076
mp 57 5039 5077
intro 5078
* 1 173
= 5080 1
imp 52 5081
all 5082
* 1 1
= 5084 1
ind 52
mul0 1
law 5087
mp 5085 5086 5088
* 1 9
= 5090 0
= 895 0
add0 51
law 5093
subst 5092 51 1 449 5094
mulS 1 0
law 5096
subst 5091 940 1 5095 5097
intro 5098
gen 5099
mp 5083 5089 5100
mp 53 5079 5101
intro 5102
= 102 28
= 101 20
imp 5104 5105
= 117 11
imp 5107 2328
all 5108
spec 43 20 449
spec 5109 8 5110
spec 5106 0 5111
= 124 0
= 4054 0
spec 17 8 1917
subst 5114 16 11 5115 449
subst 5113 45 11 5116 4097
mp 39 5112 5117
intro 5118
gen 5119
gen 5120
gen 5121
mp 50 5103 5122
intro 5123
+ 20 173
= 5125 3947
imp 5126 40
imp 41 5127
all 5128
= 868 2
imp 5130 93
ind 41
subst 4749 2 0 981 449
subst 340 868 0 5133 3967
intro 5134
mp 5131 5132 5135
= 4049 12
inj 28 11
law 5138
+ 101 9
= 5140 0
subst 5141 3947 12 4898 449
= 0 5140
addS 20 0
law 5144
refl 5125
law 5146
subst 5143 5125 4049 5145 5147
subst 4052 5125 12 5142 5148
mp 5137 5139 5149
mp 39 449 5150
intro 5151
intro 5152
gen 5153
mp 5129 5136 5154
gen 5155
gen 5156
mp 44 5124 5157
intro 5158
+ 101 21
= 5160 0
+ 406 8
= 5162 0
+ 1939 0
+ 1940 0
+ 20 102
= 5165 5166
spec 4545 20 4546
spec 5167 0 5168
= 5162 16
spec 4065 8 4066
refl 22
law 5172
subst 5170 21 1939 5171 5173
subst 5163 5164 34 5169 5174
= 0 5162
+ 101 28
= 1618 5177
= 4677 4587
all 5179
spec 26 20 449
spec 5180 8 5181
spec 5178 0 5182
subst 5176 22 23 5183 5173
subst 5161 22 34 5175 5184
gen 5185
gen 5186
gen 5187
mp 38 5159 5188
intro 5189
+ 20 16
+ 124 20
= 0 5192
spec 5180 0 5181
spec 4544 8 5194
refl 29
law 5196
subst 5193 29 5191 5195 5197
= 5160 102
refl 23
law 5200
subst 5199 11 16 3975 5201
subst 5161 5191 29 5198 5202
subst 5163 23 29 5203 5183
gen 5204
gen 5205
gen 5206
mp 33 5190 5207
intro 5208
+ 21 173
+ 20 3947
= 5210 5211
imp 24 5212
all 5213
+ 11 1
+ 8 2
= 5215 5216
ind 24
+ 21 1
= 5219 0
= 21 28
= 0 868
refl 2
law 5223
subst 5222 2 0 981 5224
refl 11
law 5226
subst 5221 0 2 5225 5227
add0 11
law 5229
subst 5220 11 5216 5228 5230
mp 5217 5218 5231
+ 406 9
= 5233 0
s 22
s 5162
= 5236 0
s 23
s 5160
= 5239 0
+ 20 12
+ 101 4851
= 5242 102
= 0 3960
subst 5244 3947 12 4898 4022
refl 5241
law 5246
subst 5243 12 3947 5245 5247
= 0 5242
addS 20 11
law 5250
subst 5249 5241 5238 5251 5247
subst 5240 5241 5211 5248 5252
= 5236 173
refl 5235
law 5255
subst 5254 22 23 449 5256
subst 5237 5238 5211 5253 5257
addS 21 0
law 5259
subst 5234 5235 5211 5258 5260
intro 5261
gen 5262
mp 5214 5232 5263
gen 5264
gen 5265
mp 27 5209 5266
intro 5267
+ 173 8
= 3947 5269
imp 17 5270
all 5271
= 2 5
ind 17
= 0 862
refl 5
law 5276
subst 5275 5 0 1901 5277
subst 4747 0 5 5278 981
mp 5273 5274 5279
= 4851 0
s 16
+ 9 20
= 0 5283
spec 14 0 449
spec 13 8 5285
refl 5269
law 5287
subst 5284 5269 5282 5286 5288
= 4851 173
refl 12
law 5291
subst 5290 11 16 449 5292
subst 5281 5282 5269 5289 5293
subst 3961 12 5269 5294 4898
intro 5295
gen 5296
mp 5272 5280 5297
gen 5298
mp 19 5268 5299
intro 5300
s 3947
= 507 5302
imp 13 5303
all 5304
+ 173 1
= 5306 1922
ind 13
+ 9 1
= 5309 0
subst 3901 0 2 5225 3923
add0 173
law 5312
subst 5310 173 1922 5311 5313
mp 5307 5308 5314
s 10
s 3962
= 5317 0
s 12
s 4851
= 5320 173
refl 5319
law 5322
subst 5321 12 3947 5245 5323
= 5317 173
refl 5316
law 5326
subst 5325 10 12 449 5327
subst 5318 5319 5302 5324 5328
addS 9 0
law 5330
subst 522 5316 5302 5329 5331
intro 5332
gen 5333
mp 5305 5315 5334
gen 5335
mp 15 5301 5336
intro 5337
+ 1 173
= 5339 173
imp 6 5340
all 5341
ind 6
mp 722 5343 987
+ 1 9
= 5345 0
= 1258 173
refl 1309
law 5348
subst 5347 5 0 449 5349
addS 1 0
law 5351
subst 5346 1309 173 5350 5352
intro 5353
gen 5354
mp 5342 5344 5355
mp 7 5338 5356
intro 5357
gen 981
mp 4 5358 5359"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ 0) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ 0)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ 0)) → False)) → False) → (n0 = n1))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ 0))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) * n2) + n1) = 0))))) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ 0))) → (n0 = n1))))) :=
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
