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
  peanis_table% "v n4
z
s 1
+ 0 2
= 3 1
v n1
= 5 2
imp 4 6
v n0
+ 2 8
v n5
+ 10 2
= 9 11
bot
imp 12 13
all 14
imp 15 13
v n2
s 17
+ 18 8
= 19 11
imp 20 13
all 21
imp 22 13
* 11 8
+ 24 17
= 25 2
imp 26 13
all 27
imp 28 13
imp 29 13
imp 23 30
imp 31 13
imp 16 32
imp 33 13
imp 7 34
imp 35 13
v n3
+ 37 5
= 8 38
imp 4 39
s 5
+ 41 8
= 42 11
imp 43 13
all 44
imp 45 13
+ 24 5
+ 0 17
= 47 48
imp 49 13
all 50
imp 51 13
imp 52 13
imp 46 53
imp 54 13
imp 16 55
imp 56 13
imp 40 57
imp 58 13
s 0
+ 60 8
= 61 11
imp 62 13
all 63
imp 64 13
s 37
+ 66 8
= 67 11
imp 68 13
all 69
imp 70 13
= 61 37
imp 72 13
all 73
imp 74 13
+ 5 8
= 76 37
imp 77 13
all 78
imp 79 13
imp 75 80
imp 71 81
imp 65 82
imp 59 83
imp 36 84
all 85
all 86
all 87
all 88
all 89"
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
= 28 54
imp 443 83
all 444
imp 445 83
= 11 122
imp 447 83
all 448
imp 449 83
= 318 8
imp 451 83
all 452
imp 453 83
imp 454 83
= 296 8
imp 456 83
all 457
imp 458 83
imp 459 83
= 11 116
imp 461 83
all 462
imp 463 83
imp 460 464
hyp
spec 404 20 466
spec 465 0 467
+ 101 54
+ 469 122
+ 470 8
s 471
+ 472 0
= 473 471
imp 474 83
all 475
imp 476 83
+ 20 54
+ 478 124
+ 479 0
spec 161 480 466
+ 295 20
+ 482 8
+ 483 208
+ 484 0
= 485 471
imp 486 83
all 487
imp 488 83
= 473 484
imp 490 83
all 491
imp 492 83
+ 116 54
+ 297 101
+ 494 495
+ 496 20
s 497
+ 498 0
+ 298 101
+ 500 20
+ 501 295
= 499 502
imp 503 83
all 504
imp 505 83
+ 502 0
= 507 8
imp 508 83
all 509
imp 510 83
= 499 8
imp 512 83
all 513
imp 514 83
imp 511 515
imp 506 516
+ 297 54
+ 423 116
+ 518 519
+ 520 101
s 521
+ 522 0
= 523 20
imp 524 83
all 525
imp 526 83
= 523 8
imp 528 83
all 529
imp 530 83
imp 97 531
imp 527 532
all 533
+ 208 8
+ 535 0
+ 536 148
s 480
spec 114 538 466
spec 534 537 539
spec 517 480 540
+ 538 1
= 542 537
spec 491 1 466
+ 472 1
= 545 0
* 54 8
* 54 20
* 54 101
* 1 116
s 54
+ 550 551
+ 549 552
+ 548 553
+ 547 554
+ 55 555
= 0 484
= 484 0
+ 550 54
+ 549 559
+ 416 560
+ 547 561
+ 55 562
* 1 8
* 1 101
+ 565 559
+ 548 566
+ 564 567
+ 51 568
+ 563 569
+ 562 568
= 571 555
+ 54 1
= 573 54
* 54 116
* 1 297
+ 576 54
+ 575 577
+ 565 578
+ 548 579
+ 550 577
+ 549 581
+ 416 582
+ 580 583
+ 576 551
+ 575 585
+ 549 586
+ 548 587
= 584 588
+ 55 580
+ 51 583
+ 590 591
+ 55 588
= 592 593
imp 589 594
imp 574 595
* 54 297
* 1 423
+ 598 54
+ 597 599
+ 550 600
+ 549 601
+ 576 599
+ 575 603
+ 565 604
+ 602 605
= 606 8
+ 55 602
+ 51 605
+ 608 609
+ 55 8
= 610 611
imp 607 612
imp 574 613
all 614
= 573 20
* 54 423
v n7
* 1 618
+ 619 54
+ 617 620
+ 576 621
+ 575 622
+ 598 620
+ 597 624
+ 550 625
+ 623 626
= 627 8
+ 55 623
+ 51 626
+ 629 630
= 631 382
imp 628 632
imp 616 633
all 634
all 635
* 54 618
v n8
* 1 638
+ 639 54
+ 637 640
+ 598 641
+ 597 642
+ 643 101
= 644 8
+ 55 643
+ 51 101
+ 646 647
= 648 382
imp 645 649
imp 616 650
all 651
all 652
all 653
+ 55 116
+ 655 647
= 656 382
imp 427 657
imp 616 658
all 659
all 660
all 661
all 662
+ 54 297
= 664 20
+ 655 431
= 666 382
imp 427 667
imp 665 668
all 669
all 670
all 671
all 672
all 673
spec 441 54 466
spec 674 1 675
spec 663 562 676
spec 654 568 677
spec 636 54 678
spec 615 555 679
spec 596 0 680
spec 3 54 466
mp 574 681 682
+ 561 567
= 684 554
+ 579 582
= 686 587
+ 55 579
+ 51 582
+ 688 689
+ 55 587
= 690 691
imp 687 692
imp 574 693
+ 601 604
= 695 8
+ 55 601
+ 51 604
+ 697 698
= 699 611
imp 696 700
imp 574 701
all 702
+ 622 625
= 704 8
+ 55 622
+ 51 625
+ 706 707
= 708 382
imp 705 709
imp 616 710
all 711
all 712
+ 642 101
= 714 8
+ 55 642
+ 716 647
= 717 382
imp 715 718
imp 616 719
all 720
all 721
all 722
spec 663 561 676
spec 723 567 724
spec 713 54 725
spec 703 554 726
spec 694 8 727
mp 574 728 682
+ 560 566
= 730 553
+ 1 54
= 732 54
+ 578 581
= 734 586
+ 51 578
+ 55 581
+ 736 737
+ 55 586
= 738 739
imp 735 740
imp 733 741
+ 600 603
= 743 8
+ 51 600
+ 55 603
+ 745 746
= 747 611
imp 744 748
imp 733 749
all 750
= 732 20
+ 621 624
= 753 8
+ 51 621
+ 55 624
+ 755 756
= 757 382
imp 754 758
imp 752 759
all 760
all 761
+ 641 101
= 763 8
+ 51 641
+ 55 101
+ 765 766
= 767 382
imp 764 768
imp 752 769
all 770
all 771
all 772
+ 51 116
+ 774 766
= 775 382
imp 427 776
imp 752 777
all 778
all 779
all 780
all 781
+ 1 297
= 783 20
+ 774 431
= 785 382
imp 427 786
imp 784 787
all 788
all 789
all 790
all 791
all 792
spec 441 1 466
spec 793 54 794
spec 782 560 795
spec 773 566 796
spec 762 54 797
spec 751 553 798
spec 742 20 799
spec 6 54 466
mp 733 800 801
+ 559 559
= 803 552
+ 577 577
= 805 585
+ 55 577
+ 51 577
+ 807 808
+ 55 585
= 809 810
imp 806 811
imp 574 812
+ 599 599
= 814 8
+ 55 599
+ 51 599
+ 816 817
= 818 611
imp 815 819
imp 574 820
all 821
+ 620 620
= 823 8
+ 55 620
+ 51 620
+ 825 826
= 827 382
imp 824 828
imp 616 829
all 830
all 831
+ 640 101
= 833 8
+ 55 640
+ 835 647
= 836 382
imp 834 837
imp 616 838
all 839
all 840
all 841
spec 663 559 676
spec 842 559 843
spec 832 54 844
spec 822 552 845
spec 813 101 846
mp 574 847 682
+ 54 54
= 849 551
+ 1 1
= 851 1
+ 51 54
+ 853 853
+ 51 551
= 854 855
imp 850 856
imp 852 857
= 849 8
+ 51 8
= 854 860
imp 859 861
imp 852 862
all 863
= 851 20
= 854 382
imp 859 866
imp 865 867
all 868
all 869
+ 54 101
= 871 8
+ 853 647
= 873 382
imp 872 874
imp 865 875
all 876
all 877
all 878
+ 774 647
= 880 382
imp 427 881
imp 865 882
all 883
all 884
all 885
all 886
spec 793 1 794
spec 887 54 888
spec 879 54 889
spec 870 1 890
spec 864 551 891
spec 858 116 892
spec 3 1 466
mp 852 893 894
= 849 0
s 573
= 897 173
refl 897
law 899
subst 898 573 54 682 900
addS 54 1
law 902
subst 896 897 551 901 903
mp 850 895 904
mp 804 848 905
mp 731 802 906
mp 685 729 907
mp 572 683 908
= 148 569
= 536 563
+ 547 580
= 483 912
= 208 0
+ 912 0
= 484 915
imp 914 916
imp 913 917
= 501 8
= 295 0
= 502 11
imp 920 921
imp 919 922
all 923
s 423
+ 925 116
+ 926 101
= 927 8
+ 927 20
= 929 11
imp 340 930
imp 928 931
all 932
all 933
spec 412 536 466
spec 934 148 935
spec 924 563 936
spec 918 569 937
= 483 0
+ 51 562
+ 550 1
+ 565 941
+ 416 942
+ 564 943
+ 55 944
+ 940 945
+ 562 944
= 947 562
+ 576 1
+ 550 949
+ 565 950
+ 416 951
+ 580 952
= 953 580
+ 51 580
+ 55 952
+ 955 956
= 957 590
imp 954 958
imp 733 959
+ 598 1
+ 576 961
+ 550 962
+ 565 963
+ 602 964
= 965 8
+ 51 602
+ 55 964
+ 967 968
= 969 611
imp 966 970
imp 733 971
all 972
+ 619 1
+ 598 974
+ 576 975
+ 550 976
+ 623 977
= 978 8
+ 51 623
+ 55 977
+ 980 981
= 982 382
imp 979 983
imp 752 984
all 985
all 986
+ 51 643
+ 988 766
= 989 382
imp 645 990
imp 752 991
all 992
all 993
all 994
spec 782 562 795
spec 995 944 996
spec 987 54 997
spec 973 562 998
spec 960 0 999
mp 733 1000 801
+ 561 943
= 1002 561
+ 579 951
= 1004 579
+ 51 951
+ 688 1006
= 1007 688
imp 1005 1008
imp 574 1009
+ 601 963
= 1011 8
+ 51 963
+ 697 1013
= 1014 611
imp 1012 1015
imp 574 1016
all 1017
+ 622 976
= 1019 8
+ 51 976
+ 706 1021
= 1022 382
imp 1020 1023
imp 616 1024
all 1025
all 1026
spec 723 943 724
spec 1027 54 1028
spec 1018 561 1029
spec 1010 8 1030
mp 574 1031 682
+ 560 942
= 1033 560
+ 578 950
= 1035 578
+ 51 950
+ 736 1037
= 1038 736
imp 1036 1039
imp 852 1040
+ 600 962
= 1042 8
+ 51 962
+ 745 1044
= 1045 860
imp 1043 1046
imp 852 1047
all 1048
+ 621 975
= 1050 8
+ 51 975
+ 755 1052
= 1053 382
imp 1051 1054
imp 865 1055
all 1056
all 1057
+ 765 647
= 1059 382
imp 764 1060
imp 865 1061
all 1062
all 1063
all 1064
spec 887 560 888
spec 1065 942 1066
spec 1058 1 1067
spec 1049 560 1068
spec 1041 20 1069
mp 852 1070 894
+ 559 941
= 1072 559
+ 577 949
= 1074 577
+ 51 949
+ 807 1076
= 1077 807
imp 1075 1078
imp 574 1079
+ 599 961
= 1081 8
+ 51 961
+ 816 1083
= 1084 611
imp 1082 1085
imp 574 1086
all 1087
+ 620 974
= 1089 8
+ 51 974
+ 825 1091
= 1092 382
imp 1090 1093
imp 616 1094
all 1095
all 1096
spec 842 941 843
spec 1097 54 1098
spec 1088 559 1099
spec 1080 101 1100
mp 574 1101 682
+ 51 1
+ 853 1103
= 1104 853
imp 574 1105
imp 852 1106
= 573 8
= 1104 860
imp 1108 1109
imp 852 1110
all 1111
= 1104 382
imp 1108 1113
imp 865 1114
all 1115
all 1116
spec 879 1 889
spec 1117 1 1118
spec 1112 54 1119
spec 1107 116 1120
mp 852 1121 894
mp 574 1122 682
mp 1073 1102 1123
mp 1034 1071 1124
mp 1003 1032 1125
mp 948 1001 1126
= 0 945
= 535 940
+ 564 580
= 482 1130
+ 1130 0
= 483 1132
imp 93 1133
imp 1131 1134
= 500 8
= 501 11
imp 340 1137
imp 1136 1138
all 1139
= 926 8
+ 926 20
= 1142 11
imp 340 1143
imp 1141 1144
all 1145
all 1146
spec 412 535 466
spec 1147 0 1148
spec 1140 940 1149
spec 1135 945 1150
= 482 0
+ 564 561
+ 51 1153
+ 547 943
+ 51 1155
+ 1154 1156
+ 1153 1155
= 1158 562
+ 416 579
+ 548 951
+ 1160 1161
= 1162 580
+ 51 1160
+ 51 1161
+ 1164 1165
= 1166 955
imp 1163 1167
imp 852 1168
+ 565 601
+ 549 963
+ 1170 1171
= 1172 8
+ 51 1170
+ 51 1171
+ 1174 1175
= 1176 860
imp 1173 1177
imp 852 1178
all 1179
+ 550 622
+ 575 976
+ 1181 1182
= 1183 8
+ 51 1181
+ 51 1182
+ 1185 1186
= 1187 382
imp 1184 1188
imp 865 1189
all 1190
all 1191
+ 576 642
+ 1193 101
= 1194 8
+ 51 1193
+ 1196 647
= 1197 382
imp 1195 1198
imp 865 1199
all 1200
all 1201
all 1202
spec 887 1153 888
spec 1203 1155 1204
spec 1192 1 1205
spec 1180 562 1206
spec 1169 0 1207
mp 852 1208 894
+ 51 579
+ 55 951
+ 1210 1211
= 1212 688
imp 1005 1213
imp 733 1214
+ 51 601
+ 55 963
+ 1216 1217
= 1218 611
imp 1012 1219
imp 733 1220
all 1221
+ 51 622
+ 55 976
+ 1223 1224
= 1225 382
imp 1020 1226
imp 752 1227
all 1228
all 1229
+ 51 642
+ 1231 766
= 1232 382
imp 715 1233
imp 752 1234
all 1235
all 1236
all 1237
spec 782 561 795
spec 1238 943 1239
spec 1230 54 1240
spec 1222 561 1241
spec 1215 8 1242
mp 733 1243 801
mp 1003 1244 1125
mp 1159 1209 1245
= 8 1156
= 208 1154
+ 564 1160
= 295 1249
+ 1249 0
= 482 1251
imp 340 1252
imp 1250 1253
= 298 8
= 101 0
= 500 11
imp 1256 1257
imp 1255 1258
all 1259
= 925 8
+ 925 20
= 1262 11
imp 340 1263
imp 1261 1264
all 1265
all 1266
spec 412 208 466
spec 1267 8 1268
spec 1260 1154 1269
spec 1254 1156 1270
+ 54 116
= 1272 0
+ 416 566
+ 564 1274
+ 51 1275
+ 549 941
+ 416 1277
+ 564 1278
+ 51 1279
+ 1276 1280
+ 1275 1279
= 1282 1153
+ 565 581
+ 416 1284
+ 575 949
+ 565 1286
+ 416 1287
+ 1285 1288
= 1289 1160
+ 51 1285
+ 51 1288
+ 1291 1292
= 1293 1164
imp 1290 1294
imp 852 1295
+ 550 603
+ 565 1297
+ 597 961
+ 550 1299
+ 565 1300
+ 1298 1301
= 1302 8
+ 51 1298
+ 51 1301
+ 1304 1305
= 1306 860
imp 1303 1307
imp 852 1308
all 1309
+ 576 624
+ 550 1311
+ 617 974
+ 576 1313
+ 550 1314
+ 1312 1315
= 1316 8
+ 51 1312
+ 51 1315
+ 1318 1319
= 1320 382
imp 1317 1321
imp 865 1322
all 1323
all 1324
+ 619 640
+ 598 1326
+ 576 1327
+ 1328 101
= 1329 8
+ 51 1328
+ 1331 647
= 1332 382
imp 1330 1333
imp 865 1334
all 1335
all 1336
all 1337
spec 887 1275 888
spec 1338 1279 1339
spec 1325 1 1340
spec 1310 1153 1341
spec 1296 0 1342
mp 852 1343 894
+ 1274 1278
= 1345 561
+ 1284 1287
= 1347 579
+ 51 1284
+ 51 1287
+ 1349 1350
= 1351 1210
imp 1348 1352
imp 852 1353
+ 1297 1300
= 1355 8
+ 51 1297
+ 51 1300
+ 1357 1358
= 1359 860
imp 1356 1360
imp 852 1361
all 1362
+ 1311 1314
= 1364 8
+ 51 1311
+ 51 1314
+ 1366 1367
= 1368 382
imp 1365 1369
imp 865 1370
all 1371
all 1372
+ 1327 101
= 1374 8
+ 51 1327
+ 1376 647
= 1377 382
imp 1375 1378
imp 865 1379
all 1380
all 1381
all 1382
spec 887 1274 888
spec 1383 1278 1384
spec 1373 1 1385
spec 1363 561 1386
spec 1354 8 1387
mp 852 1388 894
+ 566 1277
= 1390 560
+ 581 1286
= 1392 578
+ 51 581
+ 51 1286
+ 1394 1395
= 1396 736
imp 1393 1397
imp 852 1398
+ 603 1299
= 1400 8
+ 51 603
+ 51 1299
+ 1402 1403
= 1404 860
imp 1401 1405
imp 852 1406
all 1407
+ 624 1313
= 1409 8
+ 51 624
+ 51 1313
+ 1411 1412
= 1413 382
imp 1410 1414
imp 865 1415
all 1416
all 1417
+ 1326 101
= 1419 8
+ 51 1326
+ 1421 647
= 1422 382
imp 1420 1423
imp 865 1424
all 1425
all 1426
all 1427
spec 887 566 888
spec 1428 1277 1429
spec 1418 1 1430
spec 1408 560 1431
spec 1399 20 1432
mp 852 1433 894
+ 55 949
+ 808 1435
= 1436 807
imp 1075 1437
imp 733 1438
+ 55 961
+ 817 1440
= 1441 611
imp 1082 1442
imp 733 1443
all 1444
+ 55 974
+ 826 1446
= 1447 382
imp 1090 1448
imp 752 1449
all 1450
all 1451
+ 51 640
+ 1453 766
= 1454 382
imp 834 1455
imp 752 1456
all 1457
all 1458
all 1459
spec 782 559 795
spec 1460 941 1461
spec 1452 54 1462
spec 1445 559 1463
spec 1439 101 1464
mp 733 1465 801
mp 1073 1466 1123
mp 1391 1434 1467
mp 1346 1389 1468
mp 1283 1344 1469
= 101 1280
= 54 1276
+ 564 1285
= 54 1473
= 116 0
+ 1473 0
= 1272 1476
imp 1475 1477
imp 1474 1478
= 54 8
= 297 0
= 664 11
imp 1481 1482
imp 1480 1483
all 1484
+ 54 20
= 1486 11
imp 340 1487
imp 1480 1488
all 1489
all 1490
spec 412 54 466
spec 1491 101 1492
spec 1485 1276 1493
spec 1479 1280 1494
= 54 1275
= 54 0
+ 564 0
= 54 1498
imp 1497 1499
spec 421 0 466
spec 420 54 1501
spec 1500 1275 1502
= 54 1274
= 54 417
imp 1497 1505
+ 565 0
= 8 1507
imp 93 1508
all 1509
spec 421 8 466
spec 1510 54 1511
spec 1506 1274 1512
= 54 566
= 54 1507
imp 1497 1515
+ 550 0
= 8 1517
imp 93 1518
all 1519
spec 421 20 466
spec 1520 54 1521
spec 1516 566 1522
= 54 559
= 54 1517
imp 1497 1525
+ 576 0
= 8 1527
imp 93 1528
all 1529
spec 421 101 466
spec 1530 54 1531
spec 1526 559 1532
= 54 54
= 54 1527
imp 1497 1535
+ 598 0
= 8 1537
imp 93 1538
all 1539
spec 421 116 466
spec 1540 54 1541
spec 1536 54 1542
refl 54
law 1544
mp 1534 1543 1545
mp 1524 1533 1546
mp 1514 1523 1547
mp 1504 1513 1548
mp 1496 1503 1549
mp 1472 1495 1550
+ 564 1288
= 0 1552
= 1552 0
+ 1 101
spec 6 101 466
+ 1 1279
+ 1 1288
= 1558 5
= 1288 0
+ 1 1278
+ 1 1287
= 1562 5
= 1287 0
+ 1 1277
+ 1 1286
= 1566 5
= 1286 0
+ 101 1
add0 101
law 1570
+ 101 941
+ 116 949
= 1573 117
= 949 0
add0 1
law 1576
= 949 2
spec 52 116 466
refl 941
law 1580
subst 1578 550 1 1579 1581
subst 1575 851 1 1577 1582
refl 1572
law 1584
subst 1574 941 1 1583 1585
+ 0 949
= 1286 1587
spec 56 101 466
refl 1277
law 1590
subst 1588 549 101 1589 1591
subst 1568 1572 1569 1586 1592
subst 1568 1569 101 1571 1593
refl 1565
law 1595
subst 1567 1277 101 1594 1596
+ 0 1286
= 1287 1598
spec 52 20 466
refl 1278
law 1601
subst 1599 416 1 1600 1602
subst 1564 1565 1555 1597 1603
subst 1564 1555 101 1556 1604
refl 1561
law 1606
subst 1563 1278 101 1605 1607
+ 0 1287
= 1288 1609
spec 52 8 466
refl 1279
law 1612
subst 1610 564 1 1611 1613
subst 1560 1561 1555 1608 1614
subst 1560 1555 101 1556 1615
refl 1557
law 1617
subst 1559 1279 101 1616 1618
+ 0 1288
= 1552 1620
spec 52 0 466
refl 1280
law 1623
subst 1621 51 1 1622 1624
subst 1554 1557 1555 1619 1625
subst 1554 1555 101 1556 1626
subst 1553 1280 101 1627 1624
mp 1471 1551 1628
subst 1273 1281 1154 1470 1629
spec 414 101 466
subst 920 871 1154 1630 1631
mp 1248 1271 1632
+ 564 1161
= 0 1634
= 1634 0
+ 1 8
spec 6 8 466
+ 1 1155
+ 1 1161
= 1640 5
= 1161 0
+ 8 1
add0 8
law 1644
+ 8 943
+ 20 951
= 1647 28
= 951 0
+ 1 942
+ 1 950
= 1651 5
= 950 0
+ 1 941
+ 1 949
= 1655 5
refl 1654
law 1657
subst 1656 941 1 1583 1658
= 950 1587
spec 52 101 466
refl 942
law 1662
subst 1660 565 1 1661 1663
subst 1653 1654 851 1659 1664
subst 1653 851 1 1577 1665
refl 1650
law 1667
subst 1652 942 1 1666 1668
+ 0 950
= 951 1670
refl 943
law 1672
subst 1671 416 1 1600 1673
subst 1649 1650 851 1669 1674
subst 1649 851 1 1577 1675
refl 1646
law 1677
subst 1648 943 1 1676 1678
+ 0 951
= 1161 1680
spec 56 8 466
refl 1155
law 1683
subst 1681 547 8 1682 1684
subst 1642 1646 1643 1679 1685
subst 1642 1643 8 1645 1686
refl 1639
law 1688
subst 1641 1155 8 1687 1689
+ 0 1161
= 1634 1691
refl 1156
law 1693
subst 1692 51 1 1622 1694
subst 1636 1639 1637 1690 1695
subst 1636 1637 8 1638 1696
subst 1635 1156 8 1697 1694
mp 1247 1633 1698
subst 1152 1157 940 1246 1699
mp 1129 1151 1700
+ 547 952
= 0 1702
= 1702 0
add0 0
law 1705
+ 0 944
+ 8 952
= 1708 11
= 952 0
+ 1 943
+ 1 951
= 1712 5
refl 1711
law 1714
subst 1713 943 1 1676 1715
= 952 1680
refl 944
law 1718
subst 1717 564 1 1611 1719
subst 1710 1711 851 1716 1720
subst 1710 851 1 1577 1721
refl 1707
law 1723
subst 1709 944 1 1722 1724
+ 0 952
= 1702 1726
spec 56 0 466
refl 945
law 1729
subst 1727 55 0 1728 1730
subst 1704 1707 2 1725 1731
subst 1704 2 0 1706 1732
subst 1703 945 0 1733 1730
mp 1128 1701 1734
subst 939 946 563 1127 1735
mp 911 938 1736
= 871 0
+ 548 942
+ 564 1739
+ 51 1740
+ 1276 1741
+ 1275 1740
= 1743 568
+ 549 950
+ 416 1745
+ 1285 1746
= 1747 583
+ 51 1746
+ 1291 1749
= 1750 591
imp 1748 1751
imp 852 1752
+ 575 962
+ 565 1754
+ 1298 1755
= 1756 8
+ 51 1755
+ 1304 1758
= 1759 860
imp 1757 1760
imp 852 1761
all 1762
+ 597 975
+ 550 1764
+ 1312 1765
= 1766 8
+ 51 1765
+ 1318 1768
= 1769 382
imp 1767 1770
imp 865 1771
all 1772
all 1773
spec 1338 1740 1339
spec 1774 1 1775
spec 1763 568 1776
spec 1753 0 1777
mp 852 1778 894
+ 1274 1739
= 1780 567
+ 1284 1745
= 1782 582
+ 51 1745
+ 1349 1784
= 1785 689
imp 1783 1786
imp 852 1787
+ 1297 1754
= 1789 8
+ 51 1754
+ 1357 1791
= 1792 860
imp 1790 1793
imp 852 1794
all 1795
+ 1311 1764
= 1797 8
+ 51 1764
+ 1366 1799
= 1800 382
imp 1798 1801
imp 865 1802
all 1803
all 1804
spec 1383 1739 1384
spec 1805 1 1806
spec 1796 567 1807
spec 1788 8 1808
mp 852 1809 894
+ 566 942
= 1811 566
+ 581 950
= 1813 581
+ 55 950
+ 1394 1815
= 1816 737
imp 1814 1817
imp 733 1818
+ 603 962
= 1820 8
+ 55 962
+ 1402 1822
= 1823 611
imp 1821 1824
imp 733 1825
all 1826
+ 624 975
= 1828 8
+ 55 975
+ 1411 1830
= 1831 382
imp 1829 1832
imp 752 1833
all 1834
all 1835
+ 1421 766
= 1837 382
imp 1420 1838
imp 752 1839
all 1840
all 1841
all 1842
spec 782 566 795
spec 1843 942 1844
spec 1836 54 1845
spec 1827 566 1846
spec 1819 20 1847
mp 733 1848 801
+ 808 1076
= 1850 808
imp 1075 1851
imp 852 1852
+ 817 1083
= 1854 860
imp 1082 1855
imp 852 1856
all 1857
+ 826 1091
= 1859 382
imp 1090 1860
imp 865 1861
all 1862
all 1863
+ 1453 647
= 1865 382
imp 834 1866
imp 865 1867
all 1868
all 1869
all 1870
spec 887 559 888
spec 1871 941 1872
spec 1864 1 1873
spec 1858 559 1874
spec 1853 101 1875
mp 852 1876 894
mp 1073 1877 1123
mp 1812 1849 1878
mp 1781 1810 1879
mp 1744 1779 1880
= 20 1741
= 871 1476
imp 1256 1883
imp 1474 1884
= 1272 11
imp 1475 1886
imp 1480 1887
all 1888
spec 1491 20 1492
spec 1889 1276 1890
spec 1885 1741 1891
mp 1472 1892 1550
+ 564 1746
= 0 1894
= 1894 0
+ 1 20
spec 6 20 466
+ 1 1740
+ 1 1746
= 1900 5
= 1746 0
+ 1 1739
+ 1 1745
= 1904 5
= 1745 0
+ 20 1
add0 20
law 1908
+ 20 942
+ 101 950
= 1911 102
refl 1910
law 1913
subst 1912 942 1 1666 1914
= 1745 1670
spec 56 20 466
refl 1739
law 1918
subst 1916 548 20 1917 1919
subst 1906 1910 1907 1915 1920
subst 1906 1907 20 1909 1921
refl 1903
law 1923
subst 1905 1739 20 1922 1924
+ 0 1745
= 1746 1926
refl 1740
law 1928
subst 1927 564 1 1611 1929
subst 1902 1903 1897 1925 1930
subst 1902 1897 20 1898 1931
refl 1899
law 1933
subst 1901 1740 20 1932 1934
+ 0 1746
= 1894 1936
refl 1741
law 1938
subst 1937 51 1 1622 1939
subst 1896 1899 1897 1935 1940
subst 1896 1897 20 1898 1941
subst 1895 1741 20 1942 1939
mp 1882 1893 1943
subst 1738 1742 569 1881 1944
spec 414 20 466
subst 914 1486 569 1945 1946
mp 910 1737 1947
subst 558 570 556 909 1948
refl 537
law 1950
subst 557 537 556 1949 1951
+ 51 944
+ 556 1953
+ 555 944
= 1955 555
+ 588 952
= 1957 588
+ 51 952
+ 593 1959
= 1960 593
imp 1958 1961
imp 574 1962
+ 598 551
+ 597 1964
+ 575 1965
+ 549 1966
+ 1967 964
= 1968 8
+ 55 1967
+ 51 964
+ 1970 1971
= 1972 611
imp 1969 1973
imp 574 1974
all 1975
+ 619 551
+ 617 1977
+ 597 1978
+ 575 1979
+ 1980 977
= 1981 8
+ 55 1980
+ 51 977
+ 1983 1984
= 1985 382
imp 1982 1986
imp 616 1987
all 1988
all 1989
+ 639 551
+ 637 1991
+ 617 1992
+ 597 1993
+ 1994 101
= 1995 8
+ 55 1994
+ 1997 647
= 1998 382
imp 1996 1999
imp 616 2000
all 2001
all 2002
all 2003
spec 663 555 676
spec 2004 944 2005
spec 1990 54 2006
spec 1976 555 2007
spec 1963 0 2008
mp 574 2009 682
+ 554 943
= 2011 554
+ 587 951
= 2013 587
+ 691 1006
= 2015 691
imp 2014 2016
imp 574 2017
+ 1966 963
= 2019 8
+ 55 1966
+ 2021 1013
= 2022 611
imp 2020 2023
imp 574 2024
all 2025
+ 1979 976
= 2027 8
+ 55 1979
+ 2029 1021
= 2030 382
imp 2028 2031
imp 616 2032
all 2033
all 2034
+ 1993 101
= 2036 8
+ 55 1993
+ 2038 647
= 2039 382
imp 2037 2040
imp 616 2041
all 2042
all 2043
all 2044
spec 663 554 676
spec 2045 943 2046
spec 2035 54 2047
spec 2026 554 2048
spec 2018 8 2049
mp 574 2050 682
+ 553 942
= 2052 553
+ 586 950
= 2054 586
+ 739 1037
= 2056 739
imp 2055 2057
imp 574 2058
+ 1965 962
= 2060 8
+ 55 1965
+ 2062 1044
= 2063 611
imp 2061 2064
imp 574 2065
all 2066
+ 1978 975
= 2068 8
+ 55 1978
+ 2070 1052
= 2071 382
imp 2069 2072
imp 616 2073
all 2074
all 2075
+ 1992 101
= 2077 8
+ 55 1992
+ 2079 647
= 2080 382
imp 2078 2081
imp 616 2082
all 2083
all 2084
all 2085
spec 663 553 676
spec 2086 942 2087
spec 2076 54 2088
spec 2067 553 2089
spec 2059 20 2090
mp 574 2091 682
+ 552 941
= 2093 552
+ 585 949
= 2095 585
+ 810 1076
= 2097 810
imp 2096 2098
imp 574 2099
+ 1964 961
= 2101 8
+ 55 1964
+ 2103 1083
= 2104 611
imp 2102 2105
imp 574 2106
all 2107
+ 1977 974
= 2109 8
+ 55 1977
+ 2111 1091
= 2112 382
imp 2110 2113
imp 616 2114
all 2115
all 2116
+ 1991 101
= 2118 8
+ 55 1991
+ 2120 647
= 2121 382
imp 2119 2122
imp 616 2123
all 2124
all 2125
all 2126
spec 663 552 676
spec 2127 941 2128
spec 2117 54 2129
spec 2108 552 2130
spec 2100 101 2131
mp 574 2132 682
+ 551 1
= 2134 551
+ 855 1103
= 2136 855
imp 2135 2137
imp 852 2138
= 2134 8
= 2136 860
imp 2140 2141
imp 852 2142
all 2143
= 2136 382
imp 2140 2145
imp 865 2146
all 2147
all 2148
+ 551 101
= 2150 8
+ 855 647
= 2152 382
imp 2151 2153
imp 865 2154
all 2155
all 2156
all 2157
spec 887 551 888
spec 2158 1 2159
spec 2149 1 2160
spec 2144 551 2161
spec 2139 116 2162
mp 852 2163 894
spec 3 551 466
mp 2135 2164 2165
mp 2094 2133 2166
mp 2053 2092 2167
mp 2012 2051 2168
mp 1956 2010 2169
= 1 1953
= 538 556
+ 547 588
= 472 2173
= 1 0
+ 2173 0
= 545 2176
imp 2175 2177
imp 2174 2178
= 498 8
+ 498 1
= 2181 11
imp 2175 2182
imp 2180 2183
all 2184
= 522 8
+ 522 20
= 2187 11
imp 340 2188
imp 2186 2189
all 2190
all 2191
spec 412 538 466
spec 2192 1 2193
spec 2185 556 2194
spec 2179 1953 2195
= 472 0
+ 54 480
+ 54 471
= 2199 0
+ 548 560
+ 547 2201
+ 55 2202
+ 1276 2203
+ 1275 2202
= 2205 555
+ 549 578
+ 548 2207
+ 1285 2208
= 2209 588
+ 55 2208
+ 1291 2211
= 2212 593
imp 2210 2213
imp 733 2214
+ 575 600
+ 549 2216
+ 1298 2217
= 2218 8
+ 55 2217
+ 1304 2220
= 2221 611
imp 2219 2222
imp 733 2223
all 2224
+ 597 621
+ 575 2226
+ 1312 2227
= 2228 8
+ 55 2227
+ 1318 2230
= 2231 382
imp 2229 2232
imp 752 2233
all 2234
all 2235
+ 1331 766
= 2237 382
imp 1330 2238
imp 752 2239
all 2240
all 2241
all 2242
spec 782 1275 795
spec 2243 2202 2244
spec 2236 54 2245
spec 2225 555 2246
spec 2215 0 2247
mp 733 2248 801
+ 1274 2201
= 2250 554
+ 1284 2207
= 2252 587
+ 55 2207
+ 1349 2254
= 2255 691
imp 2253 2256
imp 733 2257
+ 1297 2216
= 2259 8
+ 55 2216
+ 1357 2261
= 2262 611
imp 2260 2263
imp 733 2264
all 2265
+ 1311 2226
= 2267 8
+ 55 2226
+ 1366 2269
= 2270 382
imp 2268 2271
imp 752 2272
all 2273
all 2274
+ 1376 766
= 2276 382
imp 1375 2277
imp 752 2278
all 2279
all 2280
all 2281
spec 782 1274 795
spec 2282 2201 2283
spec 2275 54 2284
spec 2266 554 2285
spec 2258 8 2286
mp 733 2287 801
+ 566 560
= 2289 553
+ 581 578
= 2291 586
+ 55 578
+ 1394 2293
= 2294 739
imp 2292 2295
imp 733 2296
+ 603 600
= 2298 8
+ 55 600
+ 1402 2300
= 2301 611
imp 2299 2302
imp 733 2303
all 2304
+ 624 621
= 2306 8
+ 55 621
+ 1411 2308
= 2309 382
imp 2307 2310
imp 752 2311
all 2312
all 2313
spec 1843 560 1844
spec 2314 54 2315
spec 2305 553 2316
spec 2297 20 2317
mp 733 2318 801
+ 808 807
= 2320 810
imp 806 2321
imp 733 2322
+ 817 816
= 2324 611
imp 815 2325
imp 733 2326
all 2327
+ 826 825
= 2329 382
imp 824 2330
imp 752 2331
all 2332
all 2333
spec 1460 559 1461
spec 2334 54 2335
spec 2328 552 2336
spec 2323 101 2337
mp 733 2338 801
mp 804 2339 905
mp 2290 2319 2340
mp 2251 2288 2341
mp 2206 2249 2342
= 480 2203
= 471 0
= 2199 1476
imp 2345 2346
imp 1474 2347
= 497 0
+ 54 497
= 2350 11
imp 2349 2351
imp 1480 2352
all 2353
spec 1491 480 1492
spec 2354 1276 2355
spec 2348 2203 2356
mp 1472 2357 1550
+ 51 2202
+ 2359 945
+ 2202 944
= 2361 2202
+ 2208 952
= 2363 2208
+ 51 2208
+ 2365 956
= 2366 2211
imp 2364 2367
imp 733 2368
+ 2217 964
= 2370 8
+ 51 2217
+ 2372 968
= 2373 611
imp 2371 2374
imp 733 2375
all 2376
+ 2227 977
= 2378 8
+ 51 2227
+ 2380 981
= 2381 382
imp 2379 2382
imp 752 2383
all 2384
all 2385
+ 617 641
+ 597 2387
+ 2388 101
= 2389 8
+ 51 2388
+ 2391 766
= 2392 382
imp 2390 2393
imp 752 2394
all 2395
all 2396
all 2397
spec 782 2202 795
spec 2398 944 2399
spec 2386 54 2400
spec 2377 2202 2401
spec 2369 0 2402
mp 733 2403 801
+ 2201 943
= 2405 2201
+ 2207 951
= 2407 2207
+ 2254 1006
= 2409 2254
imp 2408 2410
imp 574 2411
+ 2216 963
= 2413 8
+ 2261 1013
= 2415 611
imp 2414 2416
imp 574 2417
all 2418
+ 2226 976
= 2420 8
+ 2269 1021
= 2422 382
imp 2421 2423
imp 616 2424
all 2425
all 2426
+ 2387 101
= 2428 8
+ 55 2387
+ 2430 647
= 2431 382
imp 2429 2432
imp 616 2433
all 2434
all 2435
all 2436
spec 663 2201 676
spec 2437 943 2438
spec 2427 54 2439
spec 2419 2201 2440
spec 2412 8 2441
mp 574 2442 682
+ 2293 1037
= 2444 2293
imp 1036 2445
imp 574 2446
+ 2300 1044
= 2448 611
imp 1043 2449
imp 574 2450
all 2451
+ 2308 1052
= 2453 382
imp 1051 2454
imp 616 2455
all 2456
all 2457
+ 55 641
+ 2459 647
= 2460 382
imp 764 2461
imp 616 2462
all 2463
all 2464
all 2465
spec 663 560 676
spec 2466 942 2467
spec 2458 54 2468
spec 2452 560 2469
spec 2447 20 2470
mp 574 2471 682
mp 1034 2472 1124
mp 2406 2443 2473
mp 2362 2404 2474
= 479 2359
+ 564 2208
= 470 2477
+ 2477 0
= 471 2479
imp 93 2480
imp 2478 2481
= 496 8
= 497 11
imp 340 2484
imp 2483 2485
all 2486
= 520 8
+ 520 20
= 2489 11
imp 340 2490
imp 2488 2491
all 2492
all 2493
spec 412 479 466
spec 2494 0 2495
spec 2487 2359 2496
spec 2482 945 2497
= 470 0
+ 547 1278
+ 51 2500
+ 569 2501
+ 568 2500
= 2503 2202
+ 548 1287
+ 583 2505
= 2506 2208
+ 51 2505
+ 591 2508
= 2509 2365
imp 2507 2510
imp 852 2511
+ 549 1300
+ 605 2513
= 2514 8
+ 51 2513
+ 609 2516
= 2517 860
imp 2515 2518
imp 852 2519
all 2520
+ 575 1314
+ 626 2522
= 2523 8
+ 51 2522
+ 630 2525
= 2526 382
imp 2524 2527
imp 865 2528
all 2529
all 2530
+ 617 1326
+ 576 2532
+ 2533 101
= 2534 8
+ 51 2533
+ 2536 647
= 2537 382
imp 2535 2538
imp 865 2539
all 2540
all 2541
all 2542
spec 887 568 888
spec 2543 2500 2544
spec 2531 1 2545
spec 2521 2202 2546
spec 2512 0 2547
mp 852 2548 894
+ 567 1278
= 2550 2201
+ 582 1287
= 2552 2207
+ 55 1287
+ 689 2554
= 2555 2254
imp 2553 2556
imp 733 2557
+ 604 1300
= 2559 8
+ 55 1300
+ 698 2561
= 2562 611
imp 2560 2563
imp 733 2564
all 2565
+ 625 1314
= 2567 8
+ 55 1314
+ 707 2569
= 2570 382
imp 2568 2571
imp 752 2572
all 2573
all 2574
+ 2532 101
= 2576 8
+ 51 2532
+ 2578 766
= 2579 382
imp 2577 2580
imp 752 2581
all 2582
all 2583
all 2584
spec 782 567 795
spec 2585 1278 2586
spec 2575 54 2587
spec 2566 2201 2588
spec 2558 8 2589
mp 733 2590 801
+ 737 1395
= 2592 2293
imp 1393 2593
imp 574 2594
+ 746 1403
= 2596 611
imp 1401 2597
imp 574 2598
all 2599
+ 756 1412
= 2601 382
imp 1410 2602
imp 616 2603
all 2604
all 2605
+ 55 1326
+ 2607 647
= 2608 382
imp 1420 2609
imp 616 2610
all 2611
all 2612
all 2613
spec 663 566 676
spec 2614 1277 2615
spec 2606 54 2616
spec 2600 560 2617
spec 2595 20 2618
mp 574 2619 682
mp 1391 2620 1467
mp 2551 2591 2621
mp 2504 2549 2622
= 124 2501
= 478 569
+ 564 583
= 469 2626
= 122 0
+ 2626 0
= 470 2629
imp 2628 2630
imp 2627 2631
= 494 8
= 495 0
= 496 11
imp 2634 2635
imp 2633 2636
all 2637
= 518 8
+ 518 20
= 2640 11
imp 340 2641
imp 2639 2642
all 2643
all 2644
spec 412 478 466
spec 2645 124 2646
spec 2638 569 2647
spec 2632 2501 2648
= 469 0
+ 1741 1276
+ 1740 1275
= 2652 568
+ 1746 1285
= 2654 583
+ 1749 1291
= 2656 591
imp 2655 2657
imp 852 2658
+ 1755 1298
= 2660 8
+ 1758 1304
= 2662 860
imp 2661 2663
imp 852 2664
all 2665
+ 1765 1312
= 2667 8
+ 1768 1318
= 2669 382
imp 2668 2670
imp 865 2671
all 2672
all 2673
+ 639 1
+ 619 2675
+ 617 2676
+ 576 2677
+ 2678 101
= 2679 8
+ 51 2678
+ 2681 647
= 2682 382
imp 2680 2683
imp 865 2684
all 2685
all 2686
all 2687
spec 887 1740 888
spec 2688 1275 2689
spec 2674 1 2690
spec 2666 568 2691
spec 2659 0 2692
mp 852 2693 894
+ 1739 1274
= 2695 567
+ 1745 1284
= 2697 582
+ 1784 1349
= 2699 689
imp 2698 2700
imp 852 2701
+ 1754 1297
= 2703 8
+ 1791 1357
= 2705 860
imp 2704 2706
imp 852 2707
all 2708
+ 1764 1311
= 2710 8
+ 1799 1366
= 2712 382
imp 2711 2713
imp 865 2714
all 2715
all 2716
+ 2677 101
= 2718 8
+ 51 2677
+ 2720 647
= 2721 382
imp 2719 2722
imp 865 2723
all 2724
all 2725
all 2726
spec 887 1739 888
spec 2727 1274 2728
spec 2717 1 2729
spec 2709 567 2730
spec 2702 8 2731
mp 852 2732 894
+ 942 566
= 2734 566
+ 950 581
= 2736 581
+ 1815 1394
= 2738 737
imp 2737 2739
imp 574 2740
+ 962 603
= 2742 8
+ 1822 1402
= 2744 611
imp 2743 2745
imp 574 2746
all 2747
+ 975 624
= 2749 8
+ 1830 1411
= 2751 382
imp 2750 2752
imp 616 2753
all 2754
all 2755
+ 2676 101
= 2757 8
+ 55 2676
+ 2759 647
= 2760 382
imp 2758 2761
imp 616 2762
all 2763
all 2764
all 2765
spec 663 942 676
spec 2766 566 2767
spec 2756 54 2768
spec 2748 566 2769
spec 2741 20 2770
mp 574 2771 682
+ 941 559
= 2773 559
+ 949 577
= 2775 577
+ 1076 808
= 2777 808
imp 2776 2778
imp 852 2779
+ 961 599
= 2781 8
+ 1083 817
= 2783 860
imp 2782 2784
imp 852 2785
all 2786
+ 974 620
= 2788 8
+ 1091 826
= 2790 382
imp 2789 2791
imp 865 2792
all 2793
all 2794
+ 2675 101
= 2796 8
+ 51 2675
+ 2798 647
= 2799 382
imp 2797 2800
imp 865 2801
all 2802
all 2803
all 2804
spec 887 941 888
spec 2805 559 2806
spec 2795 1 2807
spec 2787 559 2808
spec 2780 101 2809
mp 852 2810 894
+ 1103 853
= 2812 853
imp 733 2813
imp 852 2814
= 732 8
= 2812 860
imp 2816 2817
imp 852 2818
all 2819
= 2812 382
imp 2816 2821
imp 865 2822
all 2823
all 2824
= 1555 8
+ 1103 647
= 2827 382
imp 2826 2828
imp 865 2829
all 2830
all 2831
all 2832
spec 887 1 888
spec 2833 54 2834
spec 2825 1 2835
spec 2820 54 2836
spec 2815 116 2837
mp 852 2838 894
mp 733 2839 801
mp 2774 2811 2840
mp 2735 2772 2841
mp 2696 2733 2842
mp 2653 2694 2843
= 101 1894
+ 1894 0
= 469 2846
imp 1497 2847
imp 2845 2848
= 116 8
= 494 11
imp 1497 2851
imp 2850 2852
all 2853
= 297 8
+ 297 20
= 2856 11
imp 340 2857
imp 2855 2858
all 2859
all 2860
spec 412 20 466
spec 2861 54 2862
spec 2854 1741 2863
spec 2849 1276 2864
mp 1882 2865 1943
mp 1472 2866 1550
subst 2650 2651 569 2844 2867
mp 2625 2649 2868
+ 1280 1156
+ 1279 1155
= 2871 2500
+ 1288 1161
= 2873 2505
+ 1292 1165
= 2875 2508
imp 2874 2876
imp 852 2877
+ 1301 1171
= 2879 8
+ 1305 1175
= 2881 860
imp 2880 2882
imp 852 2883
all 2884
+ 1315 1182
= 2886 8
+ 1319 1186
= 2888 382
imp 2887 2889
imp 865 2890
all 2891
all 2892
+ 637 2675
+ 598 2894
+ 576 2895
+ 2896 101
= 2897 8
+ 51 2896
+ 2899 647
= 2900 382
imp 2898 2901
imp 865 2902
all 2903
all 2904
all 2905
spec 887 1279 888
spec 2906 1155 2907
spec 2893 1 2908
spec 2885 2500 2909
spec 2878 0 2910
mp 852 2911 894
+ 1278 943
= 2913 1278
+ 1287 951
= 2915 1287
+ 1350 1211
= 2917 2554
imp 2916 2918
imp 733 2919
+ 1300 963
= 2921 8
+ 1358 1217
= 2923 611
imp 2922 2924
imp 733 2925
all 2926
+ 1314 976
= 2928 8
+ 1367 1224
= 2930 382
imp 2929 2931
imp 752 2932
all 2933
all 2934
+ 2895 101
= 2936 8
+ 51 2895
+ 2938 766
= 2939 382
imp 2937 2940
imp 752 2941
all 2942
all 2943
all 2944
spec 782 1278 795
spec 2945 943 2946
spec 2935 54 2947
spec 2927 1278 2948
spec 2920 8 2949
mp 733 2950 801
+ 1277 942
= 2952 1277
+ 1286 950
= 2954 1286
+ 1395 1037
= 2956 1395
imp 2955 2957
imp 852 2958
+ 1299 962
= 2960 8
+ 1403 1044
= 2962 860
imp 2961 2963
imp 852 2964
all 2965
+ 1313 975
= 2967 8
+ 1412 1052
= 2969 382
imp 2968 2970
imp 865 2971
all 2972
all 2973
+ 2894 101
= 2975 8
+ 51 2894
+ 2977 647
= 2978 382
imp 2976 2979
imp 865 2980
all 2981
all 2982
all 2983
spec 887 1277 888
spec 2984 942 2985
spec 2974 1 2986
spec 2966 1277 2987
spec 2959 20 2988
mp 852 2989 894
+ 941 941
= 2991 941
+ 949 949
= 2993 949
+ 1435 1076
= 2995 1435
imp 2994 2996
imp 574 2997
+ 961 961
= 2999 8
+ 1440 1083
= 3001 611
imp 3000 3002
imp 574 3003
all 3004
+ 974 974
= 3006 8
+ 1446 1091
= 3008 382
imp 3007 3009
imp 616 3010
all 3011
all 3012
+ 55 2675
+ 3014 647
= 3015 382
imp 2797 3016
imp 616 3017
all 3018
all 3019
all 3020
spec 663 941 676
spec 3021 941 3022
spec 3013 54 3023
spec 3005 941 3024
spec 2998 101 3025
mp 574 3026 682
+ 1103 1103
= 3028 1103
imp 852 3029
imp 852 3030
= 851 8
= 3028 860
imp 3032 3033
imp 852 3034
all 3035
= 3028 382
imp 3032 3037
imp 865 3038
all 3039
all 3040
spec 2833 1 2834
spec 3041 1 3042
spec 3036 1 3043
spec 3031 116 3044
mp 852 3045 894
mp 852 3046 894
mp 2992 3027 3047
mp 2953 2990 3048
mp 2914 2951 3049
mp 2872 2912 3050
= 116 1552
+ 1552 0
= 122 3053
imp 340 3054
imp 3052 3055
= 495 11
imp 1256 3057
imp 2855 3058
all 3059
= 423 8
+ 423 20
= 3062 11
imp 340 3063
imp 3061 3064
all 3065
all 3066
spec 412 101 466
spec 3067 8 3068
spec 3060 1280 3069
spec 3056 1156 3070
mp 1471 3071 1628
mp 1247 3072 1698
subst 2628 2870 2501 3051 3073
mp 2624 2869 3074
subst 2499 2502 2359 2623 3075
mp 2476 2498 3076
mp 1128 3077 1734
subst 2345 2360 2203 2475 3078
mp 2344 2358 3079
subst 2200 2204 556 2343 3080
spec 414 480 466
subst 2197 2198 556 3081 3082
mp 2172 2196 3083
= 1 944
= 1 1498
imp 2175 3086
spec 420 1 1501
spec 3087 944 3088
= 1 943
= 1 417
imp 2175 3091
spec 1510 1 1511
spec 3092 943 3093
= 1 942
= 1 1507
imp 2175 3096
spec 1520 1 1521
spec 3097 942 3098
= 1 941
= 1 1517
imp 2175 3101
spec 1530 1 1531
spec 3102 941 3103
= 1 1
= 1 1527
imp 2175 3106
spec 1540 1 1541
spec 3107 1 3108
refl 1
law 3110
mp 3105 3109 3111
mp 3100 3104 3112
mp 3095 3099 3113
mp 3090 3094 3114
mp 3085 3089 3115
mp 2171 3084 3116
subst 546 1954 556 2170 3117
subst 546 556 537 1952 3118
mp 543 544 3119
intro 3120
mp 493 541 3121
+ 483 0
= 3123 470
imp 3124 83
all 3125
imp 3126 83
+ 501 0
= 3128 496
imp 3129 83
all 3130
imp 3131 83
+ 496 8
= 507 3133
imp 3134 83
all 3135
imp 3136 83
imp 459 3137
imp 3132 3138
+ 927 0
= 3140 520
imp 3141 83
all 3142
imp 3143 83
+ 929 0
+ 520 8
= 3145 3146
imp 3147 83
all 3148
imp 3149 83
imp 97 3150
imp 3144 3151
all 3152
s 618
+ 3154 297
+ 3155 116
+ 3156 0
= 3157 101
imp 3158 83
all 3159
imp 3160 83
+ 3156 20
+ 3162 0
= 3163 124
imp 3164 83
all 3165
imp 3166 83
imp 97 3167
imp 3161 3168
all 3169
all 3170
spec 133 536 466
spec 3171 479 3172
spec 3153 148 3173
spec 3139 0 3174
+ 482 0
= 3176 469
imp 3177 83
all 3178
imp 3179 83
+ 500 0
= 3181 494
imp 3182 83
all 3183
imp 3184 83
+ 494 8
= 3128 3186
imp 3187 83
all 3188
imp 3189 83
imp 97 3190
imp 3185 3191
+ 926 0
= 3193 518
imp 3194 83
all 3195
imp 3196 83
+ 1142 0
+ 518 8
= 3198 3199
imp 3200 83
all 3201
imp 3202 83
imp 97 3203
imp 3197 3204
all 3205
+ 3155 0
= 3207 101
imp 3208 83
all 3209
imp 3210 83
+ 3155 20
+ 3212 0
= 3213 124
imp 3214 83
all 3215
imp 3216 83
imp 97 3217
imp 3211 3218
all 3219
all 3220
spec 133 535 466
spec 3221 478 3222
spec 3206 0 3223
spec 3192 124 3224
= 296 101
imp 3226 83
all 3227
imp 3228 83
+ 298 0
= 3230 116
imp 3231 83
all 3232
imp 3233 83
+ 116 8
= 3181 3235
imp 3236 83
all 3237
imp 3238 83
imp 110 3239
imp 3234 3240
+ 925 0
= 3242 297
imp 3243 83
all 3244
imp 3245 83
+ 1262 0
+ 297 8
= 3247 3248
imp 3249 83
all 3250
imp 3251 83
imp 97 3252
imp 3246 3253
all 3254
+ 3154 0
= 3256 101
imp 3257 83
all 3258
imp 3259 83
+ 3154 20
+ 3261 0
= 3262 124
imp 3263 83
all 3264
imp 3265 83
imp 97 3266
imp 3260 3267
all 3268
all 3269
spec 133 208 466
spec 3270 20 3271
spec 3255 8 3272
spec 3241 54 3273
mp 3229 3274 466
mp 446 3275 466
mp 3180 3225 3276
mp 450 3277 466
mp 3127 3175 3278
mp 454 3279 466
mp 489 3122 3280
mp 477 481 3281
intro 3282
mp 455 468 3283
intro 3284
= 494 1
= 0 124
imp 3286 3287
= 196 518
imp 3289 83
all 3290
imp 3291 83
= 10 518
imp 3293 83
all 3294
imp 3295 83
* 518 0
+ 3297 8
= 3298 122
imp 3299 83
all 3300
imp 3301 83
imp 3302 83
imp 3296 3303
imp 3304 83
imp 3292 3305
imp 3306 83
imp 3288 3307
imp 3308 83
= 518 1
= 0 122
imp 3310 3311
+ 423 54
= 196 3313
imp 3314 83
all 3315
imp 3316 83
= 10 3313
imp 3318 83
all 3319
imp 3320 83
* 3313 0
+ 3322 8
= 3323 495
imp 3324 83
all 3325
imp 3326 83
imp 3327 83
imp 3321 3328
imp 3329 83
imp 3317 3330
imp 3331 83
imp 3312 3332
imp 3333 83
= 11 495
imp 3335 83
all 3336
imp 3337 83
imp 3334 3338
= 0 495
imp 246 3340
= 382 519
imp 3342 83
all 3343
imp 3344 83
imp 3345 83
imp 291 3346
imp 3347 83
imp 278 3348
imp 3349 83
imp 3341 3350
imp 3351 83
= 11 519
imp 3353 83
all 3354
imp 3355 83
imp 3352 3356
all 3357
spec 400 124 466
spec 3358 494 3359
spec 3339 0 3360
mp 3309 3361 466
mp 450 3285 3362
intro 3363
= 8 54
imp 3286 3365
= 149 518
imp 3367 83
all 3368
imp 3369 83
+ 3297 20
= 3371 54
imp 3372 83
all 3373
imp 3374 83
imp 3375 83
imp 3370 3376
imp 3377 83
imp 3292 3378
imp 3379 83
imp 3366 3380
imp 3381 83
= 0 54
imp 3310 3383
= 3323 54
imp 3385 83
all 3386
imp 3387 83
imp 3388 83
imp 3321 3389
imp 3390 83
imp 3317 3391
imp 3392 83
imp 3384 3393
imp 3394 83
= 11 54
imp 3396 83
all 3397
imp 3398 83
imp 3395 3399
imp 246 3383
= 382 54
imp 3402 83
all 3403
imp 3404 83
imp 3405 83
imp 291 3406
imp 3407 83
imp 278 3408
imp 3409 83
imp 3401 3410
imp 3411 83
imp 3412 3399
all 3413
spec 400 54 466
spec 3414 494 3415
spec 3400 8 3416
mp 3382 3417 466
mp 446 3364 3418
intro 3419
intro 3420
intro 3421
intro 3422
intro 3423
gen 3424
gen 3425
gen 3426
gen 3427
gen 3428
intro 3429
* 618 8
+ 3431 297
* 423 8
+ 3433 116
+ 3432 3434
= 3435 0
* 424 0
+ 3437 426
+ 618 423
* 3439 8
+ 297 116
+ 3440 3441
= 3442 0
+ 70 426
+ 137 3441
+ 137 0
= 3445 3446
refl 3444
law 3448
subst 3447 426 8 466 3449
+ 64 3441
= 3442 3451
refl 3438
law 3453
subst 3452 424 20 466 3454
subst 3443 3444 382 3450 3455
* 0 297
* 0 423
+ 101 116
+ 3458 3459
+ 3457 3460
= 0 3442
+ 3457 3458
+ 3463 3459
* 8 423
* 8 618
+ 3465 3466
+ 3467 0
+ 3466 0
+ 3465 3469
= 3468 3470
* 20 618
+ 3472 8
+ 3473 0
+ 3472 11
= 3474 3475
all 3476
spec 26 3457 466
spec 3477 3458 3478
spec 3471 3459 3479
+ 3463 426
+ 3467 3441
= 3482 3468
+ 297 0
+ 0 297
= 3484 3485
spec 18 116 466
spec 3486 101 3487
refl 3481
law 3489
subst 3483 426 3459 3488 3490
+ 0 3441
= 3442 3492
= 3440 0
+ 297 423
* 3495 0
+ 423 618
* 3497 8
= 3498 0
+ 430 428
+ 3433 3431
= 3501 0
+ 3457 428
+ 3465 3431
+ 3465 0
= 3504 3505
* 618 0
* 0 618
= 3507 3508
spec 66 423 466
spec 3509 0 3510
refl 3503
law 3512
subst 3506 428 3458 3511 3513
+ 0 3431
= 3501 3515
= 428 3458
spec 66 297 466
spec 3517 0 3518
refl 3500
law 3520
subst 3516 430 3457 3519 3521
subst 3502 3503 3463 3514 3522
* 3497 0
+ 428 3507
= 3524 3525
+ 618 8
* 3527 0
+ 3507 59
= 3528 3529
all 3530
spec 80 297 466
spec 3531 423 3532
spec 3526 0 3533
subst 3499 3500 3463 3523 3534
= 3440 64
+ 618 0
+ 0 618
= 3537 3538
spec 18 423 466
spec 3539 297 3540
refl 3437
law 3542
subst 3536 424 3495 3541 3543
subst 3494 3496 3463 3535 3544
subst 3493 3437 3463 3545 3454
subst 3443 3481 3464 3491 3546
subst 3443 3464 3461 3480 3547
subst 3462 3438 3461 3548 3454
+ 3458 116
+ 3457 101
+ 3550 3551
+ 3466 297
+ 3465 116
+ 3553 3554
= 3555 0
+ 3457 3459
+ 3458 3557
+ 3466 3505
= 3559 3470
* 20 638
+ 3561 11
+ 3561 0
+ 8 3563
= 3562 3564
all 3565
spec 37 3458 466
spec 3566 3457 3567
spec 3560 3459 3568
+ 116 3551
+ 3458 3570
+ 297 3554
+ 3466 3572
= 3573 3469
= 3572 0
+ 3457 426
+ 3465 3441
= 3577 3505
refl 3576
law 3579
subst 3578 426 3459 3488 3580
+ 297 3505
+ 3465 3484
= 3582 3583
+ 423 11
+ 423 0
+ 8 3586
= 3585 3587
all 3588
spec 37 116 466
spec 3589 3457 3590
spec 3584 101 3591
subst 3575 3576 3557 3581 3592
refl 3571
law 3594
subst 3574 3570 3557 3593 3595
+ 3553 0
+ 3466 3484
= 3597 3598
+ 3561 8
+ 3600 0
= 3601 3562
all 3602
spec 26 3458 466
spec 3603 116 3604
spec 3599 3551 3605
subst 3556 3571 3558 3596 3606
subst 3556 3558 3461 3569 3607
+ 3550 431
+ 3553 3434
= 3610 3597
+ 0 116
= 3434 3612
refl 431
law 3614
subst 3613 430 3457 3519 3615
refl 3609
law 3617
subst 3611 431 3551 3616 3618
+ 0 3434
= 3435 3620
= 3432 3485
refl 429
law 3623
subst 3622 428 3458 3511 3624
refl 432
law 3626
subst 3621 429 3550 3625 3627
subst 3436 3609 3552 3619 3628
subst 3436 3552 3461 3608 3629
subst 3436 3461 3438 3549 3630
subst 3436 3438 382 3456 3631
intro 3632
intro 3633
gen 3634
gen 3635
gen 3636
gen 3637
gen 3638
gen 3639
gen 3640
mp 442 3430 3641
intro 3642
+ 565 8
= 0 3644
= 3644 0
spec 6 0 466
= 3644 16
refl 417
law 3649
subst 3648 416 1 1600 3650
subst 3646 5 0 3647 3651
subst 3645 417 0 3652 3650
subst 340 0 417 3653 466
intro 3654
gen 3655
gen 3656
gen 3657
mp 422 3643 3658
intro 3659
= 9 0
+ 0 54
spec 18 0 466
spec 17 54 3663
+ 8 54
= 0 3665
= 3665 0
s 2
s 1643
= 3669 173
refl 3668
law 3671
subst 3670 2 0 1706 3672
addS 0 1
law 3674
subst 3667 3668 173 3673 3675
refl 3662
law 3677
subst 3666 3662 173 3676 3678
subst 3661 3662 196 3664 3679
gen 3680
mp 415 3660 3681
intro 3682
= 426 0
+ 8 20
+ 20 101
= 3686 28
refl 3685
law 3688
subst 3687 20 0 466 3689
+ 0 101
= 426 3691
refl 406
law 3693
subst 3692 101 8 466 3694
subst 3684 3685 11 3690 3695
intro 3696
intro 3697
gen 3698
gen 3699
gen 3700
gen 3701
mp 413 3683 3702
intro 3703
imp 184 83
spec 293 0 466
spec 292 8 3706
mp 3705 3707 466
mp 166 466 3708
intro 3709
dne 3710
intro 3711
gen 3712
gen 3713
mp 405 3704 3714
intro 3715
imp 245 171
= 3446 116
imp 3718 83
imp 255 3719
imp 3720 83
imp 3721 83
all 3722
imp 3723 83
imp 251 3724
imp 3725 83
imp 3717 3726
imp 3727 83
imp 3728 83
all 3729
= 231 297
imp 3731 83
imp 230 3732
imp 3733 83
imp 3734 83
all 3735
imp 3736 83
imp 278 3737
imp 3738 83
imp 274 3739
imp 3740 83
imp 3741 83
all 3742
imp 3743 83
spec 286 20 466
spec 3744 8 3745
= 28 116
imp 3747 83
all 3748
imp 3749 83
+ 8 70
= 3751 101
spec 3748 70 466
+ 20 137
= 3754 0
= 8 101
imp 245 3756
= 149 101
imp 3758 83
all 3759
imp 3760 83
+ 354 20
= 3762 116
imp 3763 83
all 3764
imp 3765 83
imp 3766 83
imp 3761 3767
imp 3768 83
imp 251 3769
imp 3770 83
imp 3757 3771
imp 3772 83
= 101 1
imp 3774 246
= 196 116
imp 3776 83
all 3777
imp 3778 83
= 136 297
imp 3780 83
imp 332 3781
imp 3782 83
imp 3783 83
all 3784
imp 3785 83
imp 3779 3786
imp 3787 83
imp 3775 3788
imp 3789 83
= 0 116
imp 3774 3791
* 116 0
+ 3793 8
= 3794 297
imp 3795 83
all 3796
imp 3797 83
imp 3798 83
imp 255 3799
imp 3800 83
imp 3779 3801
imp 3802 83
imp 3792 3803
imp 3804 83
imp 3805 3718
imp 3790 3806
= 116 1
imp 3808 246
= 196 297
imp 3810 83
all 3811
imp 3812 83
= 10 423
imp 3814 83
all 3815
imp 3816 83
* 297 20
+ 3818 0
= 3819 423
imp 3820 83
imp 3817 3821
imp 3822 83
imp 3823 83
all 3824
imp 3825 83
imp 3813 3826
imp 3827 83
imp 3809 3828
imp 3829 83
= 0 297
imp 3808 3831
+ 430 8
= 3833 423
imp 3834 83
all 3835
imp 3836 83
imp 3837 83
imp 332 3838
imp 3839 83
imp 3813 3840
imp 3841 83
imp 3832 3842
imp 3843 83
imp 3844 335
imp 3830 3845
all 3846
= 257 618
imp 3848 83
imp 255 3849
imp 3850 83
imp 3851 83
all 3852
imp 3853 83
imp 251 3854
imp 3855 83
imp 247 3856
imp 3857 83
= 0 423
imp 245 3859
= 355 618
imp 3861 83
all 3862
imp 3863 83
imp 3864 83
imp 230 3865
imp 3866 83
imp 251 3867
imp 3868 83
imp 3860 3869
imp 3870 83
= 231 423
imp 3871 3872
imp 3858 3873
all 3874
all 3875
spec 378 101 466
spec 3876 20 3877
spec 3847 0 3878
spec 3807 8 3879
mp 3728 3880 466
mp 3773 3881 466
* 0 20
+ 3883 8
+ 137 20
= 0 3885
= 3885 45
* 0 101
= 354 3888
spec 66 20 466
spec 3889 0 3890
refl 382
law 3892
subst 3887 70 3883 3891 3893
subst 3886 382 3884 3894 3893
+ 8 3883
= 28 45
spec 18 8 466
spec 3897 3883 3898
= 3754 28
refl 3751
law 3901
subst 3900 70 3883 3891 3902
subst 3755 3896 3884 3899 3903
subst 3755 3884 382 3895 3904
subst 3755 382 101 3882 3905
mp 3752 3753 3906
intro 3907
mp 3750 466 3908
intro 3909
gen 3910
mp 3730 3746 3911
intro 3912
dne 3913
intro 3914
gen 3915
gen 3916
gen 3917
mp 401 3716 3918
intro 3919
imp 245 83
imp 3774 245
+ 323 0
= 3923 297
imp 3924 83
imp 332 3925
imp 3926 83
imp 3927 83
all 3928
imp 3929 83
imp 3779 3930
imp 3931 83
imp 3922 3932
imp 3933 83
imp 3805 261
imp 3934 3935
imp 3779 3936
imp 3844 338
imp 3830 3938
imp 3813 3939
all 3940
imp 3872 83
imp 230 3942
imp 3943 83
imp 3871 3944
imp 3858 3945
imp 251 3946
all 3947
all 3948
spec 372 101 466
spec 3949 20 3950
spec 3941 8 3951
spec 3937 0 3952
= 1 20
imp 3954 83
= 5 101
imp 3956 83
all 3957
imp 3958 83
imp 2175 83
imp 3960 200
imp 91 3961
spec 190 1 466
spec 3962 20 3963
spec 91 20 466
mp 3959 3964 3965
subst 171 1 20 466 3111
mp 245 466 3967
intro 3968
mp 3955 3966 3969
mp 251 3953 3970
mp 268 3971 466
mp 366 3972 466
mp 232 466 466
intro 3974
intro 3975
mp 234 3973 3976
intro 3977
dne 3978
mp 232 466 3979
intro 3980
+ 256 8
= 3982 0
mp 353 466 466
intro 3984
intro 3985
mp 365 466 3986
intro 3987
dne 3988
mp 245 3989 466
= 3982 16
= 256 0
= 256 3883
refl 69
law 3994
subst 3993 20 1 466 3995
subst 3992 564 1 1611 3996
refl 231
law 3998
subst 3991 69 1 3997 3999
subst 3983 5 0 3647 4000
subst 3983 0 101 3990 4001
mp 232 466 4002
intro 4003
mp 3921 3981 4004
intro 4005
dne 4006
intro 4007
intro 4008
gen 4009
gen 4010
gen 4011
gen 4012
mp 379 3920 4013
intro 4014
mp 265 466 466
intro 4016
intro 4017
mp 267 466 4018
intro 4019
dne 4020
mp 251 4021 466
= 149 116
imp 4023 83
all 4024
imp 4025 83
= 3982 116
imp 4027 83
imp 4026 4028
imp 4029 83
+ 3793 20
= 4031 297
imp 4032 83
all 4033
imp 4034 83
imp 4035 83
imp 4026 4036
imp 4037 83
imp 322 4033
imp 4039 83
* 297 116
+ 4041 0
= 4042 423
imp 4043 83
imp 3817 4044
imp 4045 83
= 8 20
imp 4047 83
imp 1256 4048
= 149 297
imp 4050 83
all 4051
imp 4052 83
+ 323 8
= 4054 297
imp 4055 83
imp 4053 4056
imp 4057 83
= 318 423
imp 4059 83
all 4060
imp 4061 83
+ 4041 20
= 4063 423
imp 4064 83
imp 4062 4065
imp 4066 83
* 297 8
+ 4068 0
= 4069 423
imp 4070 83
imp 3817 4071
imp 4072 83
imp 2850 341
imp 4074 83
imp 4073 4075
imp 4067 4076
= 296 618
imp 4078 83
all 4079
imp 4080 83
* 423 297
+ 4082 101
= 4083 618
imp 4084 83
imp 4081 4085
imp 4086 83
= 10 618
imp 4088 83
all 4089
imp 4090 83
+ 3433 0
= 4092 618
imp 4093 83
imp 4091 4094
imp 4095 83
imp 1256 83
imp 2855 4097
imp 4098 83
imp 4096 4099
imp 4087 4100
all 4101
= 318 638
imp 4103 83
all 4104
imp 4105 83
* 618 423
+ 4107 20
= 4108 638
imp 4109 83
imp 4106 4110
imp 4111 83
= 10 638
imp 4113 83
all 4114
imp 4115 83
+ 3431 0
= 4117 638
imp 4118 83
imp 4116 4119
imp 4120 83
imp 3061 341
imp 4122 83
imp 4121 4123
imp 4112 4124
all 4125
all 4126
v n9
= 318 4128
imp 4129 83
all 4130
imp 4131 83
* 638 101
+ 4133 20
= 4134 4128
imp 4135 83
imp 4132 4136
imp 4137 83
= 10 4128
imp 4139 83
all 4140
imp 4141 83
* 638 8
+ 4143 0
= 4144 4128
imp 4145 83
imp 4142 4146
imp 4147 83
imp 4148 343
imp 4138 4149
all 4150
all 4151
all 4152
v n10
= 324 4154
imp 4155 83
imp 322 4156
imp 4157 83
= 334 4154
imp 4159 83
imp 332 4160
imp 4161 83
imp 4162 343
imp 4158 4163
all 4164
all 4165
all 4166
all 4167
spec 350 297 466
spec 4168 116 4169
spec 4153 101 4170
spec 4127 8 4171
spec 4102 0 4172
spec 4077 20 4173
mp 4058 4174 466
mp 4040 4175 466
mp 4047 466 466
intro 4177
intro 4178
mp 4049 4176 4179
intro 4180
dne 4181
subst 4046 8 20 4182 466
intro 4183
mp 322 466 466
mp 4032 4185 466
intro 4186
mp 4040 4184 4187
mp 328 466 4188
intro 4189
gen 4190
mp 4034 466 4191
intro 4192
dne 4193
intro 4194
mp 4035 466 466
intro 4196
intro 4197
mp 4037 466 4198
intro 4199
dne 4200
mp 4035 4195 4201
intro 4202
mp 4026 466 466
intro 4204
intro 4205
mp 4037 466 4206
intro 4207
dne 4208
mp 4026 4203 4209
intro 4210
= 8 116
imp 3774 4212
imp 3779 4038
imp 4214 83
imp 4213 4215
mp 4214 466 466
intro 4217
intro 4218
mp 4216 466 4219
intro 4220
dne 4221
mp 3779 4222 466
mp 4038 4211 4223
intro 4224
mp 258 466 466
intro 4226
intro 4227
mp 260 466 4228
intro 4229
dne 4230
mp 258 4225 4231
intro 4232
mp 255 466 466
intro 4234
intro 4235
mp 260 466 4236
intro 4237
dne 4238
mp 255 4233 4239
intro 4240
mp 261 4241 466
mp 4030 466 4242
intro 4243
gen 4244
mp 263 4022 4245
intro 4246
dne 4247
intro 4248
intro 4249
intro 4250
gen 4251
gen 4252
gen 4253
gen 4254
mp 373 4015 4255
intro 4256
= 297 173
imp 4258 83
all 4259
spec 201 116 466
= 196 208
imp 4262 83
all 4263
imp 4264 83
= 196 295
imp 4266 83
all 4267
imp 4268 83
imp 459 200
imp 4269 4270
imp 97 200
imp 278 4272
all 4273
spec 114 54 466
spec 4274 148 4275
spec 4271 116 4276
imp 91 206
spec 155 1 466
spec 4278 20 4279
mp 3959 4280 3965
mp 4265 4277 4281
intro 4185
intro 4283
mp 327 466 4284
intro 4285
dne 4286
mp 322 4282 4287
mp 3813 4261 4288
= 116 20
imp 339 83
imp 4290 4291
imp 4292 83
= 296 9
imp 4294 83
all 4295
imp 4296 83
* 173 116
+ 4298 101
= 4299 423
imp 4300 83
imp 4297 4301
imp 4302 83
* 173 20
+ 4304 8
= 4305 423
imp 4306 83
imp 153 4307
imp 4308 83
= 102 297
imp 4310 83
all 4311
imp 4312 83
= 3484 101
imp 4314 83
all 4315
imp 4316 83
= 3586 8
imp 4318 83
all 4319
imp 4320 83
= 11 423
imp 4322 83
all 4323
imp 4324 83
imp 4325 1481
imp 4321 4326
spec 194 116 466
spec 4327 20 4328
= 318 148
imp 4330 83
all 4331
imp 4332 83
* 9 101
+ 4334 20
= 4335 618
+ 58 116
= 4337 618
imp 4338 464
imp 4336 4339
imp 4333 4340
= 296 208
imp 4342 83
all 4343
imp 4344 83
* 148 8
+ 4346 101
= 4347 638
* 148 0
+ 4349 297
= 4350 638
imp 4351 184
imp 4348 4352
imp 4345 4353
all 4354
= 3230 295
imp 4356 83
all 4357
imp 4358 83
* 208 8
+ 4360 116
= 4361 4128
+ 213 20
= 4363 4128
imp 4364 184
imp 4362 4365
imp 4359 4366
all 4367
all 4368
= 304 4154
= 307 4154
imp 4371 184
imp 4370 4372
imp 302 4373
all 4374
all 4375
all 4376
v n11
= 304 4378
= 307 4378
imp 4380 184
imp 4379 4381
imp 302 4382
all 4383
all 4384
all 4385
all 4386
spec 316 423 466
spec 4387 0 4388
spec 4377 8 4389
spec 4369 101 4390
spec 4355 20 4391
spec 4341 116 4392
mp 153 4393 466
mp 4306 4394 466
mp 4300 4395 466
mp 4317 4329 4396
= 3230 148
imp 4398 83
all 4399
imp 4400 83
* 9 297
+ 4402 116
= 4403 618
+ 58 20
= 4405 618
imp 4406 4325
imp 4404 4407
imp 4401 4408
= 3242 208
imp 4410 83
all 4411
imp 4412 83
+ 4346 297
= 4414 638
+ 4349 101
= 4416 638
imp 4417 184
imp 4415 4418
imp 4413 4419
all 4420
= 3256 295
imp 4422 83
all 4423
imp 4424 83
+ 4360 423
= 4426 4128
imp 4427 4365
imp 4425 4428
all 4429
all 4430
spec 4377 101 4389
spec 4431 8 4432
spec 4421 116 4433
spec 4409 20 4434
mp 4297 4435 466
mp 4300 4436 466
mp 4306 4437 466
mp 4313 4397 4438
mp 4290 466 4439
+ 4298 8
= 4299 4441
= 3612 45
imp 4443 4290
= 3485 16
imp 4445 2855
all 4446
spec 49 101 466
spec 4447 8 4448
spec 4444 4298 4449
= 4403 0
= 618 0
= 4335 4405
refl 116
law 4454
subst 3831 116 20 4439 4455
refl 4305
law 4457
subst 4453 20 116 4456 4458
= 0 4335
subst 4460 4305 423 466 4458
subst 4452 4305 4441 4459 4461
subst 4451 423 4441 4462 466
mp 4442 4450 4463
mp 339 4440 4464
intro 4465
intro 4466
mp 4306 466 466
intro 4468
intro 4469
mp 4308 466 4470
intro 4471
dne 4472
mp 4306 4467 4473
intro 4474
mp 153 466 466
intro 4476
intro 4477
mp 4308 466 4478
intro 4479
dne 4480
mp 153 4475 4481
intro 4482
+ 3888 20
= 4484 618
imp 4485 83
imp 454 4486
imp 4487 83
subst 4488 297 173 466 466
mp 4309 4483 4489
intro 4490
mp 4300 466 466
intro 4492
intro 4493
mp 4302 466 4494
intro 4495
dne 4496
mp 4300 4491 4497
intro 4498
mp 4297 466 466
intro 4500
intro 4501
mp 4302 466 4502
intro 4503
dne 4504
mp 4297 4499 4505
intro 4506
= 3230 8
imp 4508 83
all 4509
imp 4510 83
+ 3457 116
= 4512 618
imp 4513 83
imp 4511 4514
imp 4515 83
subst 4516 297 173 466 466
mp 4303 4507 4517
mp 4293 466 4518
intro 4519
gen 4520
mp 4260 4289 4521
intro 4522
dne 4523
intro 4524
intro 4525
gen 4526
gen 4527
gen 4528
gen 4529
gen 4530
gen 4531
mp 351 4257 4532
intro 4533
* 298 20
+ 4535 116
s 4536
+ 4537 0
= 4538 4536
imp 4539 83
all 4540
imp 4541 83
spec 161 304 466
* 298 8
+ 4544 101
+ 4545 0
= 4546 4536
imp 4547 83
all 4548
imp 4549 83
= 4538 4545
imp 4551 83
all 4552
imp 4553 83
* 925 101
+ 4555 297
s 4556
+ 4557 0
* 925 20
+ 4559 116
= 4558 4560
imp 4561 83
all 4562
imp 4563 83
+ 4560 0
= 4565 8
imp 4566 83
all 4567
imp 4568 83
= 4558 8
imp 4570 83
all 4571
imp 4572 83
imp 4569 4573
imp 4564 4574
* 3154 116
+ 4576 423
s 4577
+ 4578 0
= 4579 20
imp 4580 83
all 4581
imp 4582 83
= 4579 8
imp 4584 83
all 4585
imp 4586 83
imp 97 4587
imp 4583 4588
all 4589
s 304
spec 114 4591 466
spec 4590 307 4592
spec 4575 304 4593
+ 4535 298
+ 4595 0
= 4596 4545
imp 4597 83
all 4598
imp 4599 83
= 4538 4595
imp 4601 83
all 4602
imp 4603 83
+ 4555 925
= 4558 4605
imp 4606 83
all 4607
imp 4608 83
+ 4605 0
= 4610 8
imp 4611 83
all 4612
imp 4613 83
imp 4614 4573
imp 4609 4615
+ 303 295
spec 4590 4617 4592
spec 4616 307 4618
+ 4535 295
+ 4620 0
= 4621 4595
imp 4622 83
all 4623
imp 4624 83
= 4538 4620
imp 4626 83
all 4627
imp 4628 83
+ 4555 298
= 4558 4630
imp 4631 83
all 4632
imp 4633 83
+ 4630 0
= 4635 8
imp 4636 83
all 4637
imp 4638 83
imp 4639 4573
imp 4634 4640
+ 303 208
spec 4590 4642 4592
spec 4641 4617 4643
= 4591 4642
= 4537 0
imp 4646 4573
spec 99 4591 466
spec 4647 4642 4648
= 0 4620
addS 303 101
law 4651
refl 4642
law 4653
subst 4650 4642 4591 4652 4654
mp 4645 4649 4655
mp 4629 4644 4656
+ 4535 0
= 4658 4535
imp 4659 83
all 4660
imp 4661 83
+ 4555 0
= 4663 4555
imp 4664 83
all 4665
imp 4666 83
+ 4555 8
= 4635 4668
imp 4669 83
all 4670
imp 4671 83
imp 4511 4672
imp 4667 4673
+ 4576 0
= 4675 4576
imp 4676 83
all 4677
imp 4678 83
+ 4576 20
+ 4680 0
+ 4576 8
= 4681 4682
imp 4683 83
all 4684
imp 4685 83
imp 97 4686
imp 4679 4687
all 4688
s 638
* 4690 297
+ 4691 0
= 4692 101
imp 4693 83
all 4694
imp 4695 83
+ 4691 20
+ 4697 0
= 4698 124
imp 4699 83
all 4700
imp 4701 83
imp 97 4702
imp 4696 4703
all 4704
all 4705
spec 133 303 466
spec 4706 303 4707
spec 4689 208 4708
spec 4674 295 4709
spec 86 303 466
mp 4662 4710 4711
mp 302 4712 466
mp 4625 4657 4713
mp 4604 4619 4714
+ 4544 0
= 4716 4545
imp 4717 83
all 4718
imp 4719 83
= 4596 4544
imp 4721 83
all 4722
imp 4723 83
= 4610 4559
imp 4725 83
all 4726
imp 4727 83
+ 4559 0
= 4729 8
imp 4730 83
all 4731
imp 4732 83
imp 4733 4614
imp 4728 4734
+ 4576 3154
+ 4736 0
= 4737 20
imp 4738 83
all 4739
imp 4740 83
= 4737 8
imp 4742 83
all 4743
imp 4744 83
imp 97 4745
imp 4741 4746
all 4747
spec 114 4617 466
spec 4748 306 4749
spec 4735 307 4750
* 298 148
+ 4752 0
= 4753 4544
imp 4754 83
all 4755
imp 4756 83
= 4596 4752
imp 4758 83
all 4759
imp 4760 83
* 925 208
= 4610 4762
imp 4763 83
all 4764
imp 4765 83
+ 4762 0
= 4767 8
imp 4768 83
all 4769
imp 4770 83
imp 4771 4614
imp 4766 4772
* 295 9
spec 4748 4774 4749
spec 4773 306 4775
= 4617 4774
= 4595 0
imp 4778 4614
spec 99 4617 466
spec 4779 4774 4780
= 0 4752
mulS 295 8
law 4783
refl 4774
law 4785
subst 4782 4774 4617 4784 4786
mp 4777 4781 4787
mp 4761 4776 4788
= 3230 298
imp 4790 83
all 4791
imp 4792 83
= 3242 925
imp 4794 83
all 4795
imp 4796 83
* 925 8
= 4767 4798
imp 4799 83
all 4800
imp 4801 83
imp 454 4802
imp 4797 4803
= 3256 3154
imp 4805 83
all 4806
imp 4807 83
* 3154 20
+ 4809 0
* 3154 8
= 4810 4811
imp 4812 83
all 4813
imp 4814 83
imp 97 4815
imp 4808 4816
all 4817
+ 4690 0
= 4819 101
imp 4820 83
all 4821
imp 4822 83
* 4690 20
+ 4824 0
= 4825 137
imp 4826 83
all 4827
imp 4828 83
imp 97 4829
imp 4823 4830
all 4831
all 4832
spec 146 295 466
spec 4833 295 4834
spec 4818 9 4835
spec 4804 0 4836
spec 86 295 466
mp 4793 4837 4838
mp 166 4839 466
mp 4757 4789 4840
mp 4724 4751 4841
= 307 307
spec 4718 20 466
refl 307
law 4845
mp 4843 4844 4846
intro 4847
mp 4720 4842 4848
mp 4600 4715 4849
mp 4554 4594 4850
= 307 304
= 4545 0
imp 4853 4569
spec 99 307 466
spec 4854 304 4855
= 0 4536
refl 304
law 4858
subst 4857 304 297 466 4859
subst 4853 297 304 4860 466
mp 4852 4856 4861
mp 4550 4851 4862
mp 4542 4543 4863
intro 4864
mp 166 4865 3708
intro 4866
dne 4867
intro 4868
intro 4869
intro 4870
gen 4871
gen 4872
gen 4873
gen 4874
gen 4875
gen 4876
mp 317 4534 4877
intro 4878
= 0 8
imp 4880 83
spec 190 0 466
spec 189 8 4882
imp 110 83
imp 4884 397
spec 186 8 466
spec 4885 0 4886
mp 180 4887 466
mp 184 4883 4888
imp 340 110
spec 99 8 466
spec 4890 0 4891
refl 0
law 4893
subst 4880 0 8 466 4894
mp 93 4892 4895
mp 97 466 4896
intro 4897
mp 4881 4889 4898
intro 4899
gen 4900
gen 4901
mp 294 4879 4902
intro 4903
= 231 116
imp 4905 83
imp 230 4906
imp 4907 83
imp 4908 83
all 4909
imp 4910 83
imp 4911 83
all 4912
imp 4913 83
imp 200 4914
spec 243 8 466
spec 4915 0 4916
spec 3962 0 3963
spec 91 0 466
mp 91 4918 4919
subst 171 1 0 466 3111
mp 171 466 4921
intro 4922
mp 3960 4920 4923
mp 200 4917 4924
imp 3730 83
imp 3774 171
imp 338 83
all 4928
imp 4929 83
imp 3779 4930
imp 4931 83
imp 4927 4932
imp 4933 83
imp 4934 83
all 4935
imp 4936 83
spec 4935 8 466
imp 261 3934
imp 338 3830
all 4940
imp 3944 3858
all 4942
all 4943
spec 272 101 466
spec 4944 20 4945
spec 4941 8 4946
spec 4939 0 4947
mp 235 4948 466
mp 268 4938 4949
intro 4950
mp 4937 466 4951
intro 4952
gen 4953
mp 237 466 4954
intro 4955
dne 4956
mp 4926 466 4957
intro 4958
gen 4959
mp 240 4925 4960
intro 4961
dne 4962
mp 285 466 4963
intro 4964
imp 171 3105
* 8 1
+ 4967 0
= 4968 20
imp 4969 83
imp 291 4970
imp 4971 83
imp 4972 83
all 4973
imp 4974 83
imp 200 4975
imp 4976 83
imp 4966 4977
imp 4978 83
spec 283 1 466
intro 3111
mp 4966 466 4981
imp 200 3960
spec 169 1 466
spec 4983 0 4984
mp 200 4985 466
subst 4880 0 1 466 4894
mp 2175 4986 4987
intro 4988
dne 4989
intro 4990
mp 4976 4982 4991
intro 4992
mp 4979 4980 4993
intro 4994
mp 285 466 4995
intro 4996
mp 172 4965 4997
intro 4998
dne 4999
gen 5000
gen 5001
mp 287 4904 5002
intro 5003
spec 4983 20 4984
= 196 148
imp 5006 83
all 5007
imp 5008 83
imp 166 200
imp 5009 5010
spec 4274 173 4275
spec 5011 20 5012
spec 4278 0 4279
mp 91 5014 4919
mp 206 5013 5015
mp 230 466 466
intro 5017
intro 5018
mp 234 466 5019
intro 5020
dne 5021
mp 230 5016 5022
mp 251 5005 5023
refl 20
law 5025
subst 352 20 1 466 5026
mp 3954 5024 5027
intro 5028
dne 5029
intro 5030
mp 247 466 5031
spec 262 0 466
mp 235 5033 466
intro 5034
intro 5035
mp 265 5032 5036
intro 5037
intro 5038
gen 5039
gen 5040
gen 5041
gen 5042
mp 273 5004 5043
intro 5044
spec 201 0 466
mp 200 5046 466
imp 3724 83
all 5048
imp 5049 83
imp 3737 83
all 5051
imp 5052 83
refl 8
law 5054
subst 380 8 173 466 5055
= 10 148
imp 5057 83
all 5058
imp 5059 83
+ 4349 8
= 5061 116
imp 5062 83
all 5063
imp 5064 83
imp 5065 83
imp 5060 5066
imp 5067 83
imp 5068 83
all 5069
spec 225 0 466
spec 224 20 5071
= 10 295
imp 5073 83
all 5074
imp 5075 83
+ 4360 0
= 5077 297
imp 5078 83
imp 5076 5079
imp 5080 83
imp 5081 83
all 5082
imp 5083 83
imp 5084 83
all 5085
imp 5086 83
= 10 298
imp 5088 83
all 5089
imp 5090 83
+ 303 0
= 5092 423
imp 5093 83
imp 5091 5094
imp 5095 83
imp 5096 83
all 5097
imp 5098 83
imp 5099 83
all 5100
imp 5101 83
spec 5100 0 466
= 149 208
imp 5104 83
all 5105
imp 5106 83
imp 5107 5063
imp 5108 83
spec 5082 8 466
mp 5107 466 466
mp 5062 5111 466
intro 5112
mp 5109 5110 5113
intro 5114
mp 5084 5103 5115
intro 5116
mp 5102 466 5117
intro 5118
gen 5119
mp 5064 466 5120
intro 5121
dne 5122
intro 5123
mp 5065 466 466
intro 5125
intro 5126
mp 5067 466 5127
intro 5128
dne 5129
mp 5065 5124 5130
intro 5131
mp 5060 466 466
intro 5133
intro 5134
mp 5067 466 5135
intro 5136
dne 5137
mp 5060 5132 5138
intro 5139
mp 5068 5140 466
mp 5087 466 5141
intro 5142
gen 5143
mp 5070 5072 5144
intro 5145
dne 5146
subst 5053 173 8 5056 5147
mp 5050 466 5148
intro 5149
gen 5150
mp 176 5047 5151
intro 5152
dne 5153
intro 5154
gen 5155
gen 5156
mp 244 5045 5157
intro 5158
= 214 148
imp 5160 83
all 5161
imp 5162 83
imp 5163 83
imp 212 5164
imp 5165 83
imp 5166 83
all 5167
imp 5168 83
imp 224 5169
all 5170
= 5061 1
imp 5172 83
all 5173
imp 5174 83
imp 5175 83
imp 5060 5176
imp 5177 83
imp 5178 83
all 5179
imp 5180 83
ind 224
+ 58 1
= 5183 1
imp 5184 83
all 5185
imp 5186 83
imp 5187 83
imp 206 5188
imp 5189 83
spec 5179 1 466
spec 206 0 466
mp 206 466 5192
* 173 1
+ 5194 1
= 5195 1
spec 5185 1 466
* 9 1
+ 5198 1
= 5199 0
mul0 173
law 5201
add0 5194
law 5203
subst 5200 5194 1 5202 5204
mp 5196 5197 5205
intro 5206
mp 5187 5193 5207
intro 5208
mp 5190 5191 5209
intro 5210
mp 5181 5182 5211
+ 306 8
= 5213 208
imp 5214 83
all 5215
imp 5216 83
imp 5217 83
imp 5076 5218
imp 5219 83
imp 5220 83
all 5221
imp 5222 83
mp 218 466 466
intro 5224
intro 5225
mp 220 466 5226
intro 5227
dne 5228
* 298 0
+ 5230 8
= 5231 295
imp 5232 83
all 5233
imp 5234 83
imp 5235 83
imp 5091 5236
imp 5237 83
imp 5238 83
all 5239
imp 5240 83
= 9 208
imp 5242 83
s 148
+ 5244 0
= 5245 295
imp 5246 83
all 5247
imp 5248 83
+ 306 148
= 5250 208
imp 5251 83
all 5252
imp 5253 83
imp 5254 83
imp 5249 5255
imp 5256 83
spec 5239 9 466
= 149 295
imp 5259 83
all 5260
imp 5261 83
= 148 0
imp 5263 83
s 208
+ 5265 0
= 5266 8
imp 5267 83
all 5268
imp 5269 83
imp 5264 5270
imp 454 5271
spec 190 9 466
spec 5272 208 5273
mp 5262 5274 466
mp 5243 5275 466
mp 5249 466 5276
+ 213 9
= 5278 148
spec 5252 0 466
+ 303 148
= 5281 0
s 214
+ 303 20
s 5284
= 5285 173
refl 5283
law 5287
subst 5286 214 20 466 5288
addS 213 8
law 5290
subst 5282 5283 148 5289 5291
mp 5279 5280 5292
intro 5293
mp 5254 5277 5294
intro 5295
mp 5257 5258 5296
intro 5297
mp 5241 466 5298
intro 5299
+ 306 1
= 5301 208
imp 5302 83
all 5303
imp 5304 83
imp 5305 83
imp 4269 5306
imp 5307 83
spec 5239 1 466
spec 206 101 466
mp 4269 466 5310
* 208 173
+ 5312 1
= 5313 148
spec 5303 173 466
+ 4774 1
= 5316 0
+ 213 208
= 4617 0
+ 64 0
+ 64 148
= 5320 5321
= 0 295
= 0 148
refl 9
law 5325
subst 5324 9 208 466 5326
refl 208
law 5328
subst 5323 208 9 5327 5329
+ 58 9
refl 5331
law 5332
subst 5322 9 208 5330 5333
subst 5319 5278 148 5292 5334
mulS 208 0
law 5336
add0 5312
law 5338
subst 5317 5312 5318 5337 5339
subst 5317 5318 148 5335 5340
mp 5314 5315 5341
intro 5342
mp 5305 5311 5343
intro 5344
mp 5308 5309 5345
intro 5346
mp 5241 466 5347
intro 5348
mp 5243 5300 5349
intro 5350
dne 5351
mp 5241 466 5352
intro 5353
gen 5354
mp 217 5229 5355
intro 5356
dne 5357
intro 5358
mp 212 466 466
intro 5360
intro 5361
mp 220 466 5362
intro 5363
dne 5364
mp 212 5359 5365
mp 5223 466 5366
intro 5367
gen 5368
mp 223 466 5369
intro 5370
dne 5371
intro 5372
gen 5373
mp 5171 5212 5374
gen 5375
mp 226 5159 5376
intro 5377
gen 5015
mp 207 5378 5379
intro 5380
spec 178 0 466
mp 172 5382 4989
intro 5383
gen 5384
mp 202 5381 5385
intro 5386
= 149 20
imp 5388 83
all 5389
imp 5390 83
spec 161 8 466
= 318 20
imp 5393 83
all 5394
imp 5395 83
imp 97 454
imp 5396 5397
= 296 20
imp 5399 83
all 5400
imp 5401 83
imp 97 459
imp 5402 5403
all 5404
spec 114 9 466
spec 5405 0 5406
spec 5398 8 5407
imp 341 454
imp 110 5409
spec 190 8 466
spec 5410 0 5411
mp 97 5412 466
mp 167 5413 466
mp 166 5408 5414
mp 184 5415 466
mp 5391 5392 5416
intro 5417
dne 5418
intro 5419
intro 5420
gen 5421
gen 5422
mp 195 5387 5423
intro 5424
mp 172 5382 466
spec 3227 0 466
+ 295 8
= 5428 0
refl 124
law 5430
subst 3311 124 20 466 5431
subst 352 20 124 5432 5026
= 5428 117
+ 54 3691
+ 101 173
+ 116 9
= 0 5437
= 5437 0
+ 101 196
+ 54 8
+ 116 5441
= 5442 0
+ 54 102
+ 54 3235
= 5445 196
= 117 3612
spec 18 101 466
spec 5447 0 5448
refl 5444
law 5450
subst 5446 102 3691 5449 5451
+ 116 196
+ 54 117
= 5453 5454
+ 297 11
+ 8 3484
= 5456 5457
all 5458
spec 37 101 466
spec 5459 54 5460
spec 5455 0 5461
subst 5443 5444 5435 5452 5462
= 5437 117
refl 5436
law 5465
subst 5464 173 196 3680 5466
subst 5439 5440 5435 5463 5467
subst 5438 5436 5435 5468 5466
+ 871 0
+ 1272 8
= 5471 0
+ 1272 0
= 5473 5454
+ 5441 0
+ 54 11
= 5475 5476
all 5477
spec 26 54 466
spec 5478 101 5479
spec 5474 0 5480
subst 5472 5444 5435 5452 5481
= 5428 16
spec 5447 54 5448
= 0 494
= 494 0
s 1569
+ 116 1
s 5488
= 5489 173
refl 5487
law 5491
subst 5490 1569 101 1571 5492
addS 101 1
law 5494
subst 5486 5487 208 5493 5495
refl 469
law 5497
subst 5485 469 208 5496 5498
subst 920 469 871 5484 5499
refl 318
law 5501
subst 5483 208 871 5500 5502
subst 5429 5470 5435 5482 5503
subst 5429 5435 5436 5469 5504
subst 5434 173 8 5056 5505
subst 5429 124 20 5433 5506
mp 5393 5427 5507
intro 5508
mp 3229 466 5509
intro 5510
gen 5511
mp 176 5426 5512
intro 5513
dne 5514
mp 5396 466 5515
intro 5516
= 101 102
= 0 1569
refl 1907
law 5520
subst 5519 1907 20 1909 5521
subst 5518 1 0 4987 5522
subst 1256 28 8 466 5523
mp 40 466 5524
intro 5525
dne 5526
mp 5396 466 5527
intro 5528
mp 172 5517 5529
intro 5530
dne 5531
mp 5396 466 5532
intro 5533
gen 5534
mp 96 466 5535
intro 5536
dne 5537
intro 5538
intro 5539
gen 5540
gen 5541
mp 191 5425 5542
intro 5543
= 11 148
imp 5545 83
all 5546
imp 5547 83
imp 402 5548
all 5549
imp 186 5550
all 5551
imp 91 83
= 11 1
imp 5554 83
all 5555
imp 5556 83
imp 5553 5557
all 5558
ind 186
mp 91 466 4919
intro 5561
dne 5562
intro 5563
gen 5564
mp 5559 5560 5565
= 28 208
imp 5567 83
all 5568
imp 5569 83
= 11 295
imp 5571 83
all 5572
imp 5573 83
spec 155 0 466
spec 154 20 5575
= 117 8
imp 5577 83
all 5578
imp 5579 83
imp 5580 83
imp 5581 464
spec 5582 0 466
imp 5580 4297
spec 155 20 466
spec 5584 0 5585
mp 110 5586 466
subst 459 173 8 5056 5587
mp 5396 466 5588
intro 5589
mp 4884 5583 5590
mp 397 5576 5591
subst 5574 173 8 5056 5592
mp 5570 466 5593
intro 5594
gen 5595
mp 176 5426 5596
intro 5597
dne 5598
mp 5548 466 5599
intro 5600
= 11 208
imp 5602 83
all 5603
imp 5604 83
spec 91 9 466
subst 5605 1 0 4987 5606
mp 5548 466 5607
intro 5608
mp 172 5601 5609
intro 5610
dne 5611
intro 5612
gen 5613
intro 5614
gen 5615
mp 5552 5566 5616
mp 187 5544 5617
intro 5618
= 173 1
imp 5620 83
= 9 173
imp 5622 83
all 5623
imp 5624 83
imp 5621 5625
imp 178 5626
all 5627
imp 3105 83
= 1 173
imp 5630 83
all 5631
imp 5632 83
imp 5629 5633
ind 178
mp 3105 466 3111
intro 5636
dne 5637
intro 5638
mp 5634 5635 5639
= 173 173
spec 5623 0 466
refl 173
law 5643
mp 5641 5642 5644
intro 5645
intro 5646
intro 5647
gen 5648
mp 5628 5640 5649
mp 179 5619 5650
intro 5651
mp 166 5408 466
spec 99 0 466
spec 98 8 5654
subst 380 8 0 466 5055
mp 4880 5655 5656
mp 184 5653 5657
mp 5391 5392 5658
intro 5659
intro 5660
gen 5661
gen 5662
mp 170 5652 5663
intro 5664
nz 0
law 5666
+ 8 173
= 5668 1643
+ 0 9
= 5670 2
= 9 1
imp 5671 5672
+ 0 148
= 5674 16
= 148 8
imp 5675 5676
all 5677
spec 49 173 466
spec 5678 1 5679
spec 5673 8 5680
+ 20 9
= 5682 0
+ 148 8
= 5684 0
= 0 1907
refl 1643
law 5687
subst 5686 1643 8 1645 5688
subst 5685 8 1643 5689 466
+ 54 16
= 0 5684
+ 1486 8
= 5693 0
+ 54 21
= 5695 196
spec 3897 0 3898
refl 5476
law 5698
subst 5696 11 16 5697 5699
+ 1486 0
+ 54 28
= 5701 5702
spec 5478 8 5479
spec 5703 0 5704
subst 5694 5476 5691 5700 5705
= 5684 16
spec 3897 54 3898
= 0 478
= 478 0
s 1907
= 5711 173
refl 3669
law 5713
subst 5712 1643 8 1645 5714
addS 8 1
law 5716
subst 5710 3669 9 5715 5717
refl 3665
law 5719
subst 5709 3665 9 5718 5720
subst 5263 3665 5441 5708 5721
refl 10
law 5723
subst 5707 9 5441 5722 5724
subst 5685 5475 5691 5706 5725
subst 5692 10 5691 5726 5724
+ 8 196
+ 20 5441
= 5729 0
+ 20 196
= 5731 5702
+ 101 11
+ 8 102
= 5733 5734
all 5735
spec 37 8 466
spec 5736 54 5737
spec 5732 0 5738
subst 5730 5476 5691 5700 5739
= 5682 28
refl 5668
law 5742
subst 5741 173 196 3680 5743
subst 5683 5728 5691 5740 5744
subst 5683 5691 10 5727 5745
subst 5683 10 1643 5690 5746
mp 5669 5681 5747
mp 5620 5667 5748
mp 83 466 5749
intro 5750
gen 5751
mp 159 466 5752
intro 5753
dne 5754
intro 5755
gen 5756
mp 162 5665 5757
intro 5758
spec 4331 0 466
= 535 173
refl 28
law 5762
subst 3287 28 8 466 5763
subst 380 8 28 5764 5055
= 535 0
+ 54 45
s 28
s 124
= 0 5769
= 5769 0
+ 45 54
+ 8 101
+ 5773 54
= 5774 0
+ 0 1486
= 5728 5476
spec 37 0 466
spec 36 54 5778
spec 5777 20 5779
+ 0 478
+ 8 469
= 5782 11
= 102 3691
spec 18 20 466
spec 5784 54 5785
refl 5781
law 5787
subst 5783 478 1486 5786 5788
+ 5773 0
= 5790 5734
spec 26 0 466
spec 25 20 5792
spec 5791 54 5793
subst 5775 5781 5776 5789 5794
subst 5775 5776 5767 5780 5795
s 45
= 0 5774
+ 45 1
s 5799
+ 5773 1
s 5801
= 5802 173
add0 45
law 5804
refl 5800
law 5806
subst 5803 5799 45 5805 5807
addS 45 1
law 5809
subst 5775 5800 5797 5808 5810
refl 5772
law 5812
subst 5798 5772 5797 5811 5813
= 5769 173
spec 5784 0 5785
refl 5768
law 5817
subst 5815 28 45 5816 5818
subst 5771 5797 5772 5814 5819
subst 5771 5772 5767 5796 5820
subst 5770 5768 5767 5821 5818
+ 871 8
= 5823 0
+ 54 124
= 5825 196
refl 5702
law 5827
subst 5826 28 45 5816 5828
= 5470 5444
spec 5478 20 5479
spec 5830 0 5831
subst 5824 5702 5767 5829 5832
= 535 16
= 0 469
= 5487 173
refl 5711
law 5837
subst 5836 1907 20 1909 5838
addS 20 1
law 5840
subst 2650 5711 148 5839 5841
refl 478
law 5843
subst 5835 478 148 5842 5844
subst 914 478 1486 5786 5845
refl 149
law 5847
subst 5834 148 1486 5846 5848
subst 5766 5701 5767 5833 5849
subst 5766 5767 5768 5822 5850
subst 5761 28 8 5765 5851
mp 150 5760 5852
intro 5853
mp 4333 466 5854
intro 5855
gen 5856
mp 96 466 5857
intro 5858
dne 5859
intro 5860
gen 5861
gen 5862
mp 156 5759 5863
intro 5864
* 297 101
+ 5866 0
= 5867 135
imp 5868 83
all 5869
imp 5870 83
* 423 116
+ 5872 0
= 5873 5866
imp 5874 83
all 5875
imp 5876 83
* 8 101
+ 5878 3793
+ 5866 5879
= 5880 135
spec 5875 5879 466
* 20 116
+ 5883 64
+ 5872 5884
= 5885 3888
= 0 3062
refl 3248
law 5888
subst 5887 3248 116 466 5889
subst 3831 116 3248 5890 4455
* 3062 8
+ 5883 5892
+ 5872 5893
* 3062 0
= 5894 5895
= 0 3235
refl 102
law 5898
subst 5897 102 20 466 5899
subst 352 20 102 5900 5026
= 5894 0
* 101 297
+ 5878 5903
+ 3457 5904
+ 64 5905
* 3248 102
* 3062 3235
= 0 5908
= 5908 0
+ 8 297
* 5911 3691
+ 20 423
+ 8 116
* 5913 5914
= 5915 0
+ 64 5878
+ 3457 5903
+ 5917 5918
* 8 20
+ 5920 5883
* 116 423
+ 3465 5922
+ 5921 5923
= 5924 0
+ 5878 5918
+ 64 5926
+ 5883 5923
+ 5920 5928
+ 5920 0
= 5929 5930
+ 5883 3505
+ 5883 0
+ 3465 5933
= 5932 5934
+ 5903 11
+ 5903 0
+ 8 5937
= 5936 5938
all 5939
spec 37 5878 466
spec 5940 3457 5941
spec 5935 5903 5942
refl 5927
law 5944
subst 5931 5926 5905 5943 5945
+ 5921 0
+ 5920 5933
= 5947 5948
* 20 101
+ 5950 8
+ 5951 0
+ 5950 11
= 5952 5953
all 5954
spec 26 64 466
spec 5955 5878 5956
spec 5949 5918 5957
subst 5925 5927 5906 5946 5958
* 8 3691
* 297 3691
+ 5960 5961
* 20 5914
* 423 5914
+ 5963 5964
= 5965 0
+ 5917 5961
+ 5921 5964
= 5968 5947
= 5964 0
+ 430 5866
+ 3433 5872
= 5972 0
+ 3457 5866
+ 3465 5872
= 5975 3505
spec 3517 101 3518
refl 5974
law 5978
subst 5976 5866 5903 5977 5979
+ 0 5872
= 5972 5981
refl 5971
law 5983
subst 5982 430 3457 3519 5984
subst 5973 5974 5918 5980 5985
* 423 11
+ 3433 428
= 5987 5988
* 618 11
+ 3431 3507
= 5990 5991
all 5992
spec 74 297 466
spec 5993 0 5994
spec 5989 101 5995
subst 5970 5971 5918 5986 5996
refl 5967
law 5998
subst 5969 5961 5918 5997 5999
+ 0 5964
= 5965 6001
= 5963 0
+ 59 5878
+ 69 5883
+ 0 5883
= 6005 6006
= 70 3883
spec 66 8 466
spec 6008 0 6009
refl 6004
law 6011
subst 6007 59 64 6010 6012
* 101 11
+ 137 354
= 6014 6015
all 6016
spec 74 8 466
spec 6017 0 6018
spec 72 101 6019
subst 6003 6004 5917 6013 6020
refl 5962
law 6022
subst 6002 5960 5917 6021 6023
subst 5966 5967 5919 6000 6024
* 5913 0
+ 70 428
= 6026 6027
* 124 0
+ 354 59
= 6029 6030
all 6031
spec 80 8 466
spec 6032 297 6033
spec 6028 3691 6034
subst 5916 5962 5919 6025 6035
subst 5916 5919 5906 5959 6036
* 5911 102
* 5913 3235
= 6039 6026
refl 6038
law 6041
subst 6040 102 3691 5449 6042
* 0 3235
= 5908 6044
+ 0 423
= 3586 6046
spec 18 297 466
spec 6047 8 6048
refl 5907
law 6050
subst 6045 3248 5911 6049 6051
subst 5910 6038 5912 6043 6052
subst 5910 5912 5906 6037 6053
subst 5909 5907 5906 6054 6051
+ 3457 5878
+ 64 6056
+ 5903 6057
+ 3465 5883
+ 5920 6059
+ 5922 6060
= 6061 0
+ 5903 6056
+ 64 6063
+ 5922 6059
+ 5920 6065
= 6066 5930
= 6065 0
+ 5903 5878
+ 3457 6069
+ 5922 5883
+ 3465 6071
= 6072 3505
+ 5922 0
+ 0 5922
= 6074 6075
spec 18 5903 466
spec 6076 5878 6077
refl 6070
law 6079
subst 6073 6069 5904 6078 6080
+ 5922 3505
+ 3465 6074
= 6082 6083
* 297 618
+ 6085 11
+ 6085 0
+ 8 6087
= 6086 6088
all 6089
spec 37 5903 466
spec 6090 3457 6091
spec 6084 5878 6092
subst 6068 6070 5905 6081 6093
refl 6064
law 6095
subst 6067 6063 5905 6094 6096
+ 5922 5930
+ 5920 6074
= 6098 6099
spec 6090 64 6091
spec 6100 6056 6101
subst 6062 6064 5906 6097 6102
* 3248 0
+ 5878 6104
+ 5903 6105
+ 5922 5893
= 6107 6074
= 5893 0
+ 64 3457
+ 5878 6110
+ 5920 3465
+ 5883 6112
= 6113 0
+ 5878 3457
+ 64 6115
+ 5883 3465
+ 5920 6117
= 6118 5930
= 5933 6006
spec 18 5878 466
spec 6120 3457 6121
refl 6116
law 6123
subst 6119 6115 6056 6122 6124
+ 5883 5930
= 6126 5948
spec 5940 64 5941
spec 6127 3457 6128
subst 6114 6116 6057 6125 6129
= 5893 5933
= 5892 0
* 5911 0
* 5913 8
= 6134 0
+ 59 430
+ 69 3433
= 6137 0
+ 64 430
+ 5920 3433
= 6140 5930
refl 6139
law 6142
subst 6141 430 3457 3519 6143
+ 0 3433
= 6137 6145
refl 6136
law 6147
subst 6146 59 64 6010 6148
subst 6138 6139 6110 6144 6149
spec 6028 0 6034
subst 6135 6136 6110 6150 6151
= 5892 64
refl 6104
law 6154
subst 6153 3248 5911 6049 6155
subst 6132 6133 6110 6152 6156
refl 6105
law 6158
subst 6131 6104 6110 6157 6159
subst 6109 6111 6057 6130 6160
refl 6106
law 6162
subst 6108 6105 6057 6161 6163
+ 0 5893
= 5894 6165
+ 5866 6105
refl 6167
law 6168
subst 6166 5866 5903 5977 6169
subst 5902 6106 6058 6164 6170
subst 5902 6058 5906 6103 6171
subst 5902 5906 5907 6055 6172
subst 5896 102 20 5901 6173
subst 5886 3248 116 5891 6174
mp 5881 5882 6175
intro 6176
mp 5877 466 6177
intro 6178
gen 6179
mp 105 466 6180
intro 6181
dne 6182
mp 5871 466 6183
intro 6184
gen 6185
mp 120 466 6186
intro 6187
dne 6188
intro 6189
intro 6190
gen 6191
gen 6192
gen 6193
gen 6194
mp 147 5865 6195
intro 6196
+ 495 0
= 6198 122
imp 6199 83
all 6200
imp 6201 83
+ 519 0
= 6203 495
imp 6204 83
all 6205
imp 6206 83
+ 495 11
= 6208 122
spec 6205 11 466
+ 519 21
= 6211 3691
+ 3062 0
= 6211 6213
= 6211 0
+ 101 297
+ 8 6216
+ 0 6217
+ 3248 102
+ 3062 3235
= 0 6220
= 6220 0
+ 5911 3691
+ 5913 5914
= 6224 0
+ 0 6216
+ 8 6226
spec 5736 0 5737
spec 35 6216 6228
+ 297 3691
+ 8 6230
+ 423 5914
+ 20 6232
= 6233 28
= 6232 0
+ 0 495
+ 8 519
= 6237 11
spec 6047 101 6048
refl 6236
law 6240
subst 6238 495 6216 6239 6241
+ 618 11
+ 8 3537
= 6243 6244
all 6245
spec 37 297 466
spec 6246 0 6247
spec 3588 101 6248
subst 6235 6236 6226 6242 6249
refl 6231
law 6251
subst 6234 6230 6226 6250 6252
+ 5913 0
+ 20 3586
= 6254 6255
+ 124 0
= 6257 5733
all 6258
spec 26 8 466
spec 6259 297 6260
spec 6256 3691 6261
subst 6225 6231 6227 6253 6262
subst 6225 6227 6218 6229 6263
+ 5911 102
+ 5913 3235
= 6266 6254
refl 6265
law 6268
subst 6267 102 3691 5449 6269
+ 0 3235
= 6220 6271
refl 6219
law 6273
subst 6272 3248 5911 6049 6274
subst 6222 6265 6223 6270 6275
subst 6222 6223 6218 6264 6276
subst 6221 6219 6218 6277 6274
+ 6216 16
+ 116 423
+ 6280 3685
= 6281 0
+ 0 5911
+ 101 6283
+ 8 5913
+ 116 6285
= 6286 0
+ 101 5911
+ 0 6288
+ 116 5913
+ 8 6290
= 6291 11
+ 116 28
+ 20 117
= 6293 6294
spec 5459 8 5460
spec 6295 297 6296
refl 6289
law 6298
subst 6292 6288 6217 6297 6299
+ 116 11
+ 8 117
= 6301 6302
spec 5459 0 5460
spec 6303 5911 6304
subst 6287 6289 6218 6300 6305
+ 297 16
+ 101 6307
+ 423 3685
+ 116 6309
= 6310 117
= 6309 0
+ 0 3248
+ 8 3062
= 6314 11
refl 6313
law 6316
subst 6315 3248 5911 6049 6317
spec 3588 8 6248
subst 6312 6313 6283 6318 6319
refl 6308
law 6321
subst 6311 6307 6283 6320 6322
+ 6280 0
+ 116 3586
= 6324 6325
+ 3248 0
= 6327 5456
all 6328
spec 26 101 466
spec 6329 297 6330
spec 6326 16 6331
subst 6282 6308 6284 6323 6332
subst 6282 6284 6218 6306 6333
+ 6216 11
+ 6280 21
= 6336 6324
refl 6335
law 6338
subst 6337 11 16 5697 6339
+ 0 21
= 6211 6341
refl 6208
law 6343
subst 6342 495 6216 6239 6344
subst 6215 6335 6279 6340 6345
subst 6215 6279 6218 6334 6346
subst 6215 6218 6219 6278 6347
subst 6214 102 20 5901 6348
subst 6212 3248 116 5891 6349
mp 6209 6210 6350
intro 6351
mp 6207 466 6352
intro 6353
gen 6354
mp 105 466 6355
intro 6356
dne 6357
mp 6202 466 6358
intro 6359
gen 6360
mp 120 466 6361
intro 6362
dne 6363
intro 6364
intro 6365
gen 6366
gen 6367
gen 6368
gen 6369
mp 134 6197 6370
intro 6371
= 117 20
imp 6373 83
all 6374
imp 6375 83
= 6301 20
spec 4315 11 466
+ 297 21
= 6379 0
= 6379 16
= 0 2856
refl 3235
law 6383
subst 6382 3235 101 466 6384
refl 101
law 6386
subst 3791 101 3235 6385 6387
+ 0 5914
+ 3235 0
+ 2856 8
= 0 6391
= 6391 0
+ 5914 0
+ 20 297
+ 6395 8
= 6396 0
+ 8 3612
spec 35 116 6228
+ 20 3248
= 6400 28
spec 3486 0 3487
refl 6302
law 6403
subst 6401 117 3612 6402 6404
+ 6395 0
+ 20 3484
= 6406 6407
spec 6259 116 6260
spec 6408 0 6409
subst 6397 6302 6398 6405 6410
subst 6397 6398 6389 6399 6411
= 6391 16
spec 3486 8 3487
refl 6390
law 6415
subst 6413 3235 5914 6414 6416
subst 6393 6394 6389 6412 6417
subst 6392 6390 6389 6418 6416
+ 116 16
+ 297 3685
= 6421 0
+ 8 2856
= 6423 11
refl 6271
law 6425
subst 6424 3235 5914 6414 6426
spec 3589 0 3590
spec 5458 8 6428
subst 6422 6271 6389 6427 6429
= 6379 3484
refl 6301
law 6432
subst 6431 11 16 5697 6433
subst 6380 6420 6389 6430 6434
subst 6380 6389 6390 6419 6435
subst 6381 3235 101 6388 6436
subst 6380 102 20 5901 6437
mp 6377 6378 6438
intro 6439
mp 4317 466 6440
intro 6441
gen 6442
mp 105 466 6443
intro 6444
dne 6445
mp 6376 466 6446
intro 6447
gen 6448
mp 105 466 6449
intro 6450
dne 6451
intro 6452
intro 6453
gen 6454
gen 6455
gen 6456
mp 115 6372 6457
intro 6458
= 1643 0
spec 95 1 466
= 1907 0
subst 6462 8 0 466 1645
mp 6460 6461 6463
intro 6464
intro 6465
gen 6466
gen 6467
mp 100 6459 6468
intro 6469
spec 89 0 466
mp 6 6471 3647
intro 6472
gen 6473
mp 92 6470 6474
intro 6475
spec 84 1 466
mp 3 6477 1706
intro 6478
gen 6479
mp 87 6476 6480
intro 6481
* 406 8
= 6483 0
* 0 21
* 8 406
= 6486 0
+ 3883 64
+ 5878 5920
= 6489 0
+ 70 64
+ 137 5920
= 6492 3446
spec 66 0 466
spec 65 8 6494
refl 6491
law 6496
subst 6493 64 59 6495 6497
+ 0 5920
= 6489 6499
spec 65 20 6494
refl 6488
law 6502
subst 6500 3883 70 6501 6503
subst 6490 6491 77 6498 6504
* 8 102
+ 5878 59
= 6506 6507
spec 74 0 466
spec 73 20 6509
spec 6508 8 6510
subst 6487 6488 77 6505 6511
* 406 0
* 0 406
= 6513 6514
spec 66 21 466
spec 6515 0 6516
subst 6484 6485 77 6512 6517
gen 6518
gen 6519
gen 6520
mp 81 6482 6521
intro 6522
* 20 5668
* 20 173
+ 69 6525
= 6524 6526
imp 72 6527
all 6528
* 8 2
+ 59 4967
= 6530 6531
ind 72
* 20 1643
= 6534 0
= 69 0
+ 59 1
+ 69 1
= 6538 231
* 20 1
= 0 6540
mul0 8
law 6542
refl 4967
law 6544
subst 6541 4967 1 6543 6545
refl 6537
law 6547
subst 6539 1 4967 6546 6548
= 0 6538
add0 59
law 6551
subst 6550 6537 59 6552 6548
subst 6536 6537 6531 6549 6553
= 6534 70
refl 6530
law 6556
subst 6555 2 0 1706 6557
subst 6535 59 6531 6554 6558
mp 6532 6533 6559
* 101 5682
= 6561 0
* 20 12
s 21
* 101 6564
= 6565 0
+ 68 20
* 101 21
+ 6568 101
= 6569 0
+ 71 20
+ 256 137
+ 6572 101
= 6573 0
+ 70 20
+ 69 6575
+ 137 101
+ 256 6577
= 6578 257
* 101 9
= 0 6580
mulS 20 0
law 6582
refl 6525
law 6584
subst 6581 6525 6575 6583 6585
refl 6576
law 6587
subst 6579 6575 6525 6586 6588
+ 6572 0
+ 256 3446
= 6590 6591
+ 4054 0
+ 323 11
= 6593 6594
all 6595
spec 26 69 466
spec 6596 70 6597
spec 6592 20 6598
subst 6574 6576 6526 6589 6599
= 6569 3691
refl 6567
law 6602
subst 6601 68 71 466 6603
subst 6570 6571 6526 6600 6604
mulS 20 11
law 6606
subst 6566 6567 6526 6605 6607
= 6561 354
addS 8 0
law 6610
refl 6524
law 6612
subst 6609 5668 12 6611 6613
subst 6562 6563 6526 6608 6614
intro 6615
gen 6616
mp 6529 6560 6617
gen 6618
gen 6619
mp 75 6523 6620
intro 6621
* 8 173
* 173 8
= 6623 6624
imp 65 6625
all 6626
* 0 1
= 6628 51
ind 65
= 4967 0
= 0 564
refl 51
law 6633
subst 6632 51 1 1622 6634
mul0 0
law 6636
subst 6631 1 51 6635 6637
mp 6629 6630 6638
* 20 9
= 6640 0
+ 59 8
+ 69 20
= 6643 0
+ 64 8
* 9 20
= 0 6646
spec 62 0 466
spec 61 8 6648
refl 6624
law 6650
subst 6647 6624 6645 6649 6651
= 6643 45
refl 6642
law 6654
subst 6653 59 64 466 6655
subst 6644 6645 6624 6652 6656
mulS 8 0
law 6658
subst 6641 6642 6624 6657 6659
intro 6660
gen 6661
mp 6627 6639 6662
gen 6663
mp 67 6622 6664
intro 6665
* 9 173
+ 6623 173
= 6667 6668
imp 61 6669
all 6670
+ 6628 1
= 5194 6672
ind 61
= 5198 0
+ 4967 1
= 0 6676
add0 6628
law 6678
refl 6672
law 6680
subst 6677 6672 6628 6679 6681
= 0 4967
refl 6628
law 6684
subst 6683 6628 1 6637 6685
subst 2175 6628 6672 6682 6686
subst 6675 1 6672 6687 5202
mp 6673 6674 6688
* 148 9
= 6690 0
+ 4346 148
= 6692 0
+ 60 9
+ 69 8
+ 6695 148
= 6696 0
+ 60 8
s 6698
+ 6695 20
s 6700
= 6701 0
+ 6642 0
s 6703
+ 6643 8
s 6705
= 6706 0
+ 6642 173
+ 6643 9
= 6709 5670
= 0 6640
refl 6623
law 6712
subst 6711 6623 6642 6659 6713
refl 6708
law 6715
subst 6710 6642 6623 6714 6716
= 0 6709
addS 6642 0
law 6719
subst 6718 6708 6704 6720 6716
subst 6707 6708 6668 6717 6721
= 6701 173
+ 6695 0
+ 231 8
= 6724 6725
+ 3982 0
+ 257 8
= 6727 6728
all 6729
spec 32 59 466
spec 6730 0 6731
spec 6726 8 6732
refl 6699
law 6734
subst 6723 6698 6703 6733 6735
subst 6702 6704 6668 6722 6736
addS 60 8
law 6738
subst 6697 6699 6668 6737 6739
= 6692 5674
subst 6741 58 60 466 5333
subst 6693 6694 6668 6740 6742
mulS 9 0
law 6744
subst 6691 5331 6668 6743 6745
intro 6746
gen 6747
mp 6671 6689 6748
gen 6749
mp 63 6666 6750
intro 6751
* 54 173
= 6753 173
imp 56 6754
all 6755
* 54 1
= 6757 1
ind 56
mul0 54
law 6760
mp 6758 6759 6761
* 54 9
= 6763 0
+ 55 54
+ 547 54
= 6766 0
+ 55 1
s 6768
+ 547 1
s 6770
= 6771 0
s 55
s 547
= 6774 173
refl 6773
law 6776
subst 6775 55 0 466 6777
= 6771 173
add0 55
law 6780
refl 6769
law 6782
subst 6779 6768 55 6781 6783
subst 6772 6773 173 6778 6784
addS 55 1
law 6786
subst 6767 6769 173 6785 6787
mulS 54 0
law 6789
subst 6764 6765 173 6788 6790
intro 6791
gen 6792
mp 6756 6762 6793
mp 57 6752 6794
intro 6795
* 1 173
= 6797 1
imp 52 6798
all 6799
* 1 1
= 6801 1
ind 52
mul0 1
law 6804
mp 6802 6803 6805
* 1 9
= 6807 0
+ 564 1
= 6809 0
add0 51
law 6811
subst 6810 51 1 466 6812
mulS 1 0
law 6814
subst 6808 1103 1 6813 6815
intro 6816
gen 6817
mp 6800 6806 6818
mp 53 6796 6819
intro 6820
= 102 28
= 101 20
imp 6822 6823
= 117 11
imp 6825 2850
all 6826
spec 43 20 466
spec 6827 8 6828
spec 6824 0 6829
= 124 0
= 5773 0
spec 17 8 3663
subst 6832 16 11 6833 466
subst 6831 45 11 6834 5816
mp 39 6830 6835
intro 6836
gen 6837
gen 6838
gen 6839
mp 50 6821 6840
intro 6841
+ 20 173
= 6843 5668
imp 6844 40
imp 41 6845
all 6846
= 1643 2
imp 6848 93
ind 41
subst 6462 2 0 1706 466
subst 340 1643 0 6851 5689
intro 6852
mp 6849 6850 6853
= 5768 12
inj 28 11
law 6856
+ 101 9
= 6858 0
subst 6859 5668 12 6611 466
= 0 6858
addS 20 0
law 6862
refl 6843
law 6864
subst 6861 6843 5768 6863 6865
subst 5771 6843 12 6860 6866
mp 6855 6857 6867
mp 39 466 6868
intro 6869
intro 6870
gen 6871
mp 6847 6854 6872
gen 6873
gen 6874
mp 44 6842 6875
intro 6876
+ 101 21
= 6878 0
+ 406 8
= 6880 0
+ 3685 0
+ 3686 0
+ 20 102
= 6883 6884
spec 6259 20 6260
spec 6885 0 6886
= 6880 16
spec 5784 8 5785
refl 22
law 6890
subst 6888 21 3685 6889 6891
subst 6881 6882 34 6887 6892
= 0 6880
+ 406 0
+ 101 28
= 6895 6896
= 6390 6301
all 6898
spec 26 20 466
spec 6899 8 6900
spec 6897 0 6901
subst 6894 22 23 6902 6891
subst 6879 22 34 6893 6903
gen 6904
gen 6905
gen 6906
mp 38 6877 6907
intro 6908
+ 20 16
+ 124 20
= 0 6911
spec 6899 0 6900
spec 6258 8 6913
refl 29
law 6915
subst 6912 29 6910 6914 6916
= 6878 102
refl 23
law 6919
subst 6918 11 16 5697 6920
subst 6879 6910 29 6917 6921
subst 6881 23 29 6922 6902
gen 6923
gen 6924
gen 6925
mp 33 6909 6926
intro 6927
+ 21 173
+ 20 5668
= 6929 6930
imp 24 6931
all 6932
+ 11 1
+ 8 2
= 6934 6935
ind 24
+ 21 1
= 6938 0
= 21 28
= 0 1643
refl 2
law 6942
subst 6941 2 0 1706 6943
refl 11
law 6945
subst 6940 0 2 6944 6946
add0 11
law 6948
subst 6939 11 6935 6947 6949
mp 6936 6937 6950
+ 406 9
= 6952 0
s 22
s 6880
= 6955 0
s 23
s 6878
= 6958 0
+ 20 12
+ 101 6564
= 6961 102
= 0 5682
subst 6963 5668 12 6611 5743
refl 6960
law 6965
subst 6962 12 5668 6964 6966
= 0 6961
addS 20 11
law 6969
subst 6968 6960 6957 6970 6966
subst 6959 6960 6930 6967 6971
= 6955 173
refl 6954
law 6974
subst 6973 22 23 466 6975
subst 6956 6957 6930 6972 6976
addS 21 0
law 6978
subst 6953 6954 6930 6977 6979
intro 6980
gen 6981
mp 6933 6951 6982
gen 6983
gen 6984
mp 27 6928 6985
intro 6986
+ 173 8
= 5668 6988
imp 17 6989
all 6990
= 2 5
ind 17
= 0 1637
refl 5
law 6995
subst 6994 5 0 3647 6996
subst 6460 0 5 6997 1706
mp 6992 6993 6998
= 6564 0
s 16
+ 9 20
= 0 7002
spec 14 0 466
spec 13 8 7004
refl 6988
law 7006
subst 7003 6988 7001 7005 7007
= 6564 173
refl 12
law 7010
subst 7009 11 16 466 7011
subst 7000 7001 6988 7008 7012
subst 5683 12 6988 7013 6611
intro 7014
gen 7015
mp 6991 6999 7016
gen 7017
mp 19 6987 7018
intro 7019
+ 9 173
s 5668
= 7021 7022
imp 13 7023
all 7024
+ 173 1
= 7026 3668
ind 13
+ 9 1
= 7029 0
subst 5622 0 2 6944 5644
add0 173
law 7032
subst 7030 173 3668 7031 7033
mp 7027 7028 7034
+ 148 9
= 7036 0
s 10
s 5684
= 7039 0
s 12
s 6564
= 7042 173
refl 7041
law 7044
subst 7043 12 5668 6964 7045
= 7039 173
refl 7038
law 7048
subst 7047 10 12 466 7049
subst 7040 7041 7022 7046 7050
addS 9 0
law 7052
subst 7037 7038 7022 7051 7053
intro 7054
gen 7055
mp 7025 7035 7056
gen 7057
mp 15 7020 7058
intro 7059
+ 1 173
= 7061 173
imp 6 7062
all 7063
ind 6
mp 852 7065 1577
+ 1 9
= 7067 0
s 5
s 1637
= 7070 173
refl 7069
law 7072
subst 7071 5 0 466 7073
addS 1 0
law 7075
subst 7068 7069 173 7074 7076
intro 7077
gen 7078
mp 7064 7066 7079
mp 7 7060 7080
intro 7081
gen 1706
mp 4 7082 7083"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = (Nat.succ 0))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n3) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n4 = (n1 + n3))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n4) = (n1 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = (Nat.succ 0))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n3) = (Nat.succ 0)))))) → (((((n0 + (Nat.succ 0)) = 0) → (n4 = (n1 + n3))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n4) = (n1 + n3)))))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, ((n4 + n5) = n2)))))))))))) :=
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
