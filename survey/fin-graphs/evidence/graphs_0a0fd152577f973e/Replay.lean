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
z
= 0 1
v n0
v n2
v n1
+ 4 5
= 3 6
imp 2 7
s 1
+ 9 3
v n4
= 10 11
bot
imp 12 13
all 14
imp 15 13
s 5
+ 17 3
= 18 11
imp 19 13
all 20
imp 21 13
* 11 3
+ 23 5
+ 0 4
= 24 25
imp 26 13
all 27
imp 28 13
imp 29 13
imp 22 30
imp 31 13
imp 16 32
imp 33 13
imp 8 34
imp 35 13
s 0
+ 37 3
= 38 11
imp 39 13
all 40
imp 41 13
s 4
+ 43 3
= 44 11
imp 45 13
all 46
imp 47 13
s 25
+ 49 3
= 50 11
imp 51 13
all 52
imp 53 13
imp 54 7
imp 48 55
imp 42 56
imp 36 57
all 58
all 59
all 60
all 61"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 190 6
imp 197 76
all 198
imp 199 76
all 200
s 94
= 7 202
imp 203 76
all 204
imp 205 76
* 202 1
+ 207 5
= 208 17
imp 209 76
all 210
imp 211 76
imp 212 76
imp 206 213
imp 214 76
imp 215 76
all 216
imp 217 76
all 218
all 219
= 7 94
imp 221 76
all 222
imp 223 76
+ 62 1
= 225 94
imp 226 76
imp 224 227
imp 228 76
imp 229 76
all 230
imp 231 76
imp 232 76
all 233
imp 234 76
imp 194 235
all 236
all 237
= 17 0
= 5 0
imp 239 240
= 190 94
imp 242 76
all 243
imp 244 76
= 7 109
imp 246 76
all 247
imp 248 76
* 94 17
+ 250 1
= 251 109
imp 252 76
imp 249 253
imp 254 76
imp 255 76
all 256
imp 257 76
imp 245 258
imp 259 76
imp 241 260
imp 261 76
imp 229 262
all 263
all 264
all 265
all 266
imp 240 164
= 190 17
imp 269 76
all 270
imp 271 76
imp 272 232
imp 273 76
imp 268 274
imp 275 76
imp 276 76
all 277
imp 278 76
all 279
all 280
= 7 17
imp 282 76
all 283
imp 284 76
imp 173 285
all 286
all 287
s 109
+ 289 1
v n5
s 291
= 290 292
imp 293 76
all 294
imp 295 76
* 289 5
+ 297 94
= 298 291
* 289 1
+ 300 17
= 301 291
imp 302 177
imp 299 303
imp 296 304
all 305
all 306
all 307
all 308
all 309
all 310
+ 202 1
= 312 291
imp 313 76
all 314
imp 315 76
* 109 94
+ 317 17
= 318 291
imp 319 76
imp 316 320
imp 321 76
= 7 291
imp 323 76
all 324
imp 325 76
* 109 5
+ 327 1
= 328 291
imp 329 76
imp 326 330
imp 331 76
= 94 5
= 17 1
imp 334 76
imp 333 335
imp 336 76
imp 332 337
imp 322 338
all 339
all 340
all 341
all 342
all 343
all 344
= 1 94
imp 239 346
* 94 1
+ 348 5
= 349 109
imp 350 76
all 351
imp 352 76
imp 353 76
imp 224 354
imp 355 76
imp 245 356
imp 357 76
imp 347 358
imp 359 76
imp 360 229
imp 262 361
imp 245 362
all 363
all 364
all 365
all 366
imp 360 226
imp 262 368
all 369
all 370
all 371
all 372
= 1 17
imp 240 374
+ 63 5
= 376 94
imp 377 76
all 378
imp 379 76
imp 380 76
imp 285 381
imp 382 76
imp 272 383
imp 384 76
imp 375 385
imp 386 76
= 8 94
imp 388 76
all 389
imp 390 76
imp 387 391
all 392
all 393
all 394
= 5 94
imp 239 396
= 142 94
imp 398 76
all 399
imp 400 76
+ 348 17
= 402 109
imp 403 76
all 404
imp 405 76
imp 406 76
imp 401 407
imp 408 76
imp 245 409
imp 410 76
imp 397 411
imp 412 76
imp 360 86
imp 413 414
all 415
all 416
all 417
all 418
+ 94 17
= 8 420
imp 421 76
all 422
imp 423 76
= 94 0
= 18 18
imp 425 426
= 190 109
imp 428 76
all 429
imp 430 76
s 420
+ 432 1
= 433 109
imp 434 76
all 435
imp 436 76
* 109 1
+ 438 420
= 439 420
imp 440 76
all 441
imp 442 76
imp 443 76
imp 437 444
imp 445 76
imp 431 446
imp 447 76
imp 427 448
imp 449 76
= 1 18
imp 425 451
+ 438 5
= 453 420
imp 454 76
all 455
imp 456 76
imp 457 76
imp 249 458
imp 459 76
imp 431 460
imp 461 76
imp 452 462
imp 463 76
= 109 0
= 5 420
imp 465 466
= 190 291
imp 468 76
all 469
imp 470 76
= 142 291
imp 472 76
all 473
imp 474 76
* 291 1
+ 476 17
+ 109 94
= 477 478
imp 479 76
all 480
imp 481 76
imp 482 76
imp 475 483
imp 484 76
imp 471 485
imp 486 76
imp 467 487
imp 488 76
= 1 420
imp 465 490
+ 476 5
= 492 478
imp 493 76
all 494
imp 495 76
imp 496 76
imp 326 497
imp 498 76
imp 471 499
imp 500 76
imp 491 501
imp 502 76
imp 503 86
imp 489 504
= 291 0
= 5 478
imp 506 507
v n6
= 190 509
imp 510 76
all 511
imp 512 76
= 142 509
imp 514 76
all 515
imp 516 76
* 509 1
+ 518 17
+ 291 109
= 519 520
imp 521 76
all 522
imp 523 76
imp 524 76
imp 517 525
imp 526 76
imp 513 527
imp 528 76
imp 508 529
imp 530 76
= 1 478
imp 506 532
= 7 509
imp 534 76
all 535
imp 536 76
+ 518 5
= 538 520
imp 539 76
all 540
imp 541 76
imp 542 76
imp 537 543
imp 544 76
imp 513 545
imp 546 76
imp 533 547
imp 548 76
imp 549 86
imp 531 550
all 551
= 5 520
imp 239 553
+ 509 291
= 402 555
imp 556 76
all 557
imp 558 76
imp 559 76
imp 401 560
imp 561 76
imp 245 562
imp 563 76
imp 554 564
imp 565 76
= 1 520
imp 239 567
= 349 555
imp 569 76
all 570
imp 571 76
imp 572 76
imp 224 573
imp 574 76
imp 245 575
imp 576 76
imp 568 577
imp 578 76
imp 579 86
imp 566 580
all 581
all 582
hyp
spec 418 18 584
spec 583 94 585
spec 552 1 586
spec 505 18 587
mp 464 588 584
refl 18
law 590
intro 591
mp 427 584 592
mp 437 584 584
* 94 0
+ 595 18
= 596 18
spec 441 0 584
* 109 0
+ 599 420
= 600 1
+ 5 17
+ 1 94
= 95 603
spec 15 17 584
spec 604 5 605
subst 490 18 602 606 591
+ 0 602
spec 3 602 584
+ 0 18
+ 0 420
= 611 2
refl 610
law 613
subst 612 18 602 606 614
+ 1 420
= 600 616
mul0 94
law 618
refl 596
law 620
subst 617 595 0 619 621
subst 601 610 608 615 622
subst 601 608 602 609 623
subst 601 602 18 607 624
mp 597 598 625
intro 626
mp 443 594 627
intro 628
intro 629
mp 447 593 630
intro 631
mp 450 589 632
intro 633
= 8 478
imp 635 76
all 636
imp 637 76
imp 503 638
imp 240 532
= 376 520
imp 641 76
all 642
imp 643 76
imp 644 76
imp 285 645
imp 646 76
imp 272 647
imp 648 76
imp 640 649
imp 650 76
= 8 520
imp 652 76
all 653
imp 654 76
imp 651 655
all 656
spec 394 18 584
spec 657 94 658
spec 639 1 659
mp 464 660 584
mp 424 634 661
intro 662
intro 663
intro 664
intro 665
gen 666
gen 667
gen 668
gen 669
intro 670
imp 239 76
= 312 109
imp 673 76
all 674
imp 675 76
imp 676 404
imp 677 76
= 142 109
imp 679 76
all 680
imp 681 76
+ 438 17
= 683 291
imp 684 76
all 685
imp 686 76
imp 687 76
imp 682 688
imp 689 76
= 94 17
imp 316 685
imp 692 76
imp 691 76
imp 86 694
= 290 291
imp 696 76
all 697
imp 698 76
+ 327 94
= 700 291
imp 701 76
imp 699 702
imp 703 76
+ 292 1
= 705 509
imp 706 76
all 707
imp 708 76
* 291 17
+ 710 109
= 711 509
imp 712 76
imp 709 713
imp 714 76
* 291 5
+ 716 1
= 717 509
imp 718 76
imp 537 719
imp 720 76
= 109 1
imp 722 76
imp 37 723
imp 724 76
imp 721 725
imp 715 726
s 509
+ 728 1
v n7
= 729 730
imp 731 76
all 732
imp 733 76
* 509 94
+ 735 291
= 736 730
imp 737 76
imp 734 738
imp 739 76
= 7 730
imp 741 76
all 742
imp 743 76
* 509 5
+ 745 1
= 746 730
imp 747 76
imp 744 748
imp 749 76
= 291 1
imp 751 76
imp 333 752
imp 753 76
imp 750 754
imp 740 755
all 756
v n8
= 312 758
imp 759 76
all 760
imp 761 76
* 730 109
+ 763 17
= 764 758
imp 765 76
imp 762 766
imp 767 76
= 7 758
imp 769 76
all 770
imp 771 76
* 730 5
+ 773 1
= 774 758
imp 775 76
imp 772 776
imp 777 76
= 109 5
imp 779 335
imp 780 76
imp 778 781
imp 768 782
all 783
all 784
v n9
= 312 786
imp 787 76
all 788
imp 789 76
* 758 94
+ 791 17
= 792 786
imp 793 76
imp 790 794
imp 795 76
= 7 786
imp 797 76
all 798
imp 799 76
* 758 5
+ 801 1
= 802 786
imp 803 76
imp 800 804
imp 805 76
imp 806 337
imp 796 807
all 808
all 809
all 810
v n10
= 318 812
imp 813 76
imp 316 814
imp 815 76
= 328 812
imp 817 76
imp 326 818
imp 819 76
imp 820 337
imp 816 821
all 822
all 823
all 824
all 825
spec 344 291 584
spec 826 109 827
spec 811 5 828
spec 785 94 829
spec 757 1 830
spec 727 17 831
mp 704 832 584
mp 693 833 584
mp 691 584 584
intro 835
intro 836
mp 695 834 837
intro 838
dne 839
intro 840
mp 316 584 584
mp 684 842 584
intro 843
mp 693 841 844
mp 691 584 845
intro 846
gen 847
mp 686 584 848
intro 849
dne 850
intro 851
mp 687 584 584
intro 853
intro 854
mp 689 584 855
intro 856
dne 857
mp 687 852 858
intro 859
mp 682 584 584
intro 861
intro 862
mp 689 584 863
intro 864
dne 865
mp 682 860 866
intro 867
= 5 109
imp 425 869
imp 431 690
imp 871 76
imp 870 872
mp 871 584 584
intro 874
intro 875
mp 873 584 876
intro 877
dne 878
= 0 94
imp 880 76
= 2 109
imp 882 76
all 883
imp 884 76
= 0 1
imp 886 76
imp 887 194
imp 84 888
spec 183 0 584
spec 889 94 890
spec 84 94 584
mp 885 891 892
refl 0
law 894
subst 164 0 94 584 895
mp 425 584 896
intro 897
mp 881 893 898
mp 431 879 899
mp 690 868 900
intro 901
mp 676 584 584
mp 403 903 584
intro 904
mp 678 902 905
mp 37 584 906
intro 907
gen 908
mp 405 584 909
intro 910
dne 911
intro 912
mp 406 584 584
intro 914
intro 915
mp 408 584 916
intro 917
dne 918
mp 406 913 919
intro 920
mp 401 584 584
intro 922
intro 923
mp 408 584 924
intro 925
dne 926
mp 401 921 927
intro 928
mp 410 584 584
intro 930
intro 931
mp 412 584 932
intro 933
dne 934
= 0 17
imp 936 76
= 2 94
imp 938 76
all 939
imp 940 76
spec 889 17 890
spec 84 17 584
mp 941 942 943
subst 164 0 17 584 895
mp 239 584 945
intro 946
mp 937 944 947
mp 245 935 948
mp 409 929 949
mp 86 584 950
intro 951
= 1 5
mp 347 584 584
intro 954
intro 955
mp 359 584 956
intro 957
dne 958
mp 239 959 584
refl 1
law 961
subst 953 1 94 960 962
mp 397 584 584
intro 964
intro 965
mp 412 584 966
intro 967
dne 968
mp 239 969 584
subst 334 94 1 963 970
mp 86 584 971
intro 972
mp 672 952 973
intro 974
dne 975
intro 976
intro 977
gen 978
gen 979
gen 980
gen 981
mp 419 671 982
intro 983
imp 239 164
+ 130 1
= 986 109
imp 987 76
imp 249 988
imp 989 76
imp 990 76
all 991
imp 992 76
imp 245 993
imp 994 76
imp 985 995
imp 996 76
imp 997 76
all 998
= 225 291
imp 1000 76
imp 224 1001
imp 1002 76
imp 1003 76
all 1004
imp 1005 76
imp 272 1006
imp 1007 76
imp 268 1008
imp 1009 76
imp 1010 76
all 1011
imp 1012 76
spec 280 17 584
spec 1013 5 1014
= 25 109
imp 1016 76
all 1017
imp 1018 76
+ 5 63
= 1020 94
spec 1017 63 584
+ 17 130
= 1023 1
imp 425 240
= 129 291
imp 1026 76
imp 326 1027
imp 1028 76
imp 1029 76
all 1030
imp 1031 76
imp 431 1032
imp 1033 76
imp 1025 1034
imp 1035 76
= 1 109
imp 425 1037
= 453 291
imp 1039 76
all 1040
imp 1041 76
imp 1042 76
imp 249 1043
imp 1044 76
imp 431 1045
imp 1046 76
imp 1038 1047
imp 1048 76
imp 1049 987
imp 1036 1050
imp 465 240
+ 710 1
= 1053 509
imp 1054 76
imp 537 1055
imp 1056 76
imp 1057 76
all 1058
imp 1059 76
imp 471 1060
imp 1061 76
imp 1052 1062
imp 1063 76
= 1 291
imp 465 1065
= 492 509
imp 1067 76
all 1068
imp 1069 76
imp 1070 76
imp 326 1071
imp 1072 76
imp 471 1073
imp 1074 76
imp 1066 1075
imp 1076 76
imp 1077 329
imp 1064 1078
all 1079
= 251 730
imp 1081 76
imp 249 1082
imp 1083 76
imp 1084 76
all 1085
imp 1086 76
imp 245 1087
imp 1088 76
imp 241 1089
imp 1090 76
= 1 509
imp 239 1092
= 349 730
imp 1094 76
all 1095
imp 1096 76
imp 1097 76
imp 224 1098
imp 1099 76
imp 245 1100
imp 1101 76
imp 1093 1102
imp 1103 76
= 225 509
imp 1104 1105
imp 1091 1106
all 1107
all 1108
spec 372 94 584
spec 1109 17 1110
spec 1080 1 1111
spec 1051 5 1112
mp 997 1113 584
mp 413 1114 584
* 1 17
+ 1116 5
+ 130 17
= 1 1118
= 1118 42
* 1 94
= 348 1121
spec 59 17 584
spec 1122 1 1123
refl 376
law 1125
subst 1120 63 1116 1124 1126
subst 1119 376 1117 1127 1126
+ 5 1116
= 25 42
spec 15 5 584
spec 1130 1116 1131
= 1023 25
refl 1020
law 1134
subst 1133 63 1116 1124 1135
subst 1024 1129 1117 1132 1136
subst 1024 1117 376 1128 1137
subst 1024 376 94 1115 1138
mp 1021 1022 1139
intro 1140
mp 1019 584 1141
intro 1142
gen 1143
mp 999 1015 1144
intro 1145
dne 1146
intro 1147
gen 1148
gen 1149
gen 1150
mp 395 984 1151
intro 1152
imp 425 239
+ 317 1
= 1155 291
imp 1156 76
imp 326 1157
imp 1158 76
imp 1159 76
all 1160
imp 1161 76
imp 431 1162
imp 1163 76
imp 1154 1164
imp 1165 76
imp 1049 255
imp 1166 1167
imp 431 1168
imp 1077 332
imp 1064 1170
imp 471 1171
all 1172
imp 1105 76
imp 224 1174
imp 1175 76
imp 1104 1176
imp 1091 1177
imp 245 1178
all 1179
all 1180
spec 366 94 584
spec 1181 17 1182
spec 1173 5 1183
spec 1169 1 1184
mp 245 1185 948
mp 262 1186 584
mp 360 1187 584
mp 226 584 584
intro 1189
intro 1190
mp 228 1188 1191
intro 1192
dne 1193
mp 226 584 1194
intro 1195
+ 250 5
= 1197 1
spec 3 1 584
= 1197 13
= 250 1
* 0 5
spec 49 5 584
= 250 1116
refl 62
law 1205
subst 1204 17 0 584 1206
subst 1201 1202 0 1203 1207
refl 225
law 1209
subst 1200 62 0 1208 1210
subst 1198 2 1 1199 1211
subst 1198 1 94 960 1212
mp 226 584 1213
intro 1214
mp 672 1196 1215
intro 1216
dne 1217
intro 1218
intro 1219
gen 1220
gen 1221
gen 1222
gen 1223
mp 373 1153 1224
intro 1225
mp 259 584 584
intro 1227
intro 1228
mp 261 584 1229
intro 1230
dne 1231
mp 245 1232 584
= 1197 109
imp 1234 76
imp 682 1235
imp 1236 76
* 291 109
+ 1238 1
= 1239 509
imp 1240 76
imp 537 1241
imp 1242 76
= 94 1
= 5 17
imp 1245 76
imp 1244 1246
+ 317 5
= 1248 291
imp 1249 76
imp 475 1250
imp 1251 76
= 312 509
imp 1253 76
all 1254
imp 1255 76
+ 1238 17
= 1257 509
imp 1258 76
imp 1256 1259
imp 1260 76
imp 721 781
imp 1261 1262
= 290 730
imp 1264 76
all 1265
imp 1266 76
* 509 291
+ 1268 94
= 1269 730
imp 1270 76
imp 1267 1271
imp 1272 76
= 291 5
imp 1244 76
imp 1274 1275
imp 1276 76
imp 750 1277
imp 1273 1278
all 1279
* 730 509
+ 1281 17
= 1282 758
imp 1283 76
imp 762 1284
imp 1285 76
= 509 5
imp 1287 335
imp 1288 76
imp 778 1289
imp 1286 1290
all 1291
all 1292
spec 811 94 828
spec 1293 5 1294
spec 1280 1 1295
spec 1263 17 1296
mp 1252 1297 584
mp 693 1298 584
mp 1245 584 584
intro 1300
intro 1301
mp 1247 1299 1302
intro 1303
dne 1304
subst 1243 5 17 1305 584
intro 1306
mp 693 1307 844
mp 322 584 1308
intro 1309
gen 1310
mp 686 584 1311
intro 1312
dne 1313
intro 1314
mp 687 1315 858
intro 1316
mp 682 1317 866
intro 1318
mp 431 879 584
mp 690 1319 1320
intro 1321
mp 252 584 584
intro 1323
intro 1324
mp 254 584 1325
intro 1326
dne 1327
mp 252 1322 1328
intro 1329
mp 249 584 584
intro 1331
intro 1332
mp 254 584 1333
intro 1334
dne 1335
mp 249 1330 1336
intro 1337
mp 255 1338 584
mp 1237 584 1339
intro 1340
gen 1341
mp 257 1233 1342
intro 1343
dne 1344
intro 1345
intro 1346
intro 1347
gen 1348
gen 1349
gen 1350
gen 1351
mp 367 1226 1352
intro 1353
= 291 166
imp 1355 76
all 1356
spec 195 109 584
= 190 202
imp 1359 76
all 1360
imp 1361 76
= 190 289
imp 1363 76
all 1364
imp 1365 76
= 290 5
imp 1367 76
all 1368
imp 1369 76
imp 1370 194
imp 1366 1371
imp 90 194
imp 272 1373
all 1374
spec 107 189 584
spec 1375 141 1376
spec 1372 109 1377
imp 84 200
spec 148 0 584
spec 1379 17 1380
mp 941 1381 943
mp 1362 1378 1382
intro 842
intro 1384
mp 321 584 1385
intro 1386
dne 1387
mp 316 1383 1388
mp 471 1358 1389
= 109 17
imp 333 76
imp 1391 1392
imp 1393 76
= 290 6
imp 1395 76
all 1396
imp 1397 76
* 166 109
+ 1399 94
= 1400 509
imp 1401 76
imp 1398 1402
imp 1403 76
* 166 17
+ 1405 5
= 1406 509
imp 1407 76
imp 146 1408
imp 1409 76
= 95 291
imp 1411 76
all 1412
imp 1413 76
+ 291 1
= 1415 94
imp 1416 76
all 1417
imp 1418 76
+ 509 1
= 1420 5
imp 1421 76
all 1422
imp 1423 76
= 8 509
imp 1425 76
all 1426
imp 1427 76
imp 1428 751
imp 1424 1429
spec 187 109 584
spec 1430 17 1431
= 312 141
imp 1433 76
all 1434
imp 1435 76
* 6 94
+ 1437 17
= 1438 730
+ 51 109
= 1440 730
= 8 109
imp 1442 76
all 1443
imp 1444 76
imp 1441 1445
imp 1439 1446
imp 1436 1447
= 290 202
imp 1449 76
all 1450
imp 1451 76
* 141 5
+ 1453 94
= 1454 758
* 141 1
+ 1456 291
= 1457 758
imp 1458 177
imp 1455 1459
imp 1452 1460
all 1461
= 705 289
imp 1463 76
all 1464
imp 1465 76
* 202 5
+ 1467 109
= 1468 786
+ 207 17
= 1470 786
imp 1471 177
imp 1469 1472
imp 1466 1473
all 1474
all 1475
= 298 812
= 301 812
imp 1478 177
imp 1477 1479
imp 296 1480
all 1481
all 1482
all 1483
v n11
= 298 1485
= 301 1485
imp 1487 177
imp 1486 1488
imp 296 1489
all 1490
all 1491
all 1492
all 1493
spec 310 509 584
spec 1494 1 1495
spec 1484 5 1496
spec 1476 94 1497
spec 1462 17 1498
spec 1448 109 1499
mp 146 1500 584
mp 1407 1501 584
mp 1401 1502 584
mp 1419 1432 1503
= 705 141
imp 1505 76
all 1506
imp 1507 76
* 6 291
+ 1509 109
= 1510 730
+ 51 17
= 1512 730
imp 1513 1428
imp 1511 1514
imp 1508 1515
= 729 202
imp 1517 76
all 1518
imp 1519 76
+ 1453 291
= 1521 758
+ 1456 94
= 1523 758
imp 1524 177
imp 1522 1525
imp 1520 1526
all 1527
s 730
+ 1529 1
= 1530 289
imp 1531 76
all 1532
imp 1533 76
+ 1467 509
= 1535 786
imp 1536 1472
imp 1534 1537
all 1538
all 1539
spec 1484 94 1496
spec 1540 5 1541
spec 1528 109 1542
spec 1516 17 1543
mp 1398 1544 584
mp 1401 1545 584
mp 1407 1546 584
mp 1414 1504 1547
mp 1391 584 1548
+ 1399 5
= 1400 1550
+ 1 109
= 1552 42
imp 1553 1391
+ 1 291
= 1555 13
imp 1556 1274
all 1557
spec 46 94 584
spec 1558 5 1559
spec 1554 1399 1560
= 1510 1
= 730 1
= 1438 1512
refl 109
law 1565
subst 1065 109 17 1548 1566
refl 1406
law 1568
subst 1564 17 109 1567 1569
= 1 1438
subst 1571 1406 509 584 1569
subst 1563 1406 1550 1570 1572
subst 1562 509 1550 1573 584
mp 1551 1561 1574
mp 333 1549 1575
intro 1576
intro 1577
mp 1407 584 584
intro 1579
intro 1580
mp 1409 584 1581
intro 1582
dne 1583
mp 1407 1578 1584
intro 1585
mp 146 584 584
intro 1587
intro 1588
mp 1409 584 1589
intro 1590
dne 1591
mp 146 1586 1592
intro 1593
= 312 5
imp 1595 76
all 1596
imp 1597 76
+ 1121 17
= 1599 730
imp 1600 76
imp 1598 1601
imp 1602 76
subst 1603 291 166 584 584
mp 1410 1594 1604
intro 1605
mp 1401 584 584
intro 1607
intro 1608
mp 1403 584 1609
intro 1610
dne 1611
mp 1401 1606 1612
intro 1613
mp 1398 584 584
intro 1615
intro 1616
mp 1403 584 1617
intro 1618
dne 1619
mp 1398 1614 1620
intro 1621
= 705 5
imp 1623 76
all 1624
imp 1625 76
* 1 291
+ 1627 109
= 1628 730
imp 1629 76
imp 1626 1630
imp 1631 76
subst 1632 291 166 584 584
mp 1404 1622 1633
mp 1394 584 1634
intro 1635
gen 1636
mp 1357 1390 1637
intro 1638
dne 1639
intro 1640
intro 1641
gen 1642
gen 1643
gen 1644
gen 1645
gen 1646
gen 1647
mp 345 1354 1648
intro 1649
* 292 17
+ 1651 109
s 1652
+ 1653 1
= 1654 1652
imp 1655 76
all 1656
imp 1657 76
spec 154 298 584
* 292 5
+ 1660 94
+ 1661 1
= 1662 1652
imp 1663 76
all 1664
imp 1665 76
= 1654 1661
imp 1667 76
all 1668
imp 1669 76
* 728 94
+ 1671 291
s 1672
+ 1673 1
* 728 17
+ 1675 109
= 1674 1676
imp 1677 76
all 1678
imp 1679 76
+ 1676 1
= 1681 5
imp 1682 76
all 1683
imp 1684 76
= 1674 5
imp 1686 76
all 1687
imp 1688 76
imp 1685 1689
imp 1680 1690
* 1529 109
+ 1692 509
s 1693
+ 1694 1
= 1695 17
imp 1696 76
all 1697
imp 1698 76
= 1695 5
imp 1700 76
all 1701
imp 1702 76
imp 90 1703
imp 1699 1704
all 1705
s 298
spec 107 1707 584
spec 1706 301 1708
spec 1691 298 1709
+ 1651 292
+ 1711 1
= 1712 1661
imp 1713 76
all 1714
imp 1715 76
= 1654 1711
imp 1717 76
all 1718
imp 1719 76
+ 1671 728
= 1674 1721
imp 1722 76
all 1723
imp 1724 76
+ 1721 1
= 1726 5
imp 1727 76
all 1728
imp 1729 76
imp 1730 1689
imp 1725 1731
+ 297 289
spec 1706 1733 1708
spec 1732 301 1734
+ 1651 289
+ 1736 1
= 1737 1711
imp 1738 76
all 1739
imp 1740 76
= 1654 1736
imp 1742 76
all 1743
imp 1744 76
+ 1671 292
= 1674 1746
imp 1747 76
all 1748
imp 1749 76
+ 1746 1
= 1751 5
imp 1752 76
all 1753
imp 1754 76
imp 1755 1689
imp 1750 1756
+ 297 202
spec 1706 1758 1708
spec 1757 1733 1759
= 1707 1758
= 1653 1
imp 1762 1689
spec 92 1707 584
spec 1763 1758 1764
= 1 1736
addS 297 94
law 1767
refl 1758
law 1769
subst 1766 1758 1707 1768 1770
mp 1761 1765 1771
mp 1745 1760 1772
+ 1651 1
= 1774 1651
imp 1775 76
all 1776
imp 1777 76
+ 1671 1
= 1779 1671
imp 1780 76
all 1781
imp 1782 76
+ 1671 5
= 1751 1784
imp 1785 76
all 1786
imp 1787 76
imp 1626 1788
imp 1783 1789
+ 1692 1
= 1791 1692
imp 1792 76
all 1793
imp 1794 76
+ 1692 17
+ 1796 1
+ 1692 5
= 1797 1798
imp 1799 76
all 1800
imp 1801 76
imp 90 1802
imp 1795 1803
all 1804
s 758
* 1806 291
+ 1807 1
= 1808 94
imp 1809 76
all 1810
imp 1811 76
+ 1807 17
+ 1813 1
= 1814 117
imp 1815 76
all 1816
imp 1817 76
imp 90 1818
imp 1812 1819
all 1820
all 1821
spec 126 297 584
spec 1822 297 1823
spec 1805 202 1824
spec 1790 289 1825
spec 79 297 584
mp 1778 1826 1827
mp 296 1828 584
mp 1741 1773 1829
mp 1720 1735 1830
+ 1660 1
= 1832 1661
imp 1833 76
all 1834
imp 1835 76
= 1712 1660
imp 1837 76
all 1838
imp 1839 76
= 1726 1675
imp 1841 76
all 1842
imp 1843 76
+ 1675 1
= 1845 5
imp 1846 76
all 1847
imp 1848 76
imp 1849 1730
imp 1844 1850
+ 1692 1529
+ 1852 1
= 1853 17
imp 1854 76
all 1855
imp 1856 76
= 1853 5
imp 1858 76
all 1859
imp 1860 76
imp 90 1861
imp 1857 1862
all 1863
spec 107 1733 584
spec 1864 300 1865
spec 1851 301 1866
* 292 141
+ 1868 1
= 1869 1660
imp 1870 76
all 1871
imp 1872 76
= 1712 1868
imp 1874 76
all 1875
imp 1876 76
* 728 202
= 1726 1878
imp 1879 76
all 1880
imp 1881 76
+ 1878 1
= 1883 5
imp 1884 76
all 1885
imp 1886 76
imp 1887 1730
imp 1882 1888
* 289 6
spec 1864 1890 1865
spec 1889 300 1891
= 1733 1890
= 1711 1
imp 1894 1730
spec 92 1733 584
spec 1895 1890 1896
= 1 1868
mulS 289 5
law 1899
refl 1890
law 1901
subst 1898 1890 1733 1900 1902
mp 1893 1897 1903
mp 1877 1892 1904
= 705 292
imp 1906 76
all 1907
imp 1908 76
= 729 728
imp 1910 76
all 1911
imp 1912 76
* 728 5
= 1883 1914
imp 1915 76
all 1916
imp 1917 76
imp 1598 1918
imp 1913 1919
= 1530 1529
imp 1921 76
all 1922
imp 1923 76
* 1529 17
+ 1925 1
* 1529 5
= 1926 1927
imp 1928 76
all 1929
imp 1930 76
imp 90 1931
imp 1924 1932
all 1933
+ 1806 1
= 1935 94
imp 1936 76
all 1937
imp 1938 76
* 1806 17
+ 1940 1
= 1941 130
imp 1942 76
all 1943
imp 1944 76
imp 90 1945
imp 1939 1946
all 1947
all 1948
spec 139 289 584
spec 1949 289 1950
spec 1934 6 1951
spec 1920 1 1952
spec 79 289 584
mp 1909 1953 1954
mp 159 1955 584
mp 1873 1905 1956
mp 1840 1867 1957
= 301 301
spec 1834 17 584
refl 301
law 1961
mp 1959 1960 1962
intro 1963
mp 1836 1958 1964
mp 1716 1831 1965
mp 1670 1710 1966
= 301 298
= 1661 1
imp 1969 1685
spec 92 301 584
spec 1970 298 1971
= 1 1652
refl 298
law 1974
subst 1973 298 291 584 1975
subst 1969 291 298 1976 584
mp 1968 1972 1977
mp 1666 1967 1978
mp 1658 1659 1979
intro 1980
imp 177 76
spec 287 1 584
spec 286 5 1983
mp 1982 1984 584
mp 159 1981 1985
intro 1986
dne 1987
intro 1988
intro 1989
intro 1990
gen 1991
gen 1992
gen 1993
gen 1994
gen 1995
gen 1996
mp 311 1650 1997
intro 1998
imp 953 76
spec 183 1 584
spec 182 5 2001
imp 103 76
imp 2003 391
spec 179 5 584
spec 2004 1 2005
mp 173 2006 584
mp 177 2002 2007
imp 334 103
spec 92 5 584
spec 2009 1 2010
subst 953 1 5 584 962
mp 86 2011 2012
mp 90 584 2013
intro 2014
mp 2000 2008 2015
intro 2016
gen 2017
gen 2018
mp 288 1999 2019
intro 2020
= 225 109
imp 2022 76
imp 224 2023
imp 2024 76
imp 2025 76
all 2026
imp 2027 76
imp 2028 76
all 2029
imp 2030 76
imp 194 2031
spec 237 5 584
spec 2032 1 2033
spec 889 1 890
spec 84 1 584
mp 84 2035 2036
subst 164 0 1 584 895
mp 164 584 2038
intro 2039
mp 887 2037 2040
mp 194 2034 2041
imp 999 76
imp 425 164
imp 332 76
all 2045
imp 2046 76
imp 431 2047
imp 2048 76
imp 2044 2049
imp 2050 76
imp 2051 76
all 2052
imp 2053 76
spec 2052 5 584
imp 255 1166
imp 332 1064
all 2057
imp 1176 1091
all 2059
all 2060
spec 266 94 584
spec 2061 17 2062
spec 2058 5 2063
spec 2056 1 2064
mp 229 2065 584
mp 262 2055 2066
intro 2067
mp 2054 584 2068
intro 2069
gen 2070
mp 231 584 2071
intro 2072
dne 2073
mp 2043 584 2074
intro 2075
gen 2076
mp 234 2042 2077
intro 2078
dne 2079
mp 279 584 2080
intro 2081
= 0 0
imp 164 2083
* 5 0
+ 2085 1
= 2086 17
imp 2087 76
imp 285 2088
imp 2089 76
imp 2090 76
all 2091
imp 2092 76
imp 194 2093
imp 2094 76
imp 2084 2095
imp 2096 76
spec 277 0 584
intro 895
mp 2084 584 2099
imp 194 887
spec 162 0 584
spec 2101 1 2102
mp 194 2103 584
subst 953 1 0 584 962
mp 886 2104 2105
intro 2106
dne 2107
intro 2108
mp 2094 2100 2109
intro 2110
mp 2097 2098 2111
intro 2112
mp 279 584 2113
intro 2114
mp 165 2082 2115
intro 2116
dne 2117
gen 2118
gen 2119
mp 281 2021 2120
intro 2121
spec 2101 17 2102
= 190 141
imp 2124 76
all 2125
imp 2126 76
imp 159 194
imp 2127 2128
spec 1375 166 1376
spec 2129 17 2130
spec 1379 1 1380
mp 84 2132 2036
mp 200 2131 2133
mp 224 584 584
intro 2135
intro 2136
mp 228 584 2137
intro 2138
dne 2139
mp 224 2134 2140
mp 245 2123 2141
refl 17
law 2143
subst 346 17 0 584 2144
mp 936 2142 2145
intro 2146
dne 2147
intro 2148
mp 241 584 2149
spec 256 1 584
mp 229 2151 584
intro 2152
intro 2153
mp 259 2150 2154
intro 2155
intro 2156
gen 2157
gen 2158
gen 2159
gen 2160
mp 267 2122 2161
intro 2162
spec 195 1 584
mp 194 2164 584
imp 993 76
all 2166
imp 2167 76
imp 1006 76
all 2169
imp 2170 76
refl 5
law 2172
subst 374 5 166 584 2173
= 7 141
imp 2175 76
all 2176
imp 2177 76
+ 1456 5
= 2179 109
imp 2180 76
all 2181
imp 2182 76
imp 2183 76
imp 2178 2184
imp 2185 76
imp 2186 76
all 2187
spec 219 1 584
spec 218 17 2189
= 7 289
imp 2191 76
all 2192
imp 2193 76
+ 1467 1
= 2195 291
imp 2196 76
imp 2194 2197
imp 2198 76
imp 2199 76
all 2200
imp 2201 76
imp 2202 76
all 2203
imp 2204 76
= 7 292
imp 2206 76
all 2207
imp 2208 76
+ 297 1
= 2210 509
imp 2211 76
imp 2209 2212
imp 2213 76
imp 2214 76
all 2215
imp 2216 76
imp 2217 76
all 2218
imp 2219 76
spec 2218 1 584
= 142 202
imp 2222 76
all 2223
imp 2224 76
imp 2225 2181
imp 2226 76
spec 2200 5 584
mp 2225 584 584
mp 2180 2229 584
intro 2230
mp 2227 2228 2231
intro 2232
mp 2202 2221 2233
intro 2234
mp 2220 584 2235
intro 2236
gen 2237
mp 2182 584 2238
intro 2239
dne 2240
intro 2241
mp 2183 584 584
intro 2243
intro 2244
mp 2185 584 2245
intro 2246
dne 2247
mp 2183 2242 2248
intro 2249
mp 2178 584 584
intro 2251
intro 2252
mp 2185 584 2253
intro 2254
dne 2255
mp 2178 2250 2256
intro 2257
mp 2186 2258 584
mp 2205 584 2259
intro 2260
gen 2261
mp 2188 2190 2262
intro 2263
dne 2264
subst 2171 166 5 2174 2265
mp 2168 584 2266
intro 2267
gen 2268
mp 169 2165 2269
intro 2270
dne 2271
intro 2272
gen 2273
gen 2274
mp 238 2163 2275
intro 2276
= 208 141
imp 2278 76
all 2279
imp 2280 76
imp 2281 76
imp 206 2282
imp 2283 76
imp 2284 76
all 2285
imp 2286 76
imp 218 2287
all 2288
= 2179 0
imp 2290 76
all 2291
imp 2292 76
imp 2293 76
imp 2178 2294
imp 2295 76
imp 2296 76
all 2297
imp 2298 76
ind 218
+ 51 0
= 2301 0
imp 2302 76
all 2303
imp 2304 76
imp 2305 76
imp 200 2306
imp 2307 76
spec 2297 0 584
spec 200 1 584
mp 200 584 2310
* 166 0
+ 2312 0
= 2313 0
spec 2303 0 584
* 6 0
+ 2316 0
= 2317 1
mul0 166
law 2319
add0 2312
law 2321
subst 2318 2312 0 2320 2322
mp 2314 2315 2323
intro 2324
mp 2305 2311 2325
intro 2326
mp 2308 2309 2327
intro 2328
mp 2299 2300 2329
+ 300 5
= 2331 202
imp 2332 76
all 2333
imp 2334 76
imp 2335 76
imp 2194 2336
imp 2337 76
imp 2338 76
all 2339
imp 2340 76
mp 212 584 584
intro 2342
intro 2343
mp 214 584 2344
intro 2345
dne 2346
* 292 1
+ 2348 5
= 2349 289
imp 2350 76
all 2351
imp 2352 76
imp 2353 76
imp 2209 2354
imp 2355 76
imp 2356 76
all 2357
imp 2358 76
= 6 202
imp 2360 76
s 141
+ 2362 1
= 2363 289
imp 2364 76
all 2365
imp 2366 76
+ 300 141
= 2368 202
imp 2369 76
all 2370
imp 2371 76
imp 2372 76
imp 2367 2373
imp 2374 76
spec 2357 6 584
= 142 289
imp 2377 76
all 2378
imp 2379 76
= 141 1
imp 2381 76
s 202
+ 2383 1
= 2384 5
imp 2385 76
all 2386
imp 2387 76
imp 2382 2388
imp 1598 2389
spec 183 6 584
spec 2390 202 2391
mp 2380 2392 584
mp 2361 2393 584
mp 2367 584 2394
+ 207 6
= 2396 141
spec 2370 1 584
+ 297 141
= 2399 1
s 208
+ 297 17
s 2402
= 2403 166
refl 2401
law 2405
subst 2404 208 17 584 2406
addS 207 5
law 2408
subst 2400 2401 141 2407 2409
mp 2397 2398 2410
intro 2411
mp 2372 2395 2412
intro 2413
mp 2375 2376 2414
intro 2415
mp 2359 584 2416
intro 2417
+ 300 0
= 2419 202
imp 2420 76
all 2421
imp 2422 76
imp 2423 76
imp 1366 2424
imp 2425 76
spec 2357 0 584
spec 200 94 584
mp 1366 584 2428
* 202 166
+ 2430 0
= 2431 141
spec 2421 166 584
+ 1890 0
= 2434 1
+ 207 202
= 1733 1
+ 57 1
+ 57 141
= 2438 2439
= 1 289
= 1 141
refl 6
law 2443
subst 2442 6 202 584 2444
refl 202
law 2446
subst 2441 202 6 2445 2447
+ 51 6
refl 2449
law 2450
subst 2440 6 202 2448 2451
subst 2437 2396 141 2410 2452
mulS 202 1
law 2454
add0 2430
law 2456
subst 2435 2430 2436 2455 2457
subst 2435 2436 141 2453 2458
mp 2432 2433 2459
intro 2460
mp 2423 2429 2461
intro 2462
mp 2426 2427 2463
intro 2464
mp 2359 584 2465
intro 2466
mp 2361 2418 2467
intro 2468
dne 2469
mp 2359 584 2470
intro 2471
gen 2472
mp 211 2347 2473
intro 2474
dne 2475
intro 2476
mp 206 584 584
intro 2478
intro 2479
mp 214 584 2480
intro 2481
dne 2482
mp 206 2477 2483
mp 2341 584 2484
intro 2485
gen 2486
mp 217 584 2487
intro 2488
dne 2489
intro 2490
gen 2491
mp 2289 2330 2492
gen 2493
mp 220 2277 2494
intro 2495
gen 2133
mp 201 2496 2497
intro 2498
spec 171 1 584
mp 165 2500 2107
intro 2501
gen 2502
mp 196 2499 2503
intro 2504
= 142 17
imp 2506 76
all 2507
imp 2508 76
spec 154 5 584
= 312 17
imp 2511 76
all 2512
imp 2513 76
imp 90 1598
imp 2514 2515
= 290 17
imp 2517 76
all 2518
imp 2519 76
imp 90 1370
imp 2520 2521
all 2522
spec 107 6 584
spec 2523 1 2524
spec 2516 5 2525
imp 335 1598
imp 103 2527
spec 183 5 584
spec 2528 1 2529
mp 90 2530 584
mp 160 2531 584
mp 159 2526 2532
mp 177 2533 584
mp 2509 2510 2534
intro 2535
dne 2536
intro 2537
intro 2538
gen 2539
gen 2540
mp 188 2505 2541
intro 2542
mp 165 2500 584
= 290 94
imp 2545 76
all 2546
imp 2547 76
spec 2546 1 584
+ 289 5
= 2550 1
= 1 115
refl 117
law 2553
subst 2552 117 17 584 2554
subst 346 17 117 2555 2144
= 2550 110
+ 189 603
+ 94 166
+ 109 6
= 1 2560
= 2560 1
+ 94 190
+ 189 5
+ 109 2564
= 2565 1
+ 189 95
+ 109 5
+ 189 2568
= 2569 190
= 110 1552
spec 15 94 584
spec 2571 1 2572
refl 2567
law 2574
subst 2570 95 603 2573 2575
+ 109 190
+ 189 110
= 2577 2578
+ 291 8
+ 5 1415
= 2580 2581
all 2582
spec 34 94 584
spec 2583 189 2584
spec 2579 1 2585
subst 2566 2567 2558 2576 2586
= 2560 110
= 6 1
+ 1 189
spec 15 1 584
spec 14 189 2591
+ 5 189
= 1 2593
= 2593 1
+ 1 0
s 2596
+ 5 0
s 2598
= 2599 166
add0 1
law 2601
refl 2597
law 2603
subst 2600 2596 1 2602 2604
addS 1 0
law 2606
subst 2595 2597 166 2605 2607
refl 2590
law 2609
subst 2594 2590 166 2608 2610
subst 2589 2590 190 2592 2611
refl 2559
law 2613
subst 2588 166 190 2612 2614
subst 2562 2563 2558 2587 2615
subst 2561 2559 2558 2616 2614
+ 189 94
+ 2618 1
+ 189 109
+ 2620 5
= 2621 1
+ 2620 1
= 2623 2578
+ 2564 1
+ 189 8
= 2625 2626
all 2627
spec 23 189 584
spec 2628 94 2629
spec 2624 1 2630
subst 2622 2567 2558 2576 2631
= 2550 13
= 289 1
+ 94 189
spec 2571 189 2572
+ 109 189
= 1 2637
= 2637 1
+ 94 0
s 2640
+ 109 0
s 2642
= 2643 166
add0 94
law 2645
refl 2641
law 2647
subst 2644 2640 94 2646 2648
addS 94 0
law 2650
subst 2639 2641 202 2649 2651
refl 2635
law 2653
subst 2638 2635 202 2652 2654
subst 2634 2635 2618 2636 2655
refl 312
law 2657
subst 2633 202 2618 2656 2658
subst 2551 2619 2558 2632 2659
subst 2551 2558 2559 2617 2660
subst 2557 166 5 2174 2661
subst 2551 117 17 2556 2662
mp 2511 2549 2663
intro 2664
mp 2548 584 2665
intro 2666
gen 2667
mp 169 2544 2668
intro 2669
dne 2670
mp 2514 584 2671
intro 2672
= 94 95
= 1 2640
+ 17 0
add0 17
law 2677
refl 2676
law 2679
subst 2675 2676 17 2678 2680
subst 2674 0 1 2105 2681
subst 1244 25 5 584 2682
mp 37 584 2683
intro 2684
dne 2685
mp 2514 584 2686
intro 2687
mp 165 2673 2688
intro 2689
dne 2690
mp 2514 584 2691
intro 2692
gen 2693
mp 89 584 2694
intro 2695
dne 2696
intro 2697
intro 2698
gen 2699
gen 2700
mp 184 2543 2701
intro 2702
imp 159 76
= 8 141
imp 2705 76
all 2706
imp 2707 76
imp 2704 2708
all 2709
imp 179 2710
all 2711
imp 84 76
= 8 0
imp 2714 76
all 2715
imp 2716 76
imp 2713 2717
all 2718
ind 179
mp 84 584 2036
intro 2721
dne 2722
intro 2723
gen 2724
mp 2719 2720 2725
= 25 202
imp 2727 76
all 2728
imp 2729 76
= 8 289
imp 2731 76
all 2732
imp 2733 76
spec 148 1 584
spec 147 17 2735
= 110 5
imp 2737 76
all 2738
imp 2739 76
imp 2740 76
imp 2741 1445
spec 2742 1 584
imp 2740 1398
spec 148 17 584
spec 2744 1 2745
mp 103 2746 584
subst 1370 166 5 2174 2747
mp 2514 584 2748
intro 2749
mp 2003 2743 2750
mp 391 2736 2751
subst 2734 166 5 2174 2752
mp 2730 584 2753
intro 2754
gen 2755
mp 169 2544 2756
intro 2757
dne 2758
mp 2708 584 2759
intro 2760
= 8 202
imp 2762 76
all 2763
imp 2764 76
spec 84 6 584
subst 2765 0 1 2105 2766
mp 2708 584 2767
intro 2768
mp 165 2761 2769
intro 2770
dne 2771
intro 2772
gen 2773
intro 2774
gen 2775
mp 2712 2726 2776
mp 180 2703 2777
intro 2778
= 166 0
imp 2780 76
= 6 166
imp 2782 76
all 2783
imp 2784 76
imp 2781 2785
imp 171 2786
all 2787
imp 2083 76
= 0 166
imp 2790 76
all 2791
imp 2792 76
imp 2789 2793
ind 171
mp 2083 584 895
intro 2796
dne 2797
intro 2798
mp 2794 2795 2799
= 166 166
spec 2783 1 584
refl 166
law 2803
mp 2801 2802 2804
intro 2805
intro 2806
intro 2807
gen 2808
mp 2788 2800 2809
mp 172 2779 2810
intro 2811
mp 159 2526 584
spec 92 1 584
spec 91 5 2814
subst 374 5 1 584 2173
mp 953 2815 2816
mp 177 2813 2817
mp 2509 2510 2818
intro 2819
intro 2820
gen 2821
gen 2822
mp 163 2812 2823
intro 2824
nz 1
law 2826
+ 5 166
= 2828 2598
+ 1 6
= 2830 2596
= 6 0
imp 2831 2832
+ 1 141
= 2834 13
= 141 5
imp 2835 2836
all 2837
spec 46 166 584
spec 2838 0 2839
spec 2833 5 2840
+ 17 6
= 2842 1
+ 141 5
= 2844 1
= 1 2676
add0 5
law 2847
refl 2598
law 2849
subst 2846 2598 5 2848 2850
subst 2845 5 2598 2851 584
+ 189 13
= 1 2844
+ 189 17
+ 2855 5
= 2856 1
+ 189 18
= 2858 190
spec 1130 1 1131
refl 2626
law 2861
subst 2859 8 13 2860 2862
+ 2855 1
+ 189 25
= 2864 2865
spec 2628 5 2629
spec 2866 1 2867
subst 2857 2626 2853 2863 2868
= 2844 13
spec 1130 189 1131
+ 17 189
= 1 2872
= 2872 1
s 2676
= 2875 166
refl 2599
law 2877
subst 2876 2598 5 2848 2878
addS 5 0
law 2880
subst 2874 2599 6 2879 2881
refl 2593
law 2883
subst 2873 2593 6 2882 2884
subst 2381 2593 2564 2871 2885
refl 7
law 2887
subst 2870 6 2564 2886 2888
subst 2845 2625 2853 2869 2889
subst 2854 7 2853 2890 2888
+ 5 190
+ 17 2564
= 2893 1
+ 17 190
= 2895 2865
+ 94 8
+ 5 95
= 2897 2898
all 2899
spec 34 5 584
spec 2900 189 2901
spec 2896 1 2902
subst 2894 2626 2853 2863 2903
= 2842 25
refl 2828
law 2906
subst 2905 166 190 2612 2907
subst 2843 2892 2853 2904 2908
subst 2843 2853 7 2891 2909
subst 2843 7 2598 2852 2910
mp 2829 2841 2911
mp 2780 2827 2912
mp 76 584 2913
intro 2914
gen 2915
mp 152 584 2916
intro 2917
dne 2918
intro 2919
gen 2920
mp 155 2825 2921
intro 2922
spec 1434 1 584
+ 202 5
= 2925 166
= 1 117
refl 25
law 2928
subst 2927 25 5 584 2929
subst 374 5 25 2930 2173
= 2925 1
+ 189 42
s 25
s 117
= 1 2935
= 2935 1
+ 42 189
+ 5 94
+ 2939 189
= 2940 1
+ 1 2855
= 2892 2626
spec 34 1 584
spec 33 189 2944
spec 2943 17 2945
+ 1 2872
+ 5 2635
= 2948 8
spec 604 189 605
refl 2947
law 2951
subst 2949 2872 2855 2950 2952
+ 2939 1
= 2954 2898
spec 23 1 584
spec 22 17 2956
spec 2955 189 2957
subst 2941 2947 2942 2953 2958
subst 2941 2942 2933 2946 2959
s 42
= 1 2940
+ 42 0
s 2963
+ 2939 0
s 2965
= 2966 166
add0 42
law 2968
refl 2964
law 2970
subst 2967 2963 42 2969 2971
addS 42 0
law 2973
subst 2941 2964 2961 2972 2974
refl 2938
law 2976
subst 2962 2938 2961 2975 2977
= 2935 166
spec 604 1 605
refl 2934
law 2981
subst 2979 25 42 2980 2982
subst 2937 2961 2938 2978 2983
subst 2937 2938 2933 2960 2984
subst 2936 2934 2933 2985 2982
+ 2618 5
= 2987 1
+ 189 117
= 2989 190
refl 2865
law 2991
subst 2990 25 42 2980 2992
= 2619 2567
spec 2628 17 2629
spec 2994 1 2995
subst 2988 2865 2933 2993 2996
= 2925 13
= 202 1
= 1 2635
= 2635 1
= 2641 166
refl 2875
law 3003
subst 3002 2676 17 2678 3004
addS 17 0
law 3006
subst 3001 2875 141 3005 3007
refl 2872
law 3009
subst 3000 2872 141 3008 3010
subst 2999 2872 2855 2950 3011
refl 142
law 3013
subst 2998 141 2855 3012 3014
subst 2932 2864 2933 2997 3015
subst 2932 2933 2934 2986 3016
subst 2926 25 5 2931 3017
mp 143 2924 3018
intro 3019
mp 1436 584 3020
intro 3021
gen 3022
mp 89 584 3023
intro 3024
dne 3025
intro 3026
gen 3027
gen 3028
mp 149 2923 3029
intro 3030
* 291 94
+ 3032 1
= 3033 128
imp 3034 76
all 3035
imp 3036 76
* 509 109
+ 3038 1
= 3039 3032
imp 3040 76
all 3041
imp 3042 76
* 5 94
+ 3044 438
+ 3032 3045
= 3046 128
spec 3041 3045 584
* 17 109
+ 3049 57
+ 3038 3050
= 3051 1121
+ 291 5
+ 509 17
= 1 3054
refl 3053
law 3056
subst 3055 3053 109 584 3057
subst 1065 109 3053 3058 1566
* 3054 5
+ 3049 3060
+ 3038 3061
* 3054 1
= 3062 3063
= 1 2568
refl 95
law 3066
subst 3065 95 17 584 3067
subst 346 17 95 3068 2144
= 3062 1
* 94 291
+ 3044 3071
+ 1627 3072
+ 57 3073
* 3053 95
* 3054 2568
= 1 3076
= 3076 1
+ 5 291
* 3079 603
+ 17 509
+ 5 109
* 3081 3082
= 3083 1
+ 57 3044
+ 1627 3071
+ 3085 3086
* 5 17
+ 3088 3049
* 5 509
* 109 509
+ 3090 3091
+ 3089 3092
= 3093 1
+ 3044 3086
+ 57 3095
+ 3049 3092
+ 3088 3097
+ 3088 1
= 3098 3099
+ 3090 1
+ 3049 3101
+ 3049 1
+ 3090 3103
= 3102 3104
+ 3071 8
+ 3071 1
+ 5 3107
= 3106 3108
all 3109
spec 34 3044 584
spec 3110 1627 3111
spec 3105 3071 3112
refl 3096
law 3114
subst 3100 3095 3073 3113 3115
+ 3089 1
+ 3088 3103
= 3117 3118
* 17 94
+ 3120 5
+ 3121 1
+ 3120 8
= 3122 3123
all 3124
spec 23 57 584
spec 3125 3044 3126
spec 3119 3086 3127
subst 3094 3096 3074 3116 3128
* 5 603
* 291 603
+ 3130 3131
* 17 3082
* 509 3082
+ 3133 3134
= 3135 1
+ 3085 3131
+ 3089 3134
= 3138 3117
= 3134 1
+ 476 3032
+ 745 3038
= 3142 1
+ 1627 3032
+ 3090 3038
= 3145 3101
* 1 509
= 518 3147
spec 59 291 584
spec 3148 94 3149
refl 3144
law 3151
subst 3146 3032 3071 3150 3152
+ 1 3038
= 3142 3154
spec 3148 1 3149
refl 3141
law 3157
subst 3155 476 1627 3156 3158
subst 3143 3144 3086 3153 3159
* 509 8
+ 745 518
= 3161 3162
* 730 8
* 730 1
+ 773 3165
= 3164 3166
all 3167
spec 67 291 584
spec 3168 1 3169
spec 3163 94 3170
subst 3140 3141 3086 3160 3171
refl 3137
law 3173
subst 3139 3131 3086 3172 3174
+ 1 3134
= 3135 3176
= 3133 1
+ 52 3044
+ 62 3049
+ 1 3049
= 3180 3181
= 63 1116
spec 59 5 584
spec 3183 1 3184
refl 3179
law 3186
subst 3182 52 57 3185 3187
* 94 8
+ 130 348
= 3189 3190
all 3191
spec 67 5 584
spec 3192 1 3193
spec 65 94 3194
subst 3178 3179 3085 3188 3195
refl 3132
law 3197
subst 3177 3130 3085 3196 3198
subst 3136 3137 3087 3175 3199
* 3081 1
+ 63 518
= 3201 3202
* 117 1
+ 348 52
= 3204 3205
all 3206
spec 73 5 584
spec 3207 291 3208
spec 3203 603 3209
subst 3084 3132 3087 3200 3210
subst 3084 3087 3074 3129 3211
* 3079 95
* 3081 2568
= 3214 3201
refl 3213
law 3216
subst 3215 95 603 2573 3217
* 1 2568
= 3076 3219
+ 1 509
= 1420 3221
spec 15 291 584
spec 3222 5 3223
refl 3075
law 3225
subst 3220 3053 3079 3224 3226
subst 3078 3213 3080 3218 3227
subst 3078 3080 3074 3212 3228
subst 3077 3075 3074 3229 3226
+ 1627 3044
+ 57 3231
+ 3071 3232
+ 3090 3049
+ 3088 3234
+ 3091 3235
= 3236 1
+ 3071 3231
+ 57 3238
+ 3091 3234
+ 3088 3240
= 3241 3099
= 3240 1
+ 3071 3044
+ 1627 3244
+ 3091 3049
+ 3090 3246
= 3247 3101
+ 3091 1
+ 1 3091
= 3249 3250
spec 15 3071 584
spec 3251 3044 3252
refl 3245
law 3254
subst 3248 3244 3072 3253 3255
+ 3091 3101
+ 3090 3249
= 3257 3258
* 291 730
+ 3260 8
+ 3260 1
+ 5 3262
= 3261 3263
all 3264
spec 34 3071 584
spec 3265 1627 3266
spec 3259 3044 3267
subst 3243 3245 3073 3256 3268
refl 3239
law 3270
subst 3242 3238 3073 3269 3271
+ 3091 3099
+ 3088 3249
= 3273 3274
spec 3265 57 3266
spec 3275 3231 3276
subst 3237 3239 3074 3272 3277
* 3053 1
+ 3044 3279
+ 3071 3280
+ 3091 3061
= 3282 3249
= 3061 1
+ 57 1627
+ 3044 3285
+ 3088 3090
+ 3049 3287
= 3288 1
+ 3044 1627
+ 57 3290
+ 3049 3090
+ 3088 3292
= 3293 3099
= 3103 3181
spec 15 3044 584
spec 3295 1627 3296
refl 3291
law 3298
subst 3294 3290 3231 3297 3299
+ 3049 3099
= 3301 3118
spec 3110 57 3111
spec 3302 1627 3303
subst 3289 3291 3232 3300 3304
= 3061 3103
= 3060 1
* 3079 1
* 3081 5
= 3309 1
+ 52 476
+ 62 745
= 3312 1
+ 57 476
+ 3088 745
= 3315 3099
refl 3314
law 3317
subst 3316 476 1627 3156 3318
+ 1 745
= 3312 3320
refl 3311
law 3322
subst 3321 52 57 3185 3323
subst 3313 3314 3285 3319 3324
spec 3203 1 3209
subst 3310 3311 3285 3325 3326
= 3060 57
refl 3279
law 3329
subst 3328 3053 3079 3224 3330
subst 3307 3308 3285 3327 3331
refl 3280
law 3333
subst 3306 3279 3285 3332 3334
subst 3284 3286 3232 3305 3335
refl 3281
law 3337
subst 3283 3280 3232 3336 3338
+ 1 3061
= 3062 3340
+ 3032 3280
refl 3342
law 3343
subst 3341 3032 3071 3150 3344
subst 3070 3281 3233 3339 3345
subst 3070 3233 3074 3278 3346
subst 3070 3074 3075 3230 3347
subst 3064 95 17 3069 3348
subst 3052 3053 109 3059 3349
mp 3047 3048 3350
intro 3351
mp 3043 584 3352
intro 3353
gen 3354
mp 98 584 3355
intro 3356
dne 3357
mp 3037 584 3358
intro 3359
gen 3360
mp 113 584 3361
intro 3362
dne 3363
intro 3364
intro 3365
gen 3366
gen 3367
gen 3368
gen 3369
mp 140 3031 3370
intro 3371
+ 291 94
+ 3373 1
= 3374 115
imp 3375 76
all 3376
imp 3377 76
+ 509 109
+ 3379 1
= 3380 3373
imp 3381 76
all 3382
imp 3383 76
+ 3373 8
= 3385 115
spec 3382 8 584
+ 3379 18
= 3388 603
+ 3054 1
= 3388 3390
= 3388 1
+ 94 291
+ 5 3393
+ 1 3394
+ 3053 95
+ 3054 2568
= 1 3397
= 3397 1
+ 3079 603
+ 3081 3082
= 3401 1
+ 1 3393
+ 5 3403
spec 2900 1 2901
spec 32 3393 3405
+ 291 603
+ 5 3407
+ 509 3082
+ 17 3409
= 3410 25
= 3409 1
+ 1 3373
+ 5 3379
= 3414 8
spec 3222 94 3223
refl 3413
law 3417
subst 3415 3373 3393 3416 3418
+ 509 8
+ 5 1420
= 3420 3421
+ 730 8
+ 730 1
+ 5 3424
= 3423 3425
all 3426
spec 34 291 584
spec 3427 1 3428
spec 3422 94 3429
subst 3412 3413 3403 3419 3430
refl 3408
law 3432
subst 3411 3407 3403 3431 3433
+ 3081 1
+ 17 1420
= 3435 3436
+ 117 1
= 3438 2897
all 3439
spec 23 5 584
spec 3440 291 3441
spec 3437 603 3442
subst 3402 3408 3404 3434 3443
subst 3402 3404 3395 3406 3444
+ 3079 95
+ 3081 2568
= 3447 3435
refl 3446
law 3449
subst 3448 95 603 2573 3450
+ 1 2568
= 3397 3452
refl 3396
law 3454
subst 3453 3053 3079 3224 3455
subst 3399 3446 3400 3451 3456
subst 3399 3400 3395 3445 3457
subst 3398 3396 3395 3458 3455
+ 3393 13
+ 109 509
+ 3461 602
= 3462 1
+ 1 3079
+ 94 3464
+ 5 3081
+ 109 3466
= 3467 1
+ 94 3079
+ 1 3469
+ 109 3081
+ 5 3471
= 3472 8
+ 109 25
+ 17 110
= 3474 3475
spec 2583 5 2584
spec 3476 291 3477
refl 3470
law 3479
subst 3473 3469 3394 3478 3480
+ 109 8
+ 5 110
= 3482 3483
spec 2583 1 2584
spec 3484 3079 3485
subst 3468 3470 3395 3481 3486
+ 291 13
+ 94 3488
+ 509 602
+ 109 3490
= 3491 110
= 3490 1
+ 1 3053
+ 5 3054
= 3495 8
refl 3494
law 3497
subst 3496 3053 3079 3224 3498
spec 3422 5 3429
subst 3493 3494 3464 3499 3500
refl 3489
law 3502
subst 3492 3488 3464 3501 3503
+ 3461 1
+ 109 1420
= 3505 3506
+ 3053 1
= 3508 2580
all 3509
spec 23 94 584
spec 3510 291 3511
spec 3507 13 3512
subst 3463 3489 3465 3504 3513
subst 3463 3465 3395 3487 3514
+ 3393 8
+ 3461 18
= 3517 3505
refl 3516
law 3519
subst 3518 8 13 2860 3520
+ 1 18
= 3388 3522
refl 3385
law 3524
subst 3523 3373 3393 3416 3525
subst 3392 3516 3460 3521 3526
subst 3392 3460 3395 3515 3527
subst 3392 3395 3396 3459 3528
subst 3391 95 17 3069 3529
subst 3389 3053 109 3059 3530
mp 3386 3387 3531
intro 3532
mp 3384 584 3533
intro 3534
gen 3535
mp 98 584 3536
intro 3537
dne 3538
mp 3378 584 3539
intro 3540
gen 3541
mp 113 584 3542
intro 3543
dne 3544
intro 3545
intro 3546
gen 3547
gen 3548
gen 3549
gen 3550
mp 127 3372 3551
intro 3552
= 110 17
imp 3554 76
all 3555
imp 3556 76
= 3482 17
spec 1417 8 584
+ 291 18
= 3560 1
= 3560 13
+ 291 17
= 1 3563
refl 2568
law 3565
subst 3564 2568 94 584 3566
refl 94
law 3568
subst 1037 94 2568 3567 3569
+ 1 3082
+ 2568 1
+ 3563 5
= 1 3573
= 3573 1
+ 3082 1
+ 17 291
+ 3577 5
= 3578 1
+ 5 1552
spec 32 109 3405
+ 17 3053
= 3582 25
= 1415 1555
spec 15 109 584
spec 3584 1 3585
refl 3483
law 3587
subst 3583 110 1552 3586 3588
+ 3577 1
+ 17 1415
= 3590 3591
spec 3440 109 3441
spec 3592 1 3593
subst 3579 3483 3580 3589 3594
subst 3579 3580 3571 3581 3595
= 3573 13
spec 3584 5 3585
refl 3572
law 3599
subst 3597 2568 3082 3598 3600
subst 3575 3576 3571 3596 3601
subst 3574 3572 3571 3602 3600
+ 109 13
+ 291 602
= 3605 1
+ 5 3563
= 3607 8
refl 3452
law 3609
subst 3608 2568 3082 3598 3610
all 3422
spec 34 109 584
spec 3612 1 3613
spec 2582 5 3614
subst 3606 3452 3571 3611 3615
= 3560 1415
refl 3482
law 3618
subst 3617 8 13 2860 3619
subst 3561 3604 3571 3616 3620
subst 3561 3571 3572 3603 3621
subst 3562 2568 94 3570 3622
subst 3561 95 17 3069 3623
mp 3558 3559 3624
intro 3625
mp 1419 584 3626
intro 3627
gen 3628
mp 98 584 3629
intro 3630
dne 3631
mp 3557 584 3632
intro 3633
gen 3634
mp 98 584 3635
intro 3636
dne 3637
intro 3638
intro 3639
gen 3640
gen 3641
gen 3642
mp 108 3553 3643
intro 3644
= 2598 1
spec 88 0 584
= 2676 1
subst 3648 5 1 584 2848
mp 3646 3647 3649
intro 3650
intro 3651
gen 3652
gen 3653
mp 93 3645 3654
intro 3655
spec 82 1 584
mp 3 3657 1199
intro 3658
gen 3659
mp 85 3656 3660
intro 3661
= 2596 1
spec 77 0 584
mp 3663 3664 2602
intro 3665
gen 3666
mp 80 3662 3667
intro 3668
* 420 5
= 3670 1
* 1 18
* 5 420
= 3673 1
+ 1116 57
+ 3044 3088
= 3676 1
+ 63 57
+ 130 3088
= 3679 986
spec 59 1 584
spec 58 5 3681
refl 3678
law 3683
subst 3680 57 52 3682 3684
+ 1 3088
= 3676 3686
spec 58 17 3681
refl 3675
law 3689
subst 3687 1116 63 3688 3690
subst 3677 3678 70 3685 3691
* 5 95
+ 3044 52
= 3693 3694
spec 67 1 584
spec 66 17 3696
spec 3695 5 3697
subst 3674 3675 70 3692 3698
* 420 1
* 1 420
= 3700 3701
spec 59 18 584
spec 3702 1 3703
subst 3671 3672 70 3699 3704
gen 3705
gen 3706
gen 3707
mp 74 3669 3708
intro 3709
* 17 2828
* 17 166
+ 62 3712
= 3711 3713
imp 65 3714
all 3715
* 5 2596
+ 52 2085
= 3717 3718
ind 65
* 17 2598
= 3721 1
= 62 1
+ 52 0
+ 62 0
= 3725 225
* 17 0
= 1 3727
mul0 5
law 3729
refl 2085
law 3731
subst 3728 2085 0 3730 3732
refl 3724
law 3734
subst 3726 0 2085 3733 3735
= 1 3725
add0 52
law 3738
subst 3737 3724 52 3739 3735
subst 3723 3724 3718 3736 3740
= 3721 63
refl 3717
law 3743
subst 3742 2596 1 2602 3744
subst 3722 52 3718 3741 3745
mp 3719 3720 3746
* 94 2842
= 3748 1
* 17 9
s 18
* 94 3751
= 3752 1
+ 61 17
* 94 18
+ 3755 94
= 3756 1
+ 64 17
+ 250 130
+ 3759 94
= 3760 1
+ 63 17
+ 62 3762
+ 130 94
+ 250 3764
= 3765 251
* 94 6
= 1 3767
mulS 17 1
law 3769
refl 3712
law 3771
subst 3768 3712 3762 3770 3772
refl 3763
law 3774
subst 3766 3762 3712 3773 3775
+ 3759 1
+ 250 986
= 3777 3778
+ 1248 1
+ 317 8
= 3780 3781
all 3782
spec 23 62 584
spec 3783 63 3784
spec 3779 17 3785
subst 3761 3763 3713 3776 3786
= 3756 603
refl 3754
law 3789
subst 3788 61 64 584 3790
subst 3757 3758 3713 3787 3791
mulS 17 8
law 3793
subst 3753 3754 3713 3792 3794
= 3748 348
addS 5 1
law 3797
refl 3711
law 3799
subst 3796 2828 9 3798 3800
subst 3749 3750 3713 3795 3801
intro 3802
gen 3803
mp 3716 3747 3804
gen 3805
gen 3806
mp 68 3710 3807
intro 3808
* 5 166
* 166 5
= 3810 3811
imp 58 3812
all 3813
* 1 0
= 3815 48
ind 58
= 2085 1
= 1 1202
spec 49 1 584
refl 48
law 3821
subst 3819 48 0 3820 3822
mul0 1
law 3824
subst 3818 0 48 3823 3825
mp 3816 3817 3826
* 17 6
= 3828 1
+ 52 5
+ 62 17
= 3831 1
+ 57 5
* 6 17
= 1 3834
spec 55 1 584
spec 54 5 3836
refl 3811
law 3838
subst 3835 3811 3833 3837 3839
= 3831 42
refl 3830
law 3842
subst 3841 52 57 584 3843
subst 3832 3833 3811 3840 3844
mulS 5 1
law 3846
subst 3829 3830 3811 3845 3847
intro 3848
gen 3849
mp 3814 3827 3850
gen 3851
mp 60 3809 3852
intro 3853
* 6 166
+ 3810 166
= 3855 3856
imp 54 3857
all 3858
+ 3815 0
= 2312 3860
ind 54
= 2316 1
+ 2085 0
= 1 3864
add0 3815
law 3866
refl 3860
law 3868
subst 3865 3860 3815 3867 3869
= 1 2085
refl 3815
law 3872
subst 3871 3815 0 3825 3873
subst 886 3815 3860 3870 3874
subst 3863 0 3860 3875 2320
mp 3861 3862 3876
* 141 6
= 3878 1
+ 1453 141
= 3880 1
+ 53 6
+ 62 5
+ 3883 141
= 3884 1
+ 53 5
s 3886
+ 3883 17
s 3888
= 3889 1
+ 3830 1
s 3891
+ 3831 5
s 3893
= 3894 1
+ 3830 166
+ 3831 6
= 3897 2830
= 1 3828
refl 3810
law 3900
subst 3899 3810 3830 3847 3901
refl 3896
law 3903
subst 3898 3830 3810 3902 3904
= 1 3897
addS 3830 1
law 3907
subst 3906 3896 3892 3908 3904
subst 3895 3896 3856 3905 3909
= 3889 166
+ 3883 1
+ 225 5
= 3912 3913
+ 1197 1
+ 251 5
= 3915 3916
all 3917
spec 29 52 584
spec 3918 1 3919
spec 3914 5 3920
refl 3887
law 3922
subst 3911 3886 3891 3921 3923
subst 3890 3892 3856 3910 3924
addS 53 5
law 3926
subst 3885 3887 3856 3925 3927
= 3880 2834
subst 3929 51 53 584 2451
subst 3881 3882 3856 3928 3930
mulS 6 1
law 3932
subst 3879 2449 3856 3931 3933
intro 3934
gen 3935
mp 3859 3877 3936
gen 3937
mp 56 3854 3938
intro 3939
* 0 166
= 3941 0
imp 49 3942
all 3943
* 0 0
= 3945 0
ind 49
mul0 0
law 3948
mp 3946 3947 3949
* 0 6
= 3951 1
+ 48 0
+ 1202 0
= 3954 1
add0 48
law 3956
subst 3955 48 0 584 3957
mulS 0 1
law 3959
subst 3952 3953 0 3958 3960
intro 3961
gen 3962
mp 3944 3950 3963
mp 50 3940 3964
intro 3965
= 95 25
imp 3967 691
= 110 8
imp 3969 779
all 3970
spec 40 17 584
spec 3971 5 3972
spec 3968 1 3973
= 117 1
= 2939 1
spec 14 5 2591
subst 3976 13 8 3977 584
subst 3975 42 8 3978 2980
mp 36 3974 3979
intro 3980
gen 3981
gen 3982
gen 3983
mp 47 3966 3984
intro 3985
+ 17 166
= 3987 2828
imp 3988 37
imp 38 3989
all 3990
= 2598 2596
imp 3992 86
ind 38
subst 3648 2596 1 2602 584
subst 334 2598 1 3995 2851
intro 3996
mp 3993 3994 3997
= 2934 9
inj 25 8
law 4000
+ 94 6
= 4002 1
subst 4003 2828 9 3798 584
= 1 4002
addS 17 1
law 4006
refl 3987
law 4008
subst 4005 3987 2934 4007 4009
subst 2937 3987 9 4004 4010
mp 3999 4001 4011
mp 36 584 4012
intro 4013
intro 4014
gen 4015
mp 3991 3998 4016
gen 4017
gen 4018
mp 41 3986 4019
intro 4020
+ 94 18
= 4022 1
+ 420 5
= 4024 1
+ 602 1
+ 17 94
+ 4027 1
+ 17 95
= 4028 4029
spec 3440 17 3441
spec 4030 1 4031
= 4024 13
refl 19
law 4034
subst 4033 18 602 606 4035
subst 4025 4026 31 4032 4036
= 1 4024
+ 420 1
+ 94 25
= 4039 4040
= 3572 3482
all 4042
spec 23 17 584
spec 4043 5 4044
spec 4041 1 4045
subst 4038 19 20 4046 4035
subst 4023 19 31 4037 4047
gen 4048
gen 4049
gen 4050
mp 35 4021 4051
intro 4052
+ 17 13
+ 117 17
= 1 4055
spec 4043 1 4044
spec 3439 5 4057
refl 26
law 4059
subst 4056 26 4054 4058 4060
= 4022 95
refl 20
law 4063
subst 4062 8 13 2860 4064
subst 4023 4054 26 4061 4065
subst 4025 20 26 4066 4046
gen 4067
gen 4068
gen 4069
mp 30 4053 4070
intro 4071
+ 18 166
+ 17 2828
= 4073 4074
imp 21 4075
all 4076
+ 8 0
+ 5 2596
= 4078 4079
ind 21
+ 18 0
= 4082 1
= 18 25
= 1 2598
refl 2596
law 4086
subst 4085 2596 1 2602 4087
refl 8
law 4089
subst 4084 1 2596 4088 4090
add0 8
law 4092
subst 4083 8 4079 4091 4093
mp 4080 4081 4094
+ 420 6
= 4096 1
s 19
s 4024
= 4099 1
s 20
s 4022
= 4102 1
+ 17 9
+ 94 3751
= 4105 95
= 1 2842
subst 4107 2828 9 3798 2907
refl 4104
law 4109
subst 4106 9 2828 4108 4110
= 1 4105
addS 17 8
law 4113
subst 4112 4104 4101 4114 4110
subst 4103 4104 4074 4111 4115
= 4099 166
refl 4098
law 4118
subst 4117 19 20 584 4119
subst 4100 4101 4074 4116 4120
addS 18 1
law 4122
subst 4097 4098 4074 4121 4123
intro 4124
gen 4125
mp 4077 4095 4126
gen 4127
gen 4128
mp 24 4072 4129
intro 4130
+ 166 5
= 2828 4132
imp 14 4133
all 4134
= 2596 2
ind 14
+ 0 5
= 1 4138
refl 2
law 4140
subst 4139 2 1 1199 4141
subst 3646 1 2 4142 2602
mp 4136 4137 4143
= 3751 1
s 13
+ 6 17
= 1 4147
spec 11 1 584
spec 10 5 4149
refl 4132
law 4151
subst 4148 4132 4146 4150 4152
= 3751 166
refl 9
law 4155
subst 4154 8 13 584 4156
subst 4145 4146 4132 4153 4157
subst 2843 9 4132 4158 3798
intro 4159
gen 4160
mp 4135 4144 4161
gen 4162
mp 16 4131 4163
intro 4164
+ 6 166
s 2828
= 4166 4167
imp 10 4168
all 4169
+ 166 0
= 4171 2597
ind 10
+ 6 0
= 4174 1
subst 2782 1 2596 4088 2804
add0 166
law 4177
subst 4175 166 2597 4176 4178
mp 4172 4173 4179
+ 141 6
= 4181 1
s 7
s 2844
= 4184 1
s 9
s 3751
= 4187 166
refl 4186
law 4189
subst 4188 9 2828 4108 4190
= 4184 166
refl 4183
law 4193
subst 4192 7 9 584 4194
subst 4185 4186 4167 4191 4195
addS 6 1
law 4197
subst 4182 4183 4167 4196 4198
intro 4199
gen 4200
mp 4170 4180 4201
gen 4202
mp 12 4165 4203
intro 4204
+ 0 166
= 4206 166
imp 3 4207
all 4208
+ 0 0
= 4210 0
ind 3
add0 0
law 4213
mp 4211 4212 4214
+ 0 6
= 4216 1
s 2
s 4138
= 4219 166
refl 4218
law 4221
subst 4220 2 1 584 4222
addS 0 1
law 4224
subst 4217 4218 166 4223 4225
intro 4226
gen 4227
mp 4209 4215 4228
mp 4 4205 4229"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = 0) → (n3 = (n1 + n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (n1 + n2)) + n4) = n0) → False)) → False) → (n3 = (n1 + n2)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 = 0) → (n3 = (n1 + n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n1 + n2)))))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (n1 + n2)) + n4) = n0)) → (n3 = (n1 + n2)))))))))) :=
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
