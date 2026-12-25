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
s 1
= 2 0
v n0
= 4 0
imp 3 5
+ 1 4
= 7 2
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 4
= 15 2
imp 16 9
all 17
imp 18 9
* 2 13
+ 20 4
v n2
* 2 22
= 21 23
imp 24 9
imp 19 25
imp 26 9
imp 27 9
all 28
imp 29 9
imp 12 30
imp 31 9
imp 6 32
imp 33 9
= 4 13
imp 34 35
all 36
all 37"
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
s 57
* 476 8
+ 477 0
* 476 20
= 478 479
imp 480 95
all 481
imp 482 95
= 476 1
imp 484 183
= 208 476
imp 486 95
all 487
imp 488 95
= 10 476
imp 490 95
all 491
imp 492 95
imp 493 481
imp 494 95
imp 495 95
all 496
imp 497 95
imp 489 498
hyp
= 8 20
= 28 113
imp 502 95
all 503
imp 504 95
= 11 113
imp 506 95
all 507
imp 508 95
imp 509 358
imp 122 510
spec 206 8 500
spec 511 20 512
= 336 20
imp 514 95
all 515
imp 516 95
imp 517 95
= 314 8
imp 519 95
all 520
imp 521 95
imp 522 95
= 11 128
imp 524 95
all 525
imp 526 95
imp 523 527
spec 451 20 500
spec 528 8 529
* 476 113
* 20 476
+ 531 532
s 533
+ 534 0
= 535 533
imp 536 95
all 537
imp 538 95
* 8 476
+ 479 540
spec 173 541 500
* 220 476
+ 479 543
+ 544 0
= 545 533
imp 546 95
all 547
imp 548 95
= 535 544
imp 550 95
all 551
imp 552 95
* 476 128
* 113 476
+ 554 555
s 556
+ 557 0
* 313 476
+ 531 559
= 558 560
imp 561 95
all 562
imp 563 95
+ 560 0
= 565 8
imp 566 95
all 567
imp 568 95
= 558 8
imp 570 95
all 571
imp 572 95
imp 569 573
imp 564 574
* 476 315
* 128 476
+ 576 577
s 578
+ 579 0
= 580 20
imp 581 95
all 582
imp 583 95
= 580 8
imp 585 95
all 586
imp 587 95
imp 109 588
imp 584 589
all 590
* 160 476
+ 477 592
s 541
spec 126 594 500
spec 591 593 595
spec 575 541 596
+ 594 57
= 598 593
spec 551 57 500
+ 534 57
= 601 0
+ 479 476
+ 477 603
+ 54 604
= 0 544
= 544 0
+ 422 1
+ 477 608
+ 54 609
* 1 8
+ 611 603
+ 54 612
+ 610 613
+ 609 612
= 615 604
+ 1 1
= 617 1
* 1 113
+ 619 1
+ 479 620
+ 531 476
+ 422 622
+ 621 623
+ 479 622
= 624 625
+ 54 621
+ 54 623
+ 627 628
+ 54 625
= 629 630
imp 626 631
imp 618 632
* 1 128
+ 634 1
+ 531 635
+ 554 476
+ 619 637
+ 636 638
= 639 8
+ 54 636
+ 54 638
+ 641 642
+ 54 8
= 643 644
imp 640 645
imp 618 646
all 647
= 617 20
* 1 315
+ 650 1
+ 554 651
+ 576 476
+ 634 653
+ 652 654
= 655 8
+ 54 652
+ 54 654
+ 657 658
= 659 293
imp 656 660
imp 649 661
all 662
all 663
* 1 429
+ 665 1
+ 576 666
+ 667 113
= 668 8
+ 54 667
+ 54 113
+ 670 671
= 672 293
imp 669 673
imp 649 674
all 675
all 676
all 677
+ 54 128
+ 679 671
= 680 293
imp 433 681
imp 649 682
all 683
all 684
all 685
all 686
+ 1 315
= 688 20
+ 679 437
= 690 293
imp 433 691
imp 689 692
all 693
all 694
all 695
all 696
all 697
spec 447 1 500
spec 698 1 699
spec 687 609 700
spec 678 612 701
spec 664 1 702
spec 648 604 703
spec 633 0 704
spec 3 1 500
mp 618 705 706
+ 608 603
= 708 603
+ 476 1
= 710 476
+ 620 622
= 712 622
* 476 0
+ 714 620
+ 54 622
+ 715 716
+ 714 622
= 717 718
imp 713 719
imp 711 720
+ 635 637
= 722 8
+ 714 635
+ 54 637
+ 724 725
+ 714 8
= 726 727
imp 723 728
imp 711 729
all 730
= 710 20
+ 651 653
= 733 8
+ 714 651
+ 54 653
+ 735 736
= 737 293
imp 734 738
imp 732 739
all 740
all 741
+ 666 113
= 743 8
+ 714 666
+ 745 671
= 746 293
imp 744 747
imp 732 748
all 749
all 750
all 751
+ 714 128
+ 753 671
= 754 293
imp 433 755
imp 732 756
all 757
all 758
all 759
all 760
+ 476 315
= 762 20
+ 753 437
= 764 293
imp 433 765
imp 763 766
all 767
all 768
all 769
all 770
all 771
spec 447 476 500
spec 772 1 773
spec 761 608 774
spec 752 603 775
spec 742 476 776
spec 731 603 777
spec 721 8 778
spec 3 476 500
mp 711 779 780
+ 1 476
= 782 476
+ 54 1
+ 714 476
+ 784 785
= 786 785
imp 783 787
imp 783 788
= 782 8
= 786 727
imp 790 791
imp 783 792
all 793
= 782 20
= 786 293
imp 790 796
imp 795 797
all 798
all 799
+ 1 113
= 801 8
+ 714 113
+ 784 803
= 804 293
imp 802 805
imp 795 806
all 807
all 808
all 809
+ 679 803
= 811 293
imp 433 812
imp 795 813
all 814
all 815
all 816
all 817
spec 698 476 699
spec 818 1 819
spec 810 476 820
spec 800 476 821
spec 794 476 822
spec 789 20 823
spec 6 476 500
mp 783 824 825
mp 783 826 825
mp 709 781 827
mp 616 707 828
= 592 613
= 477 610
+ 611 621
= 479 832
= 543 0
+ 832 0
= 544 835
imp 834 836
imp 833 837
= 531 8
= 559 0
= 560 11
imp 840 841
imp 839 842
all 843
= 554 8
+ 554 20
= 846 11
imp 358 847
imp 845 848
all 849
all 850
spec 418 477 500
spec 851 592 852
spec 844 610 853
spec 838 613 854
= 479 0
* 57 8
+ 857 608
+ 54 858
* 476 859
* 476 858
= 861 609
* 476 1
= 863 1
* 57 20
+ 865 620
* 476 866
= 867 621
+ 54 866
* 476 869
= 870 627
imp 868 871
imp 864 872
* 57 113
+ 874 635
* 476 875
= 876 8
+ 54 875
* 476 878
= 879 644
imp 877 880
imp 864 881
all 882
= 863 20
* 57 128
+ 885 651
* 476 886
= 887 8
+ 54 886
* 476 889
= 890 293
imp 888 891
imp 884 892
all 893
all 894
* 476 671
= 896 293
imp 839 897
imp 884 898
all 899
all 900
all 901
= 554 20
* 476 465
= 904 293
imp 839 905
imp 903 906
all 907
all 908
all 909
all 910
spec 474 476 500
spec 911 1 912
spec 902 858 913
spec 895 1 914
spec 883 609 915
spec 873 0 916
spec 52 476 500
mp 864 917 918
* 476 608
= 920 608
* 476 57
= 922 476
* 476 620
= 924 620
+ 61 620
* 476 926
= 927 715
imp 925 928
imp 923 929
* 476 635
= 931 8
+ 61 635
* 476 933
= 934 727
imp 932 935
imp 923 936
all 937
= 922 20
* 476 651
= 940 8
+ 61 651
* 476 942
= 943 293
imp 941 944
imp 939 945
all 946
all 947
+ 61 113
* 476 949
= 950 293
imp 839 951
imp 939 952
all 953
all 954
all 955
spec 911 57 912
spec 956 608 957
spec 948 476 958
spec 938 608 959
spec 930 8 960
spec 59 476 500
mp 923 961 962
* 476 784
= 964 784
imp 864 965
imp 864 966
= 863 8
= 964 644
imp 968 969
imp 864 970
all 971
= 964 293
imp 968 973
imp 884 974
all 975
all 976
spec 902 1 913
spec 977 1 978
spec 972 1 979
spec 967 20 980
mp 864 981 918
mp 864 982 918
mp 921 963 983
mp 862 919 984
= 8 859
= 476 476
= 479 714
imp 358 988
imp 987 989
= 476 8
= 113 0
= 531 65
imp 992 993
imp 991 994
all 995
= 479 65
imp 358 997
imp 991 998
all 999
all 1000
spec 458 476 500
spec 1001 8 1002
spec 996 476 1003
spec 990 859 1004
refl 476
law 1006
mp 987 1005 1007
+ 611 866
= 0 1009
= 1009 0
+ 1 8
spec 6 8 500
+ 1 858
+ 1 866
= 1015 5
= 866 0
+ 8 1
add0 8
law 1019
+ 8 608
+ 20 620
= 1022 28
= 620 0
add0 1
law 1025
= 620 2
spec 55 20 500
refl 608
law 1029
subst 1027 422 1 1028 1030
subst 1024 617 1 1026 1031
refl 1021
law 1033
subst 1023 608 1 1032 1034
+ 0 620
= 866 1036
spec 62 8 500
refl 858
law 1039
subst 1037 857 8 1038 1040
subst 1017 1021 1018 1035 1041
subst 1017 1018 8 1020 1042
refl 1014
law 1044
subst 1016 858 8 1043 1045
+ 0 866
= 1009 1047
spec 55 0 500
refl 859
law 1050
subst 1048 54 1 1049 1051
subst 1011 1014 1012 1046 1052
subst 1011 1012 8 1013 1053
subst 1010 859 8 1054 1051
mp 986 1008 1055
subst 856 860 610 985 1056
mp 831 855 1057
* 476 160
* 476 220
= 1060 0
+ 865 57
+ 611 1062
+ 54 1063
* 476 1064
* 476 1063
= 1066 612
+ 874 57
+ 422 1068
* 476 1069
= 1070 623
+ 54 1069
* 476 1072
= 1073 628
imp 1071 1074
imp 864 1075
+ 885 57
+ 619 1077
* 476 1078
= 1079 8
+ 54 1078
* 476 1081
= 1082 644
imp 1080 1083
imp 864 1084
all 1085
* 57 315
+ 1087 57
+ 634 1088
* 476 1089
= 1090 8
+ 54 1089
* 476 1092
= 1093 293
imp 1091 1094
imp 884 1095
all 1096
all 1097
spec 902 1063 913
spec 1098 1 1099
spec 1086 612 1100
spec 1076 0 1101
mp 864 1102 918
* 476 1062
= 1104 603
* 476 1068
= 1106 622
+ 54 1068
* 476 1108
= 1109 716
imp 1107 1110
imp 864 1111
* 476 1077
= 1113 8
+ 54 1077
* 476 1115
= 1116 644
imp 1114 1117
imp 864 1118
all 1119
* 476 1088
= 1121 8
+ 54 1088
* 476 1123
= 1124 293
imp 1122 1125
imp 884 1126
all 1127
all 1128
spec 902 1062 913
spec 1129 1 1130
spec 1120 603 1131
spec 1112 8 1132
mp 864 1133 918
+ 61 57
* 476 1135
= 1136 785
imp 923 1137
imp 923 1138
= 922 8
= 1136 727
imp 1140 1141
imp 923 1142
all 1143
= 1136 293
imp 1140 1145
imp 939 1146
all 1147
all 1148
spec 956 57 957
spec 1149 476 1150
spec 1144 476 1151
spec 1139 20 1152
mp 923 1153 962
mp 923 1154 962
mp 1105 1134 1155
mp 1067 1103 1156
= 160 1064
= 220 0
= 1060 714
imp 1159 1160
imp 987 1161
= 313 0
* 476 313
= 1164 65
imp 1163 1165
imp 991 1166
all 1167
spec 1001 160 1002
spec 1168 476 1169
spec 1162 1064 1170
mp 987 1171 1007
+ 57 20
+ 57 113
= 1174 0
+ 422 57
+ 611 1176
+ 54 1177
+ 865 1
+ 611 1179
+ 54 1180
+ 1178 1181
+ 1177 1180
= 1183 1063
+ 619 57
+ 422 1185
+ 874 1
+ 422 1187
+ 1186 1188
= 1189 1069
+ 54 1186
+ 54 1188
+ 1191 1192
= 1193 1072
imp 1190 1194
imp 618 1195
+ 634 57
+ 619 1197
+ 885 1
+ 619 1199
+ 1198 1200
= 1201 8
+ 54 1198
+ 54 1200
+ 1203 1204
= 1205 644
imp 1202 1206
imp 618 1207
all 1208
+ 650 57
+ 634 1210
+ 1087 1
+ 634 1212
+ 1211 1213
= 1214 8
+ 54 1211
+ 54 1213
+ 1216 1217
= 1218 293
imp 1215 1219
imp 649 1220
all 1221
all 1222
+ 665 57
+ 650 1224
+ 1225 113
= 1226 8
+ 54 1225
+ 1228 671
= 1229 293
imp 1227 1230
imp 649 1231
all 1232
all 1233
all 1234
spec 687 1177 700
spec 1235 1180 1236
spec 1223 1 1237
spec 1209 1063 1238
spec 1196 0 1239
mp 618 1240 706
+ 1176 1179
= 1242 1062
+ 1185 1187
= 1244 1068
+ 54 1185
+ 54 1187
+ 1246 1247
= 1248 1108
imp 1245 1249
imp 618 1250
+ 1197 1199
= 1252 8
+ 54 1197
+ 54 1199
+ 1254 1255
= 1256 644
imp 1253 1257
imp 618 1258
all 1259
+ 1210 1212
= 1261 8
+ 54 1210
+ 54 1212
+ 1263 1264
= 1265 293
imp 1262 1266
imp 649 1267
all 1268
all 1269
+ 1224 113
= 1271 8
+ 54 1224
+ 1273 671
= 1274 293
imp 1272 1275
imp 649 1276
all 1277
all 1278
all 1279
spec 687 1176 700
spec 1280 1179 1281
spec 1270 1 1282
spec 1260 1062 1283
spec 1251 8 1284
mp 618 1285 706
+ 57 1
= 1287 57
+ 1 57
= 1289 57
+ 54 57
+ 61 1
+ 1291 1292
= 1293 1135
imp 1288 1294
imp 1290 1295
= 1287 8
+ 61 8
= 1293 1298
imp 1297 1299
imp 1290 1300
all 1301
= 1289 20
= 1293 293
imp 1297 1304
imp 1303 1305
all 1306
all 1307
= 1174 8
+ 1291 949
= 1310 293
imp 1309 1311
imp 1303 1312
all 1313
all 1314
all 1315
+ 679 949
= 1317 293
imp 433 1318
imp 1303 1319
all 1320
all 1321
all 1322
all 1323
spec 698 57 699
spec 1324 57 1325
spec 1316 1 1326
spec 1308 57 1327
spec 1302 57 1328
spec 1296 20 1329
spec 6 57 500
mp 1290 1330 1331
spec 3 57 500
mp 1288 1332 1333
mp 1243 1286 1334
mp 1184 1241 1335
= 20 1181
= 57 1178
+ 611 1186
= 57 1339
+ 1339 0
= 1174 1341
imp 992 1342
imp 1340 1343
= 57 8
= 128 0
+ 57 128
= 1347 11
imp 1346 1348
imp 1345 1349
all 1350
= 1173 11
imp 358 1352
imp 1345 1353
all 1354
all 1355
spec 418 57 500
spec 1356 20 1357
spec 1351 1178 1358
spec 1344 1181 1359
= 57 1177
= 57 0
+ 611 0
= 57 1363
imp 1362 1364
spec 427 0 500
spec 426 57 1366
spec 1365 1177 1367
= 57 1176
= 57 423
imp 1362 1370
+ 619 0
= 8 1372
imp 105 1373
all 1374
spec 427 8 500
spec 1375 57 1376
spec 1371 1176 1377
= 57 57
= 57 1372
imp 1362 1380
+ 634 0
= 8 1382
imp 105 1383
all 1384
spec 427 20 500
spec 1385 57 1386
spec 1381 57 1387
refl 57
law 1389
mp 1379 1388 1390
mp 1369 1378 1391
mp 1361 1368 1392
mp 1338 1360 1393
+ 611 1188
= 0 1395
= 1395 0
+ 1 20
spec 6 20 500
+ 1 1180
+ 1 1188
= 1401 5
= 1188 0
+ 1 1179
+ 1 1187
= 1405 5
= 1187 0
+ 20 1
add0 20
law 1409
= 1187 2
spec 62 20 500
refl 1179
law 1413
subst 1411 865 20 1412 1414
subst 1407 1408 20 1410 1415
refl 1404
law 1417
subst 1406 1179 20 1416 1418
+ 0 1187
= 1188 1420
spec 55 8 500
refl 1180
law 1423
subst 1421 611 1 1422 1424
subst 1403 1404 1398 1419 1425
subst 1403 1398 20 1399 1426
refl 1400
law 1428
subst 1402 1180 20 1427 1429
+ 0 1188
= 1395 1431
refl 1181
law 1433
subst 1432 54 1 1049 1434
subst 1397 1400 1398 1430 1435
subst 1397 1398 20 1399 1436
subst 1396 1181 20 1437 1434
mp 1337 1394 1438
subst 1175 1182 1064 1336 1439
spec 420 20 500
subst 1159 1173 1064 1440 1441
mp 1158 1172 1442
subst 1061 1065 613 1157 1443
* 0 220
= 225 1445
spec 72 160 500
spec 1446 476 1447
subst 834 1059 613 1444 1448
mp 830 1058 1449
subst 607 614 605 829 1450
refl 593
law 1452
subst 606 593 605 1451 1453
+ 479 57
+ 477 1455
+ 54 1456
+ 1457 1178
+ 1456 1177
= 1459 604
+ 531 57
+ 479 1461
+ 1462 1186
= 1463 625
+ 54 1462
+ 1465 1191
= 1466 630
imp 1464 1467
imp 618 1468
+ 554 57
+ 531 1470
+ 1471 1198
= 1472 8
+ 54 1471
+ 1474 1203
= 1475 644
imp 1473 1476
imp 618 1477
all 1478
+ 576 57
+ 554 1480
+ 1481 1211
= 1482 8
+ 54 1481
+ 1484 1216
= 1485 293
imp 1483 1486
imp 649 1487
all 1488
all 1489
* 476 429
+ 1491 57
+ 576 1492
+ 1493 113
= 1494 8
+ 54 1493
+ 1496 671
= 1497 293
imp 1495 1498
imp 649 1499
all 1500
all 1501
all 1502
spec 687 1456 700
spec 1503 1177 1504
spec 1490 1 1505
spec 1479 604 1506
spec 1469 0 1507
mp 618 1508 706
+ 1455 1176
= 1510 603
+ 1461 1185
= 1512 622
+ 714 1461
+ 1514 1246
= 1515 718
imp 1513 1516
imp 711 1517
+ 1470 1197
= 1519 8
+ 714 1470
+ 1521 1254
= 1522 727
imp 1520 1523
imp 711 1524
all 1525
+ 1480 1210
= 1527 8
+ 714 1480
+ 1529 1263
= 1530 293
imp 1528 1531
imp 732 1532
all 1533
all 1534
+ 1492 113
= 1536 8
+ 714 1492
+ 1538 671
= 1539 293
imp 1537 1540
imp 732 1541
all 1542
all 1543
all 1544
spec 761 1455 774
spec 1545 1176 1546
spec 1535 476 1547
spec 1526 603 1548
spec 1518 8 1549
mp 711 1550 780
+ 57 57
= 1552 476
+ 714 57
+ 1554 1291
= 1555 785
imp 1553 1556
imp 711 1557
= 1552 8
= 1555 727
imp 1559 1560
imp 711 1561
all 1562
= 1555 293
imp 1559 1564
imp 732 1565
all 1566
all 1567
+ 1554 671
= 1569 293
imp 1309 1570
imp 732 1571
all 1572
all 1573
all 1574
spec 761 57 774
spec 1575 57 1576
spec 1568 476 1577
spec 1563 476 1578
spec 1558 20 1579
mp 711 1580 780
= 1552 0
s 1287
= 1583 185
refl 1583
law 1585
subst 1584 1287 57 1333 1586
addS 57 1
law 1588
subst 1582 1583 476 1587 1589
mp 1553 1581 1590
mp 1511 1551 1591
mp 1460 1509 1592
= 594 1457
+ 611 1462
= 534 1595
+ 1595 0
= 601 1597
imp 1362 1598
imp 1596 1599
= 557 8
+ 557 57
= 1602 11
imp 1362 1603
imp 1601 1604
all 1605
= 579 8
+ 579 20
= 1608 11
imp 358 1609
imp 1607 1610
all 1611
all 1612
spec 418 594 500
spec 1613 57 1614
spec 1606 1457 1615
spec 1600 1178 1616
= 534 0
+ 57 541
+ 57 533
= 1620 0
+ 479 1
+ 477 1622
+ 54 1623
+ 1178 1624
+ 1177 1623
= 1626 1456
+ 531 1
+ 479 1628
+ 1186 1629
= 1630 1462
+ 54 1629
+ 1191 1632
= 1633 1465
imp 1631 1634
imp 618 1635
+ 554 1
+ 531 1637
+ 1198 1638
= 1639 8
+ 54 1638
+ 1203 1641
= 1642 644
imp 1640 1643
imp 618 1644
all 1645
+ 576 1
+ 554 1647
+ 1211 1648
= 1649 8
+ 54 1648
+ 1216 1651
= 1652 293
imp 1650 1653
imp 649 1654
all 1655
all 1656
spec 1235 1623 1236
spec 1657 1 1658
spec 1646 1456 1659
spec 1636 0 1660
mp 618 1661 706
+ 1176 1622
= 1663 1455
+ 1185 1628
= 1665 1461
+ 714 1628
+ 1246 1667
= 1668 1514
imp 1666 1669
imp 783 1670
+ 1197 1637
= 1672 8
+ 714 1637
+ 1254 1674
= 1675 727
imp 1673 1676
imp 783 1677
all 1678
+ 1210 1647
= 1680 8
+ 714 1647
+ 1263 1682
= 1683 293
imp 1681 1684
imp 795 1685
all 1686
all 1687
+ 1273 803
= 1689 293
imp 1272 1690
imp 795 1691
all 1692
all 1693
all 1694
spec 818 1176 819
spec 1695 1622 1696
spec 1688 476 1697
spec 1679 1455 1698
spec 1671 8 1699
mp 783 1700 825
+ 714 1
+ 1291 1702
= 1703 1554
imp 1288 1704
imp 783 1705
= 1703 727
imp 1297 1707
imp 783 1708
all 1709
= 1703 293
imp 1297 1711
imp 795 1712
all 1713
all 1714
+ 1291 803
= 1716 293
imp 1309 1717
imp 795 1718
all 1719
all 1720
all 1721
spec 818 57 819
spec 1722 1 1723
spec 1715 476 1724
spec 1710 57 1725
spec 1706 20 1726
mp 783 1727 825
mp 1288 1728 1333
mp 1664 1701 1729
mp 1627 1662 1730
= 541 1624
= 533 0
= 1620 1341
imp 1733 1734
imp 1340 1735
= 556 0
+ 57 556
= 1738 11
imp 1737 1739
imp 1345 1740
all 1741
spec 1356 541 1357
spec 1742 1178 1743
spec 1736 1624 1744
mp 1338 1745 1393
+ 611 1622
+ 54 1747
+ 1748 610
+ 1747 609
= 1750 1623
+ 422 1628
+ 1752 621
= 1753 1629
+ 54 1752
+ 1755 627
= 1756 1632
imp 1754 1757
imp 618 1758
+ 619 1637
+ 1760 636
= 1761 8
+ 54 1760
+ 1763 641
= 1764 644
imp 1762 1765
imp 618 1766
all 1767
+ 634 1647
+ 1769 652
= 1770 8
+ 54 1769
+ 1772 657
= 1773 293
imp 1771 1774
imp 649 1775
all 1776
all 1777
+ 1491 1
+ 650 1779
+ 1780 113
= 1781 8
+ 54 1780
+ 1783 671
= 1784 293
imp 1782 1785
imp 649 1786
all 1787
all 1788
all 1789
spec 687 1747 700
spec 1790 609 1791
spec 1778 1 1792
spec 1768 1623 1793
spec 1759 0 1794
mp 618 1795 706
+ 1622 608
= 1797 1622
+ 1628 620
= 1799 1628
+ 54 1628
+ 1801 715
= 1802 1667
imp 1800 1803
imp 783 1804
+ 1637 635
= 1806 8
+ 54 1637
+ 1808 724
= 1809 727
imp 1807 1810
imp 783 1811
all 1812
+ 1647 651
= 1814 8
+ 54 1647
+ 1816 735
= 1817 293
imp 1815 1818
imp 795 1819
all 1820
all 1821
+ 1779 113
= 1823 8
+ 54 1779
+ 1825 803
= 1826 293
imp 1824 1827
imp 795 1828
all 1829
all 1830
all 1831
spec 818 1622 819
spec 1832 608 1833
spec 1822 476 1834
spec 1813 1622 1835
spec 1805 8 1836
mp 783 1837 825
+ 1702 784
= 1839 1702
imp 618 1840
imp 711 1841
= 617 8
= 1839 727
imp 1843 1844
imp 711 1845
all 1846
= 1839 293
imp 1843 1848
imp 732 1849
all 1850
all 1851
+ 1702 671
= 1853 293
imp 802 1854
imp 732 1855
all 1856
all 1857
all 1858
spec 761 1 774
spec 1859 1 1860
spec 1852 476 1861
spec 1847 1 1862
spec 1842 20 1863
mp 711 1864 780
mp 618 1865 706
mp 1798 1838 1866
mp 1751 1796 1867
= 540 610
= 479 1748
+ 611 1752
= 531 1871
= 532 0
+ 1871 0
= 533 1874
imp 1873 1875
imp 1872 1876
= 555 0
= 556 11
imp 1878 1879
imp 845 1880
all 1881
= 576 8
+ 576 20
= 1884 11
imp 358 1885
imp 1883 1886
all 1887
all 1888
spec 418 479 500
spec 1889 540 1890
spec 1882 1748 1891
spec 1877 610 1892
= 531 0
* 476 1181
* 476 1180
= 1896 1747
* 476 1188
= 1898 1752
* 476 1192
= 1900 1755
imp 1899 1901
imp 864 1902
* 476 1200
= 1904 8
* 476 1204
= 1906 644
imp 1905 1907
imp 864 1908
all 1909
* 476 1213
= 1911 8
* 476 1217
= 1913 293
imp 1912 1914
imp 884 1915
all 1916
all 1917
spec 902 1180 913
spec 1918 1 1919
spec 1910 1747 1920
spec 1903 0 1921
mp 864 1922 918
* 476 1179
= 1924 1622
* 476 1187
= 1926 1628
* 476 1247
= 1928 1801
imp 1927 1929
imp 864 1930
* 476 1199
= 1932 8
* 476 1255
= 1934 644
imp 1933 1935
imp 864 1936
all 1937
* 476 1212
= 1939 8
* 476 1264
= 1941 293
imp 1940 1942
imp 884 1943
all 1944
all 1945
spec 902 1179 913
spec 1946 1 1947
spec 1938 1622 1948
spec 1931 8 1949
mp 864 1950 918
* 476 1292
= 1952 1702
imp 864 1953
imp 923 1954
= 1952 727
imp 968 1956
imp 923 1957
all 1958
= 1952 293
imp 968 1960
imp 939 1961
all 1962
all 1963
spec 956 1 957
spec 1964 476 1965
spec 1959 1 1966
spec 1955 20 1967
mp 923 1968 962
mp 864 1969 918
mp 1925 1951 1970
mp 1897 1923 1971
= 531 714
imp 992 1973
imp 987 1974
= 554 65
imp 1346 1976
imp 991 1977
all 1978
spec 1001 20 1002
spec 1979 476 1980
spec 1975 1181 1981
mp 987 1982 1007
mp 1337 1983 1438
subst 1894 1895 1748 1972 1984
mp 1870 1893 1985
* 0 20
= 76 1987
spec 72 8 500
spec 1988 476 1989
subst 1873 477 610 1057 1990
mp 1869 1986 1991
subst 1733 1749 1624 1868 1992
mp 1732 1746 1993
subst 1621 1625 1457 1731 1994
spec 420 541 500
subst 1618 1619 1457 1995 1996
mp 1594 1617 1997
mp 1338 1998 1393
subst 602 1458 605 1593 1999
subst 602 605 593 1454 2000
mp 599 600 2001
intro 2002
mp 553 597 2003
+ 543 0
= 2005 532
imp 2006 95
all 2007
imp 2008 95
+ 479 0
= 2010 531
imp 2011 95
all 2012
imp 2013 95
+ 531 0
= 2015 554
imp 2016 95
all 2017
imp 2018 95
+ 559 0
= 2020 8
imp 2021 95
all 2022
imp 2023 95
+ 554 8
= 565 2025
imp 2026 95
all 2027
imp 2028 95
imp 2024 2029
imp 2019 2030
+ 554 0
= 2032 576
imp 2033 95
all 2034
imp 2035 95
+ 846 0
+ 576 8
= 2037 2038
imp 2039 95
all 2040
imp 2041 95
imp 109 2042
imp 2036 2043
all 2044
+ 576 0
= 2046 113
imp 2047 95
all 2048
imp 2049 95
+ 1884 0
= 2051 136
imp 2052 95
all 2053
imp 2054 95
imp 109 2055
imp 2050 2056
all 2057
all 2058
spec 145 477 500
spec 2059 479 2060
spec 2045 592 2061
spec 2031 540 2062
mp 2014 2063 500
+ 476 0
= 2065 476
imp 2066 95
all 2067
imp 2068 95
= 314 113
imp 2070 95
all 2071
imp 2072 95
= 2065 8
imp 2074 95
all 2075
imp 2076 95
= 2020 149
imp 2078 95
all 2079
imp 2080 95
imp 2077 2081
imp 2073 2082
+ 316 0
= 2084 128
imp 2085 95
all 2086
imp 2087 95
* 316 20
+ 2089 0
= 2090 351
imp 2091 95
all 2092
imp 2093 95
imp 109 2094
imp 2088 2095
all 2096
s 429
+ 2098 0
= 2099 113
imp 2100 95
all 2101
imp 2102 95
* 2098 20
+ 2104 0
= 2105 149
imp 2106 95
all 2107
imp 2108 95
imp 109 2109
imp 2103 2110
all 2111
all 2112
spec 158 160 500
spec 2113 8 2114
spec 2097 476 2115
spec 2083 476 2116
mp 517 2117 500
spec 98 476 500
mp 2069 2118 2119
mp 2009 2064 2120
mp 549 2004 2121
mp 539 542 2122
intro 2123
mp 518 530 2124
mp 505 513 2125
= 161 113
imp 2127 95
all 2128
imp 2129 95
imp 2130 95
= 336 8
imp 2132 95
all 2133
imp 2134 95
imp 2135 95
imp 2136 509
spec 451 8 500
spec 2137 20 2138
+ 479 8
+ 476 2140
+ 2141 555
s 2142
+ 2143 0
= 2144 2142
imp 2145 95
all 2146
imp 2147 95
+ 476 478
+ 2149 532
spec 173 2150 500
+ 9 531
+ 2152 592
+ 2153 0
= 2154 2142
imp 2155 95
all 2156
imp 2157 95
= 2144 2153
imp 2159 95
all 2160
imp 2161 95
+ 531 20
+ 476 2163
+ 2164 577
s 2165
+ 2166 0
+ 160 554
+ 2168 543
= 2167 2169
imp 2170 95
all 2171
imp 2172 95
+ 2169 0
= 2174 8
imp 2175 95
all 2176
imp 2177 95
= 2167 8
imp 2179 95
all 2180
imp 2181 95
imp 2178 2182
imp 2173 2183
+ 554 113
+ 476 2185
* 315 476
+ 2186 2187
s 2188
+ 2189 0
= 2190 20
imp 2191 95
all 2192
imp 2193 95
= 2190 8
imp 2195 95
all 2196
imp 2197 95
imp 109 2198
imp 2194 2199
all 2200
+ 185 479
* 9 476
+ 2202 2203
s 2150
spec 126 2205 500
spec 2201 2204 2206
spec 2184 2150 2207
+ 2205 1
= 2209 2204
spec 2160 1 500
+ 2143 1
= 2212 0
s 476
+ 479 2214
+ 477 2215
+ 61 2216
= 0 2153
= 2153 0
+ 611 1455
+ 61 2220
+ 422 476
+ 477 2222
+ 54 2223
+ 2221 2224
+ 2220 2223
= 2226 2216
+ 422 1461
+ 619 476
+ 479 2229
+ 2228 2230
+ 531 2214
+ 479 2232
= 2231 2233
+ 61 2228
+ 54 2230
+ 2235 2236
+ 61 2233
= 2237 2238
imp 2234 2239
imp 1288 2240
+ 619 1470
+ 634 476
+ 531 2243
+ 2242 2244
= 2245 8
+ 61 2242
+ 54 2244
+ 2247 2248
= 2249 1298
imp 2246 2250
imp 1288 2251
all 2252
= 1287 20
+ 634 1480
+ 650 476
+ 554 2256
+ 2255 2257
= 2258 8
+ 61 2255
+ 54 2257
+ 2260 2261
= 2262 293
imp 2259 2263
imp 2254 2264
all 2265
all 2266
+ 650 1492
+ 2268 113
= 2269 8
+ 61 2268
+ 2271 671
= 2272 293
imp 2270 2273
imp 2254 2274
all 2275
all 2276
all 2277
+ 61 128
+ 2279 671
= 2280 293
imp 433 2281
imp 2254 2282
all 2283
all 2284
all 2285
all 2286
+ 57 315
= 2288 20
+ 2279 437
= 2290 293
imp 433 2291
imp 2289 2292
all 2293
all 2294
all 2295
all 2296
all 2297
spec 447 57 500
spec 2298 1 2299
spec 2287 2220 2300
spec 2278 2223 2301
spec 2267 57 2302
spec 2253 2216 2303
spec 2241 0 2304
mp 1288 2305 1333
+ 1455 2222
= 2307 2215
+ 1461 2229
= 2309 2232
+ 54 1461
+ 714 2229
+ 2311 2312
+ 714 2232
= 2313 2314
imp 2310 2315
imp 783 2316
+ 1470 2243
= 2318 8
+ 54 1470
+ 714 2243
+ 2320 2321
= 2322 727
imp 2319 2323
imp 783 2324
all 2325
+ 1480 2256
= 2327 8
+ 54 1480
+ 714 2256
+ 2329 2330
= 2331 293
imp 2328 2332
imp 795 2333
all 2334
all 2335
+ 54 1492
+ 2337 803
= 2338 293
imp 1537 2339
imp 795 2340
all 2341
all 2342
all 2343
spec 818 1455 819
spec 2344 2222 2345
spec 2336 476 2346
spec 2326 2215 2347
spec 2317 8 2348
mp 783 2349 825
+ 57 476
= 2351 2214
+ 54 476
+ 1554 2353
+ 714 2214
= 2354 2355
imp 2352 2356
imp 711 2357
= 2351 8
= 2354 727
imp 2359 2360
imp 711 2361
all 2362
= 2354 293
imp 2359 2364
imp 732 2365
all 2366
all 2367
spec 1575 476 1576
spec 2368 476 2369
spec 2363 2214 2370
spec 2358 20 2371
mp 711 2372 780
= 2351 0
+ 476 57
= 2375 0
s 710
= 2377 185
refl 2377
law 2379
subst 2378 710 476 780 2380
addS 476 1
law 2382
subst 2376 2377 2214 2381 2383
+ 0 57
= 208 2385
spec 18 57 500
spec 2386 476 2387
subst 2374 2375 2214 2384 2388
mp 2352 2373 2389
mp 2308 2350 2390
mp 2227 2306 2391
= 2203 2224
= 2202 2221
+ 857 2228
= 2152 2395
= 592 0
+ 2395 0
= 2153 2398
imp 2397 2399
imp 2396 2400
= 2168 8
= 2169 11
imp 834 2403
imp 2402 2404
all 2405
+ 220 576
= 2407 8
+ 2407 20
= 2409 11
imp 358 2410
imp 2408 2411
all 2412
all 2413
spec 418 2202 500
spec 2414 2203 2415
spec 2406 2221 2416
spec 2401 2224 2417
= 2152 0
+ 61 1177
+ 2420 1748
+ 1177 1747
= 2422 2220
+ 1186 1752
= 2424 2228
+ 61 1186
+ 2426 1755
= 2427 2235
imp 2425 2428
imp 1288 2429
+ 1198 1760
= 2431 8
+ 61 1198
+ 2433 1763
= 2434 1298
imp 2432 2435
imp 1288 2436
all 2437
+ 1211 1769
= 2439 8
+ 61 1211
+ 2441 1772
= 2442 293
imp 2440 2443
imp 2254 2444
all 2445
all 2446
+ 61 1225
+ 2448 671
= 2449 293
imp 1227 2450
imp 2254 2451
all 2452
all 2453
all 2454
spec 2287 1177 2300
spec 2455 1747 2456
spec 2447 57 2457
spec 2438 2220 2458
spec 2430 0 2459
mp 1288 2460 1333
+ 1246 1801
= 2462 2311
imp 1666 2463
imp 618 2464
+ 1254 1808
= 2466 644
imp 1673 2467
imp 618 2468
all 2469
+ 1263 1816
= 2471 293
imp 1681 2472
imp 649 2473
all 2474
all 2475
spec 1280 1622 1281
spec 2476 1 2477
spec 2470 1455 2478
spec 2465 8 2479
mp 618 2480 706
mp 1664 2481 1729
mp 2423 2461 2482
= 185 2420
+ 857 1186
= 9 2485
+ 2485 0
= 2152 2487
imp 1894 2488
imp 2486 2489
= 160 8
= 554 0
= 2168 11
imp 2492 2493
imp 2491 2494
all 2495
= 220 8
+ 220 20
= 2498 11
imp 358 2499
imp 2497 2500
all 2501
all 2502
spec 418 185 500
spec 2503 479 2504
spec 2496 2420 2505
spec 2490 1748 2506
= 9 0
+ 57 8
= 2509 0
+ 611 608
+ 61 2511
+ 1178 2512
+ 1177 2511
= 2514 1177
+ 422 620
+ 1186 2516
= 2517 1186
+ 61 2516
+ 1191 2519
= 2520 2426
imp 2518 2521
imp 1290 2522
+ 619 635
+ 1198 2524
= 2525 8
+ 61 2524
+ 1203 2527
= 2528 1298
imp 2526 2529
imp 1290 2530
all 2531
+ 634 651
+ 1211 2533
= 2534 8
+ 61 2533
+ 1216 2536
= 2537 293
imp 2535 2538
imp 1303 2539
all 2540
all 2541
+ 1228 949
= 2543 293
imp 1227 2544
imp 1303 2545
all 2546
all 2547
all 2548
spec 1324 1177 1325
spec 2549 2511 2550
spec 2542 57 2551
spec 2532 1177 2552
spec 2523 0 2553
mp 1290 2554 1331
+ 1176 608
= 2556 1176
+ 1185 620
= 2558 1185
+ 54 620
+ 1246 2560
= 2561 1246
imp 2559 2562
imp 618 2563
+ 1197 635
= 2565 8
+ 54 635
+ 1254 2567
= 2568 644
imp 2566 2569
imp 618 2570
all 2571
+ 1210 651
= 2573 8
+ 54 651
+ 1263 2575
= 2576 293
imp 2574 2577
imp 649 2578
all 2579
all 2580
spec 1280 608 1281
spec 2581 1 2582
spec 2572 1176 2583
spec 2564 8 2584
mp 618 2585 706
+ 1291 784
= 2587 1291
imp 1288 2588
imp 618 2589
= 2587 644
imp 1297 2591
imp 618 2592
all 2593
= 2587 293
imp 1297 2595
imp 649 2596
all 2597
all 2598
+ 1291 671
= 2600 293
imp 1309 2601
imp 649 2602
all 2603
all 2604
all 2605
spec 687 57 700
spec 2606 1 2607
spec 2599 1 2608
spec 2594 57 2609
spec 2590 20 2610
mp 618 2611 706
mp 1288 2612 1333
mp 2557 2586 2613
mp 2515 2555 2614
= 0 2512
= 2509 1341
imp 105 2617
imp 1340 2618
spec 1356 0 1357
spec 1355 1178 2620
spec 2619 2512 2621
mp 1338 2622 1393
+ 857 2516
= 0 2624
= 2624 0
add0 0
law 2627
+ 0 2511
+ 8 2516
= 2630 11
= 2516 0
+ 1 608
+ 1 620
= 2634 5
refl 2633
law 2636
subst 2635 608 1 1032 2637
= 2516 1036
refl 2511
law 2640
subst 2639 611 1 1422 2641
subst 2632 2633 617 2638 2642
subst 2632 617 1 1026 2643
refl 2629
law 2645
subst 2631 2511 1 2644 2646
+ 0 2516
= 2624 2648
spec 62 0 500
refl 2512
law 2651
subst 2649 61 0 2650 2652
subst 2626 2629 2 2647 2653
subst 2626 2 0 2628 2654
subst 2625 2512 0 2655 2652
mp 2616 2623 2656
subst 2510 2513 2420 2615 2657
spec 420 0 500
subst 2508 208 2420 2658 2659
mp 2484 2507 2660
mp 1870 2661 1985
subst 2419 2421 2221 2483 2662
mp 2394 2418 2663
* 476 9
= 1059 0
+ 857 1176
+ 54 2667
* 476 2668
* 476 2667
= 2670 2223
+ 865 1185
* 476 2672
= 2673 2230
+ 54 2672
* 476 2675
= 2676 2236
imp 2674 2677
imp 864 2678
+ 874 1197
* 476 2680
= 2681 8
+ 54 2680
* 476 2683
= 2684 644
imp 2682 2685
imp 864 2686
all 2687
+ 885 1210
* 476 2689
= 2690 8
+ 54 2689
* 476 2692
= 2693 293
imp 2691 2694
imp 884 2695
all 2696
all 2697
spec 902 2667 913
spec 2698 1 2699
spec 2688 2223 2700
spec 2679 0 2701
mp 864 2702 918
* 476 1176
= 2704 2222
* 476 1185
= 2706 2229
+ 61 1185
* 476 2708
= 2709 2312
imp 2707 2710
imp 923 2711
* 476 1197
= 2713 8
+ 61 1197
* 476 2715
= 2716 727
imp 2714 2717
imp 923 2718
all 2719
* 476 1210
= 2721 8
+ 61 1210
* 476 2723
= 2724 293
imp 2722 2725
imp 939 2726
all 2727
all 2728
spec 956 1176 957
spec 2729 476 2730
spec 2720 2222 2731
spec 2712 8 2732
mp 923 2733 962
* 476 1291
= 2735 2353
imp 923 2736
imp 864 2737
= 2735 644
imp 1140 2739
imp 864 2740
all 2741
= 2735 293
imp 1140 2743
imp 884 2744
all 2745
all 2746
spec 902 57 913
spec 2747 1 2748
spec 2742 476 2749
spec 2738 20 2750
mp 864 2751 918
mp 923 2752 962
mp 2705 2734 2753
mp 2671 2703 2754
= 9 2668
= 160 0
= 1059 714
imp 2757 2758
imp 987 2759
= 1060 65
imp 1159 2761
imp 991 2762
all 2763
spec 1001 9 1002
spec 2764 476 2765
spec 2760 2668 2766
mp 987 2767 1007
= 1173 0
+ 1178 859
+ 1177 858
= 2771 2667
+ 1186 866
= 2773 2672
+ 1191 869
= 2775 2675
imp 2774 2776
imp 618 2777
+ 1198 875
= 2779 8
+ 1203 878
= 2781 644
imp 2780 2782
imp 618 2783
all 2784
+ 1211 886
= 2786 8
+ 1216 889
= 2788 293
imp 2787 2789
imp 649 2790
all 2791
all 2792
spec 1235 858 1236
spec 2793 1 2794
spec 2785 2667 2795
spec 2778 0 2796
mp 618 2797 706
+ 1246 926
= 2799 2708
imp 2559 2800
imp 1290 2801
+ 1254 933
= 2803 1298
imp 2566 2804
imp 1290 2805
all 2806
+ 1263 942
= 2808 293
imp 2574 2809
imp 1303 2810
all 2811
all 2812
+ 1273 949
= 2814 293
imp 1272 2815
imp 1303 2816
all 2817
all 2818
all 2819
spec 1324 1176 1325
spec 2820 608 2821
spec 2813 57 2822
spec 2807 1176 2823
spec 2802 8 2824
mp 1290 2825 1331
mp 2557 2826 2613
mp 2772 2798 2827
= 1173 1341
imp 358 2829
imp 1340 2830
= 1174 11
imp 992 2832
imp 1345 2833
all 2834
spec 1356 8 1357
spec 2835 1178 2836
spec 2831 859 2837
mp 1338 2838 1393
mp 986 2839 1055
subst 2769 2770 2668 2828 2840
spec 420 8 500
subst 2757 2509 2668 2841 2842
mp 2756 2768 2843
subst 2666 2669 2224 2755 2844
* 160 0
* 0 160
= 2846 2847
spec 72 9 500
spec 2848 476 2849
subst 2397 2665 2224 2845 2850
mp 2393 2664 2851
subst 2219 2225 2217 2392 2852
refl 2204
law 2854
subst 2218 2204 2217 2853 2855
+ 54 2511
+ 2217 2857
+ 2216 2511
= 2859 2216
+ 2233 2516
= 2861 2233
+ 54 2516
+ 2238 2863
= 2864 2238
imp 2862 2865
imp 1288 2866
+ 554 2214
+ 531 2868
+ 2869 2524
= 2870 8
+ 61 2869
+ 54 2524
+ 2872 2873
= 2874 1298
imp 2871 2875
imp 1288 2876
all 2877
+ 576 2214
+ 554 2879
+ 2880 2533
= 2881 8
+ 61 2880
+ 54 2533
+ 2883 2884
= 2885 293
imp 2882 2886
imp 2254 2887
all 2888
all 2889
+ 1491 2214
+ 576 2891
+ 2892 113
= 2893 8
+ 61 2892
+ 2895 671
= 2896 293
imp 2894 2897
imp 2254 2898
all 2899
all 2900
all 2901
spec 2287 2216 2300
spec 2902 2511 2903
spec 2890 57 2904
spec 2878 2216 2905
spec 2867 0 2906
mp 1288 2907 1333
+ 2215 608
= 2909 2215
+ 2232 620
= 2911 2232
+ 2314 2560
= 2913 2314
imp 2912 2914
imp 711 2915
+ 2868 635
= 2917 8
+ 714 2868
+ 2919 2567
= 2920 727
imp 2918 2921
imp 711 2922
all 2923
+ 2879 651
= 2925 8
+ 714 2879
+ 2927 2575
= 2928 293
imp 2926 2929
imp 732 2930
all 2931
all 2932
+ 2891 113
= 2934 8
+ 714 2891
+ 2936 671
= 2937 293
imp 2935 2938
imp 732 2939
all 2940
all 2941
all 2942
spec 761 2215 774
spec 2943 608 2944
spec 2933 476 2945
spec 2924 2215 2946
spec 2916 8 2947
mp 711 2948 780
+ 2214 1
= 2950 2214
+ 2355 784
= 2952 2355
imp 2951 2953
imp 711 2954
= 2950 8
= 2952 727
imp 2956 2957
imp 711 2958
all 2959
= 2952 293
imp 2956 2961
imp 732 2962
all 2963
all 2964
+ 2214 113
= 2966 8
+ 2355 671
= 2968 293
imp 2967 2969
imp 732 2970
all 2971
all 2972
all 2973
spec 761 2214 774
spec 2974 1 2975
spec 2965 476 2976
spec 2960 2214 2977
spec 2955 20 2978
mp 711 2979 780
spec 3 2214 500
mp 2951 2980 2981
mp 2910 2949 2982
mp 2860 2908 2983
= 1 2857
= 2205 2217
+ 857 2233
= 2143 2987
= 1 0
+ 2987 0
= 2212 2990
imp 2989 2991
imp 2988 2992
= 2166 8
+ 2166 1
= 2995 11
imp 2989 2996
imp 2994 2997
all 2998
= 2189 8
+ 2189 20
= 3001 11
imp 358 3002
imp 3000 3003
all 3004
all 3005
spec 418 2205 500
spec 3006 1 3007
spec 2999 2217 3008
spec 2993 2857 3009
= 2143 0
+ 57 2150
+ 57 2142
= 3013 0
+ 61 604
+ 1178 3015
+ 1177 604
= 3017 2216
+ 1186 625
= 3019 2233
+ 61 625
+ 1191 3021
= 3022 2238
imp 3020 3023
imp 1290 3024
+ 531 637
+ 1198 3026
= 3027 8
+ 61 3026
+ 1203 3029
= 3030 1298
imp 3028 3031
imp 1290 3032
all 3033
+ 554 653
+ 1211 3035
= 3036 8
+ 61 3035
+ 1216 3038
= 3039 293
imp 3037 3040
imp 1303 3041
all 3042
all 3043
spec 2549 604 2550
spec 3044 57 3045
spec 3034 2216 3046
spec 3025 0 3047
mp 1290 3048 1331
+ 1176 603
= 3050 2215
+ 1185 622
= 3052 2232
+ 1246 718
= 3054 2314
imp 3053 3055
imp 783 3056
+ 1197 637
= 3058 8
+ 714 637
+ 1254 3060
= 3061 727
imp 3059 3062
imp 783 3063
all 3064
+ 1210 653
= 3066 8
+ 714 653
+ 1263 3068
= 3069 293
imp 3067 3070
imp 795 3071
all 3072
all 3073
spec 1695 603 1696
spec 3074 476 3075
spec 3065 2215 3076
spec 3057 8 3077
mp 783 3078 825
+ 1291 785
= 3080 2355
imp 2352 3081
imp 783 3082
= 3080 727
imp 2359 3084
imp 783 3085
all 3086
= 3080 293
imp 2359 3088
imp 795 3089
all 3090
all 3091
spec 1722 476 1723
spec 3092 476 3093
spec 3087 2214 3094
spec 3083 20 3095
mp 783 3096 825
mp 2352 3097 2389
mp 3051 3079 3098
mp 3018 3049 3099
= 2150 3015
= 2142 0
= 3013 1341
imp 3102 3103
imp 1340 3104
= 2165 0
+ 57 2165
= 3107 11
imp 3106 3108
imp 1345 3109
all 3110
spec 1356 2150 1357
spec 3111 1178 3112
spec 3105 3015 3113
mp 1338 3114 1393
+ 61 2223
+ 3116 1748
+ 2223 1747
= 3118 604
+ 2230 1752
= 3120 625
+ 61 2230
+ 3122 1755
= 3123 3021
imp 3121 3124
imp 1288 3125
+ 2244 1760
= 3127 8
+ 61 2244
+ 3129 1763
= 3130 1298
imp 3128 3131
imp 1288 3132
all 3133
+ 2257 1769
= 3135 8
+ 61 2257
+ 3137 1772
= 3138 293
imp 3136 3139
imp 2254 3140
all 3141
all 3142
+ 665 476
+ 576 3144
+ 3145 113
= 3146 8
+ 61 3145
+ 3148 671
= 3149 293
imp 3147 3150
imp 2254 3151
all 3152
all 3153
all 3154
spec 2287 2223 2300
spec 3155 1747 3156
spec 3143 57 3157
spec 3134 604 3158
spec 3126 0 3159
mp 1288 3160 1333
+ 2222 1622
= 3162 603
+ 2229 1628
= 3164 622
+ 2312 1801
= 3166 718
imp 3165 3167
imp 711 3168
+ 2243 1637
= 3170 8
+ 2321 1808
= 3172 727
imp 3171 3173
imp 711 3174
all 3175
+ 2256 1647
= 3177 8
+ 2330 1816
= 3179 293
imp 3178 3180
imp 732 3181
all 3182
all 3183
+ 3144 113
= 3185 8
+ 714 3144
+ 3187 671
= 3188 293
imp 3186 3189
imp 732 3190
all 3191
all 3192
all 3193
spec 761 2222 774
spec 3194 1622 3195
spec 3184 476 3196
spec 3176 603 3197
spec 3169 8 3198
mp 711 3199 780
+ 2353 1702
= 3201 785
imp 711 3202
imp 783 3203
= 710 8
= 3201 727
imp 3205 3206
imp 783 3207
all 3208
= 3201 293
imp 3205 3210
imp 795 3211
all 3212
all 3213
+ 476 113
= 3215 8
+ 2353 803
= 3217 293
imp 3216 3218
imp 795 3219
all 3220
all 3221
all 3222
spec 818 476 819
spec 3223 1 3224
spec 3214 476 3225
spec 3209 476 3226
spec 3204 20 3227
mp 783 3228 825
mp 711 3229 780
mp 3163 3200 3230
mp 3119 3161 3231
= 532 1748
= 2149 3116
+ 857 2230
= 2141 3235
+ 3235 0
= 2142 3237
imp 1878 3238
imp 3236 3239
= 2164 8
= 577 0
= 2165 11
imp 3242 3243
imp 3241 3244
all 3245
= 2186 8
+ 2186 20
= 3248 11
imp 358 3249
imp 3247 3250
all 3251
all 3252
spec 418 2149 500
spec 3253 532 3254
spec 3246 3116 3255
spec 3240 1748 3256
= 2141 0
+ 611 2222
+ 54 3259
+ 61 609
+ 3260 3261
+ 3259 609
= 3263 2223
+ 422 2229
+ 3265 621
= 3266 2230
+ 54 3265
+ 61 621
+ 3268 3269
= 3270 3122
imp 3267 3271
imp 1290 3272
+ 619 2243
+ 3274 636
= 3275 8
+ 54 3274
+ 61 636
+ 3277 3278
= 3279 1298
imp 3276 3280
imp 1290 3281
all 3282
+ 634 2256
+ 3284 652
= 3285 8
+ 54 3284
+ 61 652
+ 3287 3288
= 3289 293
imp 3286 3290
imp 1303 3291
all 3292
all 3293
+ 650 3144
+ 3295 113
= 3296 8
+ 54 3295
+ 3298 949
= 3299 293
imp 3297 3300
imp 1303 3301
all 3302
all 3303
all 3304
spec 1324 3259 1325
spec 3305 609 3306
spec 3294 57 3307
spec 3283 2223 3308
spec 3273 0 3309
mp 1290 3310 1331
+ 2222 608
= 3312 2222
+ 2229 620
= 3314 2229
+ 54 2229
+ 3316 715
= 3317 2312
imp 3315 3318
imp 783 3319
+ 2243 635
= 3321 8
+ 54 2243
+ 3323 724
= 3324 727
imp 3322 3325
imp 783 3326
all 3327
+ 2256 651
= 3329 8
+ 54 2256
+ 3331 735
= 3332 293
imp 3330 3333
imp 795 3334
all 3335
all 3336
+ 54 3144
+ 3338 803
= 3339 293
imp 3186 3340
imp 795 3341
all 3342
all 3343
all 3344
spec 818 2222 819
spec 3345 608 3346
spec 3337 476 3347
spec 3328 2222 3348
spec 3320 8 3349
mp 783 3350 825
+ 2353 784
= 3352 2353
imp 711 3353
imp 618 3354
= 3352 644
imp 3205 3356
imp 618 3357
all 3358
= 3352 293
imp 3205 3360
imp 649 3361
all 3362
all 3363
+ 2353 671
= 3365 293
imp 3216 3366
imp 649 3367
all 3368
all 3369
all 3370
spec 687 476 700
spec 3371 1 3372
spec 3364 1 3373
spec 3359 476 3374
spec 3355 20 3375
mp 618 3376 706
mp 711 3377 780
mp 3313 3351 3378
mp 3264 3311 3379
= 478 3261
= 476 3260
+ 611 3265
= 476 3383
= 2140 0
+ 3383 0
= 2141 3386
imp 3385 3387
imp 3384 3388
= 2163 0
= 2164 11
imp 3390 3391
imp 991 3392
all 3393
+ 476 20
= 3395 11
imp 358 3396
imp 991 3397
all 3398
all 3399
spec 418 476 500
spec 3400 478 3401
spec 3394 3260 3402
spec 3389 3261 3403
= 476 3259
= 476 0
= 476 1363
imp 3406 3407
spec 426 476 1366
spec 3408 3259 3409
= 476 2222
= 476 423
imp 3406 3412
spec 1375 476 1376
spec 3413 2222 3414
= 476 1372
imp 3406 3416
spec 1385 476 1386
spec 3417 476 3418
mp 987 3419 1007
mp 3411 3415 3420
mp 3405 3410 3421
mp 3382 3404 3422
+ 610 2512
+ 609 2511
= 3425 609
+ 621 2516
= 3427 621
+ 627 2519
= 3429 3269
imp 3428 3430
imp 1290 3431
+ 636 2524
= 3433 8
+ 641 2527
= 3435 1298
imp 3434 3436
imp 1290 3437
all 3438
+ 652 2533
= 3440 8
+ 657 2536
= 3442 293
imp 3441 3443
imp 1303 3444
all 3445
all 3446
+ 670 949
= 3448 293
imp 669 3449
imp 1303 3450
all 3451
all 3452
all 3453
spec 1324 609 1325
spec 3454 2511 3455
spec 3447 57 3456
spec 3439 609 3457
spec 3432 0 3458
mp 1290 3459 1331
+ 608 608
= 3461 608
+ 620 620
= 3463 620
+ 715 2560
= 3465 715
imp 3464 3466
imp 711 3467
+ 635 635
= 3469 8
+ 724 2567
= 3471 727
imp 3470 3472
imp 711 3473
all 3474
+ 651 651
= 3476 8
+ 735 2575
= 3478 293
imp 3477 3479
imp 732 3480
all 3481
all 3482
spec 752 608 775
spec 3483 476 3484
spec 3475 608 3485
spec 3468 8 3486
mp 711 3487 780
+ 784 784
= 3489 784
imp 618 3490
imp 618 3491
= 3489 644
imp 1843 3493
imp 618 3494
all 3495
= 3489 293
imp 1843 3497
imp 649 3498
all 3499
all 3500
+ 784 671
= 3502 293
imp 802 3503
imp 649 3504
all 3505
all 3506
all 3507
spec 687 1 700
spec 3508 1 3509
spec 3501 1 3510
spec 3496 1 3511
spec 3492 20 3512
mp 618 3513 706
mp 618 3514 706
mp 3462 3488 3515
mp 3426 3460 3516
= 2140 835
imp 105 3518
imp 833 3519
= 2163 11
imp 358 3521
imp 839 3522
all 3523
spec 851 0 852
spec 3524 610 3525
spec 3520 2512 3526
mp 831 3527 1057
mp 2616 3528 2656
subst 3385 3424 3261 3517 3529
mp 3381 3423 3530
subst 3258 3262 3116 3380 3531
mp 3234 3257 3532
* 0 113
= 264 3534
spec 72 20 500
spec 3535 476 3536
subst 1878 479 1748 1985 3537
mp 3233 3533 3538
subst 3102 3117 3015 3232 3539
mp 3101 3115 3540
subst 3014 3016 2217 3100 3541
spec 420 2150 500
subst 3011 3012 2217 3542 3543
mp 2986 3010 3544
= 1 2511
= 1 1363
imp 2989 3547
spec 426 1 1366
spec 3548 2511 3549
= 1 608
= 1 423
imp 2989 3552
spec 1375 1 1376
spec 3553 608 3554
= 1 1
= 1 1372
imp 2989 3557
spec 1385 1 1386
spec 3558 1 3559
refl 1
law 3561
mp 3556 3560 3562
mp 3551 3555 3563
mp 3546 3550 3564
mp 2985 3545 3565
subst 2213 2858 2217 2984 3566
subst 2213 2217 2204 2856 3567
mp 2210 2211 3568
intro 3569
mp 2162 2208 3570
+ 592 0
= 3572 555
imp 3573 95
all 3574
imp 3575 95
+ 2152 0
= 3577 2141
imp 3578 95
all 3579
imp 3580 95
+ 2168 0
= 3582 2164
imp 3583 95
all 3584
imp 3585 95
= 2005 8
imp 3587 95
all 3588
imp 3589 95
+ 2164 8
= 2174 3591
imp 3592 95
all 3593
imp 3594 95
imp 3590 3595
imp 3586 3596
+ 2407 0
= 3598 2186
imp 3599 95
all 3600
imp 3601 95
+ 2409 0
+ 2186 8
= 3603 3604
imp 3605 95
all 3606
imp 3607 95
imp 109 3608
imp 3602 3609
all 3610
+ 313 1491
+ 3612 0
= 3613 113
imp 3614 95
all 3615
imp 3616 95
+ 3612 20
+ 3618 0
= 3619 136
imp 3620 95
all 3621
imp 3622 95
imp 109 3623
imp 3617 3624
all 3625
all 3626
spec 145 2202 500
spec 3627 2149 3628
spec 3611 2203 3629
spec 3597 532 3630
= 2015 2140
imp 3632 95
all 3633
imp 3634 95
= 161 476
imp 3636 95
all 3637
imp 3638 95
= 2032 8
imp 3640 95
all 3641
imp 3642 95
+ 476 8
= 3582 3644
imp 3645 95
all 3646
imp 3647 95
imp 3643 3648
imp 3639 3649
= 336 476
imp 3651 95
all 3652
imp 3653 95
+ 2498 0
= 3655 3644
imp 3656 95
all 3657
imp 3658 95
imp 109 3659
imp 3654 3660
all 3661
+ 313 20
+ 3663 0
= 3664 136
imp 3665 95
all 3666
imp 3667 95
imp 109 3668
imp 2073 3669
all 3670
all 3671
spec 145 185 500
spec 3672 476 3673
spec 3662 479 3674
spec 3650 478 3675
mp 493 3676 500
= 479 478
imp 1894 3643
spec 111 479 500
spec 3679 478 3680
= 0 2140
refl 478
law 3683
subst 3682 478 479 500 3684
mp 3678 3681 3685
mp 3635 3677 3686
mp 3581 3631 3687
= 336 128
imp 3689 95
all 3690
imp 3691 95
= 2005 351
imp 3693 95
all 3694
imp 3695 95
imp 2077 3696
imp 3692 3697
= 314 315
imp 3699 95
all 3700
imp 3701 95
* 313 20
+ 3703 0
* 315 8
= 3704 3705
imp 3706 95
all 3707
imp 3708 95
imp 109 3709
imp 3702 3710
all 3711
= 2084 113
imp 3713 95
all 3714
imp 3715 95
= 2090 149
imp 3717 95
all 3718
imp 3719 95
imp 109 3720
imp 3716 3721
all 3722
all 3723
spec 158 9 500
spec 3724 20 3725
spec 3712 476 3726
spec 3698 476 3727
mp 2130 3728 500
mp 2069 3729 2119
mp 3576 3688 3730
mp 2158 3571 3731
mp 2148 2151 3732
intro 3733
mp 2131 2139 3734
mp 118 2126 3735
intro 3736
mp 480 500 500
intro 3738
intro 3739
mp 494 500 3740
intro 3741
dne 3742
mp 480 3737 3743
intro 3744
mp 493 500 500
intro 3746
intro 3747
mp 494 500 3748
intro 3749
dne 3750
mp 493 3745 3751
mp 501 500 3752
intro 3753
gen 3754
mp 497 500 3755
intro 3756
dne 3757
intro 3758
= 2065 1
imp 3760 95
all 3761
imp 3762 95
imp 3763 95
imp 2077 95
imp 3765 493
spec 311 476 500
spec 3766 1 3767
= 208 1
imp 3769 95
all 3770
imp 3771 95
spec 173 1 500
imp 2077 212
imp 489 3774
imp 109 212
imp 288 3776
all 3777
spec 126 57 500
spec 3778 476 3779
spec 3775 1 3780
spec 487 57 500
+ 611 476
+ 54 3783
= 0 476
= 476 3783
spec 3408 3783 3409
spec 3413 476 3414
mp 987 3788 1007
mp 3786 3787 3789
subst 3785 476 3784 3790 1007
+ 611 57
+ 54 3792
+ 3793 3793
+ 3792 3792
= 3795 3783
+ 1176 1176
= 3797 2222
+ 54 1176
+ 3799 3799
+ 54 2222
= 3800 3801
imp 3798 3802
imp 618 3803
+ 1185 1185
= 3805 8
+ 1246 1246
= 3807 644
imp 3806 3808
imp 618 3809
all 3810
+ 1197 1197
= 3812 8
+ 1254 1254
= 3814 293
imp 3813 3815
imp 649 3816
all 3817
all 3818
+ 1210 113
= 3820 8
+ 1263 671
= 3822 293
imp 3821 3823
imp 649 3824
all 3825
all 3826
all 3827
spec 687 3792 700
spec 3828 3792 3829
spec 3819 1 3830
spec 3811 3783 3831
spec 3804 0 3832
mp 618 3833 706
+ 1291 1291
= 3835 2353
imp 1553 3836
imp 618 3837
= 3835 644
imp 1559 3839
imp 618 3840
all 3841
= 3835 293
imp 1559 3843
imp 649 3844
all 3845
all 3846
spec 2606 57 2607
spec 3847 1 3848
spec 3842 476 3849
spec 3838 8 3850
mp 618 3851 706
mp 1553 3852 1590
mp 3796 3834 3853
= 57 3793
+ 1177 0
= 1552 3856
imp 1362 3857
imp 1361 3858
= 1552 11
imp 1362 3860
imp 1345 3861
all 3862
spec 1356 57 1357
spec 3863 3793 3864
spec 3859 3793 3865
= 1287 0
+ 611 1
+ 54 3868
+ 3793 3869
+ 3792 3868
= 3871 3792
+ 54 608
+ 3799 3873
= 3874 3799
imp 2557 3875
imp 618 3876
= 2558 8
= 2561 644
imp 3878 3879
imp 618 3880
all 3881
= 2568 293
imp 2566 3883
imp 649 3884
all 3885
all 3886
spec 3828 3868 3829
spec 3887 1 3888
spec 3882 3792 3889
spec 3877 0 3890
mp 618 3891 706
spec 2590 8 2610
mp 618 3893 706
mp 1288 3894 1333
mp 3872 3892 3895
= 1 3869
= 1287 3856
imp 2989 3898
imp 1361 3899
= 1287 11
imp 2989 3901
imp 1345 3902
all 3903
spec 1356 1 1357
spec 3904 3793 3905
spec 3900 3869 3906
= 57 3792
spec 1365 3792 1367
spec 1371 57 1377
mp 1379 3910 1390
mp 3908 3909 3911
mp 3855 3907 3912
= 1 3868
spec 3548 3868 3549
spec 3553 1 3554
mp 3556 3916 3562
mp 3914 3915 3917
mp 3897 3913 3918
subst 3867 3870 3793 3896 3919
spec 420 1 500
subst 1362 1287 3793 3920 3921
mp 3855 3866 3922
mp 3855 3923 3912
subst 1582 3794 3784 3854 3924
subst 1582 3784 476 3791 3925
mp 1553 3782 3926
intro 3927
mp 489 3781 3928
mp 3763 3929 500
mp 3772 3773 3930
intro 3931
mp 3764 3768 3932
mp 489 500 3933
mp 498 3759 3934
intro 3935
imp 499 95
imp 485 3937
mp 499 500 500
intro 3939
intro 3940
mp 3938 500 3941
intro 3942
dne 3943
mp 499 3936 3944
intro 3945
mp 485 500 500
intro 3947
intro 3948
mp 3938 500 3949
intro 3950
dne 3951
mp 485 3946 3952
intro 3953
imp 3938 95
= 478 531
imp 3956 95
imp 493 3957
imp 3958 95
imp 3959 95
all 3960
imp 3961 95
imp 489 3962
imp 3963 95
imp 485 3964
imp 3965 95
all 3957
imp 3967 95
imp 3966 3968
= 243 554
imp 3970 95
imp 242 3971
imp 3972 95
imp 3973 95
all 3974
imp 3975 95
imp 288 3976
imp 3977 95
imp 401 3978
imp 3979 95
all 3971
imp 3981 95
imp 3980 3982
all 3983
spec 410 477 500
spec 3984 476 3985
spec 3969 0 3986
mp 3955 3987 500
mp 483 3954 3988
intro 3989
gen 3990
gen 3991
intro 3992
+ 3705 128
* 429 3994
= 3995 0
* 460 0
+ 3997 462
* 429 315
* 3999 8
* 429 128
+ 4000 4001
= 4002 0
+ 76 462
+ 149 4001
+ 149 0
= 4005 4006
refl 4004
law 4008
subst 4007 462 8 500 4009
+ 70 4001
= 4002 4011
refl 3998
law 4013
subst 4012 460 20 500 4014
subst 4003 4004 293 4010 4015
* 128 315
* 0 4017
* 113 315
+ 4018 4019
= 0 4002
+ 4018 462
* 315 429
* 8 4023
+ 4024 4001
+ 4024 0
= 4025 4026
* 0 429
= 434 4028
spec 72 315 500
spec 4029 113 4030
refl 4022
law 4032
subst 4027 462 4019 4031 4033
+ 0 4001
= 4002 4035
= 4000 0
* 4017 0
* 4023 8
= 4039 0
* 0 315
* 128 4041
* 8 429
* 315 4043
= 4044 0
* 0 128
* 4046 315
* 8 315
* 4048 0
* 8 436
= 4049 4050
spec 92 0 500
spec 91 128 4052
spec 4051 315 4053
* 464 315
* 3705 429
= 4056 4028
= 436 4041
spec 72 128 500
spec 4058 0 4059
refl 4055
law 4061
subst 4057 464 4046 4060 4062
= 0 4056
* 3705 0
* 315 65
= 4065 4066
* 429 8
* 4068 0
* 429 65
= 4069 4070
all 4071
spec 92 128 500
spec 4072 0 4073
spec 4067 315 4074
subst 4064 4055 4042 4075 4062
subst 4045 4055 4047 4063 4076
subst 4045 4047 4018 4054 4077
* 128 436
* 315 4068
= 4080 436
spec 4029 0 4030
refl 4079
law 4083
subst 4081 436 4041 4082 4084
* 4023 0
* 315 434
= 4086 4087
spec 4072 315 4073
spec 4088 0 4089
subst 4040 4079 4042 4085 4090
subst 4040 4042 4018 4078 4091
= 4000 70
spec 4029 128 4030
refl 3997
law 4095
subst 4093 460 4017 4094 4096
subst 4037 4038 4018 4092 4097
subst 4036 3997 4018 4098 4014
subst 4003 4022 4020 4034 4099
subst 4021 3998 4020 4100 4014
+ 4046 113
* 315 4102
+ 4048 128
* 429 4104
= 4105 0
* 315 4046
+ 4107 462
* 429 4048
+ 4109 4001
= 4110 0
= 4110 4035
= 4109 0
* 0 460
* 8 3999
= 4115 65
refl 4114
law 4117
subst 4116 460 4017 4094 4118
* 4041 128
* 4043 0
* 8 434
= 4121 4122
spec 91 315 4052
spec 4123 128 4124
* 436 128
* 4068 315
= 4127 4041
refl 4126
law 4129
subst 4128 436 4041 4082 4130
= 0 4127
v n7
* 4133 8
* 4134 0
* 4133 65
= 4135 4136
all 4137
spec 92 315 500
spec 4138 0 4139
spec 4071 128 4140
subst 4132 4126 4107 4141 4130
subst 4113 4126 4120 4131 4142
subst 4113 4120 4114 4125 4143
subst 4113 4114 4018 4119 4144
refl 4108
law 4146
subst 4112 4107 4018 4145 4147
subst 4111 4022 4020 4034 4148
+ 4048 0
* 429 4150
+ 4109 434
= 4151 4152
* 4133 11
* 4133 0
+ 4134 4155
= 4154 4156
all 4157
spec 80 315 500
spec 4158 4046 4159
spec 4153 113 4160
subst 4106 4108 4020 4149 4161
= 3995 434
+ 0 128
= 3994 4164
refl 465
law 4166
subst 4165 464 4046 4060 4167
refl 466
law 4169
subst 4163 465 4102 4168 4170
subst 3996 4103 4020 4162 4171
subst 3996 4020 3998 4101 4172
subst 3996 3998 293 4016 4173
intro 4174
intro 4175
gen 4176
gen 4177
gen 4178
gen 4179
gen 4180
gen 4181
mp 475 3993 4182
intro 4183
= 341 0
* 8 20
* 20 113
= 4187 76
refl 4186
law 4189
subst 4188 20 0 500 4190
= 341 3534
refl 375
law 4193
subst 4192 113 8 500 4194
subst 4185 4186 65 4191 4195
intro 4196
intro 4197
gen 4198
gen 4199
gen 4200
gen 4201
mp 459 4184 4202
intro 4203
imp 196 95
spec 311 0 500
spec 310 8 4206
mp 4205 4207 500
mp 178 500 4208
intro 4209
dne 4210
intro 4211
gen 4212
gen 4213
mp 452 4204 4214
intro 4215
+ 4134 315
+ 4068 128
+ 4217 4218
= 4219 0
* 430 0
+ 4221 432
+ 4133 429
* 4223 8
+ 315 128
+ 4224 4225
= 4226 0
+ 76 432
+ 149 4225
= 4229 4006
refl 4228
law 4231
subst 4230 432 8 500 4232
+ 70 4225
= 4226 4234
refl 4222
law 4236
subst 4235 430 20 500 4237
subst 4227 4228 293 4233 4238
+ 113 128
+ 4028 4240
+ 4041 4241
= 0 4226
+ 4041 4028
+ 4244 4240
* 8 4133
+ 4043 4246
+ 4247 0
+ 4246 0
+ 4043 4249
= 4248 4250
* 20 4133
+ 4252 8
+ 4253 0
+ 4252 11
= 4254 4255
all 4256
spec 26 4041 500
spec 4257 4028 4258
spec 4251 4240 4259
+ 4244 432
+ 4247 4225
= 4262 4248
+ 315 0
+ 0 315
= 4264 4265
spec 18 128 500
spec 4266 113 4267
refl 4261
law 4269
subst 4263 432 4240 4268 4270
+ 0 4225
= 4226 4272
= 4224 0
+ 315 429
* 4275 0
+ 429 4133
* 4277 8
= 4278 0
+ 436 434
+ 4068 4134
= 4281 0
+ 4041 434
+ 4043 4134
+ 4043 0
= 4284 4285
* 0 4133
= 4155 4287
spec 72 429 500
spec 4288 0 4289
refl 4283
law 4291
subst 4286 434 4028 4290 4292
+ 0 4134
= 4281 4294
refl 4280
law 4296
subst 4295 436 4041 4082 4297
subst 4282 4283 4244 4293 4298
* 4277 0
+ 434 4155
= 4300 4301
+ 4133 8
* 4303 0
+ 4155 65
= 4304 4305
all 4306
spec 86 315 500
spec 4307 429 4308
spec 4302 0 4309
subst 4279 4280 4244 4299 4310
= 4224 70
+ 4133 0
+ 0 4133
= 4313 4314
spec 18 429 500
spec 4315 315 4316
refl 4221
law 4318
subst 4312 430 4275 4317 4319
subst 4274 4276 4244 4311 4320
subst 4273 4221 4244 4321 4237
subst 4227 4261 4245 4271 4322
subst 4227 4245 4242 4260 4323
subst 4243 4222 4242 4324 4237
+ 4028 128
+ 4041 113
+ 4326 4327
+ 4246 315
+ 4043 128
+ 4329 4330
= 4331 0
+ 4041 4240
+ 4028 4333
+ 4246 4285
= 4335 4250
v n8
* 20 4337
+ 4338 11
+ 4338 0
+ 8 4340
= 4339 4341
all 4342
spec 37 4028 500
spec 4343 4041 4344
spec 4336 4240 4345
+ 128 4327
+ 4028 4347
+ 315 4330
+ 4246 4349
= 4350 4249
= 4349 0
+ 4041 432
+ 4043 4225
= 4354 4285
refl 4353
law 4356
subst 4355 432 4240 4268 4357
+ 315 4285
+ 4043 4264
= 4359 4360
+ 429 11
+ 429 0
+ 8 4363
= 4362 4364
all 4365
spec 37 128 500
spec 4366 4041 4367
spec 4361 113 4368
subst 4352 4353 4333 4358 4369
refl 4348
law 4371
subst 4351 4347 4333 4370 4372
+ 4329 0
+ 4246 4264
= 4374 4375
+ 4338 8
+ 4377 0
= 4378 4339
all 4379
spec 26 4028 500
spec 4380 128 4381
spec 4376 4327 4382
subst 4332 4348 4334 4373 4383
subst 4332 4334 4242 4346 4384
+ 4326 437
+ 4329 4218
= 4387 4374
= 4218 4164
refl 437
law 4390
subst 4389 436 4041 4082 4391
refl 4386
law 4393
subst 4388 437 4327 4392 4394
+ 0 4218
= 4219 4396
= 4217 4265
refl 435
law 4399
subst 4398 434 4028 4290 4400
refl 438
law 4402
subst 4397 435 4326 4401 4403
subst 4220 4386 4328 4395 4404
subst 4220 4328 4242 4385 4405
subst 4220 4242 4222 4325 4406
subst 4220 4222 293 4239 4407
intro 4408
intro 4409
gen 4410
gen 4411
gen 4412
gen 4413
gen 4414
gen 4415
gen 4416
mp 448 4216 4417
intro 4418
+ 619 8
= 0 4420
= 4420 0
spec 6 0 500
= 4420 16
refl 423
law 4425
subst 4424 422 1 1028 4426
subst 4422 5 0 4423 4427
subst 4421 423 0 4428 4426
subst 358 0 423 4429 500
intro 4430
gen 4431
gen 4432
gen 4433
mp 428 4419 4434
intro 4435
spec 18 0 500
spec 17 57 4437
+ 8 57
= 0 4439
= 4439 0
s 2
s 1018
= 4443 185
refl 4442
law 4445
subst 4444 2 0 2628 4446
addS 0 1
law 4448
subst 4441 4442 185 4447 4449
refl 2385
law 4451
subst 4440 2385 185 4450 4452
subst 2508 2385 208 4438 4453
gen 4454
mp 421 4436 4455
intro 4456
= 432 0
+ 8 20
+ 20 113
= 4460 28
refl 4459
law 4462
subst 4461 20 0 500 4463
+ 0 113
= 432 4465
refl 412
law 4467
subst 4466 113 8 500 4468
subst 4458 4459 11 4464 4469
intro 4470
intro 4471
gen 4472
gen 4473
gen 4474
gen 4475
mp 419 4457 4476
intro 4477
imp 276 95
all 4479
= 0 128
imp 282 4481
= 293 315
imp 4483 95
all 4484
imp 4485 95
imp 4486 95
imp 292 4487
imp 4488 95
imp 288 4489
imp 4490 95
imp 4482 4491
imp 4492 95
imp 4493 95
all 4494
imp 4495 95
spec 308 20 500
spec 4496 8 4497
all 378
imp 4499 95
spec 378 0 500
= 113 1
imp 4502 257
= 208 128
imp 4504 95
all 4505
imp 4506 95
+ 341 0
= 4508 315
imp 4509 95
imp 350 4510
imp 4511 95
imp 4512 95
all 4513
imp 4514 95
imp 4507 4515
imp 4516 95
imp 4503 4517
imp 4518 95
imp 4502 4481
+ 464 8
= 4521 315
imp 4522 95
all 4523
imp 4524 95
imp 4525 95
imp 374 4526
imp 4527 95
imp 4507 4528
imp 4529 95
imp 4520 4530
imp 4531 95
imp 4532 377
imp 4519 4533
= 128 1
imp 4535 282
= 208 315
imp 4537 95
all 4538
imp 4539 95
= 10 429
imp 4541 95
all 4542
imp 4543 95
* 315 20
+ 4545 0
= 4546 429
imp 4547 95
imp 4544 4548
imp 4549 95
imp 4550 95
all 4551
imp 4552 95
imp 4540 4553
imp 4554 95
imp 4536 4555
imp 4556 95
= 0 315
imp 4535 4558
+ 436 8
= 4560 429
imp 4561 95
all 4562
imp 4563 95
imp 4564 95
imp 350 4565
imp 4566 95
imp 4540 4567
imp 4568 95
imp 4559 4569
imp 4570 95
imp 4571 353
imp 4557 4572
all 4573
= 376 4133
imp 4575 95
imp 374 4576
imp 4577 95
imp 4578 95
all 4579
imp 4580 95
imp 263 4581
imp 4582 95
imp 370 4583
imp 4584 95
= 0 429
imp 257 4586
= 265 4133
imp 4588 95
all 4589
imp 4590 95
imp 4591 95
imp 242 4592
imp 4593 95
imp 263 4594
imp 4595 95
imp 4587 4596
imp 4597 95
= 243 429
imp 4598 4599
imp 4585 4600
all 4601
all 4602
spec 399 113 500
spec 4603 20 4604
spec 4574 8 4605
spec 4534 0 4606
mp 387 4607 500
mp 276 4608 500
mp 244 4501 4609
intro 4610
mp 4500 500 4611
intro 4612
gen 4613
mp 4480 4498 4614
intro 4615
dne 4616
intro 4617
gen 4618
gen 4619
gen 4620
mp 411 4478 4621
intro 4622
imp 257 95
imp 4532 380
imp 4519 4625
imp 4507 4626
imp 4571 356
imp 4557 4628
imp 4540 4629
all 4630
imp 4599 95
imp 242 4632
imp 4633 95
imp 4598 4634
imp 4585 4635
imp 263 4636
all 4637
all 4638
spec 393 113 500
spec 4639 20 4640
spec 4631 8 4641
spec 4627 0 4642
= 1 20
imp 4644 95
= 5 113
imp 4646 95
all 4647
imp 4648 95
imp 2989 95
imp 4650 212
imp 103 4651
spec 202 1 500
spec 4652 20 4653
spec 103 20 500
mp 4649 4654 4655
subst 183 1 20 500 3562
mp 257 500 4657
intro 4658
mp 4645 4656 4659
mp 263 4643 4660
mp 387 4661 500
mp 276 4662 500
mp 244 500 500
intro 4664
intro 4665
mp 246 4663 4666
intro 4667
dne 4668
mp 244 500 4669
intro 4670
+ 375 8
= 4672 0
mp 259 500 500
intro 4674
intro 4675
mp 275 500 4676
intro 4677
dne 4678
mp 257 4679 500
= 4672 16
= 375 0
= 375 1987
refl 75
law 4684
subst 4683 20 1 500 4685
subst 4682 611 1 1422 4686
refl 243
law 4688
subst 4681 75 1 4687 4689
subst 4673 5 0 4423 4690
subst 4673 0 113 4680 4691
mp 244 500 4692
intro 4693
mp 4624 4671 4694
intro 4695
dne 4696
intro 4697
intro 4698
gen 4699
gen 4700
gen 4701
gen 4702
mp 400 4623 4703
intro 4704
mp 384 500 500
intro 4706
intro 4707
mp 386 500 4708
intro 4709
dne 4710
mp 263 4711 500
= 161 128
imp 4713 95
all 4714
imp 4715 95
= 4672 128
imp 4717 95
imp 4716 4718
imp 4719 95
+ 464 20
= 4721 315
imp 4722 95
all 4723
imp 4724 95
imp 4725 95
imp 4716 4726
imp 4727 95
imp 340 4723
imp 4729 95
+ 460 0
= 4731 429
imp 4732 95
imp 4544 4733
imp 4734 95
imp 501 95
imp 992 4736
= 161 315
imp 4738 95
all 4739
imp 4740 95
+ 341 8
= 4742 315
imp 4743 95
imp 4741 4744
imp 4745 95
= 336 429
imp 4747 95
all 4748
imp 4749 95
+ 460 20
= 4751 429
imp 4752 95
imp 4750 4753
imp 4754 95
+ 3705 0
= 4756 429
imp 4757 95
imp 4544 4758
imp 4759 95
= 128 8
imp 4761 359
imp 4762 95
imp 4760 4763
imp 4755 4764
= 314 4133
imp 4766 95
all 4767
imp 4768 95
+ 3999 113
= 4770 4133
imp 4771 95
imp 4769 4772
imp 4773 95
= 10 4133
imp 4775 95
all 4776
imp 4777 95
+ 4068 0
= 4779 4133
imp 4780 95
imp 4778 4781
imp 4782 95
= 315 8
imp 992 95
imp 4784 4785
imp 4786 95
imp 4783 4787
imp 4774 4788
all 4789
= 336 4337
imp 4791 95
all 4792
imp 4793 95
* 4133 429
+ 4795 20
= 4796 4337
imp 4797 95
imp 4794 4798
imp 4799 95
= 10 4337
imp 4801 95
all 4802
imp 4803 95
+ 4134 0
= 4805 4337
imp 4806 95
imp 4804 4807
imp 4808 95
= 429 8
imp 4810 359
imp 4811 95
imp 4809 4812
imp 4800 4813
all 4814
all 4815
v n9
= 336 4817
imp 4818 95
all 4819
imp 4820 95
* 4337 113
+ 4822 20
= 4823 4817
imp 4824 95
imp 4821 4825
imp 4826 95
= 10 4817
imp 4828 95
all 4829
imp 4830 95
* 4337 8
+ 4832 0
= 4833 4817
imp 4834 95
imp 4831 4835
imp 4836 95
imp 4837 361
imp 4827 4838
all 4839
all 4840
all 4841
v n10
= 342 4843
imp 4844 95
imp 340 4845
imp 4846 95
= 352 4843
imp 4848 95
imp 350 4849
imp 4850 95
imp 4851 361
imp 4847 4852
all 4853
all 4854
all 4855
all 4856
spec 368 315 500
spec 4857 128 4858
spec 4842 113 4859
spec 4816 8 4860
spec 4790 0 4861
spec 4765 20 4862
mp 4746 4863 500
mp 4730 4864 500
mp 501 500 500
intro 4866
intro 4867
mp 4737 4865 4868
intro 4869
dne 4870
subst 4735 8 20 4871 500
intro 4872
mp 340 500 500
mp 4722 4874 500
intro 4875
mp 4730 4873 4876
mp 346 500 4877
intro 4878
gen 4879
mp 4724 500 4880
intro 4881
dne 4882
intro 4883
mp 4725 500 500
intro 4885
intro 4886
mp 4727 500 4887
intro 4888
dne 4889
mp 4725 4884 4890
intro 4891
mp 4716 500 500
intro 4893
intro 4894
mp 4727 500 4895
intro 4896
dne 4897
mp 4716 4892 4898
intro 4899
= 8 128
imp 4502 4901
imp 4507 4728
imp 4903 95
imp 4902 4904
mp 4903 500 500
intro 4906
intro 4907
mp 4905 500 4908
intro 4909
dne 4910
mp 4507 4911 500
mp 4728 4900 4912
intro 4913
mp 377 500 500
intro 4915
intro 4916
mp 379 500 4917
intro 4918
dne 4919
mp 377 4914 4920
intro 4921
mp 374 500 500
intro 4923
intro 4924
mp 379 500 4925
intro 4926
dne 4927
mp 374 4922 4928
intro 4929
mp 380 4930 500
mp 4720 500 4931
intro 4932
gen 4933
mp 382 4712 4934
intro 4935
dne 4936
intro 4937
intro 4938
intro 4939
gen 4940
gen 4941
gen 4942
gen 4943
mp 394 4705 4944
intro 4945
= 315 185
imp 4947 95
all 4948
spec 213 128 500
= 208 220
imp 4951 95
all 4952
imp 4953 95
= 208 313
imp 4955 95
all 4956
imp 4957 95
imp 522 212
imp 4958 4959
spec 3778 160 3779
spec 4960 128 4961
imp 103 218
spec 167 1 500
spec 4963 20 4964
mp 4649 4965 4655
mp 4954 4962 4966
intro 4874
intro 4968
mp 345 500 4969
intro 4970
dne 4971
mp 340 4967 4972
mp 4540 4950 4973
= 128 20
imp 357 95
imp 4975 4976
imp 4977 95
= 314 9
imp 4979 95
all 4980
imp 4981 95
* 185 128
+ 4983 113
= 4984 429
imp 4985 95
imp 4982 4986
imp 4987 95
* 185 20
+ 4989 8
= 4990 429
imp 4991 95
imp 165 4992
imp 4993 95
= 114 315
imp 4995 95
all 4996
imp 4997 95
= 4264 113
imp 4999 95
all 5000
imp 5001 95
= 4363 8
imp 5003 95
all 5004
imp 5005 95
= 11 429
imp 5007 95
all 5008
imp 5009 95
= 315 0
imp 5010 5011
imp 5006 5012
spec 206 128 500
spec 5013 20 5014
= 336 160
imp 5016 95
all 5017
imp 5018 95
* 9 113
+ 5020 20
= 5021 4133
+ 64 128
= 5023 4133
imp 5024 527
imp 5022 5025
imp 5019 5026
= 314 220
imp 5028 95
all 5029
imp 5030 95
* 160 8
+ 5032 113
= 5033 4337
+ 2846 315
= 5035 4337
imp 5036 196
imp 5034 5037
imp 5031 5038
all 5039
= 2084 313
imp 5041 95
all 5042
imp 5043 95
* 220 8
+ 5045 128
= 5046 4817
+ 225 20
= 5048 4817
imp 5049 196
imp 5047 5050
imp 5044 5051
all 5052
all 5053
= 322 4843
= 325 4843
imp 5056 196
imp 5055 5057
imp 320 5058
all 5059
all 5060
all 5061
v n11
= 322 5063
= 325 5063
imp 5065 196
imp 5064 5066
imp 320 5067
all 5068
all 5069
all 5070
all 5071
spec 334 429 500
spec 5072 0 5073
spec 5062 8 5074
spec 5054 113 5075
spec 5040 20 5076
spec 5027 128 5077
mp 165 5078 500
mp 4991 5079 500
mp 4985 5080 500
mp 5002 5015 5081
= 2084 160
imp 5083 95
all 5084
imp 5085 95
* 9 315
+ 5087 128
= 5088 4133
+ 64 20
= 5090 4133
imp 5091 5010
imp 5089 5092
imp 5086 5093
= 2099 220
imp 5095 95
all 5096
imp 5097 95
+ 5032 315
= 5099 4337
+ 2846 113
= 5101 4337
imp 5102 196
imp 5100 5103
imp 5098 5104
all 5105
s 4133
+ 5107 0
= 5108 313
imp 5109 95
all 5110
imp 5111 95
+ 5045 429
= 5113 4817
imp 5114 5050
imp 5112 5115
all 5116
all 5117
spec 5062 113 5074
spec 5118 8 5119
spec 5106 128 5120
spec 5094 20 5121
mp 4982 5122 500
mp 4985 5123 500
mp 4991 5124 500
mp 4998 5082 5125
mp 4975 500 5126
+ 4983 8
= 4984 5128
= 4164 45
imp 5130 4975
= 4265 16
imp 5132 4784
all 5133
spec 49 113 500
spec 5134 8 5135
spec 5131 4983 5136
= 5088 0
= 4133 0
= 5021 5090
refl 128
law 5141
subst 4558 128 20 5126 5142
refl 4990
law 5144
subst 5140 20 128 5143 5145
= 0 5021
subst 5147 4990 429 500 5145
subst 5139 4990 5128 5146 5148
subst 5138 429 5128 5149 500
mp 5129 5137 5150
mp 357 5127 5151
intro 5152
intro 5153
mp 4991 500 500
intro 5155
intro 5156
mp 4993 500 5157
intro 5158
dne 5159
mp 4991 5154 5160
intro 5161
mp 165 500 500
intro 5163
intro 5164
mp 4993 500 5165
intro 5166
dne 5167
mp 165 5162 5168
intro 5169
+ 3534 20
= 5171 4133
imp 5172 95
imp 2135 5173
imp 5174 95
subst 5175 315 185 500 500
mp 4994 5170 5176
intro 5177
mp 4985 500 500
intro 5179
intro 5180
mp 4987 500 5181
intro 5182
dne 5183
mp 4985 5178 5184
intro 5185
mp 4982 500 500
intro 5187
intro 5188
mp 4987 500 5189
intro 5190
dne 5191
mp 4982 5186 5192
intro 5193
= 2084 8
imp 5195 95
all 5196
imp 5197 95
+ 4041 128
= 5199 4133
imp 5200 95
imp 5198 5201
imp 5202 95
subst 5203 315 185 500 500
mp 4988 5194 5204
mp 4978 500 5205
intro 5206
gen 5207
mp 4949 4974 5208
intro 5209
dne 5210
intro 5211
intro 5212
gen 5213
gen 5214
gen 5215
gen 5216
gen 5217
gen 5218
mp 369 4946 5219
intro 5220
+ 2089 128
s 5222
+ 5223 0
= 5224 5222
imp 5225 95
all 5226
imp 5227 95
spec 173 322 500
* 316 8
+ 5230 113
+ 5231 0
= 5232 5222
imp 5233 95
all 5234
imp 5235 95
= 5224 5231
imp 5237 95
all 5238
imp 5239 95
* 2098 113
+ 5241 315
s 5242
+ 5243 0
+ 2104 128
= 5244 5245
imp 5246 95
all 5247
imp 5248 95
+ 5245 0
= 5250 8
imp 5251 95
all 5252
imp 5253 95
= 5244 8
imp 5255 95
all 5256
imp 5257 95
imp 5254 5258
imp 5249 5259
* 5107 128
+ 5261 429
s 5262
+ 5263 0
= 5264 20
imp 5265 95
all 5266
imp 5267 95
= 5264 8
imp 5269 95
all 5270
imp 5271 95
imp 109 5272
imp 5268 5273
all 5274
s 322
spec 126 5276 500
spec 5275 325 5277
spec 5260 322 5278
+ 2089 316
+ 5280 0
= 5281 5231
imp 5282 95
all 5283
imp 5284 95
= 5224 5280
imp 5286 95
all 5287
imp 5288 95
+ 5241 2098
= 5244 5290
imp 5291 95
all 5292
imp 5293 95
+ 5290 0
= 5295 8
imp 5296 95
all 5297
imp 5298 95
imp 5299 5258
imp 5294 5300
+ 321 313
spec 5275 5302 5277
spec 5301 325 5303
+ 2089 313
+ 5305 0
= 5306 5280
imp 5307 95
all 5308
imp 5309 95
= 5224 5305
imp 5311 95
all 5312
imp 5313 95
+ 5241 316
= 5244 5315
imp 5316 95
all 5317
imp 5318 95
+ 5315 0
= 5320 8
imp 5321 95
all 5322
imp 5323 95
imp 5324 5258
imp 5319 5325
+ 321 220
spec 5275 5327 5277
spec 5326 5302 5328
= 5276 5327
= 5223 0
imp 5331 5258
spec 111 5276 500
spec 5332 5327 5333
= 0 5305
addS 321 113
law 5336
refl 5327
law 5338
subst 5335 5327 5276 5337 5339
mp 5330 5334 5340
mp 5314 5329 5341
= 2090 2089
imp 5343 95
all 5344
imp 5345 95
+ 5241 0
= 5347 5241
imp 5348 95
all 5349
imp 5350 95
+ 5241 8
= 5320 5352
imp 5353 95
all 5354
imp 5355 95
imp 5198 5356
imp 5351 5357
+ 5261 0
= 5359 5261
imp 5360 95
all 5361
imp 5362 95
+ 5261 20
+ 5364 0
+ 5261 8
= 5365 5366
imp 5367 95
all 5368
imp 5369 95
imp 109 5370
imp 5363 5371
all 5372
s 4337
* 5374 315
+ 5375 0
= 5376 113
imp 5377 95
all 5378
imp 5379 95
+ 5375 20
+ 5381 0
= 5382 136
imp 5383 95
all 5384
imp 5385 95
imp 109 5386
imp 5380 5387
all 5388
all 5389
spec 145 321 500
spec 5390 321 5391
spec 5373 220 5392
spec 5358 313 5393
spec 98 321 500
mp 5346 5394 5395
mp 320 5396 500
mp 5310 5342 5397
mp 5289 5304 5398
+ 5230 0
= 5400 5231
imp 5401 95
all 5402
imp 5403 95
= 5281 5230
imp 5405 95
all 5406
imp 5407 95
= 5295 2104
imp 5409 95
all 5410
imp 5411 95
= 2105 8
imp 5413 95
all 5414
imp 5415 95
imp 5416 5299
imp 5412 5417
+ 5261 5107
+ 5419 0
= 5420 20
imp 5421 95
all 5422
imp 5423 95
= 5420 8
imp 5425 95
all 5426
imp 5427 95
imp 109 5428
imp 5424 5429
all 5430
spec 126 5302 500
spec 5431 324 5432
spec 5418 325 5433
* 316 160
+ 5435 0
= 5436 5230
imp 5437 95
all 5438
imp 5439 95
= 5281 5435
imp 5441 95
all 5442
imp 5443 95
* 2098 220
= 5295 5445
imp 5446 95
all 5447
imp 5448 95
+ 5445 0
= 5450 8
imp 5451 95
all 5452
imp 5453 95
imp 5454 5299
imp 5449 5455
* 313 9
spec 5431 5457 5432
spec 5456 324 5458
= 5302 5457
= 5280 0
imp 5461 5299
spec 111 5302 500
spec 5462 5457 5463
= 0 5435
mulS 313 8
law 5466
refl 5457
law 5468
subst 5465 5457 5302 5467 5469
mp 5460 5464 5470
mp 5444 5459 5471
= 2084 316
imp 5473 95
all 5474
imp 5475 95
= 2099 2098
imp 5477 95
all 5478
imp 5479 95
* 2098 8
= 5450 5481
imp 5482 95
all 5483
imp 5484 95
imp 2135 5485
imp 5480 5486
= 5108 5107
imp 5488 95
all 5489
imp 5490 95
* 5107 20
+ 5492 0
* 5107 8
= 5493 5494
imp 5495 95
all 5496
imp 5497 95
imp 109 5498
imp 5491 5499
all 5500
+ 5374 0
= 5502 113
imp 5503 95
all 5504
imp 5505 95
* 5374 20
+ 5507 0
= 5508 149
imp 5509 95
all 5510
imp 5511 95
imp 109 5512
imp 5506 5513
all 5514
all 5515
spec 158 313 500
spec 5516 313 5517
spec 5501 9 5518
spec 5487 0 5519
spec 98 313 500
mp 5476 5520 5521
mp 178 5522 500
mp 5440 5472 5523
mp 5408 5434 5524
= 325 325
spec 5402 20 500
refl 325
law 5528
mp 5526 5527 5529
intro 5530
mp 5404 5525 5531
mp 5285 5399 5532
mp 5240 5279 5533
= 325 322
= 5231 0
imp 5536 5254
spec 111 325 500
spec 5537 322 5538
= 0 5222
refl 322
law 5541
subst 5540 322 315 500 5542
subst 5536 315 322 5543 500
mp 5535 5539 5544
mp 5236 5534 5545
mp 5228 5229 5546
intro 5547
mp 178 5548 4208
intro 5549
dne 5550
intro 5551
intro 5552
intro 5553
gen 5554
gen 5555
gen 5556
gen 5557
gen 5558
gen 5559
mp 335 5221 5560
intro 5561
= 0 8
imp 5563 95
spec 202 0 500
spec 201 8 5565
imp 122 95
imp 5567 509
spec 198 8 500
spec 5568 0 5569
mp 192 5570 500
mp 196 5566 5571
imp 358 122
spec 111 8 500
spec 5573 0 5574
refl 0
law 5576
subst 5563 0 8 500 5577
mp 105 5575 5578
mp 109 500 5579
intro 5580
mp 5564 5572 5581
intro 5582
gen 5583
gen 5584
mp 312 5562 5585
intro 5586
= 243 128
imp 5588 95
imp 242 5589
imp 5590 95
imp 5591 95
all 5592
imp 5593 95
imp 5594 95
all 5595
imp 5596 95
imp 212 5597
spec 255 8 500
spec 5598 0 5599
spec 4652 0 4653
spec 103 0 500
mp 103 5601 5602
subst 183 1 0 500 3562
mp 183 500 5604
intro 5605
mp 4650 5603 5606
mp 212 5600 5607
imp 4480 95
imp 4532 95
all 5610
imp 5611 95
spec 5610 0 500
imp 380 4532
imp 356 4571
all 5615
imp 4634 4598
all 5617
all 5618
spec 280 113 500
spec 5619 20 5620
spec 5616 8 5621
spec 5614 0 5622
mp 247 5623 500
mp 276 5613 5624
intro 5625
mp 5612 500 5626
intro 5627
gen 5628
mp 249 500 5629
intro 5630
dne 5631
mp 5609 500 5632
intro 5633
gen 5634
mp 252 5608 5635
intro 5636
dne 5637
mp 307 500 5638
intro 5639
= 8 8
imp 183 5641
+ 65 20
= 5643 20
imp 5644 95
all 5645
imp 5646 95
imp 5647 95
imp 178 5648
imp 5649 95
imp 212 5650
imp 5651 95
imp 5642 5652
imp 5653 95
spec 305 8 500
refl 8
law 5656
intro 5657
mp 5642 500 5658
imp 212 4650
spec 181 1 500
spec 5660 0 5661
mp 212 5662 500
subst 5563 0 1 500 5577
mp 2989 5663 5664
intro 5665
dne 5666
intro 5667
mp 5651 5659 5668
intro 5669
mp 5654 5655 5670
intro 5671
mp 307 500 5672
intro 5673
mp 184 5640 5674
intro 5675
dne 5676
gen 5677
gen 5678
mp 309 5587 5679
intro 5680
spec 5660 20 5661
= 208 160
imp 5683 95
all 5684
imp 5685 95
imp 178 212
imp 5686 5687
spec 3778 185 3779
spec 5688 20 5689
spec 4963 0 4964
mp 103 5691 5602
mp 218 5690 5692
mp 242 500 500
intro 5694
intro 5695
mp 246 500 5696
intro 5697
dne 5698
mp 242 5693 5699
mp 263 5682 5700
refl 20
law 5702
subst 258 20 1 500 5703
mp 4644 5701 5704
intro 5705
dne 5706
intro 5707
mp 259 500 5708
mp 242 500 5699
spec 267 8 500
mp 246 500 4666
intro 5712
dne 5713
mp 244 5711 5714
intro 5715
mp 269 5710 5716
intro 5717
intro 5718
mp 273 5709 5719
intro 5720
intro 5721
gen 5722
gen 5723
gen 5724
gen 5725
mp 281 5681 5726
intro 5727
spec 213 0 500
mp 212 5729 500
= 4006 128
imp 5731 95
imp 374 5732
imp 5733 95
imp 5734 95
all 5735
imp 5736 95
imp 5737 95
all 5738
imp 5739 95
= 243 315
imp 5741 95
imp 242 5742
imp 5743 95
imp 5744 95
all 5745
imp 5746 95
imp 5747 95
all 5748
imp 5749 95
subst 283 8 185 500 5657
= 10 160
imp 5752 95
all 5753
imp 5754 95
+ 2846 8
= 5756 128
imp 5757 95
all 5758
imp 5759 95
imp 5760 95
imp 5755 5761
imp 5762 95
imp 5763 95
all 5764
spec 237 0 500
spec 236 20 5766
= 10 313
imp 5768 95
all 5769
imp 5770 95
+ 5045 0
= 5772 315
imp 5773 95
imp 5771 5774
imp 5775 95
imp 5776 95
all 5777
imp 5778 95
imp 5779 95
all 5780
imp 5781 95
= 10 316
imp 5783 95
all 5784
imp 5785 95
+ 321 0
= 5787 429
imp 5788 95
imp 5786 5789
imp 5790 95
imp 5791 95
all 5792
imp 5793 95
imp 5794 95
all 5795
imp 5796 95
spec 5795 0 500
= 161 220
imp 5799 95
all 5800
imp 5801 95
imp 5802 5758
imp 5803 95
spec 5777 8 500
mp 5802 500 500
mp 5757 5806 500
intro 5807
mp 5804 5805 5808
intro 5809
mp 5779 5798 5810
intro 5811
mp 5797 500 5812
intro 5813
gen 5814
mp 5759 500 5815
intro 5816
dne 5817
intro 5818
mp 5760 500 500
intro 5820
intro 5821
mp 5762 500 5822
intro 5823
dne 5824
mp 5760 5819 5825
intro 5826
mp 5755 500 500
intro 5828
intro 5829
mp 5762 500 5830
intro 5831
dne 5832
mp 5755 5827 5833
intro 5834
mp 5763 5835 500
mp 5782 500 5836
intro 5837
gen 5838
mp 5765 5767 5839
intro 5840
dne 5841
subst 5750 185 8 5751 5842
mp 5740 500 5843
intro 5844
gen 5845
mp 188 5730 5846
intro 5847
dne 5848
intro 5849
gen 5850
gen 5851
mp 256 5728 5852
intro 5853
= 226 160
imp 5855 95
all 5856
imp 5857 95
imp 5858 95
imp 224 5859
imp 5860 95
imp 5861 95
all 5862
imp 5863 95
imp 236 5864
all 5865
= 5756 1
imp 5867 95
all 5868
imp 5869 95
imp 5870 95
imp 5755 5871
imp 5872 95
imp 5873 95
all 5874
imp 5875 95
ind 236
+ 64 1
= 5878 1
imp 5879 95
all 5880
imp 5881 95
imp 5882 95
imp 218 5883
imp 5884 95
spec 5874 1 500
spec 218 0 500
mp 218 500 5887
* 185 1
+ 5889 1
= 5890 1
spec 5880 1 500
* 9 1
+ 5893 1
= 5894 0
mul0 185
law 5896
add0 5889
law 5898
subst 5895 5889 1 5897 5899
mp 5891 5892 5900
intro 5901
mp 5882 5888 5902
intro 5903
mp 5885 5886 5904
intro 5905
mp 5876 5877 5906
+ 324 8
= 5908 220
imp 5909 95
all 5910
imp 5911 95
imp 5912 95
imp 5771 5913
imp 5914 95
imp 5915 95
all 5916
imp 5917 95
mp 230 500 500
intro 5919
intro 5920
mp 232 500 5921
intro 5922
dne 5923
* 316 0
+ 5925 8
= 5926 313
imp 5927 95
all 5928
imp 5929 95
imp 5930 95
imp 5786 5931
imp 5932 95
imp 5933 95
all 5934
imp 5935 95
= 9 220
imp 5937 95
s 160
+ 5939 0
= 5940 313
imp 5941 95
all 5942
imp 5943 95
+ 324 160
= 5945 220
imp 5946 95
all 5947
imp 5948 95
imp 5949 95
imp 5944 5950
imp 5951 95
spec 5934 9 500
= 161 313
imp 5954 95
all 5955
imp 5956 95
imp 2757 95
s 220
+ 5959 0
= 5960 8
imp 5961 95
all 5962
imp 5963 95
imp 5958 5964
imp 2135 5965
spec 202 9 500
spec 5966 220 5967
mp 5957 5968 500
mp 5938 5969 500
mp 5944 500 5970
+ 225 9
= 5972 160
spec 5947 0 500
+ 321 160
= 5975 0
s 226
+ 321 20
s 5978
= 5979 185
refl 5977
law 5981
subst 5980 226 20 500 5982
addS 225 8
law 5984
subst 5976 5977 160 5983 5985
mp 5973 5974 5986
intro 5987
mp 5949 5971 5988
intro 5989
mp 5952 5953 5990
intro 5991
mp 5936 500 5992
intro 5993
+ 324 1
= 5995 220
imp 5996 95
all 5997
imp 5998 95
imp 5999 95
imp 4958 6000
imp 6001 95
spec 5934 1 500
spec 218 113 500
mp 4958 500 6004
* 220 185
+ 6006 1
= 6007 160
spec 5997 185 500
+ 5457 1
= 6010 0
+ 225 220
= 5302 0
+ 70 0
+ 70 160
= 6014 6015
= 0 313
= 0 160
refl 9
law 6019
subst 6018 9 220 500 6020
refl 220
law 6022
subst 6017 220 9 6021 6023
+ 64 9
refl 6025
law 6026
subst 6016 9 220 6024 6027
subst 6013 5972 160 5986 6028
mulS 220 0
law 6030
add0 6006
law 6032
subst 6011 6006 6012 6031 6033
subst 6011 6012 160 6029 6034
mp 6008 6009 6035
intro 6036
mp 5999 6005 6037
intro 6038
mp 6002 6003 6039
intro 6040
mp 5936 500 6041
intro 6042
mp 5938 5994 6043
intro 6044
dne 6045
mp 5936 500 6046
intro 6047
gen 6048
mp 229 5924 6049
intro 6050
dne 6051
intro 6052
mp 224 500 500
intro 6054
intro 6055
mp 232 500 6056
intro 6057
dne 6058
mp 224 6053 6059
mp 5918 500 6060
intro 6061
gen 6062
mp 235 500 6063
intro 6064
dne 6065
intro 6066
gen 6067
mp 5866 5907 6068
gen 6069
mp 238 5854 6070
intro 6071
gen 5692
mp 219 6072 6073
intro 6074
spec 190 0 500
mp 184 6076 5666
intro 6077
gen 6078
mp 214 6075 6079
intro 6080
= 161 20
imp 6082 95
all 6083
imp 6084 95
spec 173 8 500
imp 109 2135
imp 517 6087
= 314 20
imp 6089 95
all 6090
imp 6091 95
imp 109 522
imp 6092 6093
all 6094
spec 126 9 500
spec 6095 0 6096
spec 6088 8 6097
imp 359 2135
imp 122 6099
spec 202 8 500
spec 6100 0 6101
mp 109 6102 500
mp 179 6103 500
mp 178 6098 6104
mp 196 6105 500
mp 6085 6086 6106
intro 6107
dne 6108
intro 6109
intro 6110
gen 6111
gen 6112
mp 207 6081 6113
intro 6114
mp 184 6076 500
spec 2071 0 500
+ 313 8
= 6118 0
= 0 134
refl 136
law 6121
subst 6120 136 20 500 6122
subst 258 20 136 6123 5703
= 6118 129
+ 57 4465
+ 113 185
+ 128 9
= 0 6128
= 6128 0
+ 113 208
+ 128 2509
= 6132 0
+ 57 114
+ 128 8
+ 57 6135
= 6136 208
= 129 4164
spec 18 113 500
spec 6138 0 6139
refl 6134
law 6141
subst 6137 114 4465 6140 6142
+ 128 208
+ 57 129
= 6144 6145
+ 315 11
+ 8 4264
= 6147 6148
all 6149
spec 37 113 500
spec 6150 57 6151
spec 6146 0 6152
subst 6133 6134 6126 6143 6153
= 6128 129
refl 6127
law 6156
subst 6155 185 208 4454 6157
subst 6130 6131 6126 6154 6158
subst 6129 6127 6126 6159 6157
+ 1174 0
+ 1347 8
= 6162 0
+ 1347 0
= 6164 6145
+ 2509 0
+ 57 11
= 6166 6167
all 6168
spec 26 57 500
spec 6169 113 6170
spec 6165 0 6171
subst 6163 6134 6126 6143 6172
= 6118 16
+ 113 57
spec 6138 57 6139
+ 128 57
= 0 6177
= 6177 0
+ 113 1
s 6180
+ 128 1
s 6182
= 6183 185
add0 113
law 6185
refl 6181
law 6187
subst 6184 6180 113 6186 6188
addS 113 1
law 6190
subst 6179 6181 220 6189 6191
refl 6175
law 6193
subst 6178 6175 220 6192 6194
subst 1163 6175 1174 6176 6195
refl 336
law 6197
subst 6174 220 1174 6196 6198
subst 6119 6161 6126 6173 6199
subst 6119 6126 6127 6160 6200
subst 6125 185 8 5751 6201
subst 6119 136 20 6124 6202
mp 514 6117 6203
intro 6204
mp 2073 500 6205
intro 6206
gen 6207
mp 188 6116 6208
intro 6209
dne 6210
mp 517 500 6211
intro 6212
= 113 114
= 0 6180
refl 1408
law 6216
subst 6215 1408 20 1410 6217
subst 6214 1 0 5664 6218
subst 992 28 8 500 6219
mp 40 500 6220
intro 6221
dne 6222
mp 517 500 6223
intro 6224
mp 184 6213 6225
intro 6226
dne 6227
mp 517 500 6228
intro 6229
gen 6230
mp 108 500 6231
intro 6232
dne 6233
intro 6234
intro 6235
gen 6236
gen 6237
mp 203 6115 6238
intro 6239
= 11 160
imp 6241 95
all 6242
imp 6243 95
imp 449 6244
all 6245
imp 198 6246
all 6247
imp 103 95
= 11 1
imp 6250 95
all 6251
imp 6252 95
imp 6249 6253
all 6254
ind 198
mp 103 500 5602
intro 6257
dne 6258
intro 6259
gen 6260
mp 6255 6256 6261
= 28 220
imp 6263 95
all 6264
imp 6265 95
= 11 313
imp 6267 95
all 6268
imp 6269 95
spec 167 0 500
spec 166 20 6271
= 129 8
imp 6273 95
all 6274
imp 6275 95
imp 6276 95
imp 6277 527
spec 6278 0 500
imp 6276 4982
spec 167 20 500
spec 6280 0 6281
mp 122 6282 500
subst 522 185 8 5751 6283
mp 517 500 6284
intro 6285
mp 5567 6279 6286
mp 509 6272 6287
subst 6270 185 8 5751 6288
mp 6266 500 6289
intro 6290
gen 6291
mp 188 6116 6292
intro 6293
dne 6294
mp 6244 500 6295
intro 6296
= 11 220
imp 6298 95
all 6299
imp 6300 95
spec 103 9 500
subst 6301 1 0 5664 6302
mp 6244 500 6303
intro 6304
mp 184 6297 6305
intro 6306
dne 6307
intro 6308
gen 6309
intro 6310
gen 6311
mp 6248 6262 6312
mp 199 6240 6313
intro 6314
= 185 1
imp 6316 95
= 9 185
imp 6318 95
all 6319
imp 6320 95
imp 6317 6321
imp 190 6322
all 6323
imp 3556 95
= 1 185
imp 6326 95
all 6327
imp 6328 95
imp 6325 6329
ind 190
mp 3556 500 3562
intro 6332
dne 6333
intro 6334
mp 6330 6331 6335
= 185 185
spec 6319 0 500
refl 185
law 6339
mp 6337 6338 6340
intro 6341
intro 6342
intro 6343
gen 6344
mp 6324 6336 6345
mp 191 6315 6346
intro 6347
mp 178 6098 500
spec 111 0 500
spec 110 8 6350
subst 283 8 0 500 5657
mp 5563 6351 6352
mp 196 6349 6353
mp 6085 6086 6354
intro 6355
intro 6356
gen 6357
gen 6358
mp 182 6348 6359
intro 6360
nz 0
law 6362
+ 8 185
= 6364 1018
+ 0 9
= 6366 2
= 9 1
imp 6367 6368
+ 0 160
= 6370 16
imp 6371 2491
all 6372
spec 49 185 500
spec 6373 1 6374
spec 6369 8 6375
+ 20 9
= 6377 0
+ 160 8
= 6379 0
= 0 1408
refl 1018
law 6382
subst 6381 1018 8 1020 6383
subst 6380 8 1018 6384 500
+ 57 16
= 0 6379
+ 1173 8
= 6388 0
+ 57 21
= 6390 208
= 28 45
spec 18 8 500
spec 6392 0 6393
refl 6167
law 6395
subst 6391 11 16 6394 6396
+ 1173 0
+ 57 28
= 6398 6399
spec 6169 8 6170
spec 6400 0 6401
subst 6389 6167 6386 6397 6402
= 6379 16
spec 6392 57 6393
+ 20 57
= 0 6406
= 6406 0
s 1408
= 6409 185
refl 4443
law 6411
subst 6410 1018 8 1020 6412
addS 8 1
law 6414
subst 6408 4443 9 6413 6415
refl 4439
law 6417
subst 6407 4439 9 6416 6418
subst 2757 4439 2509 6405 6419
refl 10
law 6421
subst 6404 9 2509 6420 6422
subst 6380 6166 6386 6403 6423
subst 6387 10 6386 6424 6422
+ 8 208
+ 20 2509
= 6427 0
+ 20 208
= 6429 6399
+ 113 11
+ 8 114
= 6431 6432
all 6433
spec 37 8 500
spec 6434 57 6435
spec 6430 0 6436
subst 6428 6167 6386 6397 6437
= 6377 28
refl 6364
law 6440
subst 6439 185 208 4454 6441
subst 6378 6426 6386 6438 6442
subst 6378 6386 10 6425 6443
subst 6378 10 1018 6385 6444
mp 6365 6376 6445
mp 6316 6363 6446
mp 95 500 6447
intro 6448
gen 6449
mp 171 500 6450
intro 6451
dne 6452
intro 6453
gen 6454
mp 174 6361 6455
intro 6456
spec 5017 0 500
+ 220 8
= 6459 185
= 0 136
refl 28
law 6462
subst 6461 28 8 500 6463
subst 283 8 28 6464 5657
= 6459 0
+ 57 45
s 28
s 136
= 0 6469
= 6469 0
+ 45 57
+ 8 113
+ 6473 57
= 6474 0
+ 0 1173
= 6426 6167
spec 37 0 500
spec 36 57 6478
spec 6477 20 6479
+ 0 6406
+ 8 6175
= 6482 11
= 114 4465
spec 18 20 500
spec 6484 57 6485
refl 6481
law 6487
subst 6483 6406 1173 6486 6488
+ 6473 0
= 6490 6432
spec 26 0 500
spec 25 20 6492
spec 6491 57 6493
subst 6475 6481 6476 6489 6494
subst 6475 6476 6467 6480 6495
s 45
= 0 6474
+ 45 1
s 6499
+ 6473 1
s 6501
= 6502 185
add0 45
law 6504
refl 6500
law 6506
subst 6503 6499 45 6505 6507
addS 45 1
law 6509
subst 6475 6500 6497 6508 6510
refl 6472
law 6512
subst 6498 6472 6497 6511 6513
= 6469 185
spec 6484 0 6485
refl 6468
law 6517
subst 6515 28 45 6516 6518
subst 6471 6497 6472 6514 6519
subst 6471 6472 6467 6496 6520
subst 6470 6468 6467 6521 6518
+ 1174 8
= 6523 0
+ 57 136
= 6525 208
refl 6399
law 6527
subst 6526 28 45 6516 6528
= 6161 6134
spec 6169 20 6170
spec 6530 0 6531
subst 6524 6399 6467 6529 6532
= 6459 16
= 0 6175
= 6175 0
= 6181 185
refl 6409
law 6538
subst 6537 1408 20 1410 6539
addS 20 1
law 6541
subst 6536 6409 160 6540 6542
refl 6406
law 6544
subst 6535 6406 160 6543 6545
subst 1159 6406 1173 6486 6546
refl 161
law 6548
subst 6534 160 1173 6547 6549
subst 6466 6398 6467 6533 6550
subst 6466 6467 6468 6522 6551
subst 6460 28 8 6465 6552
mp 162 6458 6553
intro 6554
mp 5019 500 6555
intro 6556
gen 6557
mp 108 500 6558
intro 6559
dne 6560
intro 6561
gen 6562
gen 6563
mp 168 6457 6564
intro 6565
+ 462 0
= 6567 147
imp 6568 95
all 6569
imp 6570 95
+ 4001 0
= 6572 462
imp 6573 95
all 6574
imp 6575 95
* 8 113
+ 6577 464
+ 462 6578
= 6579 147
spec 6574 6578 500
* 20 128
+ 6582 70
+ 4001 6583
= 6584 3534
+ 315 8
+ 429 20
= 0 6587
refl 6586
law 6589
subst 6588 6586 128 500 6590
subst 4558 128 6586 6591 5142
* 6587 8
+ 6582 6593
+ 4001 6594
* 6587 0
= 6595 6596
= 0 6135
refl 114
law 6599
subst 6598 114 20 500 6600
subst 258 20 114 6601 5703
= 6595 0
+ 6577 4019
+ 4041 6604
+ 70 6605
* 6586 114
* 6587 6135
= 0 6608
= 6608 0
+ 8 315
* 6611 4465
+ 20 429
+ 8 128
* 6613 6614
= 6615 0
+ 70 6577
+ 4041 4019
+ 6617 6618
+ 4186 6582
* 128 429
+ 4043 6621
+ 6620 6622
= 6623 0
+ 6577 6618
+ 70 6625
+ 6582 6622
+ 4186 6627
+ 4186 0
= 6628 6629
+ 6582 4285
+ 6582 0
+ 4043 6632
= 6631 6633
+ 4019 11
+ 4019 0
+ 8 6636
= 6635 6637
all 6638
spec 37 6577 500
spec 6639 4041 6640
spec 6634 4019 6641
refl 6626
law 6643
subst 6630 6625 6605 6642 6644
+ 6620 0
+ 4186 6632
= 6646 6647
+ 4187 8
+ 6649 0
+ 4187 11
= 6650 6651
all 6652
spec 26 70 500
spec 6653 6577 6654
spec 6648 6618 6655
subst 6624 6626 6606 6645 6656
* 8 4465
* 315 4465
+ 6658 6659
* 20 6614
* 429 6614
+ 6661 6662
= 6663 0
+ 6617 6659
+ 6620 6662
= 6666 6646
= 6662 0
+ 436 462
+ 4068 4001
= 6670 0
+ 4041 462
+ 4043 4001
= 6673 4285
refl 6672
law 6675
subst 6674 462 4019 4031 6676
= 6670 4035
refl 6669
law 6679
subst 6678 436 4041 4082 6680
subst 6671 6672 6618 6677 6681
* 429 11
+ 4068 434
= 6683 6684
spec 4158 0 4159
spec 6685 113 6686
subst 6668 6669 6618 6682 6687
refl 6665
law 6689
subst 6667 6659 6618 6688 6690
+ 0 6662
= 6663 6692
= 6661 0
+ 65 6577
+ 75 6582
+ 0 6582
= 6696 6697
spec 1988 0 1989
refl 6695
law 6700
subst 6698 65 70 6699 6701
* 113 11
+ 149 264
= 6703 6704
all 6705
spec 80 8 500
spec 6706 0 6707
spec 78 113 6708
subst 6694 6695 6617 6702 6709
refl 6660
law 6711
subst 6693 6658 6617 6710 6712
subst 6664 6665 6619 6691 6713
* 6613 0
+ 76 434
= 6715 6716
* 136 0
+ 264 65
= 6718 6719
all 6720
spec 86 8 500
spec 6721 315 6722
spec 6717 4465 6723
subst 6616 6660 6619 6714 6724
subst 6616 6619 6606 6657 6725
* 6611 114
* 6613 6135
= 6728 6715
refl 6727
law 6730
subst 6729 114 4465 6140 6731
* 0 6135
= 6608 6733
+ 0 429
= 4363 6735
spec 18 315 500
spec 6736 8 6737
refl 6607
law 6739
subst 6734 6586 6611 6738 6740
subst 6610 6727 6612 6732 6741
subst 6610 6612 6606 6726 6742
subst 6609 6607 6606 6743 6740
+ 4041 6577
+ 70 6745
+ 4019 6746
+ 4043 6582
+ 4186 6748
+ 6621 6749
= 6750 0
+ 4019 6745
+ 70 6752
+ 6621 6748
+ 4186 6754
= 6755 6629
= 6754 0
+ 4019 6577
+ 4041 6758
+ 6621 6582
+ 4043 6760
= 6761 4285
+ 6621 0
+ 0 6621
= 6763 6764
spec 18 4019 500
spec 6765 6577 6766
refl 6759
law 6768
subst 6762 6758 6604 6767 6769
+ 6621 4285
+ 4043 6763
= 6771 6772
* 315 4133
+ 6774 11
+ 6774 0
+ 8 6776
= 6775 6777
all 6778
spec 37 4019 500
spec 6779 4041 6780
spec 6773 6577 6781
subst 6757 6759 6605 6770 6782
refl 6753
law 6784
subst 6756 6752 6605 6783 6785
+ 6621 6629
+ 4186 6763
= 6787 6788
spec 6779 70 6780
spec 6789 6745 6790
subst 6751 6753 6606 6786 6791
* 6586 0
+ 6577 6793
+ 4019 6794
+ 6621 6594
= 6796 6763
= 6594 0
+ 70 4041
+ 6577 6799
+ 4186 4043
+ 6582 6801
= 6802 0
+ 6577 4041
+ 70 6804
+ 6582 4043
+ 4186 6806
= 6807 6629
= 6632 6697
spec 18 6577 500
spec 6809 4041 6810
refl 6805
law 6812
subst 6808 6804 6745 6811 6813
+ 6582 6629
= 6815 6647
spec 6639 70 6640
spec 6816 4041 6817
subst 6803 6805 6746 6814 6818
= 6594 6632
= 6593 0
* 6611 0
* 6613 8
= 6823 0
+ 65 436
+ 75 4068
= 6826 0
+ 70 436
+ 4186 4068
= 6829 6629
refl 6828
law 6831
subst 6830 436 4041 4082 6832
+ 0 4068
= 6826 6834
refl 6825
law 6836
subst 6835 65 70 6699 6837
subst 6827 6828 6799 6833 6838
spec 6717 0 6723
subst 6824 6825 6799 6839 6840
= 6593 70
refl 6793
law 6843
subst 6842 6586 6611 6738 6844
subst 6821 6822 6799 6841 6845
refl 6794
law 6847
subst 6820 6793 6799 6846 6848
subst 6798 6800 6746 6819 6849
refl 6795
law 6851
subst 6797 6794 6746 6850 6852
+ 0 6594
= 6595 6854
+ 462 6794
refl 6856
law 6857
subst 6855 462 4019 4031 6858
subst 6603 6795 6747 6853 6859
subst 6603 6747 6606 6792 6860
subst 6603 6606 6607 6744 6861
subst 6597 114 20 6602 6862
subst 6585 6586 128 6592 6863
mp 6580 6581 6864
intro 6865
mp 6576 500 6866
intro 6867
gen 6868
mp 117 500 6869
intro 6870
dne 6871
mp 6571 500 6872
intro 6873
gen 6874
mp 132 500 6875
intro 6876
dne 6877
intro 6878
intro 6879
gen 6880
gen 6881
gen 6882
gen 6883
mp 159 6566 6884
intro 6885
+ 315 113
+ 6887 0
= 6888 134
imp 6889 95
all 6890
imp 6891 95
+ 429 128
+ 6893 0
= 6894 6887
imp 6895 95
all 6896
imp 6897 95
+ 6887 11
= 6899 134
spec 6896 11 500
+ 6893 21
= 6902 4465
+ 6587 0
= 6902 6904
= 6902 0
+ 113 315
+ 8 6907
+ 0 6908
+ 6586 114
+ 6587 6135
= 0 6911
= 6911 0
+ 6611 4465
+ 6613 6614
= 6915 0
+ 0 6907
+ 8 6917
spec 6434 0 6435
spec 35 6907 6919
+ 315 4465
+ 8 6921
+ 429 6614
+ 20 6923
= 6924 28
= 6923 0
+ 0 6887
+ 8 6893
= 6928 11
spec 6736 113 6737
refl 6927
law 6931
subst 6929 6887 6907 6930 6932
+ 4133 11
+ 8 4313
= 6934 6935
all 6936
spec 37 315 500
spec 6937 0 6938
spec 4365 113 6939
subst 6926 6927 6917 6933 6940
refl 6922
law 6942
subst 6925 6921 6917 6941 6943
+ 6613 0
+ 20 4363
= 6945 6946
+ 136 0
= 6948 6431
all 6949
spec 26 8 500
spec 6950 315 6951
spec 6947 4465 6952
subst 6916 6922 6918 6944 6953
subst 6916 6918 6909 6920 6954
+ 6611 114
+ 6613 6135
= 6957 6945
refl 6956
law 6959
subst 6958 114 4465 6140 6960
+ 0 6135
= 6911 6962
refl 6910
law 6964
subst 6963 6586 6611 6738 6965
subst 6913 6956 6914 6961 6966
subst 6913 6914 6909 6955 6967
subst 6912 6910 6909 6968 6965
+ 6907 16
+ 128 429
+ 6971 4459
= 6972 0
+ 0 6611
+ 113 6974
+ 8 6613
+ 128 6976
= 6977 0
+ 113 6611
+ 0 6979
+ 128 6613
+ 8 6981
= 6982 11
+ 128 28
+ 20 129
= 6984 6985
spec 6150 8 6151
spec 6986 315 6987
refl 6980
law 6989
subst 6983 6979 6908 6988 6990
+ 128 11
+ 8 129
= 6992 6993
spec 6150 0 6151
spec 6994 6611 6995
subst 6978 6980 6909 6991 6996
+ 315 16
+ 113 6998
+ 429 4459
+ 128 7000
= 7001 129
= 7000 0
+ 0 6586
+ 8 6587
= 7005 11
refl 7004
law 7007
subst 7006 6586 6611 6738 7008
spec 4365 8 6939
subst 7003 7004 6974 7009 7010
refl 6999
law 7012
subst 7002 6998 6974 7011 7013
+ 6971 0
+ 128 4363
= 7015 7016
+ 6586 0
= 7018 6147
all 7019
spec 26 113 500
spec 7020 315 7021
spec 7017 16 7022
subst 6973 6999 6975 7014 7023
subst 6973 6975 6909 6997 7024
+ 6907 11
+ 6971 21
= 7027 7015
refl 7026
law 7029
subst 7028 11 16 6394 7030
+ 0 21
= 6902 7032
refl 6899
law 7034
subst 7033 6887 6907 6930 7035
subst 6906 7026 6970 7031 7036
subst 6906 6970 6909 7025 7037
subst 6906 6909 6910 6969 7038
subst 6905 114 20 6602 7039
subst 6903 6586 128 6592 7040
mp 6900 6901 7041
intro 7042
mp 6898 500 7043
intro 7044
gen 7045
mp 117 500 7046
intro 7047
dne 7048
mp 6892 500 7049
intro 7050
gen 7051
mp 132 500 7052
intro 7053
dne 7054
intro 7055
intro 7056
gen 7057
gen 7058
gen 7059
gen 7060
mp 146 6886 7061
intro 7062
= 129 20
imp 7064 95
all 7065
imp 7066 95
= 6992 20
spec 5000 11 500
+ 315 21
= 7070 0
= 7070 16
+ 315 20
= 0 7073
refl 6135
law 7075
subst 7074 6135 113 500 7076
refl 113
law 7078
subst 4481 113 6135 7077 7079
+ 0 6614
+ 6135 0
+ 7073 8
= 0 7083
= 7083 0
+ 6614 0
+ 20 315
+ 7087 8
= 7088 0
+ 8 4164
spec 35 128 6919
+ 20 6586
= 7092 28
spec 4266 0 4267
refl 6993
law 7095
subst 7093 129 4164 7094 7096
+ 7087 0
+ 20 4264
= 7098 7099
spec 6950 128 6951
spec 7100 0 7101
subst 7089 6993 7090 7097 7102
subst 7089 7090 7081 7091 7103
= 7083 16
spec 4266 8 4267
refl 7082
law 7107
subst 7105 6135 6614 7106 7108
subst 7085 7086 7081 7104 7109
subst 7084 7082 7081 7110 7108
+ 128 16
+ 315 4459
= 7113 0
+ 8 7073
= 7115 11
refl 6962
law 7117
subst 7116 6135 6614 7106 7118
spec 4366 0 4367
spec 6149 8 7120
subst 7114 6962 7081 7119 7121
= 7070 4264
refl 6992
law 7124
subst 7123 11 16 6394 7125
subst 7071 7112 7081 7122 7126
subst 7071 7081 7082 7111 7127
subst 7072 6135 113 7080 7128
subst 7071 114 20 6602 7129
mp 7068 7069 7130
intro 7131
mp 5002 500 7132
intro 7133
gen 7134
mp 117 500 7135
intro 7136
dne 7137
mp 7067 500 7138
intro 7139
gen 7140
mp 117 500 7141
intro 7142
dne 7143
intro 7144
intro 7145
gen 7146
gen 7147
gen 7148
mp 127 7063 7149
intro 7150
= 1018 0
spec 107 1 500
= 1408 0
subst 7154 8 0 500 1020
mp 7152 7153 7155
intro 7156
intro 7157
gen 7158
gen 7159
mp 112 7151 7160
intro 7161
spec 101 0 500
mp 6 7163 4423
intro 7164
gen 7165
mp 104 7162 7166
intro 7167
spec 96 1 500
mp 3 7169 2628
intro 7170
gen 7171
mp 99 7168 7172
intro 7173
* 75 185
* 8 185
* 20 7176
= 7175 7177
imp 90 7178
all 7179
* 65 1
* 8 51
= 7181 7182
ind 90
* 75 1
= 7185 0
* 8 1
* 20 1
= 7188 76
= 0 7187
mul0 0
law 7191
refl 51
law 7193
subst 7190 51 1 7192 7194
refl 7187
law 7196
subst 7189 1 51 7195 7197
= 0 7188
mul0 8
law 7200
subst 7199 7187 1 7201 7197
subst 2989 7187 7182 7198 7202
mul0 65
law 7204
subst 7186 1 7182 7203 7205
mp 7183 7184 7206
* 375 9
= 7208 0
+ 88 75
* 375 8
+ 7211 375
= 7212 0
+ 89 75
* 113 75
+ 7215 375
= 7216 0
+ 65 8
* 20 7218
+ 75 20
* 113 7220
= 7221 264
* 20 9
= 0 7223
mulS 8 0
law 7225
refl 7176
law 7227
subst 7224 7176 7218 7226 7228
refl 7219
law 7230
subst 7222 7218 7176 7229 7231
= 0 7221
* 113 243
+ 7215 264
= 7234 7235
* 128 11
+ 351 464
= 7237 7238
all 7239
spec 80 20 500
spec 7240 65 7241
spec 7236 8 7242
subst 7233 7219 7214 7243 7231
subst 7217 7219 7177 7232 7244
+ 0 375
= 7212 7246
refl 7210
law 7248
subst 7247 88 89 500 7249
subst 7213 7214 7177 7245 7250
mulS 75 0
law 7252
subst 7209 7210 7177 7251 7253
intro 7254
gen 7255
mp 7180 7207 7256
gen 7257
gen 7258
mp 93 7174 7259
intro 7260
* 412 8
= 7262 0
* 0 21
* 8 412
= 7265 0
+ 1987 70
+ 6577 4186
= 7268 0
+ 76 70
+ 149 4186
= 7271 4006
spec 72 0 500
spec 71 8 7273
refl 7270
law 7275
subst 7272 70 65 7274 7276
+ 0 4186
= 7268 7278
spec 71 20 7273
refl 7267
law 7281
subst 7279 1987 76 7280 7282
subst 7269 7270 83 7277 7283
* 8 114
+ 6577 65
= 7285 7286
spec 80 0 500
spec 79 20 7288
spec 7287 8 7289
subst 7266 7267 83 7284 7290
* 412 0
* 0 412
= 7292 7293
spec 72 21 500
spec 7294 0 7295
subst 7263 7264 83 7291 7296
gen 7297
gen 7298
gen 7299
mp 87 7261 7300
intro 7301
* 20 6364
* 20 185
+ 75 7304
= 7303 7305
imp 78 7306
all 7307
* 8 2
+ 65 7187
= 7309 7310
ind 78
* 20 1018
= 7313 0
= 75 0
+ 65 1
+ 75 1
= 7317 243
refl 7316
law 7319
subst 7318 1 7187 7202 7320
= 0 7317
add0 65
law 7323
subst 7322 7316 65 7324 7320
subst 7315 7316 7310 7321 7325
= 7313 76
refl 7309
law 7328
subst 7327 2 0 2628 7329
subst 7314 65 7310 7326 7330
mp 7311 7312 7331
* 113 6377
= 7333 0
* 20 12
s 21
* 113 7336
= 7337 0
+ 74 20
* 113 21
+ 7340 113
= 7341 0
+ 77 20
+ 375 149
+ 7344 113
= 7345 0
+ 76 20
+ 75 7347
+ 149 113
+ 375 7349
= 7350 376
* 113 9
= 0 7352
mulS 20 0
law 7354
refl 7304
law 7356
subst 7353 7304 7347 7355 7357
refl 7348
law 7359
subst 7351 7347 7304 7358 7360
+ 7344 0
+ 375 4006
= 7362 7363
+ 4742 0
+ 341 11
= 7365 7366
all 7367
spec 26 75 500
spec 7368 76 7369
spec 7364 20 7370
subst 7346 7348 7305 7361 7371
= 7341 4465
refl 7339
law 7374
subst 7373 74 77 500 7375
subst 7342 7343 7305 7372 7376
mulS 20 11
law 7378
subst 7338 7339 7305 7377 7379
= 7333 264
addS 8 0
law 7382
refl 7303
law 7384
subst 7381 6364 12 7383 7385
subst 7334 7335 7305 7380 7386
intro 7387
gen 7388
mp 7308 7332 7389
gen 7390
gen 7391
mp 81 7302 7392
intro 7393
* 185 8
= 7176 7395
imp 71 7396
all 7397
= 51 54
ind 71
= 7187 0
= 0 611
refl 54
law 7403
subst 7402 54 1 1049 7404
subst 7401 1 54 7405 7192
mp 7399 7400 7406
= 7223 0
= 7220 0
+ 70 8
* 9 20
= 0 7411
spec 68 0 500
spec 67 8 7413
refl 7395
law 7415
subst 7412 7395 7410 7414 7416
= 7220 45
refl 7218
law 7419
subst 7418 65 70 500 7420
subst 7409 7410 7395 7417 7421
subst 7408 7218 7395 7422 7226
intro 7423
gen 7424
mp 7398 7407 7425
gen 7426
mp 73 7394 7427
intro 7428
* 9 185
+ 7176 185
= 7430 7431
imp 67 7432
all 7433
+ 51 1
= 5889 7435
ind 67
= 5893 0
+ 7187 1
= 0 7439
add0 51
law 7441
refl 7435
law 7443
subst 7440 7435 51 7442 7444
subst 2989 51 7435 7445 7195
subst 7438 1 7435 7446 5897
mp 7436 7437 7447
* 160 9
= 7449 0
+ 5032 160
= 7451 0
+ 66 9
+ 75 8
+ 7454 160
= 7455 0
+ 66 8
s 7457
+ 7454 20
s 7459
= 7460 0
+ 7218 0
s 7462
+ 7220 8
s 7464
= 7465 0
+ 7218 185
+ 7220 9
= 7468 6366
refl 7467
law 7470
subst 7469 7218 7176 7229 7471
= 0 7468
addS 7218 0
law 7474
subst 7473 7467 7463 7475 7471
subst 7466 7467 7431 7472 7476
= 7460 185
+ 7454 0
+ 243 8
= 7479 7480
+ 4672 0
+ 376 8
= 7482 7483
all 7484
spec 32 65 500
spec 7485 0 7486
spec 7481 8 7487
refl 7458
law 7489
subst 7478 7457 7462 7488 7490
subst 7461 7463 7431 7477 7491
addS 66 8
law 7493
subst 7456 7458 7431 7492 7494
= 7451 6370
subst 7496 64 66 500 6027
subst 7452 7453 7431 7495 7497
mulS 9 0
law 7499
subst 7450 6025 7431 7498 7500
intro 7501
gen 7502
mp 7434 7448 7503
gen 7504
mp 69 7429 7505
intro 7506
* 57 185
= 7508 185
imp 62 7509
all 7510
* 57 1
= 7512 1
ind 62
mul0 57
law 7515
mp 7513 7514 7516
* 57 9
= 7518 0
+ 857 57
= 7520 0
s 1292
+ 857 1
s 7523
= 7524 0
s 61
s 857
= 7527 185
refl 7526
law 7529
subst 7528 61 0 500 7530
= 7524 185
add0 61
law 7533
refl 7522
law 7535
subst 7532 1292 61 7534 7536
subst 7525 7526 185 7531 7537
addS 61 1
law 7539
subst 7521 7522 185 7538 7540
mulS 57 0
law 7542
subst 7519 1135 185 7541 7543
intro 7544
gen 7545
mp 7511 7517 7546
mp 63 7507 7547
intro 7548
* 8 57
= 7550 0
+ 51 0
+ 7187 8
= 7553 0
= 7553 16
refl 7552
law 7556
subst 7555 51 1 7192 7557
subst 7554 5 0 4423 7558
mulS 0 1
law 7560
subst 7551 7552 0 7559 7561
gen 7562
mp 60 7549 7563
intro 7564
* 1 185
= 7566 1
imp 55 7567
all 7568
* 1 1
= 7570 1
ind 55
mul0 1
law 7573
mp 7571 7572 7574
* 1 9
= 7576 0
= 3868 0
add0 54
law 7579
subst 7578 54 1 500 7580
mulS 1 0
law 7582
subst 7577 784 1 7581 7583
intro 7584
gen 7585
mp 7569 7575 7586
mp 56 7565 7587
intro 7588
gen 7192
mp 53 7589 7590
intro 7591
= 114 28
= 113 20
imp 7593 7594
= 129 11
imp 7596 4761
all 7597
spec 43 20 500
spec 7598 8 7599
spec 7595 0 7600
= 136 0
= 6473 0
spec 17 8 4437
subst 7603 16 11 7604 500
subst 7602 45 11 7605 6516
mp 39 7601 7606
intro 7607
gen 7608
gen 7609
gen 7610
mp 50 7592 7611
intro 7612
+ 20 185
= 7614 6364
imp 7615 40
imp 41 7616
all 7617
= 1018 2
imp 7619 105
ind 41
subst 7154 2 0 2628 500
subst 358 1018 0 7622 6384
intro 7623
mp 7620 7621 7624
= 6468 12
inj 28 11
law 7627
+ 113 9
= 7629 0
subst 7630 6364 12 7383 500
= 0 7629
addS 20 0
law 7633
refl 7614
law 7635
subst 7632 7614 6468 7634 7636
subst 6471 7614 12 7631 7637
mp 7626 7628 7638
mp 39 500 7639
intro 7640
intro 7641
gen 7642
mp 7618 7625 7643
gen 7644
gen 7645
mp 44 7613 7646
intro 7647
+ 113 21
= 7649 0
+ 412 8
= 7651 0
+ 4459 0
+ 4460 0
+ 20 114
= 7654 7655
spec 6950 20 6951
spec 7656 0 7657
= 7651 16
spec 6484 8 6485
refl 22
law 7661
subst 7659 21 4459 7660 7662
subst 7652 7653 34 7658 7663
= 0 7651
+ 412 0
+ 113 28
= 7666 7667
= 7082 6992
all 7669
spec 26 20 500
spec 7670 8 7671
spec 7668 0 7672
subst 7665 22 23 7673 7662
subst 7650 22 34 7664 7674
gen 7675
gen 7676
gen 7677
mp 38 7648 7678
intro 7679
+ 20 16
+ 136 20
= 0 7682
spec 7670 0 7671
spec 6949 8 7684
refl 29
law 7686
subst 7683 29 7681 7685 7687
= 7649 114
refl 23
law 7690
subst 7689 11 16 6394 7691
subst 7650 7681 29 7688 7692
subst 7652 23 29 7693 7673
gen 7694
gen 7695
gen 7696
mp 33 7680 7697
intro 7698
+ 21 185
+ 20 6364
= 7700 7701
imp 24 7702
all 7703
+ 11 1
+ 8 2
= 7705 7706
ind 24
+ 21 1
= 7709 0
= 21 28
= 0 1018
refl 2
law 7713
subst 7712 2 0 2628 7714
refl 11
law 7716
subst 7711 0 2 7715 7717
add0 11
law 7719
subst 7710 11 7706 7718 7720
mp 7707 7708 7721
+ 412 9
= 7723 0
s 22
s 7651
= 7726 0
s 23
s 7649
= 7729 0
+ 20 12
+ 113 7336
= 7732 114
= 0 6377
subst 7734 6364 12 7383 6441
refl 7731
law 7736
subst 7733 12 6364 7735 7737
= 0 7732
addS 20 11
law 7740
subst 7739 7731 7728 7741 7737
subst 7730 7731 7701 7738 7742
= 7726 185
refl 7725
law 7745
subst 7744 22 23 500 7746
subst 7727 7728 7701 7743 7747
addS 21 0
law 7749
subst 7724 7725 7701 7748 7750
intro 7751
gen 7752
mp 7704 7722 7753
gen 7754
gen 7755
mp 27 7699 7756
intro 7757
+ 185 8
= 6364 7759
imp 17 7760
all 7761
= 2 5
ind 17
= 0 1012
refl 5
law 7766
subst 7765 5 0 4423 7767
subst 7152 0 5 7768 2628
mp 7763 7764 7769
= 7336 0
s 16
+ 9 20
= 0 7773
spec 14 0 500
spec 13 8 7775
refl 7759
law 7777
subst 7774 7759 7772 7776 7778
= 7336 185
refl 12
law 7781
subst 7780 11 16 500 7782
subst 7771 7772 7759 7779 7783
subst 6378 12 7759 7784 7383
intro 7785
gen 7786
mp 7762 7770 7787
gen 7788
mp 19 7758 7789
intro 7790
+ 9 185
s 6364
= 7792 7793
imp 13 7794
all 7795
+ 185 1
= 7797 4442
ind 13
+ 9 1
= 7800 0
subst 6318 0 2 7715 6340
add0 185
law 7803
subst 7801 185 4442 7802 7804
mp 7798 7799 7805
+ 160 9
= 7807 0
s 10
s 6379
= 7810 0
s 12
s 7336
= 7813 185
refl 7812
law 7815
subst 7814 12 6364 7735 7816
= 7810 185
refl 7809
law 7819
subst 7818 10 12 500 7820
subst 7811 7812 7793 7817 7821
addS 9 0
law 7823
subst 7808 7809 7793 7822 7824
intro 7825
gen 7826
mp 7796 7806 7827
gen 7828
mp 15 7791 7829
intro 7830
+ 1 185
= 7832 185
imp 6 7833
all 7834
ind 6
mp 618 7836 1026
+ 1 9
= 7838 0
s 5
s 1012
= 7841 185
refl 7840
law 7843
subst 7842 5 0 500 7844
addS 1 0
law 7846
subst 7839 7840 185 7845 7847
intro 7848
gen 7849
mp 7835 7837 7850
mp 7 7831 7851
intro 7852
gen 2628
mp 4 7853 7854"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n2) = ((Nat.succ (Nat.succ 0)) * n0)))))) → (n1 = n0)))) :=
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
