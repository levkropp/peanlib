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
= 0 1
v n0
v n1
= 3 4
imp 2 5
s 1
+ 7 3
v n3
= 8 9
bot
imp 10 11
all 12
imp 13 11
s 4
+ 15 3
= 16 9
imp 17 11
all 18
imp 19 11
* 9 3
+ 21 4
= 22 0
imp 23 11
all 24
imp 25 11
imp 26 11
imp 20 27
imp 28 11
imp 14 29
imp 30 11
imp 6 31
imp 32 11
s 0
+ 34 3
= 35 9
imp 36 11
all 37
imp 38 11
imp 39 5
imp 33 40
all 41
all 42
all 43"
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
= 5 5
imp 239 420
= 402 17
imp 422 76
all 423
imp 424 76
imp 425 76
imp 401 426
imp 427 76
imp 245 428
imp 429 76
imp 421 430
imp 431 76
= 1 5
imp 239 433
= 349 17
imp 435 76
all 436
imp 437 76
imp 438 76
imp 224 439
imp 440 76
imp 245 441
imp 442 76
imp 434 443
imp 444 76
= 94 0
= 5 17
imp 446 447
= 190 109
imp 449 76
all 450
imp 451 76
= 142 109
imp 453 76
all 454
imp 455 76
* 109 1
+ 457 17
= 458 94
imp 459 76
all 460
imp 461 76
imp 462 76
imp 456 463
imp 464 76
imp 452 465
imp 466 76
imp 448 467
imp 468 76
imp 446 374
+ 457 5
= 471 94
imp 472 76
all 473
imp 474 76
imp 475 76
imp 249 476
imp 477 76
imp 452 478
imp 479 76
imp 470 480
imp 481 76
imp 482 86
imp 469 483
= 109 0
imp 485 396
= 190 291
imp 487 76
all 488
imp 489 76
= 142 291
imp 491 76
all 492
imp 493 76
* 291 1
+ 495 17
= 496 109
imp 497 76
all 498
imp 499 76
imp 500 76
imp 494 501
imp 502 76
imp 490 503
imp 504 76
imp 486 505
imp 506 76
imp 485 346
+ 495 5
= 509 109
imp 510 76
all 511
imp 512 76
imp 513 76
imp 326 514
imp 515 76
imp 490 516
imp 517 76
imp 508 518
imp 519 76
imp 520 86
imp 507 521
all 522
= 5 109
imp 239 524
= 402 291
imp 526 76
all 527
imp 528 76
imp 529 76
imp 401 530
imp 531 76
imp 245 532
imp 533 76
imp 525 534
imp 535 76
= 1 109
imp 239 537
= 349 291
imp 539 76
all 540
imp 541 76
imp 542 76
imp 224 543
imp 544 76
imp 245 545
imp 546 76
imp 538 547
imp 548 76
imp 549 86
imp 536 550
all 551
all 552
hyp
spec 418 5 554
spec 553 17 555
spec 523 1 556
spec 484 5 557
mp 445 558 554
refl 5
law 560
intro 561
mp 421 554 562
mp 401 554 554
* 17 0
+ 565 5
= 566 5
spec 423 0 554
* 94 0
+ 569 17
= 570 1
+ 0 5
spec 3 5 554
= 570 42
mul0 17
law 575
refl 566
law 577
subst 574 565 0 576 578
subst 571 572 5 573 579
mp 567 568 580
intro 581
mp 425 564 582
intro 583
intro 584
mp 429 563 585
intro 586
mp 432 559 587
intro 588
imp 482 391
imp 240 346
= 376 109
imp 592 76
all 593
imp 594 76
imp 595 76
imp 285 596
imp 597 76
imp 272 598
imp 599 76
imp 591 600
imp 601 76
= 8 109
imp 603 76
all 604
imp 605 76
imp 602 606
all 607
spec 394 5 554
spec 608 17 609
spec 590 1 610
mp 445 611 554
mp 177 589 612
intro 613
intro 614
gen 615
gen 616
gen 617
intro 618
imp 239 76
= 312 109
imp 621 76
all 622
imp 623 76
imp 624 404
imp 625 76
= 458 291
imp 627 76
all 628
imp 629 76
imp 630 76
imp 456 631
imp 632 76
= 94 17
imp 316 628
imp 635 76
imp 634 76
imp 86 637
= 290 291
imp 639 76
all 640
imp 641 76
+ 327 94
= 643 291
imp 644 76
imp 642 645
imp 646 76
+ 292 1
v n6
= 648 649
imp 650 76
all 651
imp 652 76
* 291 17
+ 654 109
= 655 649
imp 656 76
imp 653 657
imp 658 76
= 7 649
imp 660 76
all 661
imp 662 76
* 291 5
+ 664 1
= 665 649
imp 666 76
imp 663 667
imp 668 76
= 109 1
imp 670 76
imp 37 671
imp 672 76
imp 669 673
imp 659 674
s 649
+ 676 1
v n7
= 677 678
imp 679 76
all 680
imp 681 76
* 649 94
+ 683 291
= 684 678
imp 685 76
imp 682 686
imp 687 76
= 7 678
imp 689 76
all 690
imp 691 76
* 649 5
+ 693 1
= 694 678
imp 695 76
imp 692 696
imp 697 76
= 291 1
imp 699 76
imp 333 700
imp 701 76
imp 698 702
imp 688 703
all 704
v n8
= 312 706
imp 707 76
all 708
imp 709 76
* 678 109
+ 711 17
= 712 706
imp 713 76
imp 710 714
imp 715 76
= 7 706
imp 717 76
all 718
imp 719 76
* 678 5
+ 721 1
= 722 706
imp 723 76
imp 720 724
imp 725 76
= 109 5
imp 727 335
imp 728 76
imp 726 729
imp 716 730
all 731
all 732
v n9
= 312 734
imp 735 76
all 736
imp 737 76
* 706 94
+ 739 17
= 740 734
imp 741 76
imp 738 742
imp 743 76
= 7 734
imp 745 76
all 746
imp 747 76
* 706 5
+ 749 1
= 750 734
imp 751 76
imp 748 752
imp 753 76
imp 754 337
imp 744 755
all 756
all 757
all 758
v n10
= 318 760
imp 761 76
imp 316 762
imp 763 76
= 328 760
imp 765 76
imp 326 766
imp 767 76
imp 768 337
imp 764 769
all 770
all 771
all 772
all 773
spec 344 291 554
spec 774 109 775
spec 759 5 776
spec 733 94 777
spec 705 1 778
spec 675 17 779
mp 647 780 554
mp 636 781 554
mp 634 554 554
intro 783
intro 784
mp 638 782 785
intro 786
dne 787
intro 788
mp 316 554 554
mp 627 790 554
intro 791
mp 636 789 792
mp 634 554 793
intro 794
gen 795
mp 629 554 796
intro 797
dne 798
intro 799
mp 630 554 554
intro 801
intro 802
mp 632 554 803
intro 804
dne 805
mp 630 800 806
intro 807
mp 456 554 554
intro 809
intro 810
mp 632 554 811
intro 812
dne 813
mp 456 808 814
intro 815
imp 446 524
imp 452 633
imp 818 76
imp 817 819
mp 818 554 554
intro 821
intro 822
mp 820 554 823
intro 824
dne 825
= 0 94
imp 827 76
= 2 109
imp 829 76
all 830
imp 831 76
= 0 1
imp 833 76
imp 834 194
imp 84 835
spec 183 0 554
spec 836 94 837
spec 84 94 554
mp 832 838 839
refl 0
law 841
subst 164 0 94 554 842
mp 446 554 843
intro 844
mp 828 840 845
mp 452 826 846
mp 633 816 847
intro 848
mp 624 554 554
mp 403 850 554
intro 851
mp 626 849 852
mp 37 554 853
intro 854
gen 855
mp 405 554 856
intro 857
dne 858
intro 859
mp 406 554 554
intro 861
intro 862
mp 408 554 863
intro 864
dne 865
mp 406 860 866
intro 867
intro 564
intro 869
mp 408 554 870
intro 871
dne 872
mp 401 868 873
intro 874
mp 410 554 554
intro 876
intro 877
mp 412 554 878
intro 879
dne 880
= 0 17
imp 882 76
= 2 94
imp 884 76
all 885
imp 886 76
spec 836 17 837
spec 84 17 554
mp 887 888 889
subst 164 0 17 554 842
mp 239 554 891
intro 892
mp 883 890 893
mp 245 881 894
mp 409 875 895
mp 86 554 896
intro 897
mp 347 554 554
intro 899
intro 900
mp 359 554 901
intro 902
dne 903
mp 239 904 554
refl 1
law 906
subst 433 1 94 905 907
mp 397 554 554
intro 909
intro 910
mp 412 554 911
intro 912
dne 913
mp 239 914 554
subst 334 94 1 908 915
mp 86 554 916
intro 917
mp 620 898 918
intro 919
dne 920
intro 921
intro 922
gen 923
gen 924
gen 925
gen 926
mp 419 619 927
intro 928
imp 239 164
+ 130 1
= 931 109
imp 932 76
imp 249 933
imp 934 76
imp 935 76
all 936
imp 937 76
imp 245 938
imp 939 76
imp 930 940
imp 941 76
imp 942 76
all 943
= 225 291
imp 945 76
imp 224 946
imp 947 76
imp 948 76
all 949
imp 950 76
imp 272 951
imp 952 76
imp 268 953
imp 954 76
imp 955 76
all 956
imp 957 76
spec 280 17 554
spec 958 5 959
= 25 109
imp 961 76
all 962
imp 963 76
+ 5 63
= 965 94
spec 962 63 554
+ 17 130
= 968 1
imp 446 240
= 129 291
imp 971 76
imp 326 972
imp 973 76
imp 974 76
all 975
imp 976 76
imp 452 977
imp 978 76
imp 970 979
imp 980 76
imp 446 537
= 471 291
imp 983 76
all 984
imp 985 76
imp 986 76
imp 249 987
imp 988 76
imp 452 989
imp 990 76
imp 982 991
imp 992 76
imp 993 932
imp 981 994
imp 485 240
+ 654 1
= 997 649
imp 998 76
imp 663 999
imp 1000 76
imp 1001 76
all 1002
imp 1003 76
imp 490 1004
imp 1005 76
imp 996 1006
imp 1007 76
= 1 291
imp 485 1009
= 509 649
imp 1011 76
all 1012
imp 1013 76
imp 1014 76
imp 326 1015
imp 1016 76
imp 490 1017
imp 1018 76
imp 1010 1019
imp 1020 76
imp 1021 329
imp 1008 1022
all 1023
= 251 678
imp 1025 76
imp 249 1026
imp 1027 76
imp 1028 76
all 1029
imp 1030 76
imp 245 1031
imp 1032 76
imp 241 1033
imp 1034 76
= 1 649
imp 239 1036
= 349 678
imp 1038 76
all 1039
imp 1040 76
imp 1041 76
imp 224 1042
imp 1043 76
imp 245 1044
imp 1045 76
imp 1037 1046
imp 1047 76
= 225 649
imp 1048 1049
imp 1035 1050
all 1051
all 1052
spec 372 94 554
spec 1053 17 1054
spec 1024 1 1055
spec 995 5 1056
mp 942 1057 554
mp 413 1058 554
* 1 17
+ 1060 5
+ 130 17
= 1 1062
= 1062 42
* 1 94
= 348 1065
spec 59 17 554
spec 1066 1 1067
refl 376
law 1069
subst 1064 63 1060 1068 1070
subst 1063 376 1061 1071 1070
+ 5 1060
= 25 42
spec 15 5 554
spec 1074 1060 1075
= 968 25
refl 965
law 1078
subst 1077 63 1060 1068 1079
subst 969 1073 1061 1076 1080
subst 969 1061 376 1072 1081
subst 969 376 94 1059 1082
mp 966 967 1083
intro 1084
mp 964 554 1085
intro 1086
gen 1087
mp 944 960 1088
intro 1089
dne 1090
intro 1091
gen 1092
gen 1093
gen 1094
mp 395 929 1095
intro 1096
imp 446 239
+ 317 1
= 1099 291
imp 1100 76
imp 326 1101
imp 1102 76
imp 1103 76
all 1104
imp 1105 76
imp 452 1106
imp 1107 76
imp 1098 1108
imp 1109 76
imp 993 255
imp 1110 1111
imp 452 1112
imp 1021 332
imp 1008 1114
imp 490 1115
all 1116
imp 1049 76
imp 224 1118
imp 1119 76
imp 1048 1120
imp 1035 1121
imp 245 1122
all 1123
all 1124
spec 366 94 554
spec 1125 17 1126
spec 1117 5 1127
spec 1113 1 1128
mp 245 1129 894
mp 262 1130 554
mp 360 1131 554
mp 226 554 554
intro 1133
intro 1134
mp 228 1132 1135
intro 1136
dne 1137
mp 226 554 1138
intro 1139
+ 250 5
= 1141 1
spec 3 1 554
= 1141 13
= 250 1
* 0 5
spec 49 5 554
= 250 1060
refl 62
law 1149
subst 1148 17 0 554 1150
subst 1145 1146 0 1147 1151
refl 225
law 1153
subst 1144 62 0 1152 1154
subst 1142 2 1 1143 1155
subst 1142 1 94 905 1156
mp 226 554 1157
intro 1158
mp 620 1140 1159
intro 1160
dne 1161
intro 1162
intro 1163
gen 1164
gen 1165
gen 1166
gen 1167
mp 373 1097 1168
intro 1169
mp 259 554 554
intro 1171
intro 1172
mp 261 554 1173
intro 1174
dne 1175
mp 245 1176 554
= 1141 109
imp 1178 76
imp 456 1179
imp 1180 76
* 291 109
+ 1182 1
= 1183 649
imp 1184 76
imp 663 1185
imp 1186 76
= 94 1
imp 447 76
imp 1188 1189
+ 317 5
= 1191 291
imp 1192 76
imp 494 1193
imp 1194 76
= 312 649
imp 1196 76
all 1197
imp 1198 76
+ 1182 17
= 1200 649
imp 1201 76
imp 1199 1202
imp 1203 76
imp 669 729
imp 1204 1205
= 290 678
imp 1207 76
all 1208
imp 1209 76
* 649 291
+ 1211 94
= 1212 678
imp 1213 76
imp 1210 1214
imp 1215 76
= 291 5
imp 1188 76
imp 1217 1218
imp 1219 76
imp 698 1220
imp 1216 1221
all 1222
* 678 649
+ 1224 17
= 1225 706
imp 1226 76
imp 710 1227
imp 1228 76
= 649 5
imp 1230 335
imp 1231 76
imp 726 1232
imp 1229 1233
all 1234
all 1235
spec 759 94 776
spec 1236 5 1237
spec 1223 1 1238
spec 1206 17 1239
mp 1195 1240 554
mp 636 1241 554
mp 447 554 554
intro 1243
intro 1244
mp 1190 1242 1245
intro 1246
dne 1247
subst 1187 5 17 1248 554
intro 1249
mp 636 1250 792
mp 322 554 1251
intro 1252
gen 1253
mp 629 554 1254
intro 1255
dne 1256
intro 1257
mp 630 1258 806
intro 1259
mp 456 1260 814
intro 1261
mp 452 826 554
mp 633 1262 1263
intro 1264
mp 252 554 554
intro 1266
intro 1267
mp 254 554 1268
intro 1269
dne 1270
mp 252 1265 1271
intro 1272
mp 249 554 554
intro 1274
intro 1275
mp 254 554 1276
intro 1277
dne 1278
mp 249 1273 1279
intro 1280
mp 255 1281 554
mp 1181 554 1282
intro 1283
gen 1284
mp 257 1177 1285
intro 1286
dne 1287
intro 1288
intro 1289
intro 1290
gen 1291
gen 1292
gen 1293
gen 1294
mp 367 1170 1295
intro 1296
= 291 166
imp 1298 76
all 1299
spec 195 109 554
= 190 202
imp 1302 76
all 1303
imp 1304 76
= 190 289
imp 1306 76
all 1307
imp 1308 76
= 290 5
imp 1310 76
all 1311
imp 1312 76
imp 1313 194
imp 1309 1314
imp 90 194
imp 272 1316
all 1317
spec 107 189 554
spec 1318 141 1319
spec 1315 109 1320
imp 84 200
spec 148 0 554
spec 1322 17 1323
mp 887 1324 889
mp 1305 1321 1325
intro 790
intro 1327
mp 321 554 1328
intro 1329
dne 1330
mp 316 1326 1331
mp 490 1301 1332
= 109 17
imp 333 76
imp 1334 1335
imp 1336 76
= 290 6
imp 1338 76
all 1339
imp 1340 76
* 166 109
+ 1342 94
= 1343 649
imp 1344 76
imp 1341 1345
imp 1346 76
* 166 17
+ 1348 5
= 1349 649
imp 1350 76
imp 146 1351
imp 1352 76
= 95 291
imp 1354 76
all 1355
imp 1356 76
+ 291 1
= 1358 94
imp 1359 76
all 1360
imp 1361 76
+ 649 1
= 1363 5
imp 1364 76
all 1365
imp 1366 76
= 8 649
imp 1368 76
all 1369
imp 1370 76
imp 1371 699
imp 1367 1372
spec 187 109 554
spec 1373 17 1374
= 312 141
imp 1376 76
all 1377
imp 1378 76
* 6 94
+ 1380 17
= 1381 678
+ 51 109
= 1383 678
imp 1384 606
imp 1382 1385
imp 1379 1386
= 290 202
imp 1388 76
all 1389
imp 1390 76
* 141 5
+ 1392 94
= 1393 706
* 141 1
+ 1395 291
= 1396 706
imp 1397 177
imp 1394 1398
imp 1391 1399
all 1400
= 648 289
imp 1402 76
all 1403
imp 1404 76
* 202 5
+ 1406 109
= 1407 734
+ 207 17
= 1409 734
imp 1410 177
imp 1408 1411
imp 1405 1412
all 1413
all 1414
= 298 760
= 301 760
imp 1417 177
imp 1416 1418
imp 296 1419
all 1420
all 1421
all 1422
v n11
= 298 1424
= 301 1424
imp 1426 177
imp 1425 1427
imp 296 1428
all 1429
all 1430
all 1431
all 1432
spec 310 649 554
spec 1433 1 1434
spec 1423 5 1435
spec 1415 94 1436
spec 1401 17 1437
spec 1387 109 1438
mp 146 1439 554
mp 1350 1440 554
mp 1344 1441 554
mp 1362 1375 1442
= 648 141
imp 1444 76
all 1445
imp 1446 76
* 6 291
+ 1448 109
= 1449 678
+ 51 17
= 1451 678
imp 1452 1371
imp 1450 1453
imp 1447 1454
= 677 202
imp 1456 76
all 1457
imp 1458 76
+ 1392 291
= 1460 706
+ 1395 94
= 1462 706
imp 1463 177
imp 1461 1464
imp 1459 1465
all 1466
s 678
+ 1468 1
= 1469 289
imp 1470 76
all 1471
imp 1472 76
+ 1406 649
= 1474 734
imp 1475 1411
imp 1473 1476
all 1477
all 1478
spec 1423 94 1435
spec 1479 5 1480
spec 1467 109 1481
spec 1455 17 1482
mp 1341 1483 554
mp 1344 1484 554
mp 1350 1485 554
mp 1357 1443 1486
mp 1334 554 1487
+ 1342 5
= 1343 1489
+ 1 109
= 1491 42
imp 1492 1334
+ 1 291
= 1494 13
imp 1495 1217
all 1496
spec 46 94 554
spec 1497 5 1498
spec 1493 1342 1499
= 1449 1
= 678 1
= 1381 1451
refl 109
law 1504
subst 1009 109 17 1487 1505
refl 1349
law 1507
subst 1503 17 109 1506 1508
= 1 1381
subst 1510 1349 649 554 1508
subst 1502 1349 1489 1509 1511
subst 1501 649 1489 1512 554
mp 1490 1500 1513
mp 333 1488 1514
intro 1515
intro 1516
mp 1350 554 554
intro 1518
intro 1519
mp 1352 554 1520
intro 1521
dne 1522
mp 1350 1517 1523
intro 1524
mp 146 554 554
intro 1526
intro 1527
mp 1352 554 1528
intro 1529
dne 1530
mp 146 1525 1531
intro 1532
= 312 5
imp 1534 76
all 1535
imp 1536 76
+ 1065 17
= 1538 678
imp 1539 76
imp 1537 1540
imp 1541 76
subst 1542 291 166 554 554
mp 1353 1533 1543
intro 1544
mp 1344 554 554
intro 1546
intro 1547
mp 1346 554 1548
intro 1549
dne 1550
mp 1344 1545 1551
intro 1552
mp 1341 554 554
intro 1554
intro 1555
mp 1346 554 1556
intro 1557
dne 1558
mp 1341 1553 1559
intro 1560
= 648 5
imp 1562 76
all 1563
imp 1564 76
* 1 291
+ 1566 109
= 1567 678
imp 1568 76
imp 1565 1569
imp 1570 76
subst 1571 291 166 554 554
mp 1347 1561 1572
mp 1337 554 1573
intro 1574
gen 1575
mp 1300 1333 1576
intro 1577
dne 1578
intro 1579
intro 1580
gen 1581
gen 1582
gen 1583
gen 1584
gen 1585
gen 1586
mp 345 1297 1587
intro 1588
* 292 17
+ 1590 109
s 1591
+ 1592 1
= 1593 1591
imp 1594 76
all 1595
imp 1596 76
spec 154 298 554
* 292 5
+ 1599 94
+ 1600 1
= 1601 1591
imp 1602 76
all 1603
imp 1604 76
= 1593 1600
imp 1606 76
all 1607
imp 1608 76
* 676 94
+ 1610 291
s 1611
+ 1612 1
* 676 17
+ 1614 109
= 1613 1615
imp 1616 76
all 1617
imp 1618 76
+ 1615 1
= 1620 5
imp 1621 76
all 1622
imp 1623 76
= 1613 5
imp 1625 76
all 1626
imp 1627 76
imp 1624 1628
imp 1619 1629
* 1468 109
+ 1631 649
s 1632
+ 1633 1
= 1634 17
imp 1635 76
all 1636
imp 1637 76
= 1634 5
imp 1639 76
all 1640
imp 1641 76
imp 90 1642
imp 1638 1643
all 1644
s 298
spec 107 1646 554
spec 1645 301 1647
spec 1630 298 1648
+ 1590 292
+ 1650 1
= 1651 1600
imp 1652 76
all 1653
imp 1654 76
= 1593 1650
imp 1656 76
all 1657
imp 1658 76
+ 1610 676
= 1613 1660
imp 1661 76
all 1662
imp 1663 76
+ 1660 1
= 1665 5
imp 1666 76
all 1667
imp 1668 76
imp 1669 1628
imp 1664 1670
+ 297 289
spec 1645 1672 1647
spec 1671 301 1673
+ 1590 289
+ 1675 1
= 1676 1650
imp 1677 76
all 1678
imp 1679 76
= 1593 1675
imp 1681 76
all 1682
imp 1683 76
+ 1610 292
= 1613 1685
imp 1686 76
all 1687
imp 1688 76
+ 1685 1
= 1690 5
imp 1691 76
all 1692
imp 1693 76
imp 1694 1628
imp 1689 1695
+ 297 202
spec 1645 1697 1647
spec 1696 1672 1698
= 1646 1697
= 1592 1
imp 1701 1628
spec 92 1646 554
spec 1702 1697 1703
= 1 1675
addS 297 94
law 1706
refl 1697
law 1708
subst 1705 1697 1646 1707 1709
mp 1700 1704 1710
mp 1684 1699 1711
+ 1590 1
= 1713 1590
imp 1714 76
all 1715
imp 1716 76
+ 1610 1
= 1718 1610
imp 1719 76
all 1720
imp 1721 76
+ 1610 5
= 1690 1723
imp 1724 76
all 1725
imp 1726 76
imp 1565 1727
imp 1722 1728
+ 1631 1
= 1730 1631
imp 1731 76
all 1732
imp 1733 76
+ 1631 17
+ 1735 1
+ 1631 5
= 1736 1737
imp 1738 76
all 1739
imp 1740 76
imp 90 1741
imp 1734 1742
all 1743
s 706
* 1745 291
+ 1746 1
= 1747 94
imp 1748 76
all 1749
imp 1750 76
+ 1746 17
+ 1752 1
= 1753 117
imp 1754 76
all 1755
imp 1756 76
imp 90 1757
imp 1751 1758
all 1759
all 1760
spec 126 297 554
spec 1761 297 1762
spec 1744 202 1763
spec 1729 289 1764
spec 79 297 554
mp 1717 1765 1766
mp 296 1767 554
mp 1680 1712 1768
mp 1659 1674 1769
+ 1599 1
= 1771 1600
imp 1772 76
all 1773
imp 1774 76
= 1651 1599
imp 1776 76
all 1777
imp 1778 76
= 1665 1614
imp 1780 76
all 1781
imp 1782 76
+ 1614 1
= 1784 5
imp 1785 76
all 1786
imp 1787 76
imp 1788 1669
imp 1783 1789
+ 1631 1468
+ 1791 1
= 1792 17
imp 1793 76
all 1794
imp 1795 76
= 1792 5
imp 1797 76
all 1798
imp 1799 76
imp 90 1800
imp 1796 1801
all 1802
spec 107 1672 554
spec 1803 300 1804
spec 1790 301 1805
* 292 141
+ 1807 1
= 1808 1599
imp 1809 76
all 1810
imp 1811 76
= 1651 1807
imp 1813 76
all 1814
imp 1815 76
* 676 202
= 1665 1817
imp 1818 76
all 1819
imp 1820 76
+ 1817 1
= 1822 5
imp 1823 76
all 1824
imp 1825 76
imp 1826 1669
imp 1821 1827
* 289 6
spec 1803 1829 1804
spec 1828 300 1830
= 1672 1829
= 1650 1
imp 1833 1669
spec 92 1672 554
spec 1834 1829 1835
= 1 1807
mulS 289 5
law 1838
refl 1829
law 1840
subst 1837 1829 1672 1839 1841
mp 1832 1836 1842
mp 1816 1831 1843
= 648 292
imp 1845 76
all 1846
imp 1847 76
= 677 676
imp 1849 76
all 1850
imp 1851 76
* 676 5
= 1822 1853
imp 1854 76
all 1855
imp 1856 76
imp 1537 1857
imp 1852 1858
= 1469 1468
imp 1860 76
all 1861
imp 1862 76
* 1468 17
+ 1864 1
* 1468 5
= 1865 1866
imp 1867 76
all 1868
imp 1869 76
imp 90 1870
imp 1863 1871
all 1872
+ 1745 1
= 1874 94
imp 1875 76
all 1876
imp 1877 76
* 1745 17
+ 1879 1
= 1880 130
imp 1881 76
all 1882
imp 1883 76
imp 90 1884
imp 1878 1885
all 1886
all 1887
spec 139 289 554
spec 1888 289 1889
spec 1873 6 1890
spec 1859 1 1891
spec 79 289 554
mp 1848 1892 1893
mp 159 1894 554
mp 1812 1844 1895
mp 1779 1806 1896
= 301 301
spec 1773 17 554
refl 301
law 1900
mp 1898 1899 1901
intro 1902
mp 1775 1897 1903
mp 1655 1770 1904
mp 1609 1649 1905
= 301 298
= 1600 1
imp 1908 1624
spec 92 301 554
spec 1909 298 1910
= 1 1591
refl 298
law 1913
subst 1912 298 291 554 1914
subst 1908 291 298 1915 554
mp 1907 1911 1916
mp 1605 1906 1917
mp 1597 1598 1918
intro 1919
imp 177 76
spec 287 1 554
spec 286 5 1922
mp 1921 1923 554
mp 159 1920 1924
intro 1925
dne 1926
intro 1927
intro 1928
intro 1929
gen 1930
gen 1931
gen 1932
gen 1933
gen 1934
gen 1935
mp 311 1589 1936
intro 1937
imp 433 76
spec 183 1 554
spec 182 5 1940
imp 103 76
imp 1942 391
spec 179 5 554
spec 1943 1 1944
mp 173 1945 554
mp 177 1941 1946
imp 334 103
spec 92 5 554
spec 1948 1 1949
subst 433 1 5 554 907
mp 86 1950 1951
mp 90 554 1952
intro 1953
mp 1939 1947 1954
intro 1955
gen 1956
gen 1957
mp 288 1938 1958
intro 1959
= 225 109
imp 1961 76
imp 224 1962
imp 1963 76
imp 1964 76
all 1965
imp 1966 76
imp 1967 76
all 1968
imp 1969 76
imp 194 1970
spec 237 5 554
spec 1971 1 1972
spec 836 1 837
spec 84 1 554
mp 84 1974 1975
subst 164 0 1 554 842
mp 164 554 1977
intro 1978
mp 834 1976 1979
mp 194 1973 1980
imp 944 76
imp 446 164
imp 332 76
all 1984
imp 1985 76
imp 452 1986
imp 1987 76
imp 1983 1988
imp 1989 76
imp 1990 76
all 1991
imp 1992 76
spec 1991 5 554
imp 255 1110
imp 332 1008
all 1996
imp 1120 1035
all 1998
all 1999
spec 266 94 554
spec 2000 17 2001
spec 1997 5 2002
spec 1995 1 2003
mp 229 2004 554
mp 262 1994 2005
intro 2006
mp 1993 554 2007
intro 2008
gen 2009
mp 231 554 2010
intro 2011
dne 2012
mp 1982 554 2013
intro 2014
gen 2015
mp 234 1981 2016
intro 2017
dne 2018
mp 279 554 2019
intro 2020
= 0 0
imp 164 2022
* 5 0
+ 2024 1
= 2025 17
imp 2026 76
imp 285 2027
imp 2028 76
imp 2029 76
all 2030
imp 2031 76
imp 194 2032
imp 2033 76
imp 2023 2034
imp 2035 76
spec 277 0 554
intro 842
mp 2023 554 2038
imp 194 834
spec 162 0 554
spec 2040 1 2041
mp 194 2042 554
subst 433 1 0 554 907
mp 833 2043 2044
intro 2045
dne 2046
intro 2047
mp 2033 2039 2048
intro 2049
mp 2036 2037 2050
intro 2051
mp 279 554 2052
intro 2053
mp 165 2021 2054
intro 2055
dne 2056
gen 2057
gen 2058
mp 281 1960 2059
intro 2060
spec 2040 17 2041
= 190 141
imp 2063 76
all 2064
imp 2065 76
imp 159 194
imp 2066 2067
spec 1318 166 1319
spec 2068 17 2069
spec 1322 1 1323
mp 84 2071 1975
mp 200 2070 2072
mp 224 554 554
intro 2074
intro 2075
mp 228 554 2076
intro 2077
dne 2078
mp 224 2073 2079
mp 245 2062 2080
refl 17
law 2082
subst 346 17 0 554 2083
mp 882 2081 2084
intro 2085
dne 2086
intro 2087
mp 241 554 2088
spec 256 1 554
mp 229 2090 554
intro 2091
intro 2092
mp 259 2089 2093
intro 2094
intro 2095
gen 2096
gen 2097
gen 2098
gen 2099
mp 267 2061 2100
intro 2101
spec 195 1 554
mp 194 2103 554
imp 938 76
all 2105
imp 2106 76
imp 951 76
all 2108
imp 2109 76
subst 374 5 166 554 561
= 7 141
imp 2112 76
all 2113
imp 2114 76
+ 1395 5
= 2116 109
imp 2117 76
all 2118
imp 2119 76
imp 2120 76
imp 2115 2121
imp 2122 76
imp 2123 76
all 2124
spec 219 1 554
spec 218 17 2126
= 7 289
imp 2128 76
all 2129
imp 2130 76
+ 1406 1
= 2132 291
imp 2133 76
imp 2131 2134
imp 2135 76
imp 2136 76
all 2137
imp 2138 76
imp 2139 76
all 2140
imp 2141 76
= 7 292
imp 2143 76
all 2144
imp 2145 76
+ 297 1
= 2147 649
imp 2148 76
imp 2146 2149
imp 2150 76
imp 2151 76
all 2152
imp 2153 76
imp 2154 76
all 2155
imp 2156 76
spec 2155 1 554
= 142 202
imp 2159 76
all 2160
imp 2161 76
imp 2162 2118
imp 2163 76
spec 2137 5 554
mp 2162 554 554
mp 2117 2166 554
intro 2167
mp 2164 2165 2168
intro 2169
mp 2139 2158 2170
intro 2171
mp 2157 554 2172
intro 2173
gen 2174
mp 2119 554 2175
intro 2176
dne 2177
intro 2178
mp 2120 554 554
intro 2180
intro 2181
mp 2122 554 2182
intro 2183
dne 2184
mp 2120 2179 2185
intro 2186
mp 2115 554 554
intro 2188
intro 2189
mp 2122 554 2190
intro 2191
dne 2192
mp 2115 2187 2193
intro 2194
mp 2123 2195 554
mp 2142 554 2196
intro 2197
gen 2198
mp 2125 2127 2199
intro 2200
dne 2201
subst 2110 166 5 2111 2202
mp 2107 554 2203
intro 2204
gen 2205
mp 169 2104 2206
intro 2207
dne 2208
intro 2209
gen 2210
gen 2211
mp 238 2102 2212
intro 2213
= 208 141
imp 2215 76
all 2216
imp 2217 76
imp 2218 76
imp 206 2219
imp 2220 76
imp 2221 76
all 2222
imp 2223 76
imp 218 2224
all 2225
= 2116 0
imp 2227 76
all 2228
imp 2229 76
imp 2230 76
imp 2115 2231
imp 2232 76
imp 2233 76
all 2234
imp 2235 76
ind 218
+ 51 0
= 2238 0
imp 2239 76
all 2240
imp 2241 76
imp 2242 76
imp 200 2243
imp 2244 76
spec 2234 0 554
spec 200 1 554
mp 200 554 2247
* 166 0
+ 2249 0
= 2250 0
spec 2240 0 554
* 6 0
+ 2253 0
= 2254 1
mul0 166
law 2256
add0 2249
law 2258
subst 2255 2249 0 2257 2259
mp 2251 2252 2260
intro 2261
mp 2242 2248 2262
intro 2263
mp 2245 2246 2264
intro 2265
mp 2236 2237 2266
+ 300 5
= 2268 202
imp 2269 76
all 2270
imp 2271 76
imp 2272 76
imp 2131 2273
imp 2274 76
imp 2275 76
all 2276
imp 2277 76
mp 212 554 554
intro 2279
intro 2280
mp 214 554 2281
intro 2282
dne 2283
* 292 1
+ 2285 5
= 2286 289
imp 2287 76
all 2288
imp 2289 76
imp 2290 76
imp 2146 2291
imp 2292 76
imp 2293 76
all 2294
imp 2295 76
= 6 202
imp 2297 76
s 141
+ 2299 1
= 2300 289
imp 2301 76
all 2302
imp 2303 76
+ 300 141
= 2305 202
imp 2306 76
all 2307
imp 2308 76
imp 2309 76
imp 2304 2310
imp 2311 76
spec 2294 6 554
= 142 289
imp 2314 76
all 2315
imp 2316 76
= 141 1
imp 2318 76
s 202
+ 2320 1
= 2321 5
imp 2322 76
all 2323
imp 2324 76
imp 2319 2325
imp 1537 2326
spec 183 6 554
spec 2327 202 2328
mp 2317 2329 554
mp 2298 2330 554
mp 2304 554 2331
+ 207 6
= 2333 141
spec 2307 1 554
+ 297 141
= 2336 1
s 208
+ 297 17
s 2339
= 2340 166
refl 2338
law 2342
subst 2341 208 17 554 2343
addS 207 5
law 2345
subst 2337 2338 141 2344 2346
mp 2334 2335 2347
intro 2348
mp 2309 2332 2349
intro 2350
mp 2312 2313 2351
intro 2352
mp 2296 554 2353
intro 2354
+ 300 0
= 2356 202
imp 2357 76
all 2358
imp 2359 76
imp 2360 76
imp 1309 2361
imp 2362 76
spec 2294 0 554
spec 200 94 554
mp 1309 554 2365
* 202 166
+ 2367 0
= 2368 141
spec 2358 166 554
+ 1829 0
= 2371 1
+ 207 202
= 1672 1
+ 57 1
+ 57 141
= 2375 2376
= 1 289
= 1 141
refl 6
law 2380
subst 2379 6 202 554 2381
refl 202
law 2383
subst 2378 202 6 2382 2384
+ 51 6
refl 2386
law 2387
subst 2377 6 202 2385 2388
subst 2374 2333 141 2347 2389
mulS 202 1
law 2391
add0 2367
law 2393
subst 2372 2367 2373 2392 2394
subst 2372 2373 141 2390 2395
mp 2369 2370 2396
intro 2397
mp 2360 2366 2398
intro 2399
mp 2363 2364 2400
intro 2401
mp 2296 554 2402
intro 2403
mp 2298 2355 2404
intro 2405
dne 2406
mp 2296 554 2407
intro 2408
gen 2409
mp 211 2284 2410
intro 2411
dne 2412
intro 2413
mp 206 554 554
intro 2415
intro 2416
mp 214 554 2417
intro 2418
dne 2419
mp 206 2414 2420
mp 2278 554 2421
intro 2422
gen 2423
mp 217 554 2424
intro 2425
dne 2426
intro 2427
gen 2428
mp 2226 2267 2429
gen 2430
mp 220 2214 2431
intro 2432
gen 2072
mp 201 2433 2434
intro 2435
spec 171 1 554
mp 165 2437 2046
intro 2438
gen 2439
mp 196 2436 2440
intro 2441
= 142 17
imp 2443 76
all 2444
imp 2445 76
spec 154 5 554
= 312 17
imp 2448 76
all 2449
imp 2450 76
imp 90 1537
imp 2451 2452
= 290 17
imp 2454 76
all 2455
imp 2456 76
imp 90 1313
imp 2457 2458
all 2459
spec 107 6 554
spec 2460 1 2461
spec 2453 5 2462
imp 335 1537
imp 103 2464
spec 183 5 554
spec 2465 1 2466
mp 90 2467 554
mp 160 2468 554
mp 159 2463 2469
mp 177 2470 554
mp 2446 2447 2471
intro 2472
dne 2473
intro 2474
intro 2475
gen 2476
gen 2477
mp 188 2442 2478
intro 2479
mp 165 2437 554
= 290 94
imp 2482 76
all 2483
imp 2484 76
spec 2483 1 554
+ 289 5
= 2487 1
= 1 115
refl 117
law 2490
subst 2489 117 17 554 2491
subst 346 17 117 2492 2083
= 2487 110
+ 1 94
+ 189 2495
+ 94 166
+ 109 6
= 1 2498
= 2498 1
+ 94 190
+ 189 5
+ 109 2502
= 2503 1
+ 189 95
+ 109 5
+ 189 2506
= 2507 190
= 110 1491
spec 15 94 554
spec 2509 1 2510
refl 2505
law 2512
subst 2508 95 2495 2511 2513
+ 109 190
+ 189 110
= 2515 2516
+ 291 8
+ 5 1358
= 2518 2519
all 2520
spec 34 94 554
spec 2521 189 2522
spec 2517 1 2523
subst 2504 2505 2496 2514 2524
= 2498 110
= 6 1
+ 1 189
spec 15 1 554
spec 14 189 2529
+ 5 189
= 1 2531
= 2531 1
+ 1 0
s 2534
+ 5 0
s 2536
= 2537 166
add0 1
law 2539
refl 2535
law 2541
subst 2538 2534 1 2540 2542
addS 1 0
law 2544
subst 2533 2535 166 2543 2545
refl 2528
law 2547
subst 2532 2528 166 2546 2548
subst 2527 2528 190 2530 2549
refl 2497
law 2551
subst 2526 166 190 2550 2552
subst 2500 2501 2496 2525 2553
subst 2499 2497 2496 2554 2552
+ 189 94
+ 2556 1
+ 189 109
+ 2558 5
= 2559 1
+ 2558 1
= 2561 2516
+ 2502 1
+ 189 8
= 2563 2564
all 2565
spec 23 189 554
spec 2566 94 2567
spec 2562 1 2568
subst 2560 2505 2496 2514 2569
= 2487 13
= 289 1
+ 94 189
spec 2509 189 2510
+ 109 189
= 1 2575
= 2575 1
+ 94 0
s 2578
+ 109 0
s 2580
= 2581 166
add0 94
law 2583
refl 2579
law 2585
subst 2582 2578 94 2584 2586
addS 94 0
law 2588
subst 2577 2579 202 2587 2589
refl 2573
law 2591
subst 2576 2573 202 2590 2592
subst 2572 2573 2556 2574 2593
refl 312
law 2595
subst 2571 202 2556 2594 2596
subst 2488 2557 2496 2570 2597
subst 2488 2496 2497 2555 2598
subst 2494 166 5 2111 2599
subst 2488 117 17 2493 2600
mp 2448 2486 2601
intro 2602
mp 2485 554 2603
intro 2604
gen 2605
mp 169 2481 2606
intro 2607
dne 2608
mp 2451 554 2609
intro 2610
= 94 95
= 1 2578
+ 17 0
add0 17
law 2615
refl 2614
law 2617
subst 2613 2614 17 2616 2618
subst 2612 0 1 2044 2619
subst 1188 25 5 554 2620
mp 37 554 2621
intro 2622
dne 2623
mp 2451 554 2624
intro 2625
mp 165 2611 2626
intro 2627
dne 2628
mp 2451 554 2629
intro 2630
gen 2631
mp 89 554 2632
intro 2633
dne 2634
intro 2635
intro 2636
gen 2637
gen 2638
mp 184 2480 2639
intro 2640
imp 159 76
= 8 141
imp 2643 76
all 2644
imp 2645 76
imp 2642 2646
all 2647
imp 179 2648
all 2649
imp 84 76
= 8 0
imp 2652 76
all 2653
imp 2654 76
imp 2651 2655
all 2656
ind 179
mp 84 554 1975
intro 2659
dne 2660
intro 2661
gen 2662
mp 2657 2658 2663
= 25 202
imp 2665 76
all 2666
imp 2667 76
= 8 289
imp 2669 76
all 2670
imp 2671 76
spec 148 1 554
spec 147 17 2673
= 110 5
imp 2675 76
all 2676
imp 2677 76
imp 2678 76
imp 2679 606
spec 2680 1 554
imp 2678 1341
spec 148 17 554
spec 2682 1 2683
mp 103 2684 554
subst 1313 166 5 2111 2685
mp 2451 554 2686
intro 2687
mp 1942 2681 2688
mp 391 2674 2689
subst 2672 166 5 2111 2690
mp 2668 554 2691
intro 2692
gen 2693
mp 169 2481 2694
intro 2695
dne 2696
mp 2646 554 2697
intro 2698
= 8 202
imp 2700 76
all 2701
imp 2702 76
spec 84 6 554
subst 2703 0 1 2044 2704
mp 2646 554 2705
intro 2706
mp 165 2699 2707
intro 2708
dne 2709
intro 2710
gen 2711
intro 2712
gen 2713
mp 2650 2664 2714
mp 180 2641 2715
intro 2716
= 166 0
imp 2718 76
= 6 166
imp 2720 76
all 2721
imp 2722 76
imp 2719 2723
imp 171 2724
all 2725
imp 2022 76
= 0 166
imp 2728 76
all 2729
imp 2730 76
imp 2727 2731
ind 171
mp 2022 554 842
intro 2734
dne 2735
intro 2736
mp 2732 2733 2737
= 166 166
spec 2721 1 554
refl 166
law 2741
mp 2739 2740 2742
intro 2743
intro 2744
intro 2745
gen 2746
mp 2726 2738 2747
mp 172 2717 2748
intro 2749
mp 159 2463 554
spec 92 1 554
spec 91 5 2752
subst 374 5 1 554 561
mp 433 2753 2754
mp 177 2751 2755
mp 2446 2447 2756
intro 2757
intro 2758
gen 2759
gen 2760
mp 163 2750 2761
intro 2762
nz 1
law 2764
+ 5 166
= 2766 2536
+ 1 6
= 2768 2534
= 6 0
imp 2769 2770
+ 1 141
= 2772 13
= 141 5
imp 2773 2774
all 2775
spec 46 166 554
spec 2776 0 2777
spec 2771 5 2778
+ 17 6
= 2780 1
+ 141 5
= 2782 1
= 1 2614
add0 5
law 2785
refl 2536
law 2787
subst 2784 2536 5 2786 2788
subst 2783 5 2536 2789 554
+ 189 13
= 1 2782
+ 189 17
+ 2793 5
= 2794 1
+ 189 18
= 2796 190
spec 1074 1 1075
refl 2564
law 2799
subst 2797 8 13 2798 2800
+ 2793 1
+ 189 25
= 2802 2803
spec 2566 5 2567
spec 2804 1 2805
subst 2795 2564 2791 2801 2806
= 2782 13
spec 1074 189 1075
+ 17 189
= 1 2810
= 2810 1
s 2614
= 2813 166
refl 2537
law 2815
subst 2814 2536 5 2786 2816
addS 5 0
law 2818
subst 2812 2537 6 2817 2819
refl 2531
law 2821
subst 2811 2531 6 2820 2822
subst 2318 2531 2502 2809 2823
refl 7
law 2825
subst 2808 6 2502 2824 2826
subst 2783 2563 2791 2807 2827
subst 2792 7 2791 2828 2826
+ 5 190
+ 17 2502
= 2831 1
+ 17 190
= 2833 2803
+ 94 8
+ 5 95
= 2835 2836
all 2837
spec 34 5 554
spec 2838 189 2839
spec 2834 1 2840
subst 2832 2564 2791 2801 2841
= 2780 25
refl 2766
law 2844
subst 2843 166 190 2550 2845
subst 2781 2830 2791 2842 2846
subst 2781 2791 7 2829 2847
subst 2781 7 2536 2790 2848
mp 2767 2779 2849
mp 2718 2765 2850
mp 76 554 2851
intro 2852
gen 2853
mp 152 554 2854
intro 2855
dne 2856
intro 2857
gen 2858
mp 155 2763 2859
intro 2860
spec 1377 1 554
+ 202 5
= 2863 166
= 1 117
refl 25
law 2866
subst 2865 25 5 554 2867
subst 374 5 25 2868 561
= 2863 1
+ 189 42
s 25
s 117
= 1 2873
= 2873 1
+ 42 189
+ 5 94
+ 2877 189
= 2878 1
+ 1 2793
= 2830 2564
spec 34 1 554
spec 33 189 2882
spec 2881 17 2883
+ 1 2810
+ 5 2573
= 2886 8
= 95 2495
spec 15 17 554
spec 2888 189 2889
refl 2885
law 2891
subst 2887 2810 2793 2890 2892
+ 2877 1
= 2894 2836
spec 23 1 554
spec 22 17 2896
spec 2895 189 2897
subst 2879 2885 2880 2893 2898
subst 2879 2880 2871 2884 2899
s 42
= 1 2878
+ 42 0
s 2903
+ 2877 0
s 2905
= 2906 166
add0 42
law 2908
refl 2904
law 2910
subst 2907 2903 42 2909 2911
addS 42 0
law 2913
subst 2879 2904 2901 2912 2914
refl 2876
law 2916
subst 2902 2876 2901 2915 2917
= 2873 166
spec 2888 1 2889
refl 2872
law 2921
subst 2919 25 42 2920 2922
subst 2875 2901 2876 2918 2923
subst 2875 2876 2871 2900 2924
subst 2874 2872 2871 2925 2922
+ 2556 5
= 2927 1
+ 189 117
= 2929 190
refl 2803
law 2931
subst 2930 25 42 2920 2932
= 2557 2505
spec 2566 17 2567
spec 2934 1 2935
subst 2928 2803 2871 2933 2936
= 2863 13
= 202 1
= 1 2573
= 2573 1
= 2579 166
refl 2813
law 2943
subst 2942 2614 17 2616 2944
addS 17 0
law 2946
subst 2941 2813 141 2945 2947
refl 2810
law 2949
subst 2940 2810 141 2948 2950
subst 2939 2810 2793 2890 2951
refl 142
law 2953
subst 2938 141 2793 2952 2954
subst 2870 2802 2871 2937 2955
subst 2870 2871 2872 2926 2956
subst 2864 25 5 2869 2957
mp 143 2862 2958
intro 2959
mp 1379 554 2960
intro 2961
gen 2962
mp 89 554 2963
intro 2964
dne 2965
intro 2966
gen 2967
gen 2968
mp 149 2861 2969
intro 2970
* 291 94
+ 2972 1
= 2973 128
imp 2974 76
all 2975
imp 2976 76
* 649 109
+ 2978 1
= 2979 2972
imp 2980 76
all 2981
imp 2982 76
* 5 94
+ 2984 457
+ 2972 2985
= 2986 128
spec 2981 2985 554
* 17 109
+ 2989 57
+ 2978 2990
= 2991 1065
+ 291 5
+ 649 17
= 1 2994
refl 2993
law 2996
subst 2995 2993 109 554 2997
subst 1009 109 2993 2998 1505
* 2994 5
+ 2989 3000
+ 2978 3001
* 2994 1
= 3002 3003
= 1 2506
refl 95
law 3006
subst 3005 95 17 554 3007
subst 346 17 95 3008 2083
= 3002 1
* 94 291
+ 2984 3011
+ 1566 3012
+ 57 3013
* 2993 95
* 2994 2506
= 1 3016
= 3016 1
+ 5 291
* 3019 2495
+ 17 649
+ 5 109
* 3021 3022
= 3023 1
+ 57 2984
+ 1566 3011
+ 3025 3026
* 5 17
+ 3028 2989
* 5 649
* 109 649
+ 3030 3031
+ 3029 3032
= 3033 1
+ 2984 3026
+ 57 3035
+ 2989 3032
+ 3028 3037
+ 3028 1
= 3038 3039
+ 3030 1
+ 2989 3041
+ 2989 1
+ 3030 3043
= 3042 3044
+ 3011 8
+ 3011 1
+ 5 3047
= 3046 3048
all 3049
spec 34 2984 554
spec 3050 1566 3051
spec 3045 3011 3052
refl 3036
law 3054
subst 3040 3035 3013 3053 3055
+ 3029 1
+ 3028 3043
= 3057 3058
* 17 94
+ 3060 5
+ 3061 1
+ 3060 8
= 3062 3063
all 3064
spec 23 57 554
spec 3065 2984 3066
spec 3059 3026 3067
subst 3034 3036 3014 3056 3068
* 5 2495
* 291 2495
+ 3070 3071
* 17 3022
* 649 3022
+ 3073 3074
= 3075 1
+ 3025 3071
+ 3029 3074
= 3078 3057
= 3074 1
+ 495 2972
+ 693 2978
= 3082 1
+ 1566 2972
+ 3030 2978
= 3085 3041
* 649 1
* 1 649
= 3087 3088
spec 59 291 554
spec 3089 94 3090
refl 3084
law 3092
subst 3086 2972 3011 3091 3093
+ 1 2978
= 3082 3095
spec 3089 1 3090
refl 3081
law 3098
subst 3096 495 1566 3097 3099
subst 3083 3084 3026 3094 3100
* 649 8
+ 693 3087
= 3102 3103
* 678 8
* 678 1
+ 721 3106
= 3105 3107
all 3108
spec 67 291 554
spec 3109 1 3110
spec 3104 94 3111
subst 3080 3081 3026 3101 3112
refl 3077
law 3114
subst 3079 3071 3026 3113 3115
+ 1 3074
= 3075 3117
= 3073 1
+ 52 2984
+ 62 2989
+ 1 2989
= 3121 3122
= 63 1060
spec 59 5 554
spec 3124 1 3125
refl 3120
law 3127
subst 3123 52 57 3126 3128
* 94 8
+ 130 348
= 3130 3131
all 3132
spec 67 5 554
spec 3133 1 3134
spec 65 94 3135
subst 3119 3120 3025 3129 3136
refl 3072
law 3138
subst 3118 3070 3025 3137 3139
subst 3076 3077 3027 3116 3140
* 3021 1
+ 63 3087
= 3142 3143
* 117 1
+ 348 52
= 3145 3146
all 3147
spec 73 5 554
spec 3148 291 3149
spec 3144 2495 3150
subst 3024 3072 3027 3141 3151
subst 3024 3027 3014 3069 3152
* 3019 95
* 3021 2506
= 3155 3142
refl 3154
law 3157
subst 3156 95 2495 2511 3158
* 1 2506
= 3016 3160
+ 1 649
= 1363 3162
spec 15 291 554
spec 3163 5 3164
refl 3015
law 3166
subst 3161 2993 3019 3165 3167
subst 3018 3154 3020 3159 3168
subst 3018 3020 3014 3153 3169
subst 3017 3015 3014 3170 3167
+ 1566 2984
+ 57 3172
+ 3011 3173
+ 3030 2989
+ 3028 3175
+ 3031 3176
= 3177 1
+ 3011 3172
+ 57 3179
+ 3031 3175
+ 3028 3181
= 3182 3039
= 3181 1
+ 3011 2984
+ 1566 3185
+ 3031 2989
+ 3030 3187
= 3188 3041
+ 3031 1
+ 1 3031
= 3190 3191
spec 15 3011 554
spec 3192 2984 3193
refl 3186
law 3195
subst 3189 3185 3012 3194 3196
+ 3031 3041
+ 3030 3190
= 3198 3199
* 291 678
+ 3201 8
+ 3201 1
+ 5 3203
= 3202 3204
all 3205
spec 34 3011 554
spec 3206 1566 3207
spec 3200 2984 3208
subst 3184 3186 3013 3197 3209
refl 3180
law 3211
subst 3183 3179 3013 3210 3212
+ 3031 3039
+ 3028 3190
= 3214 3215
spec 3206 57 3207
spec 3216 3172 3217
subst 3178 3180 3014 3213 3218
* 2993 1
+ 2984 3220
+ 3011 3221
+ 3031 3001
= 3223 3190
= 3001 1
+ 57 1566
+ 2984 3226
+ 3028 3030
+ 2989 3228
= 3229 1
+ 2984 1566
+ 57 3231
+ 2989 3030
+ 3028 3233
= 3234 3039
= 3043 3122
spec 15 2984 554
spec 3236 1566 3237
refl 3232
law 3239
subst 3235 3231 3172 3238 3240
+ 2989 3039
= 3242 3058
spec 3050 57 3051
spec 3243 1566 3244
subst 3230 3232 3173 3241 3245
= 3001 3043
= 3000 1
* 3019 1
* 3021 5
= 3250 1
+ 52 495
+ 62 693
= 3253 1
+ 57 495
+ 3028 693
= 3256 3039
refl 3255
law 3258
subst 3257 495 1566 3097 3259
+ 1 693
= 3253 3261
refl 3252
law 3263
subst 3262 52 57 3126 3264
subst 3254 3255 3226 3260 3265
spec 3144 1 3150
subst 3251 3252 3226 3266 3267
= 3000 57
refl 3220
law 3270
subst 3269 2993 3019 3165 3271
subst 3248 3249 3226 3268 3272
refl 3221
law 3274
subst 3247 3220 3226 3273 3275
subst 3225 3227 3173 3246 3276
refl 3222
law 3278
subst 3224 3221 3173 3277 3279
+ 1 3001
= 3002 3281
+ 2972 3221
refl 3283
law 3284
subst 3282 2972 3011 3091 3285
subst 3010 3222 3174 3280 3286
subst 3010 3174 3014 3219 3287
subst 3010 3014 3015 3171 3288
subst 3004 95 17 3009 3289
subst 2992 2993 109 2999 3290
mp 2987 2988 3291
intro 3292
mp 2983 554 3293
intro 3294
gen 3295
mp 98 554 3296
intro 3297
dne 3298
mp 2977 554 3299
intro 3300
gen 3301
mp 113 554 3302
intro 3303
dne 3304
intro 3305
intro 3306
gen 3307
gen 3308
gen 3309
gen 3310
mp 140 2971 3311
intro 3312
+ 291 94
+ 3314 1
= 3315 115
imp 3316 76
all 3317
imp 3318 76
+ 649 109
+ 3320 1
= 3321 3314
imp 3322 76
all 3323
imp 3324 76
+ 3314 8
= 3326 115
spec 3323 8 554
+ 3320 18
= 3329 2495
+ 2994 1
= 3329 3331
= 3329 1
+ 94 291
+ 5 3334
+ 1 3335
+ 2993 95
+ 2994 2506
= 1 3338
= 3338 1
+ 3019 2495
+ 3021 3022
= 3342 1
+ 1 3334
+ 5 3344
spec 2838 1 2839
spec 32 3334 3346
+ 291 2495
+ 5 3348
+ 649 3022
+ 17 3350
= 3351 25
= 3350 1
+ 1 3314
+ 5 3320
= 3355 8
spec 3163 94 3164
refl 3354
law 3358
subst 3356 3314 3334 3357 3359
+ 649 8
+ 5 1363
= 3361 3362
+ 678 8
+ 678 1
+ 5 3365
= 3364 3366
all 3367
spec 34 291 554
spec 3368 1 3369
spec 3363 94 3370
subst 3353 3354 3344 3360 3371
refl 3349
law 3373
subst 3352 3348 3344 3372 3374
+ 3021 1
+ 17 1363
= 3376 3377
+ 117 1
= 3379 2835
all 3380
spec 23 5 554
spec 3381 291 3382
spec 3378 2495 3383
subst 3343 3349 3345 3375 3384
subst 3343 3345 3336 3347 3385
+ 3019 95
+ 3021 2506
= 3388 3376
refl 3387
law 3390
subst 3389 95 2495 2511 3391
+ 1 2506
= 3338 3393
refl 3337
law 3395
subst 3394 2993 3019 3165 3396
subst 3340 3387 3341 3392 3397
subst 3340 3341 3336 3386 3398
subst 3339 3337 3336 3399 3396
+ 3334 13
+ 109 649
+ 5 17
+ 3402 3403
= 3404 1
+ 1 3019
+ 94 3406
+ 5 3021
+ 109 3408
= 3409 1
+ 94 3019
+ 1 3411
+ 109 3021
+ 5 3413
= 3414 8
+ 109 25
+ 17 110
= 3416 3417
spec 2521 5 2522
spec 3418 291 3419
refl 3412
law 3421
subst 3415 3411 3335 3420 3422
+ 109 8
+ 5 110
= 3424 3425
spec 2521 1 2522
spec 3426 3019 3427
subst 3410 3412 3336 3423 3428
+ 291 13
+ 94 3430
+ 649 3403
+ 109 3432
= 3433 110
= 3432 1
+ 1 2993
+ 5 2994
= 3437 8
refl 3436
law 3439
subst 3438 2993 3019 3165 3440
spec 3363 5 3370
subst 3435 3436 3406 3441 3442
refl 3431
law 3444
subst 3434 3430 3406 3443 3445
+ 3402 1
+ 109 1363
= 3447 3448
+ 2993 1
= 3450 2518
all 3451
spec 23 94 554
spec 3452 291 3453
spec 3449 13 3454
subst 3405 3431 3407 3446 3455
subst 3405 3407 3336 3429 3456
+ 3334 8
+ 3402 18
= 3459 3447
refl 3458
law 3461
subst 3460 8 13 2798 3462
+ 1 18
= 3329 3464
refl 3326
law 3466
subst 3465 3314 3334 3357 3467
subst 3333 3458 3401 3463 3468
subst 3333 3401 3336 3457 3469
subst 3333 3336 3337 3400 3470
subst 3332 95 17 3009 3471
subst 3330 2993 109 2999 3472
mp 3327 3328 3473
intro 3474
mp 3325 554 3475
intro 3476
gen 3477
mp 98 554 3478
intro 3479
dne 3480
mp 3319 554 3481
intro 3482
gen 3483
mp 113 554 3484
intro 3485
dne 3486
intro 3487
intro 3488
gen 3489
gen 3490
gen 3491
gen 3492
mp 127 3313 3493
intro 3494
= 110 17
imp 3496 76
all 3497
imp 3498 76
= 3424 17
spec 1360 8 554
+ 291 18
= 3502 1
= 3502 13
+ 291 17
= 1 3505
refl 2506
law 3507
subst 3506 2506 94 554 3508
refl 94
law 3510
subst 537 94 2506 3509 3511
+ 1 3022
+ 2506 1
+ 3505 5
= 1 3515
= 3515 1
+ 3022 1
+ 17 291
+ 3519 5
= 3520 1
+ 5 1491
spec 32 109 3346
+ 17 2993
= 3524 25
= 1358 1494
spec 15 109 554
spec 3526 1 3527
refl 3425
law 3529
subst 3525 110 1491 3528 3530
+ 3519 1
+ 17 1358
= 3532 3533
spec 3381 109 3382
spec 3534 1 3535
subst 3521 3425 3522 3531 3536
subst 3521 3522 3513 3523 3537
= 3515 13
spec 3526 5 3527
refl 3514
law 3541
subst 3539 2506 3022 3540 3542
subst 3517 3518 3513 3538 3543
subst 3516 3514 3513 3544 3542
+ 109 13
+ 291 3403
= 3547 1
+ 5 3505
= 3549 8
refl 3393
law 3551
subst 3550 2506 3022 3540 3552
all 3363
spec 34 109 554
spec 3554 1 3555
spec 2520 5 3556
subst 3548 3393 3513 3553 3557
= 3502 1358
refl 3424
law 3560
subst 3559 8 13 2798 3561
subst 3503 3546 3513 3558 3562
subst 3503 3513 3514 3545 3563
subst 3504 2506 94 3512 3564
subst 3503 95 17 3009 3565
mp 3500 3501 3566
intro 3567
mp 1362 554 3568
intro 3569
gen 3570
mp 98 554 3571
intro 3572
dne 3573
mp 3499 554 3574
intro 3575
gen 3576
mp 98 554 3577
intro 3578
dne 3579
intro 3580
intro 3581
gen 3582
gen 3583
gen 3584
mp 108 3495 3585
intro 3586
= 2536 1
spec 88 0 554
= 2614 1
subst 3590 5 1 554 2786
mp 3588 3589 3591
intro 3592
intro 3593
gen 3594
gen 3595
mp 93 3587 3596
intro 3597
spec 82 1 554
mp 3 3599 1143
intro 3600
gen 3601
mp 85 3598 3602
intro 3603
= 2534 1
spec 77 0 554
mp 3605 3606 2540
intro 3607
gen 3608
mp 80 3604 3609
intro 3610
+ 94 17
* 3612 5
= 3613 1
* 1 18
* 5 3612
= 3616 1
+ 1060 57
+ 2984 3028
= 3619 1
+ 63 57
+ 130 3028
= 3622 931
spec 59 1 554
spec 58 5 3624
refl 3621
law 3626
subst 3623 57 52 3625 3627
+ 1 3028
= 3619 3629
spec 58 17 3624
refl 3618
law 3632
subst 3630 1060 63 3631 3633
subst 3620 3621 70 3628 3634
* 5 95
+ 2984 52
= 3636 3637
spec 67 1 554
spec 66 17 3639
spec 3638 5 3640
subst 3617 3618 70 3635 3641
* 3612 1
* 1 3612
= 3643 3644
spec 59 18 554
spec 3645 1 3646
subst 3614 3615 70 3642 3647
gen 3648
gen 3649
gen 3650
mp 74 3611 3651
intro 3652
* 17 2766
* 17 166
+ 62 3655
= 3654 3656
imp 65 3657
all 3658
* 5 2534
+ 52 2024
= 3660 3661
ind 65
* 17 2536
= 3664 1
= 62 1
+ 52 0
+ 62 0
= 3668 225
= 1 565
mul0 5
law 3671
refl 2024
law 3673
subst 3670 2024 0 3672 3674
refl 3667
law 3676
subst 3669 0 2024 3675 3677
= 1 3668
add0 52
law 3680
subst 3679 3667 52 3681 3677
subst 3666 3667 3661 3678 3682
= 3664 63
refl 3660
law 3685
subst 3684 2534 1 2540 3686
subst 3665 52 3661 3683 3687
mp 3662 3663 3688
* 94 2780
= 3690 1
* 17 9
s 18
* 94 3693
= 3694 1
+ 61 17
* 94 18
+ 3697 94
= 3698 1
+ 64 17
+ 250 130
+ 3701 94
= 3702 1
+ 63 17
+ 62 3704
+ 130 94
+ 250 3706
= 3707 251
* 94 6
= 1 3709
mulS 17 1
law 3711
refl 3655
law 3713
subst 3710 3655 3704 3712 3714
refl 3705
law 3716
subst 3708 3704 3655 3715 3717
+ 3701 1
+ 250 931
= 3719 3720
+ 1191 1
+ 317 8
= 3722 3723
all 3724
spec 23 62 554
spec 3725 63 3726
spec 3721 17 3727
subst 3703 3705 3656 3718 3728
= 3698 2495
refl 3696
law 3731
subst 3730 61 64 554 3732
subst 3699 3700 3656 3729 3733
mulS 17 8
law 3735
subst 3695 3696 3656 3734 3736
= 3690 348
addS 5 1
law 3739
refl 3654
law 3741
subst 3738 2766 9 3740 3742
subst 3691 3692 3656 3737 3743
intro 3744
gen 3745
mp 3659 3689 3746
gen 3747
gen 3748
mp 68 3653 3749
intro 3750
* 5 166
* 166 5
= 3752 3753
imp 58 3754
all 3755
* 1 0
= 3757 48
ind 58
= 2024 1
= 1 1146
spec 49 1 554
refl 48
law 3763
subst 3761 48 0 3762 3764
mul0 1
law 3766
subst 3760 0 48 3765 3767
mp 3758 3759 3768
* 17 6
= 3770 1
+ 52 5
+ 62 17
= 3773 1
+ 57 5
* 6 17
= 1 3776
spec 55 1 554
spec 54 5 3778
refl 3753
law 3780
subst 3777 3753 3775 3779 3781
= 3773 42
refl 3772
law 3784
subst 3783 52 57 554 3785
subst 3774 3775 3753 3782 3786
mulS 5 1
law 3788
subst 3771 3772 3753 3787 3789
intro 3790
gen 3791
mp 3756 3769 3792
gen 3793
mp 60 3751 3794
intro 3795
* 6 166
+ 3752 166
= 3797 3798
imp 54 3799
all 3800
+ 3757 0
= 2249 3802
ind 54
= 2253 1
+ 2024 0
= 1 3806
add0 3757
law 3808
refl 3802
law 3810
subst 3807 3802 3757 3809 3811
= 1 2024
refl 3757
law 3814
subst 3813 3757 0 3767 3815
subst 833 3757 3802 3812 3816
subst 3805 0 3802 3817 2257
mp 3803 3804 3818
* 141 6
= 3820 1
+ 1392 141
= 3822 1
+ 53 6
+ 62 5
+ 3825 141
= 3826 1
+ 53 5
s 3828
+ 3825 17
s 3830
= 3831 1
+ 3772 1
s 3833
+ 3773 5
s 3835
= 3836 1
+ 3772 166
+ 3773 6
= 3839 2768
= 1 3770
refl 3752
law 3842
subst 3841 3752 3772 3789 3843
refl 3838
law 3845
subst 3840 3772 3752 3844 3846
= 1 3839
addS 3772 1
law 3849
subst 3848 3838 3834 3850 3846
subst 3837 3838 3798 3847 3851
= 3831 166
+ 3825 1
+ 225 5
= 3854 3855
+ 1141 1
+ 251 5
= 3857 3858
all 3859
spec 29 52 554
spec 3860 1 3861
spec 3856 5 3862
refl 3829
law 3864
subst 3853 3828 3833 3863 3865
subst 3832 3834 3798 3852 3866
addS 53 5
law 3868
subst 3827 3829 3798 3867 3869
= 3822 2772
subst 3871 51 53 554 2388
subst 3823 3824 3798 3870 3872
mulS 6 1
law 3874
subst 3821 2386 3798 3873 3875
intro 3876
gen 3877
mp 3801 3819 3878
gen 3879
mp 56 3796 3880
intro 3881
* 0 166
= 3883 0
imp 49 3884
all 3885
* 0 0
= 3887 0
ind 49
mul0 0
law 3890
mp 3888 3889 3891
* 0 6
= 3893 1
+ 48 0
+ 1146 0
= 3896 1
add0 48
law 3898
subst 3897 48 0 554 3899
mulS 0 1
law 3901
subst 3894 3895 0 3900 3902
intro 3903
gen 3904
mp 3886 3892 3905
mp 50 3882 3906
intro 3907
= 95 25
imp 3909 634
= 110 8
imp 3911 727
all 3912
spec 40 17 554
spec 3913 5 3914
spec 3910 1 3915
= 117 1
= 2877 1
spec 14 5 2529
subst 3918 13 8 3919 554
subst 3917 42 8 3920 2920
mp 36 3916 3921
intro 3922
gen 3923
gen 3924
gen 3925
mp 47 3908 3926
intro 3927
+ 17 166
= 3929 2766
imp 3930 37
imp 38 3931
all 3932
= 2536 2534
imp 3934 86
ind 38
subst 3590 2534 1 2540 554
subst 334 2536 1 3937 2789
intro 3938
mp 3935 3936 3939
= 2872 9
inj 25 8
law 3942
+ 94 6
= 3944 1
subst 3945 2766 9 3740 554
= 1 3944
addS 17 1
law 3948
refl 3929
law 3950
subst 3947 3929 2872 3949 3951
subst 2875 3929 9 3946 3952
mp 3941 3943 3953
mp 36 554 3954
intro 3955
intro 3956
gen 3957
mp 3933 3940 3958
gen 3959
gen 3960
mp 41 3928 3961
intro 3962
+ 94 18
= 3964 1
+ 3612 5
= 3966 1
+ 3403 1
+ 17 94
+ 3969 1
+ 17 95
= 3970 3971
spec 3381 17 3382
spec 3972 1 3973
= 3966 13
spec 2888 5 2889
refl 19
law 3977
subst 3975 18 3403 3976 3978
subst 3967 3968 31 3974 3979
= 1 3966
+ 3612 1
+ 94 25
= 3982 3983
= 3514 3424
all 3985
spec 23 17 554
spec 3986 5 3987
spec 3984 1 3988
subst 3981 19 20 3989 3978
subst 3965 19 31 3980 3990
gen 3991
gen 3992
gen 3993
mp 35 3963 3994
intro 3995
+ 17 13
+ 117 17
= 1 3998
spec 3986 1 3987
spec 3380 5 4000
refl 26
law 4002
subst 3999 26 3997 4001 4003
= 3964 95
refl 20
law 4006
subst 4005 8 13 2798 4007
subst 3965 3997 26 4004 4008
subst 3967 20 26 4009 3989
gen 4010
gen 4011
gen 4012
mp 30 3996 4013
intro 4014
+ 18 166
+ 17 2766
= 4016 4017
imp 21 4018
all 4019
+ 8 0
+ 5 2534
= 4021 4022
ind 21
+ 18 0
= 4025 1
= 18 25
= 1 2536
refl 2534
law 4029
subst 4028 2534 1 2540 4030
refl 8
law 4032
subst 4027 1 2534 4031 4033
add0 8
law 4035
subst 4026 8 4022 4034 4036
mp 4023 4024 4037
+ 3612 6
= 4039 1
s 19
s 3966
= 4042 1
s 20
s 3964
= 4045 1
+ 17 9
+ 94 3693
= 4048 95
= 1 2780
subst 4050 2766 9 3740 2845
refl 4047
law 4052
subst 4049 9 2766 4051 4053
= 1 4048
addS 17 8
law 4056
subst 4055 4047 4044 4057 4053
subst 4046 4047 4017 4054 4058
= 4042 166
refl 4041
law 4061
subst 4060 19 20 554 4062
subst 4043 4044 4017 4059 4063
addS 18 1
law 4065
subst 4040 4041 4017 4064 4066
intro 4067
gen 4068
mp 4020 4038 4069
gen 4070
gen 4071
mp 24 4015 4072
intro 4073
+ 166 5
= 2766 4075
imp 14 4076
all 4077
= 2534 2
ind 14
= 1 572
refl 2
law 4082
subst 4081 2 1 1143 4083
subst 3588 1 2 4084 2540
mp 4079 4080 4085
= 3693 1
s 13
+ 6 17
= 1 4089
spec 11 1 554
spec 10 5 4091
refl 4075
law 4093
subst 4090 4075 4088 4092 4094
= 3693 166
refl 9
law 4097
subst 4096 8 13 554 4098
subst 4087 4088 4075 4095 4099
subst 2781 9 4075 4100 3740
intro 4101
gen 4102
mp 4078 4086 4103
gen 4104
mp 16 4074 4105
intro 4106
+ 6 166
s 2766
= 4108 4109
imp 10 4110
all 4111
+ 166 0
= 4113 2535
ind 10
+ 6 0
= 4116 1
subst 2720 1 2534 4031 2742
add0 166
law 4119
subst 4117 166 2535 4118 4120
mp 4114 4115 4121
+ 141 6
= 4123 1
s 7
s 2782
= 4126 1
s 9
s 3693
= 4129 166
refl 4128
law 4131
subst 4130 9 2766 4051 4132
= 4126 166
refl 4125
law 4135
subst 4134 7 9 554 4136
subst 4127 4128 4109 4133 4137
addS 6 1
law 4139
subst 4124 4125 4109 4138 4140
intro 4141
gen 4142
mp 4112 4122 4143
gen 4144
mp 12 4107 4145
intro 4146
+ 0 166
= 4148 166
imp 3 4149
all 4150
+ 0 0
= 4152 0
ind 3
add0 0
law 4155
mp 4153 4154 4156
+ 0 6
= 4158 1
s 2
s 572
= 4161 166
refl 4160
law 4163
subst 4162 2 1 554 4164
addS 0 1
law 4166
subst 4159 4160 166 4165 4167
intro 4168
gen 4169
mp 4151 4157 4170
mp 4 4147 4171"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = n1))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)))))) :=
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
