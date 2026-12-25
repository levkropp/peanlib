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
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
s 10
= 2 18
imp 17 19
imp 20 6
imp 12 21
imp 22 6
+ 18 2
= 24 4
imp 25 6
all 26
imp 27 6
imp 28 9
imp 9 28
imp 30 6
imp 29 31
imp 32 6
imp 23 33
all 34
all 35
all 36"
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
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
imp 166 83
imp 178 158
all 179
all 180
= 96 8
= 20 0
+ 96 20
= 184 11
imp 183 185
imp 182 186
all 187
all 188
all 189
all 190
+ 54 0
= 147 192
all 193
* 1 20
+ 195 0
= 8 196
imp 88 197
all 198
all 199
all 200
v n6
v n5
+ 202 203
= 204 20
+ 111 96
= 206 8
* 202 0
+ 208 111
* 203 0
+ 210 96
+ 209 211
+ 70 8
= 212 213
imp 207 214
imp 205 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
= 131 96
imp 224 83
all 225
imp 226 83
= 10 96
imp 228 83
all 229
imp 230 83
imp 227 231
imp 231 227
hyp
= 0 8
imp 227 235
= 0 9
imp 101 237
imp 227 83
imp 101 83
= 112 8
imp 241 83
all 242
imp 243 83
imp 244 83
= 10 111
imp 246 83
all 247
imp 248 83
imp 245 249
spec 176 20 234
spec 250 8 251
+ 184 8
s 253
+ 254 0
= 255 253
imp 256 83
all 257
imp 258 83
spec 143 22 234
+ 9 96
+ 261 130
+ 262 0
= 263 253
imp 264 83
all 265
imp 266 83
= 255 262
imp 268 83
all 269
imp 270 83
+ 206 20
s 272
+ 273 0
+ 130 111
s 96
+ 275 276
= 274 277
imp 278 83
all 279
imp 280 83
+ 277 0
= 282 8
imp 283 83
all 284
imp 285 83
= 274 8
imp 287 83
all 288
imp 289 83
imp 286 290
imp 281 291
+ 203 111
+ 293 96
s 294
+ 295 0
= 296 20
imp 297 83
all 298
imp 299 83
= 296 8
imp 301 83
all 302
imp 303 83
imp 92 304
imp 300 305
all 306
+ 147 20
+ 308 9
s 22
spec 109 310 234
spec 307 309 311
spec 292 22 312
+ 310 54
= 314 309
spec 269 54 234
+ 254 54
= 317 0
* 54 8
* 54 20
s 54
+ 320 321
+ 319 322
+ 55 323
= 0 262
= 262 0
* 1 8
+ 320 54
+ 327 328
+ 55 329
+ 195 54
+ 319 331
+ 51 332
+ 330 333
+ 329 332
= 335 323
+ 54 1
= 337 54
* 54 96
+ 339 54
+ 195 340
* 1 96
+ 342 54
+ 320 343
+ 341 344
+ 339 321
+ 320 346
= 345 347
+ 55 341
+ 51 344
+ 349 350
+ 55 347
= 351 352
imp 348 353
imp 338 354
* 54 111
+ 356 54
+ 342 357
* 1 111
+ 359 54
+ 339 360
+ 358 361
= 362 8
+ 55 358
+ 51 361
+ 364 365
+ 55 8
= 366 367
imp 363 368
imp 338 369
all 370
= 337 20
* 54 203
+ 373 54
+ 359 374
* 1 203
+ 376 54
+ 356 377
+ 375 378
= 379 8
+ 55 375
+ 51 378
+ 381 382
= 383 213
imp 380 384
imp 372 385
all 386
all 387
* 54 202
+ 389 54
+ 376 390
+ 391 96
= 392 8
+ 55 391
+ 51 96
+ 394 395
= 396 213
imp 393 397
imp 372 398
all 399
all 400
all 401
+ 55 111
+ 403 395
= 404 213
imp 207 405
imp 372 406
all 407
all 408
all 409
all 410
+ 54 203
= 412 20
+ 403 211
= 414 213
imp 207 415
imp 413 416
all 417
all 418
all 419
all 420
all 421
spec 222 54 234
spec 422 1 423
spec 411 329 424
spec 402 332 425
spec 388 54 426
spec 371 323 427
spec 355 0 428
spec 3 54 234
mp 338 429 430
+ 328 331
= 432 322
+ 1 54
= 434 54
+ 340 343
= 436 346
+ 51 340
+ 55 343
+ 438 439
+ 55 346
= 440 441
imp 437 442
imp 435 443
+ 357 360
= 445 8
+ 51 357
+ 55 360
+ 447 448
= 449 367
imp 446 450
imp 435 451
all 452
= 434 20
+ 374 377
= 455 8
+ 51 374
+ 55 377
+ 457 458
= 459 213
imp 456 460
imp 454 461
all 462
all 463
+ 390 96
= 465 8
+ 51 390
+ 55 96
+ 467 468
= 469 213
imp 466 470
imp 454 471
all 472
all 473
all 474
+ 51 111
+ 476 468
= 477 213
imp 207 478
imp 454 479
all 480
all 481
all 482
all 483
+ 1 203
= 485 20
+ 476 211
= 487 213
imp 207 488
imp 486 489
all 490
all 491
all 492
all 493
all 494
spec 222 1 234
spec 495 54 496
spec 484 328 497
spec 475 331 498
spec 464 54 499
spec 453 322 500
spec 444 8 501
spec 6 54 234
mp 435 502 503
+ 54 54
= 505 321
+ 55 54
+ 51 54
+ 507 508
+ 55 321
= 509 510
imp 506 511
imp 338 512
= 505 8
= 509 367
imp 514 515
imp 338 516
all 517
= 509 213
imp 514 519
imp 372 520
all 521
all 522
+ 54 96
= 524 8
+ 507 395
= 526 213
imp 525 527
imp 372 528
all 529
all 530
all 531
spec 411 54 424
spec 532 54 533
spec 523 54 534
spec 518 321 535
spec 513 20 536
mp 338 537 430
= 505 0
s 337
= 540 147
refl 540
law 542
subst 541 337 54 430 543
addS 54 1
law 545
subst 539 540 321 544 546
mp 506 538 547
mp 433 504 548
mp 336 431 549
= 9 333
= 308 330
+ 319 341
= 261 553
= 130 0
+ 553 0
= 262 556
imp 555 557
imp 554 558
= 275 8
= 276 0
= 277 11
imp 561 562
imp 560 563
all 564
+ 276 203
= 566 8
+ 566 20
= 568 11
imp 183 569
imp 567 570
all 571
all 572
spec 190 308 234
spec 573 9 574
spec 565 330 575
spec 559 333 576
= 261 0
+ 327 331
+ 55 579
+ 320 1
+ 327 581
+ 51 582
+ 580 583
+ 579 582
= 585 329
+ 195 343
+ 339 1
+ 195 588
+ 587 589
= 590 341
+ 55 587
+ 51 589
+ 592 593
= 594 349
imp 591 595
imp 338 596
+ 342 360
+ 356 1
+ 342 599
+ 598 600
= 601 8
+ 55 598
+ 51 600
+ 603 604
= 605 367
imp 602 606
imp 338 607
all 608
+ 359 377
+ 373 1
+ 359 611
+ 610 612
= 613 8
+ 55 610
+ 51 612
+ 615 616
= 617 213
imp 614 618
imp 372 619
all 620
all 621
* 1 202
+ 623 54
+ 376 624
+ 625 96
= 626 8
+ 55 625
+ 628 395
= 629 213
imp 627 630
imp 372 631
all 632
all 633
all 634
spec 411 579 424
spec 635 582 636
spec 622 54 637
spec 609 329 638
spec 597 0 639
mp 338 640 430
+ 331 581
= 642 328
+ 1 1
= 644 1
+ 343 588
= 646 340
+ 51 343
+ 51 588
+ 648 649
= 650 438
imp 647 651
imp 645 652
+ 360 599
= 654 8
+ 51 360
+ 51 599
+ 656 657
+ 51 8
= 658 659
imp 655 660
imp 645 661
all 662
= 644 20
+ 377 611
= 665 8
+ 51 377
+ 51 611
+ 667 668
= 669 213
imp 666 670
imp 664 671
all 672
all 673
+ 624 96
= 675 8
+ 51 624
+ 677 395
= 678 213
imp 676 679
imp 664 680
all 681
all 682
all 683
+ 476 395
= 685 213
imp 207 686
imp 664 687
all 688
all 689
all 690
all 691
spec 495 1 496
spec 692 331 693
spec 684 581 694
spec 674 1 695
spec 663 328 696
spec 653 8 697
spec 3 1 234
mp 645 698 699
+ 55 1
+ 508 701
= 702 507
imp 338 703
imp 435 704
= 337 8
= 702 367
imp 706 707
imp 435 708
all 709
= 702 213
imp 706 711
imp 454 712
all 713
all 714
+ 508 468
= 716 213
imp 525 717
imp 454 718
all 719
all 720
all 721
spec 484 54 497
spec 722 1 723
spec 715 54 724
spec 710 54 725
spec 705 20 726
mp 435 727 503
mp 338 728 430
mp 643 700 729
mp 586 641 730
= 20 583
= 147 580
+ 319 587
= 9 734
= 96 0
+ 734 0
= 261 737
imp 736 738
imp 735 739
= 130 8
= 111 0
= 275 11
imp 742 743
imp 741 744
all 745
= 276 8
+ 276 20
= 748 11
imp 183 749
imp 747 750
all 751
all 752
spec 190 147 234
spec 753 20 754
spec 746 580 755
spec 740 583 756
= 9 0
+ 54 8
= 759 0
+ 51 579
+ 195 1
+ 327 762
+ 55 763
+ 761 764
+ 579 763
= 766 579
+ 342 1
+ 195 768
+ 587 769
= 770 587
+ 51 587
+ 55 769
+ 772 773
= 774 592
imp 771 775
imp 435 776
+ 359 1
+ 342 778
+ 598 779
= 780 8
+ 51 598
+ 55 779
+ 782 783
= 784 367
imp 781 785
imp 435 786
all 787
+ 376 1
+ 359 789
+ 610 790
= 791 8
+ 51 610
+ 55 790
+ 793 794
= 795 213
imp 792 796
imp 454 797
all 798
all 799
+ 51 625
+ 801 468
= 802 213
imp 627 803
imp 454 804
all 805
all 806
all 807
spec 484 579 497
spec 808 763 809
spec 800 54 810
spec 788 579 811
spec 777 0 812
mp 435 813 503
+ 331 762
= 815 331
+ 343 768
= 817 343
+ 51 768
+ 648 819
= 820 648
imp 818 821
imp 645 822
+ 360 778
= 824 8
+ 51 778
+ 656 826
= 827 659
imp 825 828
imp 645 829
all 830
+ 377 789
= 832 8
+ 51 789
+ 667 834
= 835 213
imp 833 836
imp 664 837
all 838
all 839
spec 684 762 694
spec 840 1 841
spec 831 331 842
spec 823 8 843
mp 645 844 699
+ 51 1
+ 508 846
= 847 508
imp 338 848
imp 645 849
= 847 659
imp 706 851
imp 645 852
all 853
= 847 213
imp 706 855
imp 664 856
all 857
all 858
+ 508 395
= 860 213
imp 525 861
imp 664 862
all 863
all 864
all 865
spec 692 54 693
spec 866 1 867
spec 859 1 868
spec 854 54 869
spec 850 20 870
mp 645 871 699
mp 338 872 430
mp 816 845 873
mp 767 814 874
= 0 764
= 54 761
+ 327 587
= 54 878
+ 878 0
= 759 880
imp 88 881
imp 879 882
= 54 8
+ 54 20
= 885 11
imp 183 886
imp 884 887
all 888
all 889
spec 190 54 234
spec 890 0 891
spec 889 761 892
spec 883 764 893
= 54 579
= 54 0
+ 327 0
= 54 897
imp 896 898
spec 200 0 234
spec 199 54 900
spec 899 579 901
= 54 331
= 54 196
imp 896 904
+ 342 0
= 8 906
imp 88 907
all 908
spec 200 8 234
spec 909 54 910
spec 905 331 911
= 54 54
= 54 906
imp 896 914
+ 359 0
= 8 916
imp 88 917
all 918
spec 200 20 234
spec 919 54 920
spec 915 54 921
refl 54
law 923
mp 913 922 924
mp 903 912 925
mp 895 902 926
mp 877 894 927
+ 319 769
= 0 929
= 929 0
add0 0
law 932
+ 0 763
+ 8 769
= 935 11
= 769 0
add0 1
law 938
+ 1 762
+ 1 768
= 941 5
= 768 0
= 768 2
spec 52 20 234
refl 762
law 946
subst 944 195 1 945 947
subst 943 644 1 939 948
refl 940
law 950
subst 942 762 1 949 951
+ 0 768
= 769 953
spec 52 8 234
refl 763
law 956
subst 954 327 1 955 957
subst 937 940 644 952 958
subst 937 644 1 939 959
refl 934
law 961
subst 936 763 1 960 962
+ 0 769
= 929 964
spec 56 0 234
refl 764
law 967
subst 965 55 0 966 968
subst 931 934 2 963 969
subst 931 2 0 933 970
subst 930 764 0 971 968
mp 876 928 972
subst 760 765 580 875 973
spec 193 0 234
subst 758 192 580 974 975
mp 733 757 976
+ 327 589
= 0 978
= 978 0
+ 1 20
spec 6 20 234
+ 1 582
+ 1 589
= 984 5
= 589 0
+ 1 581
+ 1 588
= 988 5
= 588 0
+ 20 1
add0 20
law 992
= 588 2
spec 56 20 234
refl 581
law 996
subst 994 320 20 995 997
subst 990 991 20 993 998
refl 987
law 1000
subst 989 581 20 999 1001
+ 0 588
= 589 1003
refl 582
law 1005
subst 1004 327 1 955 1006
subst 986 987 981 1002 1007
subst 986 981 20 982 1008
refl 983
law 1010
subst 985 582 20 1009 1011
+ 0 589
= 978 1013
spec 52 0 234
refl 583
law 1016
subst 1014 51 1 1015 1017
subst 980 983 981 1012 1018
subst 980 981 20 982 1019
subst 979 583 20 1020 1017
mp 732 977 1021
subst 578 584 330 731 1022
mp 552 577 1023
= 885 0
+ 319 762
+ 51 1026
+ 761 1027
+ 579 1026
= 1029 332
+ 320 768
+ 587 1031
= 1032 344
+ 51 1031
+ 772 1034
= 1035 350
imp 1033 1036
imp 645 1037
+ 339 778
+ 598 1039
= 1040 8
+ 51 1039
+ 782 1042
= 1043 659
imp 1041 1044
imp 645 1045
all 1046
+ 356 789
+ 610 1048
= 1049 8
+ 51 1048
+ 793 1051
= 1052 213
imp 1050 1053
imp 664 1054
all 1055
all 1056
+ 801 395
= 1058 213
imp 627 1059
imp 664 1060
all 1061
all 1062
all 1063
spec 692 579 693
spec 1064 1026 1065
spec 1057 1 1066
spec 1047 332 1067
spec 1038 0 1068
mp 645 1069 699
+ 55 768
+ 648 1071
= 1072 439
imp 818 1073
imp 435 1074
+ 55 778
+ 656 1076
= 1077 367
imp 825 1078
imp 435 1079
all 1080
+ 55 789
+ 667 1082
= 1083 213
imp 833 1084
imp 454 1085
all 1086
all 1087
+ 677 468
= 1089 213
imp 676 1090
imp 454 1091
all 1092
all 1093
all 1094
spec 484 331 497
spec 1095 762 1096
spec 1088 54 1097
spec 1081 331 1098
spec 1075 8 1099
mp 435 1100 503
mp 816 1101 873
mp 1030 1070 1102
= 8 1027
= 885 880
imp 183 1105
imp 879 1106
= 524 11
imp 736 1108
imp 884 1109
all 1110
spec 890 8 891
spec 1111 761 1112
spec 1107 1027 1113
mp 877 1114 927
+ 327 1031
= 0 1116
= 1116 0
+ 1 8
spec 6 8 234
+ 1 1026
+ 1 1031
= 1122 5
= 1031 0
+ 8 1
add0 8
law 1126
+ 8 762
+ 20 768
= 1129 28
refl 1128
law 1131
subst 1130 762 1 949 1132
= 1031 953
spec 56 8 234
refl 1026
law 1136
subst 1134 319 8 1135 1137
subst 1124 1128 1125 1133 1138
subst 1124 1125 8 1127 1139
refl 1121
law 1141
subst 1123 1026 8 1140 1142
+ 0 1031
= 1116 1144
refl 1027
law 1146
subst 1145 51 1 1015 1147
subst 1118 1121 1119 1143 1148
subst 1118 1119 8 1120 1149
subst 1117 1027 8 1150 1147
mp 1104 1115 1151
subst 1025 1028 333 1103 1152
spec 193 8 234
subst 555 759 333 1153 1154
mp 551 1024 1155
subst 326 334 324 550 1156
refl 309
law 1158
subst 325 309 324 1157 1159
+ 319 328
+ 55 1161
+ 1162 761
+ 1161 579
= 1164 323
+ 320 340
+ 1166 587
= 1167 347
+ 55 1166
+ 1169 772
= 1170 352
imp 1168 1171
imp 338 1172
+ 339 357
+ 1174 598
= 1175 8
+ 55 1174
+ 1177 782
= 1178 367
imp 1176 1179
imp 338 1180
all 1181
+ 356 374
+ 1183 610
= 1184 8
+ 55 1183
+ 1186 793
= 1187 213
imp 1185 1188
imp 372 1189
all 1190
all 1191
+ 373 390
+ 1193 96
= 1194 8
+ 55 1193
+ 1196 395
= 1197 213
imp 1195 1198
imp 372 1199
all 1200
all 1201
all 1202
spec 411 1161 424
spec 1203 579 1204
spec 1192 54 1205
spec 1182 323 1206
spec 1173 0 1207
mp 338 1208 430
+ 55 340
+ 1210 648
= 1211 441
imp 437 1212
imp 338 1213
+ 55 357
+ 1215 656
= 1216 367
imp 446 1217
imp 338 1218
all 1219
+ 55 374
+ 1221 667
= 1222 213
imp 456 1223
imp 372 1224
all 1225
all 1226
+ 55 390
+ 1228 395
= 1229 213
imp 466 1230
imp 372 1231
all 1232
all 1233
all 1234
spec 411 328 424
spec 1235 331 1236
spec 1227 54 1237
spec 1220 322 1238
spec 1214 8 1239
mp 338 1240 430
mp 433 1241 548
mp 1165 1209 1242
= 310 1162
+ 319 1166
= 254 1245
+ 1245 0
= 317 1247
imp 896 1248
imp 1246 1249
= 273 8
+ 273 54
= 1252 11
imp 896 1253
imp 1251 1254
all 1255
= 295 8
+ 295 20
= 1258 11
imp 183 1259
imp 1257 1260
all 1261
all 1262
spec 190 310 234
spec 1263 54 1264
spec 1256 1162 1265
spec 1250 761 1266
= 254 0
+ 54 22
+ 54 253
= 1270 0
+ 319 581
+ 55 1272
+ 761 1273
+ 579 1272
= 1275 1161
+ 320 588
+ 587 1277
= 1278 1166
+ 55 1277
+ 772 1280
= 1281 1169
imp 1279 1282
imp 435 1283
+ 339 599
+ 598 1285
= 1286 8
+ 55 1285
+ 782 1288
= 1289 367
imp 1287 1290
imp 435 1291
all 1292
+ 356 611
+ 610 1294
= 1295 8
+ 55 1294
+ 793 1297
= 1298 213
imp 1296 1299
imp 454 1300
all 1301
all 1302
spec 808 1272 809
spec 1303 54 1304
spec 1293 1161 1305
spec 1284 0 1306
mp 435 1307 503
+ 55 588
+ 648 1309
= 1310 1210
imp 647 1311
imp 435 1312
+ 55 599
+ 656 1314
= 1315 367
imp 655 1316
imp 435 1317
all 1318
+ 55 611
+ 667 1320
= 1321 213
imp 666 1322
imp 454 1323
all 1324
all 1325
spec 1095 581 1096
spec 1326 54 1327
spec 1319 328 1328
spec 1313 8 1329
mp 435 1330 503
mp 643 1331 729
mp 1276 1308 1332
= 22 1273
= 253 0
= 1270 880
imp 1335 1336
imp 879 1337
= 272 0
+ 54 272
= 1340 11
imp 1339 1341
imp 884 1342
all 1343
spec 890 22 891
spec 1344 761 1345
spec 1338 1273 1346
mp 877 1347 927
+ 51 1272
+ 1349 764
+ 1272 763
= 1351 1272
+ 1277 769
= 1353 1277
+ 51 1277
+ 1355 773
= 1356 1280
imp 1354 1357
imp 435 1358
+ 1285 779
= 1360 8
+ 51 1285
+ 1362 783
= 1363 367
imp 1361 1364
imp 435 1365
all 1366
+ 1294 790
= 1368 8
+ 51 1294
+ 1370 794
= 1371 213
imp 1369 1372
imp 454 1373
all 1374
all 1375
+ 389 1
+ 373 1377
+ 1378 96
= 1379 8
+ 51 1378
+ 1381 468
= 1382 213
imp 1380 1383
imp 454 1384
all 1385
all 1386
all 1387
spec 484 1272 497
spec 1388 763 1389
spec 1376 54 1390
spec 1367 1272 1391
spec 1359 0 1392
mp 435 1393 503
+ 581 762
= 1395 581
+ 588 768
= 1397 588
+ 1309 819
= 1399 1309
imp 1398 1400
imp 338 1401
+ 599 778
= 1403 8
+ 1314 826
= 1405 367
imp 1404 1406
imp 338 1407
all 1408
+ 611 789
= 1410 8
+ 1320 834
= 1412 213
imp 1411 1413
imp 372 1414
all 1415
all 1416
+ 1377 96
= 1418 8
+ 55 1377
+ 1420 395
= 1421 213
imp 1419 1422
imp 372 1423
all 1424
all 1425
all 1426
spec 411 581 424
spec 1427 762 1428
spec 1417 54 1429
spec 1409 581 1430
spec 1402 8 1431
mp 338 1432 430
+ 701 846
= 1434 701
imp 645 1435
imp 338 1436
= 644 8
= 1434 367
imp 1438 1439
imp 338 1440
all 1441
= 1434 213
imp 1438 1443
imp 372 1444
all 1445
all 1446
+ 1 96
= 1448 8
+ 701 395
= 1450 213
imp 1449 1451
imp 372 1452
all 1453
all 1454
all 1455
spec 411 1 424
spec 1456 1 1457
spec 1447 54 1458
spec 1442 1 1459
spec 1437 20 1460
mp 338 1461 430
mp 645 1462 699
mp 1396 1433 1463
mp 1352 1394 1464
= 21 1349
+ 327 1277
= 184 1467
+ 1467 0
= 253 1469
imp 88 1470
imp 1468 1471
= 272 11
imp 183 1473
imp 207 1474
all 1475
= 293 8
+ 293 20
= 1478 11
imp 183 1479
imp 1477 1480
all 1481
all 1482
spec 190 21 234
spec 1483 0 1484
spec 1476 1349 1485
spec 1472 764 1486
= 184 0
+ 583 1027
+ 582 1026
= 1490 1272
+ 589 1031
= 1492 1277
+ 593 1034
= 1494 1355
imp 1493 1495
imp 645 1496
+ 600 1039
= 1498 8
+ 604 1042
= 1500 659
imp 1499 1501
imp 645 1502
all 1503
+ 612 1048
= 1505 8
+ 616 1051
= 1507 213
imp 1506 1508
imp 664 1509
all 1510
all 1511
+ 376 1377
+ 1513 96
= 1514 8
+ 51 1513
+ 1516 395
= 1517 213
imp 1515 1518
imp 664 1519
all 1520
all 1521
all 1522
spec 692 582 693
spec 1523 1026 1524
spec 1512 1 1525
spec 1504 1272 1526
spec 1497 0 1527
mp 645 1528 699
+ 649 1071
= 1530 1309
imp 1398 1531
imp 435 1532
+ 657 1076
= 1534 367
imp 1404 1535
imp 435 1536
all 1537
+ 668 1082
= 1539 213
imp 1411 1540
imp 454 1541
all 1542
all 1543
+ 51 1377
+ 1545 468
= 1546 213
imp 1419 1547
imp 454 1548
all 1549
all 1550
all 1551
spec 484 581 497
spec 1552 762 1553
spec 1544 54 1554
spec 1538 581 1555
spec 1533 8 1556
mp 435 1557 503
mp 1396 1558 1463
mp 1491 1529 1559
= 96 978
+ 978 0
= 184 1562
imp 183 1563
imp 1561 1564
= 111 8
= 206 11
imp 736 1567
imp 1566 1568
all 1569
= 203 8
+ 203 20
= 1572 11
imp 183 1573
imp 1571 1574
all 1575
all 1576
spec 190 20 234
spec 1577 8 1578
spec 1570 583 1579
spec 1565 1027 1580
mp 732 1581 1021
mp 1104 1582 1151
subst 1488 1489 1349 1560 1583
mp 1466 1487 1584
mp 876 1585 972
subst 1335 1350 1273 1465 1586
mp 1334 1348 1587
subst 1271 1274 1162 1333 1588
spec 193 22 234
subst 1268 1269 1162 1589 1590
mp 1244 1267 1591
mp 877 1592 927
subst 318 1163 324 1243 1593
subst 318 324 309 1160 1594
mp 315 316 1595
intro 1596
mp 271 313 1597
+ 261 0
= 1599 184
imp 1600 83
all 1601
imp 1602 83
+ 275 0
= 1604 206
imp 1605 83
all 1606
imp 1607 83
+ 276 0
= 1609 8
imp 1610 83
all 1611
imp 1612 83
+ 206 8
= 282 1614
imp 1615 83
all 1616
imp 1617 83
imp 1613 1618
imp 1608 1619
+ 566 0
= 1621 293
imp 1622 83
all 1623
imp 1624 83
+ 568 0
+ 293 8
= 1626 1627
imp 1628 83
all 1629
imp 1630 83
imp 92 1631
imp 1625 1632
all 1633
s 111
+ 1635 202
+ 1636 0
= 1637 96
imp 1638 83
all 1639
imp 1640 83
+ 1636 20
+ 1642 0
= 1643 119
imp 1644 83
all 1645
imp 1646 83
imp 92 1647
imp 1641 1648
all 1649
all 1650
spec 128 308 234
spec 1651 21 1652
spec 1634 9 1653
spec 1620 0 1654
= 131 111
imp 1656 83
all 1657
imp 1658 83
+ 111 8
= 1604 1660
imp 1661 83
all 1662
imp 1663 83
imp 244 1664
imp 1659 1665
= 1609 203
imp 1667 83
all 1668
imp 1669 83
+ 748 0
+ 203 8
= 1671 1672
imp 1673 83
all 1674
imp 1675 83
imp 92 1676
imp 1670 1677
all 1678
+ 1635 0
= 1680 96
imp 1681 83
all 1682
imp 1683 83
+ 1635 20
+ 1685 0
= 1686 119
imp 1687 83
all 1688
imp 1689 83
imp 92 1690
imp 1684 1691
all 1692
all 1693
spec 128 147 234
spec 1694 20 1695
spec 1679 20 1696
spec 1666 8 1697
mp 231 1698 234
mp 101 1699 234
mp 1603 1655 1700
imp 555 1613
spec 94 9 234
spec 1702 0 1703
refl 0
law 1705
subst 235 0 9 234 1706
mp 758 1704 1707
mp 166 1701 1708
mp 267 1598 1709
mp 259 260 1710
intro 1711
mp 240 252 1712
intro 1713
imp 1613 83
= 11 96
imp 1716 83
all 1717
imp 1718 83
imp 1715 1719
spec 180 8 234
spec 1720 20 1721
+ 20 96
s 1723
+ 1724 0
= 1725 1723
imp 1726 83
all 1727
imp 1728 83
+ 8 20
spec 143 1730 234
+ 96 130
+ 1732 0
= 1733 1723
imp 1734 83
all 1735
imp 1736 83
= 1725 1732
imp 1738 83
all 1739
imp 1740 83
+ 96 111
s 1742
+ 1743 0
+ 111 276
= 1744 1745
imp 1746 83
all 1747
imp 1748 83
+ 1745 0
= 1750 8
imp 1751 83
all 1752
imp 1753 83
= 1744 8
imp 1755 83
all 1756
imp 1757 83
imp 1754 1758
imp 1749 1759
+ 111 203
s 1761
+ 1762 0
= 1763 20
imp 1764 83
all 1765
imp 1766 83
= 1763 8
imp 1768 83
all 1769
imp 1770 83
imp 92 1771
imp 1767 1772
all 1773
+ 20 9
s 1730
spec 109 1776 234
spec 1774 1775 1777
spec 1760 1730 1778
+ 1776 1
= 1780 1775
spec 1739 1 234
+ 1724 1
= 1783 0
+ 51 1161
= 0 1732
= 1732 0
+ 583 333
+ 582 332
= 1789 1161
+ 589 344
= 1791 1166
+ 593 350
+ 51 1166
= 1793 1794
imp 1792 1795
imp 645 1796
+ 600 361
= 1798 8
+ 604 365
= 1800 659
imp 1799 1801
imp 645 1802
all 1803
+ 612 378
= 1805 8
+ 616 382
= 1807 213
imp 1806 1808
imp 664 1809
all 1810
all 1811
spec 1523 332 1524
spec 1812 1 1813
spec 1804 1161 1814
spec 1797 0 1815
mp 645 1816 699
+ 581 331
= 1818 328
+ 588 343
= 1820 340
+ 649 439
= 1822 1210
imp 1821 1823
imp 435 1824
+ 599 360
= 1826 8
+ 657 448
= 1828 367
imp 1827 1829
imp 435 1830
all 1831
+ 611 377
= 1833 8
+ 668 458
= 1835 213
imp 1834 1836
imp 454 1837
all 1838
all 1839
spec 1552 331 1553
spec 1840 54 1841
spec 1832 328 1842
spec 1825 8 1843
mp 435 1844 503
+ 701 508
= 1846 507
imp 435 1847
imp 338 1848
= 434 8
= 1846 367
imp 1850 1851
imp 338 1852
all 1853
= 1846 213
imp 1850 1855
imp 372 1856
all 1857
all 1858
spec 1456 54 1457
spec 1859 54 1860
spec 1854 54 1861
spec 1849 20 1862
mp 338 1863 430
mp 435 1864 503
mp 1819 1845 1865
mp 1790 1817 1866
= 1732 1562
imp 555 1868
imp 1561 1869
= 1745 11
imp 561 1871
imp 1566 1872
all 1873
spec 1577 9 1578
spec 1874 583 1875
spec 1870 333 1876
mp 732 1877 1021
mp 551 1878 1155
subst 1787 1788 1785 1867 1879
refl 1775
law 1881
subst 1786 1775 1785 1880 1882
+ 51 763
+ 1785 1884
+ 1161 763
= 1886 1161
+ 1166 769
= 1888 1166
+ 51 769
+ 1794 1890
= 1891 1794
imp 1889 1892
imp 645 1893
+ 1174 779
= 1895 8
+ 51 1174
+ 51 779
+ 1897 1898
= 1899 659
imp 1896 1900
imp 645 1901
all 1902
+ 1183 790
= 1904 8
+ 51 1183
+ 51 790
+ 1906 1907
= 1908 213
imp 1905 1909
imp 664 1910
all 1911
all 1912
+ 51 1193
+ 1914 395
= 1915 213
imp 1195 1916
imp 664 1917
all 1918
all 1919
all 1920
spec 692 1161 693
spec 1921 763 1922
spec 1913 1 1923
spec 1903 1161 1924
spec 1894 0 1925
mp 645 1926 699
+ 328 762
= 1928 328
+ 340 768
= 1930 340
+ 1210 819
= 1932 1210
imp 1931 1933
imp 338 1934
+ 357 778
= 1936 8
+ 1215 826
= 1938 367
imp 1937 1939
imp 338 1940
all 1941
+ 374 789
= 1943 8
+ 1221 834
= 1945 213
imp 1944 1946
imp 372 1947
all 1948
all 1949
spec 1235 762 1236
spec 1950 54 1951
spec 1942 328 1952
spec 1935 8 1953
mp 338 1954 430
+ 507 846
= 1956 507
imp 338 1957
imp 338 1958
= 1956 367
imp 706 1960
imp 338 1961
all 1962
= 1956 213
imp 706 1964
imp 372 1965
all 1966
all 1967
spec 532 1 533
spec 1968 54 1969
spec 1963 54 1970
spec 1959 20 1971
mp 338 1972 430
mp 338 1973 430
mp 1929 1955 1974
mp 1887 1927 1975
= 1 1884
= 1776 1785
+ 327 1166
= 1724 1979
= 1 0
+ 1979 0
= 1783 1982
imp 1981 1983
imp 1980 1984
= 1743 8
+ 1743 1
= 1987 11
imp 1981 1988
imp 1986 1989
all 1990
= 1762 8
+ 1762 20
= 1993 11
imp 183 1994
imp 1992 1995
all 1996
all 1997
spec 190 1776 234
spec 1998 1 1999
spec 1991 1785 2000
spec 1985 1884 2001
= 1724 0
+ 54 1730
+ 54 1723
= 2005 0
+ 761 1349
+ 772 1355
= 2008 1794
imp 1279 2009
imp 645 2010
+ 782 1362
= 2012 659
imp 1287 2013
imp 645 2014
all 2015
+ 793 1370
= 2017 213
imp 1296 2018
imp 664 2019
all 2020
all 2021
spec 1064 1272 1065
spec 2022 1 2023
spec 2016 1161 2024
spec 2011 0 2025
mp 645 2026 699
mp 1276 2027 1332
= 1730 1349
= 1723 0
= 2005 880
imp 2030 2031
imp 879 2032
= 1742 0
+ 54 1742
= 2035 11
imp 2034 2036
imp 884 2037
all 2038
spec 890 1730 891
spec 2039 761 2040
spec 2033 1349 2041
mp 877 2042 927
+ 1027 583
+ 1026 582
= 2045 1272
+ 1031 589
= 2047 1277
+ 1034 593
= 2049 1355
imp 2048 2050
imp 645 2051
+ 1039 600
= 2053 8
+ 1042 604
= 2055 659
imp 2054 2056
imp 645 2057
all 2058
+ 1048 612
= 2060 8
+ 1051 616
= 2062 213
imp 2061 2063
imp 664 2064
all 2065
all 2066
+ 623 1
+ 373 2068
+ 2069 96
= 2070 8
+ 51 2069
+ 2072 395
= 2073 213
imp 2071 2074
imp 664 2075
all 2076
all 2077
all 2078
spec 692 1026 693
spec 2079 582 2080
spec 2067 1 2081
spec 2059 1272 2082
spec 2052 0 2083
mp 645 2084 699
+ 762 581
= 2086 581
+ 768 588
= 2088 588
+ 1071 649
= 2090 1309
imp 2089 2091
imp 338 2092
+ 778 599
= 2094 8
+ 1076 657
= 2096 367
imp 2095 2097
imp 338 2098
all 2099
+ 789 611
= 2101 8
+ 1082 668
= 2103 213
imp 2102 2104
imp 372 2105
all 2106
all 2107
+ 2068 96
= 2109 8
+ 55 2068
+ 2111 395
= 2112 213
imp 2110 2113
imp 372 2114
all 2115
all 2116
all 2117
spec 411 762 424
spec 2118 581 2119
spec 2108 54 2120
spec 2100 581 2121
spec 2093 8 2122
mp 338 2123 430
+ 846 701
= 2125 701
imp 645 2126
imp 435 2127
= 2125 367
imp 1438 2129
imp 435 2130
all 2131
= 2125 213
imp 1438 2133
imp 454 2134
all 2135
all 2136
+ 846 468
= 2138 213
imp 1449 2139
imp 454 2140
all 2141
all 2142
all 2143
spec 484 1 497
spec 2144 1 2145
spec 2137 54 2146
spec 2132 1 2147
spec 2128 20 2148
mp 435 2149 503
mp 645 2150 699
mp 2087 2124 2151
mp 2046 2085 2152
= 20 1116
+ 1116 0
= 1723 2155
imp 736 2156
imp 2154 2157
= 1742 11
imp 742 2159
imp 182 2160
all 2161
= 117 11
imp 183 2163
imp 1566 2164
all 2165
all 2166
spec 190 8 234
spec 2167 20 2168
spec 2162 1027 2169
spec 2158 583 2170
mp 1104 2171 1151
mp 732 2172 1021
subst 2030 2044 1349 2153 2173
mp 2029 2043 2174
subst 2006 2007 1785 2028 2175
spec 193 1730 234
subst 2003 2004 1785 2176 2177
mp 1978 2002 2178
= 1 763
= 1 897
imp 1981 2181
spec 199 1 900
spec 2182 763 2183
= 1 762
= 1 196
imp 1981 2186
spec 909 1 910
spec 2187 762 2188
= 1 1
= 1 906
imp 1981 2191
spec 919 1 920
spec 2192 1 2193
refl 1
law 2195
mp 2190 2194 2196
mp 2185 2189 2197
mp 2180 2184 2198
mp 1977 2179 2199
subst 1784 1885 1785 1976 2200
subst 1784 1785 1775 1883 2201
mp 1781 1782 2202
intro 2203
mp 1741 1779 2204
= 1750 119
imp 2206 83
all 2207
imp 2208 83
imp 1613 2209
imp 116 2210
+ 203 0
= 2212 111
imp 2213 83
all 2214
imp 2215 83
+ 1572 0
= 2217 1660
imp 2218 83
all 2219
imp 2220 83
imp 92 2221
imp 2216 2222
all 2223
+ 202 0
= 2225 96
imp 2226 83
all 2227
imp 2228 83
+ 202 20
+ 2230 0
= 2231 119
imp 2232 83
all 2233
imp 2234 83
imp 92 2235
imp 2229 2236
all 2237
all 2238
spec 128 20 234
spec 2239 8 2240
spec 2224 9 2241
spec 2211 20 2242
mp 101 2243 234
mp 227 2244 234
mp 1737 2205 2245
mp 1729 1731 2246
intro 2247
mp 239 1722 2248
mp 101 234 2249
mp 237 1714 2250
intro 2251
mp 239 1722 234
mp 101 2252 2253
mp 227 234 2254
intro 2255
mp 227 234 234
intro 2257
mp 239 2256 2258
intro 2259
dne 2260
intro 2261
imp 238 83
imp 236 2263
mp 238 234 234
intro 2265
intro 2266
mp 2264 234 2267
intro 2268
dne 2269
mp 238 2262 2270
intro 2271
mp 236 234 234
intro 2273
intro 2274
mp 2264 234 2275
intro 2276
dne 2277
mp 236 2272 2278
intro 2279
mp 233 234 2280
imp 105 83
spec 250 0 251
+ 130 8
+ 2284 96
+ 2285 0
= 2286 253
imp 2287 83
all 2288
imp 2289 83
= 255 2285
imp 2291 83
all 2292
imp 2293 83
+ 748 111
= 274 2295
imp 2296 83
all 2297
imp 2298 83
+ 2295 0
= 2300 8
imp 2301 83
all 2302
imp 2303 83
imp 2304 290
imp 2299 2305
+ 10 20
spec 307 2307 311
spec 2306 22 2308
+ 310 1
= 2310 2307
spec 2292 1 234
+ 254 1
= 2313 0
= 0 2285
= 2285 0
+ 55 332
+ 2317 583
+ 332 582
= 2319 1161
+ 344 589
= 2321 1166
+ 55 344
+ 2323 593
= 2324 1169
imp 2322 2325
imp 338 2326
+ 361 600
= 2328 8
+ 55 361
+ 2330 604
= 2331 367
imp 2329 2332
imp 338 2333
all 2334
+ 378 612
= 2336 8
+ 55 378
+ 2338 616
= 2339 213
imp 2337 2340
imp 372 2341
all 2342
all 2343
+ 373 624
+ 2345 96
= 2346 8
+ 55 2345
+ 2348 395
= 2349 213
imp 2347 2350
imp 372 2351
all 2352
all 2353
all 2354
spec 411 332 424
spec 2355 582 2356
spec 2344 54 2357
spec 2335 1161 2358
spec 2327 0 2359
mp 338 2360 430
+ 439 649
= 2362 1210
imp 647 2363
imp 338 2364
+ 448 657
= 2366 367
imp 655 2367
imp 338 2368
all 2369
+ 458 668
= 2371 213
imp 666 2372
imp 372 2373
all 2374
all 2375
+ 55 624
+ 2377 395
= 2378 213
imp 676 2379
imp 372 2380
all 2381
all 2382
all 2383
spec 411 331 424
spec 2384 581 2385
spec 2376 54 2386
spec 2370 328 2387
spec 2365 8 2388
mp 338 2389 430
mp 643 2390 729
mp 2320 2361 2391
= 10 2317
+ 319 344
= 2284 2394
+ 2394 0
= 2285 2396
imp 736 2397
imp 2395 2398
= 748 8
= 2295 11
imp 742 2401
imp 2400 2402
all 2403
+ 1635 96
= 2405 8
+ 2405 20
= 2407 11
imp 183 2408
imp 2406 2409
all 2410
all 2411
spec 190 10 234
spec 2412 20 2413
spec 2404 2317 2414
spec 2399 583 2415
= 2284 0
+ 333 764
+ 332 763
= 2419 332
+ 344 769
= 2421 344
+ 350 773
= 2423 2323
imp 2422 2424
imp 435 2425
+ 361 779
= 2427 8
+ 365 783
= 2429 367
imp 2428 2430
imp 435 2431
all 2432
+ 378 790
= 2434 8
+ 382 794
= 2436 213
imp 2435 2437
imp 454 2438
all 2439
all 2440
+ 51 2345
+ 2442 468
= 2443 213
imp 2347 2444
imp 454 2445
all 2446
all 2447
all 2448
spec 484 332 497
spec 2449 763 2450
spec 2441 54 2451
spec 2433 332 2452
spec 2426 0 2453
mp 435 2454 503
+ 439 819
= 2456 439
imp 818 2457
imp 338 2458
+ 448 826
= 2460 367
imp 825 2461
imp 338 2462
all 2463
+ 458 834
= 2465 213
imp 833 2466
imp 372 2467
all 2468
all 2469
spec 2384 762 2385
spec 2470 54 2471
spec 2464 331 2472
spec 2459 8 2473
mp 338 2474 430
mp 816 2475 873
mp 2420 2455 2476
+ 327 344
= 130 2478
+ 2478 0
= 2284 2480
imp 88 2481
imp 2479 2482
= 1635 8
= 1685 11
imp 183 2485
imp 2484 2486
all 2487
all 2488
spec 190 9 234
spec 2489 0 2490
spec 752 333 2491
spec 2483 764 2492
mp 551 2493 1155
mp 876 2494 972
subst 2417 2418 2317 2477 2495
mp 2393 2416 2496
mp 732 2497 1021
subst 2316 2318 1162 2392 2498
refl 2307
law 2500
subst 2315 2307 1162 2499 2501
+ 1162 1884
+ 1169 1890
= 2504 1169
imp 1889 2505
imp 338 2506
+ 1177 1898
= 2508 367
imp 1896 2509
imp 338 2510
all 2511
+ 1186 1907
= 2513 213
imp 1905 2514
imp 372 2515
all 2516
all 2517
spec 1203 763 1204
spec 2518 54 2519
spec 2512 1161 2520
spec 2507 0 2521
mp 338 2522 430
mp 1887 2523 1975
= 2313 1247
imp 1981 2525
imp 1246 2526
+ 273 1
= 2528 11
imp 1981 2529
imp 1251 2530
all 2531
spec 1263 1 1264
spec 2532 1162 2533
spec 2527 1884 2534
mp 1244 2535 1591
mp 1977 2536 2199
subst 2314 2503 1162 2524 2537
subst 2314 1162 2307 2502 2538
mp 2311 2312 2539
intro 2540
mp 2294 2309 2541
+ 2284 0
= 2543 184
imp 2544 83
all 2545
imp 2546 83
= 1671 206
imp 2548 83
all 2549
imp 2550 83
= 2300 1614
imp 2552 83
all 2553
imp 2554 83
imp 244 2555
imp 2551 2556
+ 2405 0
= 2558 293
imp 2559 83
all 2560
imp 2561 83
+ 2407 0
= 2563 1627
imp 2564 83
all 2565
imp 2566 83
imp 92 2567
imp 2562 2568
all 2569
s 203
+ 2571 111
+ 2572 0
= 2573 96
imp 2574 83
all 2575
imp 2576 83
+ 2572 20
+ 2578 0
= 2579 119
imp 2580 83
all 2581
imp 2582 83
imp 92 2583
imp 2577 2584
all 2585
all 2586
spec 128 10 234
spec 2587 21 2588
spec 2570 20 2589
spec 2557 0 2590
= 1609 111
imp 2592 83
all 2593
imp 2594 83
= 1671 1660
imp 2596 83
all 2597
imp 2598 83
imp 92 2599
imp 2595 2600
= 1680 203
imp 2602 83
all 2603
imp 2604 83
= 1686 1672
imp 2606 83
all 2607
imp 2608 83
imp 92 2609
imp 2605 2610
all 2611
+ 2571 0
= 2613 96
imp 2614 83
all 2615
imp 2616 83
+ 2571 20
+ 2618 0
= 2619 119
imp 2620 83
all 2621
imp 2622 83
imp 92 2623
imp 2617 2624
all 2625
all 2626
spec 128 9 234
spec 2627 20 2628
spec 2612 0 2629
spec 2601 8 2630
mp 227 2631 234
spec 94 0 234
spec 93 8 2633
mp 235 2634 234
mp 158 2632 2635
mp 2547 2591 2636
mp 105 2637 234
mp 2290 2542 2638
mp 259 260 2639
intro 2640
mp 2282 2283 2641
intro 2642
s 184
+ 2644 0
= 2645 184
imp 2646 83
all 2647
imp 2648 83
spec 143 21 234
+ 130 96
+ 2651 0
= 2652 184
imp 2653 83
all 2654
imp 2655 83
= 2645 2651
imp 2657 83
all 2658
imp 2659 83
s 206
+ 2661 0
+ 276 111
= 2662 2663
imp 2664 83
all 2665
imp 2666 83
+ 2663 0
= 2668 8
imp 2669 83
all 2670
imp 2671 83
= 2662 8
imp 2673 83
all 2674
imp 2675 83
imp 2672 2676
imp 2667 2677
s 293
+ 2679 0
= 2680 20
imp 2681 83
all 2682
imp 2683 83
= 2680 8
imp 2685 83
all 2686
imp 2687 83
imp 92 2688
imp 2684 2689
all 2690
+ 9 20
s 21
spec 109 2693 234
spec 2691 2692 2694
spec 2678 21 2695
+ 2693 1
= 2697 2692
spec 2658 1 234
+ 2644 1
= 2700 0
= 0 2651
= 2651 0
+ 333 583
+ 350 593
= 2705 1794
imp 2322 2706
imp 645 2707
+ 365 604
= 2709 659
imp 2329 2710
imp 645 2711
all 2712
+ 382 616
= 2714 213
imp 2337 2715
imp 664 2716
all 2717
all 2718
+ 2442 395
= 2720 213
imp 2347 2721
imp 664 2722
all 2723
all 2724
all 2725
spec 692 332 693
spec 2726 582 2727
spec 2719 1 2728
spec 2713 1161 2729
spec 2708 0 2730
mp 645 2731 699
mp 2320 2732 2391
= 2651 2480
imp 736 2734
imp 2479 2735
= 2663 11
imp 742 2737
imp 747 2738
all 2739
spec 2489 20 2490
spec 2740 333 2741
spec 2736 583 2742
mp 551 2743 1155
mp 732 2744 1021
subst 2703 2704 1785 2733 2745
refl 2692
law 2747
subst 2702 2692 1785 2746 2748
= 2693 1785
= 2644 1979
= 2700 1982
imp 1981 2752
imp 2751 2753
= 2661 8
+ 2661 1
= 2756 11
imp 1981 2757
imp 2755 2758
all 2759
= 2679 8
+ 2679 20
= 2762 11
imp 183 2763
imp 2761 2764
all 2765
all 2766
spec 190 2693 234
spec 2767 1 2768
spec 2760 1785 2769
spec 2754 1884 2770
= 2644 0
+ 54 21
+ 54 184
= 2774 0
= 2774 880
imp 1488 2776
imp 879 2777
= 206 0
+ 54 206
= 2780 11
imp 2779 2781
imp 884 2782
all 2783
spec 890 21 891
spec 2784 761 2785
spec 2778 1349 2786
mp 877 2787 927
mp 1466 2788 1584
subst 2775 2007 1785 2028 2789
spec 193 21 234
subst 2772 2773 1785 2790 2791
mp 2750 2771 2792
mp 1977 2793 2199
subst 2701 1885 1785 1976 2794
subst 2701 1785 2692 2749 2795
mp 2698 2699 2796
intro 2797
mp 2660 2696 2798
= 2668 1660
imp 2800 83
all 2801
imp 2802 83
imp 244 2803
imp 2595 2804
spec 2612 20 2629
spec 2805 8 2806
mp 227 2807 234
mp 101 2808 234
mp 2656 2799 2809
mp 2649 2650 2810
intro 2811
mp 240 252 2812
mp 227 234 2813
mp 235 2643 2814
intro 2815
mp 238 2816 2270
intro 2817
mp 236 2818 2278
intro 2819
mp 232 2281 2820
intro 2821
intro 2822
gen 2823
gen 2824
gen 2825
intro 2826
v n7
* 2828 8
+ 2829 203
* 202 8
+ 2831 111
+ 2830 2832
= 2833 0
* 204 0
+ 2835 206
+ 2828 202
* 2837 8
+ 2838 293
= 2839 0
+ 70 206
* 96 8
+ 2842 293
+ 2842 0
= 2843 2844
refl 2841
law 2846
subst 2845 206 8 234 2847
+ 64 293
= 2839 2849
refl 2836
law 2851
subst 2850 204 20 234 2852
subst 2840 2841 213 2848 2853
* 0 203
* 0 202
+ 2856 1742
+ 2855 2857
= 0 2839
+ 2855 2856
+ 2860 1742
* 8 202
* 8 2828
+ 2862 2863
+ 2864 0
+ 2863 0
+ 2862 2866
= 2865 2867
* 20 2828
+ 2869 8
+ 2870 0
+ 2869 11
= 2871 2872
all 2873
spec 26 2855 234
spec 2874 2856 2875
spec 2868 1742 2876
+ 2860 206
+ 2864 293
= 2879 2865
+ 0 203
= 2212 2881
spec 18 111 234
spec 2882 96 2883
refl 2878
law 2885
subst 2880 206 1742 2884 2886
+ 0 293
= 2839 2888
= 2838 0
+ 203 202
* 2891 0
+ 202 2828
* 2893 8
= 2894 0
+ 210 208
+ 2831 2829
= 2897 0
+ 2855 208
+ 2862 2829
+ 2862 0
= 2900 2901
* 2828 0
* 0 2828
= 2903 2904
spec 66 202 234
spec 2905 0 2906
refl 2899
law 2908
subst 2902 208 2856 2907 2909
+ 0 2829
= 2897 2911
= 208 2856
spec 66 203 234
spec 2913 0 2914
refl 2896
law 2916
subst 2912 210 2855 2915 2917
subst 2898 2899 2860 2910 2918
* 2893 0
+ 208 2903
= 2920 2921
+ 2828 8
* 2923 0
+ 2903 59
= 2924 2925
all 2926
spec 80 203 234
spec 2927 202 2928
spec 2922 0 2929
subst 2895 2896 2860 2919 2930
= 2838 64
+ 2828 0
+ 0 2828
= 2933 2934
spec 18 202 234
spec 2935 203 2936
refl 2835
law 2938
subst 2932 204 2891 2937 2939
subst 2890 2892 2860 2931 2940
subst 2889 2835 2860 2941 2852
subst 2840 2878 2861 2887 2942
subst 2840 2861 2858 2877 2943
subst 2859 2836 2858 2944 2852
+ 2856 111
+ 2855 96
+ 2946 2947
+ 2863 203
+ 2862 111
+ 2949 2950
= 2951 0
+ 2855 1742
+ 2856 2953
+ 2863 2901
= 2955 2867
v n8
* 20 2957
+ 2958 11
+ 2958 0
+ 8 2960
= 2959 2961
all 2962
spec 37 2856 234
spec 2963 2855 2964
spec 2956 1742 2965
+ 111 2947
+ 2856 2967
+ 203 2950
+ 2863 2969
= 2970 2866
= 2969 0
+ 2855 206
+ 2862 293
= 2974 2901
refl 2973
law 2976
subst 2975 206 1742 2884 2977
+ 203 2901
+ 2862 2212
= 2979 2980
+ 202 11
+ 8 2225
= 2982 2983
all 2984
spec 37 111 234
spec 2985 2855 2986
spec 2981 96 2987
subst 2972 2973 2953 2978 2988
refl 2968
law 2990
subst 2971 2967 2953 2989 2991
+ 2949 0
+ 2863 2212
= 2993 2994
+ 2958 8
+ 2996 0
= 2997 2959
all 2998
spec 26 2856 234
spec 2999 111 3000
spec 2995 2947 3001
subst 2952 2968 2954 2992 3002
subst 2952 2954 2858 2966 3003
+ 2946 211
+ 2949 2832
= 3006 2993
+ 0 111
= 2832 3008
refl 211
law 3010
subst 3009 210 2855 2915 3011
refl 3005
law 3013
subst 3007 211 2947 3012 3014
+ 0 2832
= 2833 3016
= 2830 2881
refl 209
law 3019
subst 3018 208 2856 2907 3020
refl 212
law 3022
subst 3017 209 2946 3021 3023
subst 2834 3005 2948 3015 3024
subst 2834 2948 2858 3004 3025
subst 2834 2858 2836 2945 3026
subst 2834 2836 213 2854 3027
intro 3028
intro 3029
gen 3030
gen 3031
gen 3032
gen 3033
gen 3034
gen 3035
gen 3036
mp 223 2827 3037
intro 3038
+ 342 8
= 0 3040
= 3040 0
spec 6 0 234
= 3040 16
refl 196
law 3045
subst 3044 195 1 945 3046
subst 3042 5 0 3043 3047
subst 3041 196 0 3048 3046
subst 183 0 196 3049 234
intro 3050
gen 3051
gen 3052
gen 3053
mp 201 3039 3054
intro 3055
+ 0 54
spec 18 0 234
spec 17 54 3058
+ 8 54
= 0 3060
= 3060 0
s 2
s 1125
= 3064 147
refl 3063
law 3066
subst 3065 2 0 933 3067
addS 0 1
law 3069
subst 3062 3063 147 3068 3070
refl 3057
law 3072
subst 3061 3057 147 3071 3073
subst 758 3057 192 3059 3074
gen 3075
mp 194 3056 3076
intro 3077
= 1723 28
refl 1730
law 3080
subst 3079 20 0 234 3081
+ 0 96
= 206 3083
refl 184
law 3085
subst 3084 96 8 234 3086
subst 2779 1730 11 3082 3087
intro 3088
intro 3089
gen 3090
gen 3091
gen 3092
gen 3093
mp 191 3078 3094
intro 3095
imp 158 83
spec 176 0 234
spec 175 8 3098
mp 3097 3099 234
mp 166 234 3100
intro 3101
dne 3102
intro 3103
gen 3104
gen 3105
mp 181 3096 3106
intro 3107
imp 235 83
spec 169 0 234
spec 168 8 3110
imp 2282 1719
spec 160 8 234
spec 3112 0 3113
mp 154 3114 234
mp 158 3111 3115
imp 183 105
spec 94 8 234
spec 3117 0 3118
subst 235 0 8 234 1706
mp 88 3119 3120
mp 92 234 3121
intro 3122
mp 3109 3116 3123
intro 3124
gen 3125
gen 3126
mp 177 3108 3127
intro 3128
= 1609 20
imp 3130 83
all 3131
imp 3132 83
spec 152 0 234
mp 146 3134 234
spec 1682 0 234
+ 1635 8
= 3137 0
= 0 96
= 0 117
refl 119
law 3141
subst 3140 119 20 234 3142
refl 20
law 3144
subst 3139 20 119 3143 3145
= 3137 112
= 0 20
refl 8
law 3149
subst 3148 8 147 234 3150
+ 54 3083
+ 96 147
+ 111 9
= 0 3154
= 3154 0
+ 96 192
+ 111 759
= 3158 0
+ 54 97
+ 54 1660
= 3161 192
= 112 3008
spec 18 96 234
spec 3163 0 3164
refl 3160
law 3166
subst 3162 97 3083 3165 3167
+ 111 192
+ 54 112
= 3169 3170
+ 203 11
+ 8 2212
= 3172 3173
all 3174
spec 37 96 234
spec 3175 54 3176
spec 3171 0 3177
subst 3159 3160 3152 3168 3178
= 3154 112
refl 3153
law 3181
subst 3180 147 192 3075 3182
subst 3156 3157 3152 3179 3183
subst 3155 3153 3152 3184 3182
+ 524 0
+ 54 111
+ 3187 8
= 3188 0
+ 3187 0
= 3190 3170
+ 759 0
+ 54 11
= 3192 3193
all 3194
spec 26 54 234
spec 3195 96 3196
spec 3191 0 3197
subst 3189 3160 3152 3168 3198
= 3137 16
= 1635 0
+ 96 54
spec 3163 54 3164
+ 111 54
= 0 3204
= 3204 0
+ 96 1
s 3207
+ 111 1
s 3209
= 3210 147
add0 96
law 3212
refl 3208
law 3214
subst 3211 3207 96 3213 3215
addS 96 1
law 3217
subst 3206 3208 276 3216 3218
refl 3202
law 3220
subst 3205 3202 276 3219 3221
subst 3201 3202 524 3203 3222
refl 1609
law 3224
subst 3200 276 524 3223 3225
subst 3138 3186 3152 3199 3226
subst 3138 3152 3153 3185 3227
subst 3147 147 8 3151 3228
subst 3138 119 20 3146 3229
mp 3130 3136 3230
intro 3231
mp 1684 234 3232
intro 3233
gen 3234
mp 150 3135 3235
intro 3236
dne 3237
mp 3133 234 3238
intro 3239
= 96 97
subst 235 0 1 234 1706
= 0 3207
refl 991
law 3244
subst 3243 991 20 993 3245
subst 3241 1 0 3242 3246
subst 736 28 8 234 3247
mp 40 234 3248
intro 3249
dne 3250
mp 3133 234 3251
intro 3252
mp 146 3240 3253
intro 3254
dne 3255
mp 3133 234 3256
intro 3257
gen 3258
mp 91 234 3259
intro 3260
dne 3261
intro 3262
intro 3263
gen 3264
gen 3265
mp 170 3129 3266
intro 3267
= 11 130
imp 3269 83
all 3270
imp 3271 83
imp 178 3272
all 3273
imp 160 3274
all 3275
imp 86 83
= 11 1
imp 3278 83
all 3279
imp 3280 83
imp 3277 3281
all 3282
ind 160
spec 86 0 234
mp 86 234 3285
intro 3286
dne 3287
intro 3288
gen 3289
mp 3283 3284 3290
= 28 276
imp 3292 83
all 3293
imp 3294 83
= 11 1635
imp 3296 83
all 3297
imp 3298 83
spec 137 0 234
spec 136 20 3300
= 11 111
imp 3302 83
all 3303
imp 3304 83
imp 245 3305
spec 3306 0 234
= 1680 8
imp 3308 83
all 3309
imp 3310 83
= 1680 9
imp 3312 83
all 3313
imp 3314 83
imp 244 3315
spec 137 20 234
spec 3316 0 3317
mp 105 3318 234
subst 3311 147 8 3151 3319
mp 3133 234 3320
intro 3321
mp 2282 3307 3322
mp 1719 3301 3323
subst 3299 147 8 3151 3324
mp 3295 234 3325
intro 3326
gen 3327
mp 150 3135 3328
intro 3329
dne 3330
mp 3272 234 3331
intro 3332
= 11 276
imp 3334 83
all 3335
imp 3336 83
spec 86 9 234
subst 3337 1 0 3242 3338
mp 3272 234 3339
intro 3340
mp 146 3333 3341
intro 3342
dne 3343
intro 3344
gen 3345
intro 3346
gen 3347
mp 3276 3291 3348
mp 161 3268 3349
intro 3350
= 147 1
imp 3352 83
= 9 147
imp 3354 83
all 3355
imp 3356 83
imp 3353 3357
imp 152 3358
all 3359
imp 2190 83
= 1 147
imp 3362 83
all 3363
imp 3364 83
imp 3361 3365
ind 152
mp 2190 234 2196
intro 3368
dne 3369
intro 3370
mp 3366 3367 3371
= 147 147
spec 3355 0 234
refl 147
law 3375
mp 3373 3374 3376
intro 3377
intro 3378
intro 3379
gen 3380
mp 3360 3372 3381
mp 153 3351 3382
intro 3383
nz 0
law 3385
+ 8 147
= 3387 1125
+ 0 9
= 3389 2
= 9 1
imp 3390 3391
+ 0 130
= 3393 16
imp 3394 741
all 3395
spec 49 147 234
spec 3396 1 3397
spec 3392 8 3398
= 1775 0
= 0 991
refl 1125
law 3402
subst 3401 1125 8 1127 3403
subst 2417 8 1125 3404 234
+ 54 16
= 0 2284
+ 885 8
= 3408 0
= 2773 192
= 28 45
spec 18 8 234
spec 3411 0 3412
refl 3193
law 3414
subst 3410 11 16 3413 3415
+ 885 0
+ 54 28
= 3417 3418
spec 3195 8 3196
spec 3419 0 3420
subst 3409 3193 3406 3416 3421
= 2284 16
spec 3411 54 3412
+ 20 54
= 0 3425
= 3425 0
s 991
= 3428 147
refl 3064
law 3430
subst 3429 1125 8 1127 3431
addS 8 1
law 3433
subst 3427 3064 9 3432 3434
refl 3060
law 3436
subst 3426 3060 9 3435 3437
subst 555 3060 759 3424 3438
refl 10
law 3440
subst 3423 9 759 3439 3441
subst 2417 3192 3406 3422 3442
subst 3407 10 3406 3443 3441
+ 8 192
+ 20 759
= 3446 0
+ 20 192
= 3448 3418
+ 96 11
+ 8 97
= 3450 3451
all 3452
spec 37 8 234
spec 3453 54 3454
spec 3449 0 3455
subst 3447 3193 3406 3416 3456
= 1775 28
refl 3387
law 3459
subst 3458 147 192 3075 3460
subst 3400 3445 3406 3457 3461
subst 3400 3406 10 3444 3462
subst 3400 10 1125 3405 3463
mp 3388 3399 3464
mp 3352 3386 3465
mp 83 234 3466
intro 3467
gen 3468
mp 141 234 3469
intro 3470
dne 3471
intro 3472
gen 3473
mp 144 3384 3474
intro 3475
= 1609 130
imp 3477 83
all 3478
imp 3479 83
spec 3478 0 234
+ 276 8
= 3482 147
= 0 119
refl 28
law 3485
subst 3484 28 8 234 3486
subst 3148 8 28 3487 3150
= 3482 0
+ 54 45
s 28
s 119
= 0 3492
= 3492 0
+ 45 54
+ 8 96
+ 3496 54
= 3497 0
+ 0 885
= 3445 3193
spec 37 0 234
spec 36 54 3501
spec 3500 20 3502
+ 0 3425
+ 8 3202
= 3505 11
= 97 3083
spec 18 20 234
spec 3507 54 3508
refl 3504
law 3510
subst 3506 3425 885 3509 3511
+ 3496 0
= 3513 3451
spec 26 0 234
spec 25 20 3515
spec 3514 54 3516
subst 3498 3504 3499 3512 3517
subst 3498 3499 3490 3503 3518
s 45
= 0 3497
+ 45 1
s 3522
+ 3496 1
s 3524
= 3525 147
add0 45
law 3527
refl 3523
law 3529
subst 3526 3522 45 3528 3530
addS 45 1
law 3532
subst 3498 3523 3520 3531 3533
refl 3495
law 3535
subst 3521 3495 3520 3534 3536
= 3492 147
spec 3507 0 3508
refl 3491
law 3540
subst 3538 28 45 3539 3541
subst 3494 3520 3495 3537 3542
subst 3494 3495 3490 3519 3543
subst 3493 3491 3490 3544 3541
+ 524 8
= 3546 0
+ 54 119
= 3548 192
refl 3418
law 3550
subst 3549 28 45 3539 3551
= 3186 3160
spec 3195 20 3196
spec 3553 0 3554
subst 3547 3418 3490 3552 3555
= 3482 16
= 0 3202
= 3202 0
= 3208 147
refl 3428
law 3561
subst 3560 991 20 993 3562
addS 20 1
law 3564
subst 3559 3428 130 3563 3565
refl 3425
law 3567
subst 3558 3425 130 3566 3568
subst 561 3425 885 3509 3569
refl 131
law 3571
subst 3557 130 885 3570 3572
subst 3489 3417 3490 3556 3573
subst 3489 3490 3491 3545 3574
subst 3483 28 8 3488 3575
mp 132 3481 3576
intro 3577
mp 3480 234 3578
intro 3579
gen 3580
mp 91 234 3581
intro 3582
dne 3583
intro 3584
gen 3585
gen 3586
mp 138 3476 3587
intro 3588
+ 203 96
+ 3590 0
= 3591 117
imp 3592 83
all 3593
imp 3594 83
+ 202 111
+ 3596 0
= 3597 3590
imp 3598 83
all 3599
imp 3600 83
+ 3590 11
= 3602 117
spec 3599 11 234
+ 3596 21
= 3605 3083
= 0 203
= 0 2230
refl 1672
law 3609
subst 3608 1672 111 234 3610
refl 111
law 3612
subst 3607 111 1672 3611 3613
= 3605 2231
= 0 1660
refl 97
law 3617
subst 3616 97 20 234 3618
subst 3139 20 97 3619 3145
= 3605 0
+ 96 203
+ 8 3622
+ 0 3623
+ 1672 97
+ 2230 1660
= 0 3626
= 3626 0
+ 8 203
+ 3629 3083
+ 20 202
+ 8 111
+ 3631 3632
= 3633 0
+ 0 3622
+ 8 3635
spec 3453 0 3454
spec 35 3622 3637
+ 203 3083
+ 8 3639
+ 202 3632
+ 20 3641
= 3642 28
= 3641 0
+ 0 3590
+ 8 3596
= 3646 11
+ 0 202
= 2225 3648
spec 18 203 234
spec 3649 96 3650
refl 3645
law 3652
subst 3647 3590 3622 3651 3653
+ 2828 11
+ 8 2933
= 3655 3656
all 3657
spec 37 203 234
spec 3658 0 3659
spec 2984 96 3660
subst 3644 3645 3635 3654 3661
refl 3640
law 3663
subst 3643 3639 3635 3662 3664
+ 3631 0
+ 20 2225
= 3666 3667
+ 119 0
= 3669 3450
all 3670
spec 26 8 234
spec 3671 203 3672
spec 3668 3083 3673
subst 3634 3640 3636 3665 3674
subst 3634 3636 3624 3638 3675
+ 3629 97
+ 3631 1660
= 3678 3666
refl 3677
law 3680
subst 3679 97 3083 3165 3681
+ 0 1660
= 3626 3683
spec 3649 8 3650
refl 3625
law 3686
subst 3684 1672 3629 3685 3687
subst 3628 3677 3630 3682 3688
subst 3628 3630 3624 3676 3689
subst 3627 3625 3624 3690 3687
+ 3622 16
+ 111 202
+ 3693 1730
= 3694 0
+ 0 3629
+ 96 3696
+ 8 3631
+ 111 3698
= 3699 0
+ 96 3629
+ 0 3701
+ 111 3631
+ 8 3703
= 3704 11
+ 111 28
+ 20 112
= 3706 3707
spec 3175 8 3176
spec 3708 203 3709
refl 3702
law 3711
subst 3705 3701 3623 3710 3712
+ 111 11
+ 8 112
= 3714 3715
spec 3175 0 3176
spec 3716 3629 3717
subst 3700 3702 3624 3713 3718
+ 203 16
+ 96 3720
+ 202 1730
+ 111 3722
= 3723 112
= 3722 0
+ 0 1672
+ 8 2230
= 3727 11
refl 3726
law 3729
subst 3728 1672 3629 3685 3730
spec 2984 8 3660
subst 3725 3726 3696 3731 3732
refl 3721
law 3734
subst 3724 3720 3696 3733 3735
+ 3693 0
+ 111 2225
= 3737 3738
+ 1672 0
= 3740 3172
all 3741
spec 26 96 234
spec 3742 203 3743
spec 3739 16 3744
subst 3695 3721 3697 3736 3745
subst 3695 3697 3624 3719 3746
+ 3622 11
+ 3693 21
= 3749 3737
refl 3748
law 3751
subst 3750 11 16 3413 3752
+ 0 21
= 3605 3754
refl 3602
law 3756
subst 3755 3590 3622 3651 3757
subst 3621 3748 3692 3753 3758
subst 3621 3692 3624 3747 3759
subst 3621 3624 3625 3691 3760
subst 3615 97 20 3620 3761
subst 3606 1672 111 3614 3762
mp 3603 3604 3763
intro 3764
mp 3601 234 3765
intro 3766
gen 3767
mp 100 234 3768
intro 3769
dne 3770
mp 3595 234 3771
intro 3772
gen 3773
mp 115 234 3774
intro 3775
dne 3776
intro 3777
intro 3778
gen 3779
gen 3780
gen 3781
gen 3782
mp 129 3589 3783
intro 3784
= 112 20
imp 3786 83
all 3787
imp 3788 83
= 2212 96
imp 3790 83
all 3791
imp 3792 83
= 3714 20
spec 3791 11 234
+ 203 21
= 3796 0
= 3796 16
= 0 111
= 0 1572
refl 1660
law 3801
subst 3800 1660 96 234 3802
refl 96
law 3804
subst 3799 96 1660 3803 3805
+ 0 3632
+ 1660 0
+ 1572 8
= 0 3809
= 3809 0
+ 3632 0
+ 20 203
+ 3813 8
= 3814 0
+ 8 3008
spec 35 111 3637
+ 20 1672
= 3818 28
spec 2882 0 2883
refl 3715
law 3821
subst 3819 112 3008 3820 3822
+ 3813 0
+ 20 2212
= 3824 3825
spec 3671 111 3672
spec 3826 0 3827
subst 3815 3715 3816 3823 3828
subst 3815 3816 3807 3817 3829
= 3809 16
spec 2882 8 2883
refl 3808
law 3833
subst 3831 1660 3632 3832 3834
subst 3811 3812 3807 3830 3835
subst 3810 3808 3807 3836 3834
+ 111 16
+ 203 1730
= 3839 0
+ 8 1572
= 3841 11
refl 3683
law 3843
subst 3842 1660 3632 3832 3844
spec 2985 0 2986
spec 3174 8 3846
subst 3840 3683 3807 3845 3847
= 3796 2212
refl 3714
law 3850
subst 3849 11 16 3413 3851
subst 3797 3838 3807 3848 3852
subst 3797 3807 3808 3837 3853
subst 3798 1660 96 3806 3854
subst 3797 97 20 3620 3855
mp 3794 3795 3856
intro 3857
mp 3793 234 3858
intro 3859
gen 3860
mp 100 234 3861
intro 3862
dne 3863
mp 3789 234 3864
intro 3865
gen 3866
mp 100 234 3867
intro 3868
dne 3869
intro 3870
intro 3871
gen 3872
gen 3873
gen 3874
mp 110 3785 3875
intro 3876
= 1125 0
spec 90 1 234
= 991 0
subst 3880 8 0 234 1127
mp 3878 3879 3881
intro 3882
intro 3883
gen 3884
gen 3885
mp 95 3877 3886
intro 3887
spec 84 0 234
mp 6 3889 3043
intro 3890
gen 3891
mp 87 3888 3892
intro 3893
* 184 8
= 3895 0
* 0 21
* 8 184
= 3898 0
* 0 20
+ 3900 64
* 8 96
* 8 20
+ 3902 3903
= 3904 0
+ 70 64
+ 2842 3903
= 3907 2844
spec 66 0 234
spec 65 8 3909
refl 3906
law 3911
subst 3908 64 59 3910 3912
+ 0 3903
= 3904 3914
spec 65 20 3909
refl 3901
law 3917
subst 3915 3900 70 3916 3918
subst 3905 3906 77 3913 3919
* 8 97
+ 3902 59
= 3921 3922
spec 74 0 234
spec 73 20 3924
spec 3923 8 3925
subst 3899 3901 77 3920 3926
* 184 0
* 0 184
= 3928 3929
spec 66 21 234
spec 3930 0 3931
subst 3896 3897 77 3927 3932
gen 3933
gen 3934
gen 3935
mp 81 3894 3936
intro 3937
* 20 3387
* 20 147
+ 69 3940
= 3939 3941
imp 72 3942
all 3943
* 8 2
* 8 1
+ 59 3946
= 3945 3947
ind 72
* 20 1125
= 3950 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3954 3955
* 20 1
= 0 3957
mul0 8
law 3959
refl 3946
law 3961
subst 3958 3946 1 3960 3962
refl 3953
law 3964
subst 3956 1 3946 3963 3965
= 0 3954
add0 59
law 3968
subst 3967 3953 59 3969 3965
subst 3952 3953 3947 3966 3970
= 3950 70
refl 3945
law 3973
subst 3972 2 0 933 3974
subst 3951 59 3947 3971 3975
mp 3948 3949 3976
* 96 1775
= 3978 0
* 20 12
* 96 2693
= 3981 0
+ 68 20
* 96 21
+ 3984 96
= 3985 0
+ 71 20
* 96 20
+ 3988 2842
+ 3989 96
= 3990 0
+ 70 20
+ 69 3992
+ 2842 96
+ 3988 3994
+ 3988 0
= 3995 3996
* 96 9
= 0 3998
mulS 20 0
law 4000
refl 3940
law 4002
subst 3999 3940 3992 4001 4003
refl 3993
law 4005
subst 3997 3992 3940 4004 4006
+ 3989 0
+ 3988 2844
= 4008 4009
* 111 96
+ 4011 8
+ 4012 0
+ 4011 11
= 4013 4014
all 4015
spec 26 69 234
spec 4016 70 4017
spec 4010 20 4018
subst 3991 3993 3941 4007 4019
= 3985 3083
refl 3983
law 4022
subst 4021 68 71 234 4023
subst 3986 3987 3941 4020 4024
mulS 20 11
law 4026
subst 3982 3983 3941 4025 4027
* 96 0
= 3978 4029
addS 8 0
law 4031
refl 3939
law 4033
subst 4030 3387 12 4032 4034
subst 3979 3980 3941 4028 4035
intro 4036
gen 4037
mp 3944 3977 4038
gen 4039
gen 4040
mp 75 3938 4041
intro 4042
* 8 147
* 147 8
= 4044 4045
imp 65 4046
all 4047
* 0 1
= 4049 51
ind 65
= 3946 0
= 0 327
refl 51
law 4054
subst 4053 51 1 1015 4055
mul0 0
law 4057
subst 4052 1 51 4056 4058
mp 4050 4051 4059
* 20 9
= 4061 0
+ 59 8
+ 69 20
= 4064 0
+ 64 8
* 9 20
= 0 4067
spec 62 0 234
spec 61 8 4069
refl 4045
law 4071
subst 4068 4045 4066 4070 4072
= 4064 45
refl 4063
law 4075
subst 4074 59 64 234 4076
subst 4065 4066 4045 4073 4077
mulS 8 0
law 4079
subst 4062 4063 4045 4078 4080
intro 4081
gen 4082
mp 4048 4060 4083
gen 4084
mp 67 4043 4085
intro 4086
* 9 147
+ 4044 147
= 4088 4089
imp 61 4090
all 4091
* 147 1
+ 4049 1
= 4093 4094
ind 61
* 9 1
= 4097 0
+ 3946 1
= 0 4099
add0 4049
law 4101
refl 4094
law 4103
subst 4100 4094 4049 4102 4104
= 0 3946
refl 4049
law 4107
subst 4106 4049 1 4058 4108
subst 1981 4049 4094 4105 4109
mul0 147
law 4111
subst 4098 1 4094 4110 4112
mp 4095 4096 4113
* 130 9
= 4115 0
+ 58 9
* 130 8
+ 4118 130
= 4119 0
+ 60 9
+ 69 8
+ 4122 130
= 4123 0
+ 60 8
s 4125
+ 4122 20
s 4127
= 4128 0
+ 4063 0
s 4130
+ 4064 8
s 4132
= 4133 0
+ 4063 147
+ 4064 9
= 4136 3389
= 0 4061
refl 4044
law 4139
subst 4138 4044 4063 4080 4140
refl 4135
law 4142
subst 4137 4063 4044 4141 4143
= 0 4136
addS 4063 0
law 4146
subst 4145 4135 4131 4147 4143
subst 4134 4135 4089 4144 4148
= 4128 147
+ 4122 0
+ 3955 8
= 4151 4152
+ 3988 8
+ 4154 0
+ 3996 8
= 4155 4156
all 4157
spec 32 59 234
spec 4158 0 4159
spec 4153 8 4160
refl 4126
law 4162
subst 4150 4125 4130 4161 4163
subst 4129 4131 4089 4149 4164
addS 60 8
law 4166
subst 4124 4126 4089 4165 4167
= 4119 3393
refl 4117
law 4170
subst 4169 58 60 234 4171
subst 4120 4121 4089 4168 4172
mulS 9 0
law 4174
subst 4116 4117 4089 4173 4175
intro 4176
gen 4177
mp 4092 4114 4178
gen 4179
mp 63 4087 4180
intro 4181
* 54 147
= 4183 147
imp 56 4184
all 4185
* 54 1
= 4187 1
ind 56
mul0 54
law 4190
mp 4188 4189 4191
* 54 9
= 4193 0
+ 319 54
= 4195 0
s 701
+ 319 1
s 4198
= 4199 0
s 55
s 319
= 4202 147
refl 4201
law 4204
subst 4203 55 0 234 4205
= 4199 147
add0 55
law 4208
refl 4197
law 4210
subst 4207 701 55 4209 4211
subst 4200 4201 147 4206 4212
addS 55 1
law 4214
subst 4196 4197 147 4213 4215
mulS 54 0
law 4217
subst 4194 507 147 4216 4218
intro 4219
gen 4220
mp 4186 4192 4221
mp 57 4182 4222
intro 4223
* 1 147
= 4225 1
imp 52 4226
all 4227
* 1 1
= 4229 1
ind 52
mul0 1
law 4232
mp 4230 4231 4233
* 1 9
= 4235 0
+ 327 1
= 4237 0
add0 51
law 4239
subst 4238 51 1 234 4240
mulS 1 0
law 4242
subst 4236 846 1 4241 4243
intro 4244
gen 4245
mp 4228 4234 4246
mp 53 4224 4247
intro 4248
= 97 28
= 96 20
imp 4250 4251
= 112 11
imp 4253 1566
all 4254
spec 43 20 234
spec 4255 8 4256
spec 4252 0 4257
= 119 0
= 3496 0
spec 17 8 3058
subst 4260 16 11 4261 234
subst 4259 45 11 4262 3539
mp 39 4258 4263
intro 4264
gen 4265
gen 4266
gen 4267
mp 50 4249 4268
intro 4269
+ 20 147
= 4271 3387
imp 4272 40
imp 41 4273
all 4274
= 1125 2
imp 4276 88
ind 41
subst 3880 2 0 933 234
subst 183 1125 0 4279 3404
intro 4280
mp 4277 4278 4281
= 3491 12
inj 28 11
law 4284
+ 96 9
= 4286 0
subst 4287 3387 12 4032 234
= 0 4286
addS 20 0
law 4290
refl 4271
law 4292
subst 4289 4271 3491 4291 4293
subst 3494 4271 12 4288 4294
mp 4283 4285 4295
mp 39 234 4296
intro 4297
intro 4298
gen 4299
mp 4275 4282 4300
gen 4301
gen 4302
mp 44 4270 4303
intro 4304
+ 96 21
= 4306 0
+ 1730 0
+ 1723 0
+ 20 97
= 4309 4310
spec 3671 20 3672
spec 4311 0 4312
= 253 16
spec 3507 8 3508
refl 22
law 4316
subst 4314 21 1730 4315 4317
subst 1335 4308 34 4313 4318
= 0 253
+ 184 0
+ 96 28
= 4321 4322
= 3808 3714
all 4324
spec 26 20 234
spec 4325 8 4326
spec 4323 0 4327
subst 4320 22 23 4328 4317
subst 4307 22 34 4319 4329
gen 4330
gen 4331
gen 4332
mp 38 4305 4333
intro 4334
+ 20 16
+ 119 20
= 0 4337
spec 4325 0 4326
spec 3670 8 4339
refl 29
law 4341
subst 4338 29 4336 4340 4342
= 4306 97
refl 23
law 4345
subst 4344 11 16 3413 4346
subst 4307 4336 29 4343 4347
subst 1335 23 29 4348 4328
gen 4349
gen 4350
gen 4351
mp 33 4335 4352
intro 4353
+ 21 147
+ 20 3387
= 4355 4356
imp 24 4357
all 4358
+ 11 1
+ 8 2
= 4360 4361
ind 24
+ 21 1
= 4364 0
= 21 28
= 0 1125
refl 2
law 4368
subst 4367 2 0 933 4369
refl 11
law 4371
subst 4366 0 2 4370 4372
add0 11
law 4374
subst 4365 11 4361 4373 4375
mp 4362 4363 4376
+ 184 9
= 4378 0
s 23
s 4306
= 4381 0
+ 20 12
+ 96 2693
= 4384 97
= 0 1775
subst 4386 3387 12 4032 3460
refl 4383
law 4388
subst 4385 12 3387 4387 4389
= 0 4384
addS 20 11
law 4392
subst 4391 4383 4380 4393 4389
subst 4382 4383 4356 4390 4394
= 254 147
refl 310
law 4397
subst 4396 22 23 234 4398
subst 1268 4380 4356 4395 4399
addS 21 0
law 4401
subst 4379 310 4356 4400 4402
intro 4403
gen 4404
mp 4359 4377 4405
gen 4406
gen 4407
mp 27 4354 4408
intro 4409
+ 147 8
= 3387 4411
imp 17 4412
all 4413
= 2 5
ind 17
= 0 1119
refl 5
law 4418
subst 4417 5 0 3043 4419
subst 3878 0 5 4420 933
mp 4415 4416 4421
= 2693 0
s 16
= 0 2692
spec 14 0 234
spec 13 8 4426
refl 4411
law 4428
subst 4425 4411 4424 4427 4429
= 2693 147
refl 12
law 4432
subst 4431 11 16 234 4433
subst 4423 4424 4411 4430 4434
subst 3400 12 4411 4435 4032
intro 4436
gen 4437
mp 4414 4422 4438
gen 4439
mp 19 4410 4440
intro 4441
+ 9 147
s 3387
= 4443 4444
imp 13 4445
all 4446
+ 147 1
= 4448 3063
ind 13
+ 9 1
= 4451 0
subst 3354 0 2 4370 3376
add0 147
law 4454
subst 4452 147 3063 4453 4455
mp 4449 4450 4456
+ 130 9
= 4458 0
s 10
s 2284
= 4461 0
s 12
s 2693
= 4464 147
refl 4463
law 4466
subst 4465 12 3387 4387 4467
= 4461 147
refl 4460
law 4470
subst 4469 10 12 234 4471
subst 4462 4463 4444 4468 4472
addS 9 0
law 4474
subst 4459 4460 4444 4473 4475
intro 4476
gen 4477
mp 4447 4457 4478
gen 4479
mp 15 4442 4480
intro 4481
+ 1 147
= 4483 147
imp 6 4484
all 4485
ind 6
mp 645 4487 939
+ 1 9
= 4489 0
s 5
s 1119
= 4492 147
refl 4491
law 4494
subst 4493 5 0 234 4495
addS 1 0
law 4497
subst 4490 4491 147 4496 4498
intro 4499
gen 4500
mp 4486 4488 4501
mp 7 4482 4502
intro 4503
gen 933
mp 4 4504 4505"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))) :=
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
