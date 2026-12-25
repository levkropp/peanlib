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
s 4
+ 24 2
= 25 10
imp 26 6
all 27
imp 28 6
= 25 1
imp 30 6
all 31
imp 32 6
imp 29 33
imp 33 29
imp 35 6
imp 34 36
imp 37 6
imp 23 38
all 39
all 40
all 41"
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
s 96
+ 224 0
= 225 130
imp 226 83
all 227
imp 228 83
= 225 8
imp 230 83
all 231
imp 232 83
imp 229 233
imp 233 229
hyp
= 131 96
imp 237 83
all 238
imp 239 83
= 0 8
imp 240 241
= 0 9
imp 101 243
imp 240 83
imp 233 83
= 10 224
imp 247 83
all 248
imp 249 83
imp 246 250
spec 176 9 236
spec 251 20 252
+ 20 96
s 254
+ 255 0
= 256 254
imp 257 83
all 258
imp 259 83
+ 8 20
spec 143 261 236
+ 96 130
+ 263 0
= 264 254
imp 265 83
all 266
imp 267 83
= 256 263
imp 269 83
all 270
imp 271 83
+ 96 111
s 273
+ 274 0
+ 111 224
= 275 276
imp 277 83
all 278
imp 279 83
+ 276 0
= 281 8
imp 282 83
all 283
imp 284 83
= 275 8
imp 286 83
all 287
imp 288 83
imp 285 289
imp 280 290
+ 111 203
s 292
+ 293 0
= 294 20
imp 295 83
all 296
imp 297 83
= 294 8
imp 299 83
all 300
imp 301 83
imp 92 302
imp 298 303
all 304
+ 20 9
s 261
spec 109 307 236
spec 305 306 308
spec 291 261 309
+ 307 1
= 311 306
spec 270 1 236
+ 255 1
= 314 0
* 54 8
* 54 20
+ 317 54
+ 316 318
+ 51 319
= 0 263
= 263 0
* 1 8
+ 317 1
+ 323 324
+ 51 325
+ 195 54
+ 316 327
+ 51 328
+ 326 329
+ 325 328
= 331 319
+ 1 1
= 333 1
* 54 96
+ 335 1
+ 195 336
* 1 96
+ 338 54
+ 317 339
+ 337 340
+ 335 54
+ 317 342
= 341 343
+ 51 337
+ 51 340
+ 345 346
+ 51 343
= 347 348
imp 344 349
imp 334 350
* 54 111
+ 352 1
+ 338 353
* 1 111
+ 355 54
+ 335 356
+ 354 357
= 358 8
+ 51 354
+ 51 357
+ 360 361
+ 51 8
= 362 363
imp 359 364
imp 334 365
all 366
= 333 20
* 54 203
+ 369 1
+ 355 370
* 1 203
+ 372 54
+ 352 373
+ 371 374
= 375 8
+ 51 371
+ 51 374
+ 377 378
= 379 213
imp 376 380
imp 368 381
all 382
all 383
* 54 202
+ 385 1
+ 372 386
+ 387 96
= 388 8
+ 51 387
+ 51 96
+ 390 391
= 392 213
imp 389 393
imp 368 394
all 395
all 396
all 397
+ 51 111
+ 399 391
= 400 213
imp 207 401
imp 368 402
all 403
all 404
all 405
all 406
+ 1 203
= 408 20
+ 399 211
= 410 213
imp 207 411
imp 409 412
all 413
all 414
all 415
all 416
all 417
spec 222 1 236
spec 418 1 419
spec 407 325 420
spec 398 328 421
spec 384 1 422
spec 367 319 423
spec 351 0 424
spec 3 1 236
mp 334 425 426
+ 324 327
= 428 318
+ 1 54
= 430 54
+ 336 339
= 432 342
+ 51 336
+ 55 339
+ 434 435
+ 55 342
= 436 437
imp 433 438
imp 431 439
+ 353 356
= 441 8
+ 51 353
+ 55 356
+ 443 444
+ 55 8
= 445 446
imp 442 447
imp 431 448
all 449
= 430 20
+ 370 373
= 452 8
+ 51 370
+ 55 373
+ 454 455
= 456 213
imp 453 457
imp 451 458
all 459
all 460
+ 386 96
= 462 8
+ 51 386
+ 55 96
+ 464 465
= 466 213
imp 463 467
imp 451 468
all 469
all 470
all 471
+ 399 465
= 473 213
imp 207 474
imp 451 475
all 476
all 477
all 478
all 479
spec 418 54 419
spec 480 324 481
spec 472 327 482
spec 461 54 483
spec 450 318 484
spec 440 8 485
spec 6 54 236
mp 431 486 487
+ 54 1
= 489 54
+ 55 1
+ 51 54
+ 491 492
+ 55 54
= 493 494
imp 431 495
imp 490 496
= 430 8
= 493 446
imp 498 499
imp 490 500
all 501
= 489 20
= 493 213
imp 498 504
imp 503 505
all 506
all 507
+ 1 96
= 509 8
+ 491 391
= 511 213
imp 510 512
imp 503 513
all 514
all 515
all 516
+ 55 111
+ 518 391
= 519 213
imp 207 520
imp 503 521
all 522
all 523
all 524
all 525
+ 54 203
= 527 20
+ 518 211
= 529 213
imp 207 530
imp 528 531
all 532
all 533
all 534
all 535
all 536
spec 222 54 236
spec 537 1 538
spec 526 1 539
spec 517 54 540
spec 508 54 541
spec 502 54 542
spec 497 20 543
spec 3 54 236
mp 490 544 545
mp 431 546 487
mp 429 488 547
mp 332 427 548
= 9 329
= 20 326
+ 323 337
= 96 552
= 130 0
+ 552 0
= 263 555
imp 554 556
imp 553 557
= 111 8
= 224 0
= 276 11
imp 560 561
imp 559 562
all 563
= 203 8
+ 203 20
= 566 11
imp 183 567
imp 565 568
all 569
all 570
spec 190 20 236
spec 571 9 572
spec 564 326 573
spec 558 329 574
= 0 552
= 552 0
+ 1 20
spec 6 20 236
+ 1 325
+ 1 337
= 581 5
= 337 0
+ 1 324
+ 1 336
= 585 5
= 336 0
+ 20 1
add0 20
law 589
= 336 2
spec 56 20 236
refl 324
law 593
subst 591 317 20 592 594
subst 587 588 20 590 595
refl 584
law 597
subst 586 324 20 596 598
+ 0 336
= 337 600
spec 52 8 236
refl 325
law 603
subst 601 323 1 602 604
subst 583 584 578 599 605
subst 583 578 20 579 606
refl 580
law 608
subst 582 325 20 607 609
+ 0 337
= 552 611
spec 52 0 236
refl 326
law 614
subst 612 51 1 613 615
subst 577 580 578 610 616
subst 577 578 20 579 617
subst 576 326 20 618 615
mp 551 575 619
+ 54 8
+ 54 20
= 622 0
+ 323 327
+ 51 624
+ 195 1
+ 316 626
+ 51 627
+ 625 628
+ 624 627
= 630 328
+ 195 339
+ 338 1
+ 317 633
+ 632 634
= 635 340
+ 51 632
+ 51 634
+ 637 638
= 639 346
imp 636 640
imp 334 641
+ 338 356
+ 355 1
+ 335 644
+ 643 645
= 646 8
+ 51 643
+ 51 645
+ 648 649
= 650 363
imp 647 651
imp 334 652
all 653
+ 355 373
+ 372 1
+ 352 656
+ 655 657
= 658 8
+ 51 655
+ 51 657
+ 660 661
= 662 213
imp 659 663
imp 368 664
all 665
all 666
* 1 202
+ 668 54
+ 372 669
+ 670 96
= 671 8
+ 51 670
+ 673 391
= 674 213
imp 672 675
imp 368 676
all 677
all 678
all 679
spec 407 624 420
spec 680 627 681
spec 667 1 682
spec 654 328 683
spec 642 0 684
mp 334 685 426
+ 327 626
= 687 327
+ 339 633
= 689 339
+ 51 339
+ 55 633
+ 691 692
= 693 435
imp 690 694
imp 431 695
+ 356 644
= 697 8
+ 51 356
+ 55 644
+ 699 700
= 701 446
imp 698 702
imp 431 703
all 704
+ 373 656
= 706 8
+ 51 373
+ 55 656
+ 708 709
= 710 213
imp 707 711
imp 451 712
all 713
all 714
+ 669 96
= 716 8
+ 51 669
+ 718 465
= 719 213
imp 717 720
imp 451 721
all 722
all 723
all 724
spec 480 327 481
spec 725 626 726
spec 715 54 727
spec 705 327 728
spec 696 8 729
mp 431 730 487
+ 51 1
+ 492 732
= 733 492
imp 490 734
imp 334 735
= 489 8
= 733 363
imp 737 738
imp 334 739
all 740
= 733 213
imp 737 742
imp 368 743
all 744
all 745
+ 54 96
= 747 8
+ 492 391
= 749 213
imp 748 750
imp 368 751
all 752
all 753
all 754
spec 407 54 420
spec 755 1 756
spec 746 1 757
spec 741 54 758
spec 736 20 759
mp 334 760 426
mp 490 761 545
mp 688 731 762
mp 631 686 763
= 8 628
= 54 625
+ 323 632
= 54 767
+ 767 0
= 622 769
imp 183 770
imp 768 771
= 54 8
= 96 0
= 747 11
imp 774 775
imp 773 776
all 777
= 622 11
imp 183 779
imp 773 780
all 781
all 782
spec 190 54 236
spec 783 8 784
spec 778 625 785
spec 772 628 786
= 54 624
= 54 0
+ 323 0
= 54 790
imp 789 791
spec 200 0 236
spec 199 54 793
spec 792 624 794
= 54 327
= 54 196
imp 789 797
+ 338 0
= 8 799
imp 88 800
all 801
spec 200 8 236
spec 802 54 803
spec 798 327 804
= 54 54
= 54 799
imp 789 807
+ 355 0
= 8 809
imp 88 810
all 811
spec 200 20 236
spec 812 54 813
spec 808 54 814
refl 54
law 816
mp 806 815 817
mp 796 805 818
mp 788 795 819
mp 766 787 820
+ 323 634
= 0 822
= 822 0
+ 1 8
spec 6 8 236
+ 1 627
+ 1 634
= 828 5
= 634 0
+ 8 1
add0 8
law 832
+ 8 626
+ 20 633
= 835 28
= 633 0
add0 1
law 838
= 633 2
spec 52 20 236
refl 626
law 842
subst 840 195 1 841 843
subst 837 333 1 839 844
refl 834
law 846
subst 836 626 1 845 847
+ 0 633
= 634 849
spec 56 8 236
refl 627
law 852
subst 850 316 8 851 853
subst 830 834 831 848 854
subst 830 831 8 833 855
refl 827
law 857
subst 829 627 8 856 858
+ 0 634
= 822 860
refl 628
law 862
subst 861 51 1 613 863
subst 824 827 825 859 864
subst 824 825 8 826 865
subst 823 628 8 866 863
mp 765 821 867
subst 623 629 329 764 868
spec 193 8 236
subst 554 621 329 869 870
mp 550 620 871
subst 322 330 320 549 872
refl 306
law 874
subst 321 306 320 873 875
+ 323 626
+ 51 877
+ 320 878
+ 319 877
= 880 319
+ 195 633
+ 343 882
= 883 343
+ 51 882
+ 348 885
= 886 348
imp 884 887
imp 334 888
+ 352 54
+ 335 890
+ 338 644
+ 891 892
= 893 8
+ 51 891
+ 51 892
+ 895 896
= 897 363
imp 894 898
imp 334 899
all 900
+ 369 54
+ 352 902
+ 355 656
+ 903 904
= 905 8
+ 51 903
+ 51 904
+ 907 908
= 909 213
imp 906 910
imp 368 911
all 912
all 913
+ 385 54
+ 369 915
+ 916 96
= 917 8
+ 51 916
+ 919 391
= 920 213
imp 918 921
imp 368 922
all 923
all 924
all 925
spec 407 319 420
spec 926 877 927
spec 914 1 928
spec 901 319 929
spec 889 0 930
mp 334 931 426
+ 318 626
= 933 318
+ 342 633
= 935 342
+ 51 633
+ 437 937
= 938 437
imp 936 939
imp 490 940
+ 890 644
= 942 8
+ 55 890
+ 51 644
+ 944 945
= 946 446
imp 943 947
imp 490 948
all 949
+ 902 656
= 951 8
+ 55 902
+ 51 656
+ 953 954
= 955 213
imp 952 956
imp 503 957
all 958
all 959
+ 915 96
= 961 8
+ 55 915
+ 963 391
= 964 213
imp 962 965
imp 503 966
all 967
all 968
all 969
spec 526 318 539
spec 970 626 971
spec 960 54 972
spec 950 318 973
spec 941 8 974
mp 490 975 545
+ 494 732
= 977 494
imp 490 978
imp 490 979
= 977 446
imp 737 981
imp 490 982
all 983
= 977 213
imp 737 985
imp 503 986
all 987
all 988
+ 494 391
= 990 213
imp 748 991
imp 503 992
all 993
all 994
all 995
spec 526 54 539
spec 996 1 997
spec 989 54 998
spec 984 54 999
spec 980 20 1000
mp 490 1001 545
mp 490 1002 545
mp 934 976 1003
mp 881 932 1004
= 1 878
= 307 320
+ 323 343
= 255 1008
= 1 0
+ 1008 0
= 314 1011
imp 1010 1012
imp 1009 1013
= 274 8
+ 274 1
= 1016 11
imp 1010 1017
imp 1015 1018
all 1019
= 293 8
+ 293 20
= 1022 11
imp 183 1023
imp 1021 1024
all 1025
all 1026
spec 190 307 236
spec 1027 1 1028
spec 1020 320 1029
spec 1014 878 1030
= 255 0
+ 54 261
+ 54 254
= 1034 0
+ 316 324
+ 51 1036
+ 625 1037
+ 624 1036
= 1039 319
+ 317 336
+ 632 1041
= 1042 343
+ 51 1041
+ 637 1044
= 1045 348
imp 1043 1046
imp 334 1047
+ 335 353
+ 643 1049
= 1050 8
+ 51 1049
+ 648 1052
= 1053 363
imp 1051 1054
imp 334 1055
all 1056
+ 352 370
+ 655 1058
= 1059 8
+ 51 1058
+ 660 1061
= 1062 213
imp 1060 1063
imp 368 1064
all 1065
all 1066
spec 680 1036 681
spec 1067 1 1068
spec 1057 319 1069
spec 1048 0 1070
mp 334 1071 426
+ 327 324
= 1073 318
+ 339 336
= 1075 342
+ 55 336
+ 691 1077
= 1078 437
imp 1076 1079
imp 431 1080
+ 356 353
= 1082 8
+ 55 353
+ 699 1084
= 1085 446
imp 1083 1086
imp 431 1087
all 1088
+ 373 370
= 1090 8
+ 55 370
+ 708 1092
= 1093 213
imp 1091 1094
imp 451 1095
all 1096
all 1097
spec 725 324 726
spec 1098 54 1099
spec 1089 318 1100
spec 1081 8 1101
mp 431 1102 487
+ 492 491
= 1104 494
imp 490 1105
imp 431 1106
= 1104 446
imp 737 1108
imp 431 1109
all 1110
= 1104 213
imp 737 1112
imp 451 1113
all 1114
all 1115
+ 492 465
= 1117 213
imp 748 1118
imp 451 1119
all 1120
all 1121
all 1122
spec 480 54 481
spec 1123 1 1124
spec 1116 54 1125
spec 1111 54 1126
spec 1107 20 1127
mp 431 1128 487
mp 490 1129 545
mp 1074 1103 1130
mp 1040 1072 1131
= 261 1037
= 254 0
= 1034 769
imp 1134 1135
imp 768 1136
= 273 0
+ 54 273
= 1139 11
imp 1138 1140
imp 773 1141
all 1142
spec 783 261 784
spec 1143 625 1144
spec 1137 1037 1145
mp 766 1146 820
+ 628 326
+ 627 325
= 1149 1036
+ 634 337
= 1151 1041
+ 638 345
= 1153 1044
imp 1152 1154
imp 334 1155
+ 645 354
= 1157 8
+ 649 360
= 1159 363
imp 1158 1160
imp 334 1161
all 1162
+ 657 371
= 1164 8
+ 661 377
= 1166 213
imp 1165 1167
imp 368 1168
all 1169
all 1170
+ 668 1
+ 369 1172
+ 1173 96
= 1174 8
+ 51 1173
+ 1176 391
= 1177 213
imp 1175 1178
imp 368 1179
all 1180
all 1181
all 1182
spec 407 627 420
spec 1183 325 1184
spec 1171 1 1185
spec 1163 1036 1186
spec 1156 0 1187
mp 334 1188 426
+ 626 324
= 1190 324
+ 633 336
= 1192 336
+ 692 434
= 1194 1077
imp 1193 1195
imp 490 1196
+ 644 353
= 1198 8
+ 700 443
= 1200 446
imp 1199 1201
imp 490 1202
all 1203
+ 656 370
= 1205 8
+ 709 454
= 1207 213
imp 1206 1208
imp 503 1209
all 1210
all 1211
+ 1172 96
= 1213 8
+ 55 1172
+ 1215 391
= 1216 213
imp 1214 1217
imp 503 1218
all 1219
all 1220
all 1221
spec 526 626 539
spec 1222 324 1223
spec 1212 54 1224
spec 1204 324 1225
spec 1197 8 1226
mp 490 1227 545
+ 732 491
= 1229 491
imp 334 1230
imp 431 1231
= 333 8
= 1229 446
imp 1233 1234
imp 431 1235
all 1236
= 1229 213
imp 1233 1238
imp 451 1239
all 1240
all 1241
+ 732 465
= 1243 213
imp 510 1244
imp 451 1245
all 1246
all 1247
all 1248
spec 480 1 481
spec 1249 1 1250
spec 1242 54 1251
spec 1237 1 1252
spec 1232 20 1253
mp 431 1254 487
mp 334 1255 426
mp 1191 1228 1256
mp 1150 1189 1257
= 20 822
+ 822 0
= 254 1260
imp 774 1261
imp 1259 1262
= 111 0
= 273 11
imp 1264 1265
imp 182 1266
all 1267
= 117 11
imp 183 1269
imp 559 1270
all 1271
all 1272
spec 190 8 236
spec 1273 20 1274
spec 1268 628 1275
spec 1263 326 1276
mp 765 1277 867
mp 551 1278 619
subst 1134 1148 1037 1258 1279
mp 1133 1147 1280
subst 1035 1038 320 1132 1281
spec 193 261 236
subst 1032 1033 320 1282 1283
mp 1007 1031 1284
= 1 877
= 1 790
imp 1010 1287
spec 199 1 793
spec 1288 877 1289
= 1 626
= 1 196
imp 1010 1292
spec 802 1 803
spec 1293 626 1294
= 1 1
= 1 799
imp 1010 1297
spec 812 1 813
spec 1298 1 1299
refl 1
law 1301
mp 1296 1300 1302
mp 1291 1295 1303
mp 1286 1290 1304
mp 1006 1285 1305
subst 315 879 320 1005 1306
subst 315 320 306 876 1307
mp 312 313 1308
intro 1309
mp 272 310 1310
= 281 119
imp 1312 83
all 1313
imp 1314 83
imp 233 1315
imp 116 1316
+ 203 0
= 1318 111
imp 1319 83
all 1320
imp 1321 83
+ 566 0
+ 111 8
= 1323 1324
imp 1325 83
all 1326
imp 1327 83
imp 92 1328
imp 1322 1329
all 1330
+ 202 0
= 1332 96
imp 1333 83
all 1334
imp 1335 83
+ 202 20
+ 1337 0
= 1338 119
imp 1339 83
all 1340
imp 1341 83
imp 92 1342
imp 1336 1343
all 1344
all 1345
spec 128 20 236
spec 1346 8 1347
spec 1331 9 1348
spec 1317 20 1349
mp 101 1350 236
mp 240 1351 236
mp 268 1311 1352
mp 260 262 1353
intro 1354
mp 245 253 1355
intro 1356
= 11 96
imp 1358 83
all 1359
imp 1360 83
imp 246 1361
spec 180 8 236
spec 1362 20 1363
mp 245 1364 236
mp 101 1357 1365
mp 229 236 1366
intro 1367
+ 8 96
+ 1369 20
s 1370
+ 1371 0
= 1372 1370
imp 1373 83
all 1374
imp 1375 83
+ 45 8
spec 143 1377 236
+ 224 130
+ 1379 8
+ 1380 0
= 1381 1370
imp 1382 83
all 1383
imp 1384 83
= 1372 1380
imp 1386 83
all 1387
imp 1388 83
+ 20 111
+ 1390 96
s 1391
+ 1392 0
s 111
+ 1394 224
+ 1395 20
= 1393 1396
imp 1397 83
all 1398
imp 1399 83
+ 1396 0
= 1401 8
imp 1402 83
all 1403
imp 1404 83
= 1393 8
imp 1406 83
all 1407
imp 1408 83
imp 1405 1409
imp 1400 1410
+ 96 203
+ 1412 111
s 1413
+ 1414 0
= 1415 20
imp 1416 83
all 1417
imp 1418 83
= 1415 8
imp 1420 83
all 1421
imp 1422 83
imp 92 1423
imp 1419 1424
all 1425
+ 130 9
+ 1427 0
s 1377
spec 109 1429 236
spec 1426 1428 1430
spec 1411 1377 1431
+ 1429 54
= 1433 1428
spec 1387 54 236
+ 1371 54
= 1436 0
s 54
+ 317 1438
+ 316 1439
+ 55 1440
= 0 1380
= 1380 0
+ 51 1440
+ 55 877
+ 1444 1445
+ 1440 877
= 1447 1440
+ 335 1438
+ 317 1449
+ 1450 882
= 1451 1450
+ 51 1450
+ 55 882
+ 1453 1454
+ 55 1450
= 1455 1456
imp 1452 1457
imp 431 1458
+ 352 1438
+ 335 1460
+ 1461 892
= 1462 8
+ 51 1461
+ 55 892
+ 1464 1465
= 1466 446
imp 1463 1467
imp 431 1468
all 1469
+ 369 1438
+ 352 1471
+ 1472 904
= 1473 8
+ 51 1472
+ 55 904
+ 1475 1476
= 1477 213
imp 1474 1478
imp 451 1479
all 1480
all 1481
+ 385 1438
+ 369 1483
+ 1484 96
= 1485 8
+ 51 1484
+ 1487 465
= 1488 213
imp 1486 1489
imp 451 1490
all 1491
all 1492
all 1493
spec 480 1440 481
spec 1494 877 1495
spec 1482 54 1496
spec 1470 1440 1497
spec 1459 0 1498
mp 431 1499 487
+ 1439 626
= 1501 1439
+ 1449 633
= 1503 1449
+ 55 1449
+ 1505 937
= 1506 1505
imp 1504 1507
imp 490 1508
+ 1460 644
= 1510 8
+ 55 1460
+ 1512 945
= 1513 446
imp 1511 1514
imp 490 1515
all 1516
+ 1471 656
= 1518 8
+ 55 1471
+ 1520 954
= 1521 213
imp 1519 1522
imp 503 1523
all 1524
all 1525
+ 1483 96
= 1527 8
+ 55 1483
+ 1529 391
= 1530 213
imp 1528 1531
imp 503 1532
all 1533
all 1534
all 1535
spec 526 1439 539
spec 1536 626 1537
spec 1526 54 1538
spec 1517 1439 1539
spec 1509 8 1540
mp 490 1541 545
+ 1438 1
= 1543 1438
+ 55 1438
+ 1545 732
= 1546 1545
imp 1544 1547
imp 490 1548
= 1543 8
= 1546 446
imp 1550 1551
imp 490 1552
all 1553
= 1546 213
imp 1550 1555
imp 503 1556
all 1557
all 1558
+ 1438 96
= 1560 8
+ 1545 391
= 1562 213
imp 1561 1563
imp 503 1564
all 1565
all 1566
all 1567
spec 526 1438 539
spec 1568 1 1569
spec 1559 54 1570
spec 1554 1438 1571
spec 1549 20 1572
mp 490 1573 545
spec 3 1438 236
mp 1544 1574 1575
mp 1502 1542 1576
mp 1448 1500 1577
= 0 1445
= 1427 1444
+ 323 1450
= 1379 1581
+ 1581 0
= 1380 1583
imp 88 1584
imp 1582 1585
= 1395 8
= 1396 11
imp 183 1588
imp 1587 1589
all 1590
s 203
+ 1592 1394
= 1593 8
+ 1593 20
= 1595 11
imp 183 1596
imp 1594 1597
all 1598
all 1599
spec 190 1427 236
spec 1600 0 1601
spec 1591 1444 1602
spec 1586 1445 1603
= 1379 0
+ 323 318
+ 51 1606
+ 1607 329
+ 1606 328
= 1609 1440
+ 195 342
+ 1611 340
= 1612 1450
+ 51 1611
+ 1614 346
= 1615 1453
imp 1613 1616
imp 334 1617
+ 338 890
+ 1619 357
= 1620 8
+ 51 1619
+ 1622 361
= 1623 363
imp 1621 1624
imp 334 1625
all 1626
+ 355 902
+ 1628 374
= 1629 8
+ 51 1628
+ 1631 378
= 1632 213
imp 1630 1633
imp 368 1634
all 1635
all 1636
+ 372 915
+ 1638 96
= 1639 8
+ 51 1638
+ 1641 391
= 1642 213
imp 1640 1643
imp 368 1644
all 1645
all 1646
all 1647
spec 407 1606 420
spec 1648 328 1649
spec 1637 1 1650
spec 1627 1440 1651
spec 1618 0 1652
mp 334 1653 426
+ 318 327
= 1655 1439
+ 342 339
= 1657 1449
+ 51 342
+ 1659 435
= 1660 1505
imp 1658 1661
imp 431 1662
+ 890 356
= 1664 8
+ 51 890
+ 1666 444
= 1667 446
imp 1665 1668
imp 431 1669
all 1670
+ 902 373
= 1672 8
+ 51 902
+ 1674 455
= 1675 213
imp 1673 1676
imp 451 1677
all 1678
all 1679
+ 51 915
+ 1681 465
= 1682 213
imp 962 1683
imp 451 1684
all 1685
all 1686
all 1687
spec 480 318 481
spec 1688 327 1689
spec 1680 54 1690
spec 1671 1439 1691
spec 1663 8 1692
mp 431 1693 487
+ 54 54
= 1695 1438
+ 494 492
= 1697 1545
imp 1696 1698
imp 490 1699
= 1695 8
= 1697 446
imp 1701 1702
imp 490 1703
all 1704
= 1697 213
imp 1701 1706
imp 503 1707
all 1708
all 1709
spec 996 54 997
spec 1710 54 1711
spec 1705 1438 1712
spec 1700 20 1713
mp 490 1714 545
= 1695 0
s 489
= 1717 147
refl 1717
law 1719
subst 1718 489 54 545 1720
addS 54 1
law 1722
subst 1716 1717 1438 1721 1723
mp 1696 1715 1724
mp 1656 1694 1725
mp 1610 1654 1726
= 130 1607
+ 323 1611
= 224 1729
+ 1729 0
= 1379 1731
imp 554 1732
imp 1730 1733
= 1394 8
= 1395 11
imp 560 1736
imp 1735 1737
all 1738
= 1592 8
+ 1592 20
= 1741 11
imp 183 1742
imp 1740 1743
all 1744
all 1745
spec 190 130 236
spec 1746 9 1747
spec 1739 1607 1748
spec 1734 329 1749
= 747 0
+ 625 326
+ 624 325
= 1753 1606
+ 632 337
= 1755 1611
+ 637 345
= 1757 1614
imp 1756 1758
imp 334 1759
+ 643 354
= 1761 8
+ 648 360
= 1763 363
imp 1762 1764
imp 334 1765
all 1766
+ 655 371
= 1768 8
+ 660 377
= 1770 213
imp 1769 1771
imp 368 1772
all 1773
all 1774
spec 680 325 681
spec 1775 1 1776
spec 1767 1606 1777
spec 1760 0 1778
mp 334 1779 426
+ 691 434
= 1781 1659
imp 1076 1782
imp 334 1783
+ 699 443
= 1785 363
imp 1083 1786
imp 334 1787
all 1788
+ 708 454
= 1790 213
imp 1091 1791
imp 368 1792
all 1793
all 1794
+ 718 391
= 1796 213
imp 717 1797
imp 368 1798
all 1799
all 1800
all 1801
spec 407 327 420
spec 1802 324 1803
spec 1795 1 1804
spec 1789 318 1805
spec 1784 8 1806
mp 334 1807 426
mp 1074 1808 1130
mp 1754 1780 1809
= 747 769
imp 774 1811
imp 768 1812
+ 54 111
= 1814 11
imp 1264 1815
imp 773 1816
all 1817
spec 783 20 784
spec 1818 625 1819
spec 1813 326 1820
mp 766 1821 820
mp 551 1822 619
subst 1751 1752 1607 1810 1823
spec 193 20 236
subst 560 622 1607 1824 1825
mp 1728 1750 1826
mp 550 1827 871
subst 1605 1608 1444 1727 1828
mp 1580 1604 1829
+ 316 882
= 0 1831
= 1831 0
add0 0
law 1834
+ 0 877
+ 8 882
= 1837 11
= 882 0
+ 1 626
+ 1 633
= 1841 5
refl 1840
law 1843
subst 1842 626 1 845 1844
= 882 849
refl 877
law 1847
subst 1846 323 1 602 1848
subst 1839 1840 333 1845 1849
subst 1839 333 1 839 1850
refl 1836
law 1852
subst 1838 877 1 1851 1853
+ 0 882
= 1831 1855
spec 56 0 236
refl 1445
law 1858
subst 1856 55 0 1857 1859
subst 1833 1836 2 1854 1860
subst 1833 2 0 1835 1861
subst 1832 1445 0 1862 1859
mp 1579 1830 1863
subst 1443 1446 1441 1578 1864
refl 1428
law 1866
subst 1442 1428 1441 1865 1867
+ 55 319
+ 1869 625
+ 319 624
= 1871 1440
+ 343 632
= 1873 1450
+ 55 343
+ 1875 637
= 1876 1456
imp 1874 1877
imp 490 1878
+ 891 643
= 1880 8
+ 55 891
+ 1882 648
= 1883 446
imp 1881 1884
imp 490 1885
all 1886
+ 903 655
= 1888 8
+ 55 903
+ 1890 660
= 1891 213
imp 1889 1892
imp 503 1893
all 1894
all 1895
+ 55 916
+ 1897 391
= 1898 213
imp 918 1899
imp 503 1900
all 1901
all 1902
all 1903
spec 526 319 539
spec 1904 624 1905
spec 1896 54 1906
spec 1887 1440 1907
spec 1879 0 1908
mp 490 1909 545
+ 437 691
= 1911 1505
imp 1658 1912
imp 490 1913
+ 944 699
= 1915 446
imp 1665 1916
imp 490 1917
all 1918
+ 953 708
= 1920 213
imp 1673 1921
imp 503 1922
all 1923
all 1924
spec 970 327 971
spec 1925 54 1926
spec 1919 1439 1927
spec 1914 8 1928
mp 490 1929 545
mp 1656 1930 1725
mp 1872 1910 1931
= 1429 1869
+ 316 343
= 1371 1934
+ 1934 0
= 1436 1936
imp 789 1937
imp 1935 1938
= 1392 8
+ 1392 54
= 1941 11
imp 789 1942
imp 1940 1943
all 1944
= 1414 8
+ 1414 20
= 1947 11
imp 183 1948
imp 1946 1949
all 1950
all 1951
spec 190 1429 236
spec 1952 54 1953
spec 1945 1869 1954
spec 1939 625 1955
= 1371 0
+ 54 1377
+ 54 1370
= 1959 0
+ 55 1036
+ 625 1961
+ 55 1041
+ 637 1963
= 1964 1875
imp 1043 1965
imp 431 1966
+ 55 1049
+ 648 1968
= 1969 446
imp 1051 1970
imp 431 1971
all 1972
+ 55 1058
+ 660 1974
= 1975 213
imp 1060 1976
imp 451 1977
all 1978
all 1979
+ 673 465
= 1981 213
imp 672 1982
imp 451 1983
all 1984
all 1985
all 1986
spec 480 624 481
spec 1987 1036 1988
spec 1980 54 1989
spec 1973 319 1990
spec 1967 0 1991
mp 431 1992 487
mp 1040 1993 1131
= 1377 1961
= 1370 0
= 1959 769
imp 1996 1997
imp 768 1998
= 1391 0
+ 54 1391
= 2001 11
imp 2000 2002
imp 773 2003
all 2004
spec 783 1377 784
spec 2005 625 2006
spec 1999 1961 2007
mp 766 2008 820
+ 55 325
+ 2010 628
+ 325 627
= 2012 1036
+ 337 634
= 2014 1041
+ 55 337
+ 2016 638
= 2017 1963
imp 2015 2018
imp 490 2019
+ 354 645
= 2021 8
+ 55 354
+ 2023 649
= 2024 446
imp 2022 2025
imp 490 2026
all 2027
+ 371 657
= 2029 8
+ 55 371
+ 2031 661
= 2032 213
imp 2030 2033
imp 503 2034
all 2035
all 2036
+ 55 387
+ 2038 391
= 2039 213
imp 389 2040
imp 503 2041
all 2042
all 2043
all 2044
spec 526 325 539
spec 2045 627 2046
spec 2037 54 2047
spec 2028 1036 2048
spec 2020 0 2049
mp 490 2050 545
+ 324 626
= 2052 324
+ 336 633
= 2054 336
+ 434 692
= 2056 1077
imp 2055 2057
imp 431 2058
+ 353 644
= 2060 8
+ 443 700
= 2062 446
imp 2061 2063
imp 431 2064
all 2065
+ 370 656
= 2067 8
+ 454 709
= 2069 213
imp 2068 2070
imp 451 2071
all 2072
all 2073
spec 472 626 482
spec 2074 54 2075
spec 2066 324 2076
spec 2059 8 2077
mp 431 2078 487
+ 491 732
= 2080 491
imp 334 2081
imp 490 2082
= 2080 446
imp 1233 2084
imp 490 2085
all 2086
= 2080 213
imp 1233 2088
imp 503 2089
all 2090
all 2091
spec 517 1 540
spec 2092 54 2093
spec 2087 1 2094
spec 2083 20 2095
mp 490 2096 545
mp 334 2097 426
mp 2053 2079 2098
mp 2013 2051 2099
= 45 2010
+ 316 337
= 1369 2102
+ 2102 0
= 1370 2104
imp 183 2105
imp 2103 2106
= 1390 8
= 1391 11
imp 774 2109
imp 2108 2110
all 2111
= 1412 8
+ 1412 20
= 2114 11
imp 183 2115
imp 2113 2116
all 2117
all 2118
spec 190 45 236
spec 2119 8 2120
spec 2112 2010 2121
spec 2107 628 2122
= 1369 0
+ 1445 326
+ 877 325
= 2126 325
+ 882 337
= 2128 337
+ 1454 345
= 2130 2016
imp 2129 2131
imp 490 2132
+ 892 354
= 2134 8
+ 1465 360
= 2136 446
imp 2135 2137
imp 490 2138
all 2139
+ 904 371
= 2141 8
+ 1476 377
= 2143 213
imp 2142 2144
imp 503 2145
all 2146
all 2147
+ 372 1172
+ 2149 96
= 2150 8
+ 55 2149
+ 2152 391
= 2153 213
imp 2151 2154
imp 503 2155
all 2156
all 2157
all 2158
spec 526 877 539
spec 2159 325 2160
spec 2148 54 2161
spec 2140 325 2162
spec 2133 0 2163
mp 490 2164 545
+ 937 434
= 2166 434
imp 1193 2167
imp 334 2168
+ 945 443
= 2170 363
imp 1199 2171
imp 334 2172
all 2173
+ 954 454
= 2175 213
imp 1206 2176
imp 368 2177
all 2178
all 2179
+ 51 1172
+ 2181 391
= 2182 213
imp 1214 2183
imp 368 2184
all 2185
all 2186
all 2187
spec 407 626 420
spec 2188 324 2189
spec 2180 1 2190
spec 2174 324 2191
spec 2169 8 2192
mp 334 2193 426
mp 1191 2194 1256
mp 2127 2165 2195
= 8 1831
+ 1831 0
= 1369 2198
imp 774 2199
imp 2197 2200
= 1390 11
imp 1264 2202
imp 40 2203
all 2204
spec 190 0 236
spec 189 20 2206
spec 2205 1445 2207
spec 2201 326 2208
mp 1579 2209 1863
mp 551 2210 619
subst 2124 2125 2010 2196 2211
mp 2101 2123 2212
mp 765 2213 867
subst 1996 2011 1961 2100 2214
mp 1995 2009 2215
subst 1960 1962 1869 1994 2216
spec 193 1377 236
subst 1957 1958 1869 2217 2218
mp 1933 1956 2219
mp 766 2220 820
subst 1437 1870 1441 1932 2221
subst 1437 1441 1428 1868 2222
mp 1434 1435 2223
intro 2224
mp 1389 1432 2225
+ 1379 0
= 2227 1369
imp 2228 83
all 2229
imp 2230 83
+ 1395 0
= 2232 1390
imp 2233 83
all 2234
imp 2235 83
+ 1390 8
= 1401 2237
imp 2238 83
all 2239
imp 2240 83
imp 92 2241
imp 2236 2242
+ 1593 0
= 2244 1412
imp 2245 83
all 2246
imp 2247 83
+ 1595 0
+ 1412 8
= 2249 2250
imp 2251 83
all 2252
imp 2253 83
imp 92 2254
imp 2248 2255
all 2256
s 202
+ 2258 1592
+ 2259 0
= 2260 96
imp 2261 83
all 2262
imp 2263 83
+ 2259 20
+ 2265 0
= 2266 119
imp 2267 83
all 2268
imp 2269 83
imp 92 2270
imp 2264 2271
all 2272
all 2273
spec 128 1427 236
spec 2274 45 2275
spec 2257 0 2276
spec 2243 8 2277
+ 1394 0
= 2279 20
imp 2280 83
all 2281
imp 2282 83
= 2232 21
imp 2284 83
all 2285
imp 2286 83
imp 233 2287
imp 2283 2288
+ 1592 0
= 2290 96
imp 2291 83
all 2292
imp 2293 83
+ 1741 0
= 2295 119
imp 2296 83
all 2297
imp 2298 83
imp 92 2299
imp 2294 2300
all 2301
+ 2258 0
= 2303 96
imp 2304 83
all 2305
imp 2306 83
+ 2258 20
+ 2308 0
= 2309 119
imp 2310 83
all 2311
imp 2312 83
imp 92 2313
imp 2307 2314
all 2315
all 2316
spec 128 130 236
spec 2317 0 2318
spec 2302 9 2319
spec 2289 20 2320
mp 233 2321 236
mp 240 2322 236
mp 2231 2278 2323
spec 94 0 236
spec 93 8 2325
mp 241 2326 236
mp 158 2324 2327
mp 1385 2226 2328
mp 1376 1378 2329
intro 2330
mp 245 253 2331
intro 2332
imp 101 83
= 112 8
imp 2335 83
all 2336
imp 2337 83
imp 2338 83
= 10 111
imp 2340 83
all 2341
imp 2342 83
imp 2339 2343
spec 176 20 236
spec 2344 8 2345
s 184
+ 2347 0
= 2348 184
imp 2349 83
all 2350
imp 2351 83
spec 143 21 236
+ 130 96
+ 2354 0
= 2355 184
imp 2356 83
all 2357
imp 2358 83
= 2348 2354
imp 2360 83
all 2361
imp 2362 83
s 206
+ 2364 0
+ 224 111
= 2365 2366
imp 2367 83
all 2368
imp 2369 83
+ 2366 0
= 2371 8
imp 2372 83
all 2373
imp 2374 83
= 2365 8
imp 2376 83
all 2377
imp 2378 83
imp 2375 2379
imp 2370 2380
+ 203 111
s 2382
+ 2383 0
= 2384 20
imp 2385 83
all 2386
imp 2387 83
= 2384 8
imp 2389 83
all 2390
imp 2391 83
imp 92 2392
imp 2388 2393
all 2394
+ 9 20
s 21
spec 109 2397 236
spec 2395 2396 2398
spec 2381 21 2399
+ 2397 1
= 2401 2396
spec 2361 1 236
+ 2347 1
= 2404 0
= 0 2354
= 2354 0
+ 329 326
+ 328 325
= 2409 319
+ 340 337
= 2411 343
+ 346 345
= 2413 348
imp 2412 2414
imp 334 2415
+ 357 354
= 2417 8
+ 361 360
= 2419 363
imp 2418 2420
imp 334 2421
all 2422
+ 374 371
= 2424 8
+ 378 377
= 2426 213
imp 2425 2427
imp 368 2428
all 2429
all 2430
+ 369 669
+ 2432 96
= 2433 8
+ 51 2432
+ 2435 391
= 2436 213
imp 2434 2437
imp 368 2438
all 2439
all 2440
all 2441
spec 407 328 420
spec 2442 325 2443
spec 2431 1 2444
spec 2423 319 2445
spec 2416 0 2446
mp 334 2447 426
+ 435 434
= 2449 437
imp 1076 2450
imp 490 2451
+ 444 443
= 2453 446
imp 1083 2454
imp 490 2455
all 2456
+ 455 454
= 2458 213
imp 1091 2459
imp 503 2460
all 2461
all 2462
+ 55 669
+ 2464 391
= 2465 213
imp 717 2466
imp 503 2467
all 2468
all 2469
all 2470
spec 526 327 539
spec 2471 324 2472
spec 2463 54 2473
spec 2457 318 2474
spec 2452 8 2475
mp 490 2476 545
mp 1074 2477 1130
mp 2410 2448 2478
+ 323 340
= 130 2480
+ 2480 0
= 2354 2482
imp 774 2483
imp 2481 2484
= 224 8
= 2366 11
imp 1264 2487
imp 2486 2488
all 2489
+ 1394 20
= 2491 11
imp 183 2492
imp 1735 2493
all 2494
all 2495
spec 190 9 236
spec 2496 20 2497
spec 2490 329 2498
spec 2485 326 2499
mp 550 2500 871
mp 551 2501 619
subst 2407 2408 320 2479 2502
refl 2396
law 2504
subst 2406 2396 320 2503 2505
= 2397 320
= 2347 1008
= 2404 1011
imp 1010 2509
imp 2508 2510
= 2364 8
+ 2364 1
= 2513 11
imp 1010 2514
imp 2512 2515
all 2516
= 2383 8
+ 2383 20
= 2519 11
imp 183 2520
imp 2518 2521
all 2522
all 2523
spec 190 2397 236
spec 2524 1 2525
spec 2517 320 2526
spec 2511 878 2527
= 2347 0
+ 54 21
+ 54 184
= 2531 0
= 21 1037
= 184 0
= 2531 769
imp 2534 2535
imp 768 2536
= 206 0
+ 54 206
= 2539 11
imp 2538 2540
imp 773 2541
all 2542
spec 783 21 784
spec 2543 625 2544
spec 2537 1037 2545
mp 766 2546 820
+ 326 628
+ 345 638
= 2549 1044
imp 2015 2550
imp 334 2551
+ 360 649
= 2553 363
imp 2022 2554
imp 334 2555
all 2556
+ 377 661
= 2558 213
imp 2030 2559
imp 368 2560
all 2561
all 2562
spec 398 627 421
spec 2563 1 2564
spec 2557 1036 2565
spec 2552 0 2566
mp 334 2567 426
mp 2013 2568 2099
= 184 555
imp 183 2570
imp 553 2571
= 206 11
imp 774 2573
imp 559 2574
all 2575
spec 571 8 572
spec 2576 326 2577
spec 2572 628 2578
mp 551 2579 619
mp 765 2580 867
subst 2534 2548 1037 2569 2581
mp 2533 2547 2582
subst 2532 1038 320 1132 2583
spec 193 21 236
subst 2529 2530 320 2584 2585
mp 2507 2528 2586
mp 1006 2587 1305
subst 2405 879 320 1005 2588
subst 2405 320 2396 2506 2589
mp 2402 2403 2590
intro 2591
mp 2363 2400 2592
= 225 111
imp 2594 83
all 2595
imp 2596 83
= 2371 1324
imp 2598 83
all 2599
imp 2600 83
imp 2338 2601
imp 2597 2602
= 2279 203
imp 2604 83
all 2605
imp 2606 83
+ 2491 0
+ 203 8
= 2608 2609
imp 2610 83
all 2611
imp 2612 83
imp 92 2613
imp 2607 2614
all 2615
all 2302
spec 128 9 236
spec 2617 20 2618
spec 2616 20 2619
spec 2603 8 2620
mp 240 2621 236
mp 101 2622 236
mp 2359 2593 2623
mp 2352 2353 2624
intro 2625
mp 2334 2346 2626
mp 240 236 2627
mp 241 2333 2628
mp 229 236 2629
intro 2630
mp 245 1368 2631
intro 2632
dne 2633
intro 2634
imp 244 83
imp 242 2636
mp 244 236 236
intro 2638
intro 2639
mp 2637 236 2640
intro 2641
dne 2642
mp 244 2635 2643
intro 2644
mp 242 236 236
intro 2646
intro 2647
mp 2637 236 2648
intro 2649
dne 2650
mp 242 2645 2651
intro 2652
mp 235 236 2653
imp 1361 83
spec 176 0 236
spec 175 20 2656
+ 130 8
+ 2658 96
s 2659
+ 2660 0
= 2661 2659
imp 2662 83
all 2663
imp 2664 83
+ 10 20
spec 143 2666 236
= 1381 2659
imp 2668 83
all 2669
imp 2670 83
= 2661 1380
imp 2672 83
all 2673
imp 2674 83
+ 224 20
+ 2676 111
s 2677
+ 2678 0
= 2679 1396
imp 2680 83
all 2681
imp 2682 83
= 2679 8
imp 2684 83
all 2685
imp 2686 83
imp 1405 2687
imp 2683 2688
+ 1394 96
+ 2690 203
s 2691
+ 2692 0
= 2693 20
imp 2694 83
all 2695
imp 2696 83
= 2693 8
imp 2698 83
all 2699
imp 2700 83
imp 92 2701
imp 2697 2702
all 2703
s 2666
spec 109 2705 236
spec 2704 1428 2706
spec 2689 2666 2707
+ 2705 1
= 2709 1428
spec 2673 1 236
+ 2660 1
= 2712 0
+ 1441 878
+ 1456 885
= 2715 1456
imp 1452 2716
imp 490 2717
+ 55 1461
+ 2719 896
= 2720 446
imp 1463 2721
imp 490 2722
all 2723
+ 55 1472
+ 2725 908
= 2726 213
imp 1474 2727
imp 503 2728
all 2729
all 2730
+ 55 1484
+ 2732 391
= 2733 213
imp 1486 2734
imp 503 2735
all 2736
all 2737
all 2738
spec 526 1440 539
spec 2739 877 2740
spec 2731 54 2741
spec 2724 1440 2742
spec 2718 0 2743
mp 490 2744 545
mp 1448 2745 1577
= 2705 1441
+ 316 1450
= 2660 2748
+ 2748 0
= 2712 2750
imp 1010 2751
imp 2749 2752
= 2678 8
+ 2678 1
= 2755 11
imp 1010 2756
imp 2754 2757
all 2758
= 2692 8
+ 2692 20
= 2761 11
imp 183 2762
imp 2760 2763
all 2764
all 2765
spec 190 2705 236
spec 2766 1 2767
spec 2759 1441 2768
spec 2753 878 2769
= 2660 0
+ 54 2666
+ 54 2659
= 2773 0
+ 625 1869
+ 624 319
= 2776 1440
+ 632 343
= 2778 1450
+ 637 1875
= 2780 1456
imp 2779 2781
imp 431 2782
+ 643 891
= 2784 8
+ 648 1882
= 2786 446
imp 2785 2787
imp 431 2788
all 2789
+ 655 903
= 2791 8
+ 660 1890
= 2793 213
imp 2792 2794
imp 451 2795
all 2796
all 2797
spec 1987 319 1988
spec 2798 54 2799
spec 2790 1440 2800
spec 2783 0 2801
mp 431 2802 487
+ 327 318
= 2804 1439
+ 339 342
= 2806 1449
+ 691 437
= 2808 1505
imp 2807 2809
imp 431 2810
+ 356 890
= 2812 8
+ 699 944
= 2814 446
imp 2813 2815
imp 431 2816
all 2817
+ 373 902
= 2819 8
+ 708 953
= 2821 213
imp 2820 2822
imp 451 2823
all 2824
all 2825
spec 725 318 726
spec 2826 54 2827
spec 2818 1439 2828
spec 2811 8 2829
mp 431 2830 487
+ 492 494
= 2832 1545
imp 1696 2833
imp 431 2834
= 2832 446
imp 1701 2836
imp 431 2837
all 2838
= 2832 213
imp 1701 2840
imp 451 2841
all 2842
all 2843
spec 1123 54 1124
spec 2844 54 2845
spec 2839 1438 2846
spec 2835 20 2847
mp 431 2848 487
mp 1696 2849 1724
mp 2805 2831 2850
mp 2777 2803 2851
= 2666 1869
= 2659 0
= 2773 769
imp 2854 2855
imp 768 2856
= 2677 0
+ 54 2677
= 2859 11
imp 2858 2860
imp 773 2861
all 2862
spec 783 2666 784
spec 2863 625 2864
spec 2857 1869 2865
mp 766 2866 820
+ 55 328
+ 2868 326
+ 55 340
+ 2870 345
= 2871 1875
imp 2412 2872
imp 490 2873
+ 55 357
+ 2875 360
= 2876 446
imp 2418 2877
imp 490 2878
all 2879
+ 55 374
+ 2881 377
= 2882 213
imp 2425 2883
imp 503 2884
all 2885
all 2886
+ 55 2432
+ 2888 391
= 2889 213
imp 2434 2890
imp 503 2891
all 2892
all 2893
all 2894
spec 526 328 539
spec 2895 325 2896
spec 2887 54 2897
spec 2880 319 2898
spec 2874 0 2899
mp 490 2900 545
mp 2410 2901 2478
= 10 2868
+ 316 340
= 2658 2904
+ 2904 0
= 2659 2906
imp 774 2907
imp 2905 2908
= 2676 8
= 2677 11
imp 1264 2911
imp 2910 2912
all 2913
= 2690 8
+ 2690 20
= 2916 11
imp 183 2917
imp 2915 2918
all 2919
all 2920
spec 190 10 236
spec 2921 20 2922
spec 2914 2868 2923
spec 2909 326 2924
= 2658 0
+ 329 1445
+ 328 877
= 2928 328
+ 340 882
= 2930 340
+ 346 1454
= 2932 2870
imp 2931 2933
imp 431 2934
+ 357 892
= 2936 8
+ 361 1465
= 2938 446
imp 2937 2939
imp 431 2940
all 2941
+ 374 904
= 2943 8
+ 378 1476
= 2945 213
imp 2944 2946
imp 451 2947
all 2948
all 2949
+ 2435 465
= 2951 213
imp 2434 2952
imp 451 2953
all 2954
all 2955
all 2956
spec 480 328 481
spec 2957 877 2958
spec 2950 54 2959
spec 2942 328 2960
spec 2935 0 2961
mp 431 2962 487
+ 435 937
= 2964 435
imp 690 2965
imp 490 2966
+ 444 945
= 2968 446
imp 698 2969
imp 490 2970
all 2971
+ 455 954
= 2973 213
imp 707 2974
imp 503 2975
all 2976
all 2977
spec 2471 626 2472
spec 2978 54 2979
spec 2972 327 2980
spec 2967 8 2981
mp 490 2982 545
mp 688 2983 762
mp 2929 2963 2984
= 2658 2482
imp 88 2986
imp 2481 2987
= 2676 11
imp 183 2989
imp 2486 2990
all 2991
spec 2496 0 2497
spec 2992 329 2993
spec 2988 1445 2994
mp 550 2995 871
mp 1579 2996 1863
subst 2926 2927 2868 2985 2997
mp 2903 2925 2998
mp 551 2999 619
subst 2854 2869 1869 2902 3000
mp 2853 2867 3001
subst 2774 2775 1441 2852 3002
spec 193 2666 236
subst 2771 2772 1441 3003 3004
mp 2747 2770 3005
mp 1006 3006 1305
subst 2713 2714 1441 2746 3007
subst 2713 1441 1428 1868 3008
mp 2710 2711 3009
intro 3010
mp 2675 2708 3011
= 2227 2658
imp 3013 83
all 3014
imp 3015 83
= 2232 2676
imp 3017 83
all 3018
imp 3019 83
+ 2676 8
= 1401 3021
imp 3022 83
all 3023
imp 3024 83
imp 92 3025
imp 3020 3026
= 2244 2690
imp 3028 83
all 3029
imp 3030 83
+ 2690 8
= 2249 3032
imp 3033 83
all 3034
imp 3035 83
imp 92 3036
imp 3031 3037
all 3038
spec 2274 10 2275
spec 3039 0 3040
spec 3027 20 3041
= 2279 224
imp 3043 83
all 3044
imp 3045 83
+ 224 8
= 2232 3047
imp 3048 83
all 3049
imp 3050 83
imp 233 3051
imp 3046 3052
= 2290 1394
imp 3054 83
all 3055
imp 3056 83
+ 1394 8
= 2295 3058
imp 3059 83
all 3060
imp 3061 83
imp 92 3062
imp 3057 3063
all 3064
spec 2317 9 2318
spec 3065 9 3066
spec 3053 0 3067
mp 229 3068 236
= 9 0
imp 554 233
spec 94 9 236
spec 3071 0 3072
refl 0
law 3074
subst 241 0 9 236 3075
mp 3070 3073 3076
mp 166 3069 3077
mp 3016 3042 3078
mp 1361 3079 236
mp 2671 3012 3080
mp 2665 2667 3081
intro 3082
mp 2655 2657 3083
intro 3084
s 2354
+ 3086 0
= 3087 2354
imp 3088 83
all 3089
imp 3090 83
spec 143 2396 236
= 2227 2354
imp 3093 83
all 3094
imp 3095 83
= 3087 1379
imp 3097 83
all 3098
imp 3099 83
s 2366
+ 3101 0
= 3102 1395
imp 3103 83
all 3104
imp 3105 83
= 2232 8
imp 3107 83
all 3108
imp 3109 83
= 3102 8
imp 3111 83
all 3112
imp 3113 83
imp 3110 3114
imp 3106 3115
+ 1394 203
s 3117
+ 3118 0
= 3119 20
imp 3120 83
all 3121
imp 3122 83
= 3119 8
imp 3124 83
all 3125
imp 3126 83
imp 92 3127
imp 3123 3128
all 3129
s 2396
spec 109 3131 236
spec 3130 1427 3132
spec 3116 2396 3133
+ 3131 1
= 3135 1427
spec 3098 1 236
+ 3086 1
= 3138 0
= 0 1379
refl 1427
law 3141
subst 3140 1427 1444 1829 3142
+ 1444 878
+ 1453 885
= 3145 1453
imp 1452 3146
imp 334 3147
+ 1464 896
= 3149 363
imp 1463 3150
imp 334 3151
all 3152
+ 1475 908
= 3154 213
imp 1474 3155
imp 368 3156
all 3157
all 3158
+ 1487 391
= 3160 213
imp 1486 3161
imp 368 3162
all 3163
all 3164
all 3165
spec 407 1440 420
spec 3166 877 3167
spec 3159 1 3168
spec 3153 1440 3169
spec 3148 0 3170
mp 334 3171 426
mp 1448 3172 1577
= 3131 1444
= 3086 1581
= 3138 1583
imp 1010 3176
imp 3175 3177
= 3101 8
+ 3101 1
= 3180 11
imp 1010 3181
imp 3179 3182
all 3183
= 3118 8
+ 3118 20
= 3186 11
imp 183 3187
imp 3185 3188
all 3189
all 3190
spec 190 3131 236
spec 3191 1 3192
spec 3184 1444 3193
spec 3178 878 3194
= 3086 0
+ 54 2396
+ 54 2354
= 3198 0
+ 625 320
+ 637 348
= 3201 1453
imp 2779 3202
imp 334 3203
+ 648 895
= 3205 363
imp 2785 3206
imp 334 3207
all 3208
+ 660 907
= 3210 213
imp 2792 3211
imp 368 3212
all 3213
all 3214
spec 680 319 681
spec 3215 1 3216
spec 3209 1440 3217
spec 3204 0 3218
mp 334 3219 426
mp 2777 3220 2851
= 2396 320
= 3198 769
imp 2407 3223
imp 768 3224
= 2366 0
+ 54 2366
= 3227 11
imp 3226 3228
imp 773 3229
all 3230
spec 783 2396 784
spec 3231 625 3232
spec 3225 320 3233
mp 766 3234 820
mp 3222 3235 2503
subst 3199 3200 1444 3221 3236
spec 193 2396 236
subst 3196 3197 1444 3237 3238
mp 3174 3195 3239
mp 1006 3240 1305
subst 3139 3144 1444 3173 3241
subst 3139 1444 1427 3143 3242
mp 3136 3137 3243
intro 3244
mp 3100 3134 3245
spec 3053 20 3067
mp 229 3247 236
mp 240 3248 236
mp 3096 3246 3249
mp 3091 3092 3250
intro 3251
mp 245 1364 3252
mp 101 236 3253
mp 243 3085 3254
intro 3255
mp 244 3256 2643
intro 3257
mp 242 3258 2651
intro 3259
mp 234 2654 3260
intro 3261
intro 3262
gen 3263
gen 3264
gen 3265
intro 3266
v n7
* 3268 8
+ 3269 203
* 202 8
+ 3271 111
+ 3270 3272
= 3273 0
* 204 0
+ 3275 206
+ 3268 202
* 3277 8
+ 3278 2382
= 3279 0
+ 70 206
* 96 8
+ 3282 2382
+ 3282 0
= 3283 3284
refl 3281
law 3286
subst 3285 206 8 236 3287
+ 64 2382
= 3279 3289
refl 3276
law 3291
subst 3290 204 20 236 3292
subst 3280 3281 213 3288 3293
* 0 203
* 0 202
+ 3296 273
+ 3295 3297
= 0 3279
+ 3295 3296
+ 3300 273
* 8 202
* 8 3268
+ 3302 3303
+ 3304 0
+ 3303 0
+ 3302 3306
= 3305 3307
* 20 3268
+ 3309 8
+ 3310 0
+ 3309 11
= 3311 3312
all 3313
spec 26 3295 236
spec 3314 3296 3315
spec 3308 273 3316
+ 3300 206
+ 3304 2382
= 3319 3305
+ 0 203
= 1318 3321
spec 18 111 236
spec 3322 96 3323
refl 3318
law 3325
subst 3320 206 273 3324 3326
+ 0 2382
= 3279 3328
= 3278 0
+ 203 202
* 3331 0
+ 202 3268
* 3333 8
= 3334 0
+ 210 208
+ 3271 3269
= 3337 0
+ 3295 208
+ 3302 3269
+ 3302 0
= 3340 3341
* 3268 0
* 0 3268
= 3343 3344
spec 66 202 236
spec 3345 0 3346
refl 3339
law 3348
subst 3342 208 3296 3347 3349
+ 0 3269
= 3337 3351
= 208 3296
spec 66 203 236
spec 3353 0 3354
refl 3336
law 3356
subst 3352 210 3295 3355 3357
subst 3338 3339 3300 3350 3358
* 3333 0
+ 208 3343
= 3360 3361
+ 3268 8
* 3363 0
+ 3343 59
= 3364 3365
all 3366
spec 80 203 236
spec 3367 202 3368
spec 3362 0 3369
subst 3335 3336 3300 3359 3370
= 3278 64
+ 3268 0
+ 0 3268
= 3373 3374
spec 18 202 236
spec 3375 203 3376
refl 3275
law 3378
subst 3372 204 3331 3377 3379
subst 3330 3332 3300 3371 3380
subst 3329 3275 3300 3381 3292
subst 3280 3318 3301 3327 3382
subst 3280 3301 3298 3317 3383
subst 3299 3276 3298 3384 3292
+ 3296 111
+ 3295 96
+ 3386 3387
+ 3303 203
+ 3302 111
+ 3389 3390
= 3391 0
+ 3295 273
+ 3296 3393
+ 3303 3341
= 3395 3307
v n8
* 20 3397
+ 3398 11
+ 3398 0
+ 8 3400
= 3399 3401
all 3402
spec 37 3296 236
spec 3403 3295 3404
spec 3396 273 3405
+ 111 3387
+ 3296 3407
+ 203 3390
+ 3303 3409
= 3410 3306
= 3409 0
+ 3295 206
+ 3302 2382
= 3414 3341
refl 3413
law 3416
subst 3415 206 273 3324 3417
+ 203 3341
+ 3302 1318
= 3419 3420
+ 202 11
+ 8 1332
= 3422 3423
all 3424
spec 37 111 236
spec 3425 3295 3426
spec 3421 96 3427
subst 3412 3413 3393 3418 3428
refl 3408
law 3430
subst 3411 3407 3393 3429 3431
+ 3389 0
+ 3303 1318
= 3433 3434
+ 3398 8
+ 3436 0
= 3437 3399
all 3438
spec 26 3296 236
spec 3439 111 3440
spec 3435 3387 3441
subst 3392 3408 3394 3432 3442
subst 3392 3394 3298 3406 3443
+ 3386 211
+ 3389 3272
= 3446 3433
+ 0 111
= 3272 3448
refl 211
law 3450
subst 3449 210 3295 3355 3451
refl 3445
law 3453
subst 3447 211 3387 3452 3454
+ 0 3272
= 3273 3456
= 3270 3321
refl 209
law 3459
subst 3458 208 3296 3347 3460
refl 212
law 3462
subst 3457 209 3386 3461 3463
subst 3274 3445 3388 3455 3464
subst 3274 3388 3298 3444 3465
subst 3274 3298 3276 3385 3466
subst 3274 3276 213 3294 3467
intro 3468
intro 3469
gen 3470
gen 3471
gen 3472
gen 3473
gen 3474
gen 3475
gen 3476
mp 223 3267 3477
intro 3478
+ 338 8
= 0 3480
= 3480 0
spec 6 0 236
= 3480 16
refl 196
law 3485
subst 3484 195 1 841 3486
subst 3482 5 0 3483 3487
subst 3481 196 0 3488 3486
subst 183 0 196 3489 236
intro 3490
gen 3491
gen 3492
gen 3493
mp 201 3479 3494
intro 3495
+ 0 54
spec 18 0 236
spec 17 54 3498
+ 8 54
= 0 3500
= 3500 0
s 2
s 831
= 3504 147
refl 3503
law 3506
subst 3505 2 0 1835 3507
addS 0 1
law 3509
subst 3502 3503 147 3508 3510
refl 3497
law 3512
subst 3501 3497 147 3511 3513
subst 3070 3497 192 3499 3514
gen 3515
mp 194 3496 3516
intro 3517
= 254 28
refl 261
law 3520
subst 3519 20 0 236 3521
+ 0 96
= 206 3523
refl 184
law 3525
subst 3524 96 8 236 3526
subst 2538 261 11 3522 3527
intro 3528
intro 3529
gen 3530
gen 3531
gen 3532
gen 3533
mp 191 3518 3534
intro 3535
imp 158 83
spec 175 8 2656
mp 3537 3538 236
mp 166 236 3539
intro 3540
dne 3541
intro 3542
gen 3543
gen 3544
mp 181 3536 3545
intro 3546
imp 241 83
spec 169 0 236
spec 168 8 3549
imp 105 83
imp 3551 1361
spec 160 8 236
spec 3552 0 3553
mp 154 3554 236
mp 158 3550 3555
imp 183 105
spec 94 8 236
spec 3557 0 3558
subst 241 0 8 236 3075
mp 88 3559 3560
mp 92 236 3561
intro 3562
mp 3548 3556 3563
intro 3564
gen 3565
gen 3566
mp 177 3547 3567
intro 3568
= 225 20
imp 3570 83
all 3571
imp 3572 83
spec 152 0 236
mp 146 3574 236
= 2279 96
imp 3576 83
all 3577
imp 3578 83
spec 3577 0 236
= 3058 0
= 0 96
= 0 117
refl 119
law 3584
subst 3583 119 20 236 3585
refl 20
law 3587
subst 3582 20 119 3586 3588
= 3058 112
= 0 20
refl 8
law 3592
subst 3591 8 147 236 3593
+ 54 3523
+ 96 147
+ 111 9
= 0 3597
= 3597 0
+ 96 192
+ 111 621
= 3601 0
+ 54 97
+ 54 1324
= 3604 192
= 112 3448
spec 18 96 236
spec 3606 0 3607
refl 3603
law 3609
subst 3605 97 3523 3608 3610
+ 111 192
+ 54 112
= 3612 3613
+ 203 11
+ 8 1318
= 3615 3616
all 3617
spec 37 96 236
spec 3618 54 3619
spec 3614 0 3620
subst 3602 3603 3595 3611 3621
= 3597 112
refl 3596
law 3624
subst 3623 147 192 3515 3625
subst 3599 3600 3595 3622 3626
subst 3598 3596 3595 3627 3625
+ 747 0
+ 1814 8
= 3630 0
+ 1814 0
= 3632 3613
+ 621 0
+ 54 11
= 3634 3635
all 3636
spec 26 54 236
spec 3637 96 3638
spec 3633 0 3639
subst 3631 3603 3595 3611 3640
= 3058 16
= 1394 0
+ 96 54
spec 3606 54 3607
+ 111 54
= 0 3646
= 3646 0
+ 96 1
s 3649
+ 111 1
s 3651
= 3652 147
add0 96
law 3654
refl 3650
law 3656
subst 3653 3649 96 3655 3657
addS 96 1
law 3659
subst 3648 3650 224 3658 3660
refl 3644
law 3662
subst 3647 3644 224 3661 3663
subst 3643 3644 747 3645 3664
refl 225
law 3666
subst 3642 224 747 3665 3667
subst 3581 3629 3595 3641 3668
subst 3581 3595 3596 3628 3669
subst 3590 147 8 3594 3670
subst 3581 119 20 3589 3671
mp 3570 3580 3672
intro 3673
mp 3579 236 3674
intro 3675
gen 3676
mp 150 3575 3677
intro 3678
dne 3679
mp 3573 236 3680
intro 3681
= 96 97
subst 241 0 1 236 3075
= 0 3649
refl 588
law 3686
subst 3685 588 20 590 3687
subst 3683 1 0 3684 3688
subst 774 28 8 236 3689
mp 40 236 3690
intro 3691
dne 3692
mp 3573 236 3693
intro 3694
mp 146 3682 3695
intro 3696
dne 3697
mp 3573 236 3698
intro 3699
gen 3700
mp 91 236 3701
intro 3702
dne 3703
intro 3704
intro 3705
gen 3706
gen 3707
mp 170 3569 3708
intro 3709
= 11 130
imp 3711 83
all 3712
imp 3713 83
imp 178 3714
all 3715
imp 160 3716
all 3717
imp 86 83
= 11 1
imp 3720 83
all 3721
imp 3722 83
imp 3719 3723
all 3724
ind 160
spec 86 0 236
mp 86 236 3727
intro 3728
dne 3729
intro 3730
gen 3731
mp 3725 3726 3732
= 28 224
imp 3734 83
all 3735
imp 3736 83
= 11 1394
imp 3738 83
all 3739
imp 3740 83
spec 137 0 236
spec 136 20 3742
= 11 111
imp 3744 83
all 3745
imp 3746 83
imp 2339 3747
spec 3748 0 236
= 2279 8
imp 3750 83
all 3751
imp 3752 83
= 2279 9
imp 3754 83
all 3755
imp 3756 83
imp 2338 3757
spec 137 20 236
spec 3758 0 3759
mp 105 3760 236
subst 3753 147 8 3594 3761
mp 3573 236 3762
intro 3763
mp 3551 3749 3764
mp 1361 3743 3765
subst 3741 147 8 3594 3766
mp 3737 236 3767
intro 3768
gen 3769
mp 150 3575 3770
intro 3771
dne 3772
mp 3714 236 3773
intro 3774
= 11 224
imp 3776 83
all 3777
imp 3778 83
spec 86 9 236
subst 3779 1 0 3684 3780
mp 3714 236 3781
intro 3782
mp 146 3775 3783
intro 3784
dne 3785
intro 3786
gen 3787
intro 3788
gen 3789
mp 3718 3733 3790
mp 161 3710 3791
intro 3792
= 147 1
imp 3794 83
= 9 147
imp 3796 83
all 3797
imp 3798 83
imp 3795 3799
imp 152 3800
all 3801
imp 1296 83
= 1 147
imp 3804 83
all 3805
imp 3806 83
imp 3803 3807
ind 152
mp 1296 236 1302
intro 3810
dne 3811
intro 3812
mp 3808 3809 3813
= 147 147
spec 3797 0 236
refl 147
law 3817
mp 3815 3816 3818
intro 3819
intro 3820
intro 3821
gen 3822
mp 3802 3814 3823
mp 153 3793 3824
intro 3825
nz 0
law 3827
+ 8 147
= 3829 831
+ 0 9
= 3831 2
= 9 1
imp 3832 3833
+ 0 130
= 3835 16
= 130 8
imp 3836 3837
all 3838
spec 49 147 236
spec 3839 1 3840
spec 3834 8 3841
= 306 0
= 0 588
refl 831
law 3845
subst 3844 831 8 833 3846
subst 2926 8 831 3847 236
+ 54 16
= 0 2658
+ 622 8
= 3851 0
= 2530 192
= 28 45
spec 18 8 236
spec 3854 0 3855
refl 3635
law 3857
subst 3853 11 16 3856 3858
+ 622 0
+ 54 28
= 3860 3861
spec 3637 8 3638
spec 3862 0 3863
subst 3852 3635 3849 3859 3864
= 2658 16
spec 3854 54 3855
+ 20 54
= 0 3868
= 3868 0
s 588
= 3871 147
refl 3504
law 3873
subst 3872 831 8 833 3874
addS 8 1
law 3876
subst 3870 3504 9 3875 3877
refl 3500
law 3879
subst 3869 3500 9 3878 3880
subst 554 3500 621 3867 3881
refl 10
law 3883
subst 3866 9 621 3882 3884
subst 2926 3634 3849 3865 3885
subst 3850 10 3849 3886 3884
+ 8 192
+ 20 621
= 3889 0
+ 20 192
= 3891 3861
+ 96 11
+ 8 97
= 3893 3894
all 3895
spec 37 8 236
spec 3896 54 3897
spec 3892 0 3898
subst 3890 3635 3849 3859 3899
= 306 28
refl 3829
law 3902
subst 3901 147 192 3515 3903
subst 3843 3888 3849 3900 3904
subst 3843 3849 10 3887 3905
subst 3843 10 831 3848 3906
mp 3830 3842 3907
mp 3794 3828 3908
mp 83 236 3909
intro 3910
gen 3911
mp 141 236 3912
intro 3913
dne 3914
intro 3915
gen 3916
mp 144 3826 3917
intro 3918
spec 227 0 236
= 3047 147
= 0 119
refl 28
law 3923
subst 3922 28 8 236 3924
subst 3591 8 28 3925 3593
= 3047 0
+ 54 45
s 28
s 119
= 0 3930
= 3930 0
+ 45 54
+ 1369 54
= 3934 0
+ 0 622
= 3888 3635
spec 37 0 236
spec 36 54 3938
spec 3937 20 3939
+ 0 3868
+ 8 3644
= 3942 11
= 97 3523
spec 18 20 236
spec 3944 54 3945
refl 3941
law 3947
subst 3943 3868 622 3946 3948
+ 1369 0
= 3950 3894
spec 26 0 236
spec 25 20 3952
spec 3951 54 3953
subst 3935 3941 3936 3949 3954
subst 3935 3936 3928 3940 3955
s 45
= 0 3934
+ 45 1
s 3959
+ 1369 1
s 3961
= 3962 147
add0 45
law 3964
refl 3960
law 3966
subst 3963 3959 45 3965 3967
addS 45 1
law 3969
subst 3935 3960 3957 3968 3970
refl 3933
law 3972
subst 3958 3933 3957 3971 3973
= 3930 147
spec 3944 0 3945
refl 3929
law 3977
subst 3975 28 45 3976 3978
subst 3932 3957 3933 3974 3979
subst 3932 3933 3928 3956 3980
subst 3931 3929 3928 3981 3978
+ 747 8
= 3983 0
+ 54 119
= 3985 192
refl 3861
law 3987
subst 3986 28 45 3976 3988
= 3629 3603
spec 3637 20 3638
spec 3990 0 3991
subst 3984 3861 3928 3989 3992
= 3047 16
= 0 3644
= 3644 0
= 3650 147
refl 3871
law 3998
subst 3997 588 20 590 3999
addS 20 1
law 4001
subst 3996 3871 130 4000 4002
refl 3868
law 4004
subst 3995 3868 130 4003 4005
subst 560 3868 622 3946 4006
refl 131
law 4008
subst 3994 130 622 4007 4009
subst 3927 3860 3928 3993 4010
subst 3927 3928 3929 3982 4011
subst 3921 28 8 3926 4012
mp 132 3920 4013
intro 4014
mp 229 236 4015
intro 4016
gen 4017
mp 91 236 4018
intro 4019
dne 4020
intro 4021
gen 4022
gen 4023
mp 138 3919 4024
intro 4025
+ 203 96
+ 4027 0
= 4028 117
imp 4029 83
all 4030
imp 4031 83
+ 202 111
+ 4033 0
= 4034 4027
imp 4035 83
all 4036
imp 4037 83
+ 4027 11
= 4039 117
spec 4036 11 236
+ 4033 21
= 4042 3523
= 0 203
= 0 1337
refl 2609
law 4046
subst 4045 2609 111 236 4047
refl 111
law 4049
subst 4044 111 2609 4048 4050
= 4042 1338
= 0 1324
refl 97
law 4054
subst 4053 97 20 236 4055
subst 3582 20 97 4056 3588
= 4042 0
+ 8 1412
+ 0 4059
+ 2609 97
+ 1337 1324
= 0 4062
= 4062 0
+ 8 203
+ 4065 3523
+ 20 202
+ 8 111
+ 4067 4068
= 4069 0
+ 0 1412
+ 8 4071
spec 3896 0 3897
spec 35 1412 4073
+ 203 3523
+ 8 4075
+ 202 4068
+ 20 4077
= 4078 28
= 4077 0
+ 0 4027
+ 8 4033
= 4082 11
+ 0 202
= 1332 4084
spec 18 203 236
spec 4085 96 4086
refl 4081
law 4088
subst 4083 4027 1412 4087 4089
+ 3268 11
+ 8 3373
= 4091 4092
all 4093
spec 37 203 236
spec 4094 0 4095
spec 3424 96 4096
subst 4080 4081 4071 4090 4097
refl 4076
law 4099
subst 4079 4075 4071 4098 4100
+ 4067 0
+ 20 1332
= 4102 4103
+ 119 0
= 4105 3893
all 4106
spec 26 8 236
spec 4107 203 4108
spec 4104 3523 4109
subst 4070 4076 4072 4101 4110
subst 4070 4072 4060 4074 4111
+ 4065 97
+ 4067 1324
= 4114 4102
refl 4113
law 4116
subst 4115 97 3523 3608 4117
+ 0 1324
= 4062 4119
spec 4085 8 4086
refl 4061
law 4122
subst 4120 2609 4065 4121 4123
subst 4064 4113 4066 4118 4124
subst 4064 4066 4060 4112 4125
subst 4063 4061 4060 4126 4123
+ 1412 16
+ 111 202
+ 4129 261
= 4130 0
+ 0 4065
+ 96 4132
+ 8 4067
+ 111 4134
= 4135 0
+ 96 4065
+ 0 4137
+ 111 4067
+ 8 4139
= 4140 11
+ 111 28
+ 20 112
= 4142 4143
spec 3618 8 3619
spec 4144 203 4145
refl 4138
law 4147
subst 4141 4137 4059 4146 4148
+ 111 11
+ 8 112
= 4150 4151
spec 3618 0 3619
spec 4152 4065 4153
subst 4136 4138 4060 4149 4154
+ 203 16
+ 96 4156
+ 202 261
+ 111 4158
= 4159 112
= 4158 0
+ 0 2609
+ 8 1337
= 4163 11
refl 4162
law 4165
subst 4164 2609 4065 4121 4166
spec 3424 8 4096
subst 4161 4162 4132 4167 4168
refl 4157
law 4170
subst 4160 4156 4132 4169 4171
+ 4129 0
+ 111 1332
= 4173 4174
+ 2609 0
= 4176 3615
all 4177
spec 26 96 236
spec 4178 203 4179
spec 4175 16 4180
subst 4131 4157 4133 4172 4181
subst 4131 4133 4060 4155 4182
+ 1412 11
+ 4129 21
= 4185 4173
refl 4184
law 4187
subst 4186 11 16 3856 4188
+ 0 21
= 4042 4190
refl 4039
law 4192
subst 4191 4027 1412 4087 4193
subst 4058 4184 4128 4189 4194
subst 4058 4128 4060 4183 4195
subst 4058 4060 4061 4127 4196
subst 4052 97 20 4057 4197
subst 4043 2609 111 4051 4198
mp 4040 4041 4199
intro 4200
mp 4038 236 4201
intro 4202
gen 4203
mp 100 236 4204
intro 4205
dne 4206
mp 4032 236 4207
intro 4208
gen 4209
mp 115 236 4210
intro 4211
dne 4212
intro 4213
intro 4214
gen 4215
gen 4216
gen 4217
gen 4218
mp 129 4026 4219
intro 4220
= 112 20
imp 4222 83
all 4223
imp 4224 83
= 1318 96
imp 4226 83
all 4227
imp 4228 83
= 4150 20
spec 4227 11 236
+ 203 21
= 4232 0
= 4232 16
= 0 111
= 0 566
refl 1324
law 4237
subst 4236 1324 96 236 4238
refl 96
law 4240
subst 4235 96 1324 4239 4241
+ 0 4068
+ 1324 0
+ 566 8
= 0 4245
= 4245 0
+ 4068 0
+ 20 203
+ 4249 8
= 4250 0
+ 8 3448
spec 35 111 4073
+ 20 2609
= 4254 28
spec 3322 0 3323
refl 4151
law 4257
subst 4255 112 3448 4256 4258
+ 4249 0
+ 20 1318
= 4260 4261
spec 4107 111 4108
spec 4262 0 4263
subst 4251 4151 4252 4259 4264
subst 4251 4252 4243 4253 4265
= 4245 16
spec 3322 8 3323
refl 4244
law 4269
subst 4267 1324 4068 4268 4270
subst 4247 4248 4243 4266 4271
subst 4246 4244 4243 4272 4270
+ 111 16
+ 203 261
= 4275 0
+ 8 566
= 4277 11
refl 4119
law 4279
subst 4278 1324 4068 4268 4280
spec 3425 0 3426
spec 3617 8 4282
subst 4276 4119 4243 4281 4283
= 4232 1318
refl 4150
law 4286
subst 4285 11 16 3856 4287
subst 4233 4274 4243 4284 4288
subst 4233 4243 4244 4273 4289
subst 4234 1324 96 4242 4290
subst 4233 97 20 4057 4291
mp 4230 4231 4292
intro 4293
mp 4229 236 4294
intro 4295
gen 4296
mp 100 236 4297
intro 4298
dne 4299
mp 4225 236 4300
intro 4301
gen 4302
mp 100 236 4303
intro 4304
dne 4305
intro 4306
intro 4307
gen 4308
gen 4309
gen 4310
mp 110 4221 4311
intro 4312
= 831 0
spec 90 1 236
= 588 0
subst 4316 8 0 236 833
mp 4314 4315 4317
intro 4318
intro 4319
gen 4320
gen 4321
mp 95 4313 4322
intro 4323
spec 84 0 236
mp 6 4325 3483
intro 4326
gen 4327
mp 87 4324 4328
intro 4329
* 184 8
= 4331 0
* 0 21
* 8 184
= 4334 0
* 0 20
+ 4336 64
* 8 96
* 8 20
+ 4338 4339
= 4340 0
+ 70 64
+ 3282 4339
= 4343 3284
spec 66 0 236
spec 65 8 4345
refl 4342
law 4347
subst 4344 64 59 4346 4348
+ 0 4339
= 4340 4350
spec 65 20 4345
refl 4337
law 4353
subst 4351 4336 70 4352 4354
subst 4341 4342 77 4349 4355
* 8 97
+ 4338 59
= 4357 4358
spec 74 0 236
spec 73 20 4360
spec 4359 8 4361
subst 4335 4337 77 4356 4362
* 184 0
* 0 184
= 4364 4365
spec 66 21 236
spec 4366 0 4367
subst 4332 4333 77 4363 4368
gen 4369
gen 4370
gen 4371
mp 81 4330 4372
intro 4373
* 20 3829
* 20 147
+ 69 4376
= 4375 4377
imp 72 4378
all 4379
* 8 2
* 8 1
+ 59 4382
= 4381 4383
ind 72
* 20 831
= 4386 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4390 4391
* 20 1
= 0 4393
mul0 8
law 4395
refl 4382
law 4397
subst 4394 4382 1 4396 4398
refl 4389
law 4400
subst 4392 1 4382 4399 4401
= 0 4390
add0 59
law 4404
subst 4403 4389 59 4405 4401
subst 4388 4389 4383 4402 4406
= 4386 70
refl 4381
law 4409
subst 4408 2 0 1835 4410
subst 4387 59 4383 4407 4411
mp 4384 4385 4412
* 96 306
= 4414 0
* 20 12
* 96 2397
= 4417 0
+ 68 20
* 96 21
+ 4420 96
= 4421 0
+ 71 20
* 96 20
+ 4424 3282
+ 4425 96
= 4426 0
+ 70 20
+ 69 4428
+ 3282 96
+ 4424 4430
+ 4424 0
= 4431 4432
* 96 9
= 0 4434
mulS 20 0
law 4436
refl 4376
law 4438
subst 4435 4376 4428 4437 4439
refl 4429
law 4441
subst 4433 4428 4376 4440 4442
+ 4425 0
+ 4424 3284
= 4444 4445
* 111 96
+ 4447 8
+ 4448 0
+ 4447 11
= 4449 4450
all 4451
spec 26 69 236
spec 4452 70 4453
spec 4446 20 4454
subst 4427 4429 4377 4443 4455
= 4421 3523
refl 4419
law 4458
subst 4457 68 71 236 4459
subst 4422 4423 4377 4456 4460
mulS 20 11
law 4462
subst 4418 4419 4377 4461 4463
* 96 0
= 4414 4465
addS 8 0
law 4467
refl 4375
law 4469
subst 4466 3829 12 4468 4470
subst 4415 4416 4377 4464 4471
intro 4472
gen 4473
mp 4380 4413 4474
gen 4475
gen 4476
mp 75 4374 4477
intro 4478
* 8 147
* 147 8
= 4480 4481
imp 65 4482
all 4483
* 0 1
= 4485 51
ind 65
= 4382 0
= 0 323
refl 51
law 4490
subst 4489 51 1 613 4491
mul0 0
law 4493
subst 4488 1 51 4492 4494
mp 4486 4487 4495
* 20 9
= 4497 0
+ 59 8
+ 69 20
= 4500 0
+ 64 8
* 9 20
= 0 4503
spec 62 0 236
spec 61 8 4505
refl 4481
law 4507
subst 4504 4481 4502 4506 4508
= 4500 45
refl 4499
law 4511
subst 4510 59 64 236 4512
subst 4501 4502 4481 4509 4513
mulS 8 0
law 4515
subst 4498 4499 4481 4514 4516
intro 4517
gen 4518
mp 4484 4496 4519
gen 4520
mp 67 4479 4521
intro 4522
* 9 147
+ 4480 147
= 4524 4525
imp 61 4526
all 4527
* 147 1
+ 4485 1
= 4529 4530
ind 61
* 9 1
= 4533 0
+ 4382 1
= 0 4535
add0 4485
law 4537
refl 4530
law 4539
subst 4536 4530 4485 4538 4540
= 0 4382
refl 4485
law 4543
subst 4542 4485 1 4494 4544
subst 1010 4485 4530 4541 4545
mul0 147
law 4547
subst 4534 1 4530 4546 4548
mp 4531 4532 4549
* 130 9
= 4551 0
+ 58 9
* 130 8
+ 4554 130
= 4555 0
+ 60 9
+ 69 8
+ 4558 130
= 4559 0
+ 60 8
s 4561
+ 4558 20
s 4563
= 4564 0
+ 4499 0
s 4566
+ 4500 8
s 4568
= 4569 0
+ 4499 147
+ 4500 9
= 4572 3831
= 0 4497
refl 4480
law 4575
subst 4574 4480 4499 4516 4576
refl 4571
law 4578
subst 4573 4499 4480 4577 4579
= 0 4572
addS 4499 0
law 4582
subst 4581 4571 4567 4583 4579
subst 4570 4571 4525 4580 4584
= 4564 147
+ 4558 0
+ 4391 8
= 4587 4588
+ 4424 8
+ 4590 0
+ 4432 8
= 4591 4592
all 4593
spec 32 59 236
spec 4594 0 4595
spec 4589 8 4596
refl 4562
law 4598
subst 4586 4561 4566 4597 4599
subst 4565 4567 4525 4585 4600
addS 60 8
law 4602
subst 4560 4562 4525 4601 4603
= 4555 3835
refl 4553
law 4606
subst 4605 58 60 236 4607
subst 4556 4557 4525 4604 4608
mulS 9 0
law 4610
subst 4552 4553 4525 4609 4611
intro 4612
gen 4613
mp 4528 4550 4614
gen 4615
mp 63 4523 4616
intro 4617
* 54 147
= 4619 147
imp 56 4620
all 4621
* 54 1
= 4623 1
ind 56
mul0 54
law 4626
mp 4624 4625 4627
* 54 9
= 4629 0
+ 316 54
= 4631 0
s 491
+ 316 1
s 4634
= 4635 0
s 55
s 316
= 4638 147
refl 4637
law 4640
subst 4639 55 0 236 4641
= 4635 147
add0 55
law 4644
refl 4633
law 4646
subst 4643 491 55 4645 4647
subst 4636 4637 147 4642 4648
addS 55 1
law 4650
subst 4632 4633 147 4649 4651
mulS 54 0
law 4653
subst 4630 494 147 4652 4654
intro 4655
gen 4656
mp 4622 4628 4657
mp 57 4618 4658
intro 4659
* 1 147
= 4661 1
imp 52 4662
all 4663
* 1 1
= 4665 1
ind 52
mul0 1
law 4668
mp 4666 4667 4669
* 1 9
= 4671 0
+ 323 1
= 4673 0
add0 51
law 4675
subst 4674 51 1 236 4676
mulS 1 0
law 4678
subst 4672 732 1 4677 4679
intro 4680
gen 4681
mp 4664 4670 4682
mp 53 4660 4683
intro 4684
= 97 28
= 96 20
imp 4686 4687
= 112 11
imp 4689 559
all 4690
spec 43 20 236
spec 4691 8 4692
spec 4688 0 4693
= 119 0
spec 17 8 3498
subst 2124 16 11 4696 236
subst 4695 45 11 4697 3976
mp 39 4694 4698
intro 4699
gen 4700
gen 4701
gen 4702
mp 50 4685 4703
intro 4704
+ 20 147
= 4706 3829
imp 4707 40
imp 41 4708
all 4709
= 831 2
imp 4711 88
ind 41
subst 4316 2 0 1835 236
subst 183 831 0 4714 3847
intro 4715
mp 4712 4713 4716
= 3929 12
inj 28 11
law 4719
+ 96 9
= 4721 0
subst 4722 3829 12 4468 236
= 0 4721
addS 20 0
law 4725
refl 4706
law 4727
subst 4724 4706 3929 4726 4728
subst 3932 4706 12 4723 4729
mp 4718 4720 4730
mp 39 236 4731
intro 4732
intro 4733
gen 4734
mp 4710 4717 4735
gen 4736
gen 4737
mp 44 4705 4738
intro 4739
+ 96 21
= 4741 0
+ 184 8
= 4743 0
+ 261 0
+ 254 0
+ 20 97
= 4746 4747
spec 4107 20 4108
spec 4748 0 4749
= 4743 16
spec 3944 8 3945
refl 22
law 4753
subst 4751 21 261 4752 4754
subst 4744 4745 34 4750 4755
= 0 4743
+ 184 0
+ 96 28
= 4758 4759
= 4244 4150
all 4761
spec 26 20 236
spec 4762 8 4763
spec 4760 0 4764
subst 4757 22 23 4765 4754
subst 4742 22 34 4756 4766
gen 4767
gen 4768
gen 4769
mp 38 4740 4770
intro 4771
+ 20 16
+ 119 20
= 0 4774
spec 4762 0 4763
spec 4106 8 4776
refl 29
law 4778
subst 4775 29 4773 4777 4779
= 4741 97
refl 23
law 4782
subst 4781 11 16 3856 4783
subst 4742 4773 29 4780 4784
subst 4744 23 29 4785 4765
gen 4786
gen 4787
gen 4788
mp 33 4772 4789
intro 4790
+ 21 147
+ 20 3829
= 4792 4793
imp 24 4794
all 4795
+ 11 1
+ 8 2
= 4797 4798
ind 24
+ 21 1
= 4801 0
= 21 28
= 0 831
refl 2
law 4805
subst 4804 2 0 1835 4806
refl 11
law 4808
subst 4803 0 2 4807 4809
add0 11
law 4811
subst 4802 11 4798 4810 4812
mp 4799 4800 4813
+ 184 9
= 4815 0
s 22
s 4743
= 4818 0
s 23
s 4741
= 4821 0
+ 20 12
+ 96 2397
= 4824 97
= 0 306
subst 4826 3829 12 4468 3903
refl 4823
law 4828
subst 4825 12 3829 4827 4829
= 0 4824
addS 20 11
law 4832
subst 4831 4823 4820 4833 4829
subst 4822 4823 4793 4830 4834
= 4818 147
refl 4817
law 4837
subst 4836 22 23 236 4838
subst 4819 4820 4793 4835 4839
addS 21 0
law 4841
subst 4816 4817 4793 4840 4842
intro 4843
gen 4844
mp 4796 4814 4845
gen 4846
gen 4847
mp 27 4791 4848
intro 4849
+ 147 8
= 3829 4851
imp 17 4852
all 4853
= 2 5
ind 17
= 0 825
refl 5
law 4858
subst 4857 5 0 3483 4859
subst 4314 0 5 4860 1835
mp 4855 4856 4861
= 2397 0
s 16
= 0 2396
spec 14 0 236
spec 13 8 4866
refl 4851
law 4868
subst 4865 4851 4864 4867 4869
= 2397 147
refl 12
law 4872
subst 4871 11 16 236 4873
subst 4863 4864 4851 4870 4874
subst 3843 12 4851 4875 4468
intro 4876
gen 4877
mp 4854 4862 4878
gen 4879
mp 19 4850 4880
intro 4881
+ 9 147
s 3829
= 4883 4884
imp 13 4885
all 4886
+ 147 1
= 4888 3503
ind 13
+ 9 1
= 4891 0
subst 3796 0 2 4807 3818
add0 147
law 4894
subst 4892 147 3503 4893 4895
mp 4889 4890 4896
= 1427 0
s 10
s 2658
= 4900 0
s 12
s 2397
= 4903 147
refl 4902
law 4905
subst 4904 12 3829 4827 4906
= 4900 147
refl 4899
law 4909
subst 4908 10 12 236 4910
subst 4901 4902 4884 4907 4911
addS 9 0
law 4913
subst 4898 4899 4884 4912 4914
intro 4915
gen 4916
mp 4887 4897 4917
gen 4918
mp 15 4882 4919
intro 4920
+ 1 147
= 4922 147
imp 6 4923
all 4924
ind 6
mp 334 4926 839
+ 1 9
= 4928 0
s 5
s 825
= 4931 147
refl 4930
law 4933
subst 4932 5 0 236 4934
addS 1 0
law 4936
subst 4929 4930 147 4935 4937
intro 4938
gen 4939
mp 4925 4927 4940
mp 7 4921 4941
intro 4942
gen 1835
mp 4 4943 4944"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ n1)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ n1)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → (((∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ n1)))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ n1))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)))))))) :=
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
