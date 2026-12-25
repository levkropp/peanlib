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
imp 23 12
all 24
all 25
all 26"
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
= 96 8
= 20 0
+ 96 20
= 180 11
imp 179 181
imp 178 182
all 183
all 184
all 185
all 186
+ 54 0
= 147 188
all 189
* 1 20
+ 191 0
= 8 192
imp 88 193
all 194
all 195
all 196
v n6
v n5
+ 198 199
= 200 20
+ 111 96
= 202 8
* 198 0
+ 204 111
* 199 0
+ 206 96
+ 205 207
+ 70 8
= 208 209
imp 203 210
imp 201 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
= 131 96
imp 220 83
all 221
imp 222 83
= 0 8
imp 223 224
= 0 9
imp 101 226
hyp
intro 228
imp 101 83
= 112 8
imp 231 83
all 232
imp 233 83
imp 234 83
= 10 111
imp 236 83
all 237
imp 238 83
imp 235 239
spec 176 20 228
spec 240 8 241
s 180
+ 243 0
= 244 180
imp 245 83
all 246
imp 247 83
spec 143 21 228
+ 130 96
+ 250 0
= 251 180
imp 252 83
all 253
imp 254 83
= 244 250
imp 256 83
all 257
imp 258 83
s 202
+ 260 0
s 96
+ 262 111
= 261 263
imp 264 83
all 265
imp 266 83
+ 263 0
= 268 8
imp 269 83
all 270
imp 271 83
= 261 8
imp 273 83
all 274
imp 275 83
imp 272 276
imp 267 277
+ 199 111
s 279
+ 280 0
= 281 20
imp 282 83
all 283
imp 284 83
= 281 8
imp 286 83
all 287
imp 288 83
imp 92 289
imp 285 290
all 291
+ 9 20
s 21
spec 109 294 228
spec 292 293 295
spec 278 21 296
+ 294 1
= 298 293
spec 257 1 228
+ 243 1
= 301 0
* 54 8
* 54 20
+ 304 54
+ 303 305
+ 51 306
= 0 250
= 250 0
+ 191 54
+ 303 310
+ 51 311
* 1 8
+ 304 1
+ 313 314
+ 51 315
+ 312 316
+ 311 315
= 318 306
+ 1 1
= 320 1
* 1 96
+ 322 54
+ 304 323
* 54 96
+ 325 1
+ 191 326
+ 324 327
+ 325 54
+ 304 329
= 328 330
+ 51 324
+ 51 327
+ 332 333
+ 51 330
= 334 335
imp 331 336
imp 321 337
* 1 111
+ 339 54
+ 325 340
* 54 111
+ 342 1
+ 322 343
+ 341 344
= 345 8
+ 51 341
+ 51 344
+ 347 348
+ 51 8
= 349 350
imp 346 351
imp 321 352
all 353
= 320 20
* 1 199
+ 356 54
+ 342 357
* 54 199
+ 359 1
+ 339 360
+ 358 361
= 362 8
+ 51 358
+ 51 361
+ 364 365
= 366 209
imp 363 367
imp 355 368
all 369
all 370
* 1 198
+ 372 54
+ 359 373
+ 374 96
= 375 8
+ 51 374
+ 51 96
+ 377 378
= 379 209
imp 376 380
imp 355 381
all 382
all 383
all 384
+ 51 111
+ 386 378
= 387 209
imp 203 388
imp 355 389
all 390
all 391
all 392
all 393
+ 1 199
= 395 20
+ 386 207
= 397 209
imp 203 398
imp 396 399
all 400
all 401
all 402
all 403
all 404
spec 218 1 228
spec 405 1 406
spec 394 311 407
spec 385 315 408
spec 371 1 409
spec 354 306 410
spec 338 0 411
spec 3 1 228
mp 321 412 413
+ 310 314
= 415 305
+ 54 1
= 417 54
+ 323 326
= 419 329
+ 55 323
+ 51 326
+ 421 422
+ 55 329
= 423 424
imp 420 425
imp 418 426
+ 340 343
= 428 8
+ 55 340
+ 51 343
+ 430 431
+ 55 8
= 432 433
imp 429 434
imp 418 435
all 436
= 417 20
+ 357 360
= 439 8
+ 55 357
+ 51 360
+ 441 442
= 443 209
imp 440 444
imp 438 445
all 446
all 447
+ 373 96
= 449 8
+ 55 373
+ 451 378
= 452 209
imp 450 453
imp 438 454
all 455
all 456
all 457
+ 55 111
+ 459 378
= 460 209
imp 203 461
imp 438 462
all 463
all 464
all 465
all 466
+ 54 199
= 468 20
+ 459 207
= 470 209
imp 203 471
imp 469 472
all 473
all 474
all 475
all 476
all 477
spec 218 54 228
spec 478 1 479
spec 467 310 480
spec 458 314 481
spec 448 54 482
spec 437 305 483
spec 427 8 484
spec 3 54 228
mp 418 485 486
+ 1 54
= 488 54
+ 51 54
+ 55 1
+ 490 491
+ 55 54
= 492 493
imp 418 494
imp 489 495
= 417 8
= 492 433
imp 497 498
imp 489 499
all 500
= 488 20
= 492 209
imp 497 503
imp 502 504
all 505
all 506
+ 54 96
= 508 8
+ 55 96
+ 490 510
= 511 209
imp 509 512
imp 502 513
all 514
all 515
all 516
+ 386 510
= 518 209
imp 203 519
imp 502 520
all 521
all 522
all 523
all 524
spec 405 54 406
spec 525 54 526
spec 517 1 527
spec 507 54 528
spec 501 54 529
spec 496 20 530
spec 6 54 228
mp 489 531 532
mp 418 533 486
mp 416 487 534
mp 319 414 535
= 20 316
= 9 312
+ 313 324
= 130 539
= 96 0
+ 539 0
= 250 542
imp 541 543
imp 540 544
= 262 8
= 111 0
= 263 11
imp 547 548
imp 546 549
all 550
s 111
= 552 8
+ 552 20
= 554 11
imp 179 555
imp 553 556
all 557
all 558
spec 186 9 228
spec 559 20 560
spec 551 312 561
spec 545 316 562
= 130 0
+ 54 8
+ 54 20
= 566 0
+ 313 310
+ 51 568
+ 191 1
+ 303 570
+ 51 571
+ 569 572
+ 568 571
= 574 311
+ 191 323
+ 322 1
+ 304 577
+ 576 578
= 579 324
+ 51 576
+ 51 578
+ 581 582
= 583 332
imp 580 584
imp 321 585
+ 322 340
+ 339 1
+ 325 588
+ 587 589
= 590 8
+ 51 587
+ 51 589
+ 592 593
= 594 350
imp 591 595
imp 321 596
all 597
+ 339 357
+ 356 1
+ 342 600
+ 599 601
= 602 8
+ 51 599
+ 51 601
+ 604 605
= 606 209
imp 603 607
imp 355 608
all 609
all 610
+ 356 373
+ 612 96
= 613 8
+ 51 612
+ 615 378
= 616 209
imp 614 617
imp 355 618
all 619
all 620
all 621
spec 394 568 407
spec 622 571 623
spec 611 1 624
spec 598 311 625
spec 586 0 626
mp 321 627 413
+ 310 570
= 629 310
+ 323 577
= 631 323
+ 51 323
+ 55 577
+ 633 634
= 635 421
imp 632 636
imp 489 637
+ 340 588
= 639 8
+ 51 340
+ 55 588
+ 641 642
= 643 433
imp 640 644
imp 489 645
all 646
+ 357 600
= 648 8
+ 51 357
+ 55 600
+ 650 651
= 652 209
imp 649 653
imp 502 654
all 655
all 656
+ 51 373
+ 658 510
= 659 209
imp 450 660
imp 502 661
all 662
all 663
all 664
spec 525 310 526
spec 665 570 666
spec 657 54 667
spec 647 310 668
spec 638 8 669
mp 489 670 532
+ 51 1
+ 490 672
= 673 490
imp 418 674
imp 321 675
= 673 350
imp 497 677
imp 321 678
all 679
= 673 209
imp 497 681
imp 355 682
all 683
all 684
+ 490 378
= 686 209
imp 509 687
imp 355 688
all 689
all 690
all 691
spec 394 54 407
spec 692 1 693
spec 685 1 694
spec 680 54 695
spec 676 20 696
mp 321 697 413
mp 418 698 486
mp 630 671 699
mp 575 628 700
= 8 572
= 54 569
+ 313 576
= 54 704
+ 704 0
= 566 706
imp 179 707
imp 705 708
= 54 8
= 508 11
imp 541 711
imp 710 712
all 713
= 566 11
imp 179 715
imp 710 716
all 717
all 718
spec 186 54 228
spec 719 8 720
spec 714 569 721
spec 709 572 722
= 54 568
= 54 0
+ 313 0
= 54 726
imp 725 727
spec 196 0 228
spec 195 54 729
spec 728 568 730
= 54 310
= 54 192
imp 725 733
+ 322 0
= 8 735
imp 88 736
all 737
spec 196 8 228
spec 738 54 739
spec 734 310 740
= 54 54
= 54 735
imp 725 743
+ 339 0
= 8 745
imp 88 746
all 747
spec 196 20 228
spec 748 54 749
spec 744 54 750
refl 54
law 752
mp 742 751 753
mp 732 741 754
mp 724 731 755
mp 703 723 756
+ 313 578
= 0 758
= 758 0
+ 1 8
spec 6 8 228
+ 1 571
+ 1 578
= 764 5
= 578 0
+ 8 1
add0 8
law 768
+ 8 570
+ 20 577
= 771 28
= 577 0
add0 1
law 774
= 577 2
spec 52 20 228
refl 570
law 778
subst 776 191 1 777 779
subst 773 320 1 775 780
refl 770
law 782
subst 772 570 1 781 783
+ 0 577
= 578 785
spec 56 8 228
refl 571
law 788
subst 786 303 8 787 789
subst 766 770 767 784 790
subst 766 767 8 769 791
refl 763
law 793
subst 765 571 8 792 794
+ 0 578
= 758 796
spec 52 0 228
refl 572
law 799
subst 797 51 1 798 800
subst 760 763 761 795 801
subst 760 761 8 762 802
subst 759 572 8 803 800
mp 702 757 804
subst 567 573 312 701 805
spec 189 8 228
subst 564 565 312 806 807
mp 538 563 808
+ 313 327
= 0 810
= 810 0
+ 1 20
spec 6 20 228
+ 1 315
+ 1 327
= 816 5
= 327 0
+ 1 314
+ 1 326
= 820 5
= 326 0
+ 20 1
add0 20
law 824
= 326 2
spec 56 20 228
refl 314
law 828
subst 826 304 20 827 829
subst 822 823 20 825 830
refl 819
law 832
subst 821 314 20 831 833
+ 0 326
= 327 835
spec 52 8 228
refl 315
law 838
subst 836 313 1 837 839
subst 818 819 813 834 840
subst 818 813 20 814 841
refl 815
law 843
subst 817 315 20 842 844
+ 0 327
= 810 846
refl 316
law 848
subst 847 51 1 798 849
subst 812 815 813 845 850
subst 812 813 20 814 851
subst 811 316 20 852 849
mp 537 809 853
subst 309 317 307 536 854
refl 293
law 856
subst 308 293 307 855 857
+ 313 570
+ 51 859
+ 307 860
+ 306 859
= 862 306
+ 191 577
+ 330 864
= 865 330
+ 51 864
+ 335 867
= 868 335
imp 866 869
imp 321 870
+ 342 54
+ 325 872
+ 322 588
+ 873 874
= 875 8
+ 51 873
+ 51 874
+ 877 878
= 879 350
imp 876 880
imp 321 881
all 882
+ 359 54
+ 342 884
+ 339 600
+ 885 886
= 887 8
+ 51 885
+ 51 886
+ 889 890
= 891 209
imp 888 892
imp 355 893
all 894
all 895
* 54 198
+ 897 54
+ 359 898
+ 899 96
= 900 8
+ 51 899
+ 902 378
= 903 209
imp 901 904
imp 355 905
all 906
all 907
all 908
spec 394 306 407
spec 909 859 910
spec 896 1 911
spec 883 306 912
spec 871 0 913
mp 321 914 413
+ 305 570
= 916 305
+ 329 577
= 918 329
+ 51 577
+ 424 920
= 921 424
imp 919 922
imp 418 923
+ 872 588
= 925 8
+ 55 872
+ 51 588
+ 927 928
= 929 433
imp 926 930
imp 418 931
all 932
+ 884 600
= 934 8
+ 55 884
+ 51 600
+ 936 937
= 938 209
imp 935 939
imp 438 940
all 941
all 942
+ 898 96
= 944 8
+ 55 898
+ 946 378
= 947 209
imp 945 948
imp 438 949
all 950
all 951
all 952
spec 467 305 480
spec 953 570 954
spec 943 54 955
spec 933 305 956
spec 924 8 957
mp 418 958 486
+ 493 672
= 960 493
imp 418 961
imp 418 962
= 960 433
imp 497 964
imp 418 965
all 966
= 960 209
imp 497 968
imp 438 969
all 970
all 971
+ 493 378
= 973 209
imp 509 974
imp 438 975
all 976
all 977
all 978
spec 467 54 480
spec 979 1 980
spec 972 54 981
spec 967 54 982
spec 963 20 983
mp 418 984 486
mp 418 985 486
mp 917 959 986
mp 863 915 987
= 1 860
= 294 307
+ 313 330
= 243 991
= 1 0
+ 991 0
= 301 994
imp 993 995
imp 992 996
= 260 8
+ 260 1
= 999 11
imp 993 1000
imp 998 1001
all 1002
= 280 8
+ 280 20
= 1005 11
imp 179 1006
imp 1004 1007
all 1008
all 1009
spec 186 294 228
spec 1010 1 1011
spec 1003 307 1012
spec 997 860 1013
= 243 0
+ 54 21
+ 54 180
= 1017 0
+ 303 314
+ 51 1019
+ 569 1020
+ 568 1019
= 1022 306
+ 304 326
+ 576 1024
= 1025 330
+ 51 1024
+ 581 1027
= 1028 335
imp 1026 1029
imp 321 1030
+ 325 343
+ 587 1032
= 1033 8
+ 51 1032
+ 592 1035
= 1036 350
imp 1034 1037
imp 321 1038
all 1039
+ 342 360
+ 599 1041
= 1042 8
+ 51 1041
+ 604 1044
= 1045 209
imp 1043 1046
imp 355 1047
all 1048
all 1049
spec 622 1019 623
spec 1050 1 1051
spec 1040 306 1052
spec 1031 0 1053
mp 321 1054 413
+ 55 326
+ 633 1056
= 1057 424
imp 420 1058
imp 489 1059
+ 55 343
+ 641 1061
= 1062 433
imp 429 1063
imp 489 1064
all 1065
+ 55 360
+ 650 1067
= 1068 209
imp 440 1069
imp 502 1070
all 1071
all 1072
spec 665 314 666
spec 1073 54 1074
spec 1066 305 1075
spec 1060 8 1076
mp 489 1077 532
mp 416 1078 534
mp 1023 1055 1079
= 21 1020
= 180 0
= 1017 706
imp 1082 1083
imp 705 1084
= 202 0
+ 54 202
= 1087 11
imp 1086 1088
imp 710 1089
all 1090
spec 719 21 720
spec 1091 569 1092
spec 1085 1020 1093
mp 703 1094 756
+ 316 572
+ 315 571
= 1097 1019
+ 327 578
= 1099 1024
+ 333 582
= 1101 1027
imp 1100 1102
imp 321 1103
+ 344 589
= 1105 8
+ 348 593
= 1107 350
imp 1106 1108
imp 321 1109
all 1110
+ 361 601
= 1112 8
+ 365 605
= 1114 209
imp 1113 1115
imp 355 1116
all 1117
all 1118
+ 897 1
+ 356 1120
+ 1121 96
= 1122 8
+ 51 1121
+ 1124 378
= 1125 209
imp 1123 1126
imp 355 1127
all 1128
all 1129
all 1130
spec 394 315 407
spec 1131 571 1132
spec 1119 1 1133
spec 1111 1019 1134
spec 1104 0 1135
mp 321 1136 413
+ 314 570
= 1138 314
+ 326 577
= 1140 326
+ 422 634
= 1142 1056
imp 1141 1143
imp 489 1144
+ 343 588
= 1146 8
+ 431 642
= 1148 433
imp 1147 1149
imp 489 1150
all 1151
+ 360 600
= 1153 8
+ 442 651
= 1155 209
imp 1154 1156
imp 502 1157
all 1158
all 1159
+ 1120 96
= 1161 8
+ 51 1120
+ 1163 510
= 1164 209
imp 1162 1165
imp 502 1166
all 1167
all 1168
all 1169
spec 525 314 526
spec 1170 570 1171
spec 1160 54 1172
spec 1152 314 1173
spec 1145 8 1174
mp 489 1175 532
+ 491 672
= 1177 491
imp 321 1178
imp 418 1179
= 320 8
= 1177 433
imp 1181 1182
imp 418 1183
all 1184
= 1177 209
imp 1181 1186
imp 438 1187
all 1188
all 1189
+ 1 96
= 1191 8
+ 491 378
= 1193 209
imp 1192 1194
imp 438 1195
all 1196
all 1197
all 1198
spec 467 1 480
spec 1199 1 1200
spec 1190 54 1201
spec 1185 1 1202
spec 1180 20 1203
mp 418 1204 486
mp 321 1205 413
mp 1139 1176 1206
mp 1098 1137 1207
= 96 810
+ 810 0
= 180 1210
imp 179 1211
imp 1209 1212
= 111 8
= 202 11
imp 541 1215
imp 1214 1216
all 1217
= 199 8
+ 199 20
= 1220 11
imp 179 1221
imp 1219 1222
all 1223
all 1224
spec 186 20 228
spec 1225 8 1226
spec 1218 316 1227
spec 1213 572 1228
mp 537 1229 853
mp 702 1230 804
subst 1082 1096 1020 1208 1231
mp 1081 1095 1232
subst 1018 1021 307 1080 1233
spec 189 21 228
subst 1015 1016 307 1234 1235
mp 990 1014 1236
= 1 859
= 1 726
imp 993 1239
spec 195 1 729
spec 1240 859 1241
= 1 570
= 1 192
imp 993 1244
spec 738 1 739
spec 1245 570 1246
= 1 1
= 1 735
imp 993 1249
spec 748 1 749
spec 1250 1 1251
refl 1
law 1253
mp 1248 1252 1254
mp 1243 1247 1255
mp 1238 1242 1256
mp 989 1237 1257
subst 302 861 307 988 1258
subst 302 307 293 858 1259
mp 299 300 1260
intro 1261
mp 259 297 1262
+ 262 0
= 1264 111
imp 1265 83
all 1266
imp 1267 83
+ 111 8
= 268 1269
imp 1270 83
all 1271
imp 1272 83
imp 234 1273
imp 1268 1274
+ 552 0
= 1276 199
imp 1277 83
all 1278
imp 1279 83
+ 554 0
+ 199 8
= 1281 1282
imp 1283 83
all 1284
imp 1285 83
imp 92 1286
imp 1280 1287
all 1288
s 199
+ 1290 0
= 1291 96
imp 1292 83
all 1293
imp 1294 83
+ 1290 20
+ 1296 0
= 1297 119
imp 1298 83
all 1299
imp 1300 83
imp 92 1301
imp 1295 1302
all 1303
all 1304
spec 128 9 228
spec 1305 20 1306
spec 1289 20 1307
spec 1275 8 1308
mp 223 1309 228
mp 101 1310 228
mp 255 1263 1311
mp 248 249 1312
intro 1313
mp 230 242 1314
mp 223 228 1315
mp 224 229 1316
intro 1317
imp 227 83
imp 225 1319
mp 227 228 228
intro 1321
intro 1322
mp 1320 228 1323
intro 1324
dne 1325
mp 227 1318 1326
intro 1327
mp 225 228 228
intro 1329
intro 1330
mp 1320 228 1331
intro 1332
dne 1333
mp 225 1328 1334
intro 1335
intro 1336
gen 1337
gen 1338
gen 1339
intro 1340
v n7
* 1342 8
+ 1343 199
* 198 8
+ 1345 111
+ 1344 1346
= 1347 0
* 200 0
+ 1349 202
+ 1342 198
* 1351 8
+ 1352 279
= 1353 0
+ 70 202
* 96 8
+ 1356 279
+ 1356 0
= 1357 1358
refl 1355
law 1360
subst 1359 202 8 228 1361
+ 64 279
= 1353 1363
refl 1350
law 1365
subst 1364 200 20 228 1366
subst 1354 1355 209 1362 1367
* 0 199
* 0 198
+ 96 111
+ 1370 1371
+ 1369 1372
= 0 1353
+ 1369 1370
+ 1375 1371
* 8 198
* 8 1342
+ 1377 1378
+ 1379 0
+ 1378 0
+ 1377 1381
= 1380 1382
* 20 1342
+ 1384 8
+ 1385 0
+ 1384 11
= 1386 1387
all 1388
spec 26 1369 228
spec 1389 1370 1390
spec 1383 1371 1391
+ 1375 202
+ 1379 279
= 1394 1380
+ 199 0
+ 0 199
= 1396 1397
spec 18 111 228
spec 1398 96 1399
refl 1393
law 1401
subst 1395 202 1371 1400 1402
+ 0 279
= 1353 1404
= 1352 0
+ 199 198
* 1407 0
+ 198 1342
* 1409 8
= 1410 0
+ 206 204
+ 1345 1343
= 1413 0
+ 1369 204
+ 1377 1343
+ 1377 0
= 1416 1417
* 1342 0
* 0 1342
= 1419 1420
spec 66 198 228
spec 1421 0 1422
refl 1415
law 1424
subst 1418 204 1370 1423 1425
+ 0 1343
= 1413 1427
= 204 1370
spec 66 199 228
spec 1429 0 1430
refl 1412
law 1432
subst 1428 206 1369 1431 1433
subst 1414 1415 1375 1426 1434
* 1409 0
+ 204 1419
= 1436 1437
+ 1342 8
* 1439 0
+ 1419 59
= 1440 1441
all 1442
spec 80 199 228
spec 1443 198 1444
spec 1438 0 1445
subst 1411 1412 1375 1435 1446
= 1352 64
+ 1342 0
+ 0 1342
= 1449 1450
spec 18 198 228
spec 1451 199 1452
refl 1349
law 1454
subst 1448 200 1407 1453 1455
subst 1406 1408 1375 1447 1456
subst 1405 1349 1375 1457 1366
subst 1354 1393 1376 1403 1458
subst 1354 1376 1373 1392 1459
subst 1374 1350 1373 1460 1366
+ 1370 111
+ 1369 96
+ 1462 1463
+ 1378 199
+ 1377 111
+ 1465 1466
= 1467 0
+ 1369 1371
+ 1370 1469
+ 1378 1417
= 1471 1382
v n8
* 20 1473
+ 1474 11
+ 1474 0
+ 8 1476
= 1475 1477
all 1478
spec 37 1370 228
spec 1479 1369 1480
spec 1472 1371 1481
+ 111 1463
+ 1370 1483
+ 199 1466
+ 1378 1485
= 1486 1381
= 1485 0
+ 1369 202
+ 1377 279
= 1490 1417
refl 1489
law 1492
subst 1491 202 1371 1400 1493
+ 199 1417
+ 1377 1396
= 1495 1496
+ 198 11
+ 198 0
+ 8 1499
= 1498 1500
all 1501
spec 37 111 228
spec 1502 1369 1503
spec 1497 96 1504
subst 1488 1489 1469 1494 1505
refl 1484
law 1507
subst 1487 1483 1469 1506 1508
+ 1465 0
+ 1378 1396
= 1510 1511
+ 1474 8
+ 1513 0
= 1514 1475
all 1515
spec 26 1370 228
spec 1516 111 1517
spec 1512 1463 1518
subst 1468 1484 1470 1509 1519
subst 1468 1470 1373 1482 1520
+ 1462 207
+ 1465 1346
= 1523 1510
+ 0 111
= 1346 1525
refl 207
law 1527
subst 1526 206 1369 1431 1528
refl 1522
law 1530
subst 1524 207 1463 1529 1531
+ 0 1346
= 1347 1533
= 1344 1397
refl 205
law 1536
subst 1535 204 1370 1423 1537
refl 208
law 1539
subst 1534 205 1462 1538 1540
subst 1348 1522 1464 1532 1541
subst 1348 1464 1373 1521 1542
subst 1348 1373 1350 1461 1543
subst 1348 1350 209 1368 1544
intro 1545
intro 1546
gen 1547
gen 1548
gen 1549
gen 1550
gen 1551
gen 1552
gen 1553
mp 219 1341 1554
intro 1555
+ 322 8
= 0 1557
= 1557 0
spec 6 0 228
= 1557 16
refl 192
law 1562
subst 1561 191 1 777 1563
subst 1559 5 0 1560 1564
subst 1558 192 0 1565 1563
subst 179 0 192 1566 228
intro 1567
gen 1568
gen 1569
gen 1570
mp 197 1556 1571
intro 1572
= 9 0
+ 0 54
spec 18 0 228
spec 17 54 1576
+ 8 54
= 0 1578
= 1578 0
s 2
s 767
= 1582 147
add0 0
law 1584
refl 1581
law 1586
subst 1583 2 0 1585 1587
addS 0 1
law 1589
subst 1580 1581 147 1588 1590
refl 1575
law 1592
subst 1579 1575 147 1591 1593
subst 1574 1575 188 1577 1594
gen 1595
mp 190 1573 1596
intro 1597
+ 8 20
+ 20 96
= 1600 28
refl 1599
law 1602
subst 1601 20 0 228 1603
+ 0 96
= 202 1605
refl 180
law 1607
subst 1606 96 8 228 1608
subst 1086 1599 11 1604 1609
intro 1610
intro 1611
gen 1612
gen 1613
gen 1614
gen 1615
mp 187 1598 1616
intro 1617
imp 224 83
spec 169 0 228
spec 168 8 1620
imp 105 83
= 11 96
imp 1623 83
all 1624
imp 1625 83
imp 1622 1626
spec 160 8 228
spec 1627 0 1628
mp 154 1629 228
mp 158 1621 1630
imp 179 105
spec 94 8 228
spec 1632 0 1633
refl 0
law 1635
subst 224 0 8 228 1636
mp 88 1634 1637
mp 92 228 1638
intro 1639
mp 1619 1631 1640
intro 1641
gen 1642
gen 1643
mp 177 1618 1644
intro 1645
= 1264 20
imp 1647 83
all 1648
imp 1649 83
spec 152 0 228
mp 146 1651 228
= 1276 96
imp 1653 83
all 1654
imp 1655 83
spec 1654 0 228
+ 552 8
= 1658 0
= 0 96
= 0 117
refl 119
law 1662
subst 1661 119 20 228 1663
refl 20
law 1665
subst 1660 20 119 1664 1666
= 1658 112
= 0 20
refl 8
law 1670
subst 1669 8 147 228 1671
+ 54 1605
+ 96 147
+ 111 9
= 0 1675
= 1675 0
+ 96 188
+ 111 565
= 1679 0
+ 54 97
+ 54 1269
= 1682 188
= 112 1525
spec 18 96 228
spec 1684 0 1685
refl 1681
law 1687
subst 1683 97 1605 1686 1688
+ 111 188
+ 54 112
= 1690 1691
+ 199 11
+ 8 1396
= 1693 1694
all 1695
spec 37 96 228
spec 1696 54 1697
spec 1692 0 1698
subst 1680 1681 1673 1689 1699
= 1675 112
refl 1674
law 1702
subst 1701 147 188 1595 1703
subst 1677 1678 1673 1700 1704
subst 1676 1674 1673 1705 1703
+ 508 0
+ 54 111
+ 1708 8
= 1709 0
+ 1708 0
= 1711 1691
+ 565 0
+ 54 11
= 1713 1714
all 1715
spec 26 54 228
spec 1716 96 1717
spec 1712 0 1718
subst 1710 1681 1673 1689 1719
= 1658 16
= 552 0
+ 96 54
spec 1684 54 1685
+ 111 54
= 0 1725
= 1725 0
+ 96 1
s 1728
+ 111 1
s 1730
= 1731 147
add0 96
law 1733
refl 1729
law 1735
subst 1732 1728 96 1734 1736
addS 96 1
law 1738
subst 1727 1729 262 1737 1739
refl 1723
law 1741
subst 1726 1723 262 1740 1742
subst 1722 1723 508 1724 1743
refl 1264
law 1745
subst 1721 262 508 1744 1746
subst 1659 1707 1673 1720 1747
subst 1659 1673 1674 1706 1748
subst 1668 147 8 1672 1749
subst 1659 119 20 1667 1750
mp 1647 1657 1751
intro 1752
mp 1656 228 1753
intro 1754
gen 1755
mp 150 1652 1756
intro 1757
dne 1758
mp 1650 228 1759
intro 1760
= 96 97
subst 224 0 1 228 1636
= 0 1728
refl 823
law 1765
subst 1764 823 20 825 1766
subst 1762 1 0 1763 1767
subst 541 28 8 228 1768
mp 40 228 1769
intro 1770
dne 1771
mp 1650 228 1772
intro 1773
mp 146 1761 1774
intro 1775
dne 1776
mp 1650 228 1777
intro 1778
gen 1779
mp 91 228 1780
intro 1781
dne 1782
intro 1783
intro 1784
gen 1785
gen 1786
mp 170 1646 1787
intro 1788
imp 166 83
= 11 130
imp 1791 83
all 1792
imp 1793 83
imp 1790 1794
all 1795
imp 160 1796
all 1797
imp 86 83
= 11 1
imp 1800 83
all 1801
imp 1802 83
imp 1799 1803
all 1804
ind 160
spec 86 0 228
mp 86 228 1807
intro 1808
dne 1809
intro 1810
gen 1811
mp 1805 1806 1812
= 28 262
imp 1814 83
all 1815
imp 1816 83
= 11 552
imp 1818 83
all 1819
imp 1820 83
spec 137 0 228
spec 136 20 1822
= 11 111
imp 1824 83
all 1825
imp 1826 83
imp 235 1827
spec 1828 0 228
= 1276 8
imp 1830 83
all 1831
imp 1832 83
= 1276 9
imp 1834 83
all 1835
imp 1836 83
imp 234 1837
spec 137 20 228
spec 1838 0 1839
mp 105 1840 228
subst 1833 147 8 1672 1841
mp 1650 228 1842
intro 1843
mp 1622 1829 1844
mp 1626 1823 1845
subst 1821 147 8 1672 1846
mp 1817 228 1847
intro 1848
gen 1849
mp 150 1652 1850
intro 1851
dne 1852
mp 1794 228 1853
intro 1854
= 11 262
imp 1856 83
all 1857
imp 1858 83
spec 86 9 228
subst 1859 1 0 1763 1860
mp 1794 228 1861
intro 1862
mp 146 1855 1863
intro 1864
dne 1865
intro 1866
gen 1867
intro 1868
gen 1869
mp 1798 1813 1870
mp 161 1789 1871
intro 1872
= 147 1
imp 1874 83
= 9 147
imp 1876 83
all 1877
imp 1878 83
imp 1875 1879
imp 152 1880
all 1881
imp 1248 83
= 1 147
imp 1884 83
all 1885
imp 1886 83
imp 1883 1887
ind 152
mp 1248 228 1254
intro 1890
dne 1891
intro 1892
mp 1888 1889 1893
= 147 147
spec 1877 0 228
refl 147
law 1897
mp 1895 1896 1898
intro 1899
intro 1900
intro 1901
gen 1902
mp 1882 1894 1903
mp 153 1873 1904
intro 1905
nz 0
law 1907
+ 8 147
= 1909 767
+ 0 9
= 1911 2
= 9 1
imp 1912 1913
+ 0 130
= 1915 16
= 130 8
imp 1916 1917
all 1918
spec 49 147 228
spec 1919 1 1920
spec 1914 8 1921
+ 20 9
= 1923 0
+ 130 8
= 1925 0
= 0 823
refl 767
law 1928
subst 1927 767 8 769 1929
subst 1926 8 767 1930 228
+ 54 16
= 0 1925
+ 566 8
= 1934 0
= 1016 188
= 28 45
spec 18 8 228
spec 1937 0 1938
refl 1714
law 1940
subst 1936 11 16 1939 1941
+ 566 0
+ 54 28
= 1943 1944
spec 1716 8 1717
spec 1945 0 1946
subst 1935 1714 1932 1942 1947
= 1925 16
spec 1937 54 1938
+ 20 54
= 0 1951
= 1951 0
s 823
= 1954 147
refl 1582
law 1956
subst 1955 767 8 769 1957
addS 8 1
law 1959
subst 1953 1582 9 1958 1960
refl 1578
law 1962
subst 1952 1578 9 1961 1963
subst 564 1578 565 1950 1964
refl 10
law 1966
subst 1949 9 565 1965 1967
subst 1926 1713 1932 1948 1968
subst 1933 10 1932 1969 1967
+ 8 188
+ 20 565
= 1972 0
+ 20 188
= 1974 1944
+ 96 11
+ 8 97
= 1976 1977
all 1978
spec 37 8 228
spec 1979 54 1980
spec 1975 0 1981
subst 1973 1714 1932 1942 1982
= 1923 28
refl 1909
law 1985
subst 1984 147 188 1595 1986
subst 1924 1971 1932 1983 1987
subst 1924 1932 10 1970 1988
subst 1924 10 767 1931 1989
mp 1910 1922 1990
mp 1874 1908 1991
mp 83 228 1992
intro 1993
gen 1994
mp 141 228 1995
intro 1996
dne 1997
intro 1998
gen 1999
mp 144 1906 2000
intro 2001
= 1264 130
imp 2003 83
all 2004
imp 2005 83
spec 2004 0 228
+ 262 8
= 2008 147
= 0 119
refl 28
law 2011
subst 2010 28 8 228 2012
subst 1669 8 28 2013 1671
= 2008 0
+ 54 45
s 28
s 119
= 0 2018
= 2018 0
+ 45 54
+ 8 96
+ 2022 54
= 2023 0
+ 0 566
= 1971 1714
spec 37 0 228
spec 36 54 2027
spec 2026 20 2028
+ 0 1951
+ 8 1723
= 2031 11
= 97 1605
spec 18 20 228
spec 2033 54 2034
refl 2030
law 2036
subst 2032 1951 566 2035 2037
+ 2022 0
= 2039 1977
spec 26 0 228
spec 25 20 2041
spec 2040 54 2042
subst 2024 2030 2025 2038 2043
subst 2024 2025 2016 2029 2044
s 45
= 0 2023
+ 45 1
s 2048
+ 2022 1
s 2050
= 2051 147
add0 45
law 2053
refl 2049
law 2055
subst 2052 2048 45 2054 2056
addS 45 1
law 2058
subst 2024 2049 2046 2057 2059
refl 2021
law 2061
subst 2047 2021 2046 2060 2062
= 2018 147
spec 2033 0 2034
refl 2017
law 2066
subst 2064 28 45 2065 2067
subst 2020 2046 2021 2063 2068
subst 2020 2021 2016 2045 2069
subst 2019 2017 2016 2070 2067
+ 508 8
= 2072 0
+ 54 119
= 2074 188
refl 1944
law 2076
subst 2075 28 45 2065 2077
= 1707 1681
spec 1716 20 1717
spec 2079 0 2080
subst 2073 1944 2016 2078 2081
= 2008 16
= 262 0
= 0 1723
= 1723 0
= 1729 147
refl 1954
law 2088
subst 2087 823 20 825 2089
addS 20 1
law 2091
subst 2086 1954 130 2090 2092
refl 1951
law 2094
subst 2085 1951 130 2093 2095
subst 2084 1951 566 2035 2096
refl 131
law 2098
subst 2083 130 566 2097 2099
subst 2015 1943 2016 2082 2100
subst 2015 2016 2017 2071 2101
subst 2009 28 8 2014 2102
mp 132 2007 2103
intro 2104
mp 2006 228 2105
intro 2106
gen 2107
mp 91 228 2108
intro 2109
dne 2110
intro 2111
gen 2112
gen 2113
mp 138 2002 2114
intro 2115
+ 199 96
+ 2117 0
= 2118 117
imp 2119 83
all 2120
imp 2121 83
+ 198 111
+ 2123 0
= 2124 2117
imp 2125 83
all 2126
imp 2127 83
+ 2117 11
= 2129 117
spec 2126 11 228
+ 2123 21
= 2132 1605
= 0 199
+ 198 20
= 0 2135
refl 1282
law 2137
subst 2136 1282 111 228 2138
refl 111
law 2140
subst 2134 111 1282 2139 2141
+ 2135 0
= 2132 2143
= 0 1269
refl 97
law 2146
subst 2145 97 20 228 2147
subst 1660 20 97 2148 1666
= 2132 0
+ 96 199
+ 8 2151
+ 0 2152
+ 1282 97
+ 2135 1269
= 0 2155
= 2155 0
+ 8 199
+ 2158 1605
+ 20 198
+ 8 111
+ 2160 2161
= 2162 0
+ 0 2151
+ 8 2164
spec 1979 0 1980
spec 35 2151 2166
+ 199 1605
+ 8 2168
+ 198 2161
+ 20 2170
= 2171 28
= 2170 0
+ 0 2117
+ 8 2123
= 2175 11
+ 0 198
= 1499 2177
spec 18 199 228
spec 2178 96 2179
refl 2174
law 2181
subst 2176 2117 2151 2180 2182
+ 1342 11
+ 8 1449
= 2184 2185
all 2186
spec 37 199 228
spec 2187 0 2188
spec 1501 96 2189
subst 2173 2174 2164 2183 2190
refl 2169
law 2192
subst 2172 2168 2164 2191 2193
+ 2160 0
+ 20 1499
= 2195 2196
+ 119 0
= 2198 1976
all 2199
spec 26 8 228
spec 2200 199 2201
spec 2197 1605 2202
subst 2163 2169 2165 2194 2203
subst 2163 2165 2153 2167 2204
+ 2158 97
+ 2160 1269
= 2207 2195
refl 2206
law 2209
subst 2208 97 1605 1686 2210
+ 0 1269
= 2155 2212
spec 2178 8 2179
refl 2154
law 2215
subst 2213 1282 2158 2214 2216
subst 2157 2206 2159 2211 2217
subst 2157 2159 2153 2205 2218
subst 2156 2154 2153 2219 2216
+ 2151 16
+ 111 198
+ 2222 1599
= 2223 0
+ 0 2158
+ 96 2225
+ 8 2160
+ 111 2227
= 2228 0
+ 96 2158
+ 0 2230
+ 111 2160
+ 8 2232
= 2233 11
+ 111 28
+ 20 112
= 2235 2236
spec 1696 8 1697
spec 2237 199 2238
refl 2231
law 2240
subst 2234 2230 2152 2239 2241
+ 111 11
+ 8 112
= 2243 2244
spec 1696 0 1697
spec 2245 2158 2246
subst 2229 2231 2153 2242 2247
+ 199 16
+ 96 2249
+ 198 1599
+ 111 2251
= 2252 112
= 2251 0
+ 0 1282
+ 8 2135
= 2256 11
refl 2255
law 2258
subst 2257 1282 2158 2214 2259
spec 1501 8 2189
subst 2254 2255 2225 2260 2261
refl 2250
law 2263
subst 2253 2249 2225 2262 2264
+ 2222 0
+ 111 1499
= 2266 2267
+ 1282 0
= 2269 1693
all 2270
spec 26 96 228
spec 2271 199 2272
spec 2268 16 2273
subst 2224 2250 2226 2265 2274
subst 2224 2226 2153 2248 2275
+ 2151 11
+ 2222 21
= 2278 2266
refl 2277
law 2280
subst 2279 11 16 1939 2281
+ 0 21
= 2132 2283
refl 2129
law 2285
subst 2284 2117 2151 2180 2286
subst 2150 2277 2221 2282 2287
subst 2150 2221 2153 2276 2288
subst 2150 2153 2154 2220 2289
subst 2144 97 20 2149 2290
subst 2133 1282 111 2142 2291
mp 2130 2131 2292
intro 2293
mp 2128 228 2294
intro 2295
gen 2296
mp 100 228 2297
intro 2298
dne 2299
mp 2122 228 2300
intro 2301
gen 2302
mp 115 228 2303
intro 2304
dne 2305
intro 2306
intro 2307
gen 2308
gen 2309
gen 2310
gen 2311
mp 129 2116 2312
intro 2313
= 112 20
imp 2315 83
all 2316
imp 2317 83
= 1396 96
imp 2319 83
all 2320
imp 2321 83
= 2243 20
spec 2320 11 228
+ 199 21
= 2325 0
= 2325 16
= 0 111
= 0 1220
refl 1269
law 2330
subst 2329 1269 96 228 2331
refl 96
law 2333
subst 2328 96 1269 2332 2334
+ 0 2161
+ 1269 0
+ 1220 8
= 0 2338
= 2338 0
+ 2161 0
+ 20 199
+ 2342 8
= 2343 0
+ 8 1525
spec 35 111 2166
+ 20 1282
= 2347 28
spec 1398 0 1399
refl 2244
law 2350
subst 2348 112 1525 2349 2351
+ 2342 0
+ 20 1396
= 2353 2354
spec 2200 111 2201
spec 2355 0 2356
subst 2344 2244 2345 2352 2357
subst 2344 2345 2336 2346 2358
= 2338 16
spec 1398 8 1399
refl 2337
law 2362
subst 2360 1269 2161 2361 2363
subst 2340 2341 2336 2359 2364
subst 2339 2337 2336 2365 2363
+ 111 16
+ 199 1599
= 2368 0
+ 8 1220
= 2370 11
refl 2212
law 2372
subst 2371 1269 2161 2361 2373
spec 1502 0 1503
spec 1695 8 2375
subst 2369 2212 2336 2374 2376
= 2325 1396
refl 2243
law 2379
subst 2378 11 16 1939 2380
subst 2326 2367 2336 2377 2381
subst 2326 2336 2337 2366 2382
subst 2327 1269 96 2335 2383
subst 2326 97 20 2149 2384
mp 2323 2324 2385
intro 2386
mp 2322 228 2387
intro 2388
gen 2389
mp 100 228 2390
intro 2391
dne 2392
mp 2318 228 2393
intro 2394
gen 2395
mp 100 228 2396
intro 2397
dne 2398
intro 2399
intro 2400
gen 2401
gen 2402
gen 2403
mp 110 2314 2404
intro 2405
= 767 0
spec 90 1 228
= 823 0
subst 2409 8 0 228 769
mp 2407 2408 2410
intro 2411
intro 2412
gen 2413
gen 2414
mp 95 2406 2415
intro 2416
spec 84 0 228
mp 6 2418 1560
intro 2419
gen 2420
mp 87 2417 2421
intro 2422
* 180 8
= 2424 0
* 0 21
* 8 180
= 2427 0
* 0 20
+ 2429 64
* 8 96
* 8 20
+ 2431 2432
= 2433 0
+ 70 64
+ 1356 2432
= 2436 1358
spec 66 0 228
spec 65 8 2438
refl 2435
law 2440
subst 2437 64 59 2439 2441
+ 0 2432
= 2433 2443
spec 65 20 2438
refl 2430
law 2446
subst 2444 2429 70 2445 2447
subst 2434 2435 77 2442 2448
* 8 97
+ 2431 59
= 2450 2451
spec 74 0 228
spec 73 20 2453
spec 2452 8 2454
subst 2428 2430 77 2449 2455
* 180 0
* 0 180
= 2457 2458
spec 66 21 228
spec 2459 0 2460
subst 2425 2426 77 2456 2461
gen 2462
gen 2463
gen 2464
mp 81 2423 2465
intro 2466
* 20 1909
* 20 147
+ 69 2469
= 2468 2470
imp 72 2471
all 2472
* 8 2
* 8 1
+ 59 2475
= 2474 2476
ind 72
* 20 767
= 2479 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2483 2484
* 20 1
= 0 2486
mul0 8
law 2488
refl 2475
law 2490
subst 2487 2475 1 2489 2491
refl 2482
law 2493
subst 2485 1 2475 2492 2494
= 0 2483
add0 59
law 2497
subst 2496 2482 59 2498 2494
subst 2481 2482 2476 2495 2499
= 2479 70
refl 2474
law 2502
subst 2501 2 0 1585 2503
subst 2480 59 2476 2500 2504
mp 2477 2478 2505
* 96 1923
= 2507 0
* 20 12
* 96 294
= 2510 0
+ 68 20
* 96 21
+ 2513 96
= 2514 0
+ 71 20
* 96 20
+ 2517 1356
+ 2518 96
= 2519 0
+ 70 20
+ 69 2521
+ 1356 96
+ 2517 2523
+ 2517 0
= 2524 2525
* 96 9
= 0 2527
mulS 20 0
law 2529
refl 2469
law 2531
subst 2528 2469 2521 2530 2532
refl 2522
law 2534
subst 2526 2521 2469 2533 2535
+ 2518 0
+ 2517 1358
= 2537 2538
* 111 96
+ 2540 8
+ 2541 0
+ 2540 11
= 2542 2543
all 2544
spec 26 69 228
spec 2545 70 2546
spec 2539 20 2547
subst 2520 2522 2470 2536 2548
= 2514 1605
refl 2512
law 2551
subst 2550 68 71 228 2552
subst 2515 2516 2470 2549 2553
mulS 20 11
law 2555
subst 2511 2512 2470 2554 2556
* 96 0
= 2507 2558
addS 8 0
law 2560
refl 2468
law 2562
subst 2559 1909 12 2561 2563
subst 2508 2509 2470 2557 2564
intro 2565
gen 2566
mp 2473 2506 2567
gen 2568
gen 2569
mp 75 2467 2570
intro 2571
* 8 147
* 147 8
= 2573 2574
imp 65 2575
all 2576
* 0 1
= 2578 51
ind 65
= 2475 0
= 0 313
refl 51
law 2583
subst 2582 51 1 798 2584
mul0 0
law 2586
subst 2581 1 51 2585 2587
mp 2579 2580 2588
* 20 9
= 2590 0
+ 59 8
+ 69 20
= 2593 0
+ 64 8
* 9 20
= 0 2596
spec 62 0 228
spec 61 8 2598
refl 2574
law 2600
subst 2597 2574 2595 2599 2601
= 2593 45
refl 2592
law 2604
subst 2603 59 64 228 2605
subst 2594 2595 2574 2602 2606
mulS 8 0
law 2608
subst 2591 2592 2574 2607 2609
intro 2610
gen 2611
mp 2577 2589 2612
gen 2613
mp 67 2572 2614
intro 2615
* 9 147
+ 2573 147
= 2617 2618
imp 61 2619
all 2620
* 147 1
+ 2578 1
= 2622 2623
ind 61
* 9 1
= 2626 0
+ 2475 1
= 0 2628
add0 2578
law 2630
refl 2623
law 2632
subst 2629 2623 2578 2631 2633
= 0 2475
refl 2578
law 2636
subst 2635 2578 1 2587 2637
subst 993 2578 2623 2634 2638
mul0 147
law 2640
subst 2627 1 2623 2639 2641
mp 2624 2625 2642
* 130 9
= 2644 0
+ 58 9
* 130 8
+ 2647 130
= 2648 0
+ 60 9
+ 69 8
+ 2651 130
= 2652 0
+ 60 8
s 2654
+ 2651 20
s 2656
= 2657 0
+ 2592 0
s 2659
+ 2593 8
s 2661
= 2662 0
+ 2592 147
+ 2593 9
= 2665 1911
= 0 2590
refl 2573
law 2668
subst 2667 2573 2592 2609 2669
refl 2664
law 2671
subst 2666 2592 2573 2670 2672
= 0 2665
addS 2592 0
law 2675
subst 2674 2664 2660 2676 2672
subst 2663 2664 2618 2673 2677
= 2657 147
+ 2651 0
+ 2484 8
= 2680 2681
+ 2517 8
+ 2683 0
+ 2525 8
= 2684 2685
all 2686
spec 32 59 228
spec 2687 0 2688
spec 2682 8 2689
refl 2655
law 2691
subst 2679 2654 2659 2690 2692
subst 2658 2660 2618 2678 2693
addS 60 8
law 2695
subst 2653 2655 2618 2694 2696
= 2648 1915
refl 2646
law 2699
subst 2698 58 60 228 2700
subst 2649 2650 2618 2697 2701
mulS 9 0
law 2703
subst 2645 2646 2618 2702 2704
intro 2705
gen 2706
mp 2621 2643 2707
gen 2708
mp 63 2616 2709
intro 2710
* 54 147
= 2712 147
imp 56 2713
all 2714
* 54 1
= 2716 1
ind 56
mul0 54
law 2719
mp 2717 2718 2720
* 54 9
= 2722 0
+ 303 54
= 2724 0
s 491
+ 303 1
s 2727
= 2728 0
s 55
s 303
= 2731 147
refl 2730
law 2733
subst 2732 55 0 228 2734
= 2728 147
add0 55
law 2737
refl 2726
law 2739
subst 2736 491 55 2738 2740
subst 2729 2730 147 2735 2741
addS 55 1
law 2743
subst 2725 2726 147 2742 2744
mulS 54 0
law 2746
subst 2723 493 147 2745 2747
intro 2748
gen 2749
mp 2715 2721 2750
mp 57 2711 2751
intro 2752
* 1 147
= 2754 1
imp 52 2755
all 2756
* 1 1
= 2758 1
ind 52
mul0 1
law 2761
mp 2759 2760 2762
* 1 9
= 2764 0
+ 313 1
= 2766 0
add0 51
law 2768
subst 2767 51 1 228 2769
mulS 1 0
law 2771
subst 2765 672 1 2770 2772
intro 2773
gen 2774
mp 2757 2763 2775
mp 53 2753 2776
intro 2777
= 97 28
= 96 20
imp 2779 2780
= 112 11
imp 2782 1214
all 2783
spec 43 20 228
spec 2784 8 2785
spec 2781 0 2786
= 119 0
= 2022 0
spec 17 8 1576
subst 2789 16 11 2790 228
subst 2788 45 11 2791 2065
mp 39 2787 2792
intro 2793
gen 2794
gen 2795
gen 2796
mp 50 2778 2797
intro 2798
+ 20 147
= 2800 1909
imp 2801 40
imp 41 2802
all 2803
= 767 2
imp 2805 88
ind 41
subst 2409 2 0 1585 228
subst 179 767 0 2808 1930
intro 2809
mp 2806 2807 2810
= 2017 12
inj 28 11
law 2813
+ 96 9
= 2815 0
subst 2816 1909 12 2561 228
= 0 2815
addS 20 0
law 2819
refl 2800
law 2821
subst 2818 2800 2017 2820 2822
subst 2020 2800 12 2817 2823
mp 2812 2814 2824
mp 39 228 2825
intro 2826
intro 2827
gen 2828
mp 2804 2811 2829
gen 2830
gen 2831
mp 44 2799 2832
intro 2833
+ 96 21
= 2835 0
+ 180 8
= 2837 0
+ 1599 0
+ 1600 0
+ 20 97
= 2840 2841
spec 2200 20 2201
spec 2842 0 2843
= 2837 16
spec 2033 8 2034
refl 22
law 2847
subst 2845 21 1599 2846 2848
subst 2838 2839 34 2844 2849
= 0 2837
+ 180 0
+ 96 28
= 2852 2853
= 2337 2243
all 2855
spec 26 20 228
spec 2856 8 2857
spec 2854 0 2858
subst 2851 22 23 2859 2848
subst 2836 22 34 2850 2860
gen 2861
gen 2862
gen 2863
mp 38 2834 2864
intro 2865
+ 20 16
+ 119 20
= 0 2868
spec 2856 0 2857
spec 2199 8 2870
refl 29
law 2872
subst 2869 29 2867 2871 2873
= 2835 97
refl 23
law 2876
subst 2875 11 16 1939 2877
subst 2836 2867 29 2874 2878
subst 2838 23 29 2879 2859
gen 2880
gen 2881
gen 2882
mp 33 2866 2883
intro 2884
+ 21 147
+ 20 1909
= 2886 2887
imp 24 2888
all 2889
+ 11 1
+ 8 2
= 2891 2892
ind 24
+ 21 1
= 2895 0
= 21 28
= 0 767
refl 2
law 2899
subst 2898 2 0 1585 2900
refl 11
law 2902
subst 2897 0 2 2901 2903
add0 11
law 2905
subst 2896 11 2892 2904 2906
mp 2893 2894 2907
+ 180 9
= 2909 0
s 22
s 2837
= 2912 0
s 23
s 2835
= 2915 0
+ 20 12
+ 96 294
= 2918 97
= 0 1923
subst 2920 1909 12 2561 1986
refl 2917
law 2922
subst 2919 12 1909 2921 2923
= 0 2918
addS 20 11
law 2926
subst 2925 2917 2914 2927 2923
subst 2916 2917 2887 2924 2928
= 2912 147
refl 2911
law 2931
subst 2930 22 23 228 2932
subst 2913 2914 2887 2929 2933
addS 21 0
law 2935
subst 2910 2911 2887 2934 2936
intro 2937
gen 2938
mp 2890 2908 2939
gen 2940
gen 2941
mp 27 2885 2942
intro 2943
+ 147 8
= 1909 2945
imp 17 2946
all 2947
= 2 5
ind 17
= 0 761
refl 5
law 2952
subst 2951 5 0 1560 2953
subst 2407 0 5 2954 1585
mp 2949 2950 2955
= 294 0
s 16
= 0 293
spec 14 0 228
spec 13 8 2960
refl 2945
law 2962
subst 2959 2945 2958 2961 2963
= 294 147
refl 12
law 2966
subst 2965 11 16 228 2967
subst 2957 2958 2945 2964 2968
subst 1924 12 2945 2969 2561
intro 2970
gen 2971
mp 2948 2956 2972
gen 2973
mp 19 2944 2974
intro 2975
+ 9 147
s 1909
= 2977 2978
imp 13 2979
all 2980
+ 147 1
= 2982 1581
ind 13
+ 9 1
= 2985 0
subst 1876 0 2 2901 1898
add0 147
law 2988
subst 2986 147 1581 2987 2989
mp 2983 2984 2990
+ 130 9
= 2992 0
s 10
s 1925
= 2995 0
s 12
s 294
= 2998 147
refl 2997
law 3000
subst 2999 12 1909 2921 3001
= 2995 147
refl 2994
law 3004
subst 3003 10 12 228 3005
subst 2996 2997 2978 3002 3006
addS 9 0
law 3008
subst 2993 2994 2978 3007 3009
intro 3010
gen 3011
mp 2981 2991 3012
gen 3013
mp 15 2976 3014
intro 3015
+ 1 147
= 3017 147
imp 6 3018
all 3019
ind 6
mp 321 3021 775
+ 1 9
= 3023 0
s 5
s 761
= 3026 147
refl 3025
law 3028
subst 3027 5 0 228 3029
addS 1 0
law 3031
subst 3024 3025 147 3030 3032
intro 3033
gen 3034
mp 3020 3022 3035
mp 7 3016 3036
intro 3037
gen 1585
mp 4 3038 3039"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)))))) :=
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
