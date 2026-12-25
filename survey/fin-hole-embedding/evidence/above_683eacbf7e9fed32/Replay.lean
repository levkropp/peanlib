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
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n2
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
s 11
= 10 19
imp 18 20
imp 21 6
imp 13 22
imp 23 6
s 1
+ 25 2
s 4
= 26 27
imp 28 6
all 29
imp 30 6
= 2 19
imp 31 32
+ 27 2
= 34 1
imp 35 6
all 36
imp 37 6
s 19
= 2 39
imp 38 40
imp 41 6
imp 33 42
imp 43 6
s 10
= 2 45
imp 44 46
imp 24 47
all 48
all 49
all 50
all 51"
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
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
imp 166 83
imp 182 158
all 183
all 184
= 96 8
= 20 0
+ 96 20
= 188 11
imp 187 189
imp 186 190
all 191
all 192
all 193
all 194
+ 54 0
= 147 196
all 197
* 1 20
+ 199 0
= 8 200
imp 88 201
all 202
all 203
all 204
v n6
v n5
+ 206 207
= 208 20
+ 111 96
= 210 8
* 206 0
+ 212 111
* 207 0
+ 214 96
+ 213 215
+ 70 8
= 216 217
imp 211 218
imp 209 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
s 96
+ 228 0
= 229 111
imp 230 83
all 231
imp 232 83
= 8 20
imp 233 234
= 8 130
imp 116 236
s 228
+ 238 0
s 111
= 239 240
imp 241 83
all 242
imp 243 83
= 0 130
imp 244 245
+ 240 0
= 247 228
imp 248 83
all 249
imp 250 83
s 130
= 0 252
imp 251 253
imp 233 83
= 0 9
hyp
= 11 130
imp 258 83
all 259
imp 260 83
spec 173 0 257
spec 172 9 262
+ 252 0
= 264 8
imp 265 83
all 266
imp 267 83
imp 268 83
= 239 8
imp 270 83
all 271
imp 272 83
imp 273 83
= 11 228
imp 275 83
all 276
imp 277 83
imp 274 278
spec 184 9 257
spec 279 0 280
+ 20 238
+ 282 8
s 283
+ 284 0
= 285 283
imp 286 83
all 287
imp 288 83
+ 8 252
+ 290 0
spec 143 291 257
+ 228 8
+ 293 252
+ 294 0
= 295 283
imp 296 83
all 297
imp 298 83
= 285 294
imp 300 83
all 301
imp 302 83
s 240
+ 96 304
+ 305 20
s 306
+ 307 0
+ 240 20
+ 309 238
= 308 310
imp 311 83
all 312
imp 313 83
+ 310 0
= 315 8
imp 316 83
all 317
imp 318 83
= 308 8
imp 320 83
all 321
imp 322 83
imp 319 323
imp 314 324
s 207
s 326
+ 111 327
+ 328 96
s 329
+ 330 0
= 331 20
imp 332 83
all 333
imp 334 83
= 331 8
imp 336 83
all 337
imp 338 83
imp 92 339
imp 335 340
all 341
s 9
+ 131 343
s 291
spec 109 345 257
spec 342 344 346
spec 325 291 347
+ 345 1
= 349 344
spec 301 1 257
+ 284 1
= 352 0
* 54 8
* 54 20
* 1 96
s 54
s 357
+ 356 358
+ 355 359
+ 354 360
+ 55 361
= 0 294
= 294 0
* 1 8
+ 356 54
+ 355 366
+ 365 367
+ 55 368
+ 356 357
+ 199 370
+ 354 371
+ 51 372
+ 369 373
+ 368 372
= 375 361
+ 54 1
= 377 54
* 54 96
* 1 111
+ 380 54
+ 379 381
+ 199 382
+ 380 357
+ 356 384
+ 355 385
+ 383 386
+ 380 358
+ 379 388
+ 355 389
= 387 390
+ 55 383
+ 51 386
+ 392 393
+ 55 390
= 394 395
imp 391 396
imp 378 397
* 54 111
* 1 207
+ 400 54
+ 399 401
+ 356 402
+ 400 357
+ 380 404
+ 379 405
+ 403 406
= 407 8
+ 55 403
+ 51 406
+ 409 410
+ 55 8
= 411 412
imp 408 413
imp 378 414
all 415
= 377 20
* 54 207
* 1 206
+ 419 54
+ 418 420
+ 380 421
+ 419 357
+ 400 423
+ 399 424
+ 422 425
= 426 8
+ 55 422
+ 51 425
+ 428 429
= 430 217
imp 427 431
imp 417 432
all 433
all 434
* 54 206
v n7
* 1 437
+ 438 54
+ 436 439
+ 400 440
+ 441 96
= 442 8
+ 55 441
+ 51 96
+ 444 445
= 446 217
imp 443 447
imp 417 448
all 449
all 450
all 451
+ 55 111
+ 453 445
= 454 217
imp 211 455
imp 417 456
all 457
all 458
all 459
all 460
+ 54 207
= 462 20
+ 453 215
= 464 217
imp 211 465
imp 463 466
all 467
all 468
all 469
all 470
all 471
spec 226 54 257
spec 472 1 473
spec 461 368 474
spec 452 372 475
spec 435 54 476
spec 416 361 477
spec 398 0 478
spec 3 54 257
mp 378 479 480
+ 367 371
= 482 360
+ 1 54
= 484 54
+ 382 385
= 486 389
+ 51 382
+ 55 385
+ 488 489
+ 55 389
= 490 491
imp 487 492
imp 485 493
+ 402 405
= 495 8
+ 51 402
+ 55 405
+ 497 498
= 499 412
imp 496 500
imp 485 501
all 502
= 484 20
+ 421 424
= 505 8
+ 51 421
+ 55 424
+ 507 508
= 509 217
imp 506 510
imp 504 511
all 512
all 513
+ 440 96
= 515 8
+ 51 440
+ 55 96
+ 517 518
= 519 217
imp 516 520
imp 504 521
all 522
all 523
all 524
+ 51 111
+ 526 518
= 527 217
imp 211 528
imp 504 529
all 530
all 531
all 532
all 533
+ 1 207
= 535 20
+ 526 215
= 537 217
imp 211 538
imp 536 539
all 540
all 541
all 542
all 543
all 544
spec 226 1 257
spec 545 54 546
spec 534 367 547
spec 525 371 548
spec 514 54 549
spec 503 360 550
spec 494 8 551
spec 6 54 257
mp 485 552 553
+ 366 370
= 555 359
+ 381 384
= 557 388
+ 55 381
+ 51 384
+ 559 560
+ 55 388
= 561 562
imp 558 563
imp 378 564
+ 401 404
= 566 8
+ 55 401
+ 51 404
+ 568 569
= 570 412
imp 567 571
imp 378 572
all 573
+ 420 423
= 575 8
+ 55 420
+ 51 423
+ 577 578
= 579 217
imp 576 580
imp 417 581
all 582
all 583
+ 439 96
= 585 8
+ 55 439
+ 587 445
= 588 217
imp 586 589
imp 417 590
all 591
all 592
all 593
spec 461 366 474
spec 594 370 595
spec 584 54 596
spec 574 359 597
spec 565 20 598
mp 378 599 480
+ 54 357
= 601 358
+ 1 1
= 603 1
+ 51 54
+ 51 357
+ 605 606
+ 51 358
= 607 608
imp 602 609
imp 604 610
= 601 8
+ 51 8
= 607 613
imp 612 614
imp 604 615
all 616
= 603 20
= 607 217
imp 612 619
imp 618 620
all 621
all 622
+ 54 96
= 624 8
+ 605 445
= 626 217
imp 625 627
imp 618 628
all 629
all 630
all 631
+ 526 445
= 633 217
imp 211 634
imp 618 635
all 636
all 637
all 638
all 639
spec 545 1 546
spec 640 54 641
spec 632 357 642
spec 623 1 643
spec 617 358 644
spec 611 96 645
spec 3 1 257
mp 604 646 647
= 601 0
+ 357 54
= 650 0
+ 357 1
s 652
= 653 147
spec 3 357 257
refl 653
law 656
subst 654 652 357 655 657
addS 357 1
law 659
subst 651 653 358 658 660
+ 0 54
= 196 662
spec 18 54 257
spec 663 357 664
subst 649 650 358 661 665
mp 602 648 666
mp 556 600 667
mp 483 554 668
mp 376 481 669
= 343 373
= 131 369
+ 354 383
= 293 673
= 252 0
+ 673 0
= 294 676
imp 675 677
imp 674 678
= 309 8
= 238 0
= 310 11
imp 681 682
imp 680 683
all 684
+ 326 96
= 686 8
+ 686 20
= 688 11
imp 187 689
imp 687 690
all 691
all 692
spec 194 131 257
spec 693 343 694
spec 685 369 695
spec 679 373 696
= 293 0
+ 51 368
+ 356 1
+ 199 700
+ 365 701
+ 55 702
+ 699 703
+ 368 702
= 705 368
+ 380 1
+ 356 707
+ 199 708
+ 383 709
= 710 383
+ 51 383
+ 55 709
+ 712 713
= 714 392
imp 711 715
imp 485 716
+ 400 1
+ 380 718
+ 356 719
+ 403 720
= 721 8
+ 51 403
+ 55 720
+ 723 724
= 725 412
imp 722 726
imp 485 727
all 728
+ 419 1
+ 400 730
+ 380 731
+ 422 732
= 733 8
+ 51 422
+ 55 732
+ 735 736
= 737 217
imp 734 738
imp 504 739
all 740
all 741
+ 51 441
+ 743 518
= 744 217
imp 443 745
imp 504 746
all 747
all 748
all 749
spec 534 368 547
spec 750 702 751
spec 742 54 752
spec 729 368 753
spec 717 0 754
mp 485 755 553
+ 367 701
= 757 367
+ 382 708
= 759 382
+ 51 708
+ 488 761
= 762 488
imp 760 763
imp 604 764
+ 402 719
= 766 8
+ 51 719
+ 497 768
= 769 613
imp 767 770
imp 604 771
all 772
+ 421 731
= 774 8
+ 51 731
+ 507 776
= 777 217
imp 775 778
imp 618 779
all 780
all 781
+ 517 445
= 783 217
imp 516 784
imp 618 785
all 786
all 787
all 788
spec 640 367 641
spec 789 701 790
spec 782 1 791
spec 773 367 792
spec 765 8 793
mp 604 794 647
+ 366 700
= 796 366
+ 381 707
= 798 381
+ 51 707
+ 559 800
= 801 559
imp 799 802
imp 378 803
+ 401 718
= 805 8
+ 51 718
+ 568 807
= 808 412
imp 806 809
imp 378 810
all 811
+ 420 730
= 813 8
+ 51 730
+ 577 815
= 816 217
imp 814 817
imp 417 818
all 819
all 820
spec 594 700 595
spec 821 54 822
spec 812 366 823
spec 804 20 824
mp 378 825 480
+ 51 1
+ 605 827
= 828 605
imp 378 829
imp 604 830
= 377 8
= 828 613
imp 832 833
imp 604 834
all 835
= 828 217
imp 832 837
imp 618 838
all 839
all 840
spec 632 1 642
spec 841 1 842
spec 836 54 843
spec 831 96 844
mp 604 845 647
mp 378 846 480
mp 797 826 847
mp 758 795 848
mp 706 756 849
= 0 703
= 130 699
+ 365 383
= 228 853
+ 853 0
= 293 855
imp 88 856
imp 854 857
= 240 8
= 309 11
imp 187 860
imp 859 861
all 862
= 326 8
+ 326 20
= 865 11
imp 187 866
imp 864 867
all 868
all 869
spec 194 130 257
spec 870 0 871
spec 863 699 872
spec 858 703 873
= 228 0
+ 54 20
= 624 0
+ 199 366
+ 365 878
+ 51 879
+ 355 700
+ 365 881
+ 51 882
+ 880 883
+ 879 882
= 885 368
+ 356 381
+ 199 887
+ 379 707
+ 199 889
+ 888 890
= 891 383
+ 51 888
+ 51 890
+ 893 894
= 895 712
imp 892 896
imp 604 897
+ 380 401
+ 356 899
+ 399 718
+ 356 901
+ 900 902
= 903 8
+ 51 900
+ 51 902
+ 905 906
= 907 613
imp 904 908
imp 604 909
all 910
+ 400 420
+ 380 912
+ 418 730
+ 380 914
+ 913 915
= 916 8
+ 51 913
+ 51 915
+ 918 919
= 920 217
imp 917 921
imp 618 922
all 923
all 924
+ 419 439
+ 400 926
+ 927 96
= 928 8
+ 51 927
+ 930 445
= 931 217
imp 929 932
imp 618 933
all 934
all 935
all 936
spec 640 879 641
spec 937 882 938
spec 925 1 939
spec 911 368 940
spec 898 0 941
mp 604 942 647
+ 878 881
= 944 367
+ 887 889
= 946 382
+ 51 887
+ 51 889
+ 948 949
= 950 488
imp 947 951
imp 604 952
+ 899 901
= 954 8
+ 51 899
+ 51 901
+ 956 957
= 958 613
imp 955 959
imp 604 960
all 961
+ 912 914
= 963 8
+ 51 912
+ 51 914
+ 965 966
= 967 217
imp 964 968
imp 618 969
all 970
all 971
+ 926 96
= 973 8
+ 51 926
+ 975 445
= 976 217
imp 974 977
imp 618 978
all 979
all 980
all 981
spec 640 878 641
spec 982 881 983
spec 972 1 984
spec 962 367 985
spec 953 8 986
mp 604 987 647
+ 51 381
+ 55 707
+ 989 990
= 991 559
imp 799 992
imp 485 993
+ 51 401
+ 55 718
+ 995 996
= 997 412
imp 806 998
imp 485 999
all 1000
+ 51 420
+ 55 730
+ 1002 1003
= 1004 217
imp 814 1005
imp 504 1006
all 1007
all 1008
+ 51 439
+ 1010 518
= 1011 217
imp 586 1012
imp 504 1013
all 1014
all 1015
all 1016
spec 534 366 547
spec 1017 700 1018
spec 1009 54 1019
spec 1001 366 1020
spec 994 20 1021
mp 485 1022 553
mp 797 1023 847
mp 945 988 1024
mp 886 943 1025
= 20 883
= 54 880
+ 365 888
= 54 1029
= 96 0
+ 1029 0
= 624 1032
imp 1031 1033
imp 1030 1034
= 54 8
= 111 0
+ 54 111
= 1038 11
imp 1037 1039
imp 1036 1040
all 1041
= 876 11
imp 187 1043
imp 1036 1044
all 1045
all 1046
spec 194 54 257
spec 1047 20 1048
spec 1042 880 1049
spec 1035 883 1050
= 54 879
= 54 0
+ 365 0
= 54 1054
imp 1053 1055
spec 204 0 257
spec 203 54 1057
spec 1056 879 1058
= 54 878
= 54 200
imp 1053 1061
+ 356 0
= 8 1063
imp 88 1064
all 1065
spec 204 8 257
spec 1066 54 1067
spec 1062 878 1068
= 54 366
= 54 1063
imp 1053 1071
+ 380 0
= 8 1073
imp 88 1074
all 1075
spec 204 20 257
spec 1076 54 1077
spec 1072 366 1078
= 54 54
= 54 1073
imp 1053 1081
+ 400 0
= 8 1083
imp 88 1084
all 1085
spec 204 96 257
spec 1086 54 1087
spec 1082 54 1088
refl 54
law 1090
mp 1080 1089 1091
mp 1070 1079 1092
mp 1060 1069 1093
mp 1052 1059 1094
mp 1028 1051 1095
+ 365 890
= 0 1097
= 1097 0
+ 1 20
spec 6 20 257
+ 1 882
+ 1 890
= 1103 5
= 890 0
+ 1 881
+ 1 889
= 1107 5
= 889 0
+ 20 1
add0 20
law 1111
+ 20 700
+ 96 707
= 1114 97
= 707 0
add0 1
law 1117
= 707 2
spec 52 96 257
refl 700
law 1121
subst 1119 356 1 1120 1122
subst 1116 603 1 1118 1123
refl 1113
law 1125
subst 1115 700 1 1124 1126
+ 0 707
= 889 1128
spec 56 20 257
refl 881
law 1131
subst 1129 355 20 1130 1132
subst 1109 1113 1110 1127 1133
subst 1109 1110 20 1112 1134
refl 1106
law 1136
subst 1108 881 20 1135 1137
+ 0 889
= 890 1139
spec 52 8 257
refl 882
law 1142
subst 1140 365 1 1141 1143
subst 1105 1106 1100 1138 1144
subst 1105 1100 20 1101 1145
refl 1102
law 1147
subst 1104 882 20 1146 1148
+ 0 890
= 1097 1150
spec 52 0 257
refl 883
law 1153
subst 1151 51 1 1152 1154
subst 1099 1102 1100 1149 1155
subst 1099 1100 20 1101 1156
subst 1098 883 20 1157 1154
mp 1027 1096 1158
subst 877 884 699 1026 1159
spec 197 20 257
subst 875 876 699 1160 1161
mp 852 874 1162
+ 354 709
= 0 1164
= 1164 0
add0 0
law 1167
+ 0 702
+ 8 709
= 1170 11
= 709 0
+ 1 701
+ 1 708
= 1174 5
= 708 0
+ 1 700
+ 1 707
= 1178 5
refl 1177
law 1180
subst 1179 700 1 1124 1181
= 708 1128
spec 52 20 257
refl 701
law 1185
subst 1183 199 1 1184 1186
subst 1176 1177 603 1182 1187
subst 1176 603 1 1118 1188
refl 1173
law 1190
subst 1175 701 1 1189 1191
+ 0 708
= 709 1193
refl 702
law 1195
subst 1194 365 1 1141 1196
subst 1172 1173 603 1192 1197
subst 1172 603 1 1118 1198
refl 1169
law 1200
subst 1171 702 1 1199 1201
+ 0 709
= 1164 1203
spec 56 0 257
refl 703
law 1206
subst 1204 55 0 1205 1207
subst 1166 1169 2 1202 1208
subst 1166 2 0 1168 1209
subst 1165 703 0 1210 1207
mp 851 1163 1211
subst 698 704 369 850 1212
mp 672 697 1213
+ 54 9
+ 54 130
= 1216 0
+ 354 878
+ 51 1218
+ 880 1219
+ 879 1218
= 1221 372
+ 355 887
+ 888 1223
= 1224 386
+ 51 1223
+ 893 1226
= 1227 393
imp 1225 1228
imp 604 1229
+ 379 899
+ 900 1231
= 1232 8
+ 51 1231
+ 905 1234
= 1235 613
imp 1233 1236
imp 604 1237
all 1238
+ 399 912
+ 913 1240
= 1241 8
+ 51 1240
+ 918 1243
= 1244 217
imp 1242 1245
imp 618 1246
all 1247
all 1248
spec 937 1218 938
spec 1249 1 1250
spec 1239 372 1251
spec 1230 0 1252
mp 604 1253 647
+ 878 878
= 1255 371
+ 887 887
= 1257 385
+ 55 887
+ 948 1259
= 1260 489
imp 1258 1261
imp 485 1262
+ 899 899
= 1264 8
+ 55 899
+ 956 1266
= 1267 412
imp 1265 1268
imp 485 1269
all 1270
+ 912 912
= 1272 8
+ 55 912
+ 965 1274
= 1275 217
imp 1273 1276
imp 504 1277
all 1278
all 1279
+ 975 518
= 1281 217
imp 974 1282
imp 504 1283
all 1284
all 1285
all 1286
spec 534 878 547
spec 1287 878 1288
spec 1280 54 1289
spec 1271 371 1290
spec 1263 8 1291
mp 485 1292 553
+ 366 366
= 1294 370
+ 381 381
= 1296 384
+ 989 989
= 1298 560
imp 1297 1299
imp 604 1300
+ 401 401
= 1302 8
+ 995 995
= 1304 613
imp 1303 1305
imp 604 1306
all 1307
+ 420 420
= 1309 8
+ 1002 1002
= 1311 217
imp 1310 1312
imp 618 1313
all 1314
all 1315
+ 1010 445
= 1317 217
imp 586 1318
imp 618 1319
all 1320
all 1321
all 1322
spec 640 366 641
spec 1323 366 1324
spec 1316 1 1325
spec 1308 370 1326
spec 1301 20 1327
mp 604 1328 647
+ 54 54
= 1330 357
+ 605 605
= 1332 606
imp 1331 1333
imp 604 1334
= 1330 8
= 1332 613
imp 1336 1337
imp 604 1338
all 1339
= 1332 217
imp 1336 1341
imp 618 1342
all 1343
all 1344
spec 632 54 642
spec 1345 1 1346
spec 1340 357 1347
spec 1335 96 1348
mp 604 1349 647
= 1330 0
s 377
= 1352 147
refl 1352
law 1354
subst 1353 377 54 480 1355
addS 54 1
law 1357
subst 1351 1352 357 1356 1358
mp 1331 1350 1359
mp 1295 1329 1360
mp 1256 1293 1361
mp 1222 1254 1362
= 9 1219
= 130 0
= 1216 1032
imp 1365 1366
imp 1030 1367
+ 54 228
= 1369 11
imp 875 1370
imp 1036 1371
all 1372
spec 1047 9 1048
spec 1373 880 1374
spec 1368 1219 1375
mp 1028 1376 1095
+ 54 8
= 876 0
+ 354 701
+ 51 1380
+ 880 1381
+ 879 1380
= 1383 1218
+ 355 708
+ 888 1385
= 1386 1223
+ 51 1385
+ 893 1388
= 1389 1226
imp 1387 1390
imp 604 1391
+ 379 719
+ 900 1393
= 1394 8
+ 51 1393
+ 905 1396
= 1397 613
imp 1395 1398
imp 604 1399
all 1400
+ 399 731
+ 913 1402
= 1403 8
+ 51 1402
+ 918 1405
= 1406 217
imp 1404 1407
imp 618 1408
all 1409
all 1410
spec 937 1380 938
spec 1411 1 1412
spec 1401 1218 1413
spec 1392 0 1414
mp 604 1415 647
+ 878 701
= 1417 878
+ 887 708
= 1419 887
+ 55 708
+ 948 1421
= 1422 1259
imp 1420 1423
imp 485 1424
+ 899 719
= 1426 8
+ 55 719
+ 956 1428
= 1429 412
imp 1427 1430
imp 485 1431
all 1432
+ 912 731
= 1434 8
+ 55 731
+ 965 1436
= 1437 217
imp 1435 1438
imp 504 1439
all 1440
all 1441
spec 1287 701 1288
spec 1442 54 1443
spec 1433 878 1444
spec 1425 8 1445
mp 485 1446 553
+ 989 800
= 1448 989
imp 799 1449
imp 604 1450
+ 995 807
= 1452 613
imp 806 1453
imp 604 1454
all 1455
+ 1002 815
= 1457 217
imp 814 1458
imp 618 1459
all 1460
all 1461
spec 1323 700 1324
spec 1462 1 1463
spec 1456 366 1464
spec 1451 20 1465
mp 604 1466 647
mp 797 1467 847
mp 1418 1447 1468
mp 1384 1416 1469
= 8 1381
= 876 1032
imp 187 1472
imp 1030 1473
= 624 11
imp 1031 1475
imp 1036 1476
all 1477
spec 1047 8 1048
spec 1478 880 1479
spec 1474 1381 1480
mp 1028 1481 1095
+ 365 1385
= 0 1483
= 1483 0
+ 1 8
spec 6 8 257
+ 1 1380
+ 1 1385
= 1489 5
= 1385 0
+ 8 1
add0 8
law 1493
+ 8 701
+ 20 708
= 1496 28
refl 1495
law 1498
subst 1497 701 1 1189 1499
= 1385 1193
spec 56 8 257
refl 1380
law 1503
subst 1501 354 8 1502 1504
subst 1491 1495 1492 1500 1505
subst 1491 1492 8 1494 1506
refl 1488
law 1508
subst 1490 1380 8 1507 1509
+ 0 1385
= 1483 1511
refl 1381
law 1513
subst 1512 51 1 1152 1514
subst 1485 1488 1486 1510 1515
subst 1485 1486 8 1487 1516
subst 1484 1381 8 1517 1514
mp 1471 1482 1518
subst 1379 1382 1219 1470 1519
spec 197 8 257
subst 1365 1378 1219 1520 1521
mp 1364 1377 1522
subst 1217 1220 373 1363 1523
spec 197 9 257
subst 675 1215 373 1524 1525
mp 671 1214 1526
subst 364 374 362 670 1527
refl 344
law 1529
subst 363 344 362 1528 1530
+ 51 702
+ 362 1532
+ 361 702
= 1534 361
+ 390 709
= 1536 390
+ 51 709
+ 395 1538
= 1539 395
imp 1537 1540
imp 378 1541
+ 400 358
+ 399 1543
+ 379 1544
+ 1545 720
= 1546 8
+ 55 1545
+ 51 720
+ 1548 1549
= 1550 412
imp 1547 1551
imp 378 1552
all 1553
+ 419 358
+ 418 1555
+ 399 1556
+ 1557 732
= 1558 8
+ 55 1557
+ 51 732
+ 1560 1561
= 1562 217
imp 1559 1563
imp 417 1564
all 1565
all 1566
+ 438 358
+ 436 1568
+ 418 1569
+ 1570 96
= 1571 8
+ 55 1570
+ 1573 445
= 1574 217
imp 1572 1575
imp 417 1576
all 1577
all 1578
all 1579
spec 461 361 474
spec 1580 702 1581
spec 1567 54 1582
spec 1554 361 1583
spec 1542 0 1584
mp 378 1585 480
+ 360 701
= 1587 360
+ 389 708
= 1589 389
+ 491 761
= 1591 491
imp 1590 1592
imp 378 1593
+ 1544 719
= 1595 8
+ 55 1544
+ 1597 768
= 1598 412
imp 1596 1599
imp 378 1600
all 1601
+ 1556 731
= 1603 8
+ 55 1556
+ 1605 776
= 1606 217
imp 1604 1607
imp 417 1608
all 1609
all 1610
+ 1569 96
= 1612 8
+ 55 1569
+ 1614 445
= 1615 217
imp 1613 1616
imp 417 1617
all 1618
all 1619
all 1620
spec 461 360 474
spec 1621 701 1622
spec 1611 54 1623
spec 1602 360 1624
spec 1594 8 1625
mp 378 1626 480
+ 359 700
= 1628 359
+ 388 707
= 1630 388
+ 562 800
= 1632 562
imp 1631 1633
imp 378 1634
+ 1543 718
= 1636 8
+ 55 1543
+ 1638 807
= 1639 412
imp 1637 1640
imp 378 1641
all 1642
+ 1555 730
= 1644 8
+ 55 1555
+ 1646 815
= 1647 217
imp 1645 1648
imp 417 1649
all 1650
all 1651
+ 1568 96
= 1653 8
+ 55 1568
+ 1655 445
= 1656 217
imp 1654 1657
imp 417 1658
all 1659
all 1660
all 1661
spec 461 359 474
spec 1662 700 1663
spec 1652 54 1664
spec 1643 359 1665
spec 1635 20 1666
mp 378 1667 480
+ 358 1
= 1669 358
+ 608 827
= 1671 608
imp 1670 1672
imp 604 1673
= 1669 8
= 1671 613
imp 1675 1676
imp 604 1677
all 1678
= 1671 217
imp 1675 1680
imp 618 1681
all 1682
all 1683
+ 358 96
= 1685 8
+ 608 445
= 1687 217
imp 1686 1688
imp 618 1689
all 1690
all 1691
all 1692
spec 640 358 641
spec 1693 1 1694
spec 1684 1 1695
spec 1679 358 1696
spec 1674 96 1697
mp 604 1698 647
spec 3 358 257
mp 1670 1699 1700
mp 1629 1668 1701
mp 1588 1627 1702
mp 1535 1586 1703
= 1 1532
= 345 362
+ 354 390
= 284 1707
= 1 0
+ 1707 0
= 352 1710
imp 1709 1711
imp 1708 1712
= 307 8
+ 307 1
= 1715 11
imp 1709 1716
imp 1714 1717
all 1718
= 330 8
+ 330 20
= 1721 11
imp 187 1722
imp 1720 1723
all 1724
all 1725
spec 194 345 257
spec 1726 1 1727
spec 1719 362 1728
spec 1713 1532 1729
= 284 0
+ 54 291
+ 54 283
= 1733 0
+ 355 370
+ 354 1735
+ 55 1736
+ 880 1737
+ 879 1736
= 1739 361
+ 379 384
+ 355 1741
+ 888 1742
= 1743 390
+ 55 1742
+ 893 1745
= 1746 395
imp 1744 1747
imp 485 1748
+ 399 404
+ 379 1750
+ 900 1751
= 1752 8
+ 55 1751
+ 905 1754
= 1755 412
imp 1753 1756
imp 485 1757
all 1758
+ 418 423
+ 399 1760
+ 913 1761
= 1762 8
+ 55 1761
+ 918 1764
= 1765 217
imp 1763 1766
imp 504 1767
all 1768
all 1769
+ 930 518
= 1771 217
imp 929 1772
imp 504 1773
all 1774
all 1775
all 1776
spec 534 879 547
spec 1777 1736 1778
spec 1770 54 1779
spec 1759 361 1780
spec 1749 0 1781
mp 485 1782 553
+ 878 1735
= 1784 360
+ 887 1741
= 1786 389
+ 55 1741
+ 948 1788
= 1789 491
imp 1787 1790
imp 485 1791
+ 899 1750
= 1793 8
+ 55 1750
+ 956 1795
= 1796 412
imp 1794 1797
imp 485 1798
all 1799
+ 912 1760
= 1801 8
+ 55 1760
+ 965 1803
= 1804 217
imp 1802 1805
imp 504 1806
all 1807
all 1808
spec 1287 1735 1288
spec 1809 54 1810
spec 1800 360 1811
spec 1792 8 1812
mp 485 1813 553
+ 55 384
+ 989 1815
= 1816 562
imp 558 1817
imp 485 1818
+ 55 404
+ 995 1820
= 1821 412
imp 567 1822
imp 485 1823
all 1824
+ 55 423
+ 1002 1826
= 1827 217
imp 576 1828
imp 504 1829
all 1830
all 1831
spec 1017 370 1018
spec 1832 54 1833
spec 1825 359 1834
spec 1819 20 1835
mp 485 1836 553
mp 556 1837 667
mp 1785 1814 1838
mp 1740 1783 1839
= 291 1737
= 283 0
= 1733 1032
imp 1842 1843
imp 1030 1844
= 306 0
+ 54 306
= 1847 11
imp 1846 1848
imp 1036 1849
all 1850
spec 1047 291 1048
spec 1851 880 1852
spec 1845 1737 1853
mp 1028 1854 1095
+ 51 1736
+ 1856 703
+ 1736 702
= 1858 1736
+ 1742 709
= 1860 1742
+ 51 1742
+ 1862 713
= 1863 1745
imp 1861 1864
imp 485 1865
+ 1751 720
= 1867 8
+ 51 1751
+ 1869 724
= 1870 412
imp 1868 1871
imp 485 1872
all 1873
+ 1761 732
= 1875 8
+ 51 1761
+ 1877 736
= 1878 217
imp 1876 1879
imp 504 1880
all 1881
all 1882
+ 438 357
+ 436 1884
+ 418 1885
+ 1886 96
= 1887 8
+ 51 1886
+ 1889 518
= 1890 217
imp 1888 1891
imp 504 1892
all 1893
all 1894
all 1895
spec 534 1736 547
spec 1896 702 1897
spec 1883 54 1898
spec 1874 1736 1899
spec 1866 0 1900
mp 485 1901 553
+ 1735 701
= 1903 1735
+ 1741 708
= 1905 1741
+ 1788 761
= 1907 1788
imp 1906 1908
imp 378 1909
+ 1750 719
= 1911 8
+ 1795 768
= 1913 412
imp 1912 1914
imp 378 1915
all 1916
+ 1760 731
= 1918 8
+ 1803 776
= 1920 217
imp 1919 1921
imp 417 1922
all 1923
all 1924
+ 1885 96
= 1926 8
+ 55 1885
+ 1928 445
= 1929 217
imp 1927 1930
imp 417 1931
all 1932
all 1933
all 1934
spec 461 1735 474
spec 1935 701 1936
spec 1925 54 1937
spec 1917 1735 1938
spec 1910 8 1939
mp 378 1940 480
+ 370 700
= 1942 370
+ 384 707
= 1944 384
+ 1815 800
= 1946 1815
imp 1945 1947
imp 378 1948
+ 404 718
= 1950 8
+ 1820 807
= 1952 412
imp 1951 1953
imp 378 1954
all 1955
+ 423 730
= 1957 8
+ 1826 815
= 1959 217
imp 1958 1960
imp 417 1961
all 1962
all 1963
+ 1884 96
= 1965 8
+ 55 1884
+ 1967 445
= 1968 217
imp 1966 1969
imp 417 1970
all 1971
all 1972
all 1973
spec 461 370 474
spec 1974 700 1975
spec 1964 54 1976
spec 1956 370 1977
spec 1949 20 1978
mp 378 1979 480
= 652 357
+ 606 827
= 1982 606
imp 1981 1983
imp 604 1984
= 652 8
= 1982 613
imp 1986 1987
imp 604 1988
all 1989
= 1982 217
imp 1986 1991
imp 618 1992
all 1993
all 1994
+ 357 96
= 1996 8
+ 606 445
= 1998 217
imp 1997 1999
imp 618 2000
all 2001
all 2002
all 2003
spec 640 357 641
spec 2004 1 2005
spec 1995 1 2006
spec 1990 357 2007
spec 1985 96 2008
mp 604 2009 647
mp 1981 2010 655
mp 1943 1980 2011
mp 1904 1941 2012
mp 1859 1902 2013
= 290 1856
+ 365 1742
= 282 2016
+ 2016 0
= 283 2018
imp 88 2019
imp 2017 2020
= 305 8
= 306 11
imp 187 2023
imp 2022 2024
all 2025
= 328 8
+ 328 20
= 2028 11
imp 187 2029
imp 2027 2030
all 2031
all 2032
spec 194 290 257
spec 2033 0 2034
spec 2026 1856 2035
spec 2021 703 2036
= 282 0
+ 365 1735
+ 51 2039
+ 1381 2040
+ 1380 2039
= 2042 1736
+ 199 1741
+ 1385 2044
= 2045 1742
+ 51 2044
+ 1388 2047
= 2048 1862
imp 2046 2049
imp 604 2050
+ 356 1750
+ 1393 2052
= 2053 8
+ 51 2052
+ 1396 2055
= 2056 613
imp 2054 2057
imp 604 2058
all 2059
+ 380 1760
+ 1402 2061
= 2062 8
+ 51 2061
+ 1405 2064
= 2065 217
imp 2063 2066
imp 618 2067
all 2068
all 2069
+ 438 1
+ 419 2071
+ 418 2072
+ 2073 96
= 2074 8
+ 51 2073
+ 2076 445
= 2077 217
imp 2075 2078
imp 618 2079
all 2080
all 2081
all 2082
spec 640 1380 641
spec 2083 2039 2084
spec 2070 1 2085
spec 2060 1736 2086
spec 2051 0 2087
mp 604 2088 647
+ 701 1735
= 2090 1735
+ 708 1741
= 2092 1741
+ 51 1741
+ 1421 2094
= 2095 1788
imp 2093 2096
imp 378 2097
+ 719 1750
= 2099 8
+ 51 1750
+ 1428 2101
= 2102 412
imp 2100 2103
imp 378 2104
all 2105
+ 731 1760
= 2107 8
+ 51 1760
+ 1436 2109
= 2110 217
imp 2108 2111
imp 417 2112
all 2113
all 2114
+ 2072 96
= 2116 8
+ 55 2072
+ 2118 445
= 2119 217
imp 2117 2120
imp 417 2121
all 2122
all 2123
all 2124
spec 461 701 474
spec 2125 1735 2126
spec 2115 54 2127
spec 2106 1735 2128
spec 2098 8 2129
mp 378 2130 480
+ 700 370
= 2132 370
+ 707 384
= 2134 384
+ 800 1815
= 2136 1815
imp 2135 2137
imp 485 2138
+ 718 404
= 2140 8
+ 807 1820
= 2142 412
imp 2141 2143
imp 485 2144
all 2145
+ 730 423
= 2147 8
+ 815 1826
= 2149 217
imp 2148 2150
imp 504 2151
all 2152
all 2153
+ 2071 96
= 2155 8
+ 51 2071
+ 2157 518
= 2158 217
imp 2156 2159
imp 504 2160
all 2161
all 2162
all 2163
spec 534 700 547
spec 2164 370 2165
spec 2154 54 2166
spec 2146 370 2167
spec 2139 20 2168
mp 485 2169 553
+ 1 357
= 2171 357
+ 827 606
= 2173 606
imp 2172 2174
imp 604 2175
= 2171 8
= 2173 613
imp 2177 2178
imp 604 2179
all 2180
= 2173 217
imp 2177 2182
imp 618 2183
all 2184
all 2185
+ 1 96
= 2187 8
+ 827 445
= 2189 217
imp 2188 2190
imp 618 2191
all 2192
all 2193
all 2194
spec 640 1 641
spec 2195 357 2196
spec 2186 1 2197
spec 2181 357 2198
spec 2176 96 2199
mp 604 2200 647
spec 6 357 257
mp 2172 2201 2202
mp 2133 2170 2203
mp 2091 2131 2204
mp 2043 2089 2205
= 252 2040
= 20 1483
+ 1483 0
= 282 2209
imp 681 2210
imp 2208 2211
= 304 0
= 305 11
imp 2213 2214
imp 186 2215
all 2216
= 111 8
= 117 11
imp 187 2219
imp 2218 2220
all 2221
all 2222
spec 194 8 257
spec 2223 252 2224
spec 2217 1381 2225
spec 2212 2040 2226
mp 1471 2227 1518
= 1369 0
+ 880 699
+ 879 368
= 2231 2039
+ 888 383
= 2233 2044
+ 893 712
= 2235 2047
imp 2234 2236
imp 604 2237
+ 900 403
= 2239 8
+ 905 723
= 2241 613
imp 2240 2242
imp 604 2243
all 2244
+ 913 422
= 2246 8
+ 918 735
= 2248 217
imp 2247 2249
imp 618 2250
all 2251
all 2252
spec 937 368 938
spec 2253 1 2254
spec 2245 2039 2255
spec 2238 0 2256
mp 604 2257 647
+ 878 367
= 2259 1735
+ 887 382
= 2261 1741
+ 948 488
= 2263 2094
imp 2262 2264
imp 604 2265
+ 899 402
= 2267 8
+ 956 497
= 2269 613
imp 2268 2270
imp 604 2271
all 2272
+ 912 421
= 2274 8
+ 965 507
= 2276 217
imp 2275 2277
imp 618 2278
all 2279
all 2280
spec 982 367 983
spec 2281 1 2282
spec 2273 1735 2283
spec 2266 8 2284
mp 604 2285 647
+ 989 559
= 2287 1815
imp 1297 2288
imp 485 2289
+ 995 568
= 2291 412
imp 1303 2292
imp 485 2293
all 2294
+ 1002 577
= 2296 217
imp 1310 2297
imp 504 2298
all 2299
all 2300
spec 1017 366 1018
spec 2301 54 2302
spec 2295 370 2303
spec 2290 20 2304
mp 485 2305 553
mp 1295 2306 1360
mp 2260 2286 2307
mp 2232 2258 2308
= 1369 1032
imp 875 2310
imp 1030 2311
= 240 0
+ 54 240
= 2314 11
imp 2313 2315
imp 1036 2316
all 2317
spec 1047 130 1048
spec 2318 880 2319
spec 2312 699 2320
mp 1028 2321 1095
mp 852 2322 1162
subst 2229 2230 2040 2309 2323
spec 197 130 257
subst 681 1216 2040 2324 2325
mp 2207 2228 2326
subst 2038 2041 1856 2206 2327
mp 2015 2037 2328
mp 851 2329 1211
subst 1842 1857 1737 2014 2330
mp 1841 1855 2331
subst 1734 1738 362 1840 2332
spec 197 291 257
subst 1731 1732 362 2333 2334
mp 1706 1730 2335
= 1 702
= 1 1054
imp 1709 2338
spec 203 1 1057
spec 2339 702 2340
= 1 701
= 1 200
imp 1709 2343
spec 1066 1 1067
spec 2344 701 2345
= 1 700
= 1 1063
imp 1709 2348
spec 1076 1 1077
spec 2349 700 2350
= 1 1
= 1 1073
imp 1709 2353
spec 1086 1 1087
spec 2354 1 2355
refl 1
law 2357
mp 2352 2356 2358
mp 2347 2351 2359
mp 2342 2346 2360
mp 2337 2341 2361
mp 1705 2336 2362
subst 353 1533 362 1704 2363
subst 353 362 344 1531 2364
mp 350 351 2365
intro 2366
mp 303 348 2367
+ 293 0
= 2369 282
imp 2370 83
all 2371
imp 2372 83
+ 309 0
= 2374 305
imp 2375 83
all 2376
imp 2377 83
+ 305 8
= 315 2379
imp 2380 83
all 2381
imp 2382 83
imp 273 2383
imp 2378 2384
+ 686 0
= 2386 328
imp 2387 83
all 2388
imp 2389 83
+ 688 0
+ 328 8
= 2391 2392
imp 2393 83
all 2394
imp 2395 83
imp 92 2396
imp 2390 2397
all 2398
s 206
+ 2400 111
+ 2401 0
= 2402 96
imp 2403 83
all 2404
imp 2405 83
+ 2401 20
+ 2407 0
= 2408 119
imp 2409 83
all 2410
imp 2411 83
imp 92 2412
imp 2406 2413
all 2414
all 2415
spec 128 131 257
spec 2416 290 2417
spec 2399 343 2418
spec 2385 0 2419
= 11 238
imp 2421 83
all 2422
imp 2423 83
= 229 20
imp 2425 83
all 2426
imp 2427 83
= 247 96
imp 2429 83
all 2430
imp 2431 83
= 2374 119
imp 2433 83
all 2434
imp 2435 83
imp 92 2436
imp 2432 2437
+ 326 0
= 2439 111
imp 2440 83
all 2441
imp 2442 83
+ 865 0
+ 111 8
= 2444 2445
imp 2446 83
all 2447
imp 2448 83
imp 92 2449
imp 2443 2450
all 2451
+ 2400 0
= 2453 96
imp 2454 83
all 2455
imp 2456 83
+ 2400 20
+ 2458 0
= 2459 119
imp 2460 83
all 2461
imp 2462 83
imp 92 2463
imp 2457 2464
all 2465
all 2466
spec 128 130 257
spec 2467 8 2468
spec 2452 0 2469
spec 2438 252 2470
= 130 8
= 247 8
imp 2473 83
all 2474
imp 2475 83
imp 875 2476
spec 94 130 257
spec 2477 8 2478
= 0 20
refl 8
law 2481
subst 2480 8 130 257 2482
mp 2472 2479 2483
mp 2428 2471 2484
spec 94 0 257
spec 93 252 2486
mp 253 2487 257
mp 2424 2485 2488
mp 2373 2420 2489
mp 268 2490 257
mp 299 2368 2491
mp 289 292 2492
intro 2493
mp 269 281 2494
mp 261 263 2495
= 10 130
imp 2497 83
all 2498
imp 2499 83
imp 2500 83
spec 184 0 257
spec 183 9 2502
+ 293 130
s 2504
+ 2505 0
= 2506 2504
imp 2507 83
all 2508
imp 2509 83
+ 131 9
spec 143 2511 257
+ 282 9
+ 2513 0
= 2514 2504
imp 2515 83
all 2516
imp 2517 83
= 2506 2513
imp 2519 83
all 2520
imp 2521 83
+ 309 228
s 2523
+ 2524 0
+ 305 130
= 2525 2526
imp 2527 83
all 2528
imp 2529 83
+ 2526 0
= 2531 8
imp 2532 83
all 2533
imp 2534 83
= 2525 8
imp 2536 83
all 2537
imp 2538 83
imp 2535 2539
imp 2530 2540
+ 686 240
s 2542
+ 2543 0
= 2544 20
imp 2545 83
all 2546
imp 2547 83
= 2544 8
imp 2549 83
all 2550
imp 2551 83
imp 92 2552
imp 2548 2553
all 2554
+ 290 147
s 2511
spec 109 2557 257
spec 2555 2556 2558
spec 2541 2511 2559
+ 2557 1
= 2561 2556
spec 2520 1 257
+ 2505 1
= 2564 0
= 0 2513
= 2513 0
+ 55 879
+ 1856 2568
+ 1736 879
= 2570 361
+ 1742 888
= 2572 390
+ 55 888
+ 1862 2574
= 2575 395
imp 2573 2576
imp 485 2577
+ 1751 900
= 2579 8
+ 55 900
+ 1869 2581
= 2582 412
imp 2580 2583
imp 485 2584
all 2585
+ 1761 913
= 2587 8
+ 55 913
+ 1877 2589
= 2590 217
imp 2588 2591
imp 504 2592
all 2593
all 2594
spec 1896 879 1897
spec 2595 54 2596
spec 2586 361 2597
spec 2578 0 2598
mp 485 2599 553
+ 1735 878
= 2601 360
+ 1741 887
= 2603 389
+ 1788 948
= 2605 491
imp 2604 2606
imp 378 2607
+ 1750 899
= 2609 8
+ 1795 956
= 2611 412
imp 2610 2612
imp 378 2613
all 2614
+ 1760 912
= 2616 8
+ 1803 965
= 2618 217
imp 2617 2619
imp 417 2620
all 2621
all 2622
spec 1935 878 1936
spec 2623 54 2624
spec 2615 360 2625
spec 2608 8 2626
mp 378 2627 480
+ 370 366
= 2629 359
+ 384 381
= 2631 388
+ 1815 989
= 2633 562
imp 2632 2634
imp 378 2635
+ 404 401
= 2637 8
+ 1820 995
= 2639 412
imp 2638 2640
imp 378 2641
all 2642
+ 423 420
= 2644 8
+ 1826 1002
= 2646 217
imp 2645 2647
imp 417 2648
all 2649
all 2650
spec 1974 366 1975
spec 2651 54 2652
spec 2643 359 2653
spec 2636 20 2654
mp 378 2655 480
= 650 358
+ 606 605
= 2658 608
imp 2657 2659
imp 604 2660
= 650 8
= 2658 613
imp 2662 2663
imp 604 2664
all 2665
= 2658 217
imp 2662 2667
imp 618 2668
all 2669
all 2670
spec 2004 54 2005
spec 2671 1 2672
spec 2666 358 2673
spec 2661 96 2674
mp 604 2675 647
mp 2657 2676 661
mp 2630 2656 2677
mp 2602 2628 2678
mp 2571 2600 2679
= 147 2568
= 9 0
= 2513 2018
imp 2682 2683
imp 2017 2684
= 2526 11
imp 1365 2686
imp 2022 2687
all 2688
spec 2033 147 2034
spec 2689 1856 2690
spec 2685 2568 2691
mp 2015 2692 2328
= 1378 0
+ 880 703
+ 879 702
= 2696 879
+ 888 709
= 2698 888
+ 893 713
= 2700 2574
imp 2699 2701
imp 485 2702
+ 900 720
= 2704 8
+ 905 724
= 2706 412
imp 2705 2707
imp 485 2708
all 2709
+ 913 732
= 2711 8
+ 918 736
= 2713 217
imp 2712 2714
imp 504 2715
all 2716
all 2717
spec 1777 702 1778
spec 2718 54 2719
spec 2710 879 2720
spec 2703 0 2721
mp 485 2722 553
+ 948 761
= 2724 948
imp 1420 2725
imp 604 2726
+ 956 768
= 2728 613
imp 1427 2729
imp 604 2730
all 2731
+ 965 776
= 2733 217
imp 1435 2734
imp 618 2735
all 2736
all 2737
spec 982 701 983
spec 2738 1 2739
spec 2732 878 2740
spec 2727 8 2741
mp 604 2742 647
mp 1418 2743 1468
mp 2697 2723 2744
= 1378 1032
imp 88 2746
imp 1030 2747
spec 1047 0 1048
spec 1046 880 2749
spec 2748 703 2750
mp 1028 2751 1095
mp 851 2752 1211
subst 2694 2695 2568 2745 2753
spec 197 0 257
subst 2682 196 2568 2754 2755
mp 2681 2693 2756
subst 2567 2569 362 2680 2757
refl 2556
law 2759
subst 2566 2556 362 2758 2760
= 2557 362
= 2505 1707
= 2564 1710
imp 1709 2764
imp 2763 2765
= 2524 8
+ 2524 1
= 2768 11
imp 1709 2769
imp 2767 2770
all 2771
= 2543 8
+ 2543 20
= 2774 11
imp 187 2775
imp 2773 2776
all 2777
all 2778
spec 194 2557 257
spec 2779 1 2780
spec 2772 362 2781
spec 2766 1532 2782
= 2505 0
+ 54 2511
+ 54 2504
= 2786 0
= 2511 1737
= 2504 0
= 2786 1032
imp 2789 2790
imp 1030 2791
= 2523 0
+ 54 2523
= 2794 11
imp 2793 2795
imp 1036 2796
all 2797
spec 1047 2511 1048
spec 2798 880 2799
spec 2792 1737 2800
mp 1028 2801 1095
+ 369 1219
+ 368 1218
= 2804 1736
+ 383 1223
= 2806 1742
+ 392 1226
= 2808 1745
imp 2807 2809
imp 378 2810
+ 403 1231
= 2812 8
+ 409 1234
= 2814 412
imp 2813 2815
imp 378 2816
all 2817
+ 422 1240
= 2819 8
+ 428 1243
= 2821 217
imp 2820 2822
imp 417 2823
all 2824
all 2825
spec 452 1218 475
spec 2826 54 2827
spec 2818 1736 2828
spec 2811 0 2829
mp 378 2830 480
+ 367 878
= 2832 1735
+ 382 887
= 2834 1741
+ 488 1259
= 2836 1788
imp 2835 2837
imp 485 2838
+ 402 899
= 2840 8
+ 497 1266
= 2842 412
imp 2841 2843
imp 485 2844
all 2845
+ 421 912
= 2847 8
+ 507 1274
= 2849 217
imp 2848 2850
imp 504 2851
all 2852
all 2853
spec 525 878 548
spec 2854 54 2855
spec 2846 1735 2856
spec 2839 8 2857
mp 485 2858 553
+ 559 989
= 2860 1815
imp 1297 2861
imp 378 2862
+ 568 995
= 2864 412
imp 1303 2865
imp 378 2866
all 2867
+ 577 1002
= 2869 217
imp 1310 2870
imp 417 2871
all 2872
all 2873
spec 594 366 595
spec 2874 54 2875
spec 2868 370 2876
spec 2863 20 2877
mp 378 2878 480
mp 1295 2879 1360
mp 2833 2859 2880
mp 2805 2831 2881
= 2504 676
imp 1365 2883
imp 674 2884
= 2523 11
imp 875 2886
imp 680 2887
all 2888
spec 693 9 694
spec 2889 369 2890
spec 2885 1219 2891
mp 672 2892 1213
mp 1364 2893 1522
subst 2789 2803 1737 2882 2894
mp 2788 2802 2895
subst 2787 1738 362 1840 2896
spec 197 2511 257
subst 2784 2785 362 2897 2898
mp 2762 2783 2899
mp 1705 2900 2362
subst 2565 1533 362 1704 2901
subst 2565 362 2556 2761 2902
mp 2562 2563 2903
intro 2904
mp 2522 2560 2905
+ 282 0
= 2907 293
imp 2908 83
all 2909
imp 2910 83
+ 305 0
= 2912 309
imp 2913 83
all 2914
imp 2915 83
+ 309 8
= 2531 2917
imp 2918 83
all 2919
imp 2920 83
imp 166 2921
imp 2916 2922
+ 328 0
= 2924 686
imp 2925 83
all 2926
imp 2927 83
+ 2028 0
+ 686 8
= 2929 2930
imp 2931 83
all 2932
imp 2933 83
imp 92 2934
imp 2928 2935
all 2936
s 2400
+ 207 2938
+ 2939 0
= 2940 96
imp 2941 83
all 2942
imp 2943 83
+ 2939 20
+ 2945 0
= 2946 119
imp 2947 83
all 2948
imp 2949 83
imp 92 2950
imp 2944 2951
all 2952
all 2953
spec 128 290 257
spec 2954 131 2955
spec 2937 147 2956
spec 2923 9 2957
= 28 228
imp 2959 83
all 2960
imp 2961 83
= 97 240
imp 2963 83
all 2964
imp 2965 83
+ 304 0
= 2967 8
imp 2968 83
all 2969
imp 2970 83
+ 240 8
= 2912 2972
imp 2973 83
all 2974
imp 2975 83
imp 2971 2976
imp 2966 2977
= 112 326
imp 2979 83
all 2980
imp 2981 83
+ 326 8
= 118 2983
imp 2984 83
all 2985
imp 2986 83
imp 92 2987
imp 2982 2988
all 2989
+ 207 0
= 2991 96
imp 2992 83
all 2993
imp 2994 83
+ 207 20
+ 2996 0
= 2997 119
imp 2998 83
all 2999
imp 3000 83
imp 92 3001
imp 2995 3002
all 3003
all 3004
spec 128 8 257
spec 3005 130 3006
spec 2990 252 3007
spec 2978 0 3008
imp 187 105
spec 94 8 257
spec 3010 130 3011
mp 236 3012 257
mp 2962 3009 3013
imp 681 2971
spec 94 252 257
spec 3015 0 3016
= 0 8
refl 0
law 3019
subst 3018 0 252 257 3020
mp 675 3017 3021
mp 273 3014 3022
mp 2911 2958 3023
mp 2500 3024 257
mp 2518 2906 3025
mp 2510 2512 3026
intro 3027
mp 2501 2503 3028
mp 166 2496 3029
intro 3030
imp 244 83
imp 2971 83
= 11 240
imp 3034 83
all 3035
imp 3036 83
imp 3033 3037
spec 184 130 257
spec 3038 228 3039
+ 96 240
s 3041
+ 3042 0
= 3043 3041
imp 3044 83
all 3045
imp 3046 83
+ 20 228
spec 143 3048 257
+ 111 238
+ 3050 0
= 3051 3041
imp 3052 83
all 3053
imp 3054 83
= 3043 3050
imp 3056 83
all 3057
imp 3058 83
+ 111 326
s 3060
+ 3061 0
+ 207 304
= 3062 3063
imp 3064 83
all 3065
imp 3066 83
+ 3063 0
= 3068 8
imp 3069 83
all 3070
imp 3071 83
= 3062 8
imp 3073 83
all 3074
imp 3075 83
imp 3072 3076
imp 3067 3077
+ 207 2400
s 3079
+ 3080 0
= 3081 20
imp 3082 83
all 3083
imp 3084 83
= 3081 8
imp 3086 83
all 3087
imp 3088 83
imp 92 3089
imp 3085 3090
all 3091
+ 96 252
s 3048
spec 109 3094 257
spec 3092 3093 3095
spec 3078 3048 3096
+ 3094 1
= 3098 3093
spec 3057 1 257
+ 3042 1
= 3101 0
+ 379 357
+ 355 3103
+ 365 3104
+ 51 3105
= 0 3050
= 3050 0
+ 379 1
+ 199 3109
+ 365 3110
+ 51 3111
+ 3112 2040
+ 3111 2039
= 3114 3105
+ 399 1
+ 356 3116
+ 199 3117
+ 3118 2044
+ 399 357
+ 379 3120
+ 199 3121
= 3119 3122
+ 51 3118
+ 3124 2047
+ 51 3122
= 3125 3126
imp 3123 3127
imp 604 3128
+ 418 1
+ 380 3130
+ 356 3131
+ 3132 2052
= 3133 8
+ 51 3132
+ 3135 2055
= 3136 613
imp 3134 3137
imp 604 3138
all 3139
+ 436 1
+ 400 3141
+ 380 3142
+ 3143 2061
= 3144 8
+ 51 3143
+ 3146 2064
= 3147 217
imp 3145 3148
imp 618 3149
all 3150
all 3151
* 54 437
+ 3153 1
+ 419 3154
+ 400 3155
+ 3156 96
= 3157 8
+ 51 3156
+ 3159 445
= 3160 217
imp 3158 3161
imp 618 3162
all 3163
all 3164
all 3165
spec 640 3111 641
spec 3166 2039 3167
spec 3152 1 3168
spec 3140 3105 3169
spec 3129 0 3170
mp 604 3171 647
+ 3110 1735
= 3173 3104
+ 3117 1741
= 3175 3121
+ 51 3117
+ 3177 2094
+ 51 3121
= 3178 3179
imp 3176 3180
imp 604 3181
+ 3131 1750
= 3183 8
+ 51 3131
+ 3185 2101
= 3186 613
imp 3184 3187
imp 604 3188
all 3189
+ 3142 1760
= 3191 8
+ 51 3142
+ 3193 2109
= 3194 217
imp 3192 3195
imp 618 3196
all 3197
all 3198
+ 3155 96
= 3200 8
+ 51 3155
+ 3202 445
= 3203 217
imp 3201 3204
imp 618 3205
all 3206
all 3207
all 3208
spec 640 3110 641
spec 3209 1735 3210
spec 3199 1 3211
spec 3190 3104 3212
spec 3182 8 3213
mp 604 3214 647
+ 3109 370
= 3216 3103
+ 3116 384
= 3218 3120
+ 51 3116
+ 3220 1815
+ 55 3120
= 3221 3222
imp 3219 3223
imp 485 3224
+ 3130 404
= 3226 8
+ 51 3130
+ 3228 1820
= 3229 412
imp 3227 3230
imp 485 3231
all 3232
+ 3141 423
= 3234 8
+ 51 3141
+ 3236 1826
= 3237 217
imp 3235 3238
imp 504 3239
all 3240
all 3241
+ 3154 96
= 3243 8
+ 51 3154
+ 3245 518
= 3246 217
imp 3244 3247
imp 504 3248
all 3249
all 3250
all 3251
spec 534 3109 547
spec 3252 370 3253
spec 3242 54 3254
spec 3233 3103 3255
spec 3225 20 3256
mp 485 3257 553
+ 55 1
+ 3259 606
+ 55 357
= 3260 3261
imp 2172 3262
imp 378 3263
= 3260 412
imp 2177 3265
imp 378 3266
all 3267
= 3260 217
imp 2177 3269
imp 417 3270
all 3271
all 3272
+ 3259 445
= 3274 217
imp 2188 3275
imp 417 3276
all 3277
all 3278
all 3279
spec 461 1 474
spec 3280 357 3281
spec 3273 54 3282
spec 3268 357 3283
spec 3264 96 3284
mp 378 3285 480
mp 2172 3286 2202
mp 3217 3258 3287
mp 3174 3215 3288
mp 3115 3172 3289
= 96 3112
+ 365 3118
= 111 3292
+ 3292 0
= 3050 3294
imp 681 3295
imp 3293 3296
= 207 8
= 3063 11
imp 2213 3299
imp 3298 3300
all 3301
= 206 8
+ 206 20
= 3304 11
imp 187 3305
imp 3303 3306
all 3307
all 3308
spec 194 96 257
spec 3309 252 3310
spec 3302 3112 3311
spec 3297 2040 3312
= 0 3292
= 3292 0
spec 6 96 257
+ 1 3111
+ 1 3118
= 3318 5
= 3118 0
+ 1 3110
+ 1 3117
= 3322 5
= 3117 0
+ 1 3109
+ 1 3116
= 3326 5
= 3116 0
+ 96 1
add0 96
law 3330
= 3116 2
spec 56 96 257
refl 3109
law 3334
subst 3332 379 96 3333 3335
subst 3328 3329 96 3331 3336
refl 3325
law 3338
subst 3327 3109 96 3337 3339
+ 0 3116
= 3117 3341
refl 3110
law 3343
subst 3342 199 1 1184 3344
subst 3324 3325 2187 3340 3345
subst 3324 2187 96 3316 3346
refl 3321
law 3348
subst 3323 3110 96 3347 3349
+ 0 3117
= 3118 3351
refl 3111
law 3353
subst 3352 365 1 1141 3354
subst 3320 3321 2187 3350 3355
subst 3320 2187 96 3316 3356
refl 3317
law 3358
subst 3319 3111 96 3357 3359
+ 0 3118
= 3292 3361
refl 3112
law 3363
subst 3362 51 1 1152 3364
subst 3315 3317 2187 3360 3365
subst 3315 2187 96 3316 3366
subst 3314 3112 96 3367 3364
mp 3291 3313 3368
mp 2207 3369 2326
subst 3108 3113 3106 3290 3370
refl 3093
law 3372
subst 3107 3093 3106 3371 3373
+ 3106 1532
+ 3105 702
= 3376 3105
+ 3122 709
= 3378 3122
+ 3126 1538
= 3380 3126
imp 3379 3381
imp 604 3382
+ 418 357
+ 399 3384
+ 356 3385
+ 3386 720
= 3387 8
+ 51 3386
+ 3389 1549
= 3390 613
imp 3388 3391
imp 604 3392
all 3393
+ 436 357
+ 418 3395
+ 380 3396
+ 3397 732
= 3398 8
+ 51 3397
+ 3400 1561
= 3401 217
imp 3399 3402
imp 618 3403
all 3404
all 3405
+ 3153 357
+ 436 3407
+ 400 3408
+ 3409 96
= 3410 8
+ 51 3409
+ 3412 445
= 3413 217
imp 3411 3414
imp 618 3415
all 3416
all 3417
all 3418
spec 640 3105 641
spec 3419 702 3420
spec 3406 1 3421
spec 3394 3105 3422
spec 3383 0 3423
mp 604 3424 647
+ 3104 701
= 3426 3104
+ 3121 708
= 3428 3121
+ 3179 761
= 3430 3179
imp 3429 3431
imp 604 3432
+ 3385 719
= 3434 8
+ 51 3385
+ 3436 768
= 3437 613
imp 3435 3438
imp 604 3439
all 3440
+ 3396 731
= 3442 8
+ 51 3396
+ 3444 776
= 3445 217
imp 3443 3446
imp 618 3447
all 3448
all 3449
+ 3408 96
= 3451 8
+ 51 3408
+ 3453 445
= 3454 217
imp 3452 3455
imp 618 3456
all 3457
all 3458
all 3459
spec 640 3104 641
spec 3460 701 3461
spec 3450 1 3462
spec 3441 3104 3463
spec 3433 8 3464
mp 604 3465 647
+ 3103 700
= 3467 3103
+ 3120 707
= 3469 3120
+ 3222 800
= 3471 3222
imp 3470 3472
imp 378 3473
+ 3384 718
= 3475 8
+ 55 3384
+ 3477 807
= 3478 412
imp 3476 3479
imp 378 3480
all 3481
+ 3395 730
= 3483 8
+ 55 3395
+ 3485 815
= 3486 217
imp 3484 3487
imp 417 3488
all 3489
all 3490
+ 3407 96
= 3492 8
+ 55 3407
+ 3494 445
= 3495 217
imp 3493 3496
imp 417 3497
all 3498
all 3499
all 3500
spec 461 3103 474
spec 3501 700 3502
spec 3491 54 3503
spec 3482 3103 3504
spec 3474 20 3505
mp 378 3506 480
+ 3261 827
= 3508 3261
imp 1981 3509
imp 378 3510
= 3508 412
imp 1986 3512
imp 378 3513
all 3514
= 3508 217
imp 1986 3516
imp 417 3517
all 3518
all 3519
+ 3261 445
= 3521 217
imp 1997 3522
imp 417 3523
all 3524
all 3525
all 3526
spec 461 357 474
spec 3527 1 3528
spec 3520 54 3529
spec 3515 357 3530
spec 3511 96 3531
mp 378 3532 480
mp 1981 3533 655
mp 3468 3507 3534
mp 3427 3466 3535
mp 3377 3425 3536
= 3094 3106
+ 365 3122
= 3042 3539
+ 3539 0
= 3101 3541
imp 1709 3542
imp 3540 3543
= 3061 8
+ 3061 1
= 3546 11
imp 1709 3547
imp 3545 3548
all 3549
= 3080 8
+ 3080 20
= 3552 11
imp 187 3553
imp 3551 3554
all 3555
all 3556
spec 194 3094 257
spec 3557 1 3558
spec 3550 3106 3559
spec 3544 1532 3560
= 3042 0
+ 54 3048
+ 54 3041
= 3564 0
+ 379 54
+ 355 3566
+ 365 3567
+ 51 3568
+ 880 3569
+ 879 3568
= 3571 3105
+ 399 54
+ 379 3573
+ 199 3574
+ 888 3575
= 3576 3122
+ 51 3575
+ 893 3578
= 3579 3126
imp 3577 3580
imp 604 3581
+ 418 54
+ 399 3583
+ 356 3584
+ 900 3585
= 3586 8
+ 51 3585
+ 905 3588
= 3589 613
imp 3587 3590
imp 604 3591
all 3592
+ 436 54
+ 418 3594
+ 380 3595
+ 913 3596
= 3597 8
+ 51 3596
+ 918 3599
= 3600 217
imp 3598 3601
imp 618 3602
all 3603
all 3604
spec 937 3568 938
spec 3605 1 3606
spec 3593 3105 3607
spec 3582 0 3608
mp 604 3609 647
+ 878 3567
= 3611 3104
+ 887 3574
= 3613 3121
+ 51 3574
+ 948 3615
= 3616 3179
imp 3614 3617
imp 604 3618
+ 899 3584
= 3620 8
+ 51 3584
+ 956 3622
= 3623 613
imp 3621 3624
imp 604 3625
all 3626
+ 912 3595
= 3628 8
+ 51 3595
+ 965 3630
= 3631 217
imp 3629 3632
imp 618 3633
all 3634
all 3635
spec 982 3567 983
spec 3636 1 3637
spec 3627 3104 3638
spec 3619 8 3639
mp 604 3640 647
+ 366 3566
= 3642 3103
+ 381 3573
= 3644 3120
+ 55 3573
+ 989 3646
= 3647 3222
imp 3645 3648
imp 485 3649
+ 401 3583
= 3651 8
+ 55 3583
+ 995 3653
= 3654 412
imp 3652 3655
imp 485 3656
all 3657
+ 420 3594
= 3659 8
+ 55 3594
+ 1002 3661
= 3662 217
imp 3660 3663
imp 504 3664
all 3665
all 3666
spec 1017 3566 1018
spec 3667 54 3668
spec 3658 3103 3669
spec 3650 20 3670
mp 485 3671 553
+ 55 54
+ 605 3673
= 3674 3261
imp 1331 3675
imp 485 3676
= 3674 412
imp 1336 3678
imp 485 3679
all 3680
= 3674 217
imp 1336 3682
imp 504 3683
all 3684
all 3685
+ 605 518
= 3687 217
imp 625 3688
imp 504 3689
all 3690
all 3691
all 3692
spec 534 54 547
spec 3693 54 3694
spec 3686 54 3695
spec 3681 357 3696
spec 3677 96 3697
mp 485 3698 553
mp 1331 3699 1359
mp 3643 3672 3700
mp 3612 3641 3701
mp 3572 3610 3702
= 3048 3569
= 3041 0
= 3564 1032
imp 3705 3706
imp 1030 3707
= 3060 0
+ 54 3060
= 3710 11
imp 3709 3711
imp 1036 3712
all 3713
spec 1047 3048 1048
spec 3714 880 3715
spec 3708 3569 3716
mp 1028 3717 1095
+ 199 3566
+ 365 3719
+ 51 3720
+ 883 3721
+ 882 3720
= 3723 3568
+ 356 3573
+ 199 3725
+ 890 3726
= 3727 3575
+ 51 3726
+ 894 3729
= 3730 3578
imp 3728 3731
imp 604 3732
+ 380 3583
+ 356 3734
+ 902 3735
= 3736 8
+ 51 3735
+ 906 3738
= 3739 613
imp 3737 3740
imp 604 3741
all 3742
+ 400 3594
+ 380 3744
+ 915 3745
= 3746 8
+ 51 3745
+ 919 3748
= 3749 217
imp 3747 3750
imp 618 3751
all 3752
all 3753
+ 436 2071
+ 400 3755
+ 3756 96
= 3757 8
+ 51 3756
+ 3759 445
= 3760 217
imp 3758 3761
imp 618 3762
all 3763
all 3764
all 3765
spec 640 882 641
spec 3766 3720 3767
spec 3754 1 3768
spec 3743 3568 3769
spec 3733 0 3770
mp 604 3771 647
+ 881 3719
= 3773 3567
+ 889 3725
= 3775 3574
+ 51 3725
+ 949 3777
= 3778 3615
imp 3776 3779
imp 604 3780
+ 901 3734
= 3782 8
+ 51 3734
+ 957 3784
= 3785 613
imp 3783 3786
imp 604 3787
all 3788
+ 914 3744
= 3790 8
+ 51 3744
+ 966 3792
= 3793 217
imp 3791 3794
imp 618 3795
all 3796
all 3797
+ 3755 96
= 3799 8
+ 51 3755
+ 3801 445
= 3802 217
imp 3800 3803
imp 618 3804
all 3805
all 3806
all 3807
spec 640 881 641
spec 3808 3719 3809
spec 3798 1 3810
spec 3789 3567 3811
spec 3781 8 3812
mp 604 3813 647
+ 700 3566
= 3815 3566
+ 707 3573
= 3817 3573
+ 51 3573
+ 990 3819
= 3820 3646
imp 3818 3821
imp 378 3822
+ 718 3583
= 3824 8
+ 51 3583
+ 996 3826
= 3827 412
imp 3825 3828
imp 378 3829
all 3830
+ 730 3594
= 3832 8
+ 51 3594
+ 1003 3834
= 3835 217
imp 3833 3836
imp 417 3837
all 3838
all 3839
+ 55 2071
+ 3841 445
= 3842 217
imp 2156 3843
imp 417 3844
all 3845
all 3846
all 3847
spec 461 700 474
spec 3848 3566 3849
spec 3840 54 3850
spec 3831 3566 3851
spec 3823 20 3852
mp 378 3853 480
+ 827 3673
= 3855 3673
imp 485 3856
imp 485 3857
= 484 8
= 3855 412
imp 3859 3860
imp 485 3861
all 3862
= 3855 217
imp 3859 3864
imp 504 3865
all 3866
all 3867
+ 827 518
= 3869 217
imp 2188 3870
imp 504 3871
all 3872
all 3873
all 3874
spec 534 1 547
spec 3875 54 3876
spec 3868 54 3877
spec 3863 54 3878
spec 3858 96 3879
mp 485 3880 553
mp 485 3881 553
mp 3816 3854 3882
mp 3774 3814 3883
mp 3724 3772 3884
= 228 3721
= 96 1097
+ 1097 0
= 3041 3888
imp 2313 3889
imp 3887 3890
= 326 0
= 3060 11
imp 3892 3893
imp 2218 3894
all 3895
= 2996 11
imp 187 3897
imp 3298 3898
all 3899
all 3900
spec 194 20 257
spec 3901 228 3902
spec 3896 883 3903
spec 3891 3721 3904
mp 1027 3905 1158
= 1038 0
+ 880 3112
+ 879 3111
= 3909 3720
+ 888 3118
= 3911 3726
+ 893 3124
= 3913 3729
imp 3912 3914
imp 604 3915
+ 900 3132
= 3917 8
+ 905 3135
= 3919 613
imp 3918 3920
imp 604 3921
all 3922
+ 913 3143
= 3924 8
+ 918 3146
= 3926 217
imp 3925 3927
imp 618 3928
all 3929
all 3930
spec 937 3111 938
spec 3931 1 3932
spec 3923 3720 3933
spec 3916 0 3934
mp 604 3935 647
+ 878 3110
= 3937 3719
+ 887 3117
= 3939 3725
+ 948 3177
= 3941 3777
imp 3940 3942
imp 604 3943
+ 899 3131
= 3945 8
+ 956 3185
= 3947 613
imp 3946 3948
imp 604 3949
all 3950
+ 912 3142
= 3952 8
+ 965 3193
= 3954 217
imp 3953 3955
imp 618 3956
all 3957
all 3958
spec 982 3110 983
spec 3959 1 3960
spec 3951 3719 3961
spec 3944 8 3962
mp 604 3963 647
+ 366 3109
= 3965 3566
+ 381 3116
= 3967 3573
+ 989 3220
= 3969 3819
imp 3968 3970
imp 604 3971
+ 401 3130
= 3973 8
+ 995 3228
= 3975 613
imp 3974 3976
imp 604 3977
all 3978
+ 420 3141
= 3980 8
+ 1002 3236
= 3982 217
imp 3981 3983
imp 618 3984
all 3985
all 3986
spec 1323 3109 1324
spec 3987 1 3988
spec 3979 3566 3989
spec 3972 20 3990
mp 604 3991 647
+ 605 3259
= 3993 3673
imp 378 3994
imp 485 3995
= 3993 412
imp 832 3997
imp 485 3998
all 3999
= 3993 217
imp 832 4001
imp 504 4002
all 4003
all 4004
spec 3693 1 3694
spec 4005 54 4006
spec 4000 54 4007
spec 3996 96 4008
mp 485 4009 553
mp 378 4010 480
mp 3966 3992 4011
mp 3938 3964 4012
mp 3910 3936 4013
= 1038 1032
imp 1037 4015
imp 1030 4016
= 207 0
= 462 11
imp 4018 4019
imp 1036 4020
all 4021
spec 1047 96 1048
spec 4022 880 4023
spec 4017 3112 4024
mp 1028 4025 1095
mp 3291 4026 3368
subst 3907 3908 3721 4014 4027
spec 197 96 257
subst 2313 624 3721 4028 4029
mp 3886 3906 4030
subst 3705 3722 3569 3885 4031
mp 3704 3718 4032
subst 3565 3570 3106 3703 4033
spec 197 3048 257
subst 3562 3563 3106 4034 4035
mp 3538 3561 4036
mp 1705 4037 2362
subst 3102 3375 3106 3537 4038
subst 3102 3106 3093 3374 4039
mp 3099 3100 4040
intro 4041
mp 3059 3097 4042
= 2991 111
imp 4044 83
all 4045
imp 4046 83
= 3068 2445
imp 4048 83
all 4049
imp 4050 83
imp 2971 4051
imp 4047 4052
+ 206 0
= 4054 207
imp 4055 83
all 4056
imp 4057 83
+ 3304 0
+ 207 8
= 4059 4060
imp 4061 83
all 4062
imp 4063 83
imp 92 4064
imp 4058 4065
all 4066
+ 437 0
= 4068 96
imp 4069 83
all 4070
imp 4071 83
+ 437 20
+ 4073 0
= 4074 119
imp 4075 83
all 4076
imp 4077 83
imp 92 4078
imp 4072 4079
all 4080
all 4081
spec 128 96 257
spec 4082 20 4083
spec 4067 252 4084
spec 4053 228 4085
mp 116 4086 257
mp 244 4087 257
mp 3055 4043 4088
mp 3047 3049 4089
intro 4090
mp 3032 3040 4091
mp 251 257 4092
mp 253 3031 4093
intro 4094
imp 2476 83
= 11 111
imp 4097 83
all 4098
imp 4099 83
imp 4096 4100
spec 184 20 257
spec 4101 96 4102
+ 96 111
s 4104
+ 4105 0
= 4106 4104
imp 4107 83
all 4108
imp 4109 83
+ 20 96
spec 143 4111 257
+ 111 228
+ 4113 0
= 4114 4104
imp 4115 83
all 4116
imp 4117 83
= 4106 4113
imp 4119 83
all 4120
imp 4121 83
+ 111 207
s 4123
+ 4124 0
+ 207 240
= 4125 4126
imp 4127 83
all 4128
imp 4129 83
+ 4126 0
= 4131 8
imp 4132 83
all 4133
imp 4134 83
= 4125 8
imp 4136 83
all 4137
imp 4138 83
imp 4135 4139
imp 4130 4140
+ 207 206
s 4142
+ 4143 0
= 4144 20
imp 4145 83
all 4146
imp 4147 83
= 4144 8
imp 4149 83
all 4150
imp 4151 83
imp 92 4152
imp 4148 4153
all 4154
+ 96 130
s 4111
spec 109 4157 257
spec 4155 4156 4158
spec 4141 4111 4159
+ 4157 1
= 4161 4156
spec 4120 1 257
+ 4105 1
= 4164 0
= 0 4113
= 4113 0
+ 3112 699
+ 3111 368
= 4169 3568
+ 3118 383
= 4171 3575
+ 3124 712
= 4173 3578
imp 4172 4174
imp 604 4175
+ 3132 403
= 4177 8
+ 3135 723
= 4179 613
imp 4178 4180
imp 604 4181
all 4182
+ 3143 422
= 4184 8
+ 3146 735
= 4186 217
imp 4185 4187
imp 618 4188
all 4189
all 4190
spec 3166 368 3167
spec 4191 1 4192
spec 4183 3568 4193
spec 4176 0 4194
mp 604 4195 647
+ 3110 367
= 4197 3567
+ 3117 382
= 4199 3574
+ 3177 488
= 4201 3615
imp 4200 4202
imp 604 4203
+ 3131 402
= 4205 8
+ 3185 497
= 4207 613
imp 4206 4208
imp 604 4209
all 4210
+ 3142 421
= 4212 8
+ 3193 507
= 4214 217
imp 4213 4215
imp 618 4216
all 4217
all 4218
spec 3209 367 3210
spec 4219 1 4220
spec 4211 3567 4221
spec 4204 8 4222
mp 604 4223 647
+ 3109 366
= 4225 3566
+ 3116 381
= 4227 3573
+ 3220 559
= 4229 3646
imp 4228 4230
imp 485 4231
+ 3130 401
= 4233 8
+ 3228 568
= 4235 412
imp 4234 4236
imp 485 4237
all 4238
+ 3141 420
= 4240 8
+ 3236 577
= 4242 217
imp 4241 4243
imp 504 4244
all 4245
all 4246
spec 3252 366 3253
spec 4247 54 4248
spec 4239 3566 4249
spec 4232 20 4250
mp 485 4251 553
+ 3259 605
= 4253 3673
imp 485 4254
imp 378 4255
= 4253 412
imp 3859 4257
imp 378 4258
all 4259
= 4253 217
imp 3859 4261
imp 417 4262
all 4263
all 4264
spec 3280 54 3281
spec 4265 54 4266
spec 4260 54 4267
spec 4256 96 4268
mp 378 4269 480
mp 485 4270 553
mp 4226 4252 4271
mp 4198 4224 4272
mp 4170 4196 4273
= 4113 3294
imp 875 4275
imp 3293 4276
= 4126 11
imp 2313 4278
imp 3298 4279
all 4280
spec 3309 130 3310
spec 4281 3112 4282
spec 4277 699 4283
mp 3291 4284 3368
mp 852 4285 1162
subst 4167 4168 3569 4274 4286
refl 4156
law 4288
subst 4166 4156 3569 4287 4289
+ 3569 1532
+ 3568 702
= 4292 3568
+ 3575 709
= 4294 3575
+ 3578 1538
= 4296 3578
imp 4295 4297
imp 604 4298
+ 3585 720
= 4300 8
+ 3588 1549
= 4302 613
imp 4301 4303
imp 604 4304
all 4305
+ 3596 732
= 4307 8
+ 3599 1561
= 4309 217
imp 4308 4310
imp 618 4311
all 4312
all 4313
+ 3153 54
+ 436 4315
+ 400 4316
+ 4317 96
= 4318 8
+ 51 4317
+ 4320 445
= 4321 217
imp 4319 4322
imp 618 4323
all 4324
all 4325
all 4326
spec 640 3568 641
spec 4327 702 4328
spec 4314 1 4329
spec 4306 3568 4330
spec 4299 0 4331
mp 604 4332 647
+ 3567 701
= 4334 3567
+ 3574 708
= 4336 3574
+ 3615 761
= 4338 3615
imp 4337 4339
imp 604 4340
+ 3584 719
= 4342 8
+ 3622 768
= 4344 613
imp 4343 4345
imp 604 4346
all 4347
+ 3595 731
= 4349 8
+ 3630 776
= 4351 217
imp 4350 4352
imp 618 4353
all 4354
all 4355
+ 4316 96
= 4357 8
+ 51 4316
+ 4359 445
= 4360 217
imp 4358 4361
imp 618 4362
all 4363
all 4364
all 4365
spec 640 3567 641
spec 4366 701 4367
spec 4356 1 4368
spec 4348 3567 4369
spec 4341 8 4370
mp 604 4371 647
+ 3566 700
= 4373 3566
+ 3573 707
= 4375 3573
+ 3646 800
= 4377 3646
imp 4376 4378
imp 378 4379
+ 3583 718
= 4381 8
+ 3653 807
= 4383 412
imp 4382 4384
imp 378 4385
all 4386
+ 3594 730
= 4388 8
+ 3661 815
= 4390 217
imp 4389 4391
imp 417 4392
all 4393
all 4394
+ 4315 96
= 4396 8
+ 55 4315
+ 4398 445
= 4399 217
imp 4397 4400
imp 417 4401
all 4402
all 4403
all 4404
spec 461 3566 474
spec 4405 700 4406
spec 4395 54 4407
spec 4387 3566 4408
spec 4380 20 4409
mp 378 4410 480
+ 3673 827
= 4412 3673
imp 378 4413
imp 378 4414
= 4412 412
imp 832 4416
imp 378 4417
all 4418
= 4412 217
imp 832 4420
imp 417 4421
all 4422
all 4423
+ 3673 445
= 4425 217
imp 625 4426
imp 417 4427
all 4428
all 4429
all 4430
spec 461 54 474
spec 4431 1 4432
spec 4424 54 4433
spec 4419 54 4434
spec 4415 96 4435
mp 378 4436 480
mp 378 4437 480
mp 4374 4411 4438
mp 4335 4372 4439
mp 4293 4333 4440
= 4157 3569
+ 365 3575
= 4105 4443
+ 4443 0
= 4164 4445
imp 1709 4446
imp 4444 4447
= 4124 8
+ 4124 1
= 4450 11
imp 1709 4451
imp 4449 4452
all 4453
= 4143 8
+ 4143 20
= 4456 11
imp 187 4457
imp 4455 4458
all 4459
all 4460
spec 194 4157 257
spec 4461 1 4462
spec 4454 3569 4463
spec 4448 1532 4464
= 4105 0
+ 54 4111
+ 54 4104
= 4468 0
+ 355 3109
+ 365 4470
+ 51 4471
+ 880 4472
+ 879 4471
= 4474 3568
+ 379 3116
+ 199 4476
+ 888 4477
= 4478 3575
+ 51 4477
+ 893 4480
= 4481 3578
imp 4479 4482
imp 604 4483
+ 399 3130
+ 356 4485
+ 900 4486
= 4487 8
+ 51 4486
+ 905 4489
= 4490 613
imp 4488 4491
imp 604 4492
all 4493
+ 418 3141
+ 380 4495
+ 913 4496
= 4497 8
+ 51 4496
+ 918 4499
= 4500 217
imp 4498 4501
imp 618 4502
all 4503
all 4504
spec 937 4471 938
spec 4505 1 4506
spec 4494 3568 4507
spec 4484 0 4508
mp 604 4509 647
+ 878 4470
= 4511 3567
+ 887 4476
= 4513 3574
+ 51 4476
+ 948 4515
= 4516 3615
imp 4514 4517
imp 604 4518
+ 899 4485
= 4520 8
+ 51 4485
+ 956 4522
= 4523 613
imp 4521 4524
imp 604 4525
all 4526
+ 912 4495
= 4528 8
+ 51 4495
+ 965 4530
= 4531 217
imp 4529 4532
imp 618 4533
all 4534
all 4535
spec 982 4470 983
spec 4536 1 4537
spec 4527 3567 4538
spec 4519 8 4539
mp 604 4540 647
+ 55 3116
+ 989 4542
= 4543 3646
imp 3968 4544
imp 485 4545
+ 55 3130
+ 995 4547
= 4548 412
imp 3974 4549
imp 485 4550
all 4551
+ 55 3141
+ 1002 4553
= 4554 217
imp 3981 4555
imp 504 4556
all 4557
all 4558
spec 1017 3109 1018
spec 4559 54 4560
spec 4552 3566 4561
spec 4546 20 4562
mp 485 4563 553
mp 3966 4564 4011
mp 4512 4541 4565
mp 4475 4510 4566
= 4111 4472
= 4104 0
= 4468 1032
imp 4569 4570
imp 1030 4571
= 4123 0
+ 54 4123
= 4574 11
imp 4573 4575
imp 1036 4576
all 4577
spec 1047 4111 1048
spec 4578 880 4579
spec 4572 4472 4580
mp 1028 4581 1095
+ 883 3112
+ 882 3111
= 4584 4471
+ 890 3118
= 4586 4477
+ 894 3124
= 4588 4480
imp 4587 4589
imp 604 4590
+ 902 3132
= 4592 8
+ 906 3135
= 4594 613
imp 4593 4595
imp 604 4596
all 4597
+ 915 3143
= 4599 8
+ 919 3146
= 4601 217
imp 4600 4602
imp 618 4603
all 4604
all 4605
spec 3766 3111 3767
spec 4606 1 4607
spec 4598 4471 4608
spec 4591 0 4609
mp 604 4610 647
+ 881 3110
= 4612 4470
+ 889 3117
= 4614 4476
+ 949 3177
= 4616 4515
imp 4615 4617
imp 604 4618
+ 901 3131
= 4620 8
+ 957 3185
= 4622 613
imp 4621 4623
imp 604 4624
all 4625
+ 914 3142
= 4627 8
+ 966 3193
= 4629 217
imp 4628 4630
imp 618 4631
all 4632
all 4633
spec 3808 3110 3809
spec 4634 1 4635
spec 4626 4470 4636
spec 4619 8 4637
mp 604 4638 647
+ 700 3109
= 4640 3109
+ 707 3116
= 4642 3116
+ 990 3220
= 4644 4542
imp 4643 4645
imp 378 4646
+ 718 3130
= 4648 8
+ 996 3228
= 4650 412
imp 4649 4651
imp 378 4652
all 4653
+ 730 3141
= 4655 8
+ 1003 3236
= 4657 217
imp 4656 4658
imp 417 4659
all 4660
all 4661
spec 3848 3109 3849
spec 4662 54 4663
spec 4654 3109 4664
spec 4647 20 4665
mp 378 4666 480
+ 827 3259
= 4668 3259
imp 604 4669
imp 485 4670
= 603 8
= 4668 412
imp 4672 4673
imp 485 4674
all 4675
= 4668 217
imp 4672 4677
imp 504 4678
all 4679
all 4680
spec 3875 1 3876
spec 4681 54 4682
spec 4676 1 4683
spec 4671 96 4684
mp 485 4685 553
mp 604 4686 647
mp 4641 4667 4687
mp 4613 4639 4688
mp 4585 4611 4689
= 4104 3888
imp 1037 4691
imp 3887 4692
= 4123 11
imp 4018 4694
imp 2218 4695
all 4696
spec 3901 96 3902
spec 4697 883 4698
spec 4693 3112 4699
mp 1027 4700 1158
mp 3291 4701 3368
subst 4569 4583 4472 4690 4702
mp 4568 4582 4703
subst 4469 4473 3569 4567 4704
spec 197 4111 257
subst 4466 4467 3569 4705 4706
mp 4442 4465 4707
mp 1705 4708 2362
subst 4165 4291 3569 4441 4709
subst 4165 3569 4156 4290 4710
mp 4162 4163 4711
intro 4712
mp 4122 4160 4713
= 4131 2445
imp 4715 83
all 4716
imp 4717 83
imp 2476 4718
imp 4047 4719
spec 4067 130 4084
spec 4720 96 4721
mp 116 4722 257
mp 233 4723 257
mp 4118 4714 4724
mp 4110 4112 4725
intro 4726
mp 255 4103 4727
mp 116 257 4728
mp 236 4095 4729
intro 4730
mp 255 4103 257
mp 116 4731 4732
mp 256 257 4733
intro 4734
+ 3048 8
s 4736
+ 4737 0
= 4738 4736
imp 4739 83
all 4740
imp 4741 83
+ 8 130
+ 4743 0
spec 143 4744 257
+ 119 252
+ 4746 0
= 4747 4736
imp 4748 83
all 4749
imp 4750 83
= 4738 4746
imp 4752 83
all 4753
imp 4754 83
+ 3041 20
s 4756
+ 4757 0
+ 117 238
= 4758 4759
imp 4760 83
all 4761
imp 4762 83
+ 4759 0
= 4764 8
imp 4765 83
all 4766
imp 4767 83
= 4758 8
imp 4769 83
all 4770
imp 4771 83
imp 4768 4772
imp 4763 4773
+ 3060 96
s 4775
+ 4776 0
= 4777 20
imp 4778 83
all 4779
imp 4780 83
= 4777 8
imp 4782 83
all 4783
imp 4784 83
imp 92 4785
imp 4781 4786
all 4787
+ 28 343
s 4744
spec 109 4790 257
spec 4788 4789 4791
spec 4774 4744 4792
+ 4790 1
= 4794 4789
spec 4753 1 257
+ 4737 1
= 4797 0
= 0 4746
= 4746 0
+ 55 882
+ 4801 373
+ 882 372
= 4803 1736
+ 890 386
= 4805 1742
+ 55 890
+ 4807 393
= 4808 1745
imp 4806 4809
imp 378 4810
+ 902 406
= 4812 8
+ 55 902
+ 4814 410
= 4815 412
imp 4813 4816
imp 378 4817
all 4818
+ 915 425
= 4820 8
+ 55 915
+ 4822 429
= 4823 217
imp 4821 4824
imp 417 4825
all 4826
all 4827
+ 55 3756
+ 4829 445
= 4830 217
imp 3758 4831
imp 417 4832
all 4833
all 4834
all 4835
spec 461 882 474
spec 4836 372 4837
spec 4828 54 4838
spec 4819 1736 4839
spec 4811 0 4840
mp 378 4841 480
+ 881 371
= 4843 1735
+ 889 385
= 4845 1741
+ 949 489
= 4847 1788
imp 4846 4848
imp 485 4849
+ 901 405
= 4851 8
+ 957 498
= 4853 412
imp 4852 4854
imp 485 4855
all 4856
+ 914 424
= 4858 8
+ 966 508
= 4860 217
imp 4859 4861
imp 504 4862
all 4863
all 4864
+ 3801 518
= 4866 217
imp 3800 4867
imp 504 4868
all 4869
all 4870
all 4871
spec 534 881 547
spec 4872 371 4873
spec 4865 54 4874
spec 4857 1735 4875
spec 4850 8 4876
mp 485 4877 553
+ 990 560
= 4879 1815
imp 2135 4880
imp 378 4881
+ 996 569
= 4883 412
imp 2141 4884
imp 378 4885
all 4886
+ 1003 578
= 4888 217
imp 2148 4889
imp 417 4890
all 4891
all 4892
spec 3848 370 3849
spec 4893 54 4894
spec 4887 370 4895
spec 4882 20 4896
mp 378 4897 480
mp 2133 4898 2203
mp 4844 4878 4899
mp 4804 4842 4900
= 28 4801
+ 354 890
= 119 4903
+ 4903 0
= 4746 4905
imp 675 4906
imp 4904 4907
= 117 8
= 4759 11
imp 681 4910
imp 4909 4911
all 4912
+ 207 96
= 4914 8
+ 4914 20
= 4916 11
imp 187 4917
imp 4915 4918
all 4919
all 4920
spec 194 28 257
spec 4921 343 4922
spec 4913 4801 4923
spec 4908 373 4924
= 119 0
+ 883 703
+ 882 702
= 4928 882
+ 890 709
= 4930 890
+ 894 713
= 4932 4807
imp 4931 4933
imp 485 4934
+ 902 720
= 4936 8
+ 906 724
= 4938 412
imp 4937 4939
imp 485 4940
all 4941
+ 915 732
= 4943 8
+ 919 736
= 4945 217
imp 4944 4946
imp 504 4947
all 4948
all 4949
+ 3759 518
= 4951 217
imp 3758 4952
imp 504 4953
all 4954
all 4955
all 4956
spec 534 882 547
spec 4957 702 4958
spec 4950 54 4959
spec 4942 882 4960
spec 4935 0 4961
mp 485 4962 553
+ 881 701
= 4964 881
+ 889 708
= 4966 889
+ 949 761
= 4968 949
imp 4967 4969
imp 604 4970
+ 901 719
= 4972 8
+ 957 768
= 4974 613
imp 4973 4975
imp 604 4976
all 4977
+ 914 731
= 4979 8
+ 966 776
= 4981 217
imp 4980 4982
imp 618 4983
all 4984
all 4985
spec 3808 701 3809
spec 4986 1 4987
spec 4978 881 4988
spec 4971 8 4989
mp 604 4990 647
+ 700 700
= 4992 700
+ 707 707
= 4994 707
+ 990 800
= 4996 990
imp 4995 4997
imp 378 4998
+ 718 718
= 5000 8
+ 996 807
= 5002 412
imp 5001 5003
imp 378 5004
all 5005
+ 730 730
= 5007 8
+ 1003 815
= 5009 217
imp 5008 5010
imp 417 5011
all 5012
all 5013
spec 3848 700 3849
spec 5014 54 5015
spec 5006 700 5016
spec 4999 20 5017
mp 378 5018 480
+ 827 827
= 5020 827
imp 604 5021
imp 604 5022
= 5020 613
imp 4672 5024
imp 604 5025
all 5026
= 5020 217
imp 4672 5028
imp 618 5029
all 5030
all 5031
spec 2195 1 2196
spec 5032 1 5033
spec 5027 1 5034
spec 5023 96 5035
mp 604 5036 647
mp 604 5037 647
mp 4993 5019 5038
mp 4965 4991 5039
mp 4929 4963 5040
= 119 3888
imp 88 5042
imp 3887 5043
spec 3901 0 3902
spec 2222 883 5045
spec 5044 703 5046
mp 1027 5047 1158
mp 851 5048 1211
subst 4926 4927 4801 5041 5049
mp 4902 4925 5050
mp 671 5051 1526
subst 4800 4802 1737 4901 5052
refl 4789
law 5054
subst 4799 4789 1737 5053 5055
+ 1737 1532
+ 1745 1538
= 5058 1745
imp 1861 5059
imp 378 5060
+ 1754 1549
= 5062 412
imp 1868 5063
imp 378 5064
all 5065
+ 1764 1561
= 5067 217
imp 1876 5068
imp 417 5069
all 5070
all 5071
+ 55 1886
+ 5073 445
= 5074 217
imp 1888 5075
imp 417 5076
all 5077
all 5078
all 5079
spec 461 1736 474
spec 5080 702 5081
spec 5072 54 5082
spec 5066 1736 5083
spec 5061 0 5084
mp 378 5085 480
mp 1859 5086 2013
= 4790 1737
+ 354 1742
= 4737 5089
+ 5089 0
= 4797 5091
imp 1709 5092
imp 5090 5093
= 4757 8
+ 4757 1
= 5096 11
imp 1709 5097
imp 5095 5098
all 5099
= 4776 8
+ 4776 20
= 5102 11
imp 187 5103
imp 5101 5104
all 5105
all 5106
spec 194 4790 257
spec 5107 1 5108
spec 5100 1737 5109
spec 5094 1532 5110
= 4737 0
+ 54 4744
+ 54 4736
= 5114 0
+ 354 367
+ 55 5116
+ 880 5117
+ 879 5116
= 5119 1736
+ 355 382
+ 888 5121
= 5122 1742
+ 55 5121
+ 893 5124
= 5125 1745
imp 5123 5126
imp 485 5127
+ 379 402
+ 900 5129
= 5130 8
+ 55 5129
+ 905 5132
= 5133 412
imp 5131 5134
imp 485 5135
all 5136
+ 399 421
+ 913 5138
= 5139 8
+ 55 5138
+ 918 5141
= 5142 217
imp 5140 5143
imp 504 5144
all 5145
all 5146
spec 1777 5116 1778
spec 5147 54 5148
spec 5137 1736 5149
spec 5128 0 5150
mp 485 5151 553
+ 55 382
+ 948 5153
= 5154 1788
imp 2262 5155
imp 485 5156
+ 55 402
+ 956 5158
= 5159 412
imp 2268 5160
imp 485 5161
all 5162
+ 55 421
+ 965 5164
= 5165 217
imp 2275 5166
imp 504 5167
all 5168
all 5169
spec 1287 367 1288
spec 5170 54 5171
spec 5163 1735 5172
spec 5157 8 5173
mp 485 5174 553
mp 2260 5175 2307
mp 5120 5152 5176
= 4744 5117
= 4736 0
= 5114 1032
imp 5179 5180
imp 1030 5181
= 4756 0
+ 54 4756
= 5184 11
imp 5183 5185
imp 1036 5186
all 5187
spec 1047 4744 1048
spec 5188 880 5189
spec 5182 5117 5190
mp 1028 5191 1095
+ 51 5116
+ 5193 703
+ 5116 702
= 5195 5116
+ 5121 709
= 5197 5121
+ 51 5121
+ 5199 713
= 5200 5124
imp 5198 5201
imp 485 5202
+ 5129 720
= 5204 8
+ 51 5129
+ 5206 724
= 5207 412
imp 5205 5208
imp 485 5209
all 5210
+ 5138 732
= 5212 8
+ 51 5138
+ 5214 736
= 5215 217
imp 5213 5216
imp 504 5217
all 5218
all 5219
+ 418 440
+ 5221 96
= 5222 8
+ 51 5221
+ 5224 518
= 5225 217
imp 5223 5226
imp 504 5227
all 5228
all 5229
all 5230
spec 534 5116 547
spec 5231 702 5232
spec 5220 54 5233
spec 5211 5116 5234
spec 5203 0 5235
mp 485 5236 553
+ 5153 761
= 5238 5153
imp 760 5239
imp 378 5240
+ 5158 768
= 5242 412
imp 767 5243
imp 378 5244
all 5245
+ 5164 776
= 5247 217
imp 775 5248
imp 417 5249
all 5250
all 5251
+ 55 440
+ 5253 445
= 5254 217
imp 516 5255
imp 417 5256
all 5257
all 5258
all 5259
spec 461 367 474
spec 5260 701 5261
spec 5252 54 5262
spec 5246 367 5263
spec 5241 8 5264
mp 378 5265 480
mp 758 5266 848
mp 5196 5237 5267
= 4743 5193
+ 365 5121
= 3048 5270
+ 5270 0
= 4736 5272
imp 88 5273
imp 5271 5274
= 3041 8
= 4756 11
imp 187 5277
imp 5276 5278
all 5279
= 3060 8
+ 3060 20
= 5282 11
imp 187 5283
imp 5281 5284
all 5285
all 5286
spec 194 4743 257
spec 5287 0 5288
spec 5280 5193 5289
spec 5275 703 5290
= 3048 0
+ 1381 699
+ 1380 368
= 5294 5116
+ 1385 383
= 5296 5121
+ 1388 712
= 5298 5199
imp 5297 5299
imp 604 5300
+ 1393 403
= 5302 8
+ 1396 723
= 5304 613
imp 5303 5305
imp 604 5306
all 5307
+ 1402 422
= 5309 8
+ 1405 735
= 5311 217
imp 5310 5312
imp 618 5313
all 5314
all 5315
spec 2083 368 2084
spec 5316 1 5317
spec 5308 5116 5318
spec 5301 0 5319
mp 604 5320 647
+ 701 367
= 5322 367
+ 708 382
= 5324 382
+ 1421 488
= 5326 5153
imp 5325 5327
imp 378 5328
+ 719 402
= 5330 8
+ 1428 497
= 5332 412
imp 5331 5333
imp 378 5334
all 5335
+ 731 421
= 5337 8
+ 1436 507
= 5339 217
imp 5338 5340
imp 417 5341
all 5342
all 5343
spec 2125 367 2126
spec 5344 54 5345
spec 5336 367 5346
spec 5329 8 5347
mp 378 5348 480
+ 700 366
= 5350 366
+ 707 381
= 5352 381
+ 800 559
= 5354 559
imp 5353 5355
imp 485 5356
+ 718 401
= 5358 8
+ 807 568
= 5360 412
imp 5359 5361
imp 485 5362
all 5363
+ 730 420
= 5365 8
+ 815 577
= 5367 217
imp 5366 5368
imp 504 5369
all 5370
all 5371
spec 2164 366 2165
spec 5372 54 5373
spec 5364 366 5374
spec 5357 20 5375
mp 485 5376 553
+ 827 605
= 5378 605
imp 485 5379
imp 604 5380
= 5378 613
imp 3859 5382
imp 604 5383
all 5384
= 5378 217
imp 3859 5386
imp 618 5387
all 5388
all 5389
spec 2195 54 2196
spec 5390 1 5391
spec 5385 54 5392
spec 5381 96 5393
mp 604 5394 647
mp 485 5395 553
mp 5351 5377 5396
mp 5323 5349 5397
mp 5295 5321 5398
= 3048 2209
imp 875 5400
imp 2208 5401
= 3041 11
imp 2313 5403
imp 186 5404
all 5405
spec 2223 130 2224
spec 5406 1381 5407
spec 5402 699 5408
mp 1471 5409 1518
mp 852 5410 1162
subst 5292 5293 5193 5399 5411
mp 5269 5291 5412
mp 851 5413 1211
subst 5179 5194 5117 5268 5414
mp 5178 5192 5415
subst 5115 5118 1737 5177 5416
spec 197 4744 257
subst 5112 5113 1737 5417 5418
mp 5088 5111 5419
mp 1705 5420 2362
subst 4798 5057 1737 5087 5421
subst 4798 1737 4789 5056 5422
mp 4795 4796 5423
intro 5424
mp 4755 4793 5425
+ 119 0
= 5427 3048
imp 5428 83
all 5429
imp 5430 83
= 118 3041
imp 5432 83
all 5433
imp 5434 83
+ 3041 8
= 4764 5436
imp 5437 83
all 5438
imp 5439 83
imp 273 5440
imp 5435 5441
+ 4914 0
= 5443 3060
imp 5444 83
all 5445
imp 5446 83
+ 4916 0
+ 3060 8
= 5448 5449
imp 5450 83
all 5451
imp 5452 83
imp 92 5453
imp 5447 5454
all 5455
+ 206 111
+ 5457 0
= 5458 96
imp 5459 83
all 5460
imp 5461 83
+ 5457 20
+ 5463 0
= 5464 119
imp 5465 83
all 5466
imp 5467 83
imp 92 5468
imp 5462 5469
all 5470
all 5471
spec 128 28 257
spec 5472 4743 5473
spec 5456 343 5474
spec 5442 0 5475
= 2997 2445
imp 5477 83
all 5478
imp 5479 83
imp 92 5480
imp 4047 5481
all 5482
= 4054 96
imp 5484 83
all 5485
imp 5486 83
= 4059 119
imp 5488 83
all 5489
imp 5490 83
imp 92 5491
imp 5487 5492
all 5493
all 5494
spec 128 20 257
spec 5495 8 5496
spec 5483 0 5497
spec 125 130 5498
= 112 8
imp 5500 83
all 5501
imp 5502 83
imp 1031 5503
spec 94 20 257
spec 5504 8 5505
subst 2480 8 20 257 2482
mp 40 5506 5507
mp 101 5499 5508
spec 93 130 2486
mp 245 5510 257
mp 278 5509 5511
mp 5431 5476 5512
mp 268 5513 257
mp 4751 5426 5514
mp 4742 4745 5515
intro 5516
mp 269 281 5517
mp 261 263 5518
+ 119 130
s 5520
+ 5521 0
= 5522 5520
imp 5523 83
all 5524
imp 5525 83
+ 28 9
spec 143 5527 257
+ 3048 9
+ 5529 0
= 5530 5520
imp 5531 83
all 5532
imp 5533 83
= 5522 5529
imp 5535 83
all 5536
imp 5537 83
+ 117 228
s 5539
+ 5540 0
+ 3041 130
= 5541 5542
imp 5543 83
all 5544
imp 5545 83
+ 5542 0
= 5547 8
imp 5548 83
all 5549
imp 5550 83
= 5541 8
imp 5552 83
all 5553
imp 5554 83
imp 5551 5555
imp 5546 5556
+ 4914 240
s 5558
+ 5559 0
= 5560 20
imp 5561 83
all 5562
imp 5563 83
= 5560 8
imp 5565 83
all 5566
imp 5567 83
imp 92 5568
imp 5564 5569
all 5570
+ 4743 147
s 5527
spec 109 5573 257
spec 5571 5572 5574
spec 5557 5527 5575
+ 5573 1
= 5577 5572
spec 5536 1 257
+ 5521 1
= 5580 0
= 0 5529
= 5529 0
+ 5193 2568
+ 5116 879
= 5585 1736
+ 5121 888
= 5587 1742
+ 5199 2574
= 5589 1745
imp 5588 5590
imp 485 5591
+ 5129 900
= 5593 8
+ 5206 2581
= 5595 412
imp 5594 5596
imp 485 5597
all 5598
+ 5138 913
= 5600 8
+ 5214 2589
= 5602 217
imp 5601 5603
imp 504 5604
all 5605
all 5606
spec 5231 879 5232
spec 5607 54 5608
spec 5599 1736 5609
spec 5592 0 5610
mp 485 5611 553
+ 5153 948
= 5613 1788
imp 2835 5614
imp 378 5615
+ 5158 956
= 5617 412
imp 2841 5618
imp 378 5619
all 5620
+ 5164 965
= 5622 217
imp 2848 5623
imp 417 5624
all 5625
all 5626
spec 5260 878 5261
spec 5627 54 5628
spec 5621 1735 5629
spec 5616 8 5630
mp 378 5631 480
mp 2833 5632 2880
mp 5586 5612 5633
= 5529 5272
imp 2682 5635
imp 5271 5636
= 5542 11
imp 1365 5638
imp 5276 5639
all 5640
spec 5287 147 5288
spec 5641 5193 5642
spec 5637 2568 5643
mp 5269 5644 5412
mp 2681 5645 2756
subst 5583 5584 1737 5634 5646
refl 5572
law 5648
subst 5582 5572 1737 5647 5649
= 5573 1737
= 5521 5089
= 5580 5091
imp 1709 5653
imp 5652 5654
= 5540 8
+ 5540 1
= 5657 11
imp 1709 5658
imp 5656 5659
all 5660
= 5559 8
+ 5559 20
= 5663 11
imp 187 5664
imp 5662 5665
all 5666
all 5667
spec 194 5573 257
spec 5668 1 5669
spec 5661 1737 5670
spec 5655 1532 5671
= 5521 0
+ 54 5527
+ 54 5520
= 5675 0
= 5527 5117
= 5520 0
= 5675 1032
imp 5678 5679
imp 1030 5680
= 5539 0
+ 54 5539
= 5683 11
imp 5682 5684
imp 1036 5685
all 5686
spec 1047 5527 1048
spec 5687 880 5688
spec 5681 5117 5689
mp 1028 5690 1095
+ 4801 1219
+ 882 1218
= 5693 5116
+ 890 1223
= 5695 5121
+ 4807 1226
= 5697 5124
imp 5696 5698
imp 378 5699
+ 902 1231
= 5701 8
+ 4814 1234
= 5703 412
imp 5702 5704
imp 378 5705
all 5706
+ 915 1240
= 5708 8
+ 4822 1243
= 5710 217
imp 5709 5711
imp 417 5712
all 5713
all 5714
spec 4836 1218 4837
spec 5715 54 5716
spec 5707 5116 5717
spec 5700 0 5718
mp 378 5719 480
+ 881 878
= 5721 367
+ 889 887
= 5723 382
+ 949 1259
= 5725 5153
imp 5724 5726
imp 485 5727
+ 901 899
= 5729 8
+ 957 1266
= 5731 412
imp 5730 5732
imp 485 5733
all 5734
+ 914 912
= 5736 8
+ 966 1274
= 5738 217
imp 5737 5739
imp 504 5740
all 5741
all 5742
spec 4872 878 4873
spec 5743 54 5744
spec 5735 367 5745
spec 5728 8 5746
mp 485 5747 553
+ 990 989
= 5749 559
imp 5353 5750
imp 378 5751
+ 996 995
= 5753 412
imp 5359 5754
imp 378 5755
all 5756
+ 1003 1002
= 5758 217
imp 5366 5759
imp 417 5760
all 5761
all 5762
spec 3848 366 3849
spec 5763 54 5764
spec 5757 366 5765
spec 5752 20 5766
mp 378 5767 480
mp 5351 5768 5396
mp 5722 5748 5769
mp 5694 5720 5770
= 5520 4905
imp 1365 5772
imp 4904 5773
= 5539 11
imp 875 5775
imp 4909 5776
all 5777
spec 4921 9 4922
spec 5778 4801 5779
spec 5774 1219 5780
mp 4902 5781 5050
mp 1364 5782 1522
subst 5678 5692 5117 5771 5783
mp 5677 5691 5784
subst 5676 5118 1737 5177 5785
spec 197 5527 257
subst 5673 5674 1737 5786 5787
mp 5651 5672 5788
mp 1705 5789 2362
subst 5581 5057 1737 5087 5790
subst 5581 1737 5572 5650 5791
mp 5578 5579 5792
intro 5793
mp 5538 5576 5794
+ 3048 0
= 5796 119
imp 5797 83
all 5798
imp 5799 83
+ 3041 0
= 5801 117
imp 5802 83
all 5803
imp 5804 83
+ 117 8
= 5547 5806
imp 5807 83
all 5808
imp 5809 83
imp 166 5810
imp 5805 5811
+ 3060 0
= 5813 4914
imp 5814 83
all 5815
imp 5816 83
+ 5282 0
+ 4914 8
= 5818 5819
imp 5820 83
all 5821
imp 5822 83
imp 92 5823
imp 5817 5824
all 5825
+ 3079 0
= 5827 96
imp 5828 83
all 5829
imp 5830 83
+ 3079 20
+ 5832 0
= 5833 119
imp 5834 83
all 5835
imp 5836 83
imp 92 5837
imp 5831 5838
all 5839
all 5840
spec 128 4743 257
spec 5841 28 5842
spec 5826 147 5843
spec 5812 9 5844
= 229 8
imp 5846 83
all 5847
imp 5848 83
= 28 96
imp 5850 83
all 5851
imp 5852 83
= 97 111
imp 5854 83
all 5855
imp 5856 83
= 5801 2445
imp 5858 83
all 5859
imp 5860 83
imp 2476 5861
imp 5857 5862
= 112 207
imp 5864 83
all 5865
imp 5866 83
= 118 4060
imp 5868 83
all 5869
imp 5870 83
imp 92 5871
imp 5867 5872
all 5873
spec 3005 20 3006
spec 5874 130 5875
spec 5863 0 5876
spec 3010 20 3011
mp 234 5878 257
mp 5853 5877 5879
spec 2477 0 2478
subst 3018 0 130 257 3020
mp 1365 5881 5882
mp 5849 5880 5883
mp 5800 5845 5884
mp 2500 5885 257
mp 5534 5795 5886
mp 5526 5528 5887
intro 5888
mp 2501 2503 5889
mp 166 5519 5890
intro 5891
imp 251 83
= 2439 8
imp 5894 83
all 5895
imp 5896 83
imp 5897 83
= 10 326
imp 5899 83
all 5900
imp 5901 83
imp 5898 5902
spec 180 228 257
spec 5903 130 5904
s 4113
+ 5906 0
= 5907 4113
imp 5908 83
all 5909
imp 5910 83
spec 143 4156 257
+ 228 240
+ 5913 0
= 5914 4113
imp 5915 83
all 5916
imp 5917 83
= 5907 5913
imp 5919 83
all 5920
imp 5921 83
s 4126
+ 5923 0
+ 240 326
= 5924 5925
imp 5926 83
all 5927
imp 5928 83
+ 5925 0
= 5930 8
imp 5931 83
all 5932
imp 5933 83
= 5924 8
imp 5935 83
all 5936
imp 5937 83
imp 5934 5938
imp 5929 5939
+ 206 326
s 5941
+ 5942 0
= 5943 20
imp 5944 83
all 5945
imp 5946 83
= 5943 8
imp 5948 83
all 5949
imp 5950 83
imp 92 5951
imp 5947 5952
all 5953
+ 130 228
s 4156
spec 109 5956 257
spec 5954 5955 5957
spec 5940 4156 5958
+ 5956 1
= 5960 5955
spec 5920 1 257
+ 5906 1
= 5963 0
= 0 5913
= 5913 0
+ 699 3721
+ 368 3720
= 5968 3105
+ 383 3726
= 5970 3122
+ 712 3729
= 5972 3126
imp 5971 5973
imp 604 5974
+ 403 3735
= 5976 8
+ 723 3738
= 5978 613
imp 5977 5979
imp 604 5980
all 5981
+ 422 3745
= 5983 8
+ 735 3748
= 5985 217
imp 5984 5986
imp 618 5987
all 5988
all 5989
+ 743 445
= 5991 217
imp 443 5992
imp 618 5993
all 5994
all 5995
all 5996
spec 640 368 641
spec 5997 3720 5998
spec 5990 1 5999
spec 5982 3105 6000
spec 5975 0 6001
mp 604 6002 647
+ 367 3719
= 6004 3104
+ 382 3725
= 6006 3121
+ 488 3777
= 6008 3179
imp 6007 6009
imp 604 6010
+ 402 3734
= 6012 8
+ 497 3784
= 6014 613
imp 6013 6015
imp 604 6016
all 6017
+ 421 3744
= 6019 8
+ 507 3792
= 6021 217
imp 6020 6022
imp 618 6023
all 6024
all 6025
spec 789 3719 790
spec 6026 1 6027
spec 6018 3104 6028
spec 6011 8 6029
mp 604 6030 647
+ 559 3819
= 6032 3222
imp 3645 6033
imp 378 6034
+ 568 3826
= 6036 412
imp 3652 6037
imp 378 6038
all 6039
+ 577 3834
= 6041 217
imp 3660 6042
imp 417 6043
all 6044
all 6045
spec 594 3566 595
spec 6046 54 6047
spec 6040 3103 6048
spec 6035 20 6049
mp 378 6050 480
mp 3643 6051 3700
mp 6005 6031 6052
mp 5969 6003 6053
= 5913 855
imp 2313 6055
imp 854 6056
= 5925 11
imp 3892 6058
imp 859 6059
all 6060
spec 870 228 871
spec 6061 699 6062
spec 6057 3721 6063
mp 852 6064 1162
mp 3886 6065 4030
subst 5966 5967 3106 6054 6066
refl 5955
law 6068
subst 5965 5955 3106 6067 6069
= 5956 3106
= 5906 3539
= 5963 3541
imp 1709 6073
imp 6072 6074
= 5923 8
+ 5923 1
= 6077 11
imp 1709 6078
imp 6076 6079
all 6080
= 5942 8
+ 5942 20
= 6083 11
imp 187 6084
imp 6082 6085
all 6086
all 6087
spec 194 5956 257
spec 6088 1 6089
spec 6081 3106 6090
spec 6075 1532 6091
= 5906 0
+ 54 4156
+ 54 4113
= 6095 0
= 4156 3569
= 6095 1032
imp 4167 6098
imp 1030 6099
= 4126 0
+ 54 4126
= 6102 11
imp 6101 6103
imp 1036 6104
all 6105
spec 1047 4156 1048
spec 6106 880 6107
spec 6100 3569 6108
mp 1028 6109 1095
mp 6097 6110 4287
subst 6096 3570 3106 3703 6111
spec 197 4156 257
subst 6093 6094 3106 6112 6113
mp 6071 6092 6114
mp 1705 6115 2362
subst 5964 3375 3106 3537 6116
subst 5964 3106 5955 6070 6117
mp 5961 5962 6118
intro 6119
mp 5922 5959 6120
= 247 207
imp 6122 83
all 6123
imp 6124 83
= 5930 4060
imp 6126 83
all 6127
imp 6128 83
imp 5897 6129
imp 6125 6130
= 2439 206
imp 6132 83
all 6133
imp 6134 83
+ 206 8
= 2444 6136
imp 6137 83
all 6138
imp 6139 83
imp 92 6140
imp 6135 6141
all 6142
spec 2467 96 2468
spec 6143 228 6144
spec 6131 130 6145
mp 233 6146 257
mp 251 6147 257
mp 5918 6121 6148
mp 5911 5912 6149
intro 6150
mp 5893 5905 6151
mp 244 257 6152
mp 245 5892 6153
intro 6154
imp 116 83
= 2991 8
imp 6157 83
all 6158
imp 6159 83
imp 6160 83
= 10 207
imp 6162 83
all 6163
imp 6164 83
imp 6161 6165
spec 180 96 257
spec 6166 20 6167
s 210
+ 6169 0
= 6170 210
imp 6171 83
all 6172
imp 6173 83
spec 143 188 257
+ 228 111
+ 6176 0
= 6177 210
imp 6178 83
all 6179
imp 6180 83
= 6170 6176
imp 6182 83
all 6183
imp 6184 83
+ 207 111
s 6186
+ 6187 0
+ 240 207
= 6188 6189
imp 6190 83
all 6191
imp 6192 83
+ 6189 0
= 6194 8
imp 6195 83
all 6196
imp 6197 83
= 6188 8
imp 6199 83
all 6200
imp 6201 83
imp 6198 6202
imp 6193 6203
s 208
+ 6205 0
= 6206 20
imp 6207 83
all 6208
imp 6209 83
= 6206 8
imp 6211 83
all 6212
imp 6213 83
imp 92 6214
imp 6210 6215
all 6216
+ 130 96
s 188
spec 109 6219 257
spec 6217 6218 6220
spec 6204 188 6221
+ 6219 1
= 6223 6218
spec 6183 1 257
+ 6169 1
= 6226 0
= 0 6176
= 6176 0
+ 699 3112
+ 368 3111
= 6231 3568
+ 383 3118
= 6233 3575
+ 712 3124
= 6235 3578
imp 6234 6236
imp 604 6237
+ 403 3132
= 6239 8
+ 723 3135
= 6241 613
imp 6240 6242
imp 604 6243
all 6244
+ 422 3143
= 6246 8
+ 735 3146
= 6248 217
imp 6247 6249
imp 618 6250
all 6251
all 6252
spec 5997 3111 5998
spec 6253 1 6254
spec 6245 3568 6255
spec 6238 0 6256
mp 604 6257 647
+ 367 3110
= 6259 3567
+ 382 3117
= 6261 3574
+ 488 3177
= 6263 3615
imp 6262 6264
imp 604 6265
+ 402 3131
= 6267 8
+ 497 3185
= 6269 613
imp 6268 6270
imp 604 6271
all 6272
+ 421 3142
= 6274 8
+ 507 3193
= 6276 217
imp 6275 6277
imp 618 6278
all 6279
all 6280
spec 789 3110 790
spec 6281 1 6282
spec 6273 3567 6283
spec 6266 8 6284
mp 604 6285 647
+ 559 3220
= 6287 3646
imp 3968 6288
imp 378 6289
+ 568 3228
= 6291 412
imp 3974 6292
imp 378 6293
all 6294
+ 577 3236
= 6296 217
imp 3981 6297
imp 417 6298
all 6299
all 6300
spec 594 3109 595
spec 6301 54 6302
spec 6295 3566 6303
spec 6290 20 6304
mp 378 6305 480
mp 3966 6306 4011
mp 6260 6286 6307
mp 6232 6258 6308
= 6176 855
imp 1037 6310
imp 854 6311
= 6189 11
imp 4018 6313
imp 859 6314
all 6315
spec 870 96 871
spec 6316 699 6317
spec 6312 3112 6318
mp 852 6319 1162
mp 3291 6320 3368
subst 6229 6230 3569 6309 6321
refl 6218
law 6323
subst 6228 6218 3569 6322 6324
= 6219 3569
= 6169 4443
= 6226 4445
imp 1709 6328
imp 6327 6329
= 6187 8
+ 6187 1
= 6332 11
imp 1709 6333
imp 6331 6334
all 6335
= 6205 8
+ 6205 20
= 6338 11
imp 187 6339
imp 6337 6340
all 6341
all 6342
spec 194 6219 257
spec 6343 1 6344
spec 6336 3569 6345
spec 6330 1532 6346
= 6169 0
+ 54 188
+ 54 210
= 6350 0
= 188 4472
= 210 0
= 6350 1032
imp 6353 6354
imp 1030 6355
= 6186 0
+ 54 6186
= 6358 11
imp 6357 6359
imp 1036 6360
all 6361
spec 1047 188 1048
spec 6362 880 6363
spec 6356 4472 6364
mp 1028 6365 1095
+ 3112 883
+ 3111 882
= 6368 4471
+ 3118 890
= 6370 4477
+ 3124 894
= 6372 4480
imp 6371 6373
imp 604 6374
+ 3132 902
= 6376 8
+ 3135 906
= 6378 613
imp 6377 6379
imp 604 6380
all 6381
+ 3143 915
= 6383 8
+ 3146 919
= 6385 217
imp 6384 6386
imp 618 6387
all 6388
all 6389
spec 3166 882 3167
spec 6390 1 6391
spec 6382 4471 6392
spec 6375 0 6393
mp 604 6394 647
+ 3110 881
= 6396 4470
+ 3117 889
= 6398 4476
+ 3177 949
= 6400 4515
imp 6399 6401
imp 604 6402
+ 3131 901
= 6404 8
+ 3185 957
= 6406 613
imp 6405 6407
imp 604 6408
all 6409
+ 3142 914
= 6411 8
+ 3193 966
= 6413 217
imp 6412 6414
imp 618 6415
all 6416
all 6417
spec 3209 881 3210
spec 6418 1 6419
spec 6410 4470 6420
spec 6403 8 6421
mp 604 6422 647
+ 3109 700
= 6424 3109
+ 3116 707
= 6426 3116
+ 3220 990
= 6428 4542
imp 6427 6429
imp 485 6430
+ 3130 718
= 6432 8
+ 3228 996
= 6434 412
imp 6433 6435
imp 485 6436
all 6437
+ 3141 730
= 6439 8
+ 3236 1003
= 6441 217
imp 6440 6442
imp 504 6443
all 6444
all 6445
spec 3252 700 3253
spec 6446 54 6447
spec 6438 3109 6448
spec 6431 20 6449
mp 485 6450 553
+ 3259 827
= 6452 3259
imp 604 6453
imp 378 6454
= 6452 412
imp 4672 6456
imp 378 6457
all 6458
= 6452 217
imp 4672 6460
imp 417 6461
all 6462
all 6463
spec 3280 1 3281
spec 6464 54 6465
spec 6459 1 6466
spec 6455 96 6467
mp 378 6468 480
mp 604 6469 647
mp 6425 6451 6470
mp 6397 6423 6471
mp 6369 6395 6472
= 210 3294
imp 1031 6474
imp 3293 6475
= 6186 11
imp 1037 6477
imp 3298 6478
all 6479
spec 3309 20 3310
spec 6480 3112 6481
spec 6476 883 6482
mp 3291 6483 3368
mp 1027 6484 1158
subst 6353 6367 4472 6473 6485
mp 6352 6366 6486
subst 6351 4473 3569 4567 6487
spec 197 188 257
subst 6348 6349 3569 6488 6489
mp 6326 6347 6490
mp 1705 6491 2362
subst 6227 4291 3569 4441 6492
subst 6227 3569 6218 6325 6493
mp 6224 6225 6494
intro 6495
mp 6185 6222 6496
= 6194 4060
imp 6498 83
all 6499
imp 6500 83
imp 6160 6501
imp 6125 6502
spec 6143 96 6144
spec 6503 20 6504
mp 233 6505 257
mp 116 6506 257
mp 6181 6497 6507
mp 6174 6175 6508
intro 6509
mp 6156 6168 6510
mp 233 257 6511
mp 234 6155 6512
mp 256 257 6513
intro 6514
mp 255 4735 6515
intro 6516
dne 6517
intro 6518
imp 254 83
imp 246 6520
mp 254 257 257
intro 6522
intro 6523
mp 6521 257 6524
intro 6525
dne 6526
mp 254 6519 6527
intro 6528
mp 246 257 257
intro 6530
intro 6531
mp 6521 257 6532
intro 6533
dne 6534
mp 246 6529 6535
intro 6536
imp 237 83
imp 235 6538
mp 237 257 257
intro 6540
intro 6541
mp 6539 257 6542
intro 6543
dne 6544
mp 237 6537 6545
intro 6546
mp 235 257 257
intro 6548
intro 6549
mp 6539 257 6550
intro 6551
dne 6552
mp 235 6547 6553
intro 6554
intro 6555
gen 6556
gen 6557
gen 6558
gen 6559
intro 6560
* 437 8
+ 6562 207
* 206 8
+ 6564 111
+ 6563 6565
= 6566 0
* 208 0
+ 6568 210
+ 437 206
* 6570 8
+ 6571 6186
= 6572 0
+ 70 210
* 96 8
+ 6575 6186
+ 6575 0
= 6576 6577
refl 6574
law 6579
subst 6578 210 8 257 6580
+ 64 6186
= 6572 6582
refl 6569
law 6584
subst 6583 208 20 257 6585
subst 6573 6574 217 6581 6586
* 0 207
* 0 206
+ 6589 4104
+ 6588 6590
= 0 6572
+ 6588 6589
+ 6593 4104
* 8 206
* 8 437
+ 6595 6596
+ 6597 0
+ 6596 0
+ 6595 6599
= 6598 6600
* 20 437
+ 6602 8
+ 6603 0
+ 6602 11
= 6604 6605
all 6606
spec 26 6588 257
spec 6607 6589 6608
spec 6601 4104 6609
+ 6593 210
+ 6597 6186
= 6612 6598
+ 0 207
= 2991 6614
spec 18 111 257
spec 6615 96 6616
refl 6611
law 6618
subst 6613 210 4104 6617 6619
+ 0 6186
= 6572 6621
= 6571 0
* 4142 0
+ 206 437
* 6625 8
= 6626 0
+ 214 212
+ 6564 6562
= 6629 0
+ 6588 212
+ 6595 6562
+ 6595 0
= 6632 6633
* 437 0
* 0 437
= 6635 6636
spec 66 206 257
spec 6637 0 6638
refl 6631
law 6640
subst 6634 212 6589 6639 6641
+ 0 6562
= 6629 6643
= 212 6589
spec 66 207 257
spec 6645 0 6646
refl 6628
law 6648
subst 6644 214 6588 6647 6649
subst 6630 6631 6593 6642 6650
* 6625 0
+ 212 6635
= 6652 6653
+ 437 8
* 6655 0
+ 6635 59
= 6656 6657
all 6658
spec 80 207 257
spec 6659 206 6660
spec 6654 0 6661
subst 6627 6628 6593 6651 6662
= 6571 64
+ 0 437
= 4068 6665
spec 18 206 257
spec 6666 207 6667
refl 6568
law 6669
subst 6664 208 4142 6668 6670
subst 6623 6624 6593 6663 6671
subst 6622 6568 6593 6672 6585
subst 6573 6611 6594 6620 6673
subst 6573 6594 6591 6610 6674
subst 6592 6569 6591 6675 6585
+ 6589 111
+ 6588 96
+ 6677 6678
+ 6596 207
+ 6595 111
+ 6680 6681
= 6682 0
+ 6588 4104
+ 6589 6684
+ 6596 6633
= 6686 6600
v n8
* 20 6688
+ 6689 11
+ 6689 0
+ 8 6691
= 6690 6692
all 6693
spec 37 6589 257
spec 6694 6588 6695
spec 6687 4104 6696
+ 111 6678
+ 6589 6698
+ 207 6681
+ 6596 6700
= 6701 6599
= 6700 0
+ 6588 210
+ 6595 6186
= 6705 6633
refl 6704
law 6707
subst 6706 210 4104 6617 6708
+ 207 6633
+ 6595 2991
= 6710 6711
+ 206 11
+ 8 4054
= 6713 6714
all 6715
spec 37 111 257
spec 6716 6588 6717
spec 6712 96 6718
subst 6703 6704 6684 6709 6719
refl 6699
law 6721
subst 6702 6698 6684 6720 6722
+ 6680 0
+ 6596 2991
= 6724 6725
+ 6689 8
+ 6727 0
= 6728 6690
all 6729
spec 26 6589 257
spec 6730 111 6731
spec 6726 6678 6732
subst 6683 6699 6685 6723 6733
subst 6683 6685 6591 6697 6734
+ 6677 215
+ 6680 6565
= 6737 6724
+ 0 111
= 6565 6739
refl 215
law 6741
subst 6740 214 6588 6647 6742
refl 6736
law 6744
subst 6738 215 6678 6743 6745
+ 0 6565
= 6566 6747
= 6563 6614
refl 213
law 6750
subst 6749 212 6589 6639 6751
refl 216
law 6753
subst 6748 213 6677 6752 6754
subst 6567 6736 6679 6746 6755
subst 6567 6679 6591 6735 6756
subst 6567 6591 6569 6676 6757
subst 6567 6569 217 6587 6758
intro 6759
intro 6760
gen 6761
gen 6762
gen 6763
gen 6764
gen 6765
gen 6766
gen 6767
mp 227 6561 6768
intro 6769
+ 356 8
= 0 6771
= 6771 0
spec 6 0 257
= 6771 16
refl 200
law 6776
subst 6775 199 1 1184 6777
subst 6773 5 0 6774 6778
subst 6772 200 0 6779 6777
subst 187 0 200 6780 257
intro 6781
gen 6782
gen 6783
gen 6784
mp 205 6770 6785
intro 6786
spec 18 0 257
spec 17 54 6788
+ 8 54
= 0 6790
= 6790 0
s 2
s 1492
= 6794 147
refl 6793
law 6796
subst 6795 2 0 1168 6797
addS 0 1
law 6799
subst 6792 6793 147 6798 6800
refl 662
law 6802
subst 6791 662 147 6801 6803
subst 2682 662 196 6789 6804
gen 6805
mp 198 6787 6806
intro 6807
+ 8 20
= 4111 28
refl 6809
law 6811
subst 6810 20 0 257 6812
+ 0 96
= 210 6814
refl 188
law 6816
subst 6815 96 8 257 6817
subst 6353 6809 11 6813 6818
intro 6819
intro 6820
gen 6821
gen 6822
gen 6823
gen 6824
mp 195 6808 6825
intro 6826
imp 158 83
spec 180 0 257
spec 179 8 6829
mp 6828 6830 257
mp 166 257 6831
intro 6832
dne 6833
intro 6834
gen 6835
gen 6836
mp 185 6827 6837
intro 6838
imp 3018 83
spec 169 0 257
spec 168 8 6841
imp 105 83
= 11 96
imp 6844 83
all 6845
imp 6846 83
imp 6843 6847
spec 160 8 257
spec 6848 0 6849
mp 154 6850 257
mp 158 6842 6851
spec 3010 0 3011
subst 3018 0 8 257 3020
mp 88 6853 6854
mp 92 257 6855
intro 6856
mp 6840 6852 6857
intro 6858
gen 6859
gen 6860
mp 181 6839 6861
intro 6862
= 131 20
imp 6864 83
all 6865
imp 6866 83
spec 143 8 257
imp 92 5849
imp 2428 6869
= 247 20
imp 6871 83
all 6872
imp 6873 83
imp 92 2476
imp 6874 6875
all 6876
spec 109 9 257
spec 6877 0 6878
spec 6870 8 6879
imp 187 83
imp 6881 5849
imp 105 6882
spec 169 8 257
spec 6883 0 6884
mp 92 6885 257
mp 162 6886 257
mp 166 6880 6887
mp 158 6888 257
mp 6867 6868 6889
intro 6890
dne 6891
intro 6892
intro 6893
gen 6894
gen 6895
mp 174 6863 6896
intro 6897
spec 152 0 257
mp 146 6899 257
spec 2430 0 257
= 2972 0
= 0 96
= 0 117
refl 119
law 6905
subst 6904 119 20 257 6906
refl 20
law 6908
subst 6903 20 119 6907 6909
= 2972 112
subst 2480 8 147 257 2482
+ 54 6814
+ 96 147
+ 111 9
= 0 6915
= 6915 0
+ 96 196
+ 111 1378
= 6919 0
+ 54 97
+ 54 2445
= 6922 196
= 112 6739
spec 18 96 257
spec 6924 0 6925
refl 6921
law 6927
subst 6923 97 6814 6926 6928
+ 111 196
+ 54 112
= 6930 6931
+ 207 11
+ 8 2991
= 6933 6934
all 6935
spec 37 96 257
spec 6936 54 6937
spec 6932 0 6938
subst 6920 6921 6913 6929 6939
= 6915 112
refl 6914
law 6942
subst 6941 147 196 6805 6943
subst 6917 6918 6913 6940 6944
subst 6916 6914 6913 6945 6943
+ 624 0
+ 1038 8
= 6948 0
+ 1038 0
= 6950 6931
+ 1378 0
+ 54 11
= 6952 6953
all 6954
spec 26 54 257
spec 6955 96 6956
spec 6951 0 6957
subst 6949 6921 6913 6929 6958
= 2972 16
+ 96 54
spec 6924 54 6925
+ 111 54
= 0 6963
= 6963 0
s 3329
+ 111 1
s 6967
= 6968 147
refl 6966
law 6970
subst 6969 3329 96 3331 6971
addS 96 1
law 6973
subst 6965 6966 228 6972 6974
refl 6961
law 6976
subst 6964 6961 228 6975 6977
subst 2313 6961 624 6962 6978
refl 229
law 6980
subst 6960 228 624 6979 6981
subst 6902 6947 6913 6959 6982
subst 6902 6913 6914 6946 6983
subst 6911 147 8 6912 6984
subst 6902 119 20 6910 6985
mp 2425 6901 6986
intro 6987
mp 2432 257 6988
intro 6989
gen 6990
mp 150 6900 6991
intro 6992
dne 6993
mp 2428 257 6994
intro 6995
= 96 97
subst 3018 0 1 257 3020
= 0 3329
refl 1110
law 7000
subst 6999 1110 20 1112 7001
subst 6997 1 0 6998 7002
subst 1031 28 8 257 7003
mp 40 257 7004
intro 7005
dne 7006
mp 2428 257 7007
intro 7008
mp 146 6996 7009
intro 7010
dne 7011
mp 2428 257 7012
intro 7013
gen 7014
mp 91 257 7015
intro 7016
dne 7017
intro 7018
intro 7019
gen 7020
gen 7021
mp 170 6898 7022
intro 7023
imp 182 261
all 7025
imp 160 7026
all 7027
imp 86 83
= 11 1
imp 7030 83
all 7031
imp 7032 83
imp 7029 7033
all 7034
ind 160
spec 86 0 257
mp 86 257 7037
intro 7038
dne 7039
intro 7040
gen 7041
mp 7035 7036 7042
spec 137 0 257
spec 136 20 7044
imp 5503 83
imp 7046 4100
spec 7047 0 257
= 247 9
imp 7049 83
all 7050
imp 7051 83
imp 5503 7052
spec 137 20 257
spec 7053 0 7054
mp 105 7055 257
subst 2476 147 8 6912 7056
mp 2428 257 7057
intro 7058
mp 6843 7048 7059
mp 6847 7045 7060
subst 3037 147 8 6912 7061
mp 2962 257 7062
intro 7063
gen 7064
mp 150 6900 7065
intro 7066
dne 7067
mp 261 257 7068
intro 7069
spec 86 9 257
subst 278 1 0 6998 7071
mp 261 257 7072
intro 7073
mp 146 7070 7074
intro 7075
dne 7076
intro 7077
gen 7078
intro 7079
gen 7080
mp 7028 7043 7081
mp 161 7024 7082
intro 7083
= 147 1
imp 7085 83
= 9 147
imp 7087 83
all 7088
imp 7089 83
imp 7086 7090
imp 152 7091
all 7092
imp 2352 83
= 1 147
imp 7095 83
all 7096
imp 7097 83
imp 7094 7098
ind 152
mp 2352 257 2358
intro 7101
dne 7102
intro 7103
mp 7099 7100 7104
= 147 147
spec 7088 0 257
refl 147
law 7108
mp 7106 7107 7109
intro 7110
intro 7111
intro 7112
gen 7113
mp 7093 7105 7114
mp 153 7084 7115
intro 7116
nz 0
law 7118
+ 8 147
= 7120 1492
+ 0 9
= 7122 2
= 9 1
imp 7123 7124
+ 0 130
= 7126 16
imp 7127 2472
all 7128
spec 49 147 257
spec 7129 1 7130
spec 7125 8 7131
+ 20 9
= 7133 0
+ 130 8
= 7135 0
= 0 1110
refl 1492
law 7138
subst 7137 1492 8 1494 7139
subst 7136 8 1492 7140 257
+ 54 16
= 0 7135
+ 876 8
= 7144 0
+ 54 21
= 7146 196
= 28 45
spec 18 8 257
spec 7148 0 7149
refl 6953
law 7151
subst 7147 11 16 7150 7152
+ 876 0
+ 54 28
= 7154 7155
spec 6955 8 6956
spec 7156 0 7157
subst 7145 6953 7142 7153 7158
= 7135 16
spec 7148 54 7149
+ 20 54
= 0 7162
= 7162 0
s 1110
= 7165 147
refl 6794
law 7167
subst 7166 1492 8 1494 7168
addS 8 1
law 7170
subst 7164 6794 9 7169 7171
refl 6790
law 7173
subst 7163 6790 9 7172 7174
subst 1365 6790 1378 7161 7175
refl 10
law 7177
subst 7160 9 1378 7176 7178
subst 7136 6952 7142 7159 7179
subst 7143 10 7142 7180 7178
+ 8 196
+ 20 1378
= 7183 0
+ 20 196
= 7185 7155
+ 96 11
+ 8 97
= 7187 7188
all 7189
spec 37 8 257
spec 7190 54 7191
spec 7186 0 7192
subst 7184 6953 7142 7153 7193
= 7133 28
refl 7120
law 7196
subst 7195 147 196 6805 7197
subst 7134 7182 7142 7194 7198
subst 7134 7142 10 7181 7199
subst 7134 10 1492 7141 7200
mp 7121 7132 7201
mp 7085 7119 7202
mp 83 257 7203
intro 7204
gen 7205
mp 141 257 7206
intro 7207
dne 7208
intro 7209
gen 7210
mp 144 7117 7211
intro 7212
= 229 130
imp 7214 83
all 7215
imp 7216 83
spec 7215 0 257
= 293 147
= 0 119
refl 28
law 7221
subst 7220 28 8 257 7222
subst 2480 8 28 7223 2482
+ 54 45
s 28
s 119
= 0 7227
= 7227 0
+ 45 54
+ 8 96
+ 7231 54
= 7232 0
+ 0 876
= 7182 6953
spec 37 0 257
spec 36 54 7236
spec 7235 20 7237
+ 0 7162
+ 8 6961
= 7240 11
= 97 6814
spec 18 20 257
spec 7242 54 7243
refl 7239
law 7245
subst 7241 7162 876 7244 7246
+ 7231 0
= 7248 7188
spec 26 0 257
spec 25 20 7250
spec 7249 54 7251
subst 7233 7239 7234 7247 7252
subst 7233 7234 7225 7238 7253
s 45
= 0 7232
+ 45 1
s 7257
+ 7231 1
s 7259
= 7260 147
add0 45
law 7262
refl 7258
law 7264
subst 7261 7257 45 7263 7265
addS 45 1
law 7267
subst 7233 7258 7255 7266 7268
refl 7230
law 7270
subst 7256 7230 7255 7269 7271
= 7227 147
spec 7242 0 7243
refl 7226
law 7275
subst 7273 28 45 7274 7276
subst 7229 7255 7230 7272 7277
subst 7229 7230 7225 7254 7278
subst 7228 7226 7225 7279 7276
+ 624 8
= 7281 0
+ 54 119
= 7283 196
refl 7155
law 7285
subst 7284 28 45 7274 7286
= 6947 6921
spec 6955 20 6956
spec 7288 0 7289
subst 7282 7155 7225 7287 7290
= 293 16
= 0 6961
= 6961 0
= 6966 147
refl 7165
law 7296
subst 7295 1110 20 1112 7297
addS 20 1
law 7299
subst 7294 7165 130 7298 7300
refl 7162
law 7302
subst 7293 7162 130 7301 7303
subst 875 7162 876 7244 7304
refl 131
law 7306
subst 7292 130 876 7305 7307
subst 698 7154 7225 7291 7308
subst 698 7225 7226 7280 7309
subst 7219 28 8 7224 7310
mp 132 7218 7311
intro 7312
mp 7217 257 7313
intro 7314
gen 7315
mp 91 257 7316
intro 7317
dne 7318
intro 7319
gen 7320
gen 7321
mp 138 7213 7322
intro 7323
= 5443 117
imp 7325 83
all 7326
imp 7327 83
= 5458 4914
imp 7329 83
all 7330
imp 7331 83
+ 4914 11
= 7333 117
spec 7330 11 257
+ 5457 21
= 7336 6814
= 0 207
= 0 3304
refl 4060
law 7340
subst 7339 4060 111 257 7341
refl 111
law 7343
subst 7338 111 4060 7342 7344
= 7336 4059
= 0 2445
refl 97
law 7348
subst 7347 97 20 257 7349
subst 6903 20 97 7350 6909
= 7336 0
+ 96 207
+ 8 7353
+ 0 7354
+ 4060 97
+ 3304 2445
= 0 7357
= 7357 0
+ 8 207
+ 7360 6814
+ 20 206
+ 8 111
+ 7362 7363
= 7364 0
+ 0 7353
+ 8 7366
spec 7190 0 7191
spec 35 7353 7368
+ 207 6814
+ 8 7370
+ 206 7363
+ 20 7372
= 7373 28
= 7372 0
+ 0 4914
+ 8 5457
= 7377 11
+ 0 206
= 4054 7379
spec 18 207 257
spec 7380 96 7381
refl 7376
law 7383
subst 7378 4914 7353 7382 7384
+ 437 11
+ 8 4068
= 7386 7387
all 7388
spec 37 207 257
spec 7389 0 7390
spec 6715 96 7391
subst 7375 7376 7366 7385 7392
refl 7371
law 7394
subst 7374 7370 7366 7393 7395
+ 7362 0
+ 20 4054
= 7397 7398
= 5427 7187
all 7400
spec 26 8 257
spec 7401 207 7402
spec 7399 6814 7403
subst 7365 7371 7367 7396 7404
subst 7365 7367 7355 7369 7405
+ 7360 97
+ 7362 2445
= 7408 7397
refl 7407
law 7410
subst 7409 97 6814 6926 7411
+ 0 2445
= 7357 7413
spec 7380 8 7381
refl 7356
law 7416
subst 7414 4060 7360 7415 7417
subst 7359 7407 7361 7412 7418
subst 7359 7361 7355 7406 7419
subst 7358 7356 7355 7420 7417
+ 7353 16
+ 111 206
+ 7423 6809
= 7424 0
+ 0 7360
+ 96 7426
+ 8 7362
+ 111 7428
= 7429 0
+ 96 7360
+ 0 7431
+ 111 7362
+ 8 7433
= 7434 11
+ 111 28
+ 20 112
= 7436 7437
spec 6936 8 6937
spec 7438 207 7439
refl 7432
law 7441
subst 7435 7431 7354 7440 7442
+ 111 11
+ 8 112
= 7444 7445
spec 6936 0 6937
spec 7446 7360 7447
subst 7430 7432 7355 7443 7448
+ 207 16
+ 96 7450
+ 206 6809
+ 111 7452
= 7453 112
= 7452 0
+ 0 4060
+ 8 3304
= 7457 11
refl 7456
law 7459
subst 7458 4060 7360 7415 7460
spec 6715 8 7391
subst 7455 7456 7426 7461 7462
refl 7451
law 7464
subst 7454 7450 7426 7463 7465
+ 7423 0
+ 111 4054
= 7467 7468
+ 4060 0
= 7470 6933
all 7471
spec 26 96 257
spec 7472 207 7473
spec 7469 16 7474
subst 7425 7451 7427 7466 7475
subst 7425 7427 7355 7449 7476
+ 7353 11
+ 7423 21
= 7479 7467
refl 7478
law 7481
subst 7480 11 16 7150 7482
+ 0 21
= 7336 7484
refl 7333
law 7486
subst 7485 4914 7353 7382 7487
subst 7352 7478 7422 7483 7488
subst 7352 7422 7355 7477 7489
subst 7352 7355 7356 7421 7490
subst 7346 97 20 7351 7491
subst 7337 4060 111 7345 7492
mp 7334 7335 7493
intro 7494
mp 7332 257 7495
intro 7496
gen 7497
mp 100 257 7498
intro 7499
dne 7500
mp 7328 257 7501
intro 7502
gen 7503
mp 115 257 7504
intro 7505
dne 7506
intro 7507
intro 7508
gen 7509
gen 7510
gen 7511
gen 7512
mp 129 7324 7513
intro 7514
= 112 20
imp 7516 83
all 7517
imp 7518 83
= 7444 20
spec 2993 11 257
+ 207 21
= 7522 0
= 7522 16
= 0 111
= 0 2996
refl 2445
law 7527
subst 7526 2445 96 257 7528
refl 96
law 7530
subst 7525 96 2445 7529 7531
+ 0 7363
+ 2445 0
+ 2996 8
= 0 7535
= 7535 0
+ 7363 0
+ 20 207
+ 7539 8
= 7540 0
+ 8 6739
spec 35 111 7368
+ 20 4060
= 7544 28
spec 6615 0 6616
refl 7445
law 7547
subst 7545 112 6739 7546 7548
+ 7539 0
+ 20 2991
= 7550 7551
spec 7401 111 7402
spec 7552 0 7553
subst 7541 7445 7542 7549 7554
subst 7541 7542 7533 7543 7555
= 7535 16
spec 6615 8 6616
refl 7534
law 7559
subst 7557 2445 7363 7558 7560
subst 7537 7538 7533 7556 7561
subst 7536 7534 7533 7562 7560
+ 111 16
+ 207 6809
= 7565 0
+ 8 2996
= 7567 11
refl 7413
law 7569
subst 7568 2445 7363 7558 7570
spec 6716 0 6717
spec 6935 8 7572
subst 7566 7413 7533 7571 7573
= 7522 2991
refl 7444
law 7576
subst 7575 11 16 7150 7577
subst 7523 7564 7533 7574 7578
subst 7523 7533 7534 7563 7579
subst 7524 2445 96 7532 7580
subst 7523 97 20 7351 7581
mp 7520 7521 7582
intro 7583
mp 2995 257 7584
intro 7585
gen 7586
mp 100 257 7587
intro 7588
dne 7589
mp 7519 257 7590
intro 7591
gen 7592
mp 100 257 7593
intro 7594
dne 7595
intro 7596
intro 7597
gen 7598
gen 7599
gen 7600
mp 110 7515 7601
intro 7602
= 1492 0
spec 90 1 257
= 1110 0
subst 7606 8 0 257 1494
mp 7604 7605 7607
intro 7608
intro 7609
gen 7610
gen 7611
mp 95 7603 7612
intro 7613
spec 84 0 257
mp 6 7615 6774
intro 7616
gen 7617
mp 87 7614 7618
intro 7619
* 188 8
= 7621 0
* 0 21
* 8 188
= 7624 0
* 0 20
+ 7626 64
* 8 96
* 8 20
+ 7628 7629
= 7630 0
+ 70 64
+ 6575 7629
= 7633 6577
spec 66 0 257
spec 65 8 7635
refl 7632
law 7637
subst 7634 64 59 7636 7638
+ 0 7629
= 7630 7640
spec 65 20 7635
refl 7627
law 7643
subst 7641 7626 70 7642 7644
subst 7631 7632 77 7639 7645
* 8 97
+ 7628 59
= 7647 7648
spec 74 0 257
spec 73 20 7650
spec 7649 8 7651
subst 7625 7627 77 7646 7652
* 188 0
* 0 188
= 7654 7655
spec 66 21 257
spec 7656 0 7657
subst 7622 7623 77 7653 7658
gen 7659
gen 7660
gen 7661
mp 81 7620 7662
intro 7663
* 20 7120
* 20 147
+ 69 7666
= 7665 7667
imp 72 7668
all 7669
* 8 2
* 8 1
+ 59 7672
= 7671 7673
ind 72
* 20 1492
= 7676 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 7680 7681
* 20 1
= 0 7683
mul0 8
law 7685
refl 7672
law 7687
subst 7684 7672 1 7686 7688
refl 7679
law 7690
subst 7682 1 7672 7689 7691
= 0 7680
add0 59
law 7694
subst 7693 7679 59 7695 7691
subst 7678 7679 7673 7692 7696
= 7676 70
refl 7671
law 7699
subst 7698 2 0 1168 7700
subst 7677 59 7673 7697 7701
mp 7674 7675 7702
* 96 7133
= 7704 0
* 20 12
s 21
* 96 7707
= 7708 0
+ 68 20
* 96 21
+ 7711 96
= 7712 0
+ 71 20
* 96 20
+ 7715 6575
+ 7716 96
= 7717 0
+ 70 20
+ 69 7719
+ 6575 96
+ 7715 7721
+ 7715 0
= 7722 7723
* 96 9
= 0 7725
mulS 20 0
law 7727
refl 7666
law 7729
subst 7726 7666 7719 7728 7730
refl 7720
law 7732
subst 7724 7719 7666 7731 7733
+ 7716 0
+ 7715 6577
= 7735 7736
* 111 96
+ 7738 8
+ 7739 0
+ 7738 11
= 7740 7741
all 7742
spec 26 69 257
spec 7743 70 7744
spec 7737 20 7745
subst 7718 7720 7667 7734 7746
= 7712 6814
refl 7710
law 7749
subst 7748 68 71 257 7750
subst 7713 7714 7667 7747 7751
mulS 20 11
law 7753
subst 7709 7710 7667 7752 7754
* 96 0
= 7704 7756
addS 8 0
law 7758
refl 7665
law 7760
subst 7757 7120 12 7759 7761
subst 7705 7706 7667 7755 7762
intro 7763
gen 7764
mp 7670 7703 7765
gen 7766
gen 7767
mp 75 7664 7768
intro 7769
* 8 147
* 147 8
= 7771 7772
imp 65 7773
all 7774
* 0 1
= 7776 51
ind 65
= 7672 0
= 0 365
refl 51
law 7781
subst 7780 51 1 1152 7782
mul0 0
law 7784
subst 7779 1 51 7783 7785
mp 7777 7778 7786
* 20 9
= 7788 0
+ 59 8
+ 69 20
= 7791 0
+ 64 8
* 9 20
= 0 7794
spec 62 0 257
spec 61 8 7796
refl 7772
law 7798
subst 7795 7772 7793 7797 7799
= 7791 45
refl 7790
law 7802
subst 7801 59 64 257 7803
subst 7792 7793 7772 7800 7804
mulS 8 0
law 7806
subst 7789 7790 7772 7805 7807
intro 7808
gen 7809
mp 7775 7787 7810
gen 7811
mp 67 7770 7812
intro 7813
* 9 147
+ 7771 147
= 7815 7816
imp 61 7817
all 7818
* 147 1
+ 7776 1
= 7820 7821
ind 61
* 9 1
= 7824 0
+ 7672 1
= 0 7826
add0 7776
law 7828
refl 7821
law 7830
subst 7827 7821 7776 7829 7831
= 0 7672
refl 7776
law 7834
subst 7833 7776 1 7785 7835
subst 1709 7776 7821 7832 7836
mul0 147
law 7838
subst 7825 1 7821 7837 7839
mp 7822 7823 7840
* 130 9
= 7842 0
+ 58 9
* 130 8
+ 7845 130
= 7846 0
+ 60 9
+ 69 8
+ 7849 130
= 7850 0
+ 60 8
s 7852
+ 7849 20
s 7854
= 7855 0
+ 7790 0
s 7857
+ 7791 8
s 7859
= 7860 0
+ 7790 147
+ 7791 9
= 7863 7122
= 0 7788
refl 7771
law 7866
subst 7865 7771 7790 7807 7867
refl 7862
law 7869
subst 7864 7790 7771 7868 7870
= 0 7863
addS 7790 0
law 7873
subst 7872 7862 7858 7874 7870
subst 7861 7862 7816 7871 7875
= 7855 147
+ 7849 0
+ 7681 8
= 7878 7879
+ 7715 8
+ 7881 0
+ 7723 8
= 7882 7883
all 7884
spec 32 59 257
spec 7885 0 7886
spec 7880 8 7887
refl 7853
law 7889
subst 7877 7852 7857 7888 7890
subst 7856 7858 7816 7876 7891
addS 60 8
law 7893
subst 7851 7853 7816 7892 7894
= 7846 7126
refl 7844
law 7897
subst 7896 58 60 257 7898
subst 7847 7848 7816 7895 7899
mulS 9 0
law 7901
subst 7843 7844 7816 7900 7902
intro 7903
gen 7904
mp 7819 7841 7905
gen 7906
mp 63 7814 7907
intro 7908
* 54 147
= 7910 147
imp 56 7911
all 7912
* 54 1
= 7914 1
ind 56
mul0 54
law 7917
mp 7915 7916 7918
* 54 9
= 7920 0
+ 354 54
= 7922 0
s 3259
+ 354 1
s 7925
= 7926 0
s 55
s 354
= 7929 147
refl 7928
law 7931
subst 7930 55 0 257 7932
= 7926 147
add0 55
law 7935
refl 7924
law 7937
subst 7934 3259 55 7936 7938
subst 7927 7928 147 7933 7939
addS 55 1
law 7941
subst 7923 7924 147 7940 7942
mulS 54 0
law 7944
subst 7921 3673 147 7943 7945
intro 7946
gen 7947
mp 7913 7919 7948
mp 57 7909 7949
intro 7950
* 1 147
= 7952 1
imp 52 7953
all 7954
* 1 1
= 7956 1
ind 52
mul0 1
law 7959
mp 7957 7958 7960
* 1 9
= 7962 0
+ 365 1
= 7964 0
add0 51
law 7966
subst 7965 51 1 257 7967
mulS 1 0
law 7969
subst 7963 827 1 7968 7970
intro 7971
gen 7972
mp 7955 7961 7973
mp 53 7951 7974
intro 7975
= 97 28
= 96 20
imp 7977 7978
= 112 11
imp 7980 2218
all 7981
spec 43 20 257
spec 7982 8 7983
spec 7979 0 7984
= 7231 0
spec 17 8 6788
subst 7986 16 11 7987 257
subst 4926 45 11 7988 7274
mp 39 7985 7989
intro 7990
gen 7991
gen 7992
gen 7993
mp 50 7976 7994
intro 7995
+ 20 147
= 7997 7120
imp 7998 40
imp 41 7999
all 8000
= 1492 2
imp 8002 88
ind 41
subst 7606 2 0 1168 257
subst 187 1492 0 8005 7140
intro 8006
mp 8003 8004 8007
= 7226 12
inj 28 11
law 8010
+ 96 9
= 8012 0
subst 8013 7120 12 7759 257
= 0 8012
addS 20 0
law 8016
refl 7997
law 8018
subst 8015 7997 7226 8017 8019
subst 7229 7997 12 8014 8020
mp 8009 8011 8021
mp 39 257 8022
intro 8023
intro 8024
gen 8025
mp 8001 8008 8026
gen 8027
gen 8028
mp 44 7996 8029
intro 8030
+ 96 21
= 8032 0
+ 188 8
= 8034 0
+ 6809 0
+ 4111 0
+ 20 97
= 8037 8038
spec 7401 20 7402
spec 8039 0 8040
= 8034 16
spec 7242 8 7243
refl 22
law 8044
subst 8042 21 6809 8043 8045
subst 8035 8036 34 8041 8046
= 0 8034
+ 188 0
+ 96 28
= 8049 8050
= 7534 7444
all 8052
spec 26 20 257
spec 8053 8 8054
spec 8051 0 8055
subst 8048 22 23 8056 8045
subst 8033 22 34 8047 8057
gen 8058
gen 8059
gen 8060
mp 38 8031 8061
intro 8062
+ 20 16
+ 119 20
= 0 8065
spec 8053 0 8054
spec 7400 8 8067
refl 29
law 8069
subst 8066 29 8064 8068 8070
= 8032 97
refl 23
law 8073
subst 8072 11 16 7150 8074
subst 8033 8064 29 8071 8075
subst 8035 23 29 8076 8056
gen 8077
gen 8078
gen 8079
mp 33 8063 8080
intro 8081
+ 21 147
+ 20 7120
= 8083 8084
imp 24 8085
all 8086
+ 11 1
+ 8 2
= 8088 8089
ind 24
+ 21 1
= 8092 0
= 21 28
= 0 1492
refl 2
law 8096
subst 8095 2 0 1168 8097
refl 11
law 8099
subst 8094 0 2 8098 8100
add0 11
law 8102
subst 8093 11 8089 8101 8103
mp 8090 8091 8104
+ 188 9
= 8106 0
s 22
s 8034
= 8109 0
s 23
s 8032
= 8112 0
+ 20 12
+ 96 7707
= 8115 97
= 0 7133
subst 8117 7120 12 7759 7197
refl 8114
law 8119
subst 8116 12 7120 8118 8120
= 0 8115
addS 20 11
law 8123
subst 8122 8114 8111 8124 8120
subst 8113 8114 8084 8121 8125
= 8109 147
refl 8108
law 8128
subst 8127 22 23 257 8129
subst 8110 8111 8084 8126 8130
addS 21 0
law 8132
subst 8107 8108 8084 8131 8133
intro 8134
gen 8135
mp 8087 8105 8136
gen 8137
gen 8138
mp 27 8082 8139
intro 8140
+ 147 8
= 7120 8142
imp 17 8143
all 8144
= 2 5
ind 17
= 0 1486
refl 5
law 8149
subst 8148 5 0 6774 8150
subst 7604 0 5 8151 1168
mp 8146 8147 8152
= 7707 0
s 16
+ 9 20
= 0 8156
spec 14 0 257
spec 13 8 8158
refl 8142
law 8160
subst 8157 8142 8155 8159 8161
= 7707 147
refl 12
law 8164
subst 8163 11 16 257 8165
subst 8154 8155 8142 8162 8166
subst 7134 12 8142 8167 7759
intro 8168
gen 8169
mp 8145 8153 8170
gen 8171
mp 19 8141 8172
intro 8173
+ 9 147
s 7120
= 8175 8176
imp 13 8177
all 8178
+ 147 1
= 8180 6793
ind 13
+ 9 1
= 8183 0
subst 7087 0 2 8098 7109
add0 147
law 8186
subst 8184 147 6793 8185 8187
mp 8181 8182 8188
+ 130 9
= 8190 0
s 10
s 7135
= 8193 0
s 12
s 7707
= 8196 147
refl 8195
law 8198
subst 8197 12 7120 8118 8199
= 8193 147
refl 8192
law 8202
subst 8201 10 12 257 8203
subst 8194 8195 8176 8200 8204
addS 9 0
law 8206
subst 8191 8192 8176 8205 8207
intro 8208
gen 8209
mp 8179 8189 8210
gen 8211
mp 15 8174 8212
intro 8213
+ 1 147
= 8215 147
imp 6 8216
all 8217
ind 6
mp 604 8219 1118
+ 1 9
= 8221 0
s 5
s 1486
= 8224 147
refl 8223
law 8226
subst 8225 5 0 257 8227
addS 1 0
law 8229
subst 8222 8223 147 8228 8230
intro 8231
gen 8232
mp 8218 8220 8233
mp 7 8214 8234
intro 8235
gen 1168
mp 4 8236 8237"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ n0)) → False)) → False) → (n3 = (Nat.succ n1))) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = (Nat.succ (Nat.succ n1)))) → False)) → False) → (n3 = (Nat.succ n2)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ n0))) → (n3 = (Nat.succ n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = (Nat.succ (Nat.succ n1))))) → (n3 = (Nat.succ n2)))))))) :=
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
