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
imp 23 20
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
= 0 8
imp 227 228
= 0 9
imp 101 230
hyp
intro 232
imp 227 83
s 96
+ 235 0
= 236 8
imp 237 83
all 238
imp 239 83
imp 240 83
= 11 96
imp 242 83
all 243
imp 244 83
imp 241 245
spec 180 8 232
spec 246 20 247
+ 20 96
s 249
+ 250 0
= 251 249
imp 252 83
all 253
imp 254 83
+ 8 20
spec 143 256 232
+ 96 130
+ 258 0
= 259 249
imp 260 83
all 261
imp 262 83
= 251 258
imp 264 83
all 265
imp 266 83
+ 96 111
s 268
+ 269 0
+ 111 235
= 270 271
imp 272 83
all 273
imp 274 83
+ 271 0
= 276 8
imp 277 83
all 278
imp 279 83
= 270 8
imp 281 83
all 282
imp 283 83
imp 280 284
imp 275 285
+ 111 203
s 287
+ 288 0
= 289 20
imp 290 83
all 291
imp 292 83
= 289 8
imp 294 83
all 295
imp 296 83
imp 92 297
imp 293 298
all 299
+ 20 9
s 256
spec 109 302 232
spec 300 301 303
spec 286 256 304
+ 302 1
= 306 301
spec 265 1 232
+ 250 1
= 309 0
* 54 8
* 54 20
+ 312 54
+ 311 313
+ 51 314
= 0 258
= 258 0
* 1 8
+ 312 1
+ 318 319
+ 51 320
+ 195 54
+ 311 322
+ 51 323
+ 321 324
+ 320 323
= 326 314
+ 1 1
= 328 1
* 54 96
+ 330 1
+ 195 331
* 1 96
+ 333 54
+ 312 334
+ 332 335
+ 330 54
+ 312 337
= 336 338
+ 51 332
+ 51 335
+ 340 341
+ 51 338
= 342 343
imp 339 344
imp 329 345
* 54 111
+ 347 1
+ 333 348
* 1 111
+ 350 54
+ 330 351
+ 349 352
= 353 8
+ 51 349
+ 51 352
+ 355 356
+ 51 8
= 357 358
imp 354 359
imp 329 360
all 361
= 328 20
* 54 203
+ 364 1
+ 350 365
* 1 203
+ 367 54
+ 347 368
+ 366 369
= 370 8
+ 51 366
+ 51 369
+ 372 373
= 374 213
imp 371 375
imp 363 376
all 377
all 378
* 54 202
+ 380 1
+ 367 381
+ 382 96
= 383 8
+ 51 382
+ 51 96
+ 385 386
= 387 213
imp 384 388
imp 363 389
all 390
all 391
all 392
+ 51 111
+ 394 386
= 395 213
imp 207 396
imp 363 397
all 398
all 399
all 400
all 401
+ 1 203
= 403 20
+ 394 211
= 405 213
imp 207 406
imp 404 407
all 408
all 409
all 410
all 411
all 412
spec 222 1 232
spec 413 1 414
spec 402 320 415
spec 393 323 416
spec 379 1 417
spec 362 314 418
spec 346 0 419
spec 3 1 232
mp 329 420 421
+ 319 322
= 423 313
+ 1 54
= 425 54
+ 331 334
= 427 337
+ 51 331
+ 55 334
+ 429 430
+ 55 337
= 431 432
imp 428 433
imp 426 434
+ 348 351
= 436 8
+ 51 348
+ 55 351
+ 438 439
+ 55 8
= 440 441
imp 437 442
imp 426 443
all 444
= 425 20
+ 365 368
= 447 8
+ 51 365
+ 55 368
+ 449 450
= 451 213
imp 448 452
imp 446 453
all 454
all 455
+ 381 96
= 457 8
+ 51 381
+ 55 96
+ 459 460
= 461 213
imp 458 462
imp 446 463
all 464
all 465
all 466
+ 394 460
= 468 213
imp 207 469
imp 446 470
all 471
all 472
all 473
all 474
spec 413 54 414
spec 475 319 476
spec 467 322 477
spec 456 54 478
spec 445 313 479
spec 435 8 480
spec 6 54 232
mp 426 481 482
+ 54 1
= 484 54
+ 55 1
+ 51 54
+ 486 487
+ 55 54
= 488 489
imp 426 490
imp 485 491
= 425 8
= 488 441
imp 493 494
imp 485 495
all 496
= 484 20
= 488 213
imp 493 499
imp 498 500
all 501
all 502
+ 1 96
= 504 8
+ 486 386
= 506 213
imp 505 507
imp 498 508
all 509
all 510
all 511
+ 55 111
+ 513 386
= 514 213
imp 207 515
imp 498 516
all 517
all 518
all 519
all 520
+ 54 203
= 522 20
+ 513 211
= 524 213
imp 207 525
imp 523 526
all 527
all 528
all 529
all 530
all 531
spec 222 54 232
spec 532 1 533
spec 521 1 534
spec 512 54 535
spec 503 54 536
spec 497 54 537
spec 492 20 538
spec 3 54 232
mp 485 539 540
mp 426 541 482
mp 424 483 542
mp 327 422 543
= 9 324
= 20 321
+ 318 332
= 96 547
= 130 0
+ 547 0
= 258 550
imp 549 551
imp 548 552
= 111 8
= 235 0
= 271 11
imp 555 556
imp 554 557
all 558
= 203 8
+ 203 20
= 561 11
imp 183 562
imp 560 563
all 564
all 565
spec 190 20 232
spec 566 9 567
spec 559 321 568
spec 553 324 569
= 0 547
= 547 0
+ 1 20
spec 6 20 232
+ 1 320
+ 1 332
= 576 5
= 332 0
+ 1 319
+ 1 331
= 580 5
= 331 0
+ 20 1
add0 20
law 584
= 331 2
spec 56 20 232
refl 319
law 588
subst 586 312 20 587 589
subst 582 583 20 585 590
refl 579
law 592
subst 581 319 20 591 593
+ 0 331
= 332 595
spec 52 8 232
refl 320
law 598
subst 596 318 1 597 599
subst 578 579 573 594 600
subst 578 573 20 574 601
refl 575
law 603
subst 577 320 20 602 604
+ 0 332
= 547 606
spec 52 0 232
refl 321
law 609
subst 607 51 1 608 610
subst 572 575 573 605 611
subst 572 573 20 574 612
subst 571 321 20 613 610
mp 546 570 614
+ 54 8
+ 54 20
= 617 0
+ 318 322
+ 51 619
+ 195 1
+ 311 621
+ 51 622
+ 620 623
+ 619 622
= 625 323
+ 195 334
+ 333 1
+ 312 628
+ 627 629
= 630 335
+ 51 627
+ 51 629
+ 632 633
= 634 341
imp 631 635
imp 329 636
+ 333 351
+ 350 1
+ 330 639
+ 638 640
= 641 8
+ 51 638
+ 51 640
+ 643 644
= 645 358
imp 642 646
imp 329 647
all 648
+ 350 368
+ 367 1
+ 347 651
+ 650 652
= 653 8
+ 51 650
+ 51 652
+ 655 656
= 657 213
imp 654 658
imp 363 659
all 660
all 661
* 1 202
+ 663 54
+ 367 664
+ 665 96
= 666 8
+ 51 665
+ 668 386
= 669 213
imp 667 670
imp 363 671
all 672
all 673
all 674
spec 402 619 415
spec 675 622 676
spec 662 1 677
spec 649 323 678
spec 637 0 679
mp 329 680 421
+ 322 621
= 682 322
+ 334 628
= 684 334
+ 51 334
+ 55 628
+ 686 687
= 688 430
imp 685 689
imp 426 690
+ 351 639
= 692 8
+ 51 351
+ 55 639
+ 694 695
= 696 441
imp 693 697
imp 426 698
all 699
+ 368 651
= 701 8
+ 51 368
+ 55 651
+ 703 704
= 705 213
imp 702 706
imp 446 707
all 708
all 709
+ 664 96
= 711 8
+ 51 664
+ 713 460
= 714 213
imp 712 715
imp 446 716
all 717
all 718
all 719
spec 475 322 476
spec 720 621 721
spec 710 54 722
spec 700 322 723
spec 691 8 724
mp 426 725 482
+ 51 1
+ 487 727
= 728 487
imp 485 729
imp 329 730
= 484 8
= 728 358
imp 732 733
imp 329 734
all 735
= 728 213
imp 732 737
imp 363 738
all 739
all 740
+ 54 96
= 742 8
+ 487 386
= 744 213
imp 743 745
imp 363 746
all 747
all 748
all 749
spec 402 54 415
spec 750 1 751
spec 741 1 752
spec 736 54 753
spec 731 20 754
mp 329 755 421
mp 485 756 540
mp 683 726 757
mp 626 681 758
= 8 623
= 54 620
+ 318 627
= 54 762
+ 762 0
= 617 764
imp 183 765
imp 763 766
= 54 8
= 96 0
= 742 11
imp 769 770
imp 768 771
all 772
= 617 11
imp 183 774
imp 768 775
all 776
all 777
spec 190 54 232
spec 778 8 779
spec 773 620 780
spec 767 623 781
= 54 619
= 54 0
+ 318 0
= 54 785
imp 784 786
spec 200 0 232
spec 199 54 788
spec 787 619 789
= 54 322
= 54 196
imp 784 792
+ 333 0
= 8 794
imp 88 795
all 796
spec 200 8 232
spec 797 54 798
spec 793 322 799
= 54 54
= 54 794
imp 784 802
+ 350 0
= 8 804
imp 88 805
all 806
spec 200 20 232
spec 807 54 808
spec 803 54 809
refl 54
law 811
mp 801 810 812
mp 791 800 813
mp 783 790 814
mp 761 782 815
+ 318 629
= 0 817
= 817 0
+ 1 8
spec 6 8 232
+ 1 622
+ 1 629
= 823 5
= 629 0
+ 8 1
add0 8
law 827
+ 8 621
+ 20 628
= 830 28
= 628 0
add0 1
law 833
= 628 2
spec 52 20 232
refl 621
law 837
subst 835 195 1 836 838
subst 832 328 1 834 839
refl 829
law 841
subst 831 621 1 840 842
+ 0 628
= 629 844
spec 56 8 232
refl 622
law 847
subst 845 311 8 846 848
subst 825 829 826 843 849
subst 825 826 8 828 850
refl 822
law 852
subst 824 622 8 851 853
+ 0 629
= 817 855
refl 623
law 857
subst 856 51 1 608 858
subst 819 822 820 854 859
subst 819 820 8 821 860
subst 818 623 8 861 858
mp 760 816 862
subst 618 624 324 759 863
spec 193 8 232
subst 549 616 324 864 865
mp 545 615 866
subst 317 325 315 544 867
refl 301
law 869
subst 316 301 315 868 870
+ 318 621
+ 51 872
+ 315 873
+ 314 872
= 875 314
+ 195 628
+ 338 877
= 878 338
+ 51 877
+ 343 880
= 881 343
imp 879 882
imp 329 883
+ 347 54
+ 330 885
+ 333 639
+ 886 887
= 888 8
+ 51 886
+ 51 887
+ 890 891
= 892 358
imp 889 893
imp 329 894
all 895
+ 364 54
+ 347 897
+ 350 651
+ 898 899
= 900 8
+ 51 898
+ 51 899
+ 902 903
= 904 213
imp 901 905
imp 363 906
all 907
all 908
+ 380 54
+ 364 910
+ 911 96
= 912 8
+ 51 911
+ 914 386
= 915 213
imp 913 916
imp 363 917
all 918
all 919
all 920
spec 402 314 415
spec 921 872 922
spec 909 1 923
spec 896 314 924
spec 884 0 925
mp 329 926 421
+ 313 621
= 928 313
+ 337 628
= 930 337
+ 51 628
+ 432 932
= 933 432
imp 931 934
imp 485 935
+ 885 639
= 937 8
+ 55 885
+ 51 639
+ 939 940
= 941 441
imp 938 942
imp 485 943
all 944
+ 897 651
= 946 8
+ 55 897
+ 51 651
+ 948 949
= 950 213
imp 947 951
imp 498 952
all 953
all 954
+ 910 96
= 956 8
+ 55 910
+ 958 386
= 959 213
imp 957 960
imp 498 961
all 962
all 963
all 964
spec 521 313 534
spec 965 621 966
spec 955 54 967
spec 945 313 968
spec 936 8 969
mp 485 970 540
+ 489 727
= 972 489
imp 485 973
imp 485 974
= 972 441
imp 732 976
imp 485 977
all 978
= 972 213
imp 732 980
imp 498 981
all 982
all 983
+ 489 386
= 985 213
imp 743 986
imp 498 987
all 988
all 989
all 990
spec 521 54 534
spec 991 1 992
spec 984 54 993
spec 979 54 994
spec 975 20 995
mp 485 996 540
mp 485 997 540
mp 929 971 998
mp 876 927 999
= 1 873
= 302 315
+ 318 338
= 250 1003
= 1 0
+ 1003 0
= 309 1006
imp 1005 1007
imp 1004 1008
= 269 8
+ 269 1
= 1011 11
imp 1005 1012
imp 1010 1013
all 1014
= 288 8
+ 288 20
= 1017 11
imp 183 1018
imp 1016 1019
all 1020
all 1021
spec 190 302 232
spec 1022 1 1023
spec 1015 315 1024
spec 1009 873 1025
= 250 0
+ 54 256
+ 54 249
= 1029 0
+ 311 319
+ 51 1031
+ 620 1032
+ 619 1031
= 1034 314
+ 312 331
+ 627 1036
= 1037 338
+ 51 1036
+ 632 1039
= 1040 343
imp 1038 1041
imp 329 1042
+ 330 348
+ 638 1044
= 1045 8
+ 51 1044
+ 643 1047
= 1048 358
imp 1046 1049
imp 329 1050
all 1051
+ 347 365
+ 650 1053
= 1054 8
+ 51 1053
+ 655 1056
= 1057 213
imp 1055 1058
imp 363 1059
all 1060
all 1061
spec 675 1031 676
spec 1062 1 1063
spec 1052 314 1064
spec 1043 0 1065
mp 329 1066 421
+ 322 319
= 1068 313
+ 334 331
= 1070 337
+ 55 331
+ 686 1072
= 1073 432
imp 1071 1074
imp 426 1075
+ 351 348
= 1077 8
+ 55 348
+ 694 1079
= 1080 441
imp 1078 1081
imp 426 1082
all 1083
+ 368 365
= 1085 8
+ 55 365
+ 703 1087
= 1088 213
imp 1086 1089
imp 446 1090
all 1091
all 1092
spec 720 319 721
spec 1093 54 1094
spec 1084 313 1095
spec 1076 8 1096
mp 426 1097 482
+ 487 486
= 1099 489
imp 485 1100
imp 426 1101
= 1099 441
imp 732 1103
imp 426 1104
all 1105
= 1099 213
imp 732 1107
imp 446 1108
all 1109
all 1110
+ 487 460
= 1112 213
imp 743 1113
imp 446 1114
all 1115
all 1116
all 1117
spec 475 54 476
spec 1118 1 1119
spec 1111 54 1120
spec 1106 54 1121
spec 1102 20 1122
mp 426 1123 482
mp 485 1124 540
mp 1069 1098 1125
mp 1035 1067 1126
= 256 1032
= 249 0
= 1029 764
imp 1129 1130
imp 763 1131
= 268 0
+ 54 268
= 1134 11
imp 1133 1135
imp 768 1136
all 1137
spec 778 256 779
spec 1138 620 1139
spec 1132 1032 1140
mp 761 1141 815
+ 623 321
+ 622 320
= 1144 1031
+ 629 332
= 1146 1036
+ 633 340
= 1148 1039
imp 1147 1149
imp 329 1150
+ 640 349
= 1152 8
+ 644 355
= 1154 358
imp 1153 1155
imp 329 1156
all 1157
+ 652 366
= 1159 8
+ 656 372
= 1161 213
imp 1160 1162
imp 363 1163
all 1164
all 1165
+ 663 1
+ 364 1167
+ 1168 96
= 1169 8
+ 51 1168
+ 1171 386
= 1172 213
imp 1170 1173
imp 363 1174
all 1175
all 1176
all 1177
spec 402 622 415
spec 1178 320 1179
spec 1166 1 1180
spec 1158 1031 1181
spec 1151 0 1182
mp 329 1183 421
+ 621 319
= 1185 319
+ 628 331
= 1187 331
+ 687 429
= 1189 1072
imp 1188 1190
imp 485 1191
+ 639 348
= 1193 8
+ 695 438
= 1195 441
imp 1194 1196
imp 485 1197
all 1198
+ 651 365
= 1200 8
+ 704 449
= 1202 213
imp 1201 1203
imp 498 1204
all 1205
all 1206
+ 1167 96
= 1208 8
+ 55 1167
+ 1210 386
= 1211 213
imp 1209 1212
imp 498 1213
all 1214
all 1215
all 1216
spec 521 621 534
spec 1217 319 1218
spec 1207 54 1219
spec 1199 319 1220
spec 1192 8 1221
mp 485 1222 540
+ 727 486
= 1224 486
imp 329 1225
imp 426 1226
= 328 8
= 1224 441
imp 1228 1229
imp 426 1230
all 1231
= 1224 213
imp 1228 1233
imp 446 1234
all 1235
all 1236
+ 727 460
= 1238 213
imp 505 1239
imp 446 1240
all 1241
all 1242
all 1243
spec 475 1 476
spec 1244 1 1245
spec 1237 54 1246
spec 1232 1 1247
spec 1227 20 1248
mp 426 1249 482
mp 329 1250 421
mp 1186 1223 1251
mp 1145 1184 1252
= 20 817
+ 817 0
= 249 1255
imp 769 1256
imp 1254 1257
= 111 0
= 268 11
imp 1259 1260
imp 182 1261
all 1262
= 117 11
imp 183 1264
imp 554 1265
all 1266
all 1267
spec 190 8 232
spec 1268 20 1269
spec 1263 623 1270
spec 1258 321 1271
mp 760 1272 862
mp 546 1273 614
subst 1129 1143 1032 1253 1274
mp 1128 1142 1275
subst 1030 1033 315 1127 1276
spec 193 256 232
subst 1027 1028 315 1277 1278
mp 1002 1026 1279
= 1 872
= 1 785
imp 1005 1282
spec 199 1 788
spec 1283 872 1284
= 1 621
= 1 196
imp 1005 1287
spec 797 1 798
spec 1288 621 1289
= 1 1
= 1 794
imp 1005 1292
spec 807 1 808
spec 1293 1 1294
refl 1
law 1296
mp 1291 1295 1297
mp 1286 1290 1298
mp 1281 1285 1299
mp 1001 1280 1300
subst 310 874 315 1000 1301
subst 310 315 301 871 1302
mp 307 308 1303
intro 1304
mp 267 305 1305
= 276 119
imp 1307 83
all 1308
imp 1309 83
imp 240 1310
imp 116 1311
+ 203 0
= 1313 111
imp 1314 83
all 1315
imp 1316 83
+ 561 0
+ 111 8
= 1318 1319
imp 1320 83
all 1321
imp 1322 83
imp 92 1323
imp 1317 1324
all 1325
+ 202 0
= 1327 96
imp 1328 83
all 1329
imp 1330 83
+ 202 20
+ 1332 0
= 1333 119
imp 1334 83
all 1335
imp 1336 83
imp 92 1337
imp 1331 1338
all 1339
all 1340
spec 128 20 232
spec 1341 8 1342
spec 1326 9 1343
spec 1312 20 1344
mp 101 1345 232
mp 227 1346 232
mp 263 1306 1347
mp 255 257 1348
intro 1349
mp 234 248 1350
mp 101 232 1351
mp 230 233 1352
intro 1353
imp 231 83
imp 229 1355
mp 231 232 232
intro 1357
intro 1358
mp 1356 232 1359
intro 1360
dne 1361
mp 231 1354 1362
intro 1363
mp 229 232 232
intro 1365
intro 1366
mp 1356 232 1367
intro 1368
dne 1369
mp 229 1364 1370
intro 1371
intro 1372
gen 1373
gen 1374
gen 1375
intro 1376
v n7
* 1378 8
+ 1379 203
* 202 8
+ 1381 111
+ 1380 1382
= 1383 0
* 204 0
+ 1385 206
+ 1378 202
* 1387 8
+ 203 111
+ 1388 1389
= 1390 0
+ 70 206
* 96 8
+ 1393 1389
+ 1393 0
= 1394 1395
refl 1392
law 1397
subst 1396 206 8 232 1398
+ 64 1389
= 1390 1400
refl 1386
law 1402
subst 1401 204 20 232 1403
subst 1391 1392 213 1399 1404
* 0 203
* 0 202
+ 1407 268
+ 1406 1408
= 0 1390
+ 1406 1407
+ 1411 268
* 8 202
* 8 1378
+ 1413 1414
+ 1415 0
+ 1414 0
+ 1413 1417
= 1416 1418
* 20 1378
+ 1420 8
+ 1421 0
+ 1420 11
= 1422 1423
all 1424
spec 26 1406 232
spec 1425 1407 1426
spec 1419 268 1427
+ 1411 206
+ 1415 1389
= 1430 1416
+ 0 203
= 1313 1432
spec 18 111 232
spec 1433 96 1434
refl 1429
law 1436
subst 1431 206 268 1435 1437
+ 0 1389
= 1390 1439
= 1388 0
+ 203 202
* 1442 0
+ 202 1378
* 1444 8
= 1445 0
+ 210 208
+ 1381 1379
= 1448 0
+ 1406 208
+ 1413 1379
+ 1413 0
= 1451 1452
* 1378 0
* 0 1378
= 1454 1455
spec 66 202 232
spec 1456 0 1457
refl 1450
law 1459
subst 1453 208 1407 1458 1460
+ 0 1379
= 1448 1462
= 208 1407
spec 66 203 232
spec 1464 0 1465
refl 1447
law 1467
subst 1463 210 1406 1466 1468
subst 1449 1450 1411 1461 1469
* 1444 0
+ 208 1454
= 1471 1472
+ 1378 8
* 1474 0
+ 1454 59
= 1475 1476
all 1477
spec 80 203 232
spec 1478 202 1479
spec 1473 0 1480
subst 1446 1447 1411 1470 1481
= 1388 64
+ 1378 0
+ 0 1378
= 1484 1485
spec 18 202 232
spec 1486 203 1487
refl 1385
law 1489
subst 1483 204 1442 1488 1490
subst 1441 1443 1411 1482 1491
subst 1440 1385 1411 1492 1403
subst 1391 1429 1412 1438 1493
subst 1391 1412 1409 1428 1494
subst 1410 1386 1409 1495 1403
+ 1407 111
+ 1406 96
+ 1497 1498
+ 1414 203
+ 1413 111
+ 1500 1501
= 1502 0
+ 1406 268
+ 1407 1504
+ 1414 1452
= 1506 1418
v n8
* 20 1508
+ 1509 11
+ 1509 0
+ 8 1511
= 1510 1512
all 1513
spec 37 1407 232
spec 1514 1406 1515
spec 1507 268 1516
+ 111 1498
+ 1407 1518
+ 203 1501
+ 1414 1520
= 1521 1417
= 1520 0
+ 1406 206
+ 1413 1389
= 1525 1452
refl 1524
law 1527
subst 1526 206 268 1435 1528
+ 203 1452
+ 1413 1313
= 1530 1531
+ 202 11
+ 8 1327
= 1533 1534
all 1535
spec 37 111 232
spec 1536 1406 1537
spec 1532 96 1538
subst 1523 1524 1504 1529 1539
refl 1519
law 1541
subst 1522 1518 1504 1540 1542
+ 1500 0
+ 1414 1313
= 1544 1545
+ 1509 8
+ 1547 0
= 1548 1510
all 1549
spec 26 1407 232
spec 1550 111 1551
spec 1546 1498 1552
subst 1503 1519 1505 1543 1553
subst 1503 1505 1409 1517 1554
+ 1497 211
+ 1500 1382
= 1557 1544
+ 0 111
= 1382 1559
refl 211
law 1561
subst 1560 210 1406 1466 1562
refl 1556
law 1564
subst 1558 211 1498 1563 1565
+ 0 1382
= 1383 1567
= 1380 1432
refl 209
law 1570
subst 1569 208 1407 1458 1571
refl 212
law 1573
subst 1568 209 1497 1572 1574
subst 1384 1556 1499 1566 1575
subst 1384 1499 1409 1555 1576
subst 1384 1409 1386 1496 1577
subst 1384 1386 213 1405 1578
intro 1579
intro 1580
gen 1581
gen 1582
gen 1583
gen 1584
gen 1585
gen 1586
gen 1587
mp 223 1377 1588
intro 1589
+ 333 8
= 0 1591
= 1591 0
spec 6 0 232
= 1591 16
refl 196
law 1596
subst 1595 195 1 836 1597
subst 1593 5 0 1594 1598
subst 1592 196 0 1599 1597
subst 183 0 196 1600 232
intro 1601
gen 1602
gen 1603
gen 1604
mp 201 1590 1605
intro 1606
= 9 0
+ 0 54
spec 18 0 232
spec 17 54 1610
+ 8 54
= 0 1612
= 1612 0
s 2
s 826
= 1616 147
add0 0
law 1618
refl 1615
law 1620
subst 1617 2 0 1619 1621
addS 0 1
law 1623
subst 1614 1615 147 1622 1624
refl 1609
law 1626
subst 1613 1609 147 1625 1627
subst 1608 1609 192 1611 1628
gen 1629
mp 194 1607 1630
intro 1631
= 206 0
= 249 28
refl 256
law 1635
subst 1634 20 0 232 1636
+ 0 96
= 206 1638
refl 184
law 1640
subst 1639 96 8 232 1641
subst 1633 256 11 1637 1642
intro 1643
intro 1644
gen 1645
gen 1646
gen 1647
gen 1648
mp 191 1632 1649
intro 1650
imp 158 83
spec 176 0 232
spec 175 8 1653
mp 1652 1654 232
mp 166 232 1655
intro 1656
dne 1657
intro 1658
gen 1659
gen 1660
mp 181 1651 1661
intro 1662
imp 228 83
spec 169 0 232
spec 168 8 1665
imp 105 83
imp 1667 245
spec 160 8 232
spec 1668 0 1669
mp 154 1670 232
mp 158 1666 1671
imp 183 105
spec 94 8 232
spec 1673 0 1674
refl 0
law 1676
subst 228 0 8 232 1677
mp 88 1675 1678
mp 92 232 1679
intro 1680
mp 1664 1672 1681
intro 1682
gen 1683
gen 1684
mp 177 1663 1685
intro 1686
= 236 20
imp 1688 83
all 1689
imp 1690 83
spec 152 0 232
mp 146 1692 232
s 111
+ 1694 0
= 1695 96
imp 1696 83
all 1697
imp 1698 83
spec 1697 0 232
+ 1694 8
= 1701 0
= 0 96
= 0 117
refl 119
law 1705
subst 1704 119 20 232 1706
refl 20
law 1708
subst 1703 20 119 1707 1709
= 1701 112
= 0 20
refl 8
law 1713
subst 1712 8 147 232 1714
+ 54 1638
+ 96 147
+ 111 9
= 0 1718
= 1718 0
+ 96 192
+ 111 616
= 1722 0
+ 54 97
+ 54 1319
= 1725 192
= 112 1559
spec 18 96 232
spec 1727 0 1728
refl 1724
law 1730
subst 1726 97 1638 1729 1731
+ 111 192
+ 54 112
= 1733 1734
+ 203 11
+ 8 1313
= 1736 1737
all 1738
spec 37 96 232
spec 1739 54 1740
spec 1735 0 1741
subst 1723 1724 1716 1732 1742
= 1718 112
refl 1717
law 1745
subst 1744 147 192 1629 1746
subst 1720 1721 1716 1743 1747
subst 1719 1717 1716 1748 1746
+ 742 0
+ 54 111
+ 1751 8
= 1752 0
+ 1751 0
= 1754 1734
+ 616 0
+ 54 11
= 1756 1757
all 1758
spec 26 54 232
spec 1759 96 1760
spec 1755 0 1761
subst 1753 1724 1716 1732 1762
= 1701 16
= 1694 0
+ 96 54
spec 1727 54 1728
+ 111 54
= 0 1768
= 1768 0
+ 96 1
s 1771
+ 111 1
s 1773
= 1774 147
add0 96
law 1776
refl 1772
law 1778
subst 1775 1771 96 1777 1779
addS 96 1
law 1781
subst 1770 1772 235 1780 1782
refl 1766
law 1784
subst 1769 1766 235 1783 1785
subst 1765 1766 742 1767 1786
refl 236
law 1788
subst 1764 235 742 1787 1789
subst 1702 1750 1716 1763 1790
subst 1702 1716 1717 1749 1791
subst 1711 147 8 1715 1792
subst 1702 119 20 1710 1793
mp 1688 1700 1794
intro 1795
mp 1699 232 1796
intro 1797
gen 1798
mp 150 1693 1799
intro 1800
dne 1801
mp 1691 232 1802
intro 1803
= 96 97
subst 228 0 1 232 1677
= 0 1771
refl 583
law 1808
subst 1807 583 20 585 1809
subst 1805 1 0 1806 1810
subst 769 28 8 232 1811
mp 40 232 1812
intro 1813
dne 1814
mp 1691 232 1815
intro 1816
mp 146 1804 1817
intro 1818
dne 1819
mp 1691 232 1820
intro 1821
gen 1822
mp 91 232 1823
intro 1824
dne 1825
intro 1826
intro 1827
gen 1828
gen 1829
mp 170 1687 1830
intro 1831
= 11 130
imp 1833 83
all 1834
imp 1835 83
imp 178 1836
all 1837
imp 160 1838
all 1839
imp 86 83
= 11 1
imp 1842 83
all 1843
imp 1844 83
imp 1841 1845
all 1846
ind 160
spec 86 0 232
mp 86 232 1849
intro 1850
dne 1851
intro 1852
gen 1853
mp 1847 1848 1854
= 28 235
imp 1856 83
all 1857
imp 1858 83
= 11 1694
imp 1860 83
all 1861
imp 1862 83
spec 137 0 232
spec 136 20 1864
= 112 8
imp 1866 83
all 1867
imp 1868 83
imp 1869 83
= 11 111
imp 1871 83
all 1872
imp 1873 83
imp 1870 1874
spec 1875 0 232
= 1695 8
imp 1877 83
all 1878
imp 1879 83
= 1695 9
imp 1881 83
all 1882
imp 1883 83
imp 1869 1884
spec 137 20 232
spec 1885 0 1886
mp 105 1887 232
subst 1880 147 8 1715 1888
mp 1691 232 1889
intro 1890
mp 1667 1876 1891
mp 245 1865 1892
subst 1863 147 8 1715 1893
mp 1859 232 1894
intro 1895
gen 1896
mp 150 1693 1897
intro 1898
dne 1899
mp 1836 232 1900
intro 1901
= 11 235
imp 1903 83
all 1904
imp 1905 83
spec 86 9 232
subst 1906 1 0 1806 1907
mp 1836 232 1908
intro 1909
mp 146 1902 1910
intro 1911
dne 1912
intro 1913
gen 1914
intro 1915
gen 1916
mp 1840 1855 1917
mp 161 1832 1918
intro 1919
= 147 1
imp 1921 83
= 9 147
imp 1923 83
all 1924
imp 1925 83
imp 1922 1926
imp 152 1927
all 1928
imp 1291 83
= 1 147
imp 1931 83
all 1932
imp 1933 83
imp 1930 1934
ind 152
mp 1291 232 1297
intro 1937
dne 1938
intro 1939
mp 1935 1936 1940
= 147 147
spec 1924 0 232
refl 147
law 1944
mp 1942 1943 1945
intro 1946
intro 1947
intro 1948
gen 1949
mp 1929 1941 1950
mp 153 1920 1951
intro 1952
nz 0
law 1954
+ 8 147
= 1956 826
+ 0 9
= 1958 2
= 9 1
imp 1959 1960
+ 0 130
= 1962 16
= 130 8
imp 1963 1964
all 1965
spec 49 147 232
spec 1966 1 1967
spec 1961 8 1968
= 301 0
+ 130 8
= 1971 0
= 0 583
refl 826
law 1974
subst 1973 826 8 828 1975
subst 1972 8 826 1976 232
+ 54 16
= 0 1971
+ 617 8
= 1980 0
+ 54 21
= 1982 192
= 28 45
spec 18 8 232
spec 1984 0 1985
refl 1757
law 1987
subst 1983 11 16 1986 1988
+ 617 0
+ 54 28
= 1990 1991
spec 1759 8 1760
spec 1992 0 1993
subst 1981 1757 1978 1989 1994
= 1971 16
spec 1984 54 1985
+ 20 54
= 0 1998
= 1998 0
s 583
= 2001 147
refl 1616
law 2003
subst 2002 826 8 828 2004
addS 8 1
law 2006
subst 2000 1616 9 2005 2007
refl 1612
law 2009
subst 1999 1612 9 2008 2010
subst 549 1612 616 1997 2011
refl 10
law 2013
subst 1996 9 616 2012 2014
subst 1972 1756 1978 1995 2015
subst 1979 10 1978 2016 2014
+ 8 192
+ 20 616
= 2019 0
+ 20 192
= 2021 1991
+ 96 11
+ 8 97
= 2023 2024
all 2025
spec 37 8 232
spec 2026 54 2027
spec 2022 0 2028
subst 2020 1757 1978 1989 2029
= 301 28
refl 1956
law 2032
subst 2031 147 192 1629 2033
subst 1970 2018 1978 2030 2034
subst 1970 1978 10 2017 2035
subst 1970 10 826 1977 2036
mp 1957 1969 2037
mp 1921 1955 2038
mp 83 232 2039
intro 2040
gen 2041
mp 141 232 2042
intro 2043
dne 2044
intro 2045
gen 2046
mp 144 1953 2047
intro 2048
= 236 130
imp 2050 83
all 2051
imp 2052 83
spec 2051 0 232
+ 235 8
= 2055 147
= 0 119
refl 28
law 2058
subst 2057 28 8 232 2059
subst 1712 8 28 2060 1714
= 2055 0
+ 54 45
s 28
s 119
= 0 2065
= 2065 0
+ 45 54
+ 8 96
+ 2069 54
= 2070 0
+ 0 617
= 2018 1757
spec 37 0 232
spec 36 54 2074
spec 2073 20 2075
+ 0 1998
+ 8 1766
= 2078 11
= 97 1638
spec 18 20 232
spec 2080 54 2081
refl 2077
law 2083
subst 2079 1998 617 2082 2084
+ 2069 0
= 2086 2024
spec 26 0 232
spec 25 20 2088
spec 2087 54 2089
subst 2071 2077 2072 2085 2090
subst 2071 2072 2063 2076 2091
s 45
= 0 2070
+ 45 1
s 2095
+ 2069 1
s 2097
= 2098 147
add0 45
law 2100
refl 2096
law 2102
subst 2099 2095 45 2101 2103
addS 45 1
law 2105
subst 2071 2096 2093 2104 2106
refl 2068
law 2108
subst 2094 2068 2093 2107 2109
= 2065 147
spec 2080 0 2081
refl 2064
law 2113
subst 2111 28 45 2112 2114
subst 2067 2093 2068 2110 2115
subst 2067 2068 2063 2092 2116
subst 2066 2064 2063 2117 2114
+ 742 8
= 2119 0
+ 54 119
= 2121 192
refl 1991
law 2123
subst 2122 28 45 2112 2124
= 1750 1724
spec 1759 20 1760
spec 2126 0 2127
subst 2120 1991 2063 2125 2128
= 2055 16
= 0 1766
= 1766 0
= 1772 147
refl 2001
law 2134
subst 2133 583 20 585 2135
addS 20 1
law 2137
subst 2132 2001 130 2136 2138
refl 1998
law 2140
subst 2131 1998 130 2139 2141
subst 555 1998 617 2082 2142
refl 131
law 2144
subst 2130 130 617 2143 2145
subst 2062 1990 2063 2129 2146
subst 2062 2063 2064 2118 2147
subst 2056 28 8 2061 2148
mp 132 2054 2149
intro 2150
mp 2053 232 2151
intro 2152
gen 2153
mp 91 232 2154
intro 2155
dne 2156
intro 2157
gen 2158
gen 2159
mp 138 2049 2160
intro 2161
+ 203 96
+ 2163 0
= 2164 117
imp 2165 83
all 2166
imp 2167 83
+ 202 111
+ 2169 0
= 2170 2163
imp 2171 83
all 2172
imp 2173 83
+ 2163 11
= 2175 117
spec 2172 11 232
+ 2169 21
= 2178 1638
+ 203 8
= 0 203
= 0 1332
refl 2180
law 2183
subst 2182 2180 111 232 2184
refl 111
law 2186
subst 2181 111 2180 2185 2187
= 2178 1333
= 0 1319
refl 97
law 2191
subst 2190 97 20 232 2192
subst 1703 20 97 2193 1709
= 2178 0
+ 96 203
+ 8 2196
+ 0 2197
+ 2180 97
+ 1332 1319
= 0 2200
= 2200 0
+ 8 203
+ 2203 1638
+ 20 202
+ 8 111
+ 2205 2206
= 2207 0
+ 0 2196
+ 8 2209
spec 2026 0 2027
spec 35 2196 2211
+ 203 1638
+ 8 2213
+ 202 2206
+ 20 2215
= 2216 28
= 2215 0
+ 0 2163
+ 8 2169
= 2220 11
+ 0 202
= 1327 2222
spec 18 203 232
spec 2223 96 2224
refl 2219
law 2226
subst 2221 2163 2196 2225 2227
+ 1378 11
+ 8 1484
= 2229 2230
all 2231
spec 37 203 232
spec 2232 0 2233
spec 1535 96 2234
subst 2218 2219 2209 2228 2235
refl 2214
law 2237
subst 2217 2213 2209 2236 2238
+ 2205 0
+ 20 1327
= 2240 2241
+ 119 0
= 2243 2023
all 2244
spec 26 8 232
spec 2245 203 2246
spec 2242 1638 2247
subst 2208 2214 2210 2239 2248
subst 2208 2210 2198 2212 2249
+ 2203 97
+ 2205 1319
= 2252 2240
refl 2251
law 2254
subst 2253 97 1638 1729 2255
+ 0 1319
= 2200 2257
spec 2223 8 2224
refl 2199
law 2260
subst 2258 2180 2203 2259 2261
subst 2202 2251 2204 2256 2262
subst 2202 2204 2198 2250 2263
subst 2201 2199 2198 2264 2261
+ 2196 16
+ 111 202
+ 2267 256
= 2268 0
+ 0 2203
+ 96 2270
+ 8 2205
+ 111 2272
= 2273 0
+ 96 2203
+ 0 2275
+ 111 2205
+ 8 2277
= 2278 11
+ 111 28
+ 20 112
= 2280 2281
spec 1739 8 1740
spec 2282 203 2283
refl 2276
law 2285
subst 2279 2275 2197 2284 2286
+ 111 11
+ 8 112
= 2288 2289
spec 1739 0 1740
spec 2290 2203 2291
subst 2274 2276 2198 2287 2292
+ 203 16
+ 96 2294
+ 202 256
+ 111 2296
= 2297 112
= 2296 0
+ 0 2180
+ 8 1332
= 2301 11
refl 2300
law 2303
subst 2302 2180 2203 2259 2304
spec 1535 8 2234
subst 2299 2300 2270 2305 2306
refl 2295
law 2308
subst 2298 2294 2270 2307 2309
+ 2267 0
+ 111 1327
= 2311 2312
+ 2180 0
= 2314 1736
all 2315
spec 26 96 232
spec 2316 203 2317
spec 2313 16 2318
subst 2269 2295 2271 2310 2319
subst 2269 2271 2198 2293 2320
+ 2196 11
+ 2267 21
= 2323 2311
refl 2322
law 2325
subst 2324 11 16 1986 2326
+ 0 21
= 2178 2328
refl 2175
law 2330
subst 2329 2163 2196 2225 2331
subst 2195 2322 2266 2327 2332
subst 2195 2266 2198 2321 2333
subst 2195 2198 2199 2265 2334
subst 2189 97 20 2194 2335
subst 2179 2180 111 2188 2336
mp 2176 2177 2337
intro 2338
mp 2174 232 2339
intro 2340
gen 2341
mp 100 232 2342
intro 2343
dne 2344
mp 2168 232 2345
intro 2346
gen 2347
mp 115 232 2348
intro 2349
dne 2350
intro 2351
intro 2352
gen 2353
gen 2354
gen 2355
gen 2356
mp 129 2162 2357
intro 2358
= 112 20
imp 2360 83
all 2361
imp 2362 83
= 1313 96
imp 2364 83
all 2365
imp 2366 83
= 2288 20
spec 2365 11 232
+ 203 21
= 2370 0
= 2370 16
= 0 111
= 0 561
refl 1319
law 2375
subst 2374 1319 96 232 2376
refl 96
law 2378
subst 2373 96 1319 2377 2379
+ 0 2206
+ 1319 0
+ 561 8
= 0 2383
= 2383 0
+ 2206 0
+ 20 203
+ 2387 8
= 2388 0
+ 8 1559
spec 35 111 2211
+ 20 2180
= 2392 28
spec 1433 0 1434
refl 2289
law 2395
subst 2393 112 1559 2394 2396
+ 2387 0
+ 20 1313
= 2398 2399
spec 2245 111 2246
spec 2400 0 2401
subst 2389 2289 2390 2397 2402
subst 2389 2390 2381 2391 2403
= 2383 16
spec 1433 8 1434
refl 2382
law 2407
subst 2405 1319 2206 2406 2408
subst 2385 2386 2381 2404 2409
subst 2384 2382 2381 2410 2408
+ 111 16
+ 203 256
= 2413 0
+ 8 561
= 2415 11
refl 2257
law 2417
subst 2416 1319 2206 2406 2418
spec 1536 0 1537
spec 1738 8 2420
subst 2414 2257 2381 2419 2421
= 2370 1313
refl 2288
law 2424
subst 2423 11 16 1986 2425
subst 2371 2412 2381 2422 2426
subst 2371 2381 2382 2411 2427
subst 2372 1319 96 2380 2428
subst 2371 97 20 2194 2429
mp 2368 2369 2430
intro 2431
mp 2367 232 2432
intro 2433
gen 2434
mp 100 232 2435
intro 2436
dne 2437
mp 2363 232 2438
intro 2439
gen 2440
mp 100 232 2441
intro 2442
dne 2443
intro 2444
intro 2445
gen 2446
gen 2447
gen 2448
mp 110 2359 2449
intro 2450
= 826 0
spec 90 1 232
= 583 0
subst 2454 8 0 232 828
mp 2452 2453 2455
intro 2456
intro 2457
gen 2458
gen 2459
mp 95 2451 2460
intro 2461
spec 84 0 232
mp 6 2463 1594
intro 2464
gen 2465
mp 87 2462 2466
intro 2467
* 184 8
= 2469 0
* 0 21
* 8 184
= 2472 0
* 0 20
+ 2474 64
* 8 96
* 8 20
+ 2476 2477
= 2478 0
+ 70 64
+ 1393 2477
= 2481 1395
spec 66 0 232
spec 65 8 2483
refl 2480
law 2485
subst 2482 64 59 2484 2486
+ 0 2477
= 2478 2488
spec 65 20 2483
refl 2475
law 2491
subst 2489 2474 70 2490 2492
subst 2479 2480 77 2487 2493
* 8 97
+ 2476 59
= 2495 2496
spec 74 0 232
spec 73 20 2498
spec 2497 8 2499
subst 2473 2475 77 2494 2500
* 184 0
* 0 184
= 2502 2503
spec 66 21 232
spec 2504 0 2505
subst 2470 2471 77 2501 2506
gen 2507
gen 2508
gen 2509
mp 81 2468 2510
intro 2511
* 20 1956
* 20 147
+ 69 2514
= 2513 2515
imp 72 2516
all 2517
* 8 2
* 8 1
+ 59 2520
= 2519 2521
ind 72
* 20 826
= 2524 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2528 2529
* 20 1
= 0 2531
mul0 8
law 2533
refl 2520
law 2535
subst 2532 2520 1 2534 2536
refl 2527
law 2538
subst 2530 1 2520 2537 2539
= 0 2528
add0 59
law 2542
subst 2541 2527 59 2543 2539
subst 2526 2527 2521 2540 2544
= 2524 70
refl 2519
law 2547
subst 2546 2 0 1619 2548
subst 2525 59 2521 2545 2549
mp 2522 2523 2550
* 96 301
= 2552 0
* 20 12
s 21
* 96 2555
= 2556 0
+ 68 20
* 96 21
+ 2559 96
= 2560 0
+ 71 20
* 96 20
+ 2563 1393
+ 2564 96
= 2565 0
+ 70 20
+ 69 2567
+ 1393 96
+ 2563 2569
+ 2563 0
= 2570 2571
* 96 9
= 0 2573
mulS 20 0
law 2575
refl 2514
law 2577
subst 2574 2514 2567 2576 2578
refl 2568
law 2580
subst 2572 2567 2514 2579 2581
+ 2564 0
+ 2563 1395
= 2583 2584
* 111 96
+ 2586 8
+ 2587 0
+ 2586 11
= 2588 2589
all 2590
spec 26 69 232
spec 2591 70 2592
spec 2585 20 2593
subst 2566 2568 2515 2582 2594
= 2560 1638
refl 2558
law 2597
subst 2596 68 71 232 2598
subst 2561 2562 2515 2595 2599
mulS 20 11
law 2601
subst 2557 2558 2515 2600 2602
* 96 0
= 2552 2604
addS 8 0
law 2606
refl 2513
law 2608
subst 2605 1956 12 2607 2609
subst 2553 2554 2515 2603 2610
intro 2611
gen 2612
mp 2518 2551 2613
gen 2614
gen 2615
mp 75 2512 2616
intro 2617
* 8 147
* 147 8
= 2619 2620
imp 65 2621
all 2622
* 0 1
= 2624 51
ind 65
= 2520 0
= 0 318
refl 51
law 2629
subst 2628 51 1 608 2630
mul0 0
law 2632
subst 2627 1 51 2631 2633
mp 2625 2626 2634
* 20 9
= 2636 0
+ 59 8
+ 69 20
= 2639 0
+ 64 8
* 9 20
= 0 2642
spec 62 0 232
spec 61 8 2644
refl 2620
law 2646
subst 2643 2620 2641 2645 2647
= 2639 45
refl 2638
law 2650
subst 2649 59 64 232 2651
subst 2640 2641 2620 2648 2652
mulS 8 0
law 2654
subst 2637 2638 2620 2653 2655
intro 2656
gen 2657
mp 2623 2635 2658
gen 2659
mp 67 2618 2660
intro 2661
* 9 147
+ 2619 147
= 2663 2664
imp 61 2665
all 2666
* 147 1
+ 2624 1
= 2668 2669
ind 61
* 9 1
= 2672 0
+ 2520 1
= 0 2674
add0 2624
law 2676
refl 2669
law 2678
subst 2675 2669 2624 2677 2679
= 0 2520
refl 2624
law 2682
subst 2681 2624 1 2633 2683
subst 1005 2624 2669 2680 2684
mul0 147
law 2686
subst 2673 1 2669 2685 2687
mp 2670 2671 2688
* 130 9
= 2690 0
+ 58 9
* 130 8
+ 2693 130
= 2694 0
+ 60 9
+ 69 8
+ 2697 130
= 2698 0
+ 60 8
s 2700
+ 2697 20
s 2702
= 2703 0
+ 2638 0
s 2705
+ 2639 8
s 2707
= 2708 0
+ 2638 147
+ 2639 9
= 2711 1958
= 0 2636
refl 2619
law 2714
subst 2713 2619 2638 2655 2715
refl 2710
law 2717
subst 2712 2638 2619 2716 2718
= 0 2711
addS 2638 0
law 2721
subst 2720 2710 2706 2722 2718
subst 2709 2710 2664 2719 2723
= 2703 147
+ 2697 0
+ 2529 8
= 2726 2727
+ 2563 8
+ 2729 0
+ 2571 8
= 2730 2731
all 2732
spec 32 59 232
spec 2733 0 2734
spec 2728 8 2735
refl 2701
law 2737
subst 2725 2700 2705 2736 2738
subst 2704 2706 2664 2724 2739
addS 60 8
law 2741
subst 2699 2701 2664 2740 2742
= 2694 1962
refl 2692
law 2745
subst 2744 58 60 232 2746
subst 2695 2696 2664 2743 2747
mulS 9 0
law 2749
subst 2691 2692 2664 2748 2750
intro 2751
gen 2752
mp 2667 2689 2753
gen 2754
mp 63 2662 2755
intro 2756
* 54 147
= 2758 147
imp 56 2759
all 2760
* 54 1
= 2762 1
ind 56
mul0 54
law 2765
mp 2763 2764 2766
* 54 9
= 2768 0
+ 311 54
= 2770 0
s 486
+ 311 1
s 2773
= 2774 0
s 55
s 311
= 2777 147
refl 2776
law 2779
subst 2778 55 0 232 2780
= 2774 147
add0 55
law 2783
refl 2772
law 2785
subst 2782 486 55 2784 2786
subst 2775 2776 147 2781 2787
addS 55 1
law 2789
subst 2771 2772 147 2788 2790
mulS 54 0
law 2792
subst 2769 489 147 2791 2793
intro 2794
gen 2795
mp 2761 2767 2796
mp 57 2757 2797
intro 2798
* 1 147
= 2800 1
imp 52 2801
all 2802
* 1 1
= 2804 1
ind 52
mul0 1
law 2807
mp 2805 2806 2808
* 1 9
= 2810 0
+ 318 1
= 2812 0
add0 51
law 2814
subst 2813 51 1 232 2815
mulS 1 0
law 2817
subst 2811 727 1 2816 2818
intro 2819
gen 2820
mp 2803 2809 2821
mp 53 2799 2822
intro 2823
= 97 28
= 96 20
imp 2825 2826
= 112 11
imp 2828 554
all 2829
spec 43 20 232
spec 2830 8 2831
spec 2827 0 2832
= 119 0
= 2069 0
spec 17 8 1610
subst 2835 16 11 2836 232
subst 2834 45 11 2837 2112
mp 39 2833 2838
intro 2839
gen 2840
gen 2841
gen 2842
mp 50 2824 2843
intro 2844
+ 20 147
= 2846 1956
imp 2847 40
imp 41 2848
all 2849
= 826 2
imp 2851 88
ind 41
subst 2454 2 0 1619 232
subst 183 826 0 2854 1976
intro 2855
mp 2852 2853 2856
= 2064 12
inj 28 11
law 2859
+ 96 9
= 2861 0
subst 2862 1956 12 2607 232
= 0 2861
addS 20 0
law 2865
refl 2846
law 2867
subst 2864 2846 2064 2866 2868
subst 2067 2846 12 2863 2869
mp 2858 2860 2870
mp 39 232 2871
intro 2872
intro 2873
gen 2874
mp 2850 2857 2875
gen 2876
gen 2877
mp 44 2845 2878
intro 2879
+ 96 21
= 2881 0
+ 184 8
= 2883 0
+ 256 0
+ 249 0
+ 20 97
= 2886 2887
spec 2245 20 2246
spec 2888 0 2889
= 2883 16
spec 2080 8 2081
refl 22
law 2893
subst 2891 21 256 2892 2894
subst 2884 2885 34 2890 2895
= 0 2883
+ 184 0
+ 96 28
= 2898 2899
= 2382 2288
all 2901
spec 26 20 232
spec 2902 8 2903
spec 2900 0 2904
subst 2897 22 23 2905 2894
subst 2882 22 34 2896 2906
gen 2907
gen 2908
gen 2909
mp 38 2880 2910
intro 2911
+ 20 16
+ 119 20
= 0 2914
spec 2902 0 2903
spec 2244 8 2916
refl 29
law 2918
subst 2915 29 2913 2917 2919
= 2881 97
refl 23
law 2922
subst 2921 11 16 1986 2923
subst 2882 2913 29 2920 2924
subst 2884 23 29 2925 2905
gen 2926
gen 2927
gen 2928
mp 33 2912 2929
intro 2930
+ 21 147
+ 20 1956
= 2932 2933
imp 24 2934
all 2935
+ 11 1
+ 8 2
= 2937 2938
ind 24
+ 21 1
= 2941 0
= 21 28
= 0 826
refl 2
law 2945
subst 2944 2 0 1619 2946
refl 11
law 2948
subst 2943 0 2 2947 2949
add0 11
law 2951
subst 2942 11 2938 2950 2952
mp 2939 2940 2953
+ 184 9
= 2955 0
s 22
s 2883
= 2958 0
s 23
s 2881
= 2961 0
+ 20 12
+ 96 2555
= 2964 97
= 0 301
subst 2966 1956 12 2607 2033
refl 2963
law 2968
subst 2965 12 1956 2967 2969
= 0 2964
addS 20 11
law 2972
subst 2971 2963 2960 2973 2969
subst 2962 2963 2933 2970 2974
= 2958 147
refl 2957
law 2977
subst 2976 22 23 232 2978
subst 2959 2960 2933 2975 2979
addS 21 0
law 2981
subst 2956 2957 2933 2980 2982
intro 2983
gen 2984
mp 2936 2954 2985
gen 2986
gen 2987
mp 27 2931 2988
intro 2989
+ 147 8
= 1956 2991
imp 17 2992
all 2993
= 2 5
ind 17
= 0 820
refl 5
law 2998
subst 2997 5 0 1594 2999
subst 2452 0 5 3000 1619
mp 2995 2996 3001
= 2555 0
s 16
+ 9 20
= 0 3005
spec 14 0 232
spec 13 8 3007
refl 2991
law 3009
subst 3006 2991 3004 3008 3010
= 2555 147
refl 12
law 3013
subst 3012 11 16 232 3014
subst 3003 3004 2991 3011 3015
subst 1970 12 2991 3016 2607
intro 3017
gen 3018
mp 2994 3002 3019
gen 3020
mp 19 2990 3021
intro 3022
+ 9 147
s 1956
= 3024 3025
imp 13 3026
all 3027
+ 147 1
= 3029 1615
ind 13
+ 9 1
= 3032 0
subst 1923 0 2 2947 1945
add0 147
law 3035
subst 3033 147 1615 3034 3036
mp 3030 3031 3037
+ 130 9
= 3039 0
s 10
s 1971
= 3042 0
s 12
s 2555
= 3045 147
refl 3044
law 3047
subst 3046 12 1956 2967 3048
= 3042 147
refl 3041
law 3051
subst 3050 10 12 232 3052
subst 3043 3044 3025 3049 3053
addS 9 0
law 3055
subst 3040 3041 3025 3054 3056
intro 3057
gen 3058
mp 3028 3038 3059
gen 3060
mp 15 3023 3061
intro 3062
+ 1 147
= 3064 147
imp 6 3065
all 3066
ind 6
mp 329 3068 834
+ 1 9
= 3070 0
s 5
s 820
= 3073 147
refl 3072
law 3075
subst 3074 5 0 232 3076
addS 1 0
law 3078
subst 3071 3072 147 3077 3079
intro 3080
gen 3081
mp 3067 3069 3082
mp 7 3063 3083
intro 3084
gen 1619
mp 4 3085 3086"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1))))))) :=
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
