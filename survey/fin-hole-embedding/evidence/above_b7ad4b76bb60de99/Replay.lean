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
s 96
+ 240 0
= 241 130
imp 242 83
all 243
imp 244 83
imp 245 83
s 111
+ 247 0
= 248 8
imp 249 83
all 250
imp 251 83
imp 252 83
= 11 111
imp 254 83
all 255
imp 256 83
imp 253 257
spec 180 20 234
spec 258 9 259
+ 184 8
s 261
+ 262 0
= 263 261
imp 264 83
all 265
imp 266 83
spec 143 22 234
+ 9 96
+ 269 130
+ 270 0
= 271 261
imp 272 83
all 273
imp 274 83
= 263 270
imp 276 83
all 277
imp 278 83
+ 206 20
s 280
+ 281 0
+ 130 111
+ 283 240
= 282 284
imp 285 83
all 286
imp 287 83
+ 284 0
= 289 8
imp 290 83
all 291
imp 292 83
= 282 8
imp 294 83
all 295
imp 296 83
imp 293 297
imp 288 298
+ 203 111
+ 300 96
s 301
+ 302 0
= 303 20
imp 304 83
all 305
imp 306 83
= 303 8
imp 308 83
all 309
imp 310 83
imp 92 311
imp 307 312
all 313
+ 147 20
+ 315 9
s 22
spec 109 317 234
spec 314 316 318
spec 299 22 319
+ 317 54
= 321 316
spec 277 54 234
+ 262 54
= 324 0
* 54 8
* 54 20
s 54
+ 327 328
+ 326 329
+ 55 330
= 0 270
= 270 0
* 1 8
+ 327 54
+ 334 335
+ 55 336
+ 195 54
+ 326 338
+ 51 339
+ 337 340
+ 336 339
= 342 330
+ 54 1
= 344 54
* 54 96
+ 346 54
+ 195 347
* 1 96
+ 349 54
+ 327 350
+ 348 351
+ 346 328
+ 327 353
= 352 354
+ 55 348
+ 51 351
+ 356 357
+ 55 354
= 358 359
imp 355 360
imp 345 361
* 54 111
+ 363 54
+ 349 364
* 1 111
+ 366 54
+ 346 367
+ 365 368
= 369 8
+ 55 365
+ 51 368
+ 371 372
+ 55 8
= 373 374
imp 370 375
imp 345 376
all 377
= 344 20
* 54 203
+ 380 54
+ 366 381
* 1 203
+ 383 54
+ 363 384
+ 382 385
= 386 8
+ 55 382
+ 51 385
+ 388 389
= 390 213
imp 387 391
imp 379 392
all 393
all 394
* 54 202
+ 396 54
+ 383 397
+ 398 96
= 399 8
+ 55 398
+ 51 96
+ 401 402
= 403 213
imp 400 404
imp 379 405
all 406
all 407
all 408
+ 55 111
+ 410 402
= 411 213
imp 207 412
imp 379 413
all 414
all 415
all 416
all 417
+ 54 203
= 419 20
+ 410 211
= 421 213
imp 207 422
imp 420 423
all 424
all 425
all 426
all 427
all 428
spec 222 54 234
spec 429 1 430
spec 418 336 431
spec 409 339 432
spec 395 54 433
spec 378 330 434
spec 362 0 435
spec 3 54 234
mp 345 436 437
+ 335 338
= 439 329
+ 1 54
= 441 54
+ 347 350
= 443 353
+ 51 347
+ 55 350
+ 445 446
+ 55 353
= 447 448
imp 444 449
imp 442 450
+ 364 367
= 452 8
+ 51 364
+ 55 367
+ 454 455
= 456 374
imp 453 457
imp 442 458
all 459
= 441 20
+ 381 384
= 462 8
+ 51 381
+ 55 384
+ 464 465
= 466 213
imp 463 467
imp 461 468
all 469
all 470
+ 397 96
= 472 8
+ 51 397
+ 55 96
+ 474 475
= 476 213
imp 473 477
imp 461 478
all 479
all 480
all 481
+ 51 111
+ 483 475
= 484 213
imp 207 485
imp 461 486
all 487
all 488
all 489
all 490
+ 1 203
= 492 20
+ 483 211
= 494 213
imp 207 495
imp 493 496
all 497
all 498
all 499
all 500
all 501
spec 222 1 234
spec 502 54 503
spec 491 335 504
spec 482 338 505
spec 471 54 506
spec 460 329 507
spec 451 8 508
spec 6 54 234
mp 442 509 510
+ 54 54
= 512 328
+ 55 54
+ 51 54
+ 514 515
+ 55 328
= 516 517
imp 513 518
imp 345 519
= 512 8
= 516 374
imp 521 522
imp 345 523
all 524
= 516 213
imp 521 526
imp 379 527
all 528
all 529
+ 54 96
= 531 8
+ 514 402
= 533 213
imp 532 534
imp 379 535
all 536
all 537
all 538
spec 418 54 431
spec 539 54 540
spec 530 54 541
spec 525 328 542
spec 520 20 543
mp 345 544 437
= 512 0
s 344
= 547 147
refl 547
law 549
subst 548 344 54 437 550
addS 54 1
law 552
subst 546 547 328 551 553
mp 513 545 554
mp 440 511 555
mp 343 438 556
= 9 340
= 315 337
+ 326 348
= 269 560
= 130 0
+ 560 0
= 270 563
imp 562 564
imp 561 565
= 283 8
= 240 0
= 284 11
imp 568 569
imp 567 570
all 571
+ 240 203
= 573 8
+ 573 20
= 575 11
imp 183 576
imp 574 577
all 578
all 579
spec 190 315 234
spec 580 9 581
spec 572 337 582
spec 566 340 583
= 269 0
+ 334 338
+ 55 586
+ 327 1
+ 334 588
+ 51 589
+ 587 590
+ 586 589
= 592 336
+ 195 350
+ 346 1
+ 195 595
+ 594 596
= 597 348
+ 55 594
+ 51 596
+ 599 600
= 601 356
imp 598 602
imp 345 603
+ 349 367
+ 363 1
+ 349 606
+ 605 607
= 608 8
+ 55 605
+ 51 607
+ 610 611
= 612 374
imp 609 613
imp 345 614
all 615
+ 366 384
+ 380 1
+ 366 618
+ 617 619
= 620 8
+ 55 617
+ 51 619
+ 622 623
= 624 213
imp 621 625
imp 379 626
all 627
all 628
* 1 202
+ 630 54
+ 383 631
+ 632 96
= 633 8
+ 55 632
+ 635 402
= 636 213
imp 634 637
imp 379 638
all 639
all 640
all 641
spec 418 586 431
spec 642 589 643
spec 629 54 644
spec 616 336 645
spec 604 0 646
mp 345 647 437
+ 338 588
= 649 335
+ 1 1
= 651 1
+ 350 595
= 653 347
+ 51 350
+ 51 595
+ 655 656
= 657 445
imp 654 658
imp 652 659
+ 367 606
= 661 8
+ 51 367
+ 51 606
+ 663 664
+ 51 8
= 665 666
imp 662 667
imp 652 668
all 669
= 651 20
+ 384 618
= 672 8
+ 51 384
+ 51 618
+ 674 675
= 676 213
imp 673 677
imp 671 678
all 679
all 680
+ 631 96
= 682 8
+ 51 631
+ 684 402
= 685 213
imp 683 686
imp 671 687
all 688
all 689
all 690
+ 483 402
= 692 213
imp 207 693
imp 671 694
all 695
all 696
all 697
all 698
spec 502 1 503
spec 699 338 700
spec 691 588 701
spec 681 1 702
spec 670 335 703
spec 660 8 704
spec 3 1 234
mp 652 705 706
+ 55 1
+ 515 708
= 709 514
imp 345 710
imp 442 711
= 344 8
= 709 374
imp 713 714
imp 442 715
all 716
= 709 213
imp 713 718
imp 461 719
all 720
all 721
+ 515 475
= 723 213
imp 532 724
imp 461 725
all 726
all 727
all 728
spec 491 54 504
spec 729 1 730
spec 722 54 731
spec 717 54 732
spec 712 20 733
mp 442 734 510
mp 345 735 437
mp 650 707 736
mp 593 648 737
= 20 590
= 147 587
+ 326 594
= 9 741
= 96 0
+ 741 0
= 269 744
imp 743 745
imp 742 746
= 130 8
= 111 0
= 283 11
imp 749 750
imp 748 751
all 752
= 240 8
+ 240 20
= 755 11
imp 183 756
imp 754 757
all 758
all 759
spec 190 147 234
spec 760 20 761
spec 753 587 762
spec 747 590 763
= 9 0
+ 54 8
= 766 0
+ 51 586
+ 195 1
+ 334 769
+ 55 770
+ 768 771
+ 586 770
= 773 586
+ 349 1
+ 195 775
+ 594 776
= 777 594
+ 51 594
+ 55 776
+ 779 780
= 781 599
imp 778 782
imp 442 783
+ 366 1
+ 349 785
+ 605 786
= 787 8
+ 51 605
+ 55 786
+ 789 790
= 791 374
imp 788 792
imp 442 793
all 794
+ 383 1
+ 366 796
+ 617 797
= 798 8
+ 51 617
+ 55 797
+ 800 801
= 802 213
imp 799 803
imp 461 804
all 805
all 806
+ 51 632
+ 808 475
= 809 213
imp 634 810
imp 461 811
all 812
all 813
all 814
spec 491 586 504
spec 815 770 816
spec 807 54 817
spec 795 586 818
spec 784 0 819
mp 442 820 510
+ 338 769
= 822 338
+ 350 775
= 824 350
+ 51 775
+ 655 826
= 827 655
imp 825 828
imp 652 829
+ 367 785
= 831 8
+ 51 785
+ 663 833
= 834 666
imp 832 835
imp 652 836
all 837
+ 384 796
= 839 8
+ 51 796
+ 674 841
= 842 213
imp 840 843
imp 671 844
all 845
all 846
spec 691 769 701
spec 847 1 848
spec 838 338 849
spec 830 8 850
mp 652 851 706
+ 51 1
+ 515 853
= 854 515
imp 345 855
imp 652 856
= 854 666
imp 713 858
imp 652 859
all 860
= 854 213
imp 713 862
imp 671 863
all 864
all 865
+ 515 402
= 867 213
imp 532 868
imp 671 869
all 870
all 871
all 872
spec 699 54 700
spec 873 1 874
spec 866 1 875
spec 861 54 876
spec 857 20 877
mp 652 878 706
mp 345 879 437
mp 823 852 880
mp 774 821 881
= 0 771
= 54 768
+ 334 594
= 54 885
+ 885 0
= 766 887
imp 88 888
imp 886 889
= 54 8
+ 54 20
= 892 11
imp 183 893
imp 891 894
all 895
all 896
spec 190 54 234
spec 897 0 898
spec 896 768 899
spec 890 771 900
= 54 586
= 54 0
+ 334 0
= 54 904
imp 903 905
spec 200 0 234
spec 199 54 907
spec 906 586 908
= 54 338
= 54 196
imp 903 911
+ 349 0
= 8 913
imp 88 914
all 915
spec 200 8 234
spec 916 54 917
spec 912 338 918
= 54 54
= 54 913
imp 903 921
+ 366 0
= 8 923
imp 88 924
all 925
spec 200 20 234
spec 926 54 927
spec 922 54 928
refl 54
law 930
mp 920 929 931
mp 910 919 932
mp 902 909 933
mp 884 901 934
+ 326 776
= 0 936
= 936 0
add0 0
law 939
+ 0 770
+ 8 776
= 942 11
= 776 0
add0 1
law 945
+ 1 769
+ 1 775
= 948 5
= 775 0
= 775 2
spec 52 20 234
refl 769
law 953
subst 951 195 1 952 954
subst 950 651 1 946 955
refl 947
law 957
subst 949 769 1 956 958
+ 0 775
= 776 960
spec 52 8 234
refl 770
law 963
subst 961 334 1 962 964
subst 944 947 651 959 965
subst 944 651 1 946 966
refl 941
law 968
subst 943 770 1 967 969
+ 0 776
= 936 971
spec 56 0 234
refl 771
law 974
subst 972 55 0 973 975
subst 938 941 2 970 976
subst 938 2 0 940 977
subst 937 771 0 978 975
mp 883 935 979
subst 767 772 587 882 980
spec 193 0 234
subst 765 192 587 981 982
mp 740 764 983
+ 334 596
= 0 985
= 985 0
+ 1 20
spec 6 20 234
+ 1 589
+ 1 596
= 991 5
= 596 0
+ 1 588
+ 1 595
= 995 5
= 595 0
+ 20 1
add0 20
law 999
= 595 2
spec 56 20 234
refl 588
law 1003
subst 1001 327 20 1002 1004
subst 997 998 20 1000 1005
refl 994
law 1007
subst 996 588 20 1006 1008
+ 0 595
= 596 1010
refl 589
law 1012
subst 1011 334 1 962 1013
subst 993 994 988 1009 1014
subst 993 988 20 989 1015
refl 990
law 1017
subst 992 589 20 1016 1018
+ 0 596
= 985 1020
spec 52 0 234
refl 590
law 1023
subst 1021 51 1 1022 1024
subst 987 990 988 1019 1025
subst 987 988 20 989 1026
subst 986 590 20 1027 1024
mp 739 984 1028
subst 585 591 337 738 1029
mp 559 584 1030
= 892 0
+ 326 769
+ 51 1033
+ 768 1034
+ 586 1033
= 1036 339
+ 327 775
+ 594 1038
= 1039 351
+ 51 1038
+ 779 1041
= 1042 357
imp 1040 1043
imp 652 1044
+ 346 785
+ 605 1046
= 1047 8
+ 51 1046
+ 789 1049
= 1050 666
imp 1048 1051
imp 652 1052
all 1053
+ 363 796
+ 617 1055
= 1056 8
+ 51 1055
+ 800 1058
= 1059 213
imp 1057 1060
imp 671 1061
all 1062
all 1063
+ 808 402
= 1065 213
imp 634 1066
imp 671 1067
all 1068
all 1069
all 1070
spec 699 586 700
spec 1071 1033 1072
spec 1064 1 1073
spec 1054 339 1074
spec 1045 0 1075
mp 652 1076 706
+ 55 775
+ 655 1078
= 1079 446
imp 825 1080
imp 442 1081
+ 55 785
+ 663 1083
= 1084 374
imp 832 1085
imp 442 1086
all 1087
+ 55 796
+ 674 1089
= 1090 213
imp 840 1091
imp 461 1092
all 1093
all 1094
+ 684 475
= 1096 213
imp 683 1097
imp 461 1098
all 1099
all 1100
all 1101
spec 491 338 504
spec 1102 769 1103
spec 1095 54 1104
spec 1088 338 1105
spec 1082 8 1106
mp 442 1107 510
mp 823 1108 880
mp 1037 1077 1109
= 8 1034
= 892 887
imp 183 1112
imp 886 1113
= 531 11
imp 743 1115
imp 891 1116
all 1117
spec 897 8 898
spec 1118 768 1119
spec 1114 1034 1120
mp 884 1121 934
+ 334 1038
= 0 1123
= 1123 0
+ 1 8
spec 6 8 234
+ 1 1033
+ 1 1038
= 1129 5
= 1038 0
+ 8 1
add0 8
law 1133
+ 8 769
+ 20 775
= 1136 28
refl 1135
law 1138
subst 1137 769 1 956 1139
= 1038 960
spec 56 8 234
refl 1033
law 1143
subst 1141 326 8 1142 1144
subst 1131 1135 1132 1140 1145
subst 1131 1132 8 1134 1146
refl 1128
law 1148
subst 1130 1033 8 1147 1149
+ 0 1038
= 1123 1151
refl 1034
law 1153
subst 1152 51 1 1022 1154
subst 1125 1128 1126 1150 1155
subst 1125 1126 8 1127 1156
subst 1124 1034 8 1157 1154
mp 1111 1122 1158
subst 1032 1035 340 1110 1159
spec 193 8 234
subst 562 766 340 1160 1161
mp 558 1031 1162
subst 333 341 331 557 1163
refl 316
law 1165
subst 332 316 331 1164 1166
+ 326 335
+ 55 1168
+ 1169 768
+ 1168 586
= 1171 330
+ 327 347
+ 1173 594
= 1174 354
+ 55 1173
+ 1176 779
= 1177 359
imp 1175 1178
imp 345 1179
+ 346 364
+ 1181 605
= 1182 8
+ 55 1181
+ 1184 789
= 1185 374
imp 1183 1186
imp 345 1187
all 1188
+ 363 381
+ 1190 617
= 1191 8
+ 55 1190
+ 1193 800
= 1194 213
imp 1192 1195
imp 379 1196
all 1197
all 1198
+ 380 397
+ 1200 96
= 1201 8
+ 55 1200
+ 1203 402
= 1204 213
imp 1202 1205
imp 379 1206
all 1207
all 1208
all 1209
spec 418 1168 431
spec 1210 586 1211
spec 1199 54 1212
spec 1189 330 1213
spec 1180 0 1214
mp 345 1215 437
+ 55 347
+ 1217 655
= 1218 448
imp 444 1219
imp 345 1220
+ 55 364
+ 1222 663
= 1223 374
imp 453 1224
imp 345 1225
all 1226
+ 55 381
+ 1228 674
= 1229 213
imp 463 1230
imp 379 1231
all 1232
all 1233
+ 55 397
+ 1235 402
= 1236 213
imp 473 1237
imp 379 1238
all 1239
all 1240
all 1241
spec 418 335 431
spec 1242 338 1243
spec 1234 54 1244
spec 1227 329 1245
spec 1221 8 1246
mp 345 1247 437
mp 440 1248 555
mp 1172 1216 1249
= 317 1169
+ 326 1173
= 262 1252
+ 1252 0
= 324 1254
imp 903 1255
imp 1253 1256
= 281 8
+ 281 54
= 1259 11
imp 903 1260
imp 1258 1261
all 1262
= 302 8
+ 302 20
= 1265 11
imp 183 1266
imp 1264 1267
all 1268
all 1269
spec 190 317 234
spec 1270 54 1271
spec 1263 1169 1272
spec 1257 768 1273
= 262 0
+ 54 22
+ 54 261
= 1277 0
+ 326 588
+ 55 1279
+ 768 1280
+ 586 1279
= 1282 1168
+ 327 595
+ 594 1284
= 1285 1173
+ 55 1284
+ 779 1287
= 1288 1176
imp 1286 1289
imp 442 1290
+ 346 606
+ 605 1292
= 1293 8
+ 55 1292
+ 789 1295
= 1296 374
imp 1294 1297
imp 442 1298
all 1299
+ 363 618
+ 617 1301
= 1302 8
+ 55 1301
+ 800 1304
= 1305 213
imp 1303 1306
imp 461 1307
all 1308
all 1309
spec 815 1279 816
spec 1310 54 1311
spec 1300 1168 1312
spec 1291 0 1313
mp 442 1314 510
+ 55 595
+ 655 1316
= 1317 1217
imp 654 1318
imp 442 1319
+ 55 606
+ 663 1321
= 1322 374
imp 662 1323
imp 442 1324
all 1325
+ 55 618
+ 674 1327
= 1328 213
imp 673 1329
imp 461 1330
all 1331
all 1332
spec 1102 588 1103
spec 1333 54 1334
spec 1326 335 1335
spec 1320 8 1336
mp 442 1337 510
mp 650 1338 736
mp 1283 1315 1339
= 22 1280
= 261 0
= 1277 887
imp 1342 1343
imp 886 1344
= 280 0
+ 54 280
= 1347 11
imp 1346 1348
imp 891 1349
all 1350
spec 897 22 898
spec 1351 768 1352
spec 1345 1280 1353
mp 884 1354 934
+ 51 1279
+ 1356 771
+ 1279 770
= 1358 1279
+ 1284 776
= 1360 1284
+ 51 1284
+ 1362 780
= 1363 1287
imp 1361 1364
imp 442 1365
+ 1292 786
= 1367 8
+ 51 1292
+ 1369 790
= 1370 374
imp 1368 1371
imp 442 1372
all 1373
+ 1301 797
= 1375 8
+ 51 1301
+ 1377 801
= 1378 213
imp 1376 1379
imp 461 1380
all 1381
all 1382
+ 396 1
+ 380 1384
+ 1385 96
= 1386 8
+ 51 1385
+ 1388 475
= 1389 213
imp 1387 1390
imp 461 1391
all 1392
all 1393
all 1394
spec 491 1279 504
spec 1395 770 1396
spec 1383 54 1397
spec 1374 1279 1398
spec 1366 0 1399
mp 442 1400 510
+ 588 769
= 1402 588
+ 595 775
= 1404 595
+ 1316 826
= 1406 1316
imp 1405 1407
imp 345 1408
+ 606 785
= 1410 8
+ 1321 833
= 1412 374
imp 1411 1413
imp 345 1414
all 1415
+ 618 796
= 1417 8
+ 1327 841
= 1419 213
imp 1418 1420
imp 379 1421
all 1422
all 1423
+ 1384 96
= 1425 8
+ 55 1384
+ 1427 402
= 1428 213
imp 1426 1429
imp 379 1430
all 1431
all 1432
all 1433
spec 418 588 431
spec 1434 769 1435
spec 1424 54 1436
spec 1416 588 1437
spec 1409 8 1438
mp 345 1439 437
+ 708 853
= 1441 708
imp 652 1442
imp 345 1443
= 651 8
= 1441 374
imp 1445 1446
imp 345 1447
all 1448
= 1441 213
imp 1445 1450
imp 379 1451
all 1452
all 1453
+ 1 96
= 1455 8
+ 708 402
= 1457 213
imp 1456 1458
imp 379 1459
all 1460
all 1461
all 1462
spec 418 1 431
spec 1463 1 1464
spec 1454 54 1465
spec 1449 1 1466
spec 1444 20 1467
mp 345 1468 437
mp 652 1469 706
mp 1403 1440 1470
mp 1359 1401 1471
= 21 1356
+ 334 1284
= 184 1474
+ 1474 0
= 261 1476
imp 88 1477
imp 1475 1478
= 280 11
imp 183 1480
imp 207 1481
all 1482
= 300 8
+ 300 20
= 1485 11
imp 183 1486
imp 1484 1487
all 1488
all 1489
spec 190 21 234
spec 1490 0 1491
spec 1483 1356 1492
spec 1479 771 1493
= 184 0
+ 590 1034
+ 589 1033
= 1497 1279
+ 596 1038
= 1499 1284
+ 600 1041
= 1501 1362
imp 1500 1502
imp 652 1503
+ 607 1046
= 1505 8
+ 611 1049
= 1507 666
imp 1506 1508
imp 652 1509
all 1510
+ 619 1055
= 1512 8
+ 623 1058
= 1514 213
imp 1513 1515
imp 671 1516
all 1517
all 1518
+ 383 1384
+ 1520 96
= 1521 8
+ 51 1520
+ 1523 402
= 1524 213
imp 1522 1525
imp 671 1526
all 1527
all 1528
all 1529
spec 699 589 700
spec 1530 1033 1531
spec 1519 1 1532
spec 1511 1279 1533
spec 1504 0 1534
mp 652 1535 706
+ 656 1078
= 1537 1316
imp 1405 1538
imp 442 1539
+ 664 1083
= 1541 374
imp 1411 1542
imp 442 1543
all 1544
+ 675 1089
= 1546 213
imp 1418 1547
imp 461 1548
all 1549
all 1550
+ 51 1384
+ 1552 475
= 1553 213
imp 1426 1554
imp 461 1555
all 1556
all 1557
all 1558
spec 491 588 504
spec 1559 769 1560
spec 1551 54 1561
spec 1545 588 1562
spec 1540 8 1563
mp 442 1564 510
mp 1403 1565 1470
mp 1498 1536 1566
= 96 985
+ 985 0
= 184 1569
imp 183 1570
imp 1568 1571
= 111 8
= 206 11
imp 743 1574
imp 1573 1575
all 1576
= 203 8
+ 203 20
= 1579 11
imp 183 1580
imp 1578 1581
all 1582
all 1583
spec 190 20 234
spec 1584 8 1585
spec 1577 590 1586
spec 1572 1034 1587
mp 739 1588 1028
mp 1111 1589 1158
subst 1495 1496 1356 1567 1590
mp 1473 1494 1591
mp 883 1592 979
subst 1342 1357 1280 1472 1593
mp 1341 1355 1594
subst 1278 1281 1169 1340 1595
spec 193 22 234
subst 1275 1276 1169 1596 1597
mp 1251 1274 1598
mp 884 1599 934
subst 325 1170 331 1250 1600
subst 325 331 316 1167 1601
mp 322 323 1602
intro 1603
mp 279 320 1604
+ 269 0
= 1606 184
imp 1607 83
all 1608
imp 1609 83
+ 283 0
= 1611 206
imp 1612 83
all 1613
imp 1614 83
= 241 8
imp 1616 83
all 1617
imp 1618 83
+ 206 8
= 289 1620
imp 1621 83
all 1622
imp 1623 83
imp 1619 1624
imp 1615 1625
+ 573 0
= 1627 300
imp 1628 83
all 1629
imp 1630 83
+ 575 0
+ 300 8
= 1632 1633
imp 1634 83
all 1635
imp 1636 83
imp 92 1637
imp 1631 1638
all 1639
+ 247 202
+ 1641 0
= 1642 96
imp 1643 83
all 1644
imp 1645 83
+ 1641 20
+ 1647 0
= 1648 119
imp 1649 83
all 1650
imp 1651 83
imp 92 1652
imp 1646 1653
all 1654
all 1655
spec 128 315 234
spec 1656 21 1657
spec 1640 9 1658
spec 1626 0 1659
= 131 111
imp 1661 83
all 1662
imp 1663 83
= 112 8
imp 1665 83
all 1666
imp 1667 83
+ 111 8
= 1611 1669
imp 1670 83
all 1671
imp 1672 83
imp 1668 1673
imp 1664 1674
= 241 203
imp 1676 83
all 1677
imp 1678 83
+ 755 0
+ 203 8
= 1680 1681
imp 1682 83
all 1683
imp 1684 83
imp 92 1685
imp 1679 1686
all 1687
= 248 96
imp 1689 83
all 1690
imp 1691 83
+ 247 20
+ 1693 0
= 1694 119
imp 1695 83
all 1696
imp 1697 83
imp 92 1698
imp 1692 1699
all 1700
all 1701
spec 128 147 234
spec 1702 20 1703
spec 1688 20 1704
spec 1675 8 1705
mp 231 1706 234
mp 101 1707 234
mp 1610 1660 1708
imp 562 1619
spec 94 9 234
spec 1710 0 1711
refl 0
law 1713
subst 235 0 9 234 1714
mp 765 1712 1715
mp 166 1709 1716
mp 275 1605 1717
mp 267 268 1718
intro 1719
mp 246 260 1720
intro 1721
imp 1619 83
= 11 96
imp 1724 83
all 1725
imp 1726 83
imp 1723 1727
spec 180 8 234
spec 1728 20 1729
+ 20 96
s 1731
+ 1732 0
= 1733 1731
imp 1734 83
all 1735
imp 1736 83
+ 8 20
spec 143 1738 234
+ 96 130
+ 1740 0
= 1741 1731
imp 1742 83
all 1743
imp 1744 83
= 1733 1740
imp 1746 83
all 1747
imp 1748 83
+ 96 111
s 1750
+ 1751 0
+ 111 240
= 1752 1753
imp 1754 83
all 1755
imp 1756 83
+ 1753 0
= 1758 8
imp 1759 83
all 1760
imp 1761 83
= 1752 8
imp 1763 83
all 1764
imp 1765 83
imp 1762 1766
imp 1757 1767
+ 111 203
s 1769
+ 1770 0
= 1771 20
imp 1772 83
all 1773
imp 1774 83
= 1771 8
imp 1776 83
all 1777
imp 1778 83
imp 92 1779
imp 1775 1780
all 1781
+ 20 9
s 1738
spec 109 1784 234
spec 1782 1783 1785
spec 1768 1738 1786
+ 1784 1
= 1788 1783
spec 1747 1 234
+ 1732 1
= 1791 0
+ 51 1168
= 0 1740
= 1740 0
+ 590 340
+ 589 339
= 1797 1168
+ 596 351
= 1799 1173
+ 600 357
+ 51 1173
= 1801 1802
imp 1800 1803
imp 652 1804
+ 607 368
= 1806 8
+ 611 372
= 1808 666
imp 1807 1809
imp 652 1810
all 1811
+ 619 385
= 1813 8
+ 623 389
= 1815 213
imp 1814 1816
imp 671 1817
all 1818
all 1819
spec 1530 339 1531
spec 1820 1 1821
spec 1812 1168 1822
spec 1805 0 1823
mp 652 1824 706
+ 588 338
= 1826 335
+ 595 350
= 1828 347
+ 656 446
= 1830 1217
imp 1829 1831
imp 442 1832
+ 606 367
= 1834 8
+ 664 455
= 1836 374
imp 1835 1837
imp 442 1838
all 1839
+ 618 384
= 1841 8
+ 675 465
= 1843 213
imp 1842 1844
imp 461 1845
all 1846
all 1847
spec 1559 338 1560
spec 1848 54 1849
spec 1840 335 1850
spec 1833 8 1851
mp 442 1852 510
+ 708 515
= 1854 514
imp 442 1855
imp 345 1856
= 441 8
= 1854 374
imp 1858 1859
imp 345 1860
all 1861
= 1854 213
imp 1858 1863
imp 379 1864
all 1865
all 1866
spec 1463 54 1464
spec 1867 54 1868
spec 1862 54 1869
spec 1857 20 1870
mp 345 1871 437
mp 442 1872 510
mp 1827 1853 1873
mp 1798 1825 1874
= 1740 1569
imp 562 1876
imp 1568 1877
= 1753 11
imp 568 1879
imp 1573 1880
all 1881
spec 1584 9 1585
spec 1882 590 1883
spec 1878 340 1884
mp 739 1885 1028
mp 558 1886 1162
subst 1795 1796 1793 1875 1887
refl 1783
law 1889
subst 1794 1783 1793 1888 1890
+ 51 770
+ 1793 1892
+ 1168 770
= 1894 1168
+ 1173 776
= 1896 1173
+ 51 776
+ 1802 1898
= 1899 1802
imp 1897 1900
imp 652 1901
+ 1181 786
= 1903 8
+ 51 1181
+ 51 786
+ 1905 1906
= 1907 666
imp 1904 1908
imp 652 1909
all 1910
+ 1190 797
= 1912 8
+ 51 1190
+ 51 797
+ 1914 1915
= 1916 213
imp 1913 1917
imp 671 1918
all 1919
all 1920
+ 51 1200
+ 1922 402
= 1923 213
imp 1202 1924
imp 671 1925
all 1926
all 1927
all 1928
spec 699 1168 700
spec 1929 770 1930
spec 1921 1 1931
spec 1911 1168 1932
spec 1902 0 1933
mp 652 1934 706
+ 335 769
= 1936 335
+ 347 775
= 1938 347
+ 1217 826
= 1940 1217
imp 1939 1941
imp 345 1942
+ 364 785
= 1944 8
+ 1222 833
= 1946 374
imp 1945 1947
imp 345 1948
all 1949
+ 381 796
= 1951 8
+ 1228 841
= 1953 213
imp 1952 1954
imp 379 1955
all 1956
all 1957
spec 1242 769 1243
spec 1958 54 1959
spec 1950 335 1960
spec 1943 8 1961
mp 345 1962 437
+ 514 853
= 1964 514
imp 345 1965
imp 345 1966
= 1964 374
imp 713 1968
imp 345 1969
all 1970
= 1964 213
imp 713 1972
imp 379 1973
all 1974
all 1975
spec 539 1 540
spec 1976 54 1977
spec 1971 54 1978
spec 1967 20 1979
mp 345 1980 437
mp 345 1981 437
mp 1937 1963 1982
mp 1895 1935 1983
= 1 1892
= 1784 1793
+ 334 1173
= 1732 1987
= 1 0
+ 1987 0
= 1791 1990
imp 1989 1991
imp 1988 1992
= 1751 8
+ 1751 1
= 1995 11
imp 1989 1996
imp 1994 1997
all 1998
= 1770 8
+ 1770 20
= 2001 11
imp 183 2002
imp 2000 2003
all 2004
all 2005
spec 190 1784 234
spec 2006 1 2007
spec 1999 1793 2008
spec 1993 1892 2009
= 1732 0
+ 54 1738
+ 54 1731
= 2013 0
+ 768 1356
+ 779 1362
= 2016 1802
imp 1286 2017
imp 652 2018
+ 789 1369
= 2020 666
imp 1294 2021
imp 652 2022
all 2023
+ 800 1377
= 2025 213
imp 1303 2026
imp 671 2027
all 2028
all 2029
spec 1071 1279 1072
spec 2030 1 2031
spec 2024 1168 2032
spec 2019 0 2033
mp 652 2034 706
mp 1283 2035 1339
= 1738 1356
= 1731 0
= 2013 887
imp 2038 2039
imp 886 2040
= 1750 0
+ 54 1750
= 2043 11
imp 2042 2044
imp 891 2045
all 2046
spec 897 1738 898
spec 2047 768 2048
spec 2041 1356 2049
mp 884 2050 934
+ 1034 590
+ 1033 589
= 2053 1279
+ 1038 596
= 2055 1284
+ 1041 600
= 2057 1362
imp 2056 2058
imp 652 2059
+ 1046 607
= 2061 8
+ 1049 611
= 2063 666
imp 2062 2064
imp 652 2065
all 2066
+ 1055 619
= 2068 8
+ 1058 623
= 2070 213
imp 2069 2071
imp 671 2072
all 2073
all 2074
+ 630 1
+ 380 2076
+ 2077 96
= 2078 8
+ 51 2077
+ 2080 402
= 2081 213
imp 2079 2082
imp 671 2083
all 2084
all 2085
all 2086
spec 699 1033 700
spec 2087 589 2088
spec 2075 1 2089
spec 2067 1279 2090
spec 2060 0 2091
mp 652 2092 706
+ 769 588
= 2094 588
+ 775 595
= 2096 595
+ 1078 656
= 2098 1316
imp 2097 2099
imp 345 2100
+ 785 606
= 2102 8
+ 1083 664
= 2104 374
imp 2103 2105
imp 345 2106
all 2107
+ 796 618
= 2109 8
+ 1089 675
= 2111 213
imp 2110 2112
imp 379 2113
all 2114
all 2115
+ 2076 96
= 2117 8
+ 55 2076
+ 2119 402
= 2120 213
imp 2118 2121
imp 379 2122
all 2123
all 2124
all 2125
spec 418 769 431
spec 2126 588 2127
spec 2116 54 2128
spec 2108 588 2129
spec 2101 8 2130
mp 345 2131 437
+ 853 708
= 2133 708
imp 652 2134
imp 442 2135
= 2133 374
imp 1445 2137
imp 442 2138
all 2139
= 2133 213
imp 1445 2141
imp 461 2142
all 2143
all 2144
+ 853 475
= 2146 213
imp 1456 2147
imp 461 2148
all 2149
all 2150
all 2151
spec 491 1 504
spec 2152 1 2153
spec 2145 54 2154
spec 2140 1 2155
spec 2136 20 2156
mp 442 2157 510
mp 652 2158 706
mp 2095 2132 2159
mp 2054 2093 2160
= 20 1123
+ 1123 0
= 1731 2163
imp 743 2164
imp 2162 2165
= 1750 11
imp 749 2167
imp 182 2168
all 2169
= 117 11
imp 183 2171
imp 1573 2172
all 2173
all 2174
spec 190 8 234
spec 2175 20 2176
spec 2170 1034 2177
spec 2166 590 2178
mp 1111 2179 1158
mp 739 2180 1028
subst 2038 2052 1356 2161 2181
mp 2037 2051 2182
subst 2014 2015 1793 2036 2183
spec 193 1738 234
subst 2011 2012 1793 2184 2185
mp 1986 2010 2186
= 1 770
= 1 904
imp 1989 2189
spec 199 1 907
spec 2190 770 2191
= 1 769
= 1 196
imp 1989 2194
spec 916 1 917
spec 2195 769 2196
= 1 1
= 1 913
imp 1989 2199
spec 926 1 927
spec 2200 1 2201
refl 1
law 2203
mp 2198 2202 2204
mp 2193 2197 2205
mp 2188 2192 2206
mp 1985 2187 2207
subst 1792 1893 1793 1984 2208
subst 1792 1793 1783 1891 2209
mp 1789 1790 2210
intro 2211
mp 1749 1787 2212
= 1758 119
imp 2214 83
all 2215
imp 2216 83
imp 1619 2217
imp 116 2218
+ 203 0
= 2220 111
imp 2221 83
all 2222
imp 2223 83
+ 1579 0
= 2225 1669
imp 2226 83
all 2227
imp 2228 83
imp 92 2229
imp 2224 2230
all 2231
+ 202 0
= 2233 96
imp 2234 83
all 2235
imp 2236 83
+ 202 20
+ 2238 0
= 2239 119
imp 2240 83
all 2241
imp 2242 83
imp 92 2243
imp 2237 2244
all 2245
all 2246
spec 128 20 234
spec 2247 8 2248
spec 2232 9 2249
spec 2219 20 2250
mp 101 2251 234
mp 227 2252 234
mp 1745 2213 2253
mp 1737 1739 2254
intro 2255
mp 239 1730 2256
mp 101 234 2257
mp 237 1722 2258
intro 2259
mp 239 1730 234
mp 101 2260 2261
mp 227 234 2262
intro 2263
s 1740
+ 2265 0
= 2266 1740
imp 2267 83
all 2268
imp 2269 83
spec 143 1783 234
+ 130 240
+ 2272 0
= 2273 1740
imp 2274 83
all 2275
imp 2276 83
= 2266 2272
imp 2278 83
all 2279
imp 2280 83
s 1753
+ 2282 0
+ 240 247
= 2283 2284
imp 2285 83
all 2286
imp 2287 83
+ 2284 0
= 2289 8
imp 2290 83
all 2291
imp 2292 83
= 2283 8
imp 2294 83
all 2295
imp 2296 83
imp 2293 2297
imp 2288 2298
+ 203 247
s 2300
+ 2301 0
= 2302 20
imp 2303 83
all 2304
imp 2305 83
= 2302 8
imp 2307 83
all 2308
imp 2309 83
imp 92 2310
imp 2306 2311
all 2312
+ 9 130
s 1783
spec 109 2315 234
spec 2313 2314 2316
spec 2299 1783 2317
+ 2315 1
= 2319 2314
spec 2279 1 234
+ 2265 1
= 2322 0
+ 51 330
= 0 2272
= 2272 0
+ 51 336
+ 340 2327
+ 339 336
= 2329 330
+ 351 348
= 2331 354
+ 51 348
+ 357 2333
+ 51 354
= 2334 2335
imp 2332 2336
imp 652 2337
+ 368 365
= 2339 8
+ 51 365
+ 372 2341
= 2342 666
imp 2340 2343
imp 652 2344
all 2345
+ 385 382
= 2347 8
+ 51 382
+ 389 2349
= 2350 213
imp 2348 2351
imp 671 2352
all 2353
all 2354
+ 380 631
+ 2356 96
= 2357 8
+ 51 2356
+ 2359 402
= 2360 213
imp 2358 2361
imp 671 2362
all 2363
all 2364
all 2365
spec 699 339 700
spec 2366 336 2367
spec 2355 1 2368
spec 2346 330 2369
spec 2338 0 2370
mp 652 2371 706
+ 338 335
= 2373 329
+ 350 347
= 2375 353
+ 446 445
= 2377 448
imp 2376 2378
imp 345 2379
+ 367 364
= 2381 8
+ 455 454
= 2383 374
imp 2382 2384
imp 345 2385
all 2386
+ 384 381
= 2388 8
+ 465 464
= 2390 213
imp 2389 2391
imp 379 2392
all 2393
all 2394
+ 55 631
+ 2396 402
= 2397 213
imp 683 2398
imp 379 2399
all 2400
all 2401
all 2402
spec 418 338 431
spec 2403 335 2404
spec 2395 54 2405
spec 2387 329 2406
spec 2380 8 2407
mp 345 2408 437
+ 515 514
= 2410 517
imp 513 2411
imp 442 2412
= 2410 374
imp 521 2414
imp 442 2415
all 2416
= 2410 213
imp 521 2418
imp 461 2419
all 2420
all 2421
spec 729 54 730
spec 2422 54 2423
spec 2417 328 2424
spec 2413 20 2425
mp 442 2426 510
mp 513 2427 554
mp 2374 2409 2428
mp 2330 2372 2429
= 130 2327
+ 334 351
= 130 2432
+ 2432 0
= 2272 2434
imp 568 2435
imp 2433 2436
= 247 0
= 2284 11
imp 2438 2439
imp 754 2440
all 2441
= 247 8
= 1693 11
imp 183 2444
imp 2443 2445
all 2446
all 2447
spec 190 9 234
spec 2448 130 2449
spec 2442 340 2450
spec 2437 2327 2451
mp 558 2452 1162
= 531 0
+ 768 590
+ 779 600
= 2456 2333
imp 598 2457
imp 652 2458
+ 789 611
= 2460 666
imp 609 2461
imp 652 2462
all 2463
+ 800 623
= 2465 213
imp 621 2466
imp 671 2467
all 2468
all 2469
spec 1071 589 1072
spec 2470 1 2471
spec 2464 336 2472
spec 2459 0 2473
mp 652 2474 706
mp 593 2475 737
= 531 887
imp 743 2477
imp 886 2478
+ 54 111
= 2480 11
imp 749 2481
imp 891 2482
all 2483
spec 897 20 898
spec 2484 768 2485
spec 2479 590 2486
mp 884 2487 934
mp 739 2488 1028
subst 2454 2455 2327 2476 2489
spec 193 20 234
subst 568 892 2327 2490 2491
mp 2431 2453 2492
subst 2326 2328 2324 2430 2493
refl 2314
law 2495
subst 2325 2314 2324 2494 2496
+ 2324 1892
+ 330 770
= 2499 330
+ 354 776
= 2501 354
+ 2335 1898
= 2503 2335
imp 2502 2504
imp 652 2505
+ 363 328
+ 346 2507
+ 2508 786
= 2509 8
+ 51 2508
+ 2511 1906
= 2512 666
imp 2510 2513
imp 652 2514
all 2515
+ 380 328
+ 363 2517
+ 2518 797
= 2519 8
+ 51 2518
+ 2521 1915
= 2522 213
imp 2520 2523
imp 671 2524
all 2525
all 2526
+ 396 328
+ 380 2528
+ 2529 96
= 2530 8
+ 51 2529
+ 2532 402
= 2533 213
imp 2531 2534
imp 671 2535
all 2536
all 2537
all 2538
spec 699 330 700
spec 2539 770 2540
spec 2527 1 2541
spec 2516 330 2542
spec 2506 0 2543
mp 652 2544 706
+ 329 769
= 2546 329
+ 353 775
= 2548 353
+ 448 826
= 2550 448
imp 2549 2551
imp 345 2552
+ 2507 785
= 2554 8
+ 55 2507
+ 2556 833
= 2557 374
imp 2555 2558
imp 345 2559
all 2560
+ 2517 796
= 2562 8
+ 55 2517
+ 2564 841
= 2565 213
imp 2563 2566
imp 379 2567
all 2568
all 2569
+ 2528 96
= 2571 8
+ 55 2528
+ 2573 402
= 2574 213
imp 2572 2575
imp 379 2576
all 2577
all 2578
all 2579
spec 418 329 431
spec 2580 769 2581
spec 2570 54 2582
spec 2561 329 2583
spec 2553 8 2584
mp 345 2585 437
+ 328 1
= 2587 328
+ 517 853
= 2589 517
imp 2588 2590
imp 345 2591
= 2587 8
= 2589 374
imp 2593 2594
imp 345 2595
all 2596
= 2589 213
imp 2593 2598
imp 379 2599
all 2600
all 2601
+ 328 96
= 2603 8
+ 517 402
= 2605 213
imp 2604 2606
imp 379 2607
all 2608
all 2609
all 2610
spec 418 328 431
spec 2611 1 2612
spec 2602 54 2613
spec 2597 328 2614
spec 2592 20 2615
mp 345 2616 437
spec 3 328 234
mp 2588 2617 2618
mp 2547 2586 2619
mp 2500 2545 2620
= 2315 2324
+ 334 354
= 2265 2623
+ 2623 0
= 2322 2625
imp 1989 2626
imp 2624 2627
= 2282 8
+ 2282 1
= 2630 11
imp 1989 2631
imp 2629 2632
all 2633
= 2301 8
+ 2301 20
= 2636 11
imp 183 2637
imp 2635 2638
all 2639
all 2640
spec 190 2315 234
spec 2641 1 2642
spec 2634 2324 2643
spec 2628 1892 2644
= 2265 0
+ 54 1783
+ 54 1740
= 2648 0
+ 768 1793
+ 586 1168
= 2651 330
+ 594 1173
= 2653 354
+ 779 1802
= 2655 2335
imp 2654 2656
imp 652 2657
+ 605 1181
= 2659 8
+ 789 1905
= 2661 666
imp 2660 2662
imp 652 2663
all 2664
+ 617 1190
= 2666 8
+ 800 1914
= 2668 213
imp 2667 2669
imp 671 2670
all 2671
all 2672
spec 1071 1168 1072
spec 2673 1 2674
spec 2665 330 2675
spec 2658 0 2676
mp 652 2677 706
+ 655 1217
= 2679 448
imp 2376 2680
imp 442 2681
+ 663 1222
= 2683 374
imp 2382 2684
imp 442 2685
all 2686
+ 674 1228
= 2688 213
imp 2389 2689
imp 461 2690
all 2691
all 2692
spec 1102 335 1103
spec 2693 54 2694
spec 2687 329 2695
spec 2682 8 2696
mp 442 2697 510
mp 2374 2698 2428
mp 2652 2678 2699
= 1783 1793
= 2648 887
imp 1795 2702
imp 886 2703
= 1753 0
+ 54 1753
= 2706 11
imp 2705 2707
imp 891 2708
all 2709
spec 897 1783 898
spec 2710 768 2711
spec 2704 1793 2712
mp 884 2713 934
mp 2701 2714 1888
subst 2649 2650 2324 2700 2715
spec 193 1783 234
subst 2646 2647 2324 2716 2717
mp 2622 2645 2718
mp 1985 2719 2207
subst 2323 2498 2324 2621 2720
subst 2323 2324 2314 2497 2721
mp 2320 2321 2722
intro 2723
mp 2281 2318 2724
= 241 111
imp 2726 83
all 2727
imp 2728 83
= 2289 1669
imp 2730 83
all 2731
imp 2732 83
imp 252 2733
imp 2729 2734
= 248 203
imp 2736 83
all 2737
imp 2738 83
= 1694 1681
imp 2740 83
all 2741
imp 2742 83
imp 92 2743
imp 2739 2744
all 2745
s 203
+ 2747 0
= 2748 96
imp 2749 83
all 2750
imp 2751 83
+ 2747 20
+ 2753 0
= 2754 119
imp 2755 83
all 2756
imp 2757 83
imp 92 2758
imp 2752 2759
all 2760
all 2761
spec 128 9 234
spec 2762 20 2763
spec 2746 130 2764
spec 2735 9 2765
mp 227 2766 234
mp 245 2767 234
mp 2277 2725 2768
mp 2270 2271 2769
intro 2770
mp 246 260 2771
mp 227 234 2772
intro 2773
mp 239 2264 2774
intro 2775
dne 2776
intro 2777
imp 238 83
imp 236 2779
mp 238 234 234
intro 2781
intro 2782
mp 2780 234 2783
intro 2784
dne 2785
mp 238 2778 2786
intro 2787
mp 236 234 234
intro 2789
intro 2790
mp 2780 234 2791
intro 2792
dne 2793
mp 236 2788 2794
intro 2795
mp 233 234 2796
imp 105 83
imp 1668 83
= 10 111
imp 2800 83
all 2801
imp 2802 83
imp 2799 2803
spec 176 20 234
spec 2804 0 2805
+ 130 8
+ 2807 96
+ 2808 0
= 2809 261
imp 2810 83
all 2811
imp 2812 83
= 263 2808
imp 2814 83
all 2815
imp 2816 83
+ 755 111
= 282 2818
imp 2819 83
all 2820
imp 2821 83
+ 2818 0
= 2823 8
imp 2824 83
all 2825
imp 2826 83
imp 2827 297
imp 2822 2828
+ 10 20
spec 314 2830 318
spec 2829 22 2831
+ 317 1
= 2833 2830
spec 2815 1 234
+ 262 1
= 2836 0
= 0 2808
= 2808 0
+ 55 339
+ 2840 590
+ 339 589
= 2842 1168
+ 351 596
= 2844 1173
+ 55 351
+ 2846 600
= 2847 1176
imp 2845 2848
imp 345 2849
+ 368 607
= 2851 8
+ 55 368
+ 2853 611
= 2854 374
imp 2852 2855
imp 345 2856
all 2857
+ 385 619
= 2859 8
+ 55 385
+ 2861 623
= 2862 213
imp 2860 2863
imp 379 2864
all 2865
all 2866
+ 55 2356
+ 2868 402
= 2869 213
imp 2358 2870
imp 379 2871
all 2872
all 2873
all 2874
spec 418 339 431
spec 2875 589 2876
spec 2867 54 2877
spec 2858 1168 2878
spec 2850 0 2879
mp 345 2880 437
+ 446 656
= 2882 1217
imp 654 2883
imp 345 2884
+ 455 664
= 2886 374
imp 662 2887
imp 345 2888
all 2889
+ 465 675
= 2891 213
imp 673 2892
imp 379 2893
all 2894
all 2895
spec 2403 588 2404
spec 2896 54 2897
spec 2890 335 2898
spec 2885 8 2899
mp 345 2900 437
mp 650 2901 736
mp 2843 2881 2902
= 10 2840
+ 326 351
= 2807 2905
+ 2905 0
= 2808 2907
imp 743 2908
imp 2906 2909
= 755 8
= 2818 11
imp 749 2912
imp 2911 2913
all 2914
+ 247 96
= 2916 8
+ 2916 20
= 2918 11
imp 183 2919
imp 2917 2920
all 2921
all 2922
spec 190 10 234
spec 2923 20 2924
spec 2915 2840 2925
spec 2910 590 2926
= 2807 0
+ 340 771
+ 339 770
= 2930 339
+ 351 776
= 2932 351
+ 357 780
= 2934 2846
imp 2933 2935
imp 442 2936
+ 368 786
= 2938 8
+ 372 790
= 2940 374
imp 2939 2941
imp 442 2942
all 2943
+ 385 797
= 2945 8
+ 389 801
= 2947 213
imp 2946 2948
imp 461 2949
all 2950
all 2951
+ 2359 475
= 2953 213
imp 2358 2954
imp 461 2955
all 2956
all 2957
all 2958
spec 491 339 504
spec 2959 770 2960
spec 2952 54 2961
spec 2944 339 2962
spec 2937 0 2963
mp 442 2964 510
+ 446 826
= 2966 446
imp 825 2967
imp 345 2968
+ 455 833
= 2970 374
imp 832 2971
imp 345 2972
all 2973
+ 465 841
= 2975 213
imp 840 2976
imp 379 2977
all 2978
all 2979
spec 2403 769 2404
spec 2980 54 2981
spec 2974 338 2982
spec 2969 8 2983
mp 345 2984 437
mp 823 2985 880
mp 2931 2965 2986
= 2807 2434
imp 88 2988
imp 2433 2989
spec 2448 0 2449
spec 759 340 2991
spec 2990 771 2992
mp 558 2993 1162
mp 883 2994 979
subst 2928 2929 2840 2987 2995
mp 2904 2927 2996
mp 739 2997 1028
subst 2839 2841 1169 2903 2998
refl 2830
law 3000
subst 2838 2830 1169 2999 3001
+ 1169 1892
+ 1176 1898
= 3004 1176
imp 1897 3005
imp 345 3006
+ 1184 1906
= 3008 374
imp 1904 3009
imp 345 3010
all 3011
+ 1193 1915
= 3013 213
imp 1913 3014
imp 379 3015
all 3016
all 3017
spec 1210 770 1211
spec 3018 54 3019
spec 3012 1168 3020
spec 3007 0 3021
mp 345 3022 437
mp 1895 3023 1983
= 2836 1254
imp 1989 3025
imp 1253 3026
+ 281 1
= 3028 11
imp 1989 3029
imp 1258 3030
all 3031
spec 1270 1 1271
spec 3032 1169 3033
spec 3027 1892 3034
mp 1251 3035 1598
mp 1985 3036 2207
subst 2837 3003 1169 3024 3037
subst 2837 1169 2830 3002 3038
mp 2834 2835 3039
intro 3040
mp 2817 2832 3041
+ 2807 0
= 3043 184
imp 3044 83
all 3045
imp 3046 83
= 1680 206
imp 3048 83
all 3049
imp 3050 83
= 2823 1620
imp 3052 83
all 3053
imp 3054 83
imp 1668 3055
imp 3051 3056
+ 2916 0
= 3058 300
imp 3059 83
all 3060
imp 3061 83
+ 2918 0
= 3063 1633
imp 3064 83
all 3065
imp 3066 83
imp 92 3067
imp 3062 3068
all 3069
+ 2747 111
+ 3071 0
= 3072 96
imp 3073 83
all 3074
imp 3075 83
+ 3071 20
+ 3077 0
= 3078 119
imp 3079 83
all 3080
imp 3081 83
imp 92 3082
imp 3076 3083
all 3084
all 3085
spec 128 10 234
spec 3086 21 3087
spec 3070 20 3088
spec 3057 0 3089
= 1680 1669
imp 3091 83
all 3092
imp 3093 83
imp 92 3094
imp 2729 3095
spec 2746 0 2764
spec 3096 8 3097
mp 227 3098 234
spec 94 0 234
spec 93 8 3100
mp 235 3101 234
mp 158 3099 3102
mp 3047 3090 3103
mp 105 3104 234
mp 2813 3042 3105
mp 267 268 3106
intro 3107
mp 2798 2806 3108
intro 3109
imp 101 83
spec 2804 8 2805
s 184
+ 3113 0
= 3114 184
imp 3115 83
all 3116
imp 3117 83
spec 143 21 234
+ 130 96
+ 3120 0
= 3121 184
imp 3122 83
all 3123
imp 3124 83
= 3114 3120
imp 3126 83
all 3127
imp 3128 83
s 206
+ 3130 0
+ 240 111
= 3131 3132
imp 3133 83
all 3134
imp 3135 83
+ 3132 0
= 3137 8
imp 3138 83
all 3139
imp 3140 83
= 3131 8
imp 3142 83
all 3143
imp 3144 83
imp 3141 3145
imp 3136 3146
s 300
+ 3148 0
= 3149 20
imp 3150 83
all 3151
imp 3152 83
= 3149 8
imp 3154 83
all 3155
imp 3156 83
imp 92 3157
imp 3153 3158
all 3159
+ 9 20
s 21
spec 109 3162 234
spec 3160 3161 3163
spec 3147 21 3164
+ 3162 1
= 3166 3161
spec 3127 1 234
+ 3113 1
= 3169 0
= 0 3120
= 3120 0
+ 340 590
+ 357 600
= 3174 1802
imp 2845 3175
imp 652 3176
+ 372 611
= 3178 666
imp 2852 3179
imp 652 3180
all 3181
+ 389 623
= 3183 213
imp 2860 3184
imp 671 3185
all 3186
all 3187
spec 2366 589 2367
spec 3188 1 3189
spec 3182 1168 3190
spec 3177 0 3191
mp 652 3192 706
mp 2843 3193 2902
= 3120 2434
imp 743 3195
imp 2433 3196
= 3132 11
imp 749 3198
imp 754 3199
all 3200
spec 2448 20 2449
spec 3201 340 3202
spec 3197 590 3203
mp 558 3204 1162
mp 739 3205 1028
subst 3172 3173 1793 3194 3206
refl 3161
law 3208
subst 3171 3161 1793 3207 3209
= 3162 1793
= 3113 1987
= 3169 1990
imp 1989 3213
imp 3212 3214
= 3130 8
+ 3130 1
= 3217 11
imp 1989 3218
imp 3216 3219
all 3220
= 3148 8
+ 3148 20
= 3223 11
imp 183 3224
imp 3222 3225
all 3226
all 3227
spec 190 3162 234
spec 3228 1 3229
spec 3221 1793 3230
spec 3215 1892 3231
= 3113 0
+ 54 21
+ 54 184
= 3235 0
= 3235 887
imp 1495 3237
imp 886 3238
= 206 0
+ 54 206
= 3241 11
imp 3240 3242
imp 891 3243
all 3244
spec 897 21 898
spec 3245 768 3246
spec 3239 1356 3247
mp 884 3248 934
mp 1473 3249 1591
subst 3236 2015 1793 2036 3250
spec 193 21 234
subst 3233 3234 1793 3251 3252
mp 3211 3232 3253
mp 1985 3254 2207
subst 3170 1893 1793 1984 3255
subst 3170 1793 3161 3210 3256
mp 3167 3168 3257
intro 3258
mp 3129 3165 3259
= 3137 1669
imp 3261 83
all 3262
imp 3263 83
imp 1668 3264
imp 2729 3265
spec 2746 20 2764
spec 3266 8 3267
mp 227 3268 234
mp 101 3269 234
mp 3125 3260 3270
mp 3118 3119 3271
intro 3272
mp 3111 3112 3273
mp 227 234 3274
mp 235 3110 3275
intro 3276
mp 238 3277 2786
intro 3278
mp 236 3279 2794
intro 3280
mp 232 2797 3281
intro 3282
intro 3283
gen 3284
gen 3285
gen 3286
intro 3287
v n7
* 3289 8
+ 3290 203
* 202 8
+ 3292 111
+ 3291 3293
= 3294 0
* 204 0
+ 3296 206
+ 3289 202
* 3298 8
+ 3299 300
= 3300 0
+ 70 206
* 96 8
+ 3303 300
+ 3303 0
= 3304 3305
refl 3302
law 3307
subst 3306 206 8 234 3308
+ 64 300
= 3300 3310
refl 3297
law 3312
subst 3311 204 20 234 3313
subst 3301 3302 213 3309 3314
* 0 203
* 0 202
+ 3317 1750
+ 3316 3318
= 0 3300
+ 3316 3317
+ 3321 1750
* 8 202
* 8 3289
+ 3323 3324
+ 3325 0
+ 3324 0
+ 3323 3327
= 3326 3328
* 20 3289
+ 3330 8
+ 3331 0
+ 3330 11
= 3332 3333
all 3334
spec 26 3316 234
spec 3335 3317 3336
spec 3329 1750 3337
+ 3321 206
+ 3325 300
= 3340 3326
+ 0 203
= 2220 3342
spec 18 111 234
spec 3343 96 3344
refl 3339
law 3346
subst 3341 206 1750 3345 3347
+ 0 300
= 3300 3349
= 3299 0
+ 203 202
* 3352 0
+ 202 3289
* 3354 8
= 3355 0
+ 210 208
+ 3292 3290
= 3358 0
+ 3316 208
+ 3323 3290
+ 3323 0
= 3361 3362
* 3289 0
* 0 3289
= 3364 3365
spec 66 202 234
spec 3366 0 3367
refl 3360
law 3369
subst 3363 208 3317 3368 3370
+ 0 3290
= 3358 3372
= 208 3317
spec 66 203 234
spec 3374 0 3375
refl 3357
law 3377
subst 3373 210 3316 3376 3378
subst 3359 3360 3321 3371 3379
* 3354 0
+ 208 3364
= 3381 3382
+ 3289 8
* 3384 0
+ 3364 59
= 3385 3386
all 3387
spec 80 203 234
spec 3388 202 3389
spec 3383 0 3390
subst 3356 3357 3321 3380 3391
= 3299 64
+ 3289 0
+ 0 3289
= 3394 3395
spec 18 202 234
spec 3396 203 3397
refl 3296
law 3399
subst 3393 204 3352 3398 3400
subst 3351 3353 3321 3392 3401
subst 3350 3296 3321 3402 3313
subst 3301 3339 3322 3348 3403
subst 3301 3322 3319 3338 3404
subst 3320 3297 3319 3405 3313
+ 3317 111
+ 3316 96
+ 3407 3408
+ 3324 203
+ 3323 111
+ 3410 3411
= 3412 0
+ 3316 1750
+ 3317 3414
+ 3324 3362
= 3416 3328
v n8
* 20 3418
+ 3419 11
+ 3419 0
+ 8 3421
= 3420 3422
all 3423
spec 37 3317 234
spec 3424 3316 3425
spec 3417 1750 3426
+ 111 3408
+ 3317 3428
+ 203 3411
+ 3324 3430
= 3431 3327
= 3430 0
+ 3316 206
+ 3323 300
= 3435 3362
refl 3434
law 3437
subst 3436 206 1750 3345 3438
+ 203 3362
+ 3323 2220
= 3440 3441
+ 202 11
+ 8 2233
= 3443 3444
all 3445
spec 37 111 234
spec 3446 3316 3447
spec 3442 96 3448
subst 3433 3434 3414 3439 3449
refl 3429
law 3451
subst 3432 3428 3414 3450 3452
+ 3410 0
+ 3324 2220
= 3454 3455
+ 3419 8
+ 3457 0
= 3458 3420
all 3459
spec 26 3317 234
spec 3460 111 3461
spec 3456 3408 3462
subst 3413 3429 3415 3453 3463
subst 3413 3415 3319 3427 3464
+ 3407 211
+ 3410 3293
= 3467 3454
+ 0 111
= 3293 3469
refl 211
law 3471
subst 3470 210 3316 3376 3472
refl 3466
law 3474
subst 3468 211 3408 3473 3475
+ 0 3293
= 3294 3477
= 3291 3342
refl 209
law 3480
subst 3479 208 3317 3368 3481
refl 212
law 3483
subst 3478 209 3407 3482 3484
subst 3295 3466 3409 3476 3485
subst 3295 3409 3319 3465 3486
subst 3295 3319 3297 3406 3487
subst 3295 3297 213 3315 3488
intro 3489
intro 3490
gen 3491
gen 3492
gen 3493
gen 3494
gen 3495
gen 3496
gen 3497
mp 223 3288 3498
intro 3499
+ 349 8
= 0 3501
= 3501 0
spec 6 0 234
= 3501 16
refl 196
law 3506
subst 3505 195 1 952 3507
subst 3503 5 0 3504 3508
subst 3502 196 0 3509 3507
subst 183 0 196 3510 234
intro 3511
gen 3512
gen 3513
gen 3514
mp 201 3500 3515
intro 3516
+ 0 54
spec 18 0 234
spec 17 54 3519
+ 8 54
= 0 3521
= 3521 0
s 2
s 1132
= 3525 147
refl 3524
law 3527
subst 3526 2 0 940 3528
addS 0 1
law 3530
subst 3523 3524 147 3529 3531
refl 3518
law 3533
subst 3522 3518 147 3532 3534
subst 765 3518 192 3520 3535
gen 3536
mp 194 3517 3537
intro 3538
= 1731 28
refl 1738
law 3541
subst 3540 20 0 234 3542
+ 0 96
= 206 3544
refl 184
law 3546
subst 3545 96 8 234 3547
subst 3240 1738 11 3543 3548
intro 3549
intro 3550
gen 3551
gen 3552
gen 3553
gen 3554
mp 191 3539 3555
intro 3556
imp 158 83
spec 176 0 234
spec 175 8 3559
mp 3558 3560 234
mp 166 234 3561
intro 3562
dne 3563
intro 3564
gen 3565
gen 3566
mp 181 3557 3567
intro 3568
imp 235 83
spec 169 0 234
spec 168 8 3571
imp 2798 1727
spec 160 8 234
spec 3573 0 3574
mp 154 3575 234
mp 158 3572 3576
imp 183 105
spec 94 8 234
spec 3578 0 3579
subst 235 0 8 234 1714
mp 88 3580 3581
mp 92 234 3582
intro 3583
mp 3570 3577 3584
intro 3585
gen 3586
gen 3587
mp 177 3569 3588
intro 3589
= 241 20
imp 3591 83
all 3592
imp 3593 83
spec 152 0 234
mp 146 3595 234
spec 1690 0 234
+ 247 8
= 3598 0
= 0 96
= 0 117
refl 119
law 3602
subst 3601 119 20 234 3603
refl 20
law 3605
subst 3600 20 119 3604 3606
= 3598 112
= 0 20
refl 8
law 3610
subst 3609 8 147 234 3611
+ 54 3544
+ 96 147
+ 111 9
= 0 3615
= 3615 0
+ 96 192
+ 111 766
= 3619 0
+ 54 97
+ 54 1669
= 3622 192
= 112 3469
spec 18 96 234
spec 3624 0 3625
refl 3621
law 3627
subst 3623 97 3544 3626 3628
+ 111 192
+ 54 112
= 3630 3631
+ 203 11
+ 8 2220
= 3633 3634
all 3635
spec 37 96 234
spec 3636 54 3637
spec 3632 0 3638
subst 3620 3621 3613 3629 3639
= 3615 112
refl 3614
law 3642
subst 3641 147 192 3536 3643
subst 3617 3618 3613 3640 3644
subst 3616 3614 3613 3645 3643
+ 531 0
+ 2480 8
= 3648 0
+ 2480 0
= 3650 3631
+ 766 0
+ 54 11
= 3652 3653
all 3654
spec 26 54 234
spec 3655 96 3656
spec 3651 0 3657
subst 3649 3621 3613 3629 3658
= 3598 16
+ 96 54
spec 3624 54 3625
+ 111 54
= 0 3663
= 3663 0
+ 96 1
s 3666
+ 111 1
s 3668
= 3669 147
add0 96
law 3671
refl 3667
law 3673
subst 3670 3666 96 3672 3674
addS 96 1
law 3676
subst 3665 3667 240 3675 3677
refl 3661
law 3679
subst 3664 3661 240 3678 3680
subst 2438 3661 531 3662 3681
refl 241
law 3683
subst 3660 240 531 3682 3684
subst 3599 3647 3613 3659 3685
subst 3599 3613 3614 3646 3686
subst 3608 147 8 3612 3687
subst 3599 119 20 3607 3688
mp 3591 3597 3689
intro 3690
mp 1692 234 3691
intro 3692
gen 3693
mp 150 3596 3694
intro 3695
dne 3696
mp 3594 234 3697
intro 3698
= 96 97
subst 235 0 1 234 1714
= 0 3666
refl 998
law 3703
subst 3702 998 20 1000 3704
subst 3700 1 0 3701 3705
subst 743 28 8 234 3706
mp 40 234 3707
intro 3708
dne 3709
mp 3594 234 3710
intro 3711
mp 146 3699 3712
intro 3713
dne 3714
mp 3594 234 3715
intro 3716
gen 3717
mp 91 234 3718
intro 3719
dne 3720
intro 3721
intro 3722
gen 3723
gen 3724
mp 170 3590 3725
intro 3726
= 11 130
imp 3728 83
all 3729
imp 3730 83
imp 178 3731
all 3732
imp 160 3733
all 3734
imp 86 83
= 11 1
imp 3737 83
all 3738
imp 3739 83
imp 3736 3740
all 3741
ind 160
spec 86 0 234
mp 86 234 3744
intro 3745
dne 3746
intro 3747
gen 3748
mp 3742 3743 3749
= 28 240
imp 3751 83
all 3752
imp 3753 83
= 11 247
imp 3755 83
all 3756
imp 3757 83
spec 137 0 234
spec 136 20 3759
imp 2799 257
spec 3761 0 234
= 248 9
imp 3763 83
all 3764
imp 3765 83
imp 1668 3766
spec 137 20 234
spec 3767 0 3768
mp 105 3769 234
subst 252 147 8 3612 3770
mp 3594 234 3771
intro 3772
mp 2798 3762 3773
mp 1727 3760 3774
subst 3758 147 8 3612 3775
mp 3754 234 3776
intro 3777
gen 3778
mp 150 3596 3779
intro 3780
dne 3781
mp 3731 234 3782
intro 3783
= 11 240
imp 3785 83
all 3786
imp 3787 83
spec 86 9 234
subst 3788 1 0 3701 3789
mp 3731 234 3790
intro 3791
mp 146 3784 3792
intro 3793
dne 3794
intro 3795
gen 3796
intro 3797
gen 3798
mp 3735 3750 3799
mp 161 3727 3800
intro 3801
= 147 1
imp 3803 83
= 9 147
imp 3805 83
all 3806
imp 3807 83
imp 3804 3808
imp 152 3809
all 3810
imp 2198 83
= 1 147
imp 3813 83
all 3814
imp 3815 83
imp 3812 3816
ind 152
mp 2198 234 2204
intro 3819
dne 3820
intro 3821
mp 3817 3818 3822
= 147 147
spec 3806 0 234
refl 147
law 3826
mp 3824 3825 3827
intro 3828
intro 3829
intro 3830
gen 3831
mp 3811 3823 3832
mp 153 3802 3833
intro 3834
nz 0
law 3836
+ 8 147
= 3838 1132
+ 0 9
= 3840 2
= 9 1
imp 3841 3842
+ 0 130
= 3844 16
imp 3845 748
all 3846
spec 49 147 234
spec 3847 1 3848
spec 3843 8 3849
= 1783 0
= 0 998
refl 1132
law 3853
subst 3852 1132 8 1134 3854
subst 2928 8 1132 3855 234
+ 54 16
= 0 2807
+ 892 8
= 3859 0
= 3234 192
= 28 45
spec 18 8 234
spec 3862 0 3863
refl 3653
law 3865
subst 3861 11 16 3864 3866
+ 892 0
+ 54 28
= 3868 3869
spec 3655 8 3656
spec 3870 0 3871
subst 3860 3653 3857 3867 3872
= 2807 16
spec 3862 54 3863
+ 20 54
= 0 3876
= 3876 0
s 998
= 3879 147
refl 3525
law 3881
subst 3880 1132 8 1134 3882
addS 8 1
law 3884
subst 3878 3525 9 3883 3885
refl 3521
law 3887
subst 3877 3521 9 3886 3888
subst 562 3521 766 3875 3889
refl 10
law 3891
subst 3874 9 766 3890 3892
subst 2928 3652 3857 3873 3893
subst 3858 10 3857 3894 3892
+ 8 192
+ 20 766
= 3897 0
+ 20 192
= 3899 3869
+ 96 11
+ 8 97
= 3901 3902
all 3903
spec 37 8 234
spec 3904 54 3905
spec 3900 0 3906
subst 3898 3653 3857 3867 3907
= 1783 28
refl 3838
law 3910
subst 3909 147 192 3536 3911
subst 3851 3896 3857 3908 3912
subst 3851 3857 10 3895 3913
subst 3851 10 1132 3856 3914
mp 3839 3850 3915
mp 3803 3837 3916
mp 83 234 3917
intro 3918
gen 3919
mp 141 234 3920
intro 3921
dne 3922
intro 3923
gen 3924
mp 144 3835 3925
intro 3926
spec 243 0 234
+ 240 8
= 3929 147
= 0 119
refl 28
law 3932
subst 3931 28 8 234 3933
subst 3609 8 28 3934 3611
= 3929 0
+ 54 45
s 28
s 119
= 0 3939
= 3939 0
+ 45 54
+ 8 96
+ 3943 54
= 3944 0
+ 0 892
= 3896 3653
spec 37 0 234
spec 36 54 3948
spec 3947 20 3949
+ 0 3876
+ 8 3661
= 3952 11
= 97 3544
spec 18 20 234
spec 3954 54 3955
refl 3951
law 3957
subst 3953 3876 892 3956 3958
+ 3943 0
= 3960 3902
spec 26 0 234
spec 25 20 3962
spec 3961 54 3963
subst 3945 3951 3946 3959 3964
subst 3945 3946 3937 3950 3965
s 45
= 0 3944
+ 45 1
s 3969
+ 3943 1
s 3971
= 3972 147
add0 45
law 3974
refl 3970
law 3976
subst 3973 3969 45 3975 3977
addS 45 1
law 3979
subst 3945 3970 3967 3978 3980
refl 3942
law 3982
subst 3968 3942 3967 3981 3983
= 3939 147
spec 3954 0 3955
refl 3938
law 3987
subst 3985 28 45 3986 3988
subst 3941 3967 3942 3984 3989
subst 3941 3942 3937 3966 3990
subst 3940 3938 3937 3991 3988
+ 531 8
= 3993 0
+ 54 119
= 3995 192
refl 3869
law 3997
subst 3996 28 45 3986 3998
= 3647 3621
spec 3655 20 3656
spec 4000 0 4001
subst 3994 3869 3937 3999 4002
= 3929 16
= 0 3661
= 3661 0
= 3667 147
refl 3879
law 4008
subst 4007 998 20 1000 4009
addS 20 1
law 4011
subst 4006 3879 130 4010 4012
refl 3876
law 4014
subst 4005 3876 130 4013 4015
subst 568 3876 892 3956 4016
refl 131
law 4018
subst 4004 130 892 4017 4019
subst 3936 3868 3937 4003 4020
subst 3936 3937 3938 3992 4021
subst 3930 28 8 3935 4022
mp 132 3928 4023
intro 4024
mp 245 234 4025
intro 4026
gen 4027
mp 91 234 4028
intro 4029
dne 4030
intro 4031
gen 4032
gen 4033
mp 138 3927 4034
intro 4035
+ 203 96
+ 4037 0
= 4038 117
imp 4039 83
all 4040
imp 4041 83
+ 202 111
+ 4043 0
= 4044 4037
imp 4045 83
all 4046
imp 4047 83
+ 4037 11
= 4049 117
spec 4046 11 234
+ 4043 21
= 4052 3544
= 0 203
= 0 2238
refl 1681
law 4056
subst 4055 1681 111 234 4057
refl 111
law 4059
subst 4054 111 1681 4058 4060
= 4052 2239
= 0 1669
refl 97
law 4064
subst 4063 97 20 234 4065
subst 3600 20 97 4066 3606
= 4052 0
+ 96 203
+ 8 4069
+ 0 4070
+ 1681 97
+ 2238 1669
= 0 4073
= 4073 0
+ 8 203
+ 4076 3544
+ 20 202
+ 8 111
+ 4078 4079
= 4080 0
+ 0 4069
+ 8 4082
spec 3904 0 3905
spec 35 4069 4084
+ 203 3544
+ 8 4086
+ 202 4079
+ 20 4088
= 4089 28
= 4088 0
+ 0 4037
+ 8 4043
= 4093 11
+ 0 202
= 2233 4095
spec 18 203 234
spec 4096 96 4097
refl 4092
law 4099
subst 4094 4037 4069 4098 4100
+ 3289 11
+ 8 3394
= 4102 4103
all 4104
spec 37 203 234
spec 4105 0 4106
spec 3445 96 4107
subst 4091 4092 4082 4101 4108
refl 4087
law 4110
subst 4090 4086 4082 4109 4111
+ 4078 0
+ 20 2233
= 4113 4114
+ 119 0
= 4116 3901
all 4117
spec 26 8 234
spec 4118 203 4119
spec 4115 3544 4120
subst 4081 4087 4083 4112 4121
subst 4081 4083 4071 4085 4122
+ 4076 97
+ 4078 1669
= 4125 4113
refl 4124
law 4127
subst 4126 97 3544 3626 4128
+ 0 1669
= 4073 4130
spec 4096 8 4097
refl 4072
law 4133
subst 4131 1681 4076 4132 4134
subst 4075 4124 4077 4129 4135
subst 4075 4077 4071 4123 4136
subst 4074 4072 4071 4137 4134
+ 4069 16
+ 111 202
+ 4140 1738
= 4141 0
+ 0 4076
+ 96 4143
+ 8 4078
+ 111 4145
= 4146 0
+ 96 4076
+ 0 4148
+ 111 4078
+ 8 4150
= 4151 11
+ 111 28
+ 20 112
= 4153 4154
spec 3636 8 3637
spec 4155 203 4156
refl 4149
law 4158
subst 4152 4148 4070 4157 4159
+ 111 11
+ 8 112
= 4161 4162
spec 3636 0 3637
spec 4163 4076 4164
subst 4147 4149 4071 4160 4165
+ 203 16
+ 96 4167
+ 202 1738
+ 111 4169
= 4170 112
= 4169 0
+ 0 1681
+ 8 2238
= 4174 11
refl 4173
law 4176
subst 4175 1681 4076 4132 4177
spec 3445 8 4107
subst 4172 4173 4143 4178 4179
refl 4168
law 4181
subst 4171 4167 4143 4180 4182
+ 4140 0
+ 111 2233
= 4184 4185
+ 1681 0
= 4187 3633
all 4188
spec 26 96 234
spec 4189 203 4190
spec 4186 16 4191
subst 4142 4168 4144 4183 4192
subst 4142 4144 4071 4166 4193
+ 4069 11
+ 4140 21
= 4196 4184
refl 4195
law 4198
subst 4197 11 16 3864 4199
+ 0 21
= 4052 4201
refl 4049
law 4203
subst 4202 4037 4069 4098 4204
subst 4068 4195 4139 4200 4205
subst 4068 4139 4071 4194 4206
subst 4068 4071 4072 4138 4207
subst 4062 97 20 4067 4208
subst 4053 1681 111 4061 4209
mp 4050 4051 4210
intro 4211
mp 4048 234 4212
intro 4213
gen 4214
mp 100 234 4215
intro 4216
dne 4217
mp 4042 234 4218
intro 4219
gen 4220
mp 115 234 4221
intro 4222
dne 4223
intro 4224
intro 4225
gen 4226
gen 4227
gen 4228
gen 4229
mp 129 4036 4230
intro 4231
= 112 20
imp 4233 83
all 4234
imp 4235 83
= 2220 96
imp 4237 83
all 4238
imp 4239 83
= 4161 20
spec 4238 11 234
+ 203 21
= 4243 0
= 4243 16
= 0 111
= 0 1579
refl 1669
law 4248
subst 4247 1669 96 234 4249
refl 96
law 4251
subst 4246 96 1669 4250 4252
+ 0 4079
+ 1669 0
+ 1579 8
= 0 4256
= 4256 0
+ 4079 0
+ 20 203
+ 4260 8
= 4261 0
+ 8 3469
spec 35 111 4084
+ 20 1681
= 4265 28
spec 3343 0 3344
refl 4162
law 4268
subst 4266 112 3469 4267 4269
+ 4260 0
+ 20 2220
= 4271 4272
spec 4118 111 4119
spec 4273 0 4274
subst 4262 4162 4263 4270 4275
subst 4262 4263 4254 4264 4276
= 4256 16
spec 3343 8 3344
refl 4255
law 4280
subst 4278 1669 4079 4279 4281
subst 4258 4259 4254 4277 4282
subst 4257 4255 4254 4283 4281
+ 111 16
+ 203 1738
= 4286 0
+ 8 1579
= 4288 11
refl 4130
law 4290
subst 4289 1669 4079 4279 4291
spec 3446 0 3447
spec 3635 8 4293
subst 4287 4130 4254 4292 4294
= 4243 2220
refl 4161
law 4297
subst 4296 11 16 3864 4298
subst 4244 4285 4254 4295 4299
subst 4244 4254 4255 4284 4300
subst 4245 1669 96 4253 4301
subst 4244 97 20 4067 4302
mp 4241 4242 4303
intro 4304
mp 4240 234 4305
intro 4306
gen 4307
mp 100 234 4308
intro 4309
dne 4310
mp 4236 234 4311
intro 4312
gen 4313
mp 100 234 4314
intro 4315
dne 4316
intro 4317
intro 4318
gen 4319
gen 4320
gen 4321
mp 110 4232 4322
intro 4323
= 1132 0
spec 90 1 234
= 998 0
subst 4327 8 0 234 1134
mp 4325 4326 4328
intro 4329
intro 4330
gen 4331
gen 4332
mp 95 4324 4333
intro 4334
spec 84 0 234
mp 6 4336 3504
intro 4337
gen 4338
mp 87 4335 4339
intro 4340
* 184 8
= 4342 0
* 0 21
* 8 184
= 4345 0
* 0 20
+ 4347 64
* 8 96
* 8 20
+ 4349 4350
= 4351 0
+ 70 64
+ 3303 4350
= 4354 3305
spec 66 0 234
spec 65 8 4356
refl 4353
law 4358
subst 4355 64 59 4357 4359
+ 0 4350
= 4351 4361
spec 65 20 4356
refl 4348
law 4364
subst 4362 4347 70 4363 4365
subst 4352 4353 77 4360 4366
* 8 97
+ 4349 59
= 4368 4369
spec 74 0 234
spec 73 20 4371
spec 4370 8 4372
subst 4346 4348 77 4367 4373
* 184 0
* 0 184
= 4375 4376
spec 66 21 234
spec 4377 0 4378
subst 4343 4344 77 4374 4379
gen 4380
gen 4381
gen 4382
mp 81 4341 4383
intro 4384
* 20 3838
* 20 147
+ 69 4387
= 4386 4388
imp 72 4389
all 4390
* 8 2
* 8 1
+ 59 4393
= 4392 4394
ind 72
* 20 1132
= 4397 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4401 4402
* 20 1
= 0 4404
mul0 8
law 4406
refl 4393
law 4408
subst 4405 4393 1 4407 4409
refl 4400
law 4411
subst 4403 1 4393 4410 4412
= 0 4401
add0 59
law 4415
subst 4414 4400 59 4416 4412
subst 4399 4400 4394 4413 4417
= 4397 70
refl 4392
law 4420
subst 4419 2 0 940 4421
subst 4398 59 4394 4418 4422
mp 4395 4396 4423
* 96 1783
= 4425 0
* 20 12
* 96 3162
= 4428 0
+ 68 20
* 96 21
+ 4431 96
= 4432 0
+ 71 20
* 96 20
+ 4435 3303
+ 4436 96
= 4437 0
+ 70 20
+ 69 4439
+ 3303 96
+ 4435 4441
+ 4435 0
= 4442 4443
* 96 9
= 0 4445
mulS 20 0
law 4447
refl 4387
law 4449
subst 4446 4387 4439 4448 4450
refl 4440
law 4452
subst 4444 4439 4387 4451 4453
+ 4436 0
+ 4435 3305
= 4455 4456
* 111 96
+ 4458 8
+ 4459 0
+ 4458 11
= 4460 4461
all 4462
spec 26 69 234
spec 4463 70 4464
spec 4457 20 4465
subst 4438 4440 4388 4454 4466
= 4432 3544
refl 4430
law 4469
subst 4468 68 71 234 4470
subst 4433 4434 4388 4467 4471
mulS 20 11
law 4473
subst 4429 4430 4388 4472 4474
* 96 0
= 4425 4476
addS 8 0
law 4478
refl 4386
law 4480
subst 4477 3838 12 4479 4481
subst 4426 4427 4388 4475 4482
intro 4483
gen 4484
mp 4391 4424 4485
gen 4486
gen 4487
mp 75 4385 4488
intro 4489
* 8 147
* 147 8
= 4491 4492
imp 65 4493
all 4494
* 0 1
= 4496 51
ind 65
= 4393 0
= 0 334
refl 51
law 4501
subst 4500 51 1 1022 4502
mul0 0
law 4504
subst 4499 1 51 4503 4505
mp 4497 4498 4506
* 20 9
= 4508 0
+ 59 8
+ 69 20
= 4511 0
+ 64 8
* 9 20
= 0 4514
spec 62 0 234
spec 61 8 4516
refl 4492
law 4518
subst 4515 4492 4513 4517 4519
= 4511 45
refl 4510
law 4522
subst 4521 59 64 234 4523
subst 4512 4513 4492 4520 4524
mulS 8 0
law 4526
subst 4509 4510 4492 4525 4527
intro 4528
gen 4529
mp 4495 4507 4530
gen 4531
mp 67 4490 4532
intro 4533
* 9 147
+ 4491 147
= 4535 4536
imp 61 4537
all 4538
* 147 1
+ 4496 1
= 4540 4541
ind 61
* 9 1
= 4544 0
+ 4393 1
= 0 4546
add0 4496
law 4548
refl 4541
law 4550
subst 4547 4541 4496 4549 4551
= 0 4393
refl 4496
law 4554
subst 4553 4496 1 4505 4555
subst 1989 4496 4541 4552 4556
mul0 147
law 4558
subst 4545 1 4541 4557 4559
mp 4542 4543 4560
* 130 9
= 4562 0
+ 58 9
* 130 8
+ 4565 130
= 4566 0
+ 60 9
+ 69 8
+ 4569 130
= 4570 0
+ 60 8
s 4572
+ 4569 20
s 4574
= 4575 0
+ 4510 0
s 4577
+ 4511 8
s 4579
= 4580 0
+ 4510 147
+ 4511 9
= 4583 3840
= 0 4508
refl 4491
law 4586
subst 4585 4491 4510 4527 4587
refl 4582
law 4589
subst 4584 4510 4491 4588 4590
= 0 4583
addS 4510 0
law 4593
subst 4592 4582 4578 4594 4590
subst 4581 4582 4536 4591 4595
= 4575 147
+ 4569 0
+ 4402 8
= 4598 4599
+ 4435 8
+ 4601 0
+ 4443 8
= 4602 4603
all 4604
spec 32 59 234
spec 4605 0 4606
spec 4600 8 4607
refl 4573
law 4609
subst 4597 4572 4577 4608 4610
subst 4576 4578 4536 4596 4611
addS 60 8
law 4613
subst 4571 4573 4536 4612 4614
= 4566 3844
refl 4564
law 4617
subst 4616 58 60 234 4618
subst 4567 4568 4536 4615 4619
mulS 9 0
law 4621
subst 4563 4564 4536 4620 4622
intro 4623
gen 4624
mp 4539 4561 4625
gen 4626
mp 63 4534 4627
intro 4628
* 54 147
= 4630 147
imp 56 4631
all 4632
* 54 1
= 4634 1
ind 56
mul0 54
law 4637
mp 4635 4636 4638
* 54 9
= 4640 0
+ 326 54
= 4642 0
s 708
+ 326 1
s 4645
= 4646 0
s 55
s 326
= 4649 147
refl 4648
law 4651
subst 4650 55 0 234 4652
= 4646 147
add0 55
law 4655
refl 4644
law 4657
subst 4654 708 55 4656 4658
subst 4647 4648 147 4653 4659
addS 55 1
law 4661
subst 4643 4644 147 4660 4662
mulS 54 0
law 4664
subst 4641 514 147 4663 4665
intro 4666
gen 4667
mp 4633 4639 4668
mp 57 4629 4669
intro 4670
* 1 147
= 4672 1
imp 52 4673
all 4674
* 1 1
= 4676 1
ind 52
mul0 1
law 4679
mp 4677 4678 4680
* 1 9
= 4682 0
+ 334 1
= 4684 0
add0 51
law 4686
subst 4685 51 1 234 4687
mulS 1 0
law 4689
subst 4683 853 1 4688 4690
intro 4691
gen 4692
mp 4675 4681 4693
mp 53 4671 4694
intro 4695
= 97 28
= 96 20
imp 4697 4698
= 112 11
imp 4700 1573
all 4701
spec 43 20 234
spec 4702 8 4703
spec 4699 0 4704
= 119 0
= 3943 0
spec 17 8 3519
subst 4707 16 11 4708 234
subst 4706 45 11 4709 3986
mp 39 4705 4710
intro 4711
gen 4712
gen 4713
gen 4714
mp 50 4696 4715
intro 4716
+ 20 147
= 4718 3838
imp 4719 40
imp 41 4720
all 4721
= 1132 2
imp 4723 88
ind 41
subst 4327 2 0 940 234
subst 183 1132 0 4726 3855
intro 4727
mp 4724 4725 4728
= 3938 12
inj 28 11
law 4731
+ 96 9
= 4733 0
subst 4734 3838 12 4479 234
= 0 4733
addS 20 0
law 4737
refl 4718
law 4739
subst 4736 4718 3938 4738 4740
subst 3941 4718 12 4735 4741
mp 4730 4732 4742
mp 39 234 4743
intro 4744
intro 4745
gen 4746
mp 4722 4729 4747
gen 4748
gen 4749
mp 44 4717 4750
intro 4751
+ 96 21
= 4753 0
+ 1738 0
+ 1731 0
+ 20 97
= 4756 4757
spec 4118 20 4119
spec 4758 0 4759
= 261 16
spec 3954 8 3955
refl 22
law 4763
subst 4761 21 1738 4762 4764
subst 1342 4755 34 4760 4765
= 0 261
+ 184 0
+ 96 28
= 4768 4769
= 4255 4161
all 4771
spec 26 20 234
spec 4772 8 4773
spec 4770 0 4774
subst 4767 22 23 4775 4764
subst 4754 22 34 4766 4776
gen 4777
gen 4778
gen 4779
mp 38 4752 4780
intro 4781
+ 20 16
+ 119 20
= 0 4784
spec 4772 0 4773
spec 4117 8 4786
refl 29
law 4788
subst 4785 29 4783 4787 4789
= 4753 97
refl 23
law 4792
subst 4791 11 16 3864 4793
subst 4754 4783 29 4790 4794
subst 1342 23 29 4795 4775
gen 4796
gen 4797
gen 4798
mp 33 4782 4799
intro 4800
+ 21 147
+ 20 3838
= 4802 4803
imp 24 4804
all 4805
+ 11 1
+ 8 2
= 4807 4808
ind 24
+ 21 1
= 4811 0
= 21 28
= 0 1132
refl 2
law 4815
subst 4814 2 0 940 4816
refl 11
law 4818
subst 4813 0 2 4817 4819
add0 11
law 4821
subst 4812 11 4808 4820 4822
mp 4809 4810 4823
+ 184 9
= 4825 0
s 23
s 4753
= 4828 0
+ 20 12
+ 96 3162
= 4831 97
= 0 1783
subst 4833 3838 12 4479 3911
refl 4830
law 4835
subst 4832 12 3838 4834 4836
= 0 4831
addS 20 11
law 4839
subst 4838 4830 4827 4840 4836
subst 4829 4830 4803 4837 4841
= 262 147
refl 317
law 4844
subst 4843 22 23 234 4845
subst 1275 4827 4803 4842 4846
addS 21 0
law 4848
subst 4826 317 4803 4847 4849
intro 4850
gen 4851
mp 4806 4824 4852
gen 4853
gen 4854
mp 27 4801 4855
intro 4856
+ 147 8
= 3838 4858
imp 17 4859
all 4860
= 2 5
ind 17
= 0 1126
refl 5
law 4865
subst 4864 5 0 3504 4866
subst 4325 0 5 4867 940
mp 4862 4863 4868
= 3162 0
s 16
= 0 3161
spec 14 0 234
spec 13 8 4873
refl 4858
law 4875
subst 4872 4858 4871 4874 4876
= 3162 147
refl 12
law 4879
subst 4878 11 16 234 4880
subst 4870 4871 4858 4877 4881
subst 3851 12 4858 4882 4479
intro 4883
gen 4884
mp 4861 4869 4885
gen 4886
mp 19 4857 4887
intro 4888
+ 9 147
s 3838
= 4890 4891
imp 13 4892
all 4893
+ 147 1
= 4895 3524
ind 13
+ 9 1
= 4898 0
subst 3805 0 2 4817 3827
add0 147
law 4901
subst 4899 147 3524 4900 4902
mp 4896 4897 4903
+ 130 9
= 4905 0
s 10
s 2807
= 4908 0
s 12
s 3162
= 4911 147
refl 4910
law 4913
subst 4912 12 3838 4834 4914
= 4908 147
refl 4907
law 4917
subst 4916 10 12 234 4918
subst 4909 4910 4891 4915 4919
addS 9 0
law 4921
subst 4906 4907 4891 4920 4922
intro 4923
gen 4924
mp 4894 4904 4925
gen 4926
mp 15 4889 4927
intro 4928
+ 1 147
= 4930 147
imp 6 4931
all 4932
ind 6
mp 652 4934 946
+ 1 9
= 4936 0
s 5
s 1126
= 4939 147
refl 4938
law 4941
subst 4940 5 0 234 4942
addS 1 0
law 4944
subst 4937 4938 147 4943 4945
intro 4946
gen 4947
mp 4933 4935 4948
mp 7 4929 4949
intro 4950
gen 940
mp 4 4951 4952"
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
