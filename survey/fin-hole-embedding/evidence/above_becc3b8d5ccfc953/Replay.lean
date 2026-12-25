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
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n1
= 2 11
imp 10 12
+ 5 2
= 14 0
imp 15 7
all 16
imp 17 7
s 11
= 2 19
imp 18 20
imp 21 7
imp 13 22
imp 23 7
imp 24 21
all 25
all 26
all 27"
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
= 131 224
imp 225 83
all 226
imp 227 83
= 0 8
imp 228 229
+ 224 0
= 231 20
imp 232 83
all 233
imp 234 83
= 0 9
imp 235 236
hyp
intro 238
imp 228 83
= 231 8
imp 241 83
all 242
imp 243 83
imp 244 83
= 11 96
imp 246 83
all 247
imp 248 83
imp 245 249
spec 180 8 238
spec 250 130 251
+ 20 224
s 253
+ 254 0
= 255 253
imp 256 83
all 257
imp 258 83
+ 8 130
spec 143 260 238
+ 224 130
+ 262 0
= 263 253
imp 264 83
all 265
imp 266 83
= 255 262
imp 268 83
all 269
imp 270 83
s 111
+ 96 272
s 273
+ 274 0
+ 272 224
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
s 203
+ 111 292
s 293
+ 294 0
= 295 20
imp 296 83
all 297
imp 298 83
= 295 8
imp 300 83
all 301
imp 302 83
imp 92 303
imp 299 304
all 305
+ 130 9
s 260
spec 109 308 238
spec 306 307 309
spec 291 260 310
+ 308 1
= 312 307
spec 269 1 238
+ 254 1
= 315 0
* 54 8
* 54 20
s 54
+ 318 319
+ 317 320
+ 51 321
= 0 262
= 262 0
* 1 8
+ 318 54
+ 325 326
+ 51 327
+ 195 54
+ 317 329
+ 51 330
+ 328 331
+ 327 330
= 333 321
+ 1 1
= 335 1
* 54 96
+ 337 54
+ 195 338
* 1 96
+ 340 54
+ 318 341
+ 339 342
+ 337 319
+ 318 344
= 343 345
+ 51 339
+ 51 342
+ 347 348
+ 51 345
= 349 350
imp 346 351
imp 336 352
* 54 111
+ 354 54
+ 340 355
* 1 111
+ 357 54
+ 337 358
+ 356 359
= 360 8
+ 51 356
+ 51 359
+ 362 363
+ 51 8
= 364 365
imp 361 366
imp 336 367
all 368
= 335 20
* 54 203
+ 371 54
+ 357 372
* 1 203
+ 374 54
+ 354 375
+ 373 376
= 377 8
+ 51 373
+ 51 376
+ 379 380
= 381 213
imp 378 382
imp 370 383
all 384
all 385
* 54 202
+ 387 54
+ 374 388
+ 389 96
= 390 8
+ 51 389
+ 51 96
+ 392 393
= 394 213
imp 391 395
imp 370 396
all 397
all 398
all 399
+ 51 111
+ 401 393
= 402 213
imp 207 403
imp 370 404
all 405
all 406
all 407
all 408
+ 1 203
= 410 20
+ 401 211
= 412 213
imp 207 413
imp 411 414
all 415
all 416
all 417
all 418
all 419
spec 222 1 238
spec 420 1 421
spec 409 327 422
spec 400 330 423
spec 386 1 424
spec 369 321 425
spec 353 0 426
spec 3 1 238
mp 336 427 428
+ 326 329
= 430 320
+ 1 54
= 432 54
+ 338 341
= 434 344
+ 51 338
+ 55 341
+ 436 437
+ 55 344
= 438 439
imp 435 440
imp 433 441
+ 355 358
= 443 8
+ 51 355
+ 55 358
+ 445 446
+ 55 8
= 447 448
imp 444 449
imp 433 450
all 451
= 432 20
+ 372 375
= 454 8
+ 51 372
+ 55 375
+ 456 457
= 458 213
imp 455 459
imp 453 460
all 461
all 462
+ 388 96
= 464 8
+ 51 388
+ 55 96
+ 466 467
= 468 213
imp 465 469
imp 453 470
all 471
all 472
all 473
+ 401 467
= 475 213
imp 207 476
imp 453 477
all 478
all 479
all 480
all 481
spec 420 54 421
spec 482 326 483
spec 474 329 484
spec 463 54 485
spec 452 320 486
spec 442 8 487
spec 6 54 238
mp 433 488 489
+ 54 54
= 491 319
+ 54 1
= 493 54
+ 55 54
+ 51 54
+ 495 496
+ 55 319
= 497 498
imp 492 499
imp 494 500
= 491 8
= 497 448
imp 502 503
imp 494 504
all 505
= 493 20
= 497 213
imp 502 508
imp 507 509
all 510
all 511
+ 54 96
= 513 8
+ 495 393
= 515 213
imp 514 516
imp 507 517
all 518
all 519
all 520
+ 55 111
+ 522 393
= 523 213
imp 207 524
imp 507 525
all 526
all 527
all 528
all 529
+ 54 203
= 531 20
+ 522 211
= 533 213
imp 207 534
imp 532 535
all 536
all 537
all 538
all 539
all 540
spec 222 54 238
spec 541 1 542
spec 530 54 543
spec 521 54 544
spec 512 54 545
spec 506 319 546
spec 501 20 547
spec 3 54 238
mp 494 548 549
= 491 0
s 493
= 552 147
refl 552
law 554
subst 553 493 54 549 555
addS 54 1
law 557
subst 551 552 319 556 558
mp 492 550 559
mp 431 490 560
mp 334 429 561
= 9 331
= 130 328
+ 325 339
= 224 565
= 130 0
+ 565 0
= 262 568
imp 567 569
imp 566 570
= 272 8
= 224 0
= 276 11
imp 573 574
imp 572 575
all 576
= 292 8
+ 292 20
= 579 11
imp 183 580
imp 578 581
all 582
all 583
spec 190 130 238
spec 584 9 585
spec 577 328 586
spec 571 331 587
+ 54 20
= 513 0
+ 325 329
+ 51 591
+ 318 1
+ 325 593
+ 51 594
+ 592 595
+ 591 594
= 597 327
+ 195 341
+ 337 1
+ 195 600
+ 599 601
= 602 339
+ 51 599
+ 51 601
+ 604 605
= 606 347
imp 603 607
imp 336 608
+ 340 358
+ 354 1
+ 340 611
+ 610 612
= 613 8
+ 51 610
+ 51 612
+ 615 616
= 617 365
imp 614 618
imp 336 619
all 620
+ 357 375
+ 371 1
+ 357 623
+ 622 624
= 625 8
+ 51 622
+ 51 624
+ 627 628
= 629 213
imp 626 630
imp 370 631
all 632
all 633
* 1 202
+ 635 54
+ 374 636
+ 637 96
= 638 8
+ 51 637
+ 640 393
= 641 213
imp 639 642
imp 370 643
all 644
all 645
all 646
spec 409 591 422
spec 647 594 648
spec 634 1 649
spec 621 327 650
spec 609 0 651
mp 336 652 428
+ 329 593
= 654 326
+ 341 600
= 656 338
+ 51 341
+ 51 600
+ 658 659
= 660 436
imp 657 661
imp 336 662
+ 358 611
= 664 8
+ 51 358
+ 51 611
+ 666 667
= 668 365
imp 665 669
imp 336 670
all 671
+ 375 623
= 673 8
+ 51 375
+ 51 623
+ 675 676
= 677 213
imp 674 678
imp 370 679
all 680
all 681
+ 636 96
= 683 8
+ 51 636
+ 685 393
= 686 213
imp 684 687
imp 370 688
all 689
all 690
all 691
spec 409 329 422
spec 692 593 693
spec 682 1 694
spec 672 326 695
spec 663 8 696
mp 336 697 428
+ 55 1
+ 496 699
= 700 495
imp 494 701
imp 433 702
= 493 8
= 700 448
imp 704 705
imp 433 706
all 707
= 700 213
imp 704 709
imp 453 710
all 711
all 712
+ 496 467
= 714 213
imp 514 715
imp 453 716
all 717
all 718
all 719
spec 482 54 483
spec 720 1 721
spec 713 54 722
spec 708 54 723
spec 703 20 724
mp 433 725 489
mp 494 726 549
mp 655 698 727
mp 598 653 728
= 20 595
= 54 592
+ 325 599
= 54 732
= 96 0
+ 732 0
= 513 735
imp 734 736
imp 733 737
= 54 8
= 111 0
+ 54 111
= 741 11
imp 740 742
imp 739 743
all 744
= 589 11
imp 183 746
imp 739 747
all 748
all 749
spec 190 54 238
spec 750 20 751
spec 745 592 752
spec 738 595 753
= 54 591
= 54 0
+ 325 0
= 54 757
imp 756 758
spec 200 0 238
spec 199 54 760
spec 759 591 761
= 54 329
= 54 196
imp 756 764
+ 340 0
= 8 766
imp 88 767
all 768
spec 200 8 238
spec 769 54 770
spec 765 329 771
= 54 54
= 54 766
imp 756 774
+ 357 0
= 8 776
imp 88 777
all 778
spec 200 20 238
spec 779 54 780
spec 775 54 781
refl 54
law 783
mp 773 782 784
mp 763 772 785
mp 755 762 786
mp 731 754 787
+ 325 601
= 0 789
= 789 0
+ 1 20
spec 6 20 238
+ 1 594
+ 1 601
= 795 5
= 601 0
+ 1 593
+ 1 600
= 799 5
= 600 0
+ 20 1
add0 20
law 803
= 600 2
spec 56 20 238
refl 593
law 807
subst 805 318 20 806 808
subst 801 802 20 804 809
refl 798
law 811
subst 800 593 20 810 812
+ 0 600
= 601 814
spec 52 8 238
refl 594
law 817
subst 815 325 1 816 818
subst 797 798 792 813 819
subst 797 792 20 793 820
refl 794
law 822
subst 796 594 20 821 823
+ 0 601
= 789 825
spec 52 0 238
refl 595
law 828
subst 826 51 1 827 829
subst 791 794 792 824 830
subst 791 792 20 793 831
subst 790 595 20 832 829
mp 730 788 833
subst 590 596 328 729 834
spec 193 20 238
subst 573 589 328 835 836
mp 564 588 837
+ 54 8
= 589 0
+ 195 1
+ 317 841
+ 51 842
+ 592 843
+ 591 842
= 845 330
+ 340 1
+ 318 847
+ 599 848
= 849 342
+ 51 848
+ 604 851
= 852 348
imp 850 853
imp 336 854
+ 357 1
+ 337 856
+ 610 857
= 858 8
+ 51 857
+ 615 860
= 861 365
imp 859 862
imp 336 863
all 864
+ 374 1
+ 354 866
+ 622 867
= 868 8
+ 51 867
+ 627 870
= 871 213
imp 869 872
imp 370 873
all 874
all 875
spec 647 842 648
spec 876 1 877
spec 865 330 878
spec 855 0 879
mp 336 880 428
+ 329 841
= 882 329
+ 341 847
= 884 341
+ 55 847
+ 658 886
= 887 437
imp 885 888
imp 433 889
+ 358 856
= 891 8
+ 55 856
+ 666 893
= 894 448
imp 892 895
imp 433 896
all 897
+ 375 866
= 899 8
+ 55 866
+ 675 901
= 902 213
imp 900 903
imp 453 904
all 905
all 906
+ 685 467
= 908 213
imp 684 909
imp 453 910
all 911
all 912
all 913
spec 482 329 483
spec 914 841 915
spec 907 54 916
spec 898 329 917
spec 890 8 918
mp 433 919 489
+ 51 1
+ 496 921
= 922 496
imp 494 923
imp 336 924
= 922 365
imp 704 926
imp 336 927
all 928
= 922 213
imp 704 930
imp 370 931
all 932
all 933
+ 496 393
= 935 213
imp 514 936
imp 370 937
all 938
all 939
all 940
spec 409 54 422
spec 941 1 942
spec 934 1 943
spec 929 54 944
spec 925 20 945
mp 336 946 428
mp 494 947 549
mp 883 920 948
mp 846 881 949
= 8 843
= 589 735
imp 183 952
imp 733 953
= 513 11
imp 734 955
imp 739 956
all 957
spec 750 8 751
spec 958 592 959
spec 954 843 960
mp 731 961 787
+ 325 848
= 0 963
= 963 0
+ 1 8
spec 6 8 238
+ 1 842
+ 1 848
= 969 5
= 848 0
+ 8 1
add0 8
law 973
+ 8 841
+ 20 847
= 976 28
= 847 0
add0 1
law 979
= 847 2
spec 52 20 238
refl 841
law 983
subst 981 195 1 982 984
subst 978 335 1 980 985
refl 975
law 987
subst 977 841 1 986 988
+ 0 847
= 848 990
spec 56 8 238
refl 842
law 993
subst 991 317 8 992 994
subst 971 975 972 989 995
subst 971 972 8 974 996
refl 968
law 998
subst 970 842 8 997 999
+ 0 848
= 963 1001
refl 843
law 1003
subst 1002 51 1 827 1004
subst 965 968 966 1000 1005
subst 965 966 8 967 1006
subst 964 843 8 1007 1004
mp 951 962 1008
subst 840 844 331 950 1009
spec 193 8 238
subst 567 839 331 1010 1011
mp 563 838 1012
subst 324 332 322 562 1013
refl 307
law 1015
subst 323 307 322 1014 1016
+ 325 841
+ 51 1018
+ 322 1019
+ 321 1018
= 1021 321
+ 195 847
+ 345 1023
= 1024 345
+ 51 1023
+ 350 1026
= 1027 350
imp 1025 1028
imp 336 1029
+ 354 319
+ 337 1031
+ 340 856
+ 1032 1033
= 1034 8
+ 51 1032
+ 51 1033
+ 1036 1037
= 1038 365
imp 1035 1039
imp 336 1040
all 1041
+ 371 319
+ 354 1043
+ 357 866
+ 1044 1045
= 1046 8
+ 51 1044
+ 51 1045
+ 1048 1049
= 1050 213
imp 1047 1051
imp 370 1052
all 1053
all 1054
+ 387 319
+ 371 1056
+ 1057 96
= 1058 8
+ 51 1057
+ 1060 393
= 1061 213
imp 1059 1062
imp 370 1063
all 1064
all 1065
all 1066
spec 409 321 422
spec 1067 1018 1068
spec 1055 1 1069
spec 1042 321 1070
spec 1030 0 1071
mp 336 1072 428
+ 320 841
= 1074 320
+ 344 847
= 1076 344
+ 51 847
+ 439 1078
= 1079 439
imp 1077 1080
imp 494 1081
+ 1031 856
= 1083 8
+ 55 1031
+ 51 856
+ 1085 1086
= 1087 448
imp 1084 1088
imp 494 1089
all 1090
+ 1043 866
= 1092 8
+ 55 1043
+ 51 866
+ 1094 1095
= 1096 213
imp 1093 1097
imp 507 1098
all 1099
all 1100
+ 1056 96
= 1102 8
+ 55 1056
+ 1104 393
= 1105 213
imp 1103 1106
imp 507 1107
all 1108
all 1109
all 1110
spec 530 320 543
spec 1111 841 1112
spec 1101 54 1113
spec 1091 320 1114
spec 1082 8 1115
mp 494 1116 549
+ 319 1
= 1118 319
+ 498 921
= 1120 498
imp 1119 1121
imp 494 1122
= 1118 8
= 1120 448
imp 1124 1125
imp 494 1126
all 1127
= 1120 213
imp 1124 1129
imp 507 1130
all 1131
all 1132
+ 319 96
= 1134 8
+ 498 393
= 1136 213
imp 1135 1137
imp 507 1138
all 1139
all 1140
all 1141
spec 530 319 543
spec 1142 1 1143
spec 1133 54 1144
spec 1128 319 1145
spec 1123 20 1146
mp 494 1147 549
spec 3 319 238
mp 1119 1148 1149
mp 1075 1117 1150
mp 1022 1073 1151
= 1 1019
= 308 322
+ 325 345
= 254 1155
= 1 0
+ 1155 0
= 315 1158
imp 1157 1159
imp 1156 1160
= 274 8
+ 274 1
= 1163 11
imp 1157 1164
imp 1162 1165
all 1166
= 294 8
+ 294 20
= 1169 11
imp 183 1170
imp 1168 1171
all 1172
all 1173
spec 190 308 238
spec 1174 1 1175
spec 1167 322 1176
spec 1161 1019 1177
= 254 0
+ 54 260
+ 54 253
= 1181 0
+ 317 326
+ 51 1183
+ 592 1184
+ 591 1183
= 1186 321
+ 318 338
+ 599 1188
= 1189 345
+ 51 1188
+ 604 1191
= 1192 350
imp 1190 1193
imp 336 1194
+ 337 355
+ 610 1196
= 1197 8
+ 51 1196
+ 615 1199
= 1200 365
imp 1198 1201
imp 336 1202
all 1203
+ 354 372
+ 622 1205
= 1206 8
+ 51 1205
+ 627 1208
= 1209 213
imp 1207 1210
imp 370 1211
all 1212
all 1213
spec 647 1183 648
spec 1214 1 1215
spec 1204 321 1216
spec 1195 0 1217
mp 336 1218 428
+ 329 326
= 1220 320
+ 341 338
= 1222 344
+ 55 338
+ 658 1224
= 1225 439
imp 1223 1226
imp 433 1227
+ 358 355
= 1229 8
+ 55 355
+ 666 1231
= 1232 448
imp 1230 1233
imp 433 1234
all 1235
+ 375 372
= 1237 8
+ 55 372
+ 675 1239
= 1240 213
imp 1238 1241
imp 453 1242
all 1243
all 1244
spec 914 326 915
spec 1245 54 1246
spec 1236 320 1247
spec 1228 8 1248
mp 433 1249 489
+ 496 495
= 1251 498
imp 492 1252
imp 433 1253
= 1251 448
imp 502 1255
imp 433 1256
all 1257
= 1251 213
imp 502 1259
imp 453 1260
all 1261
all 1262
spec 720 54 721
spec 1263 54 1264
spec 1258 319 1265
spec 1254 20 1266
mp 433 1267 489
mp 492 1268 559
mp 1221 1250 1269
mp 1187 1219 1270
= 260 1184
= 253 0
= 1181 735
imp 1273 1274
imp 733 1275
= 273 0
+ 54 273
= 1278 11
imp 1277 1279
imp 739 1280
all 1281
spec 750 260 751
spec 1282 592 1283
spec 1276 1184 1284
mp 731 1285 787
+ 843 328
+ 842 327
= 1288 1183
+ 848 339
= 1290 1188
+ 851 347
= 1292 1191
imp 1291 1293
imp 336 1294
+ 857 356
= 1296 8
+ 860 362
= 1298 365
imp 1297 1299
imp 336 1300
all 1301
+ 867 373
= 1303 8
+ 870 379
= 1305 213
imp 1304 1306
imp 370 1307
all 1308
all 1309
+ 635 1
+ 371 1311
+ 1312 96
= 1313 8
+ 51 1312
+ 1315 393
= 1316 213
imp 1314 1317
imp 370 1318
all 1319
all 1320
all 1321
spec 409 842 422
spec 1322 327 1323
spec 1310 1 1324
spec 1302 1183 1325
spec 1295 0 1326
mp 336 1327 428
+ 841 326
= 1329 326
+ 847 338
= 1331 338
+ 886 436
= 1333 1224
imp 1332 1334
imp 494 1335
+ 856 355
= 1337 8
+ 893 445
= 1339 448
imp 1338 1340
imp 494 1341
all 1342
+ 866 372
= 1344 8
+ 901 456
= 1346 213
imp 1345 1347
imp 507 1348
all 1349
all 1350
+ 1311 96
= 1352 8
+ 55 1311
+ 1354 393
= 1355 213
imp 1353 1356
imp 507 1357
all 1358
all 1359
all 1360
spec 530 841 543
spec 1361 326 1362
spec 1351 54 1363
spec 1343 326 1364
spec 1336 8 1365
mp 494 1366 549
+ 921 495
= 1368 495
imp 433 1369
imp 433 1370
= 432 8
= 1368 448
imp 1372 1373
imp 433 1374
all 1375
= 1368 213
imp 1372 1377
imp 453 1378
all 1379
all 1380
+ 1 96
= 1382 8
+ 921 467
= 1384 213
imp 1383 1385
imp 453 1386
all 1387
all 1388
all 1389
spec 482 1 483
spec 1390 54 1391
spec 1381 54 1392
spec 1376 54 1393
spec 1371 20 1394
mp 433 1395 489
mp 433 1396 489
mp 1330 1367 1397
mp 1289 1328 1398
= 20 963
+ 963 0
= 253 1401
imp 573 1402
imp 1400 1403
= 272 0
= 273 11
imp 1405 1406
imp 182 1407
all 1408
= 111 8
= 117 11
imp 183 1411
imp 1410 1412
all 1413
all 1414
spec 190 8 238
spec 1415 130 1416
spec 1409 843 1417
spec 1404 328 1418
mp 951 1419 1008
mp 564 1420 837
subst 1273 1287 1184 1399 1421
mp 1272 1286 1422
subst 1182 1185 322 1271 1423
spec 193 260 238
subst 1179 1180 322 1424 1425
mp 1154 1178 1426
= 1 1018
= 1 757
imp 1157 1429
spec 199 1 760
spec 1430 1018 1431
= 1 841
= 1 196
imp 1157 1434
spec 769 1 770
spec 1435 841 1436
= 1 1
= 1 766
imp 1157 1439
spec 779 1 780
spec 1440 1 1441
refl 1
law 1443
mp 1438 1442 1444
mp 1433 1437 1445
mp 1428 1432 1446
mp 1153 1427 1447
subst 316 1020 322 1152 1448
subst 316 322 307 1017 1449
mp 313 314 1450
intro 1451
mp 271 311 1452
+ 272 0
= 1454 96
imp 1455 83
all 1456
imp 1457 83
= 281 119
imp 1459 83
all 1460
imp 1461 83
imp 244 1462
imp 1458 1463
+ 292 0
= 1465 111
imp 1466 83
all 1467
imp 1468 83
+ 579 0
+ 111 8
= 1470 1471
imp 1472 83
all 1473
imp 1474 83
imp 92 1475
imp 1469 1476
all 1477
s 202
+ 1479 0
= 1480 96
imp 1481 83
all 1482
imp 1483 83
+ 1479 20
+ 1485 0
= 1486 119
imp 1487 83
all 1488
imp 1489 83
imp 92 1490
imp 1484 1491
all 1492
all 1493
spec 128 130 238
spec 1494 8 1495
spec 1478 9 1496
spec 1464 130 1497
mp 235 1498 238
mp 228 1499 238
mp 267 1453 1500
mp 259 261 1501
intro 1502
mp 240 252 1503
mp 235 238 1504
mp 236 239 1505
intro 1506
imp 237 83
imp 230 1508
mp 237 238 238
intro 1510
intro 1511
mp 1509 238 1512
intro 1513
dne 1514
mp 237 1507 1515
intro 1516
mp 230 238 238
intro 1518
intro 1519
mp 1509 238 1520
intro 1521
dne 1522
mp 230 1517 1523
intro 1524
intro 1525
gen 1526
gen 1527
gen 1528
intro 1529
v n7
* 1531 8
+ 1532 203
* 202 8
+ 1534 111
+ 1533 1535
= 1536 0
* 204 0
+ 1538 206
+ 1531 202
* 1540 8
+ 203 111
+ 1541 1542
= 1543 0
+ 70 206
* 96 8
+ 1546 1542
+ 1546 0
= 1547 1548
refl 1545
law 1550
subst 1549 206 8 238 1551
+ 64 1542
= 1543 1553
refl 1539
law 1555
subst 1554 204 20 238 1556
subst 1544 1545 213 1552 1557
* 0 203
* 0 202
+ 96 111
+ 1560 1561
+ 1559 1562
= 0 1543
+ 1559 1560
+ 1565 1561
* 8 202
* 8 1531
+ 1567 1568
+ 1569 0
+ 1568 0
+ 1567 1571
= 1570 1572
* 20 1531
+ 1574 8
+ 1575 0
+ 1574 11
= 1576 1577
all 1578
spec 26 1559 238
spec 1579 1560 1580
spec 1573 1561 1581
+ 1565 206
+ 1569 1542
= 1584 1570
+ 203 0
+ 0 203
= 1586 1587
spec 18 111 238
spec 1588 96 1589
refl 1583
law 1591
subst 1585 206 1561 1590 1592
+ 0 1542
= 1543 1594
= 1541 0
+ 203 202
* 1597 0
+ 202 1531
* 1599 8
= 1600 0
+ 210 208
+ 1534 1532
= 1603 0
+ 1559 208
+ 1567 1532
+ 1567 0
= 1606 1607
* 1531 0
* 0 1531
= 1609 1610
spec 66 202 238
spec 1611 0 1612
refl 1605
law 1614
subst 1608 208 1560 1613 1615
+ 0 1532
= 1603 1617
= 208 1560
spec 66 203 238
spec 1619 0 1620
refl 1602
law 1622
subst 1618 210 1559 1621 1623
subst 1604 1605 1565 1616 1624
* 1599 0
+ 208 1609
= 1626 1627
+ 1531 8
* 1629 0
+ 1609 59
= 1630 1631
all 1632
spec 80 203 238
spec 1633 202 1634
spec 1628 0 1635
subst 1601 1602 1565 1625 1636
= 1541 64
+ 1531 0
+ 0 1531
= 1639 1640
spec 18 202 238
spec 1641 203 1642
refl 1538
law 1644
subst 1638 204 1597 1643 1645
subst 1596 1598 1565 1637 1646
subst 1595 1538 1565 1647 1556
subst 1544 1583 1566 1593 1648
subst 1544 1566 1563 1582 1649
subst 1564 1539 1563 1650 1556
+ 1560 111
+ 1559 96
+ 1652 1653
+ 1568 203
+ 1567 111
+ 1655 1656
= 1657 0
+ 1559 1561
+ 1560 1659
+ 1568 1607
= 1661 1572
v n8
* 20 1663
+ 1664 11
+ 1664 0
+ 8 1666
= 1665 1667
all 1668
spec 37 1560 238
spec 1669 1559 1670
spec 1662 1561 1671
+ 111 1653
+ 1560 1673
+ 203 1656
+ 1568 1675
= 1676 1571
= 1675 0
+ 1559 206
+ 1567 1542
= 1680 1607
refl 1679
law 1682
subst 1681 206 1561 1590 1683
+ 203 1607
+ 1567 1586
= 1685 1686
+ 202 11
+ 202 0
+ 8 1689
= 1688 1690
all 1691
spec 37 111 238
spec 1692 1559 1693
spec 1687 96 1694
subst 1678 1679 1659 1684 1695
refl 1674
law 1697
subst 1677 1673 1659 1696 1698
+ 1655 0
+ 1568 1586
= 1700 1701
+ 1664 8
+ 1703 0
= 1704 1665
all 1705
spec 26 1560 238
spec 1706 111 1707
spec 1702 1653 1708
subst 1658 1674 1660 1699 1709
subst 1658 1660 1563 1672 1710
+ 1652 211
+ 1655 1535
= 1713 1700
+ 0 111
= 1535 1715
refl 211
law 1717
subst 1716 210 1559 1621 1718
refl 1712
law 1720
subst 1714 211 1653 1719 1721
+ 0 1535
= 1536 1723
= 1533 1587
refl 209
law 1726
subst 1725 208 1560 1613 1727
refl 212
law 1729
subst 1724 209 1652 1728 1730
subst 1537 1712 1654 1722 1731
subst 1537 1654 1563 1711 1732
subst 1537 1563 1539 1651 1733
subst 1537 1539 213 1558 1734
intro 1735
intro 1736
gen 1737
gen 1738
gen 1739
gen 1740
gen 1741
gen 1742
gen 1743
mp 223 1530 1744
intro 1745
+ 340 8
= 0 1747
= 1747 0
spec 6 0 238
= 1747 16
refl 196
law 1752
subst 1751 195 1 982 1753
subst 1749 5 0 1750 1754
subst 1748 196 0 1755 1753
subst 183 0 196 1756 238
intro 1757
gen 1758
gen 1759
gen 1760
mp 201 1746 1761
intro 1762
= 9 0
+ 0 54
spec 18 0 238
spec 17 54 1766
+ 8 54
= 0 1768
= 1768 0
s 2
s 972
= 1772 147
add0 0
law 1774
refl 1771
law 1776
subst 1773 2 0 1775 1777
addS 0 1
law 1779
subst 1770 1771 147 1778 1780
refl 1765
law 1782
subst 1769 1765 147 1781 1783
subst 1764 1765 192 1767 1784
gen 1785
mp 194 1763 1786
intro 1787
= 206 0
+ 8 20
+ 20 96
= 1791 28
refl 1790
law 1793
subst 1792 20 0 238 1794
+ 0 96
= 206 1796
refl 184
law 1798
subst 1797 96 8 238 1799
subst 1789 1790 11 1795 1800
intro 1801
intro 1802
gen 1803
gen 1804
gen 1805
gen 1806
mp 191 1788 1807
intro 1808
imp 158 83
spec 176 0 238
spec 175 8 1811
mp 1810 1812 238
mp 166 238 1813
intro 1814
dne 1815
intro 1816
gen 1817
gen 1818
mp 181 1809 1819
intro 1820
imp 229 83
spec 169 0 238
spec 168 8 1823
imp 105 83
imp 1825 249
spec 160 8 238
spec 1826 0 1827
mp 154 1828 238
mp 158 1824 1829
imp 183 105
spec 94 8 238
spec 1831 0 1832
refl 0
law 1834
subst 229 0 8 238 1835
mp 88 1833 1836
mp 92 238 1837
intro 1838
mp 1822 1830 1839
intro 1840
gen 1841
gen 1842
mp 177 1821 1843
intro 1844
spec 152 0 238
mp 146 1846 238
spec 1456 0 238
+ 272 8
= 1849 0
= 0 96
= 0 117
refl 119
law 1853
subst 1852 119 20 238 1854
refl 20
law 1856
subst 1851 20 119 1855 1857
= 1849 112
= 0 20
refl 8
law 1861
subst 1860 8 147 238 1862
+ 54 1796
+ 96 147
+ 111 9
= 0 1866
= 1866 0
+ 96 192
+ 111 839
= 1870 0
+ 54 97
+ 54 1471
= 1873 192
= 112 1715
spec 18 96 238
spec 1875 0 1876
refl 1872
law 1878
subst 1874 97 1796 1877 1879
+ 111 192
+ 54 112
= 1881 1882
+ 203 11
+ 8 1586
= 1884 1885
all 1886
spec 37 96 238
spec 1887 54 1888
spec 1883 0 1889
subst 1871 1872 1864 1880 1890
= 1866 112
refl 1865
law 1893
subst 1892 147 192 1785 1894
subst 1868 1869 1864 1891 1895
subst 1867 1865 1864 1896 1894
+ 513 0
+ 741 8
= 1899 0
+ 741 0
= 1901 1882
+ 839 0
+ 54 11
= 1903 1904
all 1905
spec 26 54 238
spec 1906 96 1907
spec 1902 0 1908
subst 1900 1872 1864 1880 1909
= 1849 16
+ 96 54
spec 1875 54 1876
+ 111 54
= 0 1914
= 1914 0
+ 96 1
s 1917
+ 111 1
s 1919
= 1920 147
add0 96
law 1922
refl 1918
law 1924
subst 1921 1917 96 1923 1925
addS 96 1
law 1927
subst 1916 1918 224 1926 1928
refl 1912
law 1930
subst 1915 1912 224 1929 1931
subst 1405 1912 513 1913 1932
refl 231
law 1934
subst 1911 224 513 1933 1935
subst 1850 1898 1864 1910 1936
subst 1850 1864 1865 1897 1937
subst 1859 147 8 1863 1938
subst 1850 119 20 1858 1939
mp 232 1848 1940
intro 1941
mp 1458 238 1942
intro 1943
gen 1944
mp 150 1847 1945
intro 1946
dne 1947
mp 235 238 1948
intro 1949
= 96 97
subst 229 0 1 238 1835
= 0 1917
refl 802
law 1954
subst 1953 802 20 804 1955
subst 1951 1 0 1952 1956
subst 734 28 8 238 1957
mp 40 238 1958
intro 1959
dne 1960
mp 235 238 1961
intro 1962
mp 146 1950 1963
intro 1964
dne 1965
mp 235 238 1966
intro 1967
gen 1968
mp 91 238 1969
intro 1970
dne 1971
intro 1972
intro 1973
gen 1974
gen 1975
mp 170 1845 1976
intro 1977
= 11 130
imp 1979 83
all 1980
imp 1981 83
imp 178 1982
all 1983
imp 160 1984
all 1985
imp 86 83
= 11 1
imp 1988 83
all 1989
imp 1990 83
imp 1987 1991
all 1992
ind 160
spec 86 0 238
mp 86 238 1995
intro 1996
dne 1997
intro 1998
gen 1999
mp 1993 1994 2000
= 28 224
imp 2002 83
all 2003
imp 2004 83
= 11 272
imp 2006 83
all 2007
imp 2008 83
spec 137 0 238
spec 136 20 2010
= 112 8
imp 2012 83
all 2013
imp 2014 83
imp 2015 83
= 11 111
imp 2017 83
all 2018
imp 2019 83
imp 2016 2020
spec 2021 0 238
= 1454 8
imp 2023 83
all 2024
imp 2025 83
= 1454 9
imp 2027 83
all 2028
imp 2029 83
imp 2015 2030
spec 137 20 238
spec 2031 0 2032
mp 105 2033 238
subst 2026 147 8 1863 2034
mp 235 238 2035
intro 2036
mp 1825 2022 2037
mp 249 2011 2038
subst 2009 147 8 1863 2039
mp 2005 238 2040
intro 2041
gen 2042
mp 150 1847 2043
intro 2044
dne 2045
mp 1982 238 2046
intro 2047
= 11 224
imp 2049 83
all 2050
imp 2051 83
spec 86 9 238
subst 2052 1 0 1952 2053
mp 1982 238 2054
intro 2055
mp 146 2048 2056
intro 2057
dne 2058
intro 2059
gen 2060
intro 2061
gen 2062
mp 1986 2001 2063
mp 161 1978 2064
intro 2065
= 147 1
imp 2067 83
= 9 147
imp 2069 83
all 2070
imp 2071 83
imp 2068 2072
imp 152 2073
all 2074
imp 1438 83
= 1 147
imp 2077 83
all 2078
imp 2079 83
imp 2076 2080
ind 152
mp 1438 238 1444
intro 2083
dne 2084
intro 2085
mp 2081 2082 2086
= 147 147
spec 2070 0 238
refl 147
law 2090
mp 2088 2089 2091
intro 2092
intro 2093
intro 2094
gen 2095
mp 2075 2087 2096
mp 153 2066 2097
intro 2098
nz 0
law 2100
+ 8 147
= 2102 972
+ 0 9
= 2104 2
= 9 1
imp 2105 2106
+ 0 130
= 2108 16
= 130 8
imp 2109 2110
all 2111
spec 49 147 238
spec 2112 1 2113
spec 2107 8 2114
+ 20 9
= 2116 0
+ 130 8
= 2118 0
= 0 802
refl 972
law 2121
subst 2120 972 8 974 2122
subst 2119 8 972 2123 238
+ 54 16
= 0 2118
+ 589 8
= 2127 0
+ 54 21
= 2129 192
= 28 45
spec 18 8 238
spec 2131 0 2132
refl 1904
law 2134
subst 2130 11 16 2133 2135
+ 589 0
+ 54 28
= 2137 2138
spec 1906 8 1907
spec 2139 0 2140
subst 2128 1904 2125 2136 2141
= 2118 16
spec 2131 54 2132
+ 20 54
= 0 2145
= 2145 0
s 802
= 2148 147
refl 1772
law 2150
subst 2149 972 8 974 2151
addS 8 1
law 2153
subst 2147 1772 9 2152 2154
refl 1768
law 2156
subst 2146 1768 9 2155 2157
subst 567 1768 839 2144 2158
refl 10
law 2160
subst 2143 9 839 2159 2161
subst 2119 1903 2125 2142 2162
subst 2126 10 2125 2163 2161
+ 8 192
+ 20 839
= 2166 0
+ 20 192
= 2168 2138
+ 96 11
+ 8 97
= 2170 2171
all 2172
spec 37 8 238
spec 2173 54 2174
spec 2169 0 2175
subst 2167 1904 2125 2136 2176
= 2116 28
refl 2102
law 2179
subst 2178 147 192 1785 2180
subst 2117 2165 2125 2177 2181
subst 2117 2125 10 2164 2182
subst 2117 10 972 2124 2183
mp 2103 2115 2184
mp 2067 2101 2185
mp 83 238 2186
intro 2187
gen 2188
mp 141 238 2189
intro 2190
dne 2191
intro 2192
gen 2193
mp 144 2099 2194
intro 2195
= 231 130
imp 2197 83
all 2198
imp 2199 83
spec 2198 0 238
+ 224 8
= 2202 147
= 0 119
refl 28
law 2205
subst 2204 28 8 238 2206
subst 1860 8 28 2207 1862
= 2202 0
+ 54 45
s 28
s 119
= 0 2212
= 2212 0
+ 45 54
+ 8 96
+ 2216 54
= 2217 0
+ 0 589
= 2165 1904
spec 37 0 238
spec 36 54 2221
spec 2220 20 2222
+ 0 2145
+ 8 1912
= 2225 11
= 97 1796
spec 18 20 238
spec 2227 54 2228
refl 2224
law 2230
subst 2226 2145 589 2229 2231
+ 2216 0
= 2233 2171
spec 26 0 238
spec 25 20 2235
spec 2234 54 2236
subst 2218 2224 2219 2232 2237
subst 2218 2219 2210 2223 2238
s 45
= 0 2217
+ 45 1
s 2242
+ 2216 1
s 2244
= 2245 147
add0 45
law 2247
refl 2243
law 2249
subst 2246 2242 45 2248 2250
addS 45 1
law 2252
subst 2218 2243 2240 2251 2253
refl 2215
law 2255
subst 2241 2215 2240 2254 2256
= 2212 147
spec 2227 0 2228
refl 2211
law 2260
subst 2258 28 45 2259 2261
subst 2214 2240 2215 2257 2262
subst 2214 2215 2210 2239 2263
subst 2213 2211 2210 2264 2261
+ 513 8
= 2266 0
+ 54 119
= 2268 192
refl 2138
law 2270
subst 2269 28 45 2259 2271
= 1898 1872
spec 1906 20 1907
spec 2273 0 2274
subst 2267 2138 2210 2272 2275
= 2202 16
= 0 1912
= 1912 0
= 1918 147
refl 2148
law 2281
subst 2280 802 20 804 2282
addS 20 1
law 2284
subst 2279 2148 130 2283 2285
refl 2145
law 2287
subst 2278 2145 130 2286 2288
subst 573 2145 589 2229 2289
refl 131
law 2291
subst 2277 130 589 2290 2292
subst 2209 2137 2210 2276 2293
subst 2209 2210 2211 2265 2294
subst 2203 28 8 2208 2295
mp 132 2201 2296
intro 2297
mp 2200 238 2298
intro 2299
gen 2300
mp 91 238 2301
intro 2302
dne 2303
intro 2304
gen 2305
gen 2306
mp 138 2196 2307
intro 2308
+ 203 96
+ 2310 0
= 2311 117
imp 2312 83
all 2313
imp 2314 83
+ 202 111
+ 2316 0
= 2317 2310
imp 2318 83
all 2319
imp 2320 83
+ 2310 11
= 2322 117
spec 2319 11 238
+ 2316 21
= 2325 1796
+ 203 8
= 0 203
+ 202 20
= 0 2329
refl 2327
law 2331
subst 2330 2327 111 238 2332
refl 111
law 2334
subst 2328 111 2327 2333 2335
+ 2329 0
= 2325 2337
= 0 1471
refl 97
law 2340
subst 2339 97 20 238 2341
subst 1851 20 97 2342 1857
= 2325 0
+ 96 203
+ 8 2345
+ 0 2346
+ 2327 97
+ 2329 1471
= 0 2349
= 2349 0
+ 8 203
+ 2352 1796
+ 20 202
+ 8 111
+ 2354 2355
= 2356 0
+ 0 2345
+ 8 2358
spec 2173 0 2174
spec 35 2345 2360
+ 203 1796
+ 8 2362
+ 202 2355
+ 20 2364
= 2365 28
= 2364 0
+ 0 2310
+ 8 2316
= 2369 11
+ 0 202
= 1689 2371
spec 18 203 238
spec 2372 96 2373
refl 2368
law 2375
subst 2370 2310 2345 2374 2376
+ 1531 11
+ 8 1639
= 2378 2379
all 2380
spec 37 203 238
spec 2381 0 2382
spec 1691 96 2383
subst 2367 2368 2358 2377 2384
refl 2363
law 2386
subst 2366 2362 2358 2385 2387
+ 2354 0
+ 20 1689
= 2389 2390
+ 119 0
= 2392 2170
all 2393
spec 26 8 238
spec 2394 203 2395
spec 2391 1796 2396
subst 2357 2363 2359 2388 2397
subst 2357 2359 2347 2361 2398
+ 2352 97
+ 2354 1471
= 2401 2389
refl 2400
law 2403
subst 2402 97 1796 1877 2404
+ 0 1471
= 2349 2406
spec 2372 8 2373
refl 2348
law 2409
subst 2407 2327 2352 2408 2410
subst 2351 2400 2353 2405 2411
subst 2351 2353 2347 2399 2412
subst 2350 2348 2347 2413 2410
+ 2345 16
+ 111 202
+ 2416 1790
= 2417 0
+ 0 2352
+ 96 2419
+ 8 2354
+ 111 2421
= 2422 0
+ 96 2352
+ 0 2424
+ 111 2354
+ 8 2426
= 2427 11
+ 111 28
+ 20 112
= 2429 2430
spec 1887 8 1888
spec 2431 203 2432
refl 2425
law 2434
subst 2428 2424 2346 2433 2435
+ 111 11
+ 8 112
= 2437 2438
spec 1887 0 1888
spec 2439 2352 2440
subst 2423 2425 2347 2436 2441
+ 203 16
+ 96 2443
+ 202 1790
+ 111 2445
= 2446 112
= 2445 0
+ 0 2327
+ 8 2329
= 2450 11
refl 2449
law 2452
subst 2451 2327 2352 2408 2453
spec 1691 8 2383
subst 2448 2449 2419 2454 2455
refl 2444
law 2457
subst 2447 2443 2419 2456 2458
+ 2416 0
+ 111 1689
= 2460 2461
+ 2327 0
= 2463 1884
all 2464
spec 26 96 238
spec 2465 203 2466
spec 2462 16 2467
subst 2418 2444 2420 2459 2468
subst 2418 2420 2347 2442 2469
+ 2345 11
+ 2416 21
= 2472 2460
refl 2471
law 2474
subst 2473 11 16 2133 2475
+ 0 21
= 2325 2477
refl 2322
law 2479
subst 2478 2310 2345 2374 2480
subst 2344 2471 2415 2476 2481
subst 2344 2415 2347 2470 2482
subst 2344 2347 2348 2414 2483
subst 2338 97 20 2343 2484
subst 2326 2327 111 2336 2485
mp 2323 2324 2486
intro 2487
mp 2321 238 2488
intro 2489
gen 2490
mp 100 238 2491
intro 2492
dne 2493
mp 2315 238 2494
intro 2495
gen 2496
mp 115 238 2497
intro 2498
dne 2499
intro 2500
intro 2501
gen 2502
gen 2503
gen 2504
gen 2505
mp 129 2309 2506
intro 2507
= 112 20
imp 2509 83
all 2510
imp 2511 83
= 1586 96
imp 2513 83
all 2514
imp 2515 83
= 2437 20
spec 2514 11 238
+ 203 21
= 2519 0
= 2519 16
= 0 111
+ 203 20
= 0 2523
refl 1471
law 2525
subst 2524 1471 96 238 2526
refl 96
law 2528
subst 2522 96 1471 2527 2529
+ 0 2355
+ 1471 0
+ 2523 8
= 0 2533
= 2533 0
+ 2355 0
+ 20 203
+ 2537 8
= 2538 0
+ 8 1715
spec 35 111 2360
+ 20 2327
= 2542 28
spec 1588 0 1589
refl 2438
law 2545
subst 2543 112 1715 2544 2546
+ 2537 0
+ 20 1586
= 2548 2549
spec 2394 111 2395
spec 2550 0 2551
subst 2539 2438 2540 2547 2552
subst 2539 2540 2531 2541 2553
= 2533 16
spec 1588 8 1589
refl 2532
law 2557
subst 2555 1471 2355 2556 2558
subst 2535 2536 2531 2554 2559
subst 2534 2532 2531 2560 2558
+ 111 16
+ 203 1790
= 2563 0
+ 8 2523
= 2565 11
refl 2406
law 2567
subst 2566 1471 2355 2556 2568
spec 1692 0 1693
spec 1886 8 2570
subst 2564 2406 2531 2569 2571
= 2519 1586
refl 2437
law 2574
subst 2573 11 16 2133 2575
subst 2520 2562 2531 2572 2576
subst 2520 2531 2532 2561 2577
subst 2521 1471 96 2530 2578
subst 2520 97 20 2343 2579
mp 2517 2518 2580
intro 2581
mp 2516 238 2582
intro 2583
gen 2584
mp 100 238 2585
intro 2586
dne 2587
mp 2512 238 2588
intro 2589
gen 2590
mp 100 238 2591
intro 2592
dne 2593
intro 2594
intro 2595
gen 2596
gen 2597
gen 2598
mp 110 2508 2599
intro 2600
= 972 0
spec 90 1 238
= 802 0
subst 2604 8 0 238 974
mp 2602 2603 2605
intro 2606
intro 2607
gen 2608
gen 2609
mp 95 2601 2610
intro 2611
spec 84 0 238
mp 6 2613 1750
intro 2614
gen 2615
mp 87 2612 2616
intro 2617
* 184 8
= 2619 0
* 0 21
* 8 184
= 2622 0
* 0 20
+ 2624 64
* 8 96
* 8 20
+ 2626 2627
= 2628 0
+ 70 64
+ 1546 2627
= 2631 1548
spec 66 0 238
spec 65 8 2633
refl 2630
law 2635
subst 2632 64 59 2634 2636
+ 0 2627
= 2628 2638
spec 65 20 2633
refl 2625
law 2641
subst 2639 2624 70 2640 2642
subst 2629 2630 77 2637 2643
* 8 97
+ 2626 59
= 2645 2646
spec 74 0 238
spec 73 20 2648
spec 2647 8 2649
subst 2623 2625 77 2644 2650
* 184 0
* 0 184
= 2652 2653
spec 66 21 238
spec 2654 0 2655
subst 2620 2621 77 2651 2656
gen 2657
gen 2658
gen 2659
mp 81 2618 2660
intro 2661
* 20 2102
* 20 147
+ 69 2664
= 2663 2665
imp 72 2666
all 2667
* 8 2
* 8 1
+ 59 2670
= 2669 2671
ind 72
* 20 972
= 2674 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2678 2679
* 20 1
= 0 2681
mul0 8
law 2683
refl 2670
law 2685
subst 2682 2670 1 2684 2686
refl 2677
law 2688
subst 2680 1 2670 2687 2689
= 0 2678
add0 59
law 2692
subst 2691 2677 59 2693 2689
subst 2676 2677 2671 2690 2694
= 2674 70
refl 2669
law 2697
subst 2696 2 0 1775 2698
subst 2675 59 2671 2695 2699
mp 2672 2673 2700
* 96 2116
= 2702 0
* 20 12
s 21
* 96 2705
= 2706 0
+ 68 20
* 96 21
+ 2709 96
= 2710 0
+ 71 20
* 96 20
+ 2713 1546
+ 2714 96
= 2715 0
+ 70 20
+ 69 2717
+ 1546 96
+ 2713 2719
+ 2713 0
= 2720 2721
* 96 9
= 0 2723
mulS 20 0
law 2725
refl 2664
law 2727
subst 2724 2664 2717 2726 2728
refl 2718
law 2730
subst 2722 2717 2664 2729 2731
+ 2714 0
+ 2713 1548
= 2733 2734
* 111 96
+ 2736 8
+ 2737 0
+ 2736 11
= 2738 2739
all 2740
spec 26 69 238
spec 2741 70 2742
spec 2735 20 2743
subst 2716 2718 2665 2732 2744
= 2710 1796
refl 2708
law 2747
subst 2746 68 71 238 2748
subst 2711 2712 2665 2745 2749
mulS 20 11
law 2751
subst 2707 2708 2665 2750 2752
* 96 0
= 2702 2754
addS 8 0
law 2756
refl 2663
law 2758
subst 2755 2102 12 2757 2759
subst 2703 2704 2665 2753 2760
intro 2761
gen 2762
mp 2668 2701 2763
gen 2764
gen 2765
mp 75 2662 2766
intro 2767
* 8 147
* 147 8
= 2769 2770
imp 65 2771
all 2772
* 0 1
= 2774 51
ind 65
= 2670 0
= 0 325
refl 51
law 2779
subst 2778 51 1 827 2780
mul0 0
law 2782
subst 2777 1 51 2781 2783
mp 2775 2776 2784
* 20 9
= 2786 0
+ 59 8
+ 69 20
= 2789 0
+ 64 8
* 9 20
= 0 2792
spec 62 0 238
spec 61 8 2794
refl 2770
law 2796
subst 2793 2770 2791 2795 2797
= 2789 45
refl 2788
law 2800
subst 2799 59 64 238 2801
subst 2790 2791 2770 2798 2802
mulS 8 0
law 2804
subst 2787 2788 2770 2803 2805
intro 2806
gen 2807
mp 2773 2785 2808
gen 2809
mp 67 2768 2810
intro 2811
* 9 147
+ 2769 147
= 2813 2814
imp 61 2815
all 2816
* 147 1
+ 2774 1
= 2818 2819
ind 61
* 9 1
= 2822 0
+ 2670 1
= 0 2824
add0 2774
law 2826
refl 2819
law 2828
subst 2825 2819 2774 2827 2829
= 0 2670
refl 2774
law 2832
subst 2831 2774 1 2783 2833
subst 1157 2774 2819 2830 2834
mul0 147
law 2836
subst 2823 1 2819 2835 2837
mp 2820 2821 2838
* 130 9
= 2840 0
+ 58 9
* 130 8
+ 2843 130
= 2844 0
+ 60 9
+ 69 8
+ 2847 130
= 2848 0
+ 60 8
s 2850
+ 2847 20
s 2852
= 2853 0
+ 2788 0
s 2855
+ 2789 8
s 2857
= 2858 0
+ 2788 147
+ 2789 9
= 2861 2104
= 0 2786
refl 2769
law 2864
subst 2863 2769 2788 2805 2865
refl 2860
law 2867
subst 2862 2788 2769 2866 2868
= 0 2861
addS 2788 0
law 2871
subst 2870 2860 2856 2872 2868
subst 2859 2860 2814 2869 2873
= 2853 147
+ 2847 0
+ 2679 8
= 2876 2877
+ 2713 8
+ 2879 0
+ 2721 8
= 2880 2881
all 2882
spec 32 59 238
spec 2883 0 2884
spec 2878 8 2885
refl 2851
law 2887
subst 2875 2850 2855 2886 2888
subst 2854 2856 2814 2874 2889
addS 60 8
law 2891
subst 2849 2851 2814 2890 2892
= 2844 2108
refl 2842
law 2895
subst 2894 58 60 238 2896
subst 2845 2846 2814 2893 2897
mulS 9 0
law 2899
subst 2841 2842 2814 2898 2900
intro 2901
gen 2902
mp 2817 2839 2903
gen 2904
mp 63 2812 2905
intro 2906
* 54 147
= 2908 147
imp 56 2909
all 2910
* 54 1
= 2912 1
ind 56
mul0 54
law 2915
mp 2913 2914 2916
* 54 9
= 2918 0
+ 317 54
= 2920 0
s 699
+ 317 1
s 2923
= 2924 0
s 55
s 317
= 2927 147
refl 2926
law 2929
subst 2928 55 0 238 2930
= 2924 147
add0 55
law 2933
refl 2922
law 2935
subst 2932 699 55 2934 2936
subst 2925 2926 147 2931 2937
addS 55 1
law 2939
subst 2921 2922 147 2938 2940
mulS 54 0
law 2942
subst 2919 495 147 2941 2943
intro 2944
gen 2945
mp 2911 2917 2946
mp 57 2907 2947
intro 2948
* 1 147
= 2950 1
imp 52 2951
all 2952
* 1 1
= 2954 1
ind 52
mul0 1
law 2957
mp 2955 2956 2958
* 1 9
= 2960 0
+ 325 1
= 2962 0
add0 51
law 2964
subst 2963 51 1 238 2965
mulS 1 0
law 2967
subst 2961 921 1 2966 2968
intro 2969
gen 2970
mp 2953 2959 2971
mp 53 2949 2972
intro 2973
= 97 28
= 96 20
imp 2975 2976
= 112 11
imp 2978 1410
all 2979
spec 43 20 238
spec 2980 8 2981
spec 2977 0 2982
= 119 0
= 2216 0
spec 17 8 1766
subst 2985 16 11 2986 238
subst 2984 45 11 2987 2259
mp 39 2983 2988
intro 2989
gen 2990
gen 2991
gen 2992
mp 50 2974 2993
intro 2994
+ 20 147
= 2996 2102
imp 2997 40
imp 41 2998
all 2999
= 972 2
imp 3001 88
ind 41
subst 2604 2 0 1775 238
subst 183 972 0 3004 2123
intro 3005
mp 3002 3003 3006
= 2211 12
inj 28 11
law 3009
+ 96 9
= 3011 0
subst 3012 2102 12 2757 238
= 0 3011
addS 20 0
law 3015
refl 2996
law 3017
subst 3014 2996 2211 3016 3018
subst 2214 2996 12 3013 3019
mp 3008 3010 3020
mp 39 238 3021
intro 3022
intro 3023
gen 3024
mp 3000 3007 3025
gen 3026
gen 3027
mp 44 2995 3028
intro 3029
+ 96 21
= 3031 0
+ 184 8
= 3033 0
+ 1790 0
+ 1791 0
+ 20 97
= 3036 3037
spec 2394 20 2395
spec 3038 0 3039
= 3033 16
spec 2227 8 2228
refl 22
law 3043
subst 3041 21 1790 3042 3044
subst 3034 3035 34 3040 3045
= 0 3033
+ 184 0
+ 96 28
= 3048 3049
= 2532 2437
all 3051
spec 26 20 238
spec 3052 8 3053
spec 3050 0 3054
subst 3047 22 23 3055 3044
subst 3032 22 34 3046 3056
gen 3057
gen 3058
gen 3059
mp 38 3030 3060
intro 3061
+ 20 16
+ 119 20
= 0 3064
spec 3052 0 3053
spec 2393 8 3066
refl 29
law 3068
subst 3065 29 3063 3067 3069
= 3031 97
refl 23
law 3072
subst 3071 11 16 2133 3073
subst 3032 3063 29 3070 3074
subst 3034 23 29 3075 3055
gen 3076
gen 3077
gen 3078
mp 33 3062 3079
intro 3080
+ 21 147
+ 20 2102
= 3082 3083
imp 24 3084
all 3085
+ 11 1
+ 8 2
= 3087 3088
ind 24
+ 21 1
= 3091 0
= 21 28
= 0 972
refl 2
law 3095
subst 3094 2 0 1775 3096
refl 11
law 3098
subst 3093 0 2 3097 3099
add0 11
law 3101
subst 3092 11 3088 3100 3102
mp 3089 3090 3103
+ 184 9
= 3105 0
s 22
s 3033
= 3108 0
s 23
s 3031
= 3111 0
+ 20 12
+ 96 2705
= 3114 97
= 0 2116
subst 3116 2102 12 2757 2180
refl 3113
law 3118
subst 3115 12 2102 3117 3119
= 0 3114
addS 20 11
law 3122
subst 3121 3113 3110 3123 3119
subst 3112 3113 3083 3120 3124
= 3108 147
refl 3107
law 3127
subst 3126 22 23 238 3128
subst 3109 3110 3083 3125 3129
addS 21 0
law 3131
subst 3106 3107 3083 3130 3132
intro 3133
gen 3134
mp 3086 3104 3135
gen 3136
gen 3137
mp 27 3081 3138
intro 3139
+ 147 8
= 2102 3141
imp 17 3142
all 3143
= 2 5
ind 17
= 0 966
refl 5
law 3148
subst 3147 5 0 1750 3149
subst 2602 0 5 3150 1775
mp 3145 3146 3151
= 2705 0
s 16
+ 9 20
= 0 3155
spec 14 0 238
spec 13 8 3157
refl 3141
law 3159
subst 3156 3141 3154 3158 3160
= 2705 147
refl 12
law 3163
subst 3162 11 16 238 3164
subst 3153 3154 3141 3161 3165
subst 2117 12 3141 3166 2757
intro 3167
gen 3168
mp 3144 3152 3169
gen 3170
mp 19 3140 3171
intro 3172
+ 9 147
s 2102
= 3174 3175
imp 13 3176
all 3177
+ 147 1
= 3179 1771
ind 13
+ 9 1
= 3182 0
subst 2069 0 2 3097 2091
add0 147
law 3185
subst 3183 147 1771 3184 3186
mp 3180 3181 3187
= 307 0
s 10
s 2118
= 3191 0
s 12
s 2705
= 3194 147
refl 3193
law 3196
subst 3195 12 2102 3117 3197
= 3191 147
refl 3190
law 3200
subst 3199 10 12 238 3201
subst 3192 3193 3175 3198 3202
addS 9 0
law 3204
subst 3189 3190 3175 3203 3205
intro 3206
gen 3207
mp 3178 3188 3208
gen 3209
mp 15 3173 3210
intro 3211
+ 1 147
= 3213 147
imp 6 3214
all 3215
ind 6
mp 336 3217 980
+ 1 9
= 3219 0
s 5
s 966
= 3222 147
refl 3221
law 3224
subst 3223 5 0 238 3225
addS 1 0
law 3227
subst 3220 3221 147 3226 3228
intro 3229
gen 3230
mp 3216 3218 3231
mp 7 3212 3232
intro 3233
gen 1775
mp 4 3234 3235"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = (Nat.succ n1)))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = (Nat.succ n1))))))) :=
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
