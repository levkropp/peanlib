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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n3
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
+ 19 2
= 25 4
imp 26 6
all 27
imp 28 6
v n2
= 2 30
imp 29 31
= 14 11
imp 33 6
all 34
imp 35 6
s 30
= 2 37
imp 36 38
imp 39 6
imp 32 40
imp 41 6
= 10 2
= 11 30
imp 43 44
imp 44 43
imp 46 6
imp 45 47
imp 48 6
imp 42 49
imp 24 50
all 51
all 52
all 53
all 54
all 55"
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
= 96 20
imp 228 88
imp 88 228
hyp
s 111
+ 232 0
= 233 207
imp 234 83
all 235
imp 236 83
= 8 96
imp 237 238
+ 207 0
= 240 111
imp 241 83
all 242
imp 243 83
s 96
= 8 245
imp 244 246
+ 245 0
= 248 207
imp 249 83
all 250
imp 251 83
= 0 20
imp 252 253
= 240 96
imp 255 83
all 256
imp 257 83
= 0 130
imp 258 259
imp 237 83
imp 252 83
= 97 111
imp 263 83
all 264
imp 265 83
= 240 8
imp 267 83
all 268
imp 269 83
= 11 207
imp 271 83
all 272
imp 273 83
= 111 0
imp 274 275
imp 270 276
spec 173 96 231
spec 277 20 278
= 248 111
imp 280 83
all 281
imp 282 83
imp 283 83
= 233 8
imp 285 83
all 286
imp 287 83
imp 288 83
= 11 111
imp 290 83
all 291
imp 292 83
imp 289 293
spec 184 20 231
spec 294 96 295
+ 8 20
+ 297 245
+ 298 111
s 299
+ 300 0
= 301 299
imp 302 83
all 303
imp 304 83
+ 16 130
+ 306 96
spec 143 307 231
+ 20 232
+ 309 8
+ 310 245
+ 311 0
= 312 299
imp 313 83
all 314
imp 315 83
= 301 311
imp 317 83
all 318
imp 319 83
+ 20 96
+ 321 232
+ 322 207
s 323
+ 324 0
s 207
+ 96 326
+ 327 20
+ 328 232
= 325 329
imp 330 83
all 331
imp 332 83
+ 329 0
= 334 8
imp 335 83
all 336
imp 337 83
= 325 8
imp 339 83
all 340
imp 341 83
imp 338 342
imp 333 343
+ 96 111
+ 345 326
+ 346 206
s 347
+ 348 0
= 349 20
imp 350 83
all 351
imp 352 83
= 349 8
imp 354 83
all 355
imp 356 83
imp 92 357
imp 353 358
all 359
+ 8 245
+ 361 0
+ 362 130
s 307
spec 109 364 231
spec 360 363 365
spec 344 307 366
+ 364 1
= 368 363
spec 318 1 231
+ 300 1
= 371 0
* 54 8
* 54 20
* 54 96
* 1 111
s 54
+ 376 377
+ 375 378
+ 374 379
+ 373 380
+ 55 381
= 0 311
= 311 0
+ 376 54
+ 375 385
+ 199 386
+ 373 387
+ 55 388
* 1 8
* 1 96
+ 391 385
+ 374 392
+ 390 393
+ 51 394
+ 389 395
+ 388 394
= 397 381
+ 54 1
= 399 54
* 54 111
* 1 207
+ 402 54
+ 401 403
+ 391 404
+ 374 405
+ 376 403
+ 375 407
+ 199 408
+ 406 409
+ 402 377
+ 401 411
+ 375 412
+ 374 413
= 410 414
+ 55 406
+ 51 409
+ 416 417
+ 55 414
= 418 419
imp 415 420
imp 400 421
* 54 207
* 1 206
+ 424 54
+ 423 425
+ 376 426
+ 375 427
+ 402 425
+ 401 429
+ 391 430
+ 428 431
= 432 8
+ 55 428
+ 51 431
+ 434 435
+ 55 8
= 436 437
imp 433 438
imp 400 439
all 440
= 399 20
* 54 206
v n7
* 1 444
+ 445 54
+ 443 446
+ 402 447
+ 401 448
+ 424 446
+ 423 450
+ 376 451
+ 449 452
= 453 8
+ 55 449
+ 51 452
+ 455 456
= 457 217
imp 454 458
imp 442 459
all 460
all 461
* 54 444
v n8
* 1 464
+ 465 54
+ 463 466
+ 424 467
+ 423 468
+ 469 96
= 470 8
+ 55 469
+ 51 96
+ 472 473
= 474 217
imp 471 475
imp 442 476
all 477
all 478
all 479
+ 55 111
+ 481 473
= 482 217
imp 211 483
imp 442 484
all 485
all 486
all 487
all 488
+ 54 207
= 490 20
+ 481 215
= 492 217
imp 211 493
imp 491 494
all 495
all 496
all 497
all 498
all 499
spec 226 54 231
spec 500 1 501
spec 489 388 502
spec 480 394 503
spec 462 54 504
spec 441 381 505
spec 422 0 506
spec 3 54 231
mp 400 507 508
+ 387 393
= 510 380
+ 405 408
= 512 413
+ 55 405
+ 51 408
+ 514 515
+ 55 413
= 516 517
imp 513 518
imp 400 519
+ 427 430
= 521 8
+ 55 427
+ 51 430
+ 523 524
= 525 437
imp 522 526
imp 400 527
all 528
+ 448 451
= 530 8
+ 55 448
+ 51 451
+ 532 533
= 534 217
imp 531 535
imp 442 536
all 537
all 538
+ 468 96
= 540 8
+ 55 468
+ 542 473
= 543 217
imp 541 544
imp 442 545
all 546
all 547
all 548
spec 489 387 502
spec 549 393 550
spec 539 54 551
spec 529 380 552
spec 520 8 553
mp 400 554 508
+ 386 392
= 556 379
+ 1 54
= 558 54
+ 404 407
= 560 412
+ 51 404
+ 55 407
+ 562 563
+ 55 412
= 564 565
imp 561 566
imp 559 567
+ 426 429
= 569 8
+ 51 426
+ 55 429
+ 571 572
= 573 437
imp 570 574
imp 559 575
all 576
= 558 20
+ 447 450
= 579 8
+ 51 447
+ 55 450
+ 581 582
= 583 217
imp 580 584
imp 578 585
all 586
all 587
+ 467 96
= 589 8
+ 51 467
+ 55 96
+ 591 592
= 593 217
imp 590 594
imp 578 595
all 596
all 597
all 598
+ 51 111
+ 600 592
= 601 217
imp 211 602
imp 578 603
all 604
all 605
all 606
all 607
+ 1 207
= 609 20
+ 600 215
= 611 217
imp 211 612
imp 610 613
all 614
all 615
all 616
all 617
all 618
spec 226 1 231
spec 619 54 620
spec 608 386 621
spec 599 392 622
spec 588 54 623
spec 577 379 624
spec 568 20 625
spec 6 54 231
mp 559 626 627
+ 385 385
= 629 378
+ 403 403
= 631 411
+ 55 403
+ 51 403
+ 633 634
+ 55 411
= 635 636
imp 632 637
imp 400 638
+ 425 425
= 640 8
+ 55 425
+ 51 425
+ 642 643
= 644 437
imp 641 645
imp 400 646
all 647
+ 446 446
= 649 8
+ 55 446
+ 51 446
+ 651 652
= 653 217
imp 650 654
imp 442 655
all 656
all 657
+ 466 96
= 659 8
+ 55 466
+ 661 473
= 662 217
imp 660 663
imp 442 664
all 665
all 666
all 667
spec 489 385 502
spec 668 385 669
spec 658 54 670
spec 648 378 671
spec 639 96 672
mp 400 673 508
+ 54 54
= 675 377
+ 1 1
= 677 1
+ 51 54
+ 679 679
+ 51 377
= 680 681
imp 676 682
imp 678 683
= 675 8
+ 51 8
= 680 686
imp 685 687
imp 678 688
all 689
= 677 20
= 680 217
imp 685 692
imp 691 693
all 694
all 695
+ 54 96
= 697 8
+ 679 473
= 699 217
imp 698 700
imp 691 701
all 702
all 703
all 704
+ 600 473
= 706 217
imp 211 707
imp 691 708
all 709
all 710
all 711
all 712
spec 619 1 620
spec 713 54 714
spec 705 54 715
spec 696 1 716
spec 690 377 717
spec 684 111 718
spec 3 1 231
mp 678 719 720
= 675 0
s 399
= 723 147
refl 723
law 725
subst 724 399 54 508 726
addS 54 1
law 728
subst 722 723 377 727 729
mp 676 721 730
mp 630 674 731
mp 557 628 732
mp 511 555 733
mp 398 509 734
= 130 395
= 362 389
+ 373 406
= 310 738
= 245 0
+ 738 0
= 311 741
imp 740 742
imp 739 743
= 328 8
= 232 0
= 329 11
imp 746 747
imp 745 748
all 749
s 206
+ 111 751
+ 752 96
= 753 8
+ 753 20
= 755 11
imp 187 756
imp 754 757
all 758
all 759
spec 194 362 231
spec 760 130 761
spec 750 389 762
spec 744 395 763
= 310 0
+ 51 388
+ 376 1
+ 391 767
+ 199 768
+ 390 769
+ 55 770
+ 766 771
+ 388 770
= 773 388
+ 402 1
+ 376 775
+ 391 776
+ 199 777
+ 406 778
= 779 406
+ 51 406
+ 55 778
+ 781 782
= 783 416
imp 780 784
imp 559 785
+ 424 1
+ 402 787
+ 376 788
+ 391 789
+ 428 790
= 791 8
+ 51 428
+ 55 790
+ 793 794
= 795 437
imp 792 796
imp 559 797
all 798
+ 445 1
+ 424 800
+ 402 801
+ 376 802
+ 449 803
= 804 8
+ 51 449
+ 55 803
+ 806 807
= 808 217
imp 805 809
imp 578 810
all 811
all 812
+ 51 469
+ 814 592
= 815 217
imp 471 816
imp 578 817
all 818
all 819
all 820
spec 608 388 621
spec 821 770 822
spec 813 54 823
spec 799 388 824
spec 786 0 825
mp 559 826 627
+ 387 769
= 828 387
+ 405 777
= 830 405
+ 51 777
+ 514 832
= 833 514
imp 831 834
imp 400 835
+ 427 789
= 837 8
+ 51 789
+ 523 839
= 840 437
imp 838 841
imp 400 842
all 843
+ 448 802
= 845 8
+ 51 802
+ 532 847
= 848 217
imp 846 849
imp 442 850
all 851
all 852
spec 549 769 550
spec 853 54 854
spec 844 387 855
spec 836 8 856
mp 400 857 508
+ 386 768
= 859 386
+ 404 776
= 861 404
+ 51 776
+ 562 863
= 864 562
imp 862 865
imp 678 866
+ 426 788
= 868 8
+ 51 788
+ 571 870
= 871 686
imp 869 872
imp 678 873
all 874
+ 447 801
= 876 8
+ 51 801
+ 581 878
= 879 217
imp 877 880
imp 691 881
all 882
all 883
+ 591 473
= 885 217
imp 590 886
imp 691 887
all 888
all 889
all 890
spec 713 386 714
spec 891 768 892
spec 884 1 893
spec 875 386 894
spec 867 20 895
mp 678 896 720
+ 385 767
= 898 385
+ 403 775
= 900 403
+ 51 775
+ 633 902
= 903 633
imp 901 904
imp 400 905
+ 425 787
= 907 8
+ 51 787
+ 642 909
= 910 437
imp 908 911
imp 400 912
all 913
+ 446 800
= 915 8
+ 51 800
+ 651 917
= 918 217
imp 916 919
imp 442 920
all 921
all 922
spec 668 767 669
spec 923 54 924
spec 914 385 925
spec 906 96 926
mp 400 927 508
+ 51 1
+ 679 929
= 930 679
imp 400 931
imp 678 932
= 399 8
= 930 686
imp 934 935
imp 678 936
all 937
= 930 217
imp 934 939
imp 691 940
all 941
all 942
spec 705 1 715
spec 943 1 944
spec 938 54 945
spec 933 111 946
mp 678 947 720
mp 400 948 508
mp 899 928 949
mp 860 897 950
mp 829 858 951
mp 774 827 952
= 0 771
= 361 766
+ 390 406
= 309 956
+ 956 0
= 310 958
imp 88 959
imp 957 960
= 327 8
= 328 11
imp 187 963
imp 962 964
all 965
= 752 8
+ 752 20
= 968 11
imp 187 969
imp 967 970
all 971
all 972
spec 194 361 231
spec 973 0 974
spec 966 766 975
spec 961 771 976
= 309 0
+ 373 769
+ 51 979
+ 390 387
+ 51 981
+ 980 982
+ 979 981
= 984 388
+ 374 777
+ 199 405
+ 986 987
= 988 406
+ 51 986
+ 51 987
+ 990 991
= 992 781
imp 989 993
imp 678 994
+ 375 789
+ 391 427
+ 996 997
= 998 8
+ 51 996
+ 51 997
+ 1000 1001
= 1002 686
imp 999 1003
imp 678 1004
all 1005
+ 401 802
+ 376 448
+ 1007 1008
= 1009 8
+ 51 1007
+ 51 1008
+ 1011 1012
= 1013 217
imp 1010 1014
imp 691 1015
all 1016
all 1017
+ 465 1
+ 445 1019
+ 424 1020
+ 423 1021
+ 1022 96
= 1023 8
+ 51 1022
+ 1025 473
= 1026 217
imp 1024 1027
imp 691 1028
all 1029
all 1030
all 1031
spec 713 979 714
spec 1032 981 1033
spec 1018 1 1034
spec 1006 388 1035
spec 995 0 1036
mp 678 1037 720
+ 769 387
= 1039 387
+ 777 405
= 1041 405
+ 55 777
+ 51 405
+ 1043 1044
= 1045 514
imp 1042 1046
imp 400 1047
+ 789 427
= 1049 8
+ 55 789
+ 51 427
+ 1051 1052
= 1053 437
imp 1050 1054
imp 400 1055
all 1056
+ 802 448
= 1058 8
+ 55 802
+ 51 448
+ 1060 1061
= 1062 217
imp 1059 1063
imp 442 1064
all 1065
all 1066
+ 1021 96
= 1068 8
+ 55 1021
+ 1070 473
= 1071 217
imp 1069 1072
imp 442 1073
all 1074
all 1075
all 1076
spec 489 769 502
spec 1077 387 1078
spec 1067 54 1079
spec 1057 387 1080
spec 1048 8 1081
mp 400 1082 508
+ 768 386
= 1084 386
+ 776 404
= 1086 404
+ 863 562
= 1088 562
imp 1087 1089
imp 678 1090
+ 788 426
= 1092 8
+ 870 571
= 1094 686
imp 1093 1095
imp 678 1096
all 1097
+ 801 447
= 1099 8
+ 878 581
= 1101 217
imp 1100 1102
imp 691 1103
all 1104
all 1105
+ 1020 96
= 1107 8
+ 51 1020
+ 1109 473
= 1110 217
imp 1108 1111
imp 691 1112
all 1113
all 1114
all 1115
spec 713 768 714
spec 1116 386 1117
spec 1106 1 1118
spec 1098 386 1119
spec 1091 20 1120
mp 678 1121 720
+ 767 385
= 1123 385
+ 775 403
= 1125 403
+ 902 633
= 1127 633
imp 1126 1128
imp 559 1129
+ 787 425
= 1131 8
+ 909 642
= 1133 437
imp 1132 1134
imp 559 1135
all 1136
+ 800 446
= 1138 8
+ 917 651
= 1140 217
imp 1139 1141
imp 578 1142
all 1143
all 1144
+ 1019 96
= 1146 8
+ 51 1019
+ 1148 592
= 1149 217
imp 1147 1150
imp 578 1151
all 1152
all 1153
all 1154
spec 608 767 621
spec 1155 385 1156
spec 1145 54 1157
spec 1137 385 1158
spec 1130 96 1159
mp 559 1160 627
+ 929 679
= 1162 679
imp 559 1163
imp 678 1164
= 558 8
= 1162 686
imp 1166 1167
imp 678 1168
all 1169
= 1162 217
imp 1166 1171
imp 691 1172
all 1173
all 1174
+ 1 96
= 1176 8
+ 929 473
= 1178 217
imp 1177 1179
imp 691 1180
all 1181
all 1182
all 1183
spec 713 1 714
spec 1184 54 1185
spec 1175 1 1186
spec 1170 54 1187
spec 1165 111 1188
mp 678 1189 720
mp 559 1190 627
mp 1124 1161 1191
mp 1085 1122 1192
mp 1040 1083 1193
mp 985 1038 1194
= 245 982
= 8 980
+ 390 986
= 20 1198
+ 1198 0
= 309 1200
imp 746 1201
imp 1199 1202
= 326 0
= 327 11
imp 1204 1205
imp 186 1206
all 1207
= 111 8
= 117 11
imp 187 1210
imp 1209 1211
all 1212
all 1213
spec 194 8 231
spec 1214 245 1215
spec 1208 980 1216
spec 1203 982 1217
= 0 1198
= 1198 0
+ 1 8
spec 6 8 231
+ 1 979
+ 1 986
= 1224 5
= 986 0
+ 8 1
add0 8
law 1228
+ 8 769
+ 20 777
= 1231 28
= 777 0
add0 1
law 1234
+ 1 768
+ 1 776
= 1237 5
= 776 0
+ 1 767
+ 1 775
= 1241 5
= 775 0
= 775 2
spec 52 111 231
refl 767
law 1246
subst 1244 376 1 1245 1247
subst 1243 677 1 1235 1248
refl 1240
law 1250
subst 1242 767 1 1249 1251
+ 0 775
= 776 1253
spec 52 96 231
refl 768
law 1256
subst 1254 391 1 1255 1257
subst 1239 1240 677 1252 1258
subst 1239 677 1 1235 1259
refl 1236
law 1261
subst 1238 768 1 1260 1262
+ 0 776
= 777 1264
spec 52 20 231
refl 769
law 1267
subst 1265 199 1 1266 1268
subst 1233 1236 677 1263 1269
subst 1233 677 1 1235 1270
refl 1230
law 1272
subst 1232 769 1 1271 1273
+ 0 777
= 986 1275
spec 56 8 231
refl 979
law 1278
subst 1276 373 8 1277 1279
subst 1226 1230 1227 1274 1280
subst 1226 1227 8 1229 1281
refl 1223
law 1283
subst 1225 979 8 1282 1284
+ 0 986
= 1198 1286
spec 52 0 231
refl 980
law 1289
subst 1287 51 1 1288 1290
subst 1220 1223 1221 1285 1291
subst 1220 1221 8 1222 1292
subst 1219 980 8 1293 1290
mp 1197 1218 1294
+ 54 111
= 1296 0
+ 199 392
+ 390 1298
+ 51 1299
+ 375 767
+ 199 1301
+ 390 1302
+ 51 1303
+ 1300 1304
+ 1299 1303
= 1306 981
+ 391 407
+ 199 1308
+ 401 775
+ 391 1310
+ 199 1311
+ 1309 1312
= 1313 987
+ 51 1309
+ 51 1312
+ 1315 1316
= 1317 991
imp 1314 1318
imp 678 1319
+ 376 429
+ 391 1321
+ 423 787
+ 376 1323
+ 391 1324
+ 1322 1325
= 1326 8
+ 51 1322
+ 51 1325
+ 1328 1329
= 1330 686
imp 1327 1331
imp 678 1332
all 1333
+ 402 450
+ 376 1335
+ 443 800
+ 402 1337
+ 376 1338
+ 1336 1339
= 1340 8
+ 51 1336
+ 51 1339
+ 1342 1343
= 1344 217
imp 1341 1345
imp 691 1346
all 1347
all 1348
+ 445 466
+ 424 1350
+ 402 1351
+ 1352 96
= 1353 8
+ 51 1352
+ 1355 473
= 1356 217
imp 1354 1357
imp 691 1358
all 1359
all 1360
all 1361
spec 713 1299 714
spec 1362 1303 1363
spec 1349 1 1364
spec 1334 981 1365
spec 1320 0 1366
mp 678 1367 720
+ 1298 1302
= 1369 387
+ 1308 1311
= 1371 405
+ 51 1308
+ 51 1311
+ 1373 1374
= 1375 1044
imp 1372 1376
imp 678 1377
+ 1321 1324
= 1379 8
+ 51 1321
+ 51 1324
+ 1381 1382
= 1383 686
imp 1380 1384
imp 678 1385
all 1386
+ 1335 1338
= 1388 8
+ 51 1335
+ 51 1338
+ 1390 1391
= 1392 217
imp 1389 1393
imp 691 1394
all 1395
all 1396
+ 1351 96
= 1398 8
+ 51 1351
+ 1400 473
= 1401 217
imp 1399 1402
imp 691 1403
all 1404
all 1405
all 1406
spec 713 1298 714
spec 1407 1302 1408
spec 1397 1 1409
spec 1387 387 1410
spec 1378 8 1411
mp 678 1412 720
+ 392 1301
= 1414 386
+ 407 1310
= 1416 404
+ 51 407
+ 51 1310
+ 1418 1419
= 1420 562
imp 1417 1421
imp 678 1422
+ 429 1323
= 1424 8
+ 51 429
+ 51 1323
+ 1426 1427
= 1428 686
imp 1425 1429
imp 678 1430
all 1431
+ 450 1337
= 1433 8
+ 51 450
+ 51 1337
+ 1435 1436
= 1437 217
imp 1434 1438
imp 691 1439
all 1440
all 1441
+ 1350 96
= 1443 8
+ 51 1350
+ 1445 473
= 1446 217
imp 1444 1447
imp 691 1448
all 1449
all 1450
all 1451
spec 713 392 714
spec 1452 1301 1453
spec 1442 1 1454
spec 1432 386 1455
spec 1423 20 1456
mp 678 1457 720
+ 55 775
+ 634 1459
= 1460 633
imp 901 1461
imp 559 1462
+ 55 787
+ 643 1464
= 1465 437
imp 908 1466
imp 559 1467
all 1468
+ 55 800
+ 652 1470
= 1471 217
imp 916 1472
imp 578 1473
all 1474
all 1475
+ 51 466
+ 1477 592
= 1478 217
imp 660 1479
imp 578 1480
all 1481
all 1482
all 1483
spec 608 385 621
spec 1484 767 1485
spec 1476 54 1486
spec 1469 385 1487
spec 1463 96 1488
mp 559 1489 627
mp 899 1490 949
mp 1415 1458 1491
mp 1370 1413 1492
mp 1307 1368 1493
= 96 1304
= 54 1300
+ 390 1309
= 54 1497
+ 1497 0
= 1296 1499
imp 275 1500
imp 1498 1501
= 54 8
= 207 0
= 490 11
imp 1504 1505
imp 1503 1506
all 1507
+ 54 20
= 1509 11
imp 187 1510
imp 1503 1511
all 1512
all 1513
spec 194 54 231
spec 1514 96 1515
spec 1508 1300 1516
spec 1502 1304 1517
= 54 1299
= 54 0
+ 390 0
= 54 1521
imp 1520 1522
spec 204 0 231
spec 203 54 1524
spec 1523 1299 1525
= 54 1298
= 54 200
imp 1520 1528
+ 391 0
= 8 1530
imp 88 1531
all 1532
spec 204 8 231
spec 1533 54 1534
spec 1529 1298 1535
= 54 392
= 54 1530
imp 1520 1538
+ 376 0
= 8 1540
imp 88 1541
all 1542
spec 204 20 231
spec 1543 54 1544
spec 1539 392 1545
= 54 385
= 54 1540
imp 1520 1548
+ 402 0
= 8 1550
imp 88 1551
all 1552
spec 204 96 231
spec 1553 54 1554
spec 1549 385 1555
= 54 54
= 54 1550
imp 1520 1558
+ 424 0
= 8 1560
imp 88 1561
all 1562
spec 204 111 231
spec 1563 54 1564
spec 1559 54 1565
refl 54
law 1567
mp 1557 1566 1568
mp 1547 1556 1569
mp 1537 1546 1570
mp 1527 1536 1571
mp 1519 1526 1572
mp 1496 1518 1573
+ 390 1312
= 0 1575
= 1575 0
spec 6 96 231
+ 1 1303
+ 1 1312
= 1580 5
= 1312 0
+ 1 1302
+ 1 1311
= 1584 5
= 1311 0
+ 1 1301
+ 1 1310
= 1588 5
= 1310 0
+ 96 1
add0 96
law 1592
+ 96 767
+ 111 775
= 1595 112
refl 1594
law 1597
subst 1596 767 1 1249 1598
= 1310 1253
spec 56 96 231
refl 1301
law 1602
subst 1600 375 96 1601 1603
subst 1590 1594 1591 1599 1604
subst 1590 1591 96 1593 1605
refl 1587
law 1607
subst 1589 1301 96 1606 1608
+ 0 1310
= 1311 1610
refl 1302
law 1612
subst 1611 199 1 1266 1613
subst 1586 1587 1176 1609 1614
subst 1586 1176 96 1578 1615
refl 1583
law 1617
subst 1585 1302 96 1616 1618
+ 0 1311
= 1312 1620
spec 52 8 231
refl 1303
law 1623
subst 1621 390 1 1622 1624
subst 1582 1583 1176 1619 1625
subst 1582 1176 96 1578 1626
refl 1579
law 1628
subst 1581 1303 96 1627 1629
+ 0 1312
= 1575 1631
refl 1304
law 1633
subst 1632 51 1 1288 1634
subst 1577 1579 1176 1630 1635
subst 1577 1176 96 1578 1636
subst 1576 1304 96 1637 1634
mp 1495 1574 1638
subst 1297 1305 982 1494 1639
spec 197 96 231
subst 746 697 982 1640 1641
mp 1196 1295 1642
subst 978 983 766 1195 1643
mp 955 977 1644
+ 373 778
= 0 1646
= 1646 0
add0 0
law 1649
+ 0 770
+ 8 778
= 1652 11
= 778 0
+ 1 769
+ 1 777
= 1656 5
refl 1655
law 1658
subst 1657 769 1 1271 1659
= 778 1275
refl 770
law 1662
subst 1661 390 1 1622 1663
subst 1654 1655 677 1660 1664
subst 1654 677 1 1235 1665
refl 1651
law 1667
subst 1653 770 1 1666 1668
+ 0 778
= 1646 1670
spec 56 0 231
refl 771
law 1673
subst 1671 55 0 1672 1674
subst 1648 1651 2 1669 1675
subst 1648 2 0 1650 1676
subst 1647 771 0 1677 1674
mp 954 1645 1678
subst 765 772 389 953 1679
mp 737 764 1680
= 697 0
+ 374 768
+ 390 1683
+ 51 1684
+ 1300 1685
+ 1299 1684
= 1687 394
+ 375 776
+ 199 1689
+ 1309 1690
= 1691 409
+ 51 1690
+ 1315 1693
= 1694 417
imp 1692 1695
imp 678 1696
+ 401 788
+ 391 1698
+ 1322 1699
= 1700 8
+ 51 1699
+ 1328 1702
= 1703 686
imp 1701 1704
imp 678 1705
all 1706
+ 423 801
+ 376 1708
+ 1336 1709
= 1710 8
+ 51 1709
+ 1342 1712
= 1713 217
imp 1711 1714
imp 691 1715
all 1716
all 1717
spec 1362 1684 1363
spec 1718 1 1719
spec 1707 394 1720
spec 1697 0 1721
mp 678 1722 720
+ 1298 1683
= 1724 393
+ 1308 1689
= 1726 408
+ 51 1689
+ 1373 1728
= 1729 515
imp 1727 1730
imp 678 1731
+ 1321 1698
= 1733 8
+ 51 1698
+ 1381 1735
= 1736 686
imp 1734 1737
imp 678 1738
all 1739
+ 1335 1708
= 1741 8
+ 51 1708
+ 1390 1743
= 1744 217
imp 1742 1745
imp 691 1746
all 1747
all 1748
spec 1407 1683 1408
spec 1749 1 1750
spec 1740 393 1751
spec 1732 8 1752
mp 678 1753 720
+ 392 768
= 1755 392
+ 407 776
= 1757 407
+ 55 776
+ 1418 1759
= 1760 563
imp 1758 1761
imp 559 1762
+ 429 788
= 1764 8
+ 55 788
+ 1426 1766
= 1767 437
imp 1765 1768
imp 559 1769
all 1770
+ 450 801
= 1772 8
+ 55 801
+ 1435 1774
= 1775 217
imp 1773 1776
imp 578 1777
all 1778
all 1779
+ 1445 592
= 1781 217
imp 1444 1782
imp 578 1783
all 1784
all 1785
all 1786
spec 608 392 621
spec 1787 768 1788
spec 1780 54 1789
spec 1771 392 1790
spec 1763 20 1791
mp 559 1792 627
+ 634 902
= 1794 634
imp 901 1795
imp 678 1796
+ 643 909
= 1798 686
imp 908 1799
imp 678 1800
all 1801
+ 652 917
= 1803 217
imp 916 1804
imp 691 1805
all 1806
all 1807
+ 1477 473
= 1809 217
imp 660 1810
imp 691 1811
all 1812
all 1813
all 1814
spec 713 385 714
spec 1815 767 1816
spec 1808 1 1817
spec 1802 385 1818
spec 1797 96 1819
mp 678 1820 720
mp 899 1821 949
mp 1756 1793 1822
mp 1725 1754 1823
mp 1688 1723 1824
= 20 1685
= 96 0
= 697 1499
imp 1827 1828
imp 1498 1829
= 1296 11
imp 275 1831
imp 1503 1832
all 1833
spec 1514 20 1515
spec 1834 1300 1835
spec 1830 1685 1836
mp 1496 1837 1573
+ 390 1690
= 0 1839
= 1839 0
+ 1 20
spec 6 20 231
+ 1 1684
+ 1 1690
= 1845 5
= 1690 0
+ 1 1683
+ 1 1689
= 1849 5
= 1689 0
+ 20 1
add0 20
law 1853
+ 20 768
+ 96 776
= 1856 97
refl 1855
law 1858
subst 1857 768 1 1260 1859
= 1689 1264
spec 56 20 231
refl 1683
law 1863
subst 1861 374 20 1862 1864
subst 1851 1855 1852 1860 1865
subst 1851 1852 20 1854 1866
refl 1848
law 1868
subst 1850 1683 20 1867 1869
+ 0 1689
= 1690 1871
refl 1684
law 1873
subst 1872 390 1 1622 1874
subst 1847 1848 1842 1870 1875
subst 1847 1842 20 1843 1876
refl 1844
law 1878
subst 1846 1684 20 1877 1879
+ 0 1690
= 1839 1881
refl 1685
law 1883
subst 1882 51 1 1288 1884
subst 1841 1844 1842 1880 1885
subst 1841 1842 20 1843 1886
subst 1840 1685 20 1887 1884
mp 1826 1838 1888
subst 1682 1686 395 1825 1889
spec 197 20 231
subst 740 1509 395 1890 1891
mp 736 1681 1892
subst 384 396 382 735 1893
refl 363
law 1895
subst 383 363 382 1894 1896
+ 51 770
+ 382 1898
+ 381 770
= 1900 381
+ 414 778
= 1902 414
+ 51 778
+ 419 1904
= 1905 419
imp 1903 1906
imp 400 1907
+ 424 377
+ 423 1909
+ 401 1910
+ 375 1911
+ 1912 790
= 1913 8
+ 55 1912
+ 51 790
+ 1915 1916
= 1917 437
imp 1914 1918
imp 400 1919
all 1920
+ 445 377
+ 443 1922
+ 423 1923
+ 401 1924
+ 1925 803
= 1926 8
+ 55 1925
+ 51 803
+ 1928 1929
= 1930 217
imp 1927 1931
imp 442 1932
all 1933
all 1934
+ 465 377
+ 463 1936
+ 443 1937
+ 423 1938
+ 1939 96
= 1940 8
+ 55 1939
+ 1942 473
= 1943 217
imp 1941 1944
imp 442 1945
all 1946
all 1947
all 1948
spec 489 381 502
spec 1949 770 1950
spec 1935 54 1951
spec 1921 381 1952
spec 1908 0 1953
mp 400 1954 508
+ 380 769
= 1956 380
+ 413 777
= 1958 413
+ 517 832
= 1960 517
imp 1959 1961
imp 400 1962
+ 1911 789
= 1964 8
+ 55 1911
+ 1966 839
= 1967 437
imp 1965 1968
imp 400 1969
all 1970
+ 1924 802
= 1972 8
+ 55 1924
+ 1974 847
= 1975 217
imp 1973 1976
imp 442 1977
all 1978
all 1979
+ 1938 96
= 1981 8
+ 55 1938
+ 1983 473
= 1984 217
imp 1982 1985
imp 442 1986
all 1987
all 1988
all 1989
spec 489 380 502
spec 1990 769 1991
spec 1980 54 1992
spec 1971 380 1993
spec 1963 8 1994
mp 400 1995 508
+ 379 768
= 1997 379
+ 412 776
= 1999 412
+ 565 863
= 2001 565
imp 2000 2002
imp 400 2003
+ 1910 788
= 2005 8
+ 55 1910
+ 2007 870
= 2008 437
imp 2006 2009
imp 400 2010
all 2011
+ 1923 801
= 2013 8
+ 55 1923
+ 2015 878
= 2016 217
imp 2014 2017
imp 442 2018
all 2019
all 2020
+ 1937 96
= 2022 8
+ 55 1937
+ 2024 473
= 2025 217
imp 2023 2026
imp 442 2027
all 2028
all 2029
all 2030
spec 489 379 502
spec 2031 768 2032
spec 2021 54 2033
spec 2012 379 2034
spec 2004 20 2035
mp 400 2036 508
+ 378 767
= 2038 378
+ 411 775
= 2040 411
+ 636 902
= 2042 636
imp 2041 2043
imp 400 2044
+ 1909 787
= 2046 8
+ 55 1909
+ 2048 909
= 2049 437
imp 2047 2050
imp 400 2051
all 2052
+ 1922 800
= 2054 8
+ 55 1922
+ 2056 917
= 2057 217
imp 2055 2058
imp 442 2059
all 2060
all 2061
+ 1936 96
= 2063 8
+ 55 1936
+ 2065 473
= 2066 217
imp 2064 2067
imp 442 2068
all 2069
all 2070
all 2071
spec 489 378 502
spec 2072 767 2073
spec 2062 54 2074
spec 2053 378 2075
spec 2045 96 2076
mp 400 2077 508
+ 377 1
= 2079 377
+ 681 929
= 2081 681
imp 2080 2082
imp 678 2083
= 2079 8
= 2081 686
imp 2085 2086
imp 678 2087
all 2088
= 2081 217
imp 2085 2090
imp 691 2091
all 2092
all 2093
+ 377 96
= 2095 8
+ 681 473
= 2097 217
imp 2096 2098
imp 691 2099
all 2100
all 2101
all 2102
spec 713 377 714
spec 2103 1 2104
spec 2094 1 2105
spec 2089 377 2106
spec 2084 111 2107
mp 678 2108 720
spec 3 377 231
mp 2080 2109 2110
mp 2039 2078 2111
mp 1998 2037 2112
mp 1957 1996 2113
mp 1901 1955 2114
= 1 1898
= 364 382
+ 373 414
= 300 2118
= 1 0
+ 2118 0
= 371 2121
imp 2120 2122
imp 2119 2123
= 324 8
+ 324 1
= 2126 11
imp 2120 2127
imp 2125 2128
all 2129
= 348 8
+ 348 20
= 2132 11
imp 187 2133
imp 2131 2134
all 2135
all 2136
spec 194 364 231
spec 2137 1 2138
spec 2130 382 2139
spec 2124 1898 2140
= 300 0
+ 54 307
+ 54 299
= 2144 0
+ 374 386
+ 373 2146
+ 55 2147
+ 1300 2148
+ 1299 2147
= 2150 381
+ 375 404
+ 374 2152
+ 1309 2153
= 2154 414
+ 55 2153
+ 1315 2156
= 2157 419
imp 2155 2158
imp 559 2159
+ 401 426
+ 375 2161
+ 1322 2162
= 2163 8
+ 55 2162
+ 1328 2165
= 2166 437
imp 2164 2167
imp 559 2168
all 2169
+ 423 447
+ 401 2171
+ 1336 2172
= 2173 8
+ 55 2172
+ 1342 2175
= 2176 217
imp 2174 2177
imp 578 2178
all 2179
all 2180
+ 1355 592
= 2182 217
imp 1354 2183
imp 578 2184
all 2185
all 2186
all 2187
spec 608 1299 621
spec 2188 2147 2189
spec 2181 54 2190
spec 2170 381 2191
spec 2160 0 2192
mp 559 2193 627
+ 1298 2146
= 2195 380
+ 1308 2152
= 2197 413
+ 55 2152
+ 1373 2199
= 2200 517
imp 2198 2201
imp 559 2202
+ 1321 2161
= 2204 8
+ 55 2161
+ 1381 2206
= 2207 437
imp 2205 2208
imp 559 2209
all 2210
+ 1335 2171
= 2212 8
+ 55 2171
+ 1390 2214
= 2215 217
imp 2213 2216
imp 578 2217
all 2218
all 2219
+ 1400 592
= 2221 217
imp 1399 2222
imp 578 2223
all 2224
all 2225
all 2226
spec 608 1298 621
spec 2227 2146 2228
spec 2220 54 2229
spec 2211 380 2230
spec 2203 8 2231
mp 559 2232 627
+ 392 386
= 2234 379
+ 407 404
= 2236 412
+ 55 404
+ 1418 2238
= 2239 565
imp 2237 2240
imp 559 2241
+ 429 426
= 2243 8
+ 55 426
+ 1426 2245
= 2246 437
imp 2244 2247
imp 559 2248
all 2249
+ 450 447
= 2251 8
+ 55 447
+ 1435 2253
= 2254 217
imp 2252 2255
imp 578 2256
all 2257
all 2258
spec 1787 386 1788
spec 2259 54 2260
spec 2250 379 2261
spec 2242 20 2262
mp 559 2263 627
+ 634 633
= 2265 636
imp 632 2266
imp 559 2267
+ 643 642
= 2269 437
imp 641 2270
imp 559 2271
all 2272
+ 652 651
= 2274 217
imp 650 2275
imp 578 2276
all 2277
all 2278
spec 1484 385 1485
spec 2279 54 2280
spec 2273 378 2281
spec 2268 96 2282
mp 559 2283 627
mp 630 2284 731
mp 2235 2264 2285
mp 2196 2233 2286
mp 2151 2194 2287
= 307 2148
= 299 0
= 2144 1499
imp 2290 2291
imp 1498 2292
= 323 0
+ 54 323
= 2295 11
imp 2294 2296
imp 1503 2297
all 2298
spec 1514 307 1515
spec 2299 1300 2300
spec 2293 2148 2301
mp 1496 2302 1573
+ 373 393
+ 55 2304
+ 2305 1304
+ 2304 1303
= 2307 2147
+ 374 408
+ 2309 1312
= 2310 2153
+ 55 2309
+ 2312 1316
= 2313 2156
imp 2311 2314
imp 400 2315
+ 375 430
+ 2317 1325
= 2318 8
+ 55 2317
+ 2320 1329
= 2321 437
imp 2319 2322
imp 400 2323
all 2324
+ 401 451
+ 2326 1339
= 2327 8
+ 55 2326
+ 2329 1343
= 2330 217
imp 2328 2331
imp 442 2332
all 2333
all 2334
+ 443 1350
+ 423 2336
+ 2337 96
= 2338 8
+ 55 2337
+ 2340 473
= 2341 217
imp 2339 2342
imp 442 2343
all 2344
all 2345
all 2346
spec 489 2304 502
spec 2347 1303 2348
spec 2335 54 2349
spec 2325 2147 2350
spec 2316 0 2351
mp 400 2352 508
+ 393 1302
= 2354 2146
+ 408 1311
= 2356 2152
+ 55 408
+ 2358 1374
= 2359 2199
imp 2357 2360
imp 400 2361
+ 430 1324
= 2363 8
+ 55 430
+ 2365 1382
= 2366 437
imp 2364 2367
imp 400 2368
all 2369
+ 451 1338
= 2371 8
+ 55 451
+ 2373 1391
= 2374 217
imp 2372 2375
imp 442 2376
all 2377
all 2378
+ 2336 96
= 2380 8
+ 55 2336
+ 2382 473
= 2383 217
imp 2381 2384
imp 442 2385
all 2386
all 2387
all 2388
spec 489 393 502
spec 2389 1302 2390
spec 2379 54 2391
spec 2370 2146 2392
spec 2362 8 2393
mp 400 2394 508
+ 563 1419
= 2396 2238
imp 1417 2397
imp 400 2398
+ 572 1427
= 2400 437
imp 1425 2401
imp 400 2402
all 2403
+ 582 1436
= 2405 217
imp 1434 2406
imp 442 2407
all 2408
all 2409
+ 55 1350
+ 2411 473
= 2412 217
imp 1444 2413
imp 442 2414
all 2415
all 2416
all 2417
spec 489 392 502
spec 2418 1301 2419
spec 2410 54 2420
spec 2404 386 2421
spec 2399 20 2422
mp 400 2423 508
mp 1415 2424 1491
mp 2355 2395 2425
mp 2308 2353 2426
= 306 2305
+ 373 2309
= 298 2429
+ 2429 0
= 299 2431
imp 275 2432
imp 2430 2433
= 322 8
= 323 11
imp 1504 2436
imp 2435 2437
all 2438
= 346 8
+ 346 20
= 2441 11
imp 187 2442
imp 2440 2443
all 2444
all 2445
spec 194 306 231
spec 2446 96 2447
spec 2439 2305 2448
spec 2434 1304 2449
= 298 0
+ 55 979
+ 2452 395
+ 979 394
= 2454 2304
+ 986 409
= 2456 2309
+ 55 986
+ 2458 417
= 2459 2312
imp 2457 2460
imp 400 2461
+ 996 431
= 2463 8
+ 55 996
+ 2465 435
= 2466 437
imp 2464 2467
imp 400 2468
all 2469
+ 1007 452
= 2471 8
+ 55 1007
+ 2473 456
= 2474 217
imp 2472 2475
imp 442 2476
all 2477
all 2478
+ 55 1022
+ 2480 473
= 2481 217
imp 1024 2482
imp 442 2483
all 2484
all 2485
all 2486
spec 489 979 502
spec 2487 394 2488
spec 2479 54 2489
spec 2470 2304 2490
spec 2462 0 2491
mp 400 2492 508
+ 769 393
= 2494 393
+ 777 408
= 2496 408
+ 1043 515
= 2498 2358
imp 2497 2499
imp 400 2500
+ 789 430
= 2502 8
+ 1051 524
= 2504 437
imp 2503 2505
imp 400 2506
all 2507
+ 802 451
= 2509 8
+ 1060 533
= 2511 217
imp 2510 2512
imp 442 2513
all 2514
all 2515
spec 1077 393 1078
spec 2516 54 2517
spec 2508 393 2518
spec 2501 8 2519
mp 400 2520 508
+ 768 392
= 2522 392
+ 776 407
= 2524 407
+ 863 563
= 2526 563
imp 2525 2527
imp 559 2528
+ 788 429
= 2530 8
+ 870 572
= 2532 437
imp 2531 2533
imp 559 2534
all 2535
+ 801 450
= 2537 8
+ 878 582
= 2539 217
imp 2538 2540
imp 578 2541
all 2542
all 2543
+ 1109 592
= 2545 217
imp 1108 2546
imp 578 2547
all 2548
all 2549
all 2550
spec 608 768 621
spec 2551 392 2552
spec 2544 54 2553
spec 2536 392 2554
spec 2529 20 2555
mp 559 2556 627
+ 902 634
= 2558 634
imp 1126 2559
imp 678 2560
+ 909 643
= 2562 686
imp 1132 2563
imp 678 2564
all 2565
+ 917 652
= 2567 217
imp 1139 2568
imp 691 2569
all 2570
all 2571
+ 1148 473
= 2573 217
imp 1147 2574
imp 691 2575
all 2576
all 2577
all 2578
spec 713 767 714
spec 2579 385 2580
spec 2572 1 2581
spec 2566 385 2582
spec 2561 96 2583
mp 678 2584 720
mp 1124 2585 1191
mp 2523 2557 2586
mp 2495 2521 2587
mp 2455 2493 2588
= 16 2452
+ 373 986
= 297 2591
+ 2591 0
= 298 2593
imp 740 2594
imp 2592 2595
= 321 8
= 322 11
imp 746 2598
imp 2597 2599
all 2600
= 345 8
+ 345 20
= 2603 11
imp 187 2604
imp 2602 2605
all 2606
all 2607
spec 194 16 231
spec 2608 130 2609
spec 2601 2452 2610
spec 2596 395 2611
= 297 0
+ 771 980
+ 770 979
= 2615 979
+ 778 986
= 2617 986
+ 782 990
= 2619 2458
imp 2618 2620
imp 400 2621
+ 790 996
= 2623 8
+ 794 1000
= 2625 437
imp 2624 2626
imp 400 2627
all 2628
+ 803 1007
= 2630 8
+ 807 1011
= 2632 217
imp 2631 2633
imp 442 2634
all 2635
all 2636
+ 402 1021
+ 2638 96
= 2639 8
+ 55 2638
+ 2641 473
= 2642 217
imp 2640 2643
imp 442 2644
all 2645
all 2646
all 2647
spec 489 770 502
spec 2648 979 2649
spec 2637 54 2650
spec 2629 979 2651
spec 2622 0 2652
mp 400 2653 508
+ 769 769
= 2655 769
+ 777 777
= 2657 777
+ 832 1043
= 2659 1043
imp 2658 2660
imp 559 2661
+ 789 789
= 2663 8
+ 839 1051
= 2665 437
imp 2664 2666
imp 559 2667
all 2668
+ 802 802
= 2670 8
+ 847 1060
= 2672 217
imp 2671 2673
imp 578 2674
all 2675
all 2676
+ 51 1021
+ 2678 592
= 2679 217
imp 1069 2680
imp 578 2681
all 2682
all 2683
all 2684
spec 608 769 621
spec 2685 769 2686
spec 2677 54 2687
spec 2669 769 2688
spec 2662 8 2689
mp 559 2690 627
+ 768 768
= 2692 768
+ 776 776
= 2694 776
+ 863 863
= 2696 863
imp 2695 2697
imp 678 2698
+ 788 788
= 2700 8
+ 870 870
= 2702 686
imp 2701 2703
imp 678 2704
all 2705
+ 801 801
= 2707 8
+ 878 878
= 2709 217
imp 2708 2710
imp 691 2711
all 2712
all 2713
spec 1116 768 1117
spec 2714 1 2715
spec 2706 768 2716
spec 2699 20 2717
mp 678 2718 720
+ 767 767
= 2720 767
+ 775 775
= 2722 775
+ 902 902
= 2724 902
imp 2723 2725
imp 678 2726
+ 787 787
= 2728 8
+ 909 909
= 2730 686
imp 2729 2731
imp 678 2732
all 2733
+ 800 800
= 2735 8
+ 917 917
= 2737 217
imp 2736 2738
imp 691 2739
all 2740
all 2741
spec 2579 767 2580
spec 2742 1 2743
spec 2734 767 2744
spec 2727 96 2745
mp 678 2746 720
+ 929 929
= 2748 929
imp 678 2749
imp 678 2750
= 677 8
= 2748 686
imp 2752 2753
imp 678 2754
all 2755
= 2748 217
imp 2752 2757
imp 691 2758
all 2759
all 2760
spec 1184 1 1185
spec 2761 1 2762
spec 2756 1 2763
spec 2751 111 2764
mp 678 2765 720
mp 678 2766 720
mp 2721 2747 2767
mp 2693 2719 2768
mp 2656 2691 2769
mp 2616 2654 2770
= 8 1646
+ 1646 0
= 297 2773
imp 187 2774
imp 2772 2775
= 321 11
imp 1827 2777
imp 40 2778
all 2779
spec 194 0 231
spec 193 8 2781
spec 2780 771 2782
spec 2776 980 2783
mp 954 2784 1678
mp 1197 2785 1294
subst 2613 2614 2452 2771 2786
mp 2590 2612 2787
mp 736 2788 1892
subst 2451 2453 2305 2589 2789
mp 2428 2450 2790
mp 1495 2791 1638
subst 2290 2306 2148 2427 2792
mp 2289 2303 2793
subst 2145 2149 382 2288 2794
spec 197 307 231
subst 2142 2143 382 2795 2796
mp 2117 2141 2797
= 1 770
= 1 1521
imp 2120 2800
spec 203 1 1524
spec 2801 770 2802
= 1 769
= 1 200
imp 2120 2805
spec 1533 1 1534
spec 2806 769 2807
= 1 768
= 1 1530
imp 2120 2810
spec 1543 1 1544
spec 2811 768 2812
= 1 767
= 1 1540
imp 2120 2815
spec 1553 1 1554
spec 2816 767 2817
= 1 1
= 1 1550
imp 2120 2820
spec 1563 1 1564
spec 2821 1 2822
refl 1
law 2824
mp 2819 2823 2825
mp 2814 2818 2826
mp 2809 2813 2827
mp 2804 2808 2828
mp 2799 2803 2829
mp 2116 2798 2830
subst 372 1899 382 2115 2831
subst 372 382 363 1897 2832
mp 369 370 2833
intro 2834
mp 320 367 2835
+ 310 0
= 2837 298
imp 2838 83
all 2839
imp 2840 83
+ 328 0
= 2842 322
imp 2843 83
all 2844
imp 2845 83
+ 322 8
= 334 2847
imp 2848 83
all 2849
imp 2850 83
imp 288 2851
imp 2846 2852
+ 753 0
= 2854 346
imp 2855 83
all 2856
imp 2857 83
+ 755 0
+ 346 8
= 2859 2860
imp 2861 83
all 2862
imp 2863 83
imp 92 2864
imp 2858 2865
all 2866
s 444
+ 207 2868
+ 2869 111
+ 2870 0
= 2871 96
imp 2872 83
all 2873
imp 2874 83
+ 2870 20
+ 2876 0
= 2877 119
imp 2878 83
all 2879
imp 2880 83
imp 92 2881
imp 2875 2882
all 2883
all 2884
spec 128 362 231
spec 2885 306 2886
spec 2867 130 2887
spec 2853 96 2888
= 11 245
imp 2890 83
all 2891
imp 2892 83
+ 309 0
= 2894 297
imp 2895 83
all 2896
imp 2897 83
+ 327 0
= 2899 321
imp 2900 83
all 2901
imp 2902 83
+ 321 8
= 2842 2904
imp 2905 83
all 2906
imp 2907 83
imp 92 2908
imp 2903 2909
+ 752 0
= 2911 345
imp 2912 83
all 2913
imp 2914 83
+ 968 0
+ 345 8
= 2916 2917
imp 2918 83
all 2919
imp 2920 83
imp 92 2921
imp 2915 2922
all 2923
+ 2869 0
= 2925 96
imp 2926 83
all 2927
imp 2928 83
+ 2869 20
+ 2930 0
= 2931 119
imp 2932 83
all 2933
imp 2934 83
imp 92 2935
imp 2929 2936
all 2937
all 2938
spec 128 361 231
spec 2939 16 2940
spec 2924 0 2941
spec 2910 130 2942
= 233 20
imp 2944 83
all 2945
imp 2946 83
+ 326 0
= 2948 8
imp 2949 83
all 2950
imp 2951 83
= 2899 21
imp 2953 83
all 2954
imp 2955 83
imp 2952 2956
imp 101 2957
+ 207 20
+ 2959 0
= 2960 119
imp 2961 83
all 2962
imp 2963 83
imp 92 2964
imp 258 2965
all 2966
all 2967
spec 128 8 231
spec 2968 0 2969
spec 126 245 2970
spec 2958 8 2971
imp 187 105
spec 94 8 231
spec 2973 0 2974
mp 88 2975 231
mp 92 2972 2976
= 245 8
imp 746 2952
spec 94 245 231
spec 2979 8 2980
refl 8
law 2982
subst 253 8 245 231 2983
mp 2978 2981 2984
mp 2947 2977 2985
mp 2898 2943 2986
spec 94 0 231
spec 93 130 2988
mp 259 2989 231
mp 2893 2987 2990
mp 2841 2889 2991
mp 283 2992 231
mp 316 2836 2993
mp 305 308 2994
intro 2995
mp 284 296 2996
mp 116 279 2997
= 233 96
imp 2999 83
all 3000
imp 3001 83
imp 3002 83
imp 2952 83
imp 3004 274
spec 184 96 231
spec 3005 20 3006
+ 310 96
s 3008
+ 3009 0
= 3010 3008
imp 3011 83
all 3012
imp 3013 83
+ 362 20
spec 143 3015 231
+ 298 232
+ 3017 0
= 3018 3008
imp 3019 83
all 3020
imp 3021 83
= 3010 3017
imp 3023 83
all 3024
imp 3025 83
+ 328 111
s 3027
+ 3028 0
+ 322 326
= 3029 3030
imp 3031 83
all 3032
imp 3033 83
+ 3030 0
= 3035 8
imp 3036 83
all 3037
imp 3038 83
= 3029 8
imp 3040 83
all 3041
imp 3042 83
imp 3039 3043
imp 3034 3044
+ 753 207
s 3046
+ 3047 0
= 3048 20
imp 3049 83
all 3050
imp 3051 83
= 3048 8
imp 3053 83
all 3054
imp 3055 83
imp 92 3056
imp 3052 3057
all 3058
+ 306 245
s 3015
spec 109 3061 231
spec 3059 3060 3062
spec 3045 3015 3063
+ 3061 1
= 3065 3060
spec 3024 1 231
+ 3009 1
= 3068 0
= 0 3017
= 3017 0
+ 2305 982
+ 2304 981
= 3073 381
+ 2309 987
= 3075 414
+ 2312 991
= 3077 419
imp 3076 3078
imp 400 3079
+ 2317 997
= 3081 8
+ 2320 1001
= 3083 437
imp 3082 3084
imp 400 3085
all 3086
+ 2326 1008
= 3088 8
+ 2329 1012
= 3090 217
imp 3089 3091
imp 442 3092
all 3093
all 3094
spec 2347 981 2348
spec 3095 54 3096
spec 3087 381 3097
spec 3080 0 3098
mp 400 3099 508
+ 393 387
= 3101 380
+ 408 405
= 3103 413
+ 2358 1044
= 3105 517
imp 3104 3106
imp 400 3107
+ 430 427
= 3109 8
+ 2365 1052
= 3111 437
imp 3110 3112
imp 400 3113
all 3114
+ 451 448
= 3116 8
+ 2373 1061
= 3118 217
imp 3117 3119
imp 442 3120
all 3121
all 3122
spec 2389 387 2390
spec 3123 54 3124
spec 3115 380 3125
spec 3108 8 3126
mp 400 3127 508
+ 563 562
= 3129 565
imp 2237 3130
imp 400 3131
+ 572 571
= 3133 437
imp 2244 3134
imp 400 3135
all 3136
+ 582 581
= 3138 217
imp 2252 3139
imp 442 3140
all 3141
all 3142
spec 2418 386 2419
spec 3143 54 3144
spec 3137 379 3145
spec 3132 20 3146
mp 400 3147 508
mp 2235 3148 2285
mp 3102 3128 3149
mp 3074 3100 3150
= 3017 2431
imp 746 3152
imp 2430 3153
= 3030 11
imp 1204 3155
imp 2435 3156
all 3157
spec 2446 245 2447
spec 3158 2305 3159
spec 3154 982 3160
mp 2428 3161 2790
mp 1196 3162 1642
subst 3071 3072 382 3151 3163
refl 3060
law 3165
subst 3070 3060 382 3164 3166
= 3061 382
= 3009 2118
= 3068 2121
imp 2120 3170
imp 3169 3171
= 3028 8
+ 3028 1
= 3174 11
imp 2120 3175
imp 3173 3176
all 3177
= 3047 8
+ 3047 20
= 3180 11
imp 187 3181
imp 3179 3182
all 3183
all 3184
spec 194 3061 231
spec 3185 1 3186
spec 3178 382 3187
spec 3172 1898 3188
= 3009 0
+ 54 3015
+ 54 3008
= 3192 0
= 3015 2148
= 3008 0
= 3192 1499
imp 3195 3196
imp 1498 3197
= 3027 0
+ 54 3027
= 3200 11
imp 3199 3201
imp 1503 3202
all 3203
spec 1514 3015 1515
spec 3204 1300 3205
spec 3198 2148 3206
mp 1496 3207 1573
+ 389 1685
+ 388 1684
= 3210 2147
+ 406 1690
= 3212 2153
+ 416 1693
= 3214 2156
imp 3213 3215
imp 400 3216
+ 428 1699
= 3218 8
+ 434 1702
= 3220 437
imp 3219 3221
imp 400 3222
all 3223
+ 449 1709
= 3225 8
+ 455 1712
= 3227 217
imp 3226 3228
imp 442 3229
all 3230
all 3231
spec 480 1684 503
spec 3232 54 3233
spec 3224 2147 3234
spec 3217 0 3235
mp 400 3236 508
+ 387 1683
= 3238 2146
+ 405 1689
= 3240 2152
+ 514 1728
= 3242 2199
imp 3241 3243
imp 400 3244
+ 427 1698
= 3246 8
+ 523 1735
= 3248 437
imp 3247 3249
imp 400 3250
all 3251
+ 448 1708
= 3253 8
+ 532 1743
= 3255 217
imp 3254 3256
imp 442 3257
all 3258
all 3259
spec 549 1683 550
spec 3260 54 3261
spec 3252 2146 3262
spec 3245 8 3263
mp 400 3264 508
+ 562 1759
= 3266 2238
imp 862 3267
imp 559 3268
+ 571 1766
= 3270 437
imp 869 3271
imp 559 3272
all 3273
+ 581 1774
= 3275 217
imp 877 3276
imp 578 3277
all 3278
all 3279
spec 599 768 622
spec 3280 54 3281
spec 3274 386 3282
spec 3269 20 3283
mp 559 3284 627
mp 860 3285 950
mp 3239 3265 3286
mp 3211 3237 3287
= 3008 741
imp 1827 3289
imp 739 3290
= 3027 11
imp 275 3292
imp 745 3293
all 3294
spec 760 20 761
spec 3295 389 3296
spec 3291 1685 3297
mp 737 3298 1680
mp 1826 3299 1888
subst 3195 3209 2148 3288 3300
mp 3194 3208 3301
subst 3193 2149 382 2288 3302
spec 197 3015 231
subst 3190 3191 382 3303 3304
mp 3168 3189 3305
mp 2116 3306 2830
subst 3069 1899 382 2115 3307
subst 3069 382 3060 3167 3308
mp 3066 3067 3309
intro 3310
mp 3026 3064 3311
+ 298 0
= 3313 310
imp 3314 83
all 3315
imp 3316 83
+ 322 0
= 3318 328
imp 3319 83
all 3320
imp 3321 83
+ 328 8
= 3035 3323
imp 3324 83
all 3325
imp 3326 83
imp 2952 3327
imp 3322 3328
+ 346 0
= 3330 753
imp 3331 83
all 3332
imp 3333 83
+ 2441 0
+ 753 8
= 3335 3336
imp 3337 83
all 3338
imp 3339 83
imp 92 3340
imp 3334 3341
all 3342
+ 111 207
+ 3344 751
+ 3345 0
= 3346 96
imp 3347 83
all 3348
imp 3349 83
+ 3345 20
+ 3351 0
= 3352 119
imp 3353 83
all 3354
imp 3355 83
imp 92 3356
imp 3350 3357
all 3358
all 3359
spec 128 306 231
spec 3360 362 3361
spec 3343 245 3362
spec 3329 20 3363
= 248 8
imp 3365 83
all 3366
imp 3367 83
+ 297 0
= 3369 309
imp 3370 83
all 3371
imp 3372 83
+ 321 0
= 3374 327
imp 3375 83
all 3376
imp 3377 83
+ 327 8
= 3318 3379
imp 3380 83
all 3381
imp 3382 83
imp 288 3383
imp 3378 3384
+ 345 0
= 3386 752
imp 3387 83
all 3388
imp 3389 83
+ 2603 0
+ 752 8
= 3391 3392
imp 3393 83
all 3394
imp 3395 83
imp 92 3396
imp 3390 3397
all 3398
+ 3344 0
= 3400 96
imp 3401 83
all 3402
imp 3403 83
+ 3344 20
+ 3405 0
= 3406 119
imp 3407 83
all 3408
imp 3409 83
imp 92 3410
imp 3404 3411
all 3412
all 3413
spec 128 16 231
spec 3414 361 3415
spec 3399 130 3416
spec 3385 0 3417
= 28 232
imp 3419 83
all 3420
imp 3421 83
= 28 96
imp 3423 83
all 3424
imp 3425 83
= 3374 119
imp 3427 83
all 3428
imp 3429 83
imp 105 3430
imp 3426 3431
+ 188 0
+ 111 8
= 3433 3434
imp 3435 83
all 3436
imp 3437 83
imp 92 3438
imp 266 3439
all 3440
spec 128 0 231
spec 127 8 3442
spec 3441 8 3443
spec 3432 245 3444
= 0 8
spec 93 8 2988
subst 253 8 0 231 2983
mp 3446 3447 3448
mp 158 3445 3449
spec 2973 245 2974
mp 246 3451 231
mp 3422 3450 3452
mp 3373 3418 3453
= 130 0
imp 740 288
spec 94 130 231
spec 3456 0 3457
refl 0
law 3459
subst 3446 0 130 231 3460
mp 3455 3458 3461
mp 3368 3454 3462
mp 3317 3364 3463
mp 3002 3464 231
mp 3022 3312 3465
mp 3014 3016 3466
intro 3467
mp 3003 3007 3468
mp 266 2998 3469
intro 3470
spec 294 111 295
+ 96 207
s 3473
+ 3474 0
= 3475 3473
imp 3476 83
all 3477
imp 3478 83
+ 20 111
spec 143 3480 231
+ 207 245
+ 3482 0
= 3483 3473
imp 3484 83
all 3485
imp 3486 83
= 3475 3482
imp 3488 83
all 3489
imp 3490 83
+ 111 206
s 3492
+ 3493 0
+ 206 232
= 3494 3495
imp 3496 83
all 3497
imp 3498 83
+ 3495 0
= 3500 8
imp 3501 83
all 3502
imp 3503 83
= 3494 8
imp 3505 83
all 3506
imp 3507 83
imp 3504 3508
imp 3499 3509
+ 207 444
s 3511
+ 3512 0
= 3513 20
imp 3514 83
all 3515
imp 3516 83
= 3513 8
imp 3518 83
all 3519
imp 3520 83
imp 92 3521
imp 3517 3522
all 3523
+ 111 130
s 3480
spec 109 3526 231
spec 3524 3525 3527
spec 3510 3480 3528
+ 3526 1
= 3530 3525
spec 3489 1 231
+ 3474 1
= 3533 0
+ 401 54
+ 391 3535
+ 374 3536
+ 390 3537
+ 51 3538
= 0 3482
= 3482 0
+ 401 1
+ 391 3542
+ 199 3543
+ 390 3544
+ 51 3545
+ 3546 395
+ 3545 394
= 3548 3538
+ 423 1
+ 376 3550
+ 391 3551
+ 199 3552
+ 3553 409
+ 423 54
+ 376 3555
+ 375 3556
+ 199 3557
= 3554 3558
+ 51 3553
+ 3560 417
+ 51 3558
= 3561 3562
imp 3559 3563
imp 678 3564
+ 443 1
+ 402 3566
+ 376 3567
+ 391 3568
+ 3569 431
= 3570 8
+ 51 3569
+ 3572 435
= 3573 686
imp 3571 3574
imp 678 3575
all 3576
+ 463 1
+ 424 3578
+ 402 3579
+ 376 3580
+ 3581 452
= 3582 8
+ 51 3581
+ 3584 456
= 3585 217
imp 3583 3586
imp 691 3587
all 3588
all 3589
* 54 464
+ 3591 1
+ 445 3592
+ 424 3593
+ 402 3594
+ 3595 96
= 3596 8
+ 51 3595
+ 3598 473
= 3599 217
imp 3597 3600
imp 691 3601
all 3602
all 3603
all 3604
spec 713 3545 714
spec 3605 394 3606
spec 3590 1 3607
spec 3577 3538 3608
spec 3565 0 3609
mp 678 3610 720
+ 3544 393
= 3612 3537
+ 3552 408
= 3614 3557
+ 51 3552
+ 3616 515
+ 51 3557
= 3617 3618
imp 3615 3619
imp 678 3620
+ 3568 430
= 3622 8
+ 51 3568
+ 3624 524
= 3625 686
imp 3623 3626
imp 678 3627
all 3628
+ 3580 451
= 3630 8
+ 51 3580
+ 3632 533
= 3633 217
imp 3631 3634
imp 691 3635
all 3636
all 3637
+ 3594 96
= 3639 8
+ 51 3594
+ 3641 473
= 3642 217
imp 3640 3643
imp 691 3644
all 3645
all 3646
all 3647
spec 713 3544 714
spec 3648 393 3649
spec 3638 1 3650
spec 3629 3537 3651
spec 3621 8 3652
mp 678 3653 720
+ 3543 392
= 3655 3536
+ 3551 407
= 3657 3556
+ 51 3551
+ 3659 563
+ 55 3556
= 3660 3661
imp 3658 3662
imp 559 3663
+ 3567 429
= 3665 8
+ 51 3567
+ 3667 572
= 3668 437
imp 3666 3669
imp 559 3670
all 3671
+ 3579 450
= 3673 8
+ 51 3579
+ 3675 582
= 3676 217
imp 3674 3677
imp 578 3678
all 3679
all 3680
+ 3593 96
= 3682 8
+ 51 3593
+ 3684 592
= 3685 217
imp 3683 3686
imp 578 3687
all 3688
all 3689
all 3690
spec 608 3543 621
spec 3691 392 3692
spec 3681 54 3693
spec 3672 3536 3694
spec 3664 20 3695
mp 559 3696 627
+ 3542 385
= 3698 3535
+ 3550 403
= 3700 3555
+ 51 3550
+ 3702 634
+ 51 3555
= 3703 3704
imp 3701 3705
imp 678 3706
+ 3566 425
= 3708 8
+ 51 3566
+ 3710 643
= 3711 686
imp 3709 3712
imp 678 3713
all 3714
+ 3578 446
= 3716 8
+ 51 3578
+ 3718 652
= 3719 217
imp 3717 3720
imp 691 3721
all 3722
all 3723
+ 3592 96
= 3725 8
+ 51 3592
+ 3727 473
= 3728 217
imp 3726 3729
imp 691 3730
all 3731
all 3732
all 3733
spec 713 3542 714
spec 3734 385 3735
spec 3724 1 3736
spec 3715 3535 3737
spec 3707 96 3738
mp 678 3739 720
+ 55 1
+ 3741 679
+ 55 54
= 3742 3743
imp 559 3744
imp 400 3745
= 3742 437
imp 1166 3747
imp 400 3748
all 3749
= 3742 217
imp 1166 3751
imp 442 3752
all 3753
all 3754
+ 3741 473
= 3756 217
imp 1177 3757
imp 442 3758
all 3759
all 3760
all 3761
spec 489 1 502
spec 3762 54 3763
spec 3755 54 3764
spec 3750 54 3765
spec 3746 111 3766
mp 400 3767 508
mp 559 3768 627
mp 3699 3740 3769
mp 3656 3697 3770
mp 3613 3654 3771
mp 3549 3611 3772
= 111 3546
+ 390 3553
= 207 3775
+ 3775 0
= 3482 3777
imp 740 3778
imp 3776 3779
= 206 8
= 3495 11
imp 746 3782
imp 3781 3783
all 3784
= 444 8
+ 444 20
= 3787 11
imp 187 3788
imp 3786 3789
all 3790
all 3791
spec 194 111 231
spec 3792 130 3793
spec 3785 3546 3794
spec 3780 395 3795
= 0 3775
= 3775 0
+ 1 111
spec 6 111 231
+ 1 3545
+ 1 3553
= 3802 5
= 3553 0
+ 1 3544
+ 1 3552
= 3806 5
= 3552 0
+ 1 3543
+ 1 3551
= 3810 5
= 3551 0
+ 1 3542
+ 1 3550
= 3814 5
= 3550 0
+ 111 1
add0 111
law 3818
= 3550 2
spec 56 111 231
refl 3542
law 3822
subst 3820 401 111 3821 3823
subst 3816 3817 111 3819 3824
refl 3813
law 3826
subst 3815 3542 111 3825 3827
+ 0 3550
= 3551 3829
refl 3543
law 3831
subst 3830 391 1 1255 3832
subst 3812 3813 3799 3828 3833
subst 3812 3799 111 3800 3834
refl 3809
law 3836
subst 3811 3543 111 3835 3837
+ 0 3551
= 3552 3839
refl 3544
law 3841
subst 3840 199 1 1266 3842
subst 3808 3809 3799 3838 3843
subst 3808 3799 111 3800 3844
refl 3805
law 3846
subst 3807 3544 111 3845 3847
+ 0 3552
= 3553 3849
refl 3545
law 3851
subst 3850 390 1 1622 3852
subst 3804 3805 3799 3848 3853
subst 3804 3799 111 3800 3854
refl 3801
law 3856
subst 3803 3545 111 3855 3857
+ 0 3553
= 3775 3859
refl 3546
law 3861
subst 3860 51 1 1288 3862
subst 3798 3801 3799 3858 3863
subst 3798 3799 111 3800 3864
subst 3797 3546 111 3865 3862
mp 3774 3796 3866
mp 736 3867 1892
subst 3541 3547 3539 3773 3868
refl 3525
law 3870
subst 3540 3525 3539 3869 3871
+ 3539 1898
+ 3538 770
= 3874 3538
+ 3558 778
= 3876 3558
+ 3562 1904
= 3878 3562
imp 3877 3879
imp 678 3880
+ 443 54
+ 402 3882
+ 401 3883
+ 391 3884
+ 3885 790
= 3886 8
+ 51 3885
+ 3888 1916
= 3889 686
imp 3887 3890
imp 678 3891
all 3892
+ 463 54
+ 424 3894
+ 423 3895
+ 376 3896
+ 3897 803
= 3898 8
+ 51 3897
+ 3900 1929
= 3901 217
imp 3899 3902
imp 691 3903
all 3904
all 3905
+ 3591 54
+ 445 3907
+ 443 3908
+ 402 3909
+ 3910 96
= 3911 8
+ 51 3910
+ 3913 473
= 3914 217
imp 3912 3915
imp 691 3916
all 3917
all 3918
all 3919
spec 713 3538 714
spec 3920 770 3921
spec 3906 1 3922
spec 3893 3538 3923
spec 3881 0 3924
mp 678 3925 720
+ 3537 769
= 3927 3537
+ 3557 777
= 3929 3557
+ 3618 832
= 3931 3618
imp 3930 3932
imp 678 3933
+ 3884 789
= 3935 8
+ 51 3884
+ 3937 839
= 3938 686
imp 3936 3939
imp 678 3940
all 3941
+ 3896 802
= 3943 8
+ 51 3896
+ 3945 847
= 3946 217
imp 3944 3947
imp 691 3948
all 3949
all 3950
+ 3909 96
= 3952 8
+ 51 3909
+ 3954 473
= 3955 217
imp 3953 3956
imp 691 3957
all 3958
all 3959
all 3960
spec 713 3537 714
spec 3961 769 3962
spec 3951 1 3963
spec 3942 3537 3964
spec 3934 8 3965
mp 678 3966 720
+ 3536 768
= 3968 3536
+ 3556 776
= 3970 3556
+ 3661 863
= 3972 3661
imp 3971 3973
imp 400 3974
+ 3883 788
= 3976 8
+ 55 3883
+ 3978 870
= 3979 437
imp 3977 3980
imp 400 3981
all 3982
+ 3895 801
= 3984 8
+ 55 3895
+ 3986 878
= 3987 217
imp 3985 3988
imp 442 3989
all 3990
all 3991
+ 3908 96
= 3993 8
+ 55 3908
+ 3995 473
= 3996 217
imp 3994 3997
imp 442 3998
all 3999
all 4000
all 4001
spec 489 3536 502
spec 4002 768 4003
spec 3992 54 4004
spec 3983 3536 4005
spec 3975 20 4006
mp 400 4007 508
+ 3535 767
= 4009 3535
+ 3555 775
= 4011 3555
+ 3704 902
= 4013 3704
imp 4012 4014
imp 678 4015
+ 3882 787
= 4017 8
+ 51 3882
+ 4019 909
= 4020 686
imp 4018 4021
imp 678 4022
all 4023
+ 3894 800
= 4025 8
+ 51 3894
+ 4027 917
= 4028 217
imp 4026 4029
imp 691 4030
all 4031
all 4032
+ 3907 96
= 4034 8
+ 51 3907
+ 4036 473
= 4037 217
imp 4035 4038
imp 691 4039
all 4040
all 4041
all 4042
spec 713 3535 714
spec 4043 767 4044
spec 4033 1 4045
spec 4024 3535 4046
spec 4016 96 4047
mp 678 4048 720
+ 3743 929
= 4050 3743
imp 400 4051
imp 400 4052
= 4050 437
imp 934 4054
imp 400 4055
all 4056
= 4050 217
imp 934 4058
imp 442 4059
all 4060
all 4061
+ 3743 473
= 4063 217
imp 698 4064
imp 442 4065
all 4066
all 4067
all 4068
spec 489 54 502
spec 4069 1 4070
spec 4062 54 4071
spec 4057 54 4072
spec 4053 111 4073
mp 400 4074 508
mp 400 4075 508
mp 4010 4049 4076
mp 3969 4008 4077
mp 3928 3967 4078
mp 3875 3926 4079
= 3526 3539
+ 390 3558
= 3474 4082
+ 4082 0
= 3533 4084
imp 2120 4085
imp 4083 4086
= 3493 8
+ 3493 1
= 4089 11
imp 2120 4090
imp 4088 4091
all 4092
= 3512 8
+ 3512 20
= 4095 11
imp 187 4096
imp 4094 4097
all 4098
all 4099
spec 194 3526 231
spec 4100 1 4101
spec 4093 3539 4102
spec 4087 1898 4103
= 3474 0
+ 54 3480
+ 54 3473
= 4107 0
+ 374 3543
+ 390 4109
+ 51 4110
+ 1300 4111
+ 1299 4110
= 4113 3538
+ 375 3551
+ 199 4115
+ 1309 4116
= 4117 3558
+ 51 4116
+ 1315 4119
= 4120 3562
imp 4118 4121
imp 678 4122
+ 401 3567
+ 391 4124
+ 1322 4125
= 4126 8
+ 51 4125
+ 1328 4128
= 4129 686
imp 4127 4130
imp 678 4131
all 4132
+ 423 3579
+ 376 4134
+ 1336 4135
= 4136 8
+ 51 4135
+ 1342 4138
= 4139 217
imp 4137 4140
imp 691 4141
all 4142
all 4143
spec 1362 4110 1363
spec 4144 1 4145
spec 4133 3538 4146
spec 4123 0 4147
mp 678 4148 720
+ 1298 4109
= 4150 3537
+ 1308 4115
= 4152 3557
+ 51 4115
+ 1373 4154
= 4155 3618
imp 4153 4156
imp 678 4157
+ 1321 4124
= 4159 8
+ 51 4124
+ 1381 4161
= 4162 686
imp 4160 4163
imp 678 4164
all 4165
+ 1335 4134
= 4167 8
+ 51 4134
+ 1390 4169
= 4170 217
imp 4168 4171
imp 691 4172
all 4173
all 4174
spec 1407 4109 1408
spec 4175 1 4176
spec 4166 3537 4177
spec 4158 8 4178
mp 678 4179 720
+ 392 3543
= 4181 3536
+ 407 3551
= 4183 3556
+ 55 3551
+ 1418 4185
= 4186 3661
imp 4184 4187
imp 559 4188
+ 429 3567
= 4190 8
+ 55 3567
+ 1426 4192
= 4193 437
imp 4191 4194
imp 559 4195
all 4196
+ 450 3579
= 4198 8
+ 55 3579
+ 1435 4200
= 4201 217
imp 4199 4202
imp 578 4203
all 4204
all 4205
spec 1787 3543 1788
spec 4206 54 4207
spec 4197 3536 4208
spec 4189 20 4209
mp 559 4210 627
+ 385 3542
= 4212 3535
+ 403 3550
= 4214 3555
+ 634 3702
= 4216 3704
imp 4215 4217
imp 678 4218
+ 425 3566
= 4220 8
+ 643 3710
= 4222 686
imp 4221 4223
imp 678 4224
all 4225
+ 446 3578
= 4227 8
+ 652 3718
= 4229 217
imp 4228 4230
imp 691 4231
all 4232
all 4233
spec 1815 3542 1816
spec 4234 1 4235
spec 4226 3535 4236
spec 4219 96 4237
mp 678 4238 720
+ 679 3741
= 4240 3743
imp 400 4241
imp 559 4242
= 4240 437
imp 934 4244
imp 559 4245
all 4246
= 4240 217
imp 934 4248
imp 578 4249
all 4250
all 4251
+ 679 592
= 4253 217
imp 698 4254
imp 578 4255
all 4256
all 4257
all 4258
spec 608 54 621
spec 4259 1 4260
spec 4252 54 4261
spec 4247 54 4262
spec 4243 111 4263
mp 559 4264 627
mp 400 4265 508
mp 4213 4239 4266
mp 4182 4211 4267
mp 4151 4180 4268
mp 4114 4149 4269
= 3480 4111
= 3473 0
= 4107 1499
imp 4272 4273
imp 1498 4274
= 3492 0
+ 54 3492
= 4277 11
imp 4276 4278
imp 1503 4279
all 4280
spec 1514 3480 1515
spec 4281 1300 4282
spec 4275 4111 4283
mp 1496 4284 1573
+ 1685 3546
+ 1684 3545
= 4287 4110
+ 1690 3553
= 4289 4116
+ 1693 3560
= 4291 4119
imp 4290 4292
imp 678 4293
+ 1699 3569
= 4295 8
+ 1702 3572
= 4297 686
imp 4296 4298
imp 678 4299
all 4300
+ 1709 3581
= 4302 8
+ 1712 3584
= 4304 217
imp 4303 4305
imp 691 4306
all 4307
all 4308
+ 443 1020
+ 402 4310
+ 4311 96
= 4312 8
+ 51 4311
+ 4314 473
= 4315 217
imp 4313 4316
imp 691 4317
all 4318
all 4319
all 4320
spec 713 1684 714
spec 4321 3545 4322
spec 4309 1 4323
spec 4301 4110 4324
spec 4294 0 4325
mp 678 4326 720
+ 1683 3544
= 4328 4109
+ 1689 3552
= 4330 4115
+ 1728 3616
= 4332 4154
imp 4331 4333
imp 678 4334
+ 1698 3568
= 4336 8
+ 1735 3624
= 4338 686
imp 4337 4339
imp 678 4340
all 4341
+ 1708 3580
= 4343 8
+ 1743 3632
= 4345 217
imp 4344 4346
imp 691 4347
all 4348
all 4349
+ 4310 96
= 4351 8
+ 51 4310
+ 4353 473
= 4354 217
imp 4352 4355
imp 691 4356
all 4357
all 4358
all 4359
spec 713 1683 714
spec 4360 3544 4361
spec 4350 1 4362
spec 4342 4109 4363
spec 4335 8 4364
mp 678 4365 720
+ 768 3543
= 4367 3543
+ 776 3551
= 4369 3551
+ 1759 3659
= 4371 4185
imp 4370 4372
imp 400 4373
+ 788 3567
= 4375 8
+ 1766 3667
= 4377 437
imp 4376 4378
imp 400 4379
all 4380
+ 801 3579
= 4382 8
+ 1774 3675
= 4384 217
imp 4383 4385
imp 442 4386
all 4387
all 4388
+ 55 1020
+ 4390 473
= 4391 217
imp 1108 4392
imp 442 4393
all 4394
all 4395
all 4396
spec 489 768 502
spec 4397 3543 4398
spec 4389 54 4399
spec 4381 3543 4400
spec 4374 20 4401
mp 400 4402 508
+ 767 3542
= 4404 3542
+ 775 3550
= 4406 3550
+ 902 3702
= 4408 3702
imp 4407 4409
imp 678 4410
+ 787 3566
= 4412 8
+ 909 3710
= 4414 686
imp 4413 4415
imp 678 4416
all 4417
+ 800 3578
= 4419 8
+ 917 3718
= 4421 217
imp 4420 4422
imp 691 4423
all 4424
all 4425
spec 2579 3542 2580
spec 4426 1 4427
spec 4418 3542 4428
spec 4411 96 4429
mp 678 4430 720
+ 929 3741
= 4432 3741
imp 678 4433
imp 559 4434
= 4432 437
imp 2752 4436
imp 559 4437
all 4438
= 4432 217
imp 2752 4440
imp 578 4441
all 4442
all 4443
+ 929 592
= 4445 217
imp 1177 4446
imp 578 4447
all 4448
all 4449
all 4450
spec 608 1 621
spec 4451 1 4452
spec 4444 54 4453
spec 4439 1 4454
spec 4435 111 4455
mp 559 4456 627
mp 678 4457 720
mp 4405 4431 4458
mp 4368 4403 4459
mp 4329 4366 4460
mp 4288 4327 4461
= 96 1839
+ 1839 0
= 3473 4464
imp 1504 4465
imp 4463 4466
= 206 0
= 3492 11
imp 4468 4469
imp 1209 4470
all 4471
= 207 8
= 2959 11
imp 187 4474
imp 4473 4475
all 4476
all 4477
spec 194 20 231
spec 4478 111 4479
spec 4472 1685 4480
spec 4467 3546 4481
mp 1826 4482 1888
mp 3774 4483 3866
subst 4272 4286 4111 4462 4484
mp 4271 4285 4485
subst 4108 4112 3539 4270 4486
spec 197 3480 231
subst 4105 4106 3539 4487 4488
mp 4081 4104 4489
mp 2116 4490 2830
subst 3534 3873 3539 4080 4491
subst 3534 3539 3525 3872 4492
mp 3531 3532 4493
intro 4494
mp 3491 3529 4495
+ 206 0
= 4497 111
imp 4498 83
all 4499
imp 4500 83
= 3500 3434
imp 4502 83
all 4503
imp 4504 83
imp 288 4505
imp 4501 4506
+ 444 0
= 4508 207
imp 4509 83
all 4510
imp 4511 83
+ 3787 0
+ 207 8
= 4513 4514
imp 4515 83
all 4516
imp 4517 83
imp 92 4518
imp 4512 4519
all 4520
+ 464 0
= 4522 96
imp 4523 83
all 4524
imp 4525 83
+ 464 20
+ 4527 0
= 4528 119
imp 4529 83
all 4530
imp 4531 83
imp 92 4532
imp 4526 4533
all 4534
all 4535
spec 128 111 231
spec 4536 20 4537
spec 4521 130 4538
spec 4507 111 4539
mp 258 4540 231
mp 252 4541 231
mp 3487 4496 4542
mp 3479 3481 4543
intro 4544
mp 262 3472 4545
mp 258 231 4546
mp 259 3471 4547
intro 4548
mp 262 3472 231
mp 258 4549 4550
mp 228 231 4551
intro 4552
+ 297 96
+ 4554 111
s 4555
+ 4556 0
= 4557 4555
imp 4558 83
all 4559
imp 4560 83
+ 16 20
+ 4562 96
spec 143 4563 231
= 312 4555
imp 4565 83
all 4566
imp 4567 83
= 4557 311
imp 4569 83
all 4570
imp 4571 83
+ 321 111
+ 4573 207
s 4574
+ 4575 0
= 4576 329
imp 4577 83
all 4578
imp 4579 83
= 4576 8
imp 4581 83
all 4582
imp 4583 83
imp 338 4584
imp 4580 4585
+ 345 207
+ 4587 206
s 4588
+ 4589 0
= 4590 20
imp 4591 83
all 4592
imp 4593 83
= 4590 8
imp 4595 83
all 4596
imp 4597 83
imp 92 4598
imp 4594 4599
all 4600
s 4563
spec 109 4602 231
spec 4601 363 4603
spec 4586 4563 4604
+ 4602 54
= 4606 363
spec 4570 54 231
+ 4556 54
= 4609 0
+ 2148 1300
+ 2147 1299
= 4612 381
+ 2153 1309
= 4614 414
+ 2156 1315
= 4616 419
imp 4615 4617
imp 400 4618
+ 2162 1322
= 4620 8
+ 2165 1328
= 4622 437
imp 4621 4623
imp 400 4624
all 4625
+ 2172 1336
= 4627 8
+ 2175 1342
= 4629 217
imp 4628 4630
imp 442 4631
all 4632
all 4633
+ 443 467
+ 423 4635
+ 4636 96
= 4637 8
+ 55 4636
+ 4639 473
= 4640 217
imp 4638 4641
imp 442 4642
all 4643
all 4644
all 4645
spec 489 2147 502
spec 4646 1299 4647
spec 4634 54 4648
spec 4626 381 4649
spec 4619 0 4650
mp 400 4651 508
+ 2146 1298
= 4653 380
+ 2152 1308
= 4655 413
+ 2199 1373
= 4657 517
imp 4656 4658
imp 400 4659
+ 2161 1321
= 4661 8
+ 2206 1381
= 4663 437
imp 4662 4664
imp 400 4665
all 4666
+ 2171 1335
= 4668 8
+ 2214 1390
= 4670 217
imp 4669 4671
imp 442 4672
all 4673
all 4674
+ 4635 96
= 4676 8
+ 55 4635
+ 4678 473
= 4679 217
imp 4677 4680
imp 442 4681
all 4682
all 4683
all 4684
spec 489 2146 502
spec 4685 1298 4686
spec 4675 54 4687
spec 4667 380 4688
spec 4660 8 4689
mp 400 4690 508
+ 2238 1418
= 4692 565
imp 561 4693
imp 400 4694
+ 2245 1426
= 4696 437
imp 570 4697
imp 400 4698
all 4699
+ 2253 1435
= 4701 217
imp 580 4702
imp 442 4703
all 4704
all 4705
+ 55 467
+ 4707 473
= 4708 217
imp 590 4709
imp 442 4710
all 4711
all 4712
all 4713
spec 489 386 502
spec 4714 392 4715
spec 4706 54 4716
spec 4700 379 4717
spec 4695 20 4718
mp 400 4719 508
mp 557 4720 732
mp 4654 4691 4721
mp 4613 4652 4722
= 4602 2148
+ 373 2153
= 4556 4725
+ 4725 0
= 4609 4727
imp 1520 4728
imp 4726 4729
= 4575 8
+ 4575 54
= 4732 11
imp 1520 4733
imp 4731 4734
all 4735
= 4589 8
+ 4589 20
= 4738 11
imp 187 4739
imp 4737 4740
all 4741
all 4742
spec 194 4602 231
spec 4743 54 4744
spec 4736 2148 4745
spec 4730 1300 4746
= 4556 0
+ 54 4563
+ 54 4555
= 4750 0
+ 374 1301
+ 373 4752
+ 55 4753
+ 1300 4754
+ 1299 4753
= 4756 2147
+ 375 1310
+ 374 4758
+ 1309 4759
= 4760 2153
+ 55 4759
+ 1315 4762
= 4763 2156
imp 4761 4764
imp 559 4765
+ 401 1323
+ 375 4767
+ 1322 4768
= 4769 8
+ 55 4768
+ 1328 4771
= 4772 437
imp 4770 4773
imp 559 4774
all 4775
+ 423 1337
+ 401 4777
+ 1336 4778
= 4779 8
+ 55 4778
+ 1342 4781
= 4782 217
imp 4780 4783
imp 578 4784
all 4785
all 4786
spec 2188 4753 2189
spec 4787 54 4788
spec 4776 2147 4789
spec 4766 0 4790
mp 559 4791 627
+ 1298 4752
= 4793 2146
+ 1308 4758
= 4795 2152
+ 55 4758
+ 1373 4797
= 4798 2199
imp 4796 4799
imp 559 4800
+ 1321 4767
= 4802 8
+ 55 4767
+ 1381 4804
= 4805 437
imp 4803 4806
imp 559 4807
all 4808
+ 1335 4777
= 4810 8
+ 55 4777
+ 1390 4812
= 4813 217
imp 4811 4814
imp 578 4815
all 4816
all 4817
spec 2227 4752 2228
spec 4818 54 4819
spec 4809 2146 4820
spec 4801 8 4821
mp 559 4822 627
+ 55 1310
+ 1418 4824
= 4825 2238
imp 1417 4826
imp 559 4827
+ 55 1323
+ 1426 4829
= 4830 437
imp 1425 4831
imp 559 4832
all 4833
+ 55 1337
+ 1435 4835
= 4836 217
imp 1434 4837
imp 578 4838
all 4839
all 4840
spec 1787 1301 1788
spec 4841 54 4842
spec 4834 386 4843
spec 4828 20 4844
mp 559 4845 627
mp 1415 4846 1491
mp 4794 4823 4847
mp 4757 4792 4848
= 4563 4754
= 4555 0
= 4750 1499
imp 4851 4852
imp 1498 4853
= 4574 0
+ 54 4574
= 4856 11
imp 4855 4857
imp 1503 4858
all 4859
spec 1514 4563 1515
spec 4860 1300 4861
spec 4854 4754 4862
mp 1496 4863 1573
+ 373 1683
+ 55 4865
+ 4866 1304
+ 4865 1303
= 4868 4753
+ 374 1689
+ 4870 1312
= 4871 4759
+ 55 4870
+ 4873 1316
= 4874 4762
imp 4872 4875
imp 400 4876
+ 375 1698
+ 4878 1325
= 4879 8
+ 55 4878
+ 4881 1329
= 4882 437
imp 4880 4883
imp 400 4884
all 4885
+ 401 1708
+ 4887 1339
= 4888 8
+ 55 4887
+ 4890 1343
= 4891 217
imp 4889 4892
imp 442 4893
all 4894
all 4895
+ 423 4310
+ 4897 96
= 4898 8
+ 55 4897
+ 4900 473
= 4901 217
imp 4899 4902
imp 442 4903
all 4904
all 4905
all 4906
spec 489 4865 502
spec 4907 1303 4908
spec 4896 54 4909
spec 4886 4753 4910
spec 4877 0 4911
mp 400 4912 508
+ 1683 1302
= 4914 4752
+ 1689 1311
= 4916 4758
+ 55 1689
+ 4918 1374
= 4919 4797
imp 4917 4920
imp 400 4921
+ 1698 1324
= 4923 8
+ 55 1698
+ 4925 1382
= 4926 437
imp 4924 4927
imp 400 4928
all 4929
+ 1708 1338
= 4931 8
+ 55 1708
+ 4933 1391
= 4934 217
imp 4932 4935
imp 442 4936
all 4937
all 4938
+ 55 4310
+ 4940 473
= 4941 217
imp 4352 4942
imp 442 4943
all 4944
all 4945
all 4946
spec 489 1683 502
spec 4947 1302 4948
spec 4939 54 4949
spec 4930 4752 4950
spec 4922 8 4951
mp 400 4952 508
+ 768 1301
= 4954 1301
+ 776 1310
= 4956 1310
+ 1759 1419
= 4958 4824
imp 4957 4959
imp 400 4960
+ 788 1323
= 4962 8
+ 1766 1427
= 4964 437
imp 4963 4965
imp 400 4966
all 4967
+ 801 1337
= 4969 8
+ 1774 1436
= 4971 217
imp 4970 4972
imp 442 4973
all 4974
all 4975
spec 4397 1301 4398
spec 4976 54 4977
spec 4968 1301 4978
spec 4961 20 4979
mp 400 4980 508
+ 902 1459
= 4982 1459
imp 2723 4983
imp 559 4984
+ 909 1464
= 4986 437
imp 2729 4987
imp 559 4988
all 4989
+ 917 1470
= 4991 217
imp 2736 4992
imp 578 4993
all 4994
all 4995
spec 1155 767 1156
spec 4996 54 4997
spec 4990 767 4998
spec 4985 96 4999
mp 559 5000 627
mp 2721 5001 2767
mp 4955 4981 5002
mp 4915 4953 5003
mp 4869 4913 5004
= 4562 4866
+ 373 4870
= 4554 5007
+ 5007 0
= 4555 5009
imp 275 5010
imp 5008 5011
= 4573 8
= 4574 11
imp 1504 5014
imp 5013 5015
all 5016
= 4587 8
+ 4587 20
= 5019 11
imp 187 5020
imp 5018 5021
all 5022
all 5023
spec 194 4562 231
spec 5024 96 5025
spec 5017 4866 5026
spec 5012 1304 5027
= 4554 0
+ 2452 1685
+ 979 1684
= 5031 4865
+ 986 1690
= 5033 4870
+ 2458 1693
= 5035 4873
imp 5034 5036
imp 400 5037
+ 996 1699
= 5039 8
+ 2465 1702
= 5041 437
imp 5040 5042
imp 400 5043
all 5044
+ 1007 1709
= 5046 8
+ 2473 1712
= 5048 217
imp 5047 5049
imp 442 5050
all 5051
all 5052
spec 2487 1684 2488
spec 5053 54 5054
spec 5045 4865 5055
spec 5038 0 5056
mp 400 5057 508
+ 769 1683
= 5059 1683
+ 777 1689
= 5061 1689
+ 1043 1728
= 5063 4918
imp 5062 5064
imp 400 5065
+ 789 1698
= 5067 8
+ 1051 1735
= 5069 437
imp 5068 5070
imp 400 5071
all 5072
+ 802 1708
= 5074 8
+ 1060 1743
= 5076 217
imp 5075 5077
imp 442 5078
all 5079
all 5080
spec 1077 1683 1078
spec 5081 54 5082
spec 5073 1683 5083
spec 5066 8 5084
mp 400 5085 508
+ 863 1759
= 5087 1759
imp 2695 5088
imp 559 5089
+ 870 1766
= 5091 437
imp 2701 5092
imp 559 5093
all 5094
+ 878 1774
= 5096 217
imp 2708 5097
imp 578 5098
all 5099
all 5100
spec 2551 768 2552
spec 5101 54 5102
spec 5095 768 5103
spec 5090 20 5104
mp 559 5105 627
mp 2693 5106 2768
mp 5060 5086 5107
mp 5032 5058 5108
= 4554 2593
imp 1827 5110
imp 2592 5111
= 4573 11
imp 275 5113
imp 2597 5114
all 5115
spec 2608 20 2609
spec 5116 2452 5117
spec 5112 1685 5118
mp 2590 5119 2787
mp 1826 5120 1888
subst 5029 5030 4866 5109 5121
mp 5006 5028 5122
mp 1495 5123 1638
subst 4851 4867 4754 5005 5124
mp 4850 4864 5125
subst 4751 4755 2148 4849 5126
spec 197 4563 231
subst 4748 4749 2148 5127 5128
mp 4724 4747 5129
mp 1496 5130 1573
subst 4610 4611 382 4723 5131
subst 4610 382 363 1897 5132
mp 4607 4608 5133
intro 5134
mp 4572 4605 5135
= 2837 4554
imp 5137 83
all 5138
imp 5139 83
= 2842 4573
imp 5141 83
all 5142
imp 5143 83
+ 4573 8
= 334 5145
imp 5146 83
all 5147
imp 5148 83
imp 288 5149
imp 5144 5150
= 2854 4587
imp 5152 83
all 5153
imp 5154 83
+ 4587 8
= 2859 5156
imp 5157 83
all 5158
imp 5159 83
imp 92 5160
imp 5155 5161
all 5162
spec 2885 4562 2886
spec 5163 130 5164
spec 5151 96 5165
= 11 96
imp 5167 83
all 5168
imp 5169 83
spec 2910 20 2942
mp 2898 5171 2986
spec 93 20 2988
mp 253 5173 231
mp 5170 5172 5174
mp 5140 5166 5175
mp 283 5176 231
mp 4568 5136 5177
mp 4561 4564 5178
intro 5179
mp 284 296 5180
mp 116 279 5181
+ 3344 96
s 5183
+ 5184 0
= 5185 5183
imp 5186 83
all 5187
imp 5188 83
spec 143 2603 231
+ 3482 232
+ 5191 0
= 5192 5183
imp 5193 83
all 5194
imp 5195 83
= 5185 5191
imp 5197 83
all 5198
imp 5199 83
+ 207 206
+ 5201 111
s 5202
+ 5203 0
+ 3495 326
= 5204 5205
imp 5206 83
all 5207
imp 5208 83
+ 5205 0
= 5210 8
imp 5211 83
all 5212
imp 5213 83
= 5204 8
imp 5215 83
all 5216
imp 5217 83
imp 5214 5218
imp 5209 5219
+ 206 444
+ 5221 207
s 5222
+ 5223 0
= 5224 20
imp 5225 83
all 5226
imp 5227 83
= 5224 8
imp 5229 83
all 5230
imp 5231 83
imp 92 5232
imp 5228 5233
all 5234
+ 3525 245
s 2603
spec 109 5237 231
spec 5235 5236 5238
spec 5220 2603 5239
+ 5237 54
= 5241 5236
spec 5198 54 231
+ 5184 54
= 5244 0
+ 401 377
+ 375 5246
+ 374 5247
+ 390 5248
+ 51 5249
= 0 5191
= 5191 0
+ 3539 982
+ 3538 981
= 5254 5249
+ 3558 987
+ 423 377
+ 401 5257
+ 375 5258
+ 199 5259
= 5256 5260
+ 3562 991
+ 51 5260
= 5262 5263
imp 5261 5264
imp 678 5265
+ 3885 997
= 5267 8
+ 3888 1001
= 5269 686
imp 5268 5270
imp 678 5271
all 5272
+ 3897 1008
= 5274 8
+ 3900 1012
= 5276 217
imp 5275 5277
imp 691 5278
all 5279
all 5280
spec 3920 981 3921
spec 5281 1 5282
spec 5273 5249 5283
spec 5266 0 5284
mp 678 5285 720
+ 3537 387
= 5287 5248
+ 3557 405
= 5289 5259
+ 3618 1044
+ 51 5259
= 5291 5292
imp 5290 5293
imp 678 5294
+ 3884 427
= 5296 8
+ 3937 1052
= 5298 686
imp 5297 5299
imp 678 5300
all 5301
+ 3896 448
= 5303 8
+ 3945 1061
= 5305 217
imp 5304 5306
imp 691 5307
all 5308
all 5309
spec 3961 387 3962
spec 5310 1 5311
spec 5302 5248 5312
spec 5295 8 5313
mp 678 5314 720
+ 3536 386
= 5316 5247
+ 3556 404
= 5318 5258
+ 3661 562
+ 55 5258
= 5320 5321
imp 5319 5322
imp 400 5323
+ 3883 426
= 5325 8
+ 3978 571
= 5327 437
imp 5326 5328
imp 400 5329
all 5330
+ 3895 447
= 5332 8
+ 3986 581
= 5334 217
imp 5333 5335
imp 442 5336
all 5337
all 5338
spec 4002 386 4003
spec 5339 54 5340
spec 5331 5247 5341
spec 5324 20 5342
mp 400 5343 508
+ 3535 385
= 5345 5246
+ 3555 403
= 5347 5257
+ 3704 633
+ 55 5257
= 5349 5350
imp 5348 5351
imp 559 5352
+ 3882 425
= 5354 8
+ 4019 642
= 5356 437
imp 5355 5357
imp 559 5358
all 5359
+ 3894 446
= 5361 8
+ 4027 651
= 5363 217
imp 5362 5364
imp 578 5365
all 5366
all 5367
+ 4036 592
= 5369 217
imp 4035 5370
imp 578 5371
all 5372
all 5373
all 5374
spec 608 3535 621
spec 5375 385 5376
spec 5368 54 5377
spec 5360 5246 5378
spec 5353 96 5379
mp 559 5380 627
+ 3743 679
+ 55 377
= 5382 5383
imp 676 5384
imp 400 5385
= 5382 437
imp 685 5387
imp 400 5388
all 5389
= 5382 217
imp 685 5391
imp 442 5392
all 5393
all 5394
spec 4069 54 4070
spec 5395 54 5396
spec 5390 377 5397
spec 5386 111 5398
mp 400 5399 508
mp 676 5400 730
mp 5346 5381 5401
mp 5317 5344 5402
mp 5288 5315 5403
mp 5255 5286 5404
= 3525 3539
= 3482 4082
= 5191 4084
imp 746 5408
imp 5407 5409
= 3495 8
= 5205 11
imp 1204 5412
imp 5411 5413
all 5414
+ 444 326
= 5416 8
+ 5416 20
= 5418 11
imp 187 5419
imp 5417 5420
all 5421
all 5422
spec 194 3525 231
spec 5423 245 5424
spec 5415 3539 5425
spec 5410 982 5426
mp 5406 5427 3869
mp 1196 5428 1642
subst 5252 5253 5250 5405 5429
refl 5236
law 5431
subst 5251 5236 5250 5430 5432
+ 375 3535
+ 374 5434
+ 390 5435
+ 51 5436
+ 5437 1300
+ 5436 1299
= 5439 5249
+ 401 3555
+ 375 5441
+ 199 5442
+ 5443 1309
= 5444 5260
+ 51 5443
+ 5446 1315
= 5447 5263
imp 5445 5448
imp 678 5449
+ 423 3882
+ 401 5451
+ 391 5452
+ 5453 1322
= 5454 8
+ 51 5453
+ 5456 1328
= 5457 686
imp 5455 5458
imp 678 5459
all 5460
+ 443 3894
+ 423 5462
+ 376 5463
+ 5464 1336
= 5465 8
+ 51 5464
+ 5467 1342
= 5468 217
imp 5466 5469
imp 691 5470
all 5471
all 5472
+ 463 3907
+ 443 5474
+ 402 5475
+ 5476 96
= 5477 8
+ 51 5476
+ 5479 473
= 5480 217
imp 5478 5481
imp 691 5482
all 5483
all 5484
all 5485
spec 713 5436 714
spec 5486 1299 5487
spec 5473 1 5488
spec 5461 5249 5489
spec 5450 0 5490
mp 678 5491 720
+ 5435 1298
= 5493 5248
+ 5442 1308
= 5495 5259
+ 51 5442
+ 5497 1373
= 5498 5292
imp 5496 5499
imp 678 5500
+ 5452 1321
= 5502 8
+ 51 5452
+ 5504 1381
= 5505 686
imp 5503 5506
imp 678 5507
all 5508
+ 5463 1335
= 5510 8
+ 51 5463
+ 5512 1390
= 5513 217
imp 5511 5514
imp 691 5515
all 5516
all 5517
+ 5475 96
= 5519 8
+ 51 5475
+ 5521 473
= 5522 217
imp 5520 5523
imp 691 5524
all 5525
all 5526
all 5527
spec 713 5435 714
spec 5528 1298 5529
spec 5518 1 5530
spec 5509 5248 5531
spec 5501 8 5532
mp 678 5533 720
+ 5434 392
= 5535 5247
+ 5441 407
= 5537 5258
+ 55 5441
+ 5539 1418
= 5540 5321
imp 5538 5541
imp 400 5542
+ 5451 429
= 5544 8
+ 55 5451
+ 5546 1426
= 5547 437
imp 5545 5548
imp 400 5549
all 5550
+ 5462 450
= 5552 8
+ 55 5462
+ 5554 1435
= 5555 217
imp 5553 5556
imp 442 5557
all 5558
all 5559
+ 5474 96
= 5561 8
+ 55 5474
+ 5563 473
= 5564 217
imp 5562 5565
imp 442 5566
all 5567
all 5568
all 5569
spec 489 5434 502
spec 5570 392 5571
spec 5560 54 5572
spec 5551 5247 5573
spec 5543 20 5574
mp 400 5575 508
+ 55 3555
+ 5577 634
= 5578 5350
imp 5348 5579
imp 400 5580
+ 55 3882
+ 5582 643
= 5583 437
imp 5355 5584
imp 400 5585
all 5586
+ 55 3894
+ 5588 652
= 5589 217
imp 5362 5590
imp 442 5591
all 5592
all 5593
+ 55 3907
+ 5595 473
= 5596 217
imp 4035 5597
imp 442 5598
all 5599
all 5600
all 5601
spec 489 3535 502
spec 5602 385 5603
spec 5594 54 5604
spec 5587 5246 5605
spec 5581 96 5606
mp 400 5607 508
mp 5346 5608 5401
mp 5536 5576 5609
mp 5494 5534 5610
mp 5440 5492 5611
= 5237 5437
+ 390 5443
= 5184 5614
+ 5614 0
= 5244 5616
imp 1520 5617
imp 5615 5618
= 5203 8
+ 5203 54
= 5621 11
imp 1520 5622
imp 5620 5623
all 5624
= 5223 8
+ 5223 20
= 5627 11
imp 187 5628
imp 5626 5629
all 5630
all 5631
spec 194 5237 231
spec 5632 54 5633
spec 5625 5437 5634
spec 5619 1300 5635
= 5184 0
+ 54 2603
+ 54 5183
= 5639 0
+ 375 3542
+ 374 5641
+ 390 5642
+ 51 5643
+ 1300 5644
+ 1299 5643
= 5646 5436
+ 401 3550
+ 375 5648
+ 199 5649
+ 1309 5650
= 5651 5443
+ 51 5650
+ 1315 5653
= 5654 5446
imp 5652 5655
imp 678 5656
+ 423 3566
+ 401 5658
+ 391 5659
+ 1322 5660
= 5661 8
+ 51 5660
+ 1328 5663
= 5664 686
imp 5662 5665
imp 678 5666
all 5667
+ 443 3578
+ 423 5669
+ 376 5670
+ 1336 5671
= 5672 8
+ 51 5671
+ 1342 5674
= 5675 217
imp 5673 5676
imp 691 5677
all 5678
all 5679
spec 1362 5643 1363
spec 5680 1 5681
spec 5668 5436 5682
spec 5657 0 5683
mp 678 5684 720
+ 1298 5642
= 5686 5435
+ 1308 5649
= 5688 5442
+ 51 5649
+ 1373 5690
= 5691 5497
imp 5689 5692
imp 678 5693
+ 1321 5659
= 5695 8
+ 51 5659
+ 1381 5697
= 5698 686
imp 5696 5699
imp 678 5700
all 5701
+ 1335 5670
= 5703 8
+ 51 5670
+ 1390 5705
= 5706 217
imp 5704 5707
imp 691 5708
all 5709
all 5710
spec 1407 5642 1408
spec 5711 1 5712
spec 5702 5435 5713
spec 5694 8 5714
mp 678 5715 720
+ 392 5641
= 5717 5434
+ 407 5648
= 5719 5441
+ 55 5648
+ 1418 5721
= 5722 5539
imp 5720 5723
imp 559 5724
+ 429 5658
= 5726 8
+ 55 5658
+ 1426 5728
= 5729 437
imp 5727 5730
imp 559 5731
all 5732
+ 450 5669
= 5734 8
+ 55 5669
+ 1435 5736
= 5737 217
imp 5735 5738
imp 578 5739
all 5740
all 5741
spec 1787 5641 1788
spec 5742 54 5743
spec 5733 5434 5744
spec 5725 20 5745
mp 559 5746 627
+ 55 3550
+ 634 5748
= 5749 5577
imp 4215 5750
imp 559 5751
+ 55 3566
+ 643 5753
= 5754 437
imp 4221 5755
imp 559 5756
all 5757
+ 55 3578
+ 652 5759
= 5760 217
imp 4228 5761
imp 578 5762
all 5763
all 5764
spec 1484 3542 1485
spec 5765 54 5766
spec 5758 3535 5767
spec 5752 96 5768
mp 559 5769 627
mp 4213 5770 4266
mp 5718 5747 5771
mp 5687 5716 5772
mp 5647 5685 5773
= 2603 5644
= 5183 0
= 5639 1499
imp 5776 5777
imp 1498 5778
= 5202 0
+ 54 5202
= 5781 11
imp 5780 5782
imp 1503 5783
all 5784
spec 1514 2603 1515
spec 5785 1300 5786
spec 5779 5644 5787
mp 1496 5788 1573
+ 199 5641
+ 390 5790
+ 51 5791
+ 5792 1685
+ 5791 1684
= 5794 5643
+ 391 5648
+ 199 5796
+ 5797 1690
= 5798 5650
+ 51 5797
+ 5800 1693
= 5801 5653
imp 5799 5802
imp 678 5803
+ 376 5658
+ 391 5805
+ 5806 1699
= 5807 8
+ 51 5806
+ 5809 1702
= 5810 686
imp 5808 5811
imp 678 5812
all 5813
+ 402 5669
+ 376 5815
+ 5816 1709
= 5817 8
+ 51 5816
+ 5819 1712
= 5820 217
imp 5818 5821
imp 691 5822
all 5823
all 5824
+ 463 3592
+ 424 5826
+ 402 5827
+ 5828 96
= 5829 8
+ 51 5828
+ 5831 473
= 5832 217
imp 5830 5833
imp 691 5834
all 5835
all 5836
all 5837
spec 713 5791 714
spec 5838 1684 5839
spec 5825 1 5840
spec 5814 5643 5841
spec 5804 0 5842
mp 678 5843 720
+ 5790 1683
= 5845 5642
+ 5796 1689
= 5847 5649
+ 51 5796
+ 5849 1728
= 5850 5690
imp 5848 5851
imp 678 5852
+ 5805 1698
= 5854 8
+ 51 5805
+ 5856 1735
= 5857 686
imp 5855 5858
imp 678 5859
all 5860
+ 5815 1708
= 5862 8
+ 51 5815
+ 5864 1743
= 5865 217
imp 5863 5866
imp 691 5867
all 5868
all 5869
+ 5827 96
= 5871 8
+ 51 5827
+ 5873 473
= 5874 217
imp 5872 5875
imp 691 5876
all 5877
all 5878
all 5879
spec 713 5790 714
spec 5880 1683 5881
spec 5870 1 5882
spec 5861 5642 5883
spec 5853 8 5884
mp 678 5885 720
+ 5641 768
= 5887 5641
+ 5648 776
= 5889 5648
+ 51 5648
+ 5891 1759
= 5892 5721
imp 5890 5893
imp 559 5894
+ 5658 788
= 5896 8
+ 51 5658
+ 5898 1766
= 5899 437
imp 5897 5900
imp 559 5901
all 5902
+ 5669 801
= 5904 8
+ 51 5669
+ 5906 1774
= 5907 217
imp 5905 5908
imp 578 5909
all 5910
all 5911
+ 5826 96
= 5913 8
+ 51 5826
+ 5915 592
= 5916 217
imp 5914 5917
imp 578 5918
all 5919
all 5920
all 5921
spec 608 5641 621
spec 5922 768 5923
spec 5912 54 5924
spec 5903 5641 5925
spec 5895 20 5926
mp 559 5927 627
+ 3542 767
= 5929 3542
+ 3550 775
= 5931 3550
+ 5748 902
= 5933 5748
imp 5932 5934
imp 400 5935
+ 3566 787
= 5937 8
+ 5753 909
= 5939 437
imp 5938 5940
imp 400 5941
all 5942
+ 3578 800
= 5944 8
+ 5759 917
= 5946 217
imp 5945 5947
imp 442 5948
all 5949
all 5950
+ 55 3592
+ 5952 473
= 5953 217
imp 3726 5954
imp 442 5955
all 5956
all 5957
all 5958
spec 489 3542 502
spec 5959 767 5960
spec 5951 54 5961
spec 5943 3542 5962
spec 5936 96 5963
mp 400 5964 508
+ 3741 929
= 5966 3741
imp 678 5967
imp 400 5968
= 5966 437
imp 2752 5970
imp 400 5971
all 5972
= 5966 217
imp 2752 5974
imp 442 5975
all 5976
all 5977
spec 3762 1 3763
spec 5978 54 5979
spec 5973 1 5980
spec 5969 111 5981
mp 400 5982 508
mp 678 5983 720
mp 5930 5965 5984
mp 5888 5928 5985
mp 5846 5886 5986
mp 5795 5844 5987
= 345 5792
+ 390 5797
= 3344 5990
+ 5990 0
= 5183 5992
imp 1827 5993
imp 5991 5994
= 5201 8
= 5202 11
imp 275 5997
imp 5996 5998
all 5999
= 5221 8
+ 5221 20
= 6002 11
imp 187 6003
imp 6001 6004
all 6005
all 6006
spec 194 345 231
spec 6007 20 6008
spec 6000 5792 6009
spec 5995 1685 6010
= 3344 0
+ 1304 3546
+ 1303 3545
= 6014 5791
+ 1312 3553
= 6016 5797
+ 1316 3560
= 6018 5800
imp 6017 6019
imp 678 6020
+ 1325 3569
= 6022 8
+ 1329 3572
= 6024 686
imp 6023 6025
imp 678 6026
all 6027
+ 1339 3581
= 6029 8
+ 1343 3584
= 6031 217
imp 6030 6032
imp 691 6033
all 6034
all 6035
+ 463 1019
+ 424 6037
+ 402 6038
+ 6039 96
= 6040 8
+ 51 6039
+ 6042 473
= 6043 217
imp 6041 6044
imp 691 6045
all 6046
all 6047
all 6048
spec 713 1303 714
spec 6049 3545 6050
spec 6036 1 6051
spec 6028 5791 6052
spec 6021 0 6053
mp 678 6054 720
+ 1302 3544
= 6056 5790
+ 1311 3552
= 6058 5796
+ 1374 3616
= 6060 5849
imp 6059 6061
imp 678 6062
+ 1324 3568
= 6064 8
+ 1382 3624
= 6066 686
imp 6065 6067
imp 678 6068
all 6069
+ 1338 3580
= 6071 8
+ 1391 3632
= 6073 217
imp 6072 6074
imp 691 6075
all 6076
all 6077
+ 6038 96
= 6079 8
+ 51 6038
+ 6081 473
= 6082 217
imp 6080 6083
imp 691 6084
all 6085
all 6086
all 6087
spec 713 1302 714
spec 6088 3544 6089
spec 6078 1 6090
spec 6070 5790 6091
spec 6063 8 6092
mp 678 6093 720
+ 1301 3543
= 6095 5641
+ 1310 3551
= 6097 5648
+ 1419 3659
= 6099 5891
imp 6098 6100
imp 678 6101
+ 1323 3567
= 6103 8
+ 1427 3667
= 6105 686
imp 6104 6106
imp 678 6107
all 6108
+ 1337 3579
= 6110 8
+ 1436 3675
= 6112 217
imp 6111 6113
imp 691 6114
all 6115
all 6116
+ 6037 96
= 6118 8
+ 51 6037
+ 6120 473
= 6121 217
imp 6119 6122
imp 691 6123
all 6124
all 6125
all 6126
spec 713 1301 714
spec 6127 3543 6128
spec 6117 1 6129
spec 6109 5641 6130
spec 6102 20 6131
mp 678 6132 720
+ 1459 3702
= 6134 5748
imp 4407 6135
imp 400 6136
+ 1464 3710
= 6138 437
imp 4413 6139
imp 400 6140
all 6141
+ 1470 3718
= 6143 217
imp 4420 6144
imp 442 6145
all 6146
all 6147
+ 55 1019
+ 6149 473
= 6150 217
imp 1147 6151
imp 442 6152
all 6153
all 6154
all 6155
spec 489 767 502
spec 6156 3542 6157
spec 6148 54 6158
spec 6142 3542 6159
spec 6137 96 6160
mp 400 6161 508
mp 4405 6162 4458
mp 6096 6133 6163
mp 6057 6094 6164
mp 6015 6055 6165
= 111 1575
+ 1575 0
= 3344 6168
imp 1504 6169
imp 6167 6170
= 5201 11
imp 4468 6172
imp 4473 6173
all 6174
+ 206 20
= 6176 11
imp 187 6177
imp 3781 6178
all 6179
all 6180
spec 194 96 231
spec 6181 111 6182
spec 6175 1304 6183
spec 6171 3546 6184
mp 1495 6185 1638
mp 3774 6186 3866
subst 6012 6013 5792 6166 6187
mp 5989 6011 6188
mp 1826 6189 1888
subst 5776 5793 5644 5988 6190
mp 5775 5789 6191
subst 5640 5645 5437 5774 6192
spec 197 2603 231
subst 5637 5638 5437 6193 6194
mp 5613 5636 6195
mp 1496 6196 1573
subst 5245 5438 5250 5612 6197
subst 5245 5250 5236 5433 6198
mp 5242 5243 6199
intro 6200
mp 5200 5240 6201
= 3483 3344
imp 6203 83
all 6204
imp 6205 83
= 3500 5201
imp 6207 83
all 6208
imp 6209 83
+ 5201 8
= 5210 6211
imp 6212 83
all 6213
imp 6214 83
imp 2952 6215
imp 6210 6216
+ 5416 0
= 6218 5221
imp 6219 83
all 6220
imp 6221 83
+ 5418 0
+ 5221 8
= 6223 6224
imp 6225 83
all 6226
imp 6227 83
imp 92 6228
imp 6222 6229
all 6230
+ 464 751
+ 6232 0
= 6233 96
imp 6234 83
all 6235
imp 6236 83
+ 6232 20
+ 6238 0
= 6239 119
imp 6240 83
all 6241
imp 6242 83
imp 92 6243
imp 6237 6244
all 6245
all 6246
spec 128 3525 231
spec 6247 345 6248
spec 6231 245 6249
spec 6217 20 6250
= 4497 207
imp 6252 83
all 6253
imp 6254 83
= 3500 4514
imp 6256 83
all 6257
imp 6258 83
imp 288 6259
imp 6255 6260
= 4508 206
imp 6262 83
all 6263
imp 6264 83
+ 206 8
= 4513 6266
imp 6267 83
all 6268
imp 6269 83
imp 92 6270
imp 6265 6271
all 6272
spec 4536 96 4537
spec 6273 130 6274
spec 6261 111 6275
mp 244 6276 231
mp 252 6277 231
mp 6206 6251 6278
mp 3002 6279 231
mp 5196 6202 6280
mp 5189 5190 6281
intro 6282
mp 3003 3007 6283
mp 266 5182 6284
intro 6285
imp 258 83
= 4497 8
imp 6288 83
all 6289
imp 6290 83
imp 6291 83
= 10 206
imp 6293 83
all 6294
imp 6295 83
imp 6292 6296
spec 180 111 231
spec 6297 20 6298
+ 207 96
s 6300
+ 6301 0
= 6302 6300
imp 6303 83
all 6304
imp 6305 83
spec 143 117 231
+ 245 207
+ 6308 0
= 6309 6300
imp 6310 83
all 6311
imp 6312 83
= 6302 6308
imp 6314 83
all 6315
imp 6316 83
+ 206 111
s 6318
+ 6319 0
+ 232 206
= 6320 6321
imp 6322 83
all 6323
imp 6324 83
+ 6321 0
= 6326 8
imp 6327 83
all 6328
imp 6329 83
= 6320 8
imp 6331 83
all 6332
imp 6333 83
imp 6330 6334
imp 6325 6335
+ 444 207
s 6337
+ 6338 0
= 6339 20
imp 6340 83
all 6341
imp 6342 83
= 6339 8
imp 6344 83
all 6345
imp 6346 83
imp 92 6347
imp 6343 6348
all 6349
+ 130 111
s 117
spec 109 6352 231
spec 6350 6351 6353
spec 6336 117 6354
+ 6352 1
= 6356 6351
spec 6315 1 231
+ 6301 1
= 6359 0
= 0 6308
= 6308 0
+ 395 3546
+ 394 3545
= 6364 3538
+ 409 3553
= 6366 3558
+ 417 3560
= 6368 3562
imp 6367 6369
imp 678 6370
+ 431 3569
= 6372 8
+ 435 3572
= 6374 686
imp 6373 6375
imp 678 6376
all 6377
+ 452 3581
= 6379 8
+ 456 3584
= 6381 217
imp 6380 6382
imp 691 6383
all 6384
all 6385
+ 402 2336
+ 6387 96
= 6388 8
+ 51 6387
+ 6390 473
= 6391 217
imp 6389 6392
imp 691 6393
all 6394
all 6395
all 6396
spec 713 394 714
spec 6397 3545 6398
spec 6386 1 6399
spec 6378 3538 6400
spec 6371 0 6401
mp 678 6402 720
+ 393 3544
= 6404 3537
+ 408 3552
= 6406 3557
+ 515 3616
= 6408 3618
imp 6407 6409
imp 678 6410
+ 430 3568
= 6412 8
+ 524 3624
= 6414 686
imp 6413 6415
imp 678 6416
all 6417
+ 451 3580
= 6419 8
+ 533 3632
= 6421 217
imp 6420 6422
imp 691 6423
all 6424
all 6425
+ 51 2336
+ 6427 473
= 6428 217
imp 2381 6429
imp 691 6430
all 6431
all 6432
all 6433
spec 713 393 714
spec 6434 3544 6435
spec 6426 1 6436
spec 6418 3537 6437
spec 6411 8 6438
mp 678 6439 720
+ 563 3659
= 6441 3661
imp 4184 6442
imp 400 6443
+ 572 3667
= 6445 437
imp 4191 6446
imp 400 6447
all 6448
+ 582 3675
= 6450 217
imp 4199 6451
imp 442 6452
all 6453
all 6454
spec 2418 3543 2419
spec 6455 54 6456
spec 6449 3536 6457
spec 6444 20 6458
mp 400 6459 508
mp 4182 6460 4267
mp 6405 6440 6461
mp 6365 6403 6462
+ 390 409
= 245 6464
+ 6464 0
= 6308 6466
imp 1504 6467
imp 6465 6468
= 232 8
= 6321 11
imp 4468 6471
imp 6470 6472
all 6473
= 326 8
+ 326 20
= 6476 11
imp 187 6477
imp 6475 6478
all 6479
all 6480
spec 194 130 231
spec 6481 111 6482
spec 6474 395 6483
spec 6469 3546 6484
mp 736 6485 1892
mp 3774 6486 3866
subst 6362 6363 3539 6463 6487
refl 6351
law 6489
subst 6361 6351 3539 6488 6490
= 6352 3539
= 6301 4082
= 6359 4084
imp 2120 6494
imp 6493 6495
= 6319 8
+ 6319 1
= 6498 11
imp 2120 6499
imp 6497 6500
all 6501
= 6338 8
+ 6338 20
= 6504 11
imp 187 6505
imp 6503 6506
all 6507
all 6508
spec 194 6352 231
spec 6509 1 6510
spec 6502 3539 6511
spec 6496 1898 6512
= 6301 0
+ 54 117
+ 54 6300
= 6516 0
= 117 4111
= 6300 0
= 6516 1499
imp 6519 6520
imp 1498 6521
= 6318 0
+ 54 6318
= 6524 11
imp 6523 6525
imp 1503 6526
all 6527
spec 1514 117 1515
spec 6528 1300 6529
spec 6522 4111 6530
mp 1496 6531 1573
+ 3546 1685
+ 3545 1684
= 6534 4110
+ 3553 1690
= 6536 4116
+ 3560 1693
= 6538 4119
imp 6537 6539
imp 678 6540
+ 3569 1699
= 6542 8
+ 3572 1702
= 6544 686
imp 6543 6545
imp 678 6546
all 6547
+ 3581 1709
= 6549 8
+ 3584 1712
= 6551 217
imp 6550 6552
imp 691 6553
all 6554
all 6555
spec 3605 1684 3606
spec 6556 1 6557
spec 6548 4110 6558
spec 6541 0 6559
mp 678 6560 720
+ 3544 1683
= 6562 4109
+ 3552 1689
= 6564 4115
+ 3616 1728
= 6566 4154
imp 6565 6567
imp 678 6568
+ 3568 1698
= 6570 8
+ 3624 1735
= 6572 686
imp 6571 6573
imp 678 6574
all 6575
+ 3580 1708
= 6577 8
+ 3632 1743
= 6579 217
imp 6578 6580
imp 691 6581
all 6582
all 6583
spec 3648 1683 3649
spec 6584 1 6585
spec 6576 4109 6586
spec 6569 8 6587
mp 678 6588 720
+ 3543 768
= 6590 3543
+ 3551 776
= 6592 3551
+ 3659 1759
= 6594 4185
imp 6593 6595
imp 559 6596
+ 3567 788
= 6598 8
+ 3667 1766
= 6600 437
imp 6599 6601
imp 559 6602
all 6603
+ 3579 801
= 6605 8
+ 3675 1774
= 6607 217
imp 6606 6608
imp 578 6609
all 6610
all 6611
spec 3691 768 3692
spec 6612 54 6613
spec 6604 3543 6614
spec 6597 20 6615
mp 559 6616 627
+ 3702 902
= 6618 3702
imp 5932 6619
imp 678 6620
+ 3710 909
= 6622 686
imp 5938 6623
imp 678 6624
all 6625
+ 3718 917
= 6627 217
imp 5945 6628
imp 691 6629
all 6630
all 6631
spec 3734 767 3735
spec 6632 1 6633
spec 6626 3542 6634
spec 6621 96 6635
mp 678 6636 720
mp 5930 6637 5984
mp 6591 6617 6638
mp 6563 6589 6639
mp 6535 6561 6640
= 6300 3777
imp 1827 6642
imp 3776 6643
= 6318 11
imp 275 6645
imp 3781 6646
all 6647
spec 3792 20 3793
spec 6648 3546 6649
spec 6644 1685 6650
mp 3774 6651 3866
mp 1826 6652 1888
subst 6519 6533 4111 6641 6653
mp 6518 6532 6654
subst 6517 4112 3539 4270 6655
spec 197 117 231
subst 6514 6515 3539 6656 6657
mp 6492 6513 6658
mp 2116 6659 2830
subst 6360 3873 3539 4080 6660
subst 6360 3539 6351 6491 6661
mp 6357 6358 6662
intro 6663
mp 6317 6355 6664
= 233 206
imp 6666 83
all 6667
imp 6668 83
= 6326 6266
imp 6670 83
all 6671
imp 6672 83
imp 6291 6673
imp 6669 6674
= 2948 444
imp 6676 83
all 6677
imp 6678 83
+ 6476 0
+ 444 8
= 6680 6681
imp 6682 83
all 6683
imp 6684 83
imp 92 6685
imp 6679 6686
all 6687
+ 751 0
= 6689 96
imp 6690 83
all 6691
imp 6692 83
+ 751 20
+ 6694 0
= 6695 119
imp 6696 83
all 6697
imp 6698 83
imp 92 6699
imp 6693 6700
all 6701
all 6702
spec 128 130 231
spec 6703 111 6704
spec 6688 111 6705
spec 6675 20 6706
mp 252 6707 231
mp 258 6708 231
mp 6313 6665 6709
mp 6306 6307 6710
intro 6711
mp 6287 6299 6712
mp 252 231 6713
mp 253 6286 6714
mp 228 231 6715
intro 6716
mp 262 4553 6717
intro 6718
dne 6719
intro 6720
spec 3005 111 3006
s 3344
+ 6723 0
= 6724 3344
imp 6725 83
all 6726
imp 6727 83
spec 143 345 231
+ 207 232
+ 6730 0
= 6731 3344
imp 6732 83
all 6733
imp 6734 83
= 6724 6730
imp 6736 83
all 6737
imp 6738 83
s 5201
+ 6740 0
+ 206 326
= 6741 6742
imp 6743 83
all 6744
imp 6745 83
+ 6742 0
= 6747 8
imp 6748 83
all 6749
imp 6750 83
= 6741 8
imp 6752 83
all 6753
imp 6754 83
imp 6751 6755
imp 6746 6756
s 5221
+ 6758 0
= 6759 20
imp 6760 83
all 6761
imp 6762 83
= 6759 8
imp 6764 83
all 6765
imp 6766 83
imp 92 6767
imp 6763 6768
all 6769
+ 111 245
s 345
spec 109 6772 231
spec 6770 6771 6773
spec 6757 345 6774
+ 6772 1
= 6776 6771
spec 6737 1 231
+ 6723 1
= 6779 0
+ 199 5434
+ 390 6781
+ 51 6782
= 0 6730
= 6730 0
+ 3546 982
+ 3545 981
= 6787 6782
+ 3553 987
+ 391 5441
+ 199 6790
= 6789 6791
+ 3560 991
+ 51 6791
= 6793 6794
imp 6792 6795
imp 678 6796
+ 3569 997
= 6798 8
+ 3572 1001
= 6800 686
imp 6799 6801
imp 678 6802
all 6803
+ 3581 1008
= 6805 8
+ 3584 1012
= 6807 217
imp 6806 6808
imp 691 6809
all 6810
all 6811
spec 3605 981 3606
spec 6812 1 6813
spec 6804 6782 6814
spec 6797 0 6815
mp 678 6816 720
+ 3544 387
= 6818 6781
+ 3552 405
= 6820 6790
+ 3616 1044
+ 51 6790
= 6822 6823
imp 6821 6824
imp 678 6825
+ 3568 427
= 6827 8
+ 3624 1052
= 6829 686
imp 6828 6830
imp 678 6831
all 6832
+ 3580 448
= 6834 8
+ 3632 1061
= 6836 217
imp 6835 6837
imp 691 6838
all 6839
all 6840
spec 3648 387 3649
spec 6841 1 6842
spec 6833 6781 6843
spec 6826 8 6844
mp 678 6845 720
+ 3543 386
= 6847 5434
+ 3551 404
= 6849 5441
+ 3659 562
+ 51 5441
= 6851 6852
imp 6850 6853
imp 678 6854
+ 3567 426
= 6856 8
+ 3667 571
= 6858 686
imp 6857 6859
imp 678 6860
all 6861
+ 3579 447
= 6863 8
+ 3675 581
= 6865 217
imp 6864 6866
imp 691 6867
all 6868
all 6869
+ 3684 473
= 6871 217
imp 3683 6872
imp 691 6873
all 6874
all 6875
all 6876
spec 713 3543 714
spec 6877 386 6878
spec 6870 1 6879
spec 6862 5434 6880
spec 6855 20 6881
mp 678 6882 720
+ 3702 633
= 6884 5577
imp 3701 6885
imp 559 6886
+ 3710 642
= 6888 437
imp 3709 6889
imp 559 6890
all 6891
+ 3718 651
= 6893 217
imp 3717 6894
imp 578 6895
all 6896
all 6897
+ 3727 592
= 6899 217
imp 3726 6900
imp 578 6901
all 6902
all 6903
all 6904
spec 608 3542 621
spec 6905 385 6906
spec 6898 54 6907
spec 6892 3535 6908
spec 6887 96 6909
mp 559 6910 627
mp 3699 6911 3769
mp 6848 6883 6912
mp 6819 6846 6913
mp 6788 6817 6914
= 6730 3777
imp 746 6916
imp 3776 6917
= 6742 11
imp 1204 6919
imp 3781 6920
all 6921
spec 3792 245 3793
spec 6922 3546 6923
spec 6918 982 6924
mp 3774 6925 3866
mp 1196 6926 1642
subst 6785 6786 6783 6915 6927
refl 6771
law 6929
subst 6784 6771 6783 6928 6930
+ 6783 1898
+ 6782 770
= 6933 6782
+ 6791 778
= 6935 6791
+ 6794 1904
= 6937 6794
imp 6936 6938
imp 678 6939
+ 376 5451
+ 391 6941
+ 6942 790
= 6943 8
+ 51 6942
+ 6945 1916
= 6946 686
imp 6944 6947
imp 678 6948
all 6949
+ 402 5462
+ 376 6951
+ 6952 803
= 6953 8
+ 51 6952
+ 6955 1929
= 6956 217
imp 6954 6957
imp 691 6958
all 6959
all 6960
+ 424 5474
+ 402 6962
+ 6963 96
= 6964 8
+ 51 6963
+ 6966 473
= 6967 217
imp 6965 6968
imp 691 6969
all 6970
all 6971
all 6972
spec 713 6782 714
spec 6973 770 6974
spec 6961 1 6975
spec 6950 6782 6976
spec 6940 0 6977
mp 678 6978 720
+ 6781 769
= 6980 6781
+ 6790 777
= 6982 6790
+ 6823 832
= 6984 6823
imp 6983 6985
imp 678 6986
+ 6941 789
= 6988 8
+ 51 6941
+ 6990 839
= 6991 686
imp 6989 6992
imp 678 6993
all 6994
+ 6951 802
= 6996 8
+ 51 6951
+ 6998 847
= 6999 217
imp 6997 7000
imp 691 7001
all 7002
all 7003
+ 6962 96
= 7005 8
+ 51 6962
+ 7007 473
= 7008 217
imp 7006 7009
imp 691 7010
all 7011
all 7012
all 7013
spec 713 6781 714
spec 7014 769 7015
spec 7004 1 7016
spec 6995 6781 7017
spec 6987 8 7018
mp 678 7019 720
+ 5434 768
= 7021 5434
+ 5441 776
= 7023 5441
+ 6852 863
= 7025 6852
imp 7024 7026
imp 678 7027
+ 5451 788
= 7029 8
+ 51 5451
+ 7031 870
= 7032 686
imp 7030 7033
imp 678 7034
all 7035
+ 5462 801
= 7037 8
+ 51 5462
+ 7039 878
= 7040 217
imp 7038 7041
imp 691 7042
all 7043
all 7044
+ 51 5474
+ 7046 473
= 7047 217
imp 5562 7048
imp 691 7049
all 7050
all 7051
all 7052
spec 713 5434 714
spec 7053 768 7054
spec 7045 1 7055
spec 7036 5434 7056
spec 7028 20 7057
mp 678 7058 720
+ 5577 902
= 7060 5577
imp 4012 7061
imp 400 7062
+ 5582 909
= 7064 437
imp 4018 7065
imp 400 7066
all 7067
+ 5588 917
= 7069 217
imp 4026 7070
imp 442 7071
all 7072
all 7073
spec 5602 767 5603
spec 7074 54 7075
spec 7068 3535 7076
spec 7063 96 7077
mp 400 7078 508
mp 4010 7079 4076
mp 7022 7059 7080
mp 6981 7020 7081
mp 6934 6979 7082
= 6772 6783
+ 390 6791
= 6723 7085
+ 7085 0
= 6779 7087
imp 2120 7088
imp 7086 7089
= 6740 8
+ 6740 1
= 7092 11
imp 2120 7093
imp 7091 7094
all 7095
= 6758 8
+ 6758 20
= 7098 11
imp 187 7099
imp 7097 7100
all 7101
all 7102
spec 194 6772 231
spec 7103 1 7104
spec 7096 6783 7105
spec 7090 1898 7106
= 6723 0
+ 54 345
+ 54 3344
= 7110 0
+ 1300 5792
+ 1299 5791
= 7113 6782
+ 1309 5797
= 7115 6791
+ 1315 5800
= 7117 6794
imp 7116 7118
imp 678 7119
+ 1322 5806
= 7121 8
+ 1328 5809
= 7123 686
imp 7122 7124
imp 678 7125
all 7126
+ 1336 5816
= 7128 8
+ 1342 5819
= 7130 217
imp 7129 7131
imp 691 7132
all 7133
all 7134
spec 1362 5791 1363
spec 7135 1 7136
spec 7127 6782 7137
spec 7120 0 7138
mp 678 7139 720
+ 1298 5790
= 7141 6781
+ 1308 5796
= 7143 6790
+ 1373 5849
= 7145 6823
imp 7144 7146
imp 678 7147
+ 1321 5805
= 7149 8
+ 1381 5856
= 7151 686
imp 7150 7152
imp 678 7153
all 7154
+ 1335 5815
= 7156 8
+ 1390 5864
= 7158 217
imp 7157 7159
imp 691 7160
all 7161
all 7162
spec 1407 5790 1408
spec 7163 1 7164
spec 7155 6781 7165
spec 7148 8 7166
mp 678 7167 720
+ 1418 5891
= 7169 6852
imp 5720 7170
imp 678 7171
+ 1426 5898
= 7173 686
imp 5727 7174
imp 678 7175
all 7176
+ 1435 5906
= 7178 217
imp 5735 7179
imp 691 7180
all 7181
all 7182
spec 1452 5641 1453
spec 7183 1 7184
spec 7177 5434 7185
spec 7172 20 7186
mp 678 7187 720
mp 5718 7188 5771
mp 7142 7168 7189
mp 7114 7140 7190
= 7110 1499
imp 6012 7192
imp 1498 7193
= 5201 0
+ 54 5201
= 7196 11
imp 7195 7197
imp 1503 7198
all 7199
spec 1514 345 1515
spec 7200 1300 7201
spec 7194 5792 7202
mp 1496 7203 1573
mp 5989 7204 6188
subst 7111 7112 6783 7191 7205
spec 197 345 231
subst 7108 7109 6783 7206 7207
mp 7084 7107 7208
mp 2116 7209 2830
subst 6780 6932 6783 7083 7210
subst 6780 6783 6771 6931 7211
mp 6777 6778 7212
intro 7213
mp 6739 6775 7214
= 6747 4514
imp 7216 83
all 7217
imp 7218 83
imp 2952 7219
imp 6255 7220
spec 6273 245 6274
spec 7221 111 7222
mp 244 7223 231
mp 237 7224 231
mp 6735 7215 7225
mp 6728 6729 7226
intro 7227
mp 261 6722 7228
mp 244 231 7229
mp 246 6721 7230
intro 7231
mp 261 6722 231
mp 244 7232 7233
mp 228 231 7234
intro 7235
+ 6300 111
s 7237
+ 7238 0
= 7239 7237
imp 7240 83
all 7241
imp 7242 83
+ 117 96
spec 143 7244 231
+ 232 207
+ 7246 245
+ 7247 0
= 7248 7237
imp 7249 83
all 7250
imp 7251 83
= 7239 7247
imp 7253 83
all 7254
imp 7255 83
+ 6318 207
s 7257
+ 7258 0
+ 326 206
+ 7260 232
= 7259 7261
imp 7262 83
all 7263
imp 7264 83
+ 7261 0
= 7266 8
imp 7267 83
all 7268
imp 7269 83
= 7259 8
imp 7271 83
all 7272
imp 7273 83
imp 7270 7274
imp 7265 7275
+ 6337 206
s 7277
+ 7278 0
= 7279 20
imp 7280 83
all 7281
imp 7282 83
= 7279 8
imp 7284 83
all 7285
imp 7286 83
imp 92 7287
imp 7283 7288
all 7289
+ 245 111
+ 7291 130
s 7244
spec 109 7293 231
spec 7290 7292 7294
spec 7276 7244 7295
+ 7293 54
= 7297 7292
spec 7254 54 231
+ 7238 54
= 7300 0
= 0 7247
= 7247 0
+ 6783 395
+ 6782 394
= 7305 5249
+ 6791 409
= 7307 5260
+ 6794 417
= 7309 5263
imp 7308 7310
imp 678 7311
+ 6942 431
= 7313 8
+ 6945 435
= 7315 686
imp 7314 7316
imp 678 7317
all 7318
+ 6952 452
= 7320 8
+ 6955 456
= 7322 217
imp 7321 7323
imp 691 7324
all 7325
all 7326
spec 6973 394 6974
spec 7327 1 7328
spec 7319 5249 7329
spec 7312 0 7330
mp 678 7331 720
+ 6781 393
= 7333 5248
+ 6790 408
= 7335 5259
+ 6823 515
= 7337 5292
imp 7336 7338
imp 678 7339
+ 6941 430
= 7341 8
+ 6990 524
= 7343 686
imp 7342 7344
imp 678 7345
all 7346
+ 6951 451
= 7348 8
+ 6998 533
= 7350 217
imp 7349 7351
imp 691 7352
all 7353
all 7354
spec 7014 393 7015
spec 7355 1 7356
spec 7347 5248 7357
spec 7340 8 7358
mp 678 7359 720
+ 6852 563
= 7361 5321
imp 5538 7362
imp 559 7363
+ 7031 572
= 7365 437
imp 5545 7366
imp 559 7367
all 7368
+ 7039 582
= 7370 217
imp 5553 7371
imp 578 7372
all 7373
all 7374
+ 7046 592
= 7376 217
imp 5562 7377
imp 578 7378
all 7379
all 7380
all 7381
spec 608 5434 621
spec 7382 392 7383
spec 7375 54 7384
spec 7369 5247 7385
spec 7364 20 7386
mp 559 7387 627
mp 5536 7388 5609
mp 7334 7360 7389
mp 7306 7332 7390
= 7291 6783
= 7246 7085
= 7247 7087
imp 740 7394
imp 7393 7395
= 7260 8
= 7261 11
imp 746 7398
imp 7397 7399
all 7400
+ 751 444
= 7402 8
+ 7402 20
= 7404 11
imp 187 7405
imp 7403 7406
all 7407
all 7408
spec 194 7291 231
spec 7409 130 7410
spec 7401 6783 7411
spec 7396 395 7412
= 7246 0
+ 982 3546
+ 981 3545
= 7416 6782
+ 987 3553
= 7418 6791
+ 991 3560
= 7420 6794
imp 7419 7421
imp 678 7422
+ 997 3569
= 7424 8
+ 1001 3572
= 7426 686
imp 7425 7427
imp 678 7428
all 7429
+ 1008 3581
= 7431 8
+ 1012 3584
= 7433 217
imp 7432 7434
imp 691 7435
all 7436
all 7437
+ 402 468
+ 7439 96
= 7440 8
+ 51 7439
+ 7442 473
= 7443 217
imp 7441 7444
imp 691 7445
all 7446
all 7447
all 7448
spec 713 981 714
spec 7449 3545 7450
spec 7438 1 7451
spec 7430 6782 7452
spec 7423 0 7453
mp 678 7454 720
+ 387 3544
= 7456 6781
+ 405 3552
= 7458 6790
+ 1044 3616
= 7460 6823
imp 7459 7461
imp 678 7462
+ 427 3568
= 7464 8
+ 1052 3624
= 7466 686
imp 7465 7467
imp 678 7468
all 7469
+ 448 3580
= 7471 8
+ 1061 3632
= 7473 217
imp 7472 7474
imp 691 7475
all 7476
all 7477
+ 51 468
+ 7479 473
= 7480 217
imp 541 7481
imp 691 7482
all 7483
all 7484
all 7485
spec 713 387 714
spec 7486 3544 7487
spec 7478 1 7488
spec 7470 6781 7489
spec 7463 8 7490
mp 678 7491 720
+ 386 3543
= 7493 5434
+ 404 3551
= 7495 5441
+ 562 3659
= 7497 6852
imp 7496 7498
imp 678 7499
+ 426 3567
= 7501 8
+ 571 3667
= 7503 686
imp 7502 7504
imp 678 7505
all 7506
+ 447 3579
= 7508 8
+ 581 3675
= 7510 217
imp 7509 7511
imp 691 7512
all 7513
all 7514
spec 891 3543 892
spec 7515 1 7516
spec 7507 5434 7517
spec 7500 20 7518
mp 678 7519 720
+ 633 3702
= 7521 5577
imp 4215 7522
imp 400 7523
+ 642 3710
= 7525 437
imp 4221 7526
imp 400 7527
all 7528
+ 651 3718
= 7530 217
imp 4228 7531
imp 442 7532
all 7533
all 7534
spec 668 3542 669
spec 7535 54 7536
spec 7529 3535 7537
spec 7524 96 7538
mp 400 7539 508
mp 4213 7540 4266
mp 7494 7520 7541
mp 7457 7492 7542
mp 7417 7455 7543
+ 390 987
= 232 7545
+ 7545 0
= 7246 7547
imp 1504 7548
imp 7546 7549
= 7260 11
imp 4468 7551
imp 6475 7552
all 7553
= 751 8
= 6694 11
imp 187 7556
imp 7555 7557
all 7558
all 7559
spec 194 245 231
spec 7560 111 7561
spec 7554 982 7562
spec 7550 3546 7563
mp 1196 7564 1642
mp 3774 7565 3866
subst 7414 7415 6783 7544 7566
mp 7392 7413 7567
mp 736 7568 1892
subst 7303 7304 5250 7391 7569
refl 7292
law 7571
subst 7302 7292 5250 7570 7572
= 7293 5437
= 7238 5614
= 7300 5616
imp 1520 7576
imp 7575 7577
= 7258 8
+ 7258 54
= 7580 11
imp 1520 7581
imp 7579 7582
all 7583
= 7278 8
+ 7278 20
= 7586 11
imp 187 7587
imp 7585 7588
all 7589
all 7590
spec 194 7293 231
spec 7591 54 7592
spec 7584 5437 7593
spec 7578 1300 7594
= 7238 0
+ 54 7244
+ 54 7237
= 7598 0
= 7244 5644
= 7237 0
= 7598 1499
imp 7601 7602
imp 1498 7603
= 7257 0
+ 54 7257
= 7606 11
imp 7605 7607
imp 1503 7608
all 7609
spec 1514 7244 1515
spec 7610 1300 7611
spec 7604 5644 7612
mp 1496 7613 1573
+ 4111 1304
+ 4110 1303
= 7616 5643
+ 4116 1312
= 7618 5650
+ 4119 1316
= 7620 5653
imp 7619 7621
imp 678 7622
+ 4125 1325
= 7624 8
+ 4128 1329
= 7626 686
imp 7625 7627
imp 678 7628
all 7629
+ 4135 1339
= 7631 8
+ 4138 1343
= 7633 217
imp 7632 7634
imp 691 7635
all 7636
all 7637
+ 443 3593
+ 402 7639
+ 7640 96
= 7641 8
+ 51 7640
+ 7643 473
= 7644 217
imp 7642 7645
imp 691 7646
all 7647
all 7648
all 7649
spec 713 4110 714
spec 7650 1303 7651
spec 7638 1 7652
spec 7630 5643 7653
spec 7623 0 7654
mp 678 7655 720
+ 4109 1302
= 7657 5642
+ 4115 1311
= 7659 5649
+ 4154 1374
= 7661 5690
imp 7660 7662
imp 678 7663
+ 4124 1324
= 7665 8
+ 4161 1382
= 7667 686
imp 7666 7668
imp 678 7669
all 7670
+ 4134 1338
= 7672 8
+ 4169 1391
= 7674 217
imp 7673 7675
imp 691 7676
all 7677
all 7678
+ 7639 96
= 7680 8
+ 51 7639
+ 7682 473
= 7683 217
imp 7681 7684
imp 691 7685
all 7686
all 7687
all 7688
spec 713 4109 714
spec 7689 1302 7690
spec 7679 1 7691
spec 7671 5642 7692
spec 7664 8 7693
mp 678 7694 720
+ 3543 1301
= 7696 5641
+ 3551 1310
= 7698 5648
+ 4185 1419
= 7700 5721
imp 7699 7701
imp 400 7702
+ 3567 1323
= 7704 8
+ 4192 1427
= 7706 437
imp 7705 7707
imp 400 7708
all 7709
+ 3579 1337
= 7711 8
+ 4200 1436
= 7713 217
imp 7712 7714
imp 442 7715
all 7716
all 7717
+ 55 3593
+ 7719 473
= 7720 217
imp 3683 7721
imp 442 7722
all 7723
all 7724
all 7725
spec 489 3543 502
spec 7726 1301 7727
spec 7718 54 7728
spec 7710 5641 7729
spec 7703 20 7730
mp 400 7731 508
+ 3702 1459
= 7733 5748
imp 5932 7734
imp 559 7735
+ 3710 1464
= 7737 437
imp 5938 7738
imp 559 7739
all 7740
+ 3718 1470
= 7742 217
imp 5945 7743
imp 578 7744
all 7745
all 7746
spec 6905 767 6906
spec 7747 54 7748
spec 7741 3542 7749
spec 7736 96 7750
mp 559 7751 627
mp 5930 7752 5984
mp 7697 7732 7753
mp 7658 7695 7754
mp 7617 7656 7755
+ 390 4116
= 6300 7757
+ 7757 0
= 7237 7759
imp 275 7760
imp 7758 7761
= 6318 8
= 7257 11
imp 1504 7764
imp 7763 7765
all 7766
= 6337 8
+ 6337 20
= 7769 11
imp 187 7770
imp 7768 7771
all 7772
all 7773
spec 194 117 231
spec 7774 96 7775
spec 7767 4111 7776
spec 7762 1304 7777
mp 6518 7778 6654
mp 1495 7779 1638
subst 7601 7615 5644 7756 7780
mp 7600 7614 7781
subst 7599 5645 5437 5774 7782
spec 197 7244 231
subst 7596 7597 5437 7783 7784
mp 7574 7595 7785
mp 1496 7786 1573
subst 7301 5438 5250 5612 7787
subst 7301 5250 7292 7573 7788
mp 7298 7299 7789
intro 7790
mp 7256 7296 7791
+ 7246 0
= 7793 6300
imp 7794 83
all 7795
imp 7796 83
+ 7260 0
= 7798 6318
imp 7799 83
all 7800
imp 7801 83
+ 6318 8
= 7266 7803
imp 7804 83
all 7805
imp 7806 83
imp 288 7807
imp 7802 7808
+ 7402 0
= 7810 6337
imp 7811 83
all 7812
imp 7813 83
+ 7404 0
+ 6337 8
= 7815 7816
imp 7817 83
all 7818
imp 7819 83
imp 92 7820
imp 7814 7821
all 7822
+ 2868 464
+ 7824 0
= 7825 96
imp 7826 83
all 7827
imp 7828 83
+ 7824 20
+ 7830 0
= 7831 119
imp 7832 83
all 7833
imp 7834 83
imp 92 7835
imp 7829 7836
all 7837
all 7838
spec 128 7291 231
spec 7839 117 7840
spec 7823 130 7841
spec 7809 96 7842
= 2948 206
imp 7844 83
all 7845
imp 7846 83
= 7798 6266
imp 7848 83
all 7849
imp 7850 83
imp 6291 7851
imp 7847 7852
= 6689 444
imp 7854 83
all 7855
imp 7856 83
= 6695 6681
imp 7858 83
all 7859
imp 7860 83
imp 92 7861
imp 7857 7862
all 7863
+ 2868 0
= 7865 96
imp 7866 83
all 7867
imp 7868 83
+ 2868 20
+ 7870 0
= 7871 119
imp 7872 83
all 7873
imp 7874 83
imp 92 7875
imp 7869 7876
all 7877
all 7878
spec 128 245 231
spec 7879 111 7880
spec 7864 111 7881
spec 7853 20 7882
mp 237 7883 231
mp 258 7884 231
mp 7797 7843 7885
mp 283 7886 231
mp 7252 7792 7887
mp 7243 7245 7888
intro 7889
mp 284 296 7890
mp 116 279 7891
+ 3480 8
+ 7893 96
s 7894
+ 7895 0
= 7896 7894
imp 7897 83
all 7898
imp 7899 83
+ 8 96
+ 7901 0
+ 7902 20
spec 143 7903 231
= 3018 7894
imp 7905 83
all 7906
imp 7907 83
= 7896 3017
imp 7909 83
all 7910
imp 7911 83
+ 3473 20
+ 7913 111
s 7914
+ 7915 0
= 7916 3030
imp 7917 83
all 7918
imp 7919 83
= 7916 8
imp 7921 83
all 7922
imp 7923 83
imp 3039 7924
imp 7920 7925
+ 3492 96
+ 7927 207
s 7928
+ 7929 0
= 7930 20
imp 7931 83
all 7932
imp 7933 83
= 7930 8
imp 7935 83
all 7936
imp 7937 83
imp 92 7938
imp 7934 7939
all 7940
s 7903
spec 109 7942 231
spec 7941 3060 7943
spec 7926 7903 7944
+ 7942 54
= 7946 3060
spec 7910 54 231
+ 7895 54
= 7949 0
= 7942 2148
= 7895 4725
= 7949 4727
imp 1520 7953
imp 7952 7954
= 7915 8
+ 7915 54
= 7957 11
imp 1520 7958
imp 7956 7959
all 7960
= 7929 8
+ 7929 20
= 7963 11
imp 187 7964
imp 7962 7965
all 7966
all 7967
spec 194 7942 231
spec 7968 54 7969
spec 7961 2148 7970
spec 7955 1300 7971
= 7895 0
+ 54 7903
+ 54 7894
= 7975 0
= 7903 4754
= 7894 0
= 7975 1499
imp 7978 7979
imp 1498 7980
= 7914 0
+ 54 7914
= 7983 11
imp 7982 7984
imp 1503 7985
all 7986
spec 1514 7903 1515
spec 7987 1300 7988
spec 7981 4754 7989
mp 1496 7990 1573
+ 373 1302
+ 55 7992
+ 7993 1685
+ 7992 1684
= 7995 4753
+ 374 1311
+ 7997 1690
= 7998 4759
+ 55 7997
+ 8000 1693
= 8001 4762
imp 7999 8002
imp 400 8003
+ 375 1324
+ 8005 1699
= 8006 8
+ 55 8005
+ 8008 1702
= 8009 437
imp 8007 8010
imp 400 8011
all 8012
+ 401 1338
+ 8014 1709
= 8015 8
+ 55 8014
+ 8017 1712
= 8018 217
imp 8016 8019
imp 442 8020
all 8021
all 8022
+ 423 6038
+ 8024 96
= 8025 8
+ 55 8024
+ 8027 473
= 8028 217
imp 8026 8029
imp 442 8030
all 8031
all 8032
all 8033
spec 489 7992 502
spec 8034 1684 8035
spec 8023 54 8036
spec 8013 4753 8037
spec 8004 0 8038
mp 400 8039 508
+ 1302 1683
= 8041 4752
+ 1311 1689
= 8043 4758
+ 55 1311
+ 8045 1728
= 8046 4797
imp 8044 8047
imp 400 8048
+ 1324 1698
= 8050 8
+ 55 1324
+ 8052 1735
= 8053 437
imp 8051 8054
imp 400 8055
all 8056
+ 1338 1708
= 8058 8
+ 55 1338
+ 8060 1743
= 8061 217
imp 8059 8062
imp 442 8063
all 8064
all 8065
+ 55 6038
+ 8067 473
= 8068 217
imp 6080 8069
imp 442 8070
all 8071
all 8072
all 8073
spec 489 1302 502
spec 8074 1683 8075
spec 8066 54 8076
spec 8057 4752 8077
spec 8049 8 8078
mp 400 8079 508
+ 1301 768
= 8081 1301
+ 1310 776
= 8083 1310
+ 1419 1759
= 8085 4824
imp 8084 8086
imp 559 8087
+ 1323 788
= 8089 8
+ 1427 1766
= 8091 437
imp 8090 8092
imp 559 8093
all 8094
+ 1337 801
= 8096 8
+ 1436 1774
= 8098 217
imp 8097 8099
imp 578 8100
all 8101
all 8102
+ 6120 592
= 8104 217
imp 6119 8105
imp 578 8106
all 8107
all 8108
all 8109
spec 608 1301 621
spec 8110 768 8111
spec 8103 54 8112
spec 8095 1301 8113
spec 8088 20 8114
mp 559 8115 627
+ 1459 902
= 8117 1459
imp 2723 8118
imp 400 8119
+ 1464 909
= 8121 437
imp 2729 8122
imp 400 8123
all 8124
+ 1470 917
= 8126 217
imp 2736 8127
imp 442 8128
all 8129
all 8130
spec 6156 767 6157
spec 8131 54 8132
spec 8125 767 8133
spec 8120 96 8134
mp 400 8135 508
mp 2721 8136 2767
mp 8082 8116 8137
mp 8042 8080 8138
mp 7996 8040 8139
= 7902 7993
+ 373 7997
= 7893 8142
+ 8142 0
= 7894 8144
imp 1827 8145
imp 8143 8146
= 7913 8
= 7914 11
imp 275 8149
imp 8148 8150
all 8151
= 7927 8
+ 7927 20
= 8154 11
imp 187 8155
imp 8153 8156
all 8157
all 8158
spec 194 7902 231
spec 8159 20 8160
spec 8152 7993 8161
spec 8147 1685 8162
= 7893 0
+ 51 7992
+ 8165 771
+ 7992 770
= 8167 7992
+ 7997 778
= 8169 7997
+ 51 7997
+ 8171 782
= 8172 8000
imp 8170 8173
imp 559 8174
+ 8005 790
= 8176 8
+ 51 8005
+ 8178 794
= 8179 437
imp 8177 8180
imp 559 8181
all 8182
+ 8014 803
= 8184 8
+ 51 8014
+ 8186 807
= 8187 217
imp 8185 8188
imp 578 8189
all 8190
all 8191
+ 51 8024
+ 8193 592
= 8194 217
imp 8026 8195
imp 578 8196
all 8197
all 8198
all 8199
spec 608 7992 621
spec 8200 770 8201
spec 8192 54 8202
spec 8183 7992 8203
spec 8175 0 8204
mp 559 8205 627
+ 1302 769
= 8207 1302
+ 1311 777
= 8209 1311
+ 8045 832
= 8211 8045
imp 8210 8212
imp 400 8213
+ 1324 789
= 8215 8
+ 8052 839
= 8217 437
imp 8216 8218
imp 400 8219
all 8220
+ 1338 802
= 8222 8
+ 8060 847
= 8224 217
imp 8223 8225
imp 442 8226
all 8227
all 8228
spec 8074 769 8075
spec 8229 54 8230
spec 8221 1302 8231
spec 8214 8 8232
mp 400 8233 508
+ 1419 863
= 8235 1419
imp 8084 8236
imp 678 8237
+ 1427 870
= 8239 686
imp 8090 8240
imp 678 8241
all 8242
+ 1436 878
= 8244 217
imp 8097 8245
imp 691 8246
all 8247
all 8248
spec 6127 768 6128
spec 8249 1 8250
spec 8243 1301 8251
spec 8238 20 8252
mp 678 8253 720
mp 8082 8254 8137
mp 8208 8234 8255
mp 8168 8206 8256
= 7901 8165
+ 390 7997
= 3480 8259
+ 8259 0
= 7893 8261
imp 88 8262
imp 8260 8263
= 3473 8
= 7913 11
imp 187 8266
imp 8265 8267
all 8268
= 3492 8
+ 3492 20
= 8271 11
imp 187 8272
imp 8270 8273
all 8274
all 8275
spec 194 7901 231
spec 8276 0 8277
spec 8269 8165 8278
spec 8264 771 8279
= 3480 0
+ 980 1304
+ 979 1303
= 8283 7992
+ 986 1312
= 8285 7997
+ 990 1316
= 8287 8171
imp 8286 8288
imp 678 8289
+ 996 1325
= 8291 8
+ 1000 1329
= 8293 686
imp 8292 8294
imp 678 8295
all 8296
+ 1007 1339
= 8298 8
+ 1011 1343
= 8300 217
imp 8299 8301
imp 691 8302
all 8303
all 8304
spec 1032 1303 1033
spec 8305 1 8306
spec 8297 7992 8307
spec 8290 0 8308
mp 678 8309 720
+ 769 1302
= 8311 1302
+ 777 1311
= 8313 1311
+ 1043 1374
= 8315 8045
imp 8314 8316
imp 400 8317
+ 789 1324
= 8319 8
+ 1051 1382
= 8321 437
imp 8320 8322
imp 400 8323
all 8324
+ 802 1338
= 8326 8
+ 1060 1391
= 8328 217
imp 8327 8329
imp 442 8330
all 8331
all 8332
spec 1077 1302 1078
spec 8333 54 8334
spec 8325 1302 8335
spec 8318 8 8336
mp 400 8337 508
+ 863 1419
= 8339 1419
imp 4957 8340
imp 678 8341
+ 870 1427
= 8343 686
imp 4963 8344
imp 678 8345
all 8346
+ 878 1436
= 8348 217
imp 4970 8349
imp 691 8350
all 8351
all 8352
spec 1116 1301 1117
spec 8353 1 8354
spec 8347 1301 8355
spec 8342 20 8356
mp 678 8357 720
mp 4955 8358 5002
mp 8312 8338 8359
mp 8284 8310 8360
= 3480 1200
imp 275 8362
imp 1199 8363
= 3473 11
imp 1504 8365
imp 186 8366
all 8367
spec 1214 96 1215
spec 8368 980 8369
spec 8364 1304 8370
mp 1197 8371 1294
mp 1495 8372 1638
subst 8281 8282 8165 8361 8373
mp 8258 8280 8374
mp 954 8375 1678
subst 8164 8166 7993 8257 8376
mp 8141 8163 8377
mp 1826 8378 1888
subst 7978 7994 4754 8140 8379
mp 7977 7991 8380
subst 7976 4755 2148 4849 8381
spec 197 7903 231
subst 7973 7974 2148 8382 8383
mp 7951 7972 8384
mp 1496 8385 1573
subst 7950 4611 382 4723 8386
subst 7950 382 3060 3167 8387
mp 7947 7948 8388
intro 8389
mp 7912 7945 8390
= 3313 7893
imp 8392 83
all 8393
imp 8394 83
= 3318 7913
imp 8396 83
all 8397
imp 8398 83
+ 7913 8
= 3035 8400
imp 8401 83
all 8402
imp 8403 83
imp 2952 8404
imp 8399 8405
= 3330 7927
imp 8407 83
all 8408
imp 8409 83
+ 7927 8
= 3335 8411
imp 8412 83
all 8413
imp 8414 83
imp 92 8415
imp 8410 8416
all 8417
spec 3360 7902 3361
spec 8418 245 8419
spec 8406 20 8420
= 3369 3480
imp 8422 83
all 8423
imp 8424 83
= 3374 3473
imp 8426 83
all 8427
imp 8428 83
+ 3473 8
= 3318 8430
imp 8431 83
all 8432
imp 8433 83
imp 288 8434
imp 8429 8435
= 3386 3492
imp 8437 83
all 8438
imp 8439 83
+ 3492 8
= 3391 8441
imp 8442 83
all 8443
imp 8444 83
imp 92 8445
imp 8440 8446
all 8447
spec 3414 7901 3415
spec 8448 130 8449
spec 8436 0 8450
= 28 111
imp 8452 83
all 8453
imp 8454 83
spec 3432 96 3444
mp 158 8456 3449
spec 2973 96 2974
mp 238 8458 231
mp 8455 8457 8459
mp 8425 8451 8460
mp 3368 8461 3462
mp 8395 8421 8462
mp 3002 8463 231
mp 7908 8391 8464
mp 7900 7904 8465
intro 8466
mp 3003 3007 8467
mp 266 7892 8468
intro 8469
mp 259 8470 4547
intro 8471
mp 258 8472 4550
mp 228 231 8473
intro 8474
+ 7893 245
+ 8476 0
= 8477 4555
imp 8478 83
all 8479
imp 8480 83
= 4557 8476
imp 8482 83
all 8483
imp 8484 83
+ 7913 232
= 4576 8486
imp 8487 83
all 8488
imp 8489 83
+ 8486 0
= 8491 8
imp 8492 83
all 8493
imp 8494 83
imp 8495 4584
imp 8490 8496
+ 7902 130
spec 4601 8498 4603
spec 8497 4563 8499
+ 4602 1
= 8501 8498
spec 8483 1 231
+ 4556 1
= 8504 0
= 0 8476
= 8476 0
+ 7993 395
+ 7992 394
= 8509 2147
+ 7997 409
= 8511 2153
+ 8000 417
= 8513 2156
imp 8512 8514
imp 400 8515
+ 8005 431
= 8517 8
+ 8008 435
= 8519 437
imp 8518 8520
imp 400 8521
all 8522
+ 8014 452
= 8524 8
+ 8017 456
= 8526 217
imp 8525 8527
imp 442 8528
all 8529
all 8530
spec 8034 394 8035
spec 8531 54 8532
spec 8523 2147 8533
spec 8516 0 8534
mp 400 8535 508
+ 1302 393
= 8537 2146
+ 1311 408
= 8539 2152
+ 8045 515
= 8541 2199
imp 8540 8542
imp 400 8543
+ 1324 430
= 8545 8
+ 8052 524
= 8547 437
imp 8546 8548
imp 400 8549
all 8550
+ 1338 451
= 8552 8
+ 8060 533
= 8554 217
imp 8553 8555
imp 442 8556
all 8557
all 8558
spec 8074 393 8075
spec 8559 54 8560
spec 8551 2146 8561
spec 8544 8 8562
mp 400 8563 508
+ 1301 392
= 8565 386
+ 1310 407
= 8567 404
+ 1419 563
= 8569 2238
imp 8568 8570
imp 559 8571
+ 1323 429
= 8573 8
+ 1427 572
= 8575 437
imp 8574 8576
imp 559 8577
all 8578
+ 1337 450
= 8580 8
+ 1436 582
= 8582 217
imp 8581 8583
imp 578 8584
all 8585
all 8586
spec 8110 392 8111
spec 8587 54 8588
spec 8579 386 8589
spec 8572 20 8590
mp 559 8591 627
+ 1459 634
= 8593 633
imp 1126 8594
imp 400 8595
+ 1464 643
= 8597 437
imp 1132 8598
imp 400 8599
all 8600
+ 1470 652
= 8602 217
imp 1139 8603
imp 442 8604
all 8605
all 8606
spec 6156 385 6157
spec 8607 54 8608
spec 8601 385 8609
spec 8596 96 8610
mp 400 8611 508
mp 1124 8612 1191
mp 8566 8592 8613
mp 8538 8564 8614
mp 8510 8536 8615
= 8476 8144
imp 740 8617
imp 8143 8618
= 8486 11
imp 746 8620
imp 8148 8621
all 8622
spec 8159 130 8160
spec 8623 7993 8624
spec 8619 395 8625
mp 8141 8626 8377
mp 736 8627 1892
subst 8507 8508 2148 8616 8628
refl 8498
law 8630
subst 8506 8498 2148 8629 8631
+ 2148 1898
+ 2147 770
= 8634 2147
+ 2153 778
= 8636 2153
+ 2156 1904
= 8638 2156
imp 8637 8639
imp 400 8640
+ 2162 790
= 8642 8
+ 2165 1916
= 8644 437
imp 8643 8645
imp 400 8646
all 8647
+ 2172 803
= 8649 8
+ 2175 1929
= 8651 217
imp 8650 8652
imp 442 8653
all 8654
all 8655
spec 4646 770 4647
spec 8656 54 8657
spec 8648 2147 8658
spec 8641 0 8659
mp 400 8660 508
+ 2146 769
= 8662 2146
+ 2152 777
= 8664 2152
+ 2199 832
= 8666 2199
imp 8665 8667
imp 400 8668
+ 2161 789
= 8670 8
+ 2206 839
= 8672 437
imp 8671 8673
imp 400 8674
all 8675
+ 2171 802
= 8677 8
+ 2214 847
= 8679 217
imp 8678 8680
imp 442 8681
all 8682
all 8683
spec 4685 769 4686
spec 8684 54 8685
spec 8676 2146 8686
spec 8669 8 8687
mp 400 8688 508
+ 2238 863
= 8690 2238
imp 862 8691
imp 400 8692
+ 2245 870
= 8694 437
imp 869 8695
imp 400 8696
all 8697
+ 2253 878
= 8699 217
imp 877 8700
imp 442 8701
all 8702
all 8703
spec 4714 768 4715
spec 8704 54 8705
spec 8698 386 8706
spec 8693 20 8707
mp 400 8708 508
mp 860 8709 950
mp 8663 8689 8710
mp 8635 8661 8711
= 8504 4727
imp 2120 8713
imp 4726 8714
+ 4575 1
= 8716 11
imp 2120 8717
imp 4731 8718
all 8719
spec 4743 1 4744
spec 8720 2148 8721
spec 8715 1898 8722
mp 4724 8723 5129
mp 2116 8724 2830
subst 8505 8633 2148 8712 8725
subst 8505 2148 8498 8632 8726
mp 8502 8503 8727
intro 8728
mp 8485 8500 8729
+ 7893 0
= 8731 4554
imp 8732 83
all 8733
imp 8734 83
+ 7913 0
= 8736 4573
imp 8737 83
all 8738
imp 8739 83
= 8491 5145
imp 8741 83
all 8742
imp 8743 83
imp 288 8744
imp 8740 8745
+ 7927 0
= 8747 4587
imp 8748 83
all 8749
imp 8750 83
+ 8154 0
= 8752 5156
imp 8753 83
all 8754
imp 8755 83
imp 92 8756
imp 8751 8757
all 8758
+ 3511 111
+ 8760 0
= 8761 96
imp 8762 83
all 8763
imp 8764 83
+ 8760 20
+ 8766 0
= 8767 119
imp 8768 83
all 8769
imp 8770 83
imp 92 8771
imp 8765 8772
all 8773
all 8774
spec 128 7902 231
spec 8775 4562 8776
spec 8759 130 8777
spec 8746 96 8778
+ 3480 0
= 8780 297
imp 8781 83
all 8782
imp 8783 83
+ 3473 0
= 8785 321
imp 8786 83
all 8787
imp 8788 83
= 8736 2904
imp 8790 83
all 8791
imp 8792 83
imp 92 8793
imp 8789 8794
+ 3492 0
= 8796 345
imp 8797 83
all 8798
imp 8799 83
+ 8271 0
= 8801 2917
imp 8802 83
all 8803
imp 8804 83
imp 92 8805
imp 8800 8806
all 8807
+ 3511 0
= 8809 96
imp 8810 83
all 8811
imp 8812 83
+ 3511 20
+ 8814 0
= 8815 119
imp 8816 83
all 8817
imp 8818 83
imp 92 8819
imp 8813 8820
all 8821
all 8822
spec 128 7901 231
spec 8823 16 8824
spec 8808 0 8825
spec 8795 20 8826
= 112 20
imp 8828 83
all 8829
imp 8830 83
= 8785 21
imp 8832 83
all 8833
imp 8834 83
imp 270 8835
imp 101 8836
spec 126 96 2970
spec 8837 8 8838
mp 92 8839 2976
imp 275 270
spec 94 96 231
spec 8841 8 8842
subst 253 8 96 231 2983
mp 186 8843 8844
mp 8831 8840 8845
mp 8784 8827 8846
mp 5170 8847 5174
mp 8735 8779 8848
mp 283 8849 231
mp 8481 8730 8850
mp 4561 4564 8851
intro 8852
mp 284 296 8853
mp 116 279 8854
+ 4554 232
+ 8856 0
= 8857 7894
imp 8858 83
all 8859
imp 8860 83
= 7896 8856
imp 8862 83
all 8863
imp 8864 83
+ 4573 326
= 7916 8866
imp 8867 83
all 8868
imp 8869 83
+ 8866 0
= 8871 8
imp 8872 83
all 8873
imp 8874 83
imp 8875 7924
imp 8870 8876
+ 4562 245
spec 7941 8878 7943
spec 8877 7903 8879
+ 7942 1
= 8881 8878
spec 8863 1 231
+ 7895 1
= 8884 0
= 0 8856
= 8856 0
+ 4866 982
+ 4865 981
= 8889 2147
+ 4870 987
= 8891 2153
+ 4873 991
= 8893 2156
imp 8892 8894
imp 400 8895
+ 4878 997
= 8897 8
+ 4881 1001
= 8899 437
imp 8898 8900
imp 400 8901
all 8902
+ 4887 1008
= 8904 8
+ 4890 1012
= 8906 217
imp 8905 8907
imp 442 8908
all 8909
all 8910
spec 4907 981 4908
spec 8911 54 8912
spec 8903 2147 8913
spec 8896 0 8914
mp 400 8915 508
+ 1683 387
= 8917 2146
+ 1689 405
= 8919 2152
+ 4918 1044
= 8921 2199
imp 8920 8922
imp 400 8923
+ 1698 427
= 8925 8
+ 4925 1052
= 8927 437
imp 8926 8928
imp 400 8929
all 8930
+ 1708 448
= 8932 8
+ 4933 1061
= 8934 217
imp 8933 8935
imp 442 8936
all 8937
all 8938
spec 4947 387 4948
spec 8939 54 8940
spec 8931 2146 8941
spec 8924 8 8942
mp 400 8943 508
+ 1759 562
= 8945 2238
imp 1087 8946
imp 400 8947
+ 1766 571
= 8949 437
imp 1093 8950
imp 400 8951
all 8952
+ 1774 581
= 8954 217
imp 1100 8955
imp 442 8956
all 8957
all 8958
spec 4397 386 4398
spec 8959 54 8960
spec 8953 386 8961
spec 8948 20 8962
mp 400 8963 508
mp 1085 8964 1192
mp 8918 8944 8965
mp 8890 8916 8966
= 8856 5009
imp 746 8968
imp 5008 8969
= 8866 11
imp 1204 8971
imp 5013 8972
all 8973
spec 5024 245 5025
spec 8974 4866 8975
spec 8970 982 8976
mp 5006 8977 5122
mp 1196 8978 1642
subst 8887 8888 2148 8967 8979
refl 8878
law 8981
subst 8886 8878 2148 8980 8982
= 8884 4727
imp 2120 8984
imp 7952 8985
+ 7915 1
= 8987 11
imp 2120 8988
imp 7956 8989
all 8990
spec 7968 1 7969
spec 8991 2148 8992
spec 8986 1898 8993
mp 7951 8994 8384
mp 2116 8995 2830
subst 8885 8633 2148 8712 8996
subst 8885 2148 8878 8983 8997
mp 8882 8883 8998
intro 8999
mp 8865 8880 9000
+ 4554 0
= 9002 7893
imp 9003 83
all 9004
imp 9005 83
+ 4573 0
= 9007 7913
imp 9008 83
all 9009
imp 9010 83
= 8871 8400
imp 9012 83
all 9013
imp 9014 83
imp 2952 9015
imp 9011 9016
+ 4587 0
= 9018 7927
imp 9019 83
all 9020
imp 9021 83
+ 5019 0
= 9023 8411
imp 9024 83
all 9025
imp 9026 83
imp 92 9027
imp 9022 9028
all 9029
+ 3344 206
+ 9031 0
= 9032 96
imp 9033 83
all 9034
imp 9035 83
+ 9031 20
+ 9037 0
= 9038 119
imp 9039 83
all 9040
imp 9041 83
imp 92 9042
imp 9036 9043
all 9044
all 9045
spec 128 4562 231
spec 9046 7902 9047
spec 9030 245 9048
spec 9017 20 9049
= 112 8
imp 9051 83
all 9052
imp 9053 83
= 9007 8430
imp 9055 83
all 9056
imp 9057 83
imp 9054 9058
imp 8429 9059
spec 8448 20 8449
spec 9060 0 9061
mp 8425 9062 8460
imp 1827 9054
spec 94 20 231
spec 9064 0 9065
subst 3446 0 20 231 3460
mp 187 9066 9067
mp 105 9063 9068
mp 9006 9050 9069
mp 3002 9070 231
mp 8861 9001 9071
mp 7900 7904 9072
intro 9073
mp 3003 3007 9074
mp 266 8855 9075
intro 9076
mp 253 9077 6714
mp 228 231 9078
intro 9079
mp 262 8475 9080
intro 9081
dne 9082
intro 9083
imp 244 83
spec 6297 96 6298
+ 207 111
s 9087
+ 9088 0
= 9089 9087
imp 9090 83
all 9091
imp 9092 83
spec 143 210 231
= 7793 9087
imp 9095 83
all 9096
imp 9097 83
= 9089 7246
imp 9099 83
all 9100
imp 9101 83
s 208
+ 9103 0
= 9104 7260
imp 9105 83
all 9106
imp 9107 83
= 7798 8
imp 9109 83
all 9110
imp 9111 83
= 9104 8
imp 9113 83
all 9114
imp 9115 83
imp 9112 9116
imp 9108 9117
+ 444 206
s 9119
+ 9120 0
= 9121 20
imp 9122 83
all 9123
imp 9124 83
= 9121 8
imp 9126 83
all 9127
imp 9128 83
imp 92 9129
imp 9125 9130
all 9131
s 210
spec 109 9133 231
spec 9132 7291 9134
spec 9118 210 9135
+ 9133 1
= 9137 7291
spec 9100 1 231
+ 9088 1
= 9140 0
= 0 7246
refl 7291
law 9143
subst 9142 7291 6783 7567 9144
= 9133 6783
= 9088 7085
= 9140 7087
imp 2120 9148
imp 9147 9149
= 9103 8
+ 9103 1
= 9152 11
imp 2120 9153
imp 9151 9154
all 9155
= 9120 8
+ 9120 20
= 9158 11
imp 187 9159
imp 9157 9160
all 9161
all 9162
spec 194 9133 231
spec 9163 1 9164
spec 9156 6783 9165
spec 9150 1898 9166
= 9088 0
+ 54 210
+ 54 9087
= 9170 0
= 210 5792
= 9087 0
= 9170 1499
imp 9173 9174
imp 1498 9175
= 208 0
+ 54 208
= 9178 11
imp 9177 9179
imp 1503 9180
all 9181
spec 1514 210 1515
spec 9182 1300 9183
spec 9176 5792 9184
mp 1496 9185 1573
+ 3546 1304
+ 3545 1303
= 9188 5791
+ 3553 1312
= 9190 5797
+ 3560 1316
= 9192 5800
imp 9191 9193
imp 678 9194
+ 3569 1325
= 9196 8
+ 3572 1329
= 9198 686
imp 9197 9199
imp 678 9200
all 9201
+ 3581 1339
= 9203 8
+ 3584 1343
= 9205 217
imp 9204 9206
imp 691 9207
all 9208
all 9209
spec 3605 1303 3606
spec 9210 1 9211
spec 9202 5791 9212
spec 9195 0 9213
mp 678 9214 720
+ 3544 1302
= 9216 5790
+ 3552 1311
= 9218 5796
+ 3616 1374
= 9220 5849
imp 9219 9221
imp 678 9222
+ 3568 1324
= 9224 8
+ 3624 1382
= 9226 686
imp 9225 9227
imp 678 9228
all 9229
+ 3580 1338
= 9231 8
+ 3632 1391
= 9233 217
imp 9232 9234
imp 691 9235
all 9236
all 9237
spec 3648 1302 3649
spec 9238 1 9239
spec 9230 5790 9240
spec 9223 8 9241
mp 678 9242 720
+ 3659 1419
= 9244 5891
imp 7699 9245
imp 678 9246
+ 3667 1427
= 9248 686
imp 7705 9249
imp 678 9250
all 9251
+ 3675 1436
= 9253 217
imp 7712 9254
imp 691 9255
all 9256
all 9257
spec 6877 1301 6878
spec 9258 1 9259
spec 9252 5641 9260
spec 9247 20 9261
mp 678 9262 720
mp 7697 9263 7753
mp 9217 9243 9264
mp 9189 9215 9265
= 9087 3777
imp 275 9267
imp 3776 9268
= 208 11
imp 1504 9270
imp 3781 9271
all 9272
spec 3792 96 3793
spec 9273 3546 9274
spec 9269 1304 9275
mp 3774 9276 3866
mp 1495 9277 1638
subst 9173 9187 5792 9266 9278
mp 9172 9186 9279
subst 9171 7112 6783 7191 9280
spec 197 210 231
subst 9168 9169 6783 9281 9282
mp 9146 9167 9283
mp 2116 9284 2830
subst 9141 6932 6783 7083 9285
subst 9141 6783 7291 9145 9286
mp 9138 9139 9287
intro 9288
mp 9102 9136 9289
spec 7853 96 7882
mp 237 9291 231
mp 244 9292 231
mp 9098 9290 9293
mp 9093 9094 9294
intro 9295
mp 9085 9086 9296
mp 237 231 9297
mp 238 9084 9298
mp 228 231 9299
intro 9300
mp 261 7236 9301
intro 9302
dne 9303
intro 9304
imp 260 83
imp 254 9306
mp 260 231 231
intro 9308
intro 9309
mp 9307 231 9310
intro 9311
dne 9312
mp 260 9305 9313
intro 9314
mp 254 231 231
intro 9316
intro 9317
mp 9307 231 9318
intro 9319
dne 9320
mp 254 9315 9321
intro 9322
imp 247 83
imp 239 9324
mp 247 231 231
intro 9326
intro 9327
mp 9325 231 9328
intro 9329
dne 9330
mp 247 9323 9331
intro 9332
mp 239 231 231
intro 9334
intro 9335
mp 9325 231 9336
intro 9337
dne 9338
mp 239 9333 9339
intro 9340
mp 230 231 9341
imp 5170 187
imp 105 9343
spec 173 8 231
spec 9344 0 9345
imp 178 83
spec 184 0 231
spec 183 8 9348
+ 96 232
+ 9350 8
+ 9351 20
s 9352
+ 9353 0
= 9354 9352
imp 9355 83
all 9356
imp 9357 83
+ 20 245
+ 9359 0
+ 9360 8
spec 143 9361 231
+ 117 245
+ 9363 9
+ 9364 0
= 9365 9352
imp 9366 83
all 9367
imp 9368 83
= 9354 9364
imp 9370 83
all 9371
imp 9372 83
+ 111 326
+ 9374 20
+ 9375 96
s 9376
+ 9377 0
+ 6300 232
+ 9379 130
= 9378 9380
imp 9381 83
all 9382
imp 9383 83
+ 9380 0
= 9385 8
imp 9386 83
all 9387
imp 9388 83
= 9378 8
imp 9390 83
all 9391
imp 9392 83
imp 9389 9393
imp 9384 9394
+ 207 751
+ 9396 96
+ 9397 111
s 9398
+ 9399 0
= 9400 20
imp 9401 83
all 9402
imp 9403 83
= 9400 8
imp 9405 83
all 9406
imp 9407 83
imp 92 9408
imp 9404 9409
all 9410
+ 119 130
+ 9412 147
s 9361
spec 109 9414 231
spec 9411 9413 9415
spec 9395 9361 9416
+ 9414 1
= 9418 9413
spec 9371 1 231
+ 9353 1
= 9421 0
= 0 9364
= 9364 0
+ 51 2147
+ 55 1299
+ 9425 9426
+ 51 2153
+ 55 1309
+ 9428 9429
= 9430 419
imp 4615 9431
imp 559 9432
+ 51 2162
+ 55 1322
+ 9434 9435
= 9436 437
imp 4621 9437
imp 559 9438
all 9439
+ 51 2172
+ 55 1336
+ 9441 9442
= 9443 217
imp 4628 9444
imp 578 9445
all 9446
all 9447
+ 51 4636
+ 9449 592
= 9450 217
imp 4638 9451
imp 578 9452
all 9453
all 9454
all 9455
spec 608 2147 621
spec 9456 1299 9457
spec 9448 54 9458
spec 9440 381 9459
spec 9433 0 9460
mp 559 9461 627
mp 4613 9462 4722
= 147 9426
= 9412 9425
+ 390 2153
= 9363 9466
= 9 0
+ 9466 0
= 9364 9469
imp 9468 9470
imp 9467 9471
= 9379 8
= 9380 11
imp 3455 9474
imp 9473 9475
all 9476
+ 6318 326
= 9478 8
+ 9478 20
= 9480 11
imp 187 9481
imp 9479 9482
all 9483
all 9484
spec 194 9412 231
spec 9485 147 9486
spec 9477 9425 9487
spec 9472 9426 9488
= 9363 0
+ 8165 395
+ 8171 417
= 9492 9428
imp 8512 9493
imp 678 9494
+ 8178 435
= 9496 686
imp 8518 9497
imp 678 9498
all 9499
+ 8186 456
= 9501 217
imp 8525 9502
imp 691 9503
all 9504
all 9505
+ 8193 473
= 9507 217
imp 8026 9508
imp 691 9509
all 9510
all 9511
all 9512
spec 713 7992 714
spec 9513 394 9514
spec 9506 1 9515
spec 9500 2147 9516
spec 9495 0 9517
mp 678 9518 720
mp 8510 9519 8615
= 119 8165
= 117 8259
= 9363 8261
imp 740 9523
imp 9522 9524
= 6300 8
= 9379 11
imp 746 9527
imp 9526 9528
all 9529
+ 6318 20
= 9531 11
imp 187 9532
imp 7763 9533
all 9534
all 9535
spec 194 119 231
spec 9536 130 9537
spec 9530 8165 9538
spec 9525 395 9539
= 117 0
+ 1304 980
+ 1303 979
= 9543 7992
+ 1312 986
= 9545 7997
+ 1316 990
= 9547 8171
imp 9546 9548
imp 678 9549
+ 1325 996
= 9551 8
+ 1329 1000
= 9553 686
imp 9552 9554
imp 678 9555
all 9556
+ 1339 1007
= 9558 8
+ 1343 1011
= 9560 217
imp 9559 9561
imp 691 9562
all 9563
all 9564
spec 6049 979 6050
spec 9565 1 9566
spec 9557 7992 9567
spec 9550 0 9568
mp 678 9569 720
+ 1374 1043
= 9571 8045
imp 8210 9572
imp 559 9573
+ 1382 1051
= 9575 437
imp 8216 9576
imp 559 9577
all 9578
+ 1391 1060
= 9580 217
imp 8223 9581
imp 578 9582
all 9583
all 9584
+ 6081 592
= 9586 217
imp 6080 9587
imp 578 9588
all 9589
all 9590
all 9591
spec 608 1302 621
spec 9592 769 9593
spec 9585 54 9594
spec 9579 1302 9595
spec 9574 8 9596
mp 559 9597 627
mp 8208 9598 8255
mp 9544 9570 9599
= 117 6168
imp 187 9601
imp 6167 9602
= 6300 11
imp 1827 9604
imp 4473 9605
all 9606
spec 6181 8 6182
spec 9607 1304 9608
spec 9603 980 9609
mp 1495 9610 1638
mp 1197 9611 1294
subst 9541 9542 8165 9600 9612
mp 9521 9540 9613
mp 736 9614 1892
subst 9490 9491 9425 9520 9615
mp 9465 9489 9616
+ 54 8
= 9618 0
+ 1300 771
+ 1299 770
= 9621 1299
+ 1309 778
= 9623 1309
+ 1315 782
= 9625 9429
imp 9624 9626
imp 559 9627
+ 1322 790
= 9629 8
+ 1328 794
= 9631 437
imp 9630 9632
imp 559 9633
all 9634
+ 1336 803
= 9636 8
+ 1342 807
= 9638 217
imp 9637 9639
imp 578 9640
all 9641
all 9642
spec 2188 770 2189
spec 9643 54 9644
spec 9635 1299 9645
spec 9628 0 9646
mp 559 9647 627
+ 1298 769
= 9649 1298
+ 1308 777
= 9651 1308
+ 1373 832
= 9653 1373
imp 9652 9654
imp 678 9655
+ 1321 789
= 9657 8
+ 1381 839
= 9659 686
imp 9658 9660
imp 678 9661
all 9662
+ 1335 802
= 9664 8
+ 1390 847
= 9666 217
imp 9665 9667
imp 691 9668
all 9669
all 9670
spec 1407 769 1408
spec 9671 1 9672
spec 9663 1298 9673
spec 9656 8 9674
mp 678 9675 720
+ 1418 863
= 9677 1418
imp 1758 9678
imp 678 9679
+ 1426 870
= 9681 686
imp 1765 9682
imp 678 9683
all 9684
+ 1435 878
= 9686 217
imp 1773 9687
imp 691 9688
all 9689
all 9690
spec 1452 768 1453
spec 9691 1 9692
spec 9685 392 9693
spec 9680 20 9694
mp 678 9695 720
mp 1756 9696 1822
mp 9650 9676 9697
mp 9622 9648 9698
= 9618 1499
imp 88 9700
imp 1498 9701
spec 1514 0 1515
spec 1513 1300 9703
spec 9702 771 9704
mp 1496 9705 1573
mp 954 9706 1678
subst 9619 9620 9426 9699 9707
spec 197 0 231
subst 9468 196 9426 9708 9709
mp 9464 9617 9710
subst 9424 9427 382 9463 9711
refl 9413
law 9713
subst 9423 9413 382 9712 9714
= 9414 382
= 9353 2118
= 9421 2121
imp 2120 9718
imp 9717 9719
= 9377 8
+ 9377 1
= 9722 11
imp 2120 9723
imp 9721 9724
all 9725
= 9399 8
+ 9399 20
= 9728 11
imp 187 9729
imp 9727 9730
all 9731
all 9732
spec 194 9414 231
spec 9733 1 9734
spec 9726 382 9735
spec 9720 1898 9736
= 9353 0
+ 54 9361
+ 54 9352
= 9740 0
= 9361 2148
= 9352 0
= 9740 1499
imp 9743 9744
imp 1498 9745
= 9376 0
+ 54 9376
= 9748 11
imp 9747 9749
imp 1503 9750
all 9751
spec 1514 9361 1515
spec 9752 1300 9753
spec 9746 2148 9754
mp 1496 9755 1573
+ 390 2146
+ 55 9757
+ 9758 980
+ 9757 979
= 9760 2147
+ 199 2152
+ 9762 986
= 9763 2153
+ 55 9762
+ 9765 990
= 9766 2156
imp 9764 9767
imp 400 9768
+ 391 2161
+ 9770 996
= 9771 8
+ 55 9770
+ 9773 1000
= 9774 437
imp 9772 9775
imp 400 9776
all 9777
+ 376 2171
+ 9779 1007
= 9780 8
+ 55 9779
+ 9782 1011
= 9783 217
imp 9781 9784
imp 442 9785
all 9786
all 9787
+ 402 4635
+ 9789 96
= 9790 8
+ 55 9789
+ 9792 473
= 9793 217
imp 9791 9794
imp 442 9795
all 9796
all 9797
all 9798
spec 489 9757 502
spec 9799 979 9800
spec 9788 54 9801
spec 9778 2147 9802
spec 9769 0 9803
mp 400 9804 508
+ 51 2152
+ 9806 1043
= 9807 2199
imp 8665 9808
imp 559 9809
+ 51 2161
+ 9811 1051
= 9812 437
imp 8671 9813
imp 559 9814
all 9815
+ 51 2171
+ 9817 1060
= 9818 217
imp 8678 9819
imp 578 9820
all 9821
all 9822
+ 51 4635
+ 9824 592
= 9825 217
imp 4677 9826
imp 578 9827
all 9828
all 9829
all 9830
spec 608 2146 621
spec 9831 769 9832
spec 9823 54 9833
spec 9816 2146 9834
spec 9810 8 9835
mp 559 9836 627
mp 8663 9837 8710
mp 9761 9805 9838
= 9360 9758
+ 373 9762
= 9351 9841
+ 9841 0
= 9352 9843
imp 187 9844
imp 9842 9845
= 9375 8
= 9376 11
imp 1827 9848
imp 9847 9849
all 9850
= 9397 8
+ 9397 20
= 9853 11
imp 187 9854
imp 9852 9855
all 9856
all 9857
spec 194 9360 231
spec 9858 8 9859
spec 9851 9758 9860
spec 9846 980 9861
= 9351 0
+ 51 9757
+ 9864 771
+ 9757 770
= 9866 9757
+ 9762 778
= 9868 9762
+ 51 9762
+ 9870 782
= 9871 9765
imp 9869 9872
imp 559 9873
+ 9770 790
= 9875 8
+ 51 9770
+ 9877 794
= 9878 437
imp 9876 9879
imp 559 9880
all 9881
+ 9779 803
= 9883 8
+ 51 9779
+ 9885 807
= 9886 217
imp 9884 9887
imp 578 9888
all 9889
all 9890
+ 51 9789
+ 9892 592
= 9893 217
imp 9791 9894
imp 578 9895
all 9896
all 9897
all 9898
spec 608 9757 621
spec 9899 770 9900
spec 9891 54 9901
spec 9882 9757 9902
spec 9874 0 9903
mp 559 9904 627
+ 9806 832
= 9906 9806
imp 8665 9907
imp 678 9908
+ 9811 839
= 9910 686
imp 8671 9911
imp 678 9912
all 9913
+ 9817 847
= 9915 217
imp 8678 9916
imp 691 9917
all 9918
all 9919
+ 9824 473
= 9921 217
imp 4677 9922
imp 691 9923
all 9924
all 9925
all 9926
spec 713 2146 714
spec 9927 769 9928
spec 9920 1 9929
spec 9914 2146 9930
spec 9909 8 9931
mp 678 9932 720
mp 8663 9933 8710
mp 9867 9905 9934
= 9359 9864
+ 390 9762
= 9350 9937
+ 9937 0
= 9351 9939
imp 88 9940
imp 9938 9941
= 9374 8
= 9375 11
imp 187 9944
imp 9943 9945
all 9946
= 9396 8
+ 9396 20
= 9949 11
imp 187 9950
imp 9948 9951
all 9952
all 9953
spec 194 9359 231
spec 9954 0 9955
spec 9947 9864 9956
spec 9942 771 9957
= 9350 0
+ 1685 982
+ 1684 981
= 9961 9757
+ 1690 987
= 9963 9762
+ 1693 991
= 9965 9870
imp 9964 9966
imp 678 9967
+ 1699 997
= 9969 8
+ 1702 1001
= 9971 686
imp 9970 9972
imp 678 9973
all 9974
+ 1709 1008
= 9976 8
+ 1712 1012
= 9978 217
imp 9977 9979
imp 691 9980
all 9981
all 9982
spec 4321 981 4322
spec 9983 1 9984
spec 9975 9757 9985
spec 9968 0 9986
mp 678 9987 720
+ 1728 1044
= 9989 9806
imp 8920 9990
imp 678 9991
+ 1735 1052
= 9993 686
imp 8926 9994
imp 678 9995
all 9996
+ 1743 1061
= 9998 217
imp 8933 9999
imp 691 10000
all 10001
all 10002
spec 4360 387 4361
spec 10003 1 10004
spec 9997 2146 10005
spec 9992 8 10006
mp 678 10007 720
mp 8918 10008 8965
mp 9962 9988 10009
= 9350 4464
imp 746 10011
imp 4463 10012
= 9374 11
imp 1204 10014
imp 1209 10015
all 10016
spec 4478 245 4479
spec 10017 1685 10018
spec 10013 982 10019
mp 1826 10020 1888
mp 1196 10021 1642
subst 9959 9960 9864 10010 10022
mp 9936 9958 10023
mp 954 10024 1678
subst 9863 9865 9758 9935 10025
mp 9840 9862 10026
mp 1197 10027 1294
subst 9743 9759 2148 9839 10028
mp 9742 9756 10029
subst 9741 2149 382 2288 10030
spec 197 9361 231
subst 9738 9739 382 10031 10032
mp 9716 9737 10033
mp 2116 10034 2830
subst 9422 1899 382 2115 10035
subst 9422 382 9413 9715 10036
mp 9419 9420 10037
intro 10038
mp 9373 9417 10039
+ 9363 0
= 10041 9351
imp 10042 83
all 10043
imp 10044 83
+ 9379 0
= 10046 9375
imp 10047 83
all 10048
imp 10049 83
+ 9375 8
= 9385 10051
imp 10052 83
all 10053
imp 10054 83
imp 166 10055
imp 10050 10056
+ 9478 0
= 10058 9397
imp 10059 83
all 10060
imp 10061 83
+ 9480 0
+ 9397 8
= 10063 10064
imp 10065 83
all 10066
imp 10067 83
imp 92 10068
imp 10062 10069
all 10070
+ 6337 751
+ 10072 0
= 10073 96
imp 10074 83
all 10075
imp 10076 83
+ 10072 20
+ 10078 0
= 10079 119
imp 10080 83
all 10081
imp 10082 83
imp 92 10083
imp 10077 10084
all 10085
all 10086
spec 128 9412 231
spec 10087 9360 10088
spec 10071 147 10089
spec 10057 8 10090
= 118 9350
imp 10092 83
all 10093
imp 10094 83
+ 6300 0
= 10096 9374
imp 10097 83
all 10098
imp 10099 83
+ 9374 8
= 10046 10101
imp 10102 83
all 10103
imp 10104 83
imp 288 10105
imp 10100 10106
+ 6318 0
= 10108 9396
imp 10109 83
all 10110
imp 10111 83
+ 9531 0
+ 9396 8
= 10113 10114
imp 10115 83
all 10116
imp 10117 83
imp 92 10118
imp 10112 10119
all 10120
+ 6337 0
= 10122 96
imp 10123 83
all 10124
imp 10125 83
+ 7769 0
= 10127 119
imp 10128 83
all 10129
imp 10130 83
imp 92 10131
imp 10126 10132
all 10133
all 10134
spec 128 119 231
spec 10135 9359 10136
spec 10121 130 10137
spec 10107 0 10138
= 10096 3434
imp 10140 83
all 10141
imp 10142 83
imp 105 10143
imp 244 10144
+ 6176 0
= 10146 4514
imp 10147 83
all 10148
imp 10149 83
imp 92 10150
imp 6255 10151
all 10152
= 4508 96
imp 10154 83
all 10155
imp 10156 83
= 4513 119
imp 10158 83
all 10159
imp 10160 83
imp 92 10161
imp 10157 10162
all 10163
all 10164
spec 128 96 231
spec 10165 20 10166
spec 10153 8 10167
spec 10145 245 10168
spec 8841 20 8842
mp 228 10170 231
mp 116 10169 10171
mp 3422 10172 3452
mp 10095 10139 10173
mp 3368 10174 3462
mp 10045 10091 10175
mp 178 10176 231
mp 9369 10040 10177
mp 9358 9362 10178
intro 10179
mp 9347 9349 10180
mp 92 9346 10181
imp 3368 83
imp 10183 5170
spec 184 8 231
spec 10184 0 10185
+ 9363 8
s 10187
+ 10188 0
= 10189 10187
imp 10190 83
all 10191
imp 10192 83
+ 9412 0
spec 143 10194 231
+ 9351 130
+ 10196 0
= 10197 10187
imp 10198 83
all 10199
imp 10200 83
= 10189 10196
imp 10202 83
all 10203
imp 10204 83
+ 9379 20
s 10206
+ 10207 0
+ 9375 245
= 10208 10209
imp 10210 83
all 10211
imp 10212 83
+ 10209 0
= 10214 8
imp 10215 83
all 10216
imp 10217 83
= 10208 8
imp 10219 83
all 10220
imp 10221 83
imp 10218 10222
imp 10213 10223
+ 9478 96
s 10225
+ 10226 0
= 10227 20
imp 10228 83
all 10229
imp 10230 83
= 10227 8
imp 10232 83
all 10233
imp 10234 83
imp 92 10235
imp 10231 10236
all 10237
+ 9360 9
s 10194
spec 109 10240 231
spec 10238 10239 10241
spec 10224 10194 10242
+ 10240 1
= 10244 10239
spec 10203 1 231
+ 10188 1
= 10247 0
= 0 10196
= 10196 0
+ 373 1298
+ 51 10251
+ 9758 10252
+ 9757 10251
= 10254 381
+ 374 1308
+ 9762 10256
= 10257 414
+ 51 10256
+ 9765 10259
= 10260 419
imp 10258 10261
imp 400 10262
+ 375 1321
+ 9770 10264
= 10265 8
+ 51 10264
+ 9773 10267
= 10268 437
imp 10266 10269
imp 400 10270
all 10271
+ 401 1335
+ 9779 10273
= 10274 8
+ 51 10273
+ 9782 10276
= 10277 217
imp 10275 10278
imp 442 10279
all 10280
all 10281
spec 9799 10251 9800
spec 10282 54 10283
spec 10272 381 10284
spec 10263 0 10285
mp 400 10286 508
+ 55 1308
+ 9806 10288
= 10289 517
imp 4656 10290
imp 559 10291
+ 55 1321
+ 9811 10293
= 10294 437
imp 4662 10295
imp 559 10296
all 10297
+ 55 1335
+ 9817 10299
= 10300 217
imp 4669 10301
imp 578 10302
all 10303
all 10304
spec 9831 1298 9832
spec 10305 54 10306
spec 10298 380 10307
spec 10292 8 10308
mp 559 10309 627
mp 4654 10310 4721
mp 10255 10287 10311
= 9 10252
= 10196 9843
imp 3455 10314
imp 9842 10315
= 10209 11
imp 740 10317
imp 9847 10318
all 10319
spec 9858 9 9859
spec 10320 9758 10321
spec 10316 10252 10322
mp 9840 10323 10026
= 1509 0
+ 1300 980
+ 1299 979
= 10327 10251
+ 1309 986
= 10329 10256
+ 1315 990
= 10331 10259
imp 10330 10332
imp 678 10333
+ 1322 996
= 10335 8
+ 1328 1000
= 10337 686
imp 10336 10338
imp 678 10339
all 10340
+ 1336 1007
= 10342 8
+ 1342 1011
= 10344 217
imp 10343 10345
imp 691 10346
all 10347
all 10348
spec 1362 979 1363
spec 10349 1 10350
spec 10341 10251 10351
spec 10334 0 10352
mp 678 10353 720
+ 1373 1043
= 10355 10288
imp 9652 10356
imp 559 10357
+ 1381 1051
= 10359 437
imp 9658 10360
imp 559 10361
all 10362
+ 1390 1060
= 10364 217
imp 9665 10365
imp 578 10366
all 10367
all 10368
spec 2227 769 2228
spec 10369 54 10370
spec 10363 1298 10371
spec 10358 8 10372
mp 559 10373 627
mp 9650 10374 9697
mp 10328 10354 10375
= 1509 1499
imp 187 10377
imp 1498 10378
= 697 11
imp 1827 10380
imp 1503 10381
all 10382
spec 1514 8 1515
spec 10383 1300 10384
spec 10379 980 10385
mp 1496 10386 1573
mp 1197 10387 1294
subst 10325 10326 10252 10376 10388
spec 197 8 231
subst 3455 9618 10252 10389 10390
mp 10313 10324 10391
subst 10250 10253 382 10312 10392
refl 10239
law 10394
subst 10249 10239 382 10393 10395
= 10240 382
= 10188 2118
= 10247 2121
imp 2120 10399
imp 10398 10400
= 10207 8
+ 10207 1
= 10403 11
imp 2120 10404
imp 10402 10405
all 10406
= 10226 8
+ 10226 20
= 10409 11
imp 187 10410
imp 10408 10411
all 10412
all 10413
spec 194 10240 231
spec 10414 1 10415
spec 10407 382 10416
spec 10401 1898 10417
= 10188 0
+ 54 10194
+ 54 10187
= 10421 0
= 10194 2148
= 10187 0
= 10421 1499
imp 10424 10425
imp 1498 10426
= 10206 0
+ 54 10206
= 10429 11
imp 10428 10430
imp 1503 10431
all 10432
spec 1514 10194 1515
spec 10433 1300 10434
spec 10427 2148 10435
mp 1496 10436 1573
+ 9425 771
+ 9428 782
= 10439 2156
imp 8637 10440
imp 559 10441
+ 9434 794
= 10443 437
imp 8643 10444
imp 559 10445
all 10446
+ 9441 807
= 10448 217
imp 8650 10449
imp 578 10450
all 10451
all 10452
spec 9456 770 9457
spec 10453 54 10454
spec 10447 2147 10455
spec 10442 0 10456
mp 559 10457 627
mp 8635 10458 8711
= 10187 9469
imp 88 10460
imp 9467 10461
= 10206 11
imp 187 10463
imp 9473 10464
all 10465
spec 9485 0 9486
spec 10466 9425 10467
spec 10462 771 10468
mp 9465 10469 9616
mp 954 10470 1678
subst 10424 10438 2148 10459 10471
mp 10423 10437 10472
subst 10422 2149 382 2288 10473
spec 197 10194 231
subst 10419 10420 382 10474 10475
mp 10397 10418 10476
mp 2116 10477 2830
subst 10248 1899 382 2115 10478
subst 10248 382 10239 10396 10479
mp 10245 10246 10480
intro 10481
mp 10205 10243 10482
+ 9351 0
= 10484 9363
imp 10485 83
all 10486
imp 10487 83
+ 9375 0
= 10489 9379
imp 10490 83
all 10491
imp 10492 83
+ 9379 8
= 10214 10494
imp 10495 83
all 10496
imp 10497 83
imp 3368 10498
imp 10493 10499
+ 9397 0
= 10501 9478
imp 10502 83
all 10503
imp 10504 83
+ 9853 0
+ 9478 8
= 10506 10507
imp 10508 83
all 10509
imp 10510 83
imp 92 10511
imp 10505 10512
all 10513
+ 206 2868
+ 10515 111
+ 10516 0
= 10517 96
imp 10518 83
all 10519
imp 10520 83
+ 10516 20
+ 10522 0
= 10523 119
imp 10524 83
all 10525
imp 10526 83
imp 92 10527
imp 10521 10528
all 10529
all 10530
spec 128 9360 231
spec 10531 9412 10532
spec 10514 9 10533
spec 10500 0 10534
+ 9350 0
= 10536 117
imp 10537 83
all 10538
imp 10539 83
+ 9374 0
= 10541 6300
imp 10542 83
all 10543
imp 10544 83
+ 6300 8
= 10489 10546
imp 10547 83
all 10548
imp 10549 83
imp 92 10550
imp 10545 10551
+ 9396 0
= 10553 6318
imp 10554 83
all 10555
imp 10556 83
+ 9949 0
= 10558 7803
imp 10559 83
all 10560
imp 10561 83
imp 92 10562
imp 10557 10563
all 10564
+ 10515 0
= 10566 96
imp 10567 83
all 10568
imp 10569 83
+ 10515 20
+ 10571 0
= 10572 119
imp 10573 83
all 10574
imp 10575 83
imp 92 10576
imp 10570 10577
all 10578
all 10579
spec 128 9359 231
spec 10580 119 10581
spec 10565 0 10582
spec 10552 130 10583
= 112 207
imp 10585 83
all 10586
imp 10587 83
= 10541 4514
imp 10589 83
all 10590
imp 10591 83
imp 2952 10592
imp 10588 10593
= 240 206
imp 10595 83
all 10596
imp 10597 83
= 2960 6266
imp 10599 83
all 10600
imp 10601 83
imp 92 10602
imp 10598 10603
all 10604
= 4497 96
imp 10606 83
all 10607
imp 10608 83
= 10146 119
imp 10610 83
all 10611
imp 10612 83
imp 92 10613
imp 10609 10614
all 10615
all 10616
spec 128 20 231
spec 10617 96 10618
spec 10605 245 10619
spec 10594 8 10620
= 20 96
spec 9064 96 9065
= 0 111
refl 96
law 10625
subst 10624 96 20 231 10626
mp 10622 10623 10627
mp 266 10621 10628
mp 2947 10629 2985
mp 10540 10584 10630
mp 2893 10631 2990
mp 10488 10535 10632
mp 166 10633 231
mp 10201 10483 10634
mp 10193 10195 10635
intro 10636
mp 182 10186 10637
mp 158 10182 10638
intro 10639
s 4587
+ 10641 0
= 10642 4587
imp 10643 83
all 10644
imp 10645 83
spec 143 4573 231
+ 3344 245
+ 10648 0
= 10649 4587
imp 10650 83
all 10651
imp 10652 83
= 10642 10648
imp 10654 83
all 10655
imp 10656 83
s 9031
+ 10658 0
+ 5201 232
= 10659 10660
imp 10661 83
all 10662
imp 10663 83
+ 10660 0
= 10665 8
imp 10666 83
all 10667
imp 10668 83
= 10659 8
imp 10670 83
all 10671
imp 10672 83
imp 10669 10673
imp 10664 10674
+ 5201 444
s 10676
+ 10677 0
= 10678 20
imp 10679 83
all 10680
imp 10681 83
= 10678 8
imp 10683 83
all 10684
imp 10685 83
imp 92 10686
imp 10682 10687
all 10688
+ 345 130
s 4573
spec 109 10691 231
spec 10689 10690 10692
spec 10675 4573 10693
+ 10691 1
= 10695 10690
spec 10655 1 231
+ 10641 1
= 10698 0
= 0 10648
= 10648 0
+ 5792 395
+ 5791 394
= 10703 5436
+ 5797 409
= 10705 5443
+ 5800 417
= 10707 5446
imp 10706 10708
imp 678 10709
+ 5806 431
= 10711 8
+ 5809 435
= 10713 686
imp 10712 10714
imp 678 10715
all 10716
+ 5816 452
= 10718 8
+ 5819 456
= 10720 217
imp 10719 10721
imp 691 10722
all 10723
all 10724
spec 5838 394 5839
spec 10725 1 10726
spec 10717 5436 10727
spec 10710 0 10728
mp 678 10729 720
+ 5790 393
= 10731 5435
+ 5796 408
= 10733 5442
+ 5849 515
= 10735 5497
imp 10734 10736
imp 678 10737
+ 5805 430
= 10739 8
+ 5856 524
= 10741 686
imp 10740 10742
imp 678 10743
all 10744
+ 5815 451
= 10746 8
+ 5864 533
= 10748 217
imp 10747 10749
imp 691 10750
all 10751
all 10752
spec 5880 393 5881
spec 10753 1 10754
spec 10745 5435 10755
spec 10738 8 10756
mp 678 10757 720
+ 5641 392
= 10759 5434
+ 5648 407
= 10761 5441
+ 5891 563
= 10763 5539
imp 10762 10764
imp 559 10765
+ 5658 429
= 10767 8
+ 5898 572
= 10769 437
imp 10768 10770
imp 559 10771
all 10772
+ 5669 450
= 10774 8
+ 5906 582
= 10776 217
imp 10775 10777
imp 578 10778
all 10779
all 10780
spec 5922 392 5923
spec 10781 54 10782
spec 10773 5434 10783
spec 10766 20 10784
mp 559 10785 627
+ 5748 634
= 10787 5577
imp 3701 10788
imp 400 10789
+ 5753 643
= 10791 437
imp 3709 10792
imp 400 10793
all 10794
+ 5759 652
= 10796 217
imp 3717 10797
imp 442 10798
all 10799
all 10800
spec 5959 385 5960
spec 10801 54 10802
spec 10795 3535 10803
spec 10790 96 10804
mp 400 10805 508
mp 3699 10806 3769
mp 10760 10786 10807
mp 10732 10758 10808
mp 10704 10730 10809
= 10648 5992
imp 740 10811
imp 5991 10812
= 10660 11
imp 746 10814
imp 5996 10815
all 10816
spec 6007 130 6008
spec 10817 5792 10818
spec 10813 395 10819
mp 5989 10820 6188
mp 736 10821 1892
subst 10701 10702 5437 10810 10822
refl 10690
law 10824
subst 10700 10690 5437 10823 10825
+ 5437 1898
+ 5436 770
= 10828 5436
+ 5443 778
= 10830 5443
+ 5446 1904
= 10832 5446
imp 10831 10833
imp 678 10834
+ 5453 790
= 10836 8
+ 5456 1916
= 10838 686
imp 10837 10839
imp 678 10840
all 10841
+ 5464 803
= 10843 8
+ 5467 1929
= 10845 217
imp 10844 10846
imp 691 10847
all 10848
all 10849
spec 5486 770 5487
spec 10850 1 10851
spec 10842 5436 10852
spec 10835 0 10853
mp 678 10854 720
+ 5435 769
= 10856 5435
+ 5442 777
= 10858 5442
+ 5497 832
= 10860 5497
imp 10859 10861
imp 678 10862
+ 5452 789
= 10864 8
+ 5504 839
= 10866 686
imp 10865 10867
imp 678 10868
all 10869
+ 5463 802
= 10871 8
+ 5512 847
= 10873 217
imp 10872 10874
imp 691 10875
all 10876
all 10877
spec 5528 769 5529
spec 10878 1 10879
spec 10870 5435 10880
spec 10863 8 10881
mp 678 10882 720
+ 5539 863
= 10884 5539
imp 7024 10885
imp 400 10886
+ 5546 870
= 10888 437
imp 7030 10889
imp 400 10890
all 10891
+ 5554 878
= 10893 217
imp 7038 10894
imp 442 10895
all 10896
all 10897
spec 5570 768 5571
spec 10898 54 10899
spec 10892 5434 10900
spec 10887 20 10901
mp 400 10902 508
mp 7022 10903 7080
mp 10857 10883 10904
mp 10829 10855 10905
= 10691 5437
= 10641 5614
= 10698 5616
imp 2120 10909
imp 10908 10910
= 10658 8
+ 10658 1
= 10913 11
imp 2120 10914
imp 10912 10915
all 10916
= 10677 8
+ 10677 20
= 10919 11
imp 187 10920
imp 10918 10921
all 10922
all 10923
spec 194 10691 231
spec 10924 1 10925
spec 10917 5437 10926
spec 10911 1898 10927
= 10641 0
+ 54 4573
+ 54 4587
= 10931 0
= 4573 5644
= 4587 0
= 10931 1499
imp 10934 10935
imp 1498 10936
= 9031 0
+ 54 9031
= 10939 11
imp 10938 10940
imp 1503 10941
all 10942
spec 1514 4573 1515
spec 10943 1300 10944
spec 10937 5644 10945
mp 1496 10946 1573
+ 390 4752
+ 51 10948
+ 10949 3546
+ 10948 3545
= 10951 5643
+ 199 4758
+ 10953 3553
= 10954 5650
+ 51 10953
+ 10956 3560
= 10957 5653
imp 10955 10958
imp 678 10959
+ 391 4767
+ 10961 3569
= 10962 8
+ 51 10961
+ 10964 3572
= 10965 686
imp 10963 10966
imp 678 10967
all 10968
+ 376 4777
+ 10970 3581
= 10971 8
+ 51 10970
+ 10973 3584
= 10974 217
imp 10972 10975
imp 691 10976
all 10977
all 10978
+ 443 6037
+ 402 10980
+ 10981 96
= 10982 8
+ 51 10981
+ 10984 473
= 10985 217
imp 10983 10986
imp 691 10987
all 10988
all 10989
all 10990
spec 713 10948 714
spec 10991 3545 10992
spec 10979 1 10993
spec 10969 5643 10994
spec 10960 0 10995
mp 678 10996 720
+ 4752 3544
= 10998 5642
+ 4758 3552
= 11000 5649
+ 51 4758
+ 11002 3616
= 11003 5690
imp 11001 11004
imp 678 11005
+ 4767 3568
= 11007 8
+ 51 4767
+ 11009 3624
= 11010 686
imp 11008 11011
imp 678 11012
all 11013
+ 4777 3580
= 11015 8
+ 51 4777
+ 11017 3632
= 11018 217
imp 11016 11019
imp 691 11020
all 11021
all 11022
+ 10980 96
= 11024 8
+ 51 10980
+ 11026 473
= 11027 217
imp 11025 11028
imp 691 11029
all 11030
all 11031
all 11032
spec 713 4752 714
spec 11033 3544 11034
spec 11023 1 11035
spec 11014 5642 11036
spec 11006 8 11037
mp 678 11038 720
+ 4824 3659
= 11040 5721
imp 6098 11041
imp 400 11042
+ 4829 3667
= 11044 437
imp 6104 11045
imp 400 11046
all 11047
+ 4835 3675
= 11049 217
imp 6111 11050
imp 442 11051
all 11052
all 11053
+ 55 6037
+ 11055 473
= 11056 217
imp 6119 11057
imp 442 11058
all 11059
all 11060
all 11061
spec 489 1301 502
spec 11062 3543 11063
spec 11054 54 11064
spec 11048 5641 11065
spec 11043 20 11066
mp 400 11067 508
mp 6096 11068 6163
mp 10999 11039 11069
mp 10952 10997 11070
= 321 10949
+ 390 10953
= 345 11073
+ 11073 0
= 4587 11075
imp 1504 11076
imp 11074 11077
= 3344 8
= 9031 11
imp 4468 11080
imp 11079 11081
all 11082
+ 5201 20
= 11084 11
imp 187 11085
imp 5996 11086
all 11087
all 11088
spec 194 321 231
spec 11089 111 11090
spec 11083 10949 11091
spec 11078 3546 11092
= 345 0
+ 1685 1304
+ 1684 1303
= 11096 10948
+ 1690 1312
= 11098 10953
+ 1693 1316
= 11100 10956
imp 11099 11101
imp 678 11102
+ 1699 1325
= 11104 8
+ 1702 1329
= 11106 686
imp 11105 11107
imp 678 11108
all 11109
+ 1709 1339
= 11111 8
+ 1712 1343
= 11113 217
imp 11112 11114
imp 691 11115
all 11116
all 11117
spec 4321 1303 4322
spec 11118 1 11119
spec 11110 10948 11120
spec 11103 0 11121
mp 678 11122 720
+ 1728 1374
= 11124 11002
imp 4917 11125
imp 678 11126
+ 1735 1382
= 11128 686
imp 4924 11129
imp 678 11130
all 11131
+ 1743 1391
= 11133 217
imp 4932 11134
imp 691 11135
all 11136
all 11137
spec 4360 1302 4361
spec 11138 1 11139
spec 11132 4752 11140
spec 11127 8 11141
mp 678 11142 720
mp 4915 11143 5003
mp 11097 11123 11144
= 345 4464
imp 275 11146
imp 4463 11147
= 3344 11
imp 1504 11149
imp 1209 11150
all 11151
spec 4478 96 4479
spec 11152 1685 11153
spec 11148 1304 11154
mp 1826 11155 1888
mp 1495 11156 1638
subst 11094 11095 10949 11145 11157
mp 11072 11093 11158
mp 3774 11159 3866
subst 10934 10950 5644 11071 11160
mp 10933 10947 11161
subst 10932 5645 5437 5774 11162
spec 197 4573 231
subst 10929 10930 5437 11163 11164
mp 10907 10928 11165
mp 2116 11166 2830
subst 10699 10827 5437 10906 11167
subst 10699 5437 10690 10826 11168
mp 10696 10697 11169
intro 11170
mp 10657 10694 11171
= 3400 345
imp 11173 83
all 11174
imp 11175 83
+ 5201 0
= 11177 3344
imp 11178 83
all 11179
imp 11180 83
+ 3344 8
= 10665 11182
imp 11183 83
all 11184
imp 11185 83
imp 288 11186
imp 11181 11187
+ 5221 0
= 11189 5201
imp 11190 83
all 11191
imp 11192 83
+ 6002 0
= 11194 6211
imp 11195 83
all 11196
imp 11197 83
imp 92 11198
imp 11193 11199
all 11200
+ 444 464
+ 11202 0
= 11203 96
imp 11204 83
all 11205
imp 11206 83
+ 11202 20
+ 11208 0
= 11209 119
imp 11210 83
all 11211
imp 11212 83
imp 92 11213
imp 11207 11214
all 11215
all 11216
spec 128 345 231
spec 11217 321 11218
spec 11201 130 11219
spec 11188 111 11220
= 11177 3434
imp 11222 83
all 11223
imp 11224 83
imp 6291 11225
imp 244 11226
spec 10153 111 10167
spec 11227 96 11228
mp 116 11229 10171
mp 244 11230 231
mp 11176 11221 11231
mp 252 11232 231
mp 10653 11172 11233
mp 10646 10647 11234
intro 11235
mp 262 3472 11236
mp 258 231 11237
mp 259 10640 11238
intro 11239
mp 246 11240 7230
intro 11241
mp 244 11242 7233
mp 88 231 11243
intro 11244
+ 2917 20
s 11246
+ 11247 0
= 11248 11246
imp 11249 83
all 11250
imp 11251 83
+ 3374 8
spec 143 11253 231
+ 7244 9
+ 11255 0
= 11256 11246
imp 11257 83
all 11258
imp 11259 83
= 11248 11255
imp 11261 83
all 11262
imp 11263 83
+ 3405 96
s 11265
+ 11266 0
+ 7237 130
= 11267 11268
imp 11269 83
all 11270
imp 11271 83
+ 11268 0
= 11273 8
imp 11274 83
all 11275
imp 11276 83
= 11267 8
imp 11278 83
all 11279
imp 11280 83
imp 11277 11281
imp 11272 11282
+ 5201 96
+ 11284 111
s 11285
+ 11286 0
= 11287 20
imp 11288 83
all 11289
imp 11290 83
= 11287 8
imp 11292 83
all 11293
imp 11294 83
imp 92 11295
imp 11291 11296
all 11297
+ 119 20
+ 11299 147
s 11253
spec 109 11301 231
spec 11298 11300 11302
spec 11283 11253 11303
+ 11301 1
= 11305 11300
spec 11262 1 231
+ 11247 1
= 11308 0
= 0 11255
= 11255 0
+ 51 4753
+ 11312 9426
+ 4753 1299
= 11314 2147
+ 4759 1309
= 11316 2153
+ 51 4759
+ 11318 9429
= 11319 2156
imp 11317 11320
imp 559 11321
+ 4768 1322
= 11323 8
+ 51 4768
+ 11325 9435
= 11326 437
imp 11324 11327
imp 559 11328
all 11329
+ 4778 1336
= 11331 8
+ 51 4778
+ 11333 9442
= 11334 217
imp 11332 11335
imp 578 11336
all 11337
all 11338
+ 423 10980
+ 11340 96
= 11341 8
+ 51 11340
+ 11343 592
= 11344 217
imp 11342 11345
imp 578 11346
all 11347
all 11348
all 11349
spec 608 4753 621
spec 11350 1299 11351
spec 11339 54 11352
spec 11330 2147 11353
spec 11322 0 11354
mp 559 11355 627
+ 4752 1298
= 11357 2146
+ 4758 1308
= 11359 2152
+ 4797 1373
= 11361 2199
imp 11360 11362
imp 400 11363
+ 4767 1321
= 11365 8
+ 4804 1381
= 11367 437
imp 11366 11368
imp 400 11369
all 11370
+ 4777 1335
= 11372 8
+ 4812 1390
= 11374 217
imp 11373 11375
imp 442 11376
all 11377
all 11378
+ 55 10980
+ 11380 473
= 11381 217
imp 11025 11382
imp 442 11383
all 11384
all 11385
all 11386
spec 489 4752 502
spec 11387 1298 11388
spec 11379 54 11389
spec 11371 2146 11390
spec 11364 8 11391
mp 400 11392 508
+ 4824 1418
= 11394 2238
imp 8568 11395
imp 400 11396
+ 4829 1426
= 11398 437
imp 8574 11399
imp 400 11400
all 11401
+ 4835 1435
= 11403 217
imp 8581 11404
imp 442 11405
all 11406
all 11407
spec 11062 392 11063
spec 11408 54 11409
spec 11402 386 11410
spec 11397 20 11411
mp 400 11412 508
mp 8566 11413 8613
mp 11358 11393 11414
mp 11315 11356 11415
= 11299 11312
+ 390 4759
= 7244 11418
+ 11418 0
= 11255 11420
imp 9468 11421
imp 11419 11422
= 7237 8
= 11268 11
imp 3455 11425
imp 11424 11426
all 11427
= 7257 8
+ 7257 20
= 11430 11
imp 187 11431
imp 11429 11432
all 11433
all 11434
spec 194 11299 231
spec 11435 147 11436
spec 11428 11312 11437
spec 11423 9426 11438
= 7244 0
+ 8165 1685
+ 8171 1693
= 11442 11318
imp 7999 11443
imp 678 11444
+ 8178 1702
= 11446 686
imp 8007 11447
imp 678 11448
all 11449
+ 8186 1712
= 11451 217
imp 8016 11452
imp 691 11453
all 11454
all 11455
spec 9513 1684 9514
spec 11456 1 11457
spec 11450 4753 11458
spec 11445 0 11459
mp 678 11460 720
mp 7996 11461 8139
= 7244 8261
imp 1827 11463
imp 9522 11464
= 7237 11
imp 275 11466
imp 9526 11467
all 11468
spec 9536 20 9537
spec 11469 8165 11470
spec 11465 1685 11471
mp 9521 11472 9613
mp 1826 11473 1888
subst 11440 11441 11312 11462 11474
mp 11417 11439 11475
mp 9464 11476 9710
subst 11311 11313 2148 11416 11477
refl 11300
law 11479
subst 11310 11300 2148 11478 11480
= 11301 2148
= 11247 4725
= 11308 4727
imp 2120 11484
imp 11483 11485
= 11266 8
+ 11266 1
= 11488 11
imp 2120 11489
imp 11487 11490
all 11491
= 11286 8
+ 11286 20
= 11494 11
imp 187 11495
imp 11493 11496
all 11497
all 11498
spec 194 11301 231
spec 11499 1 11500
spec 11492 2148 11501
spec 11486 1898 11502
= 11247 0
+ 54 11253
+ 54 11246
= 11506 0
= 11253 4754
= 11246 0
= 11506 1499
imp 11509 11510
imp 1498 11511
= 11265 0
+ 54 11265
= 11514 11
imp 11513 11515
imp 1503 11516
all 11517
spec 1514 11253 1515
spec 11518 1300 11519
spec 11512 4754 11520
mp 1496 11521 1573
+ 55 10948
+ 11523 980
+ 10948 979
= 11525 4753
+ 10953 986
= 11527 4759
+ 55 10953
+ 11529 990
= 11530 4762
imp 11528 11531
imp 400 11532
+ 10961 996
= 11534 8
+ 55 10961
+ 11536 1000
= 11537 437
imp 11535 11538
imp 400 11539
all 11540
+ 10970 1007
= 11542 8
+ 55 10970
+ 11544 1011
= 11545 217
imp 11543 11546
imp 442 11547
all 11548
all 11549
+ 55 10981
+ 11551 473
= 11552 217
imp 10983 11553
imp 442 11554
all 11555
all 11556
all 11557
spec 489 10948 502
spec 11558 979 11559
spec 11550 54 11560
spec 11541 4753 11561
spec 11533 0 11562
mp 400 11563 508
+ 4752 769
= 11565 4752
+ 4758 777
= 11567 4758
+ 11002 1043
= 11569 4797
imp 11568 11570
imp 559 11571
+ 4767 789
= 11573 8
+ 11009 1051
= 11575 437
imp 11574 11576
imp 559 11577
all 11578
+ 4777 802
= 11580 8
+ 11017 1060
= 11582 217
imp 11581 11583
imp 578 11584
all 11585
all 11586
+ 11026 592
= 11588 217
imp 11025 11589
imp 578 11590
all 11591
all 11592
all 11593
spec 608 4752 621
spec 11594 769 11595
spec 11587 54 11596
spec 11579 4752 11597
spec 11572 8 11598
mp 559 11599 627
+ 4824 863
= 11601 4824
imp 8084 11602
imp 400 11603
+ 4829 870
= 11605 437
imp 8090 11606
imp 400 11607
all 11608
+ 4835 878
= 11610 217
imp 8097 11611
imp 442 11612
all 11613
all 11614
spec 11062 768 11063
spec 11615 54 11616
spec 11609 1301 11617
spec 11604 20 11618
mp 400 11619 508
mp 8082 11620 8137
mp 11566 11600 11621
mp 11526 11564 11622
= 3374 11523
+ 373 10953
= 2917 11625
+ 11625 0
= 11246 11627
imp 187 11628
imp 11626 11629
= 3405 8
= 11265 11
imp 1827 11632
imp 11631 11633
all 11634
= 11284 8
+ 11284 20
= 11637 11
imp 187 11638
imp 11636 11639
all 11640
all 11641
spec 194 3374 231
spec 11642 8 11643
spec 11635 11523 11644
spec 11630 980 11645
= 2917 0
+ 10949 771
+ 10948 770
= 11649 10948
+ 10953 778
= 11651 10953
+ 10956 782
= 11653 11529
imp 11652 11654
imp 559 11655
+ 10961 790
= 11657 8
+ 10964 794
= 11659 437
imp 11658 11660
imp 559 11661
all 11662
+ 10970 803
= 11664 8
+ 10973 807
= 11666 217
imp 11665 11667
imp 578 11668
all 11669
all 11670
+ 10984 592
= 11672 217
imp 10983 11673
imp 578 11674
all 11675
all 11676
all 11677
spec 608 10948 621
spec 11678 770 11679
spec 11671 54 11680
spec 11663 10948 11681
spec 11656 0 11682
mp 559 11683 627
+ 11002 832
= 11685 11002
imp 11568 11686
imp 678 11687
+ 11009 839
= 11689 686
imp 11574 11690
imp 678 11691
all 11692
+ 11017 847
= 11694 217
imp 11581 11695
imp 691 11696
all 11697
all 11698
spec 11033 769 11034
spec 11699 1 11700
spec 11693 4752 11701
spec 11688 8 11702
mp 678 11703 720
mp 11566 11704 11621
mp 11650 11684 11705
= 2917 11075
imp 88 11707
imp 11074 11708
= 3405 11
imp 187 11710
imp 11079 11711
all 11712
spec 11089 0 11090
spec 11713 10949 11714
spec 11709 771 11715
mp 11072 11716 11158
mp 954 11717 1678
subst 11647 11648 11523 11706 11718
mp 11624 11646 11719
mp 1197 11720 1294
subst 11509 11524 4754 11623 11721
mp 11508 11522 11722
subst 11507 4755 2148 4849 11723
spec 197 11253 231
subst 11504 11505 2148 11724 11725
mp 11482 11503 11726
mp 2116 11727 2830
subst 11309 8633 2148 8712 11728
subst 11309 2148 11300 11481 11729
mp 11306 11307 11730
intro 11731
mp 11264 11304 11732
+ 7244 0
= 11734 2917
imp 11735 83
all 11736
imp 11737 83
+ 7237 0
= 11739 3405
imp 11740 83
all 11741
imp 11742 83
+ 3405 8
= 11273 11744
imp 11745 83
all 11746
imp 11747 83
imp 166 11748
imp 11743 11749
+ 7257 0
= 11751 11284
imp 11752 83
all 11753
imp 11754 83
+ 11430 0
+ 11284 8
= 11756 11757
imp 11758 83
all 11759
imp 11760 83
imp 92 11761
imp 11755 11762
all 11763
+ 7277 0
= 11765 96
imp 11766 83
all 11767
imp 11768 83
+ 7277 20
+ 11770 0
= 11771 119
imp 11772 83
all 11773
imp 11774 83
imp 92 11775
imp 11769 11776
all 11777
all 11778
spec 128 11299 231
spec 11779 3374 11780
spec 11764 147 11781
spec 11750 8 11782
= 118 345
imp 11784 83
all 11785
imp 11786 83
= 10096 3344
imp 11788 83
all 11789
imp 11790 83
= 11739 11182
imp 11792 83
all 11793
imp 11794 83
imp 9054 11795
imp 11791 11796
= 10108 5201
imp 11798 83
all 11799
imp 11800 83
= 10113 6211
imp 11802 83
all 11803
imp 11804 83
imp 92 11805
imp 11801 11806
all 11807
spec 10135 321 10136
spec 11808 20 11809
spec 11797 0 11810
spec 10145 96 10168
mp 116 11812 10171
mp 8455 11813 8459
mp 11787 11811 11814
mp 105 11815 9068
mp 11738 11783 11816
mp 178 11817 231
mp 11260 11733 11818
mp 11252 11254 11819
intro 11820
mp 9347 9349 11821
mp 92 9346 11822
+ 7244 8
s 11824
+ 11825 0
= 11826 11824
imp 11827 83
all 11828
imp 11829 83
+ 11299 0
spec 143 11831 231
+ 2917 130
+ 11833 0
= 11834 11824
imp 11835 83
all 11836
imp 11837 83
= 11826 11833
imp 11839 83
all 11840
imp 11841 83
+ 7237 20
s 11843
+ 11844 0
+ 3405 245
= 11845 11846
imp 11847 83
all 11848
imp 11849 83
+ 11846 0
= 11851 8
imp 11852 83
all 11853
imp 11854 83
= 11845 8
imp 11856 83
all 11857
imp 11858 83
imp 11855 11859
imp 11850 11860
+ 7257 96
s 11862
+ 11863 0
= 11864 20
imp 11865 83
all 11866
imp 11867 83
= 11864 8
imp 11869 83
all 11870
imp 11871 83
imp 92 11872
imp 11868 11873
all 11874
+ 3374 9
s 11831
spec 109 11877 231
spec 11875 11876 11878
spec 11861 11831 11879
+ 11877 1
= 11881 11876
spec 11840 1 231
+ 11825 1
= 11884 0
= 0 11833
= 11833 0
+ 11523 10252
+ 10948 10251
= 11889 2147
+ 10953 10256
= 11891 2153
+ 11529 10259
= 11893 2156
imp 11892 11894
imp 400 11895
+ 10961 10264
= 11897 8
+ 11536 10267
= 11899 437
imp 11898 11900
imp 400 11901
all 11902
+ 10970 10273
= 11904 8
+ 11544 10276
= 11906 217
imp 11905 11907
imp 442 11908
all 11909
all 11910
spec 11558 10251 11559
spec 11911 54 11912
spec 11903 2147 11913
spec 11896 0 11914
mp 400 11915 508
+ 11002 10288
= 11917 2199
imp 11360 11918
imp 559 11919
+ 11009 10293
= 11921 437
imp 11366 11922
imp 559 11923
all 11924
+ 11017 10299
= 11926 217
imp 11373 11927
imp 578 11928
all 11929
all 11930
spec 11594 1298 11595
spec 11931 54 11932
spec 11925 2146 11933
spec 11920 8 11934
mp 559 11935 627
mp 11358 11936 11414
mp 11890 11916 11937
= 11833 11627
imp 3455 11939
imp 11626 11940
= 11846 11
imp 740 11942
imp 11631 11943
all 11944
spec 11642 9 11643
spec 11945 11523 11946
spec 11941 10252 11947
mp 11624 11948 11719
mp 10313 11949 10391
subst 11887 11888 2148 11938 11950
refl 11876
law 11952
subst 11886 11876 2148 11951 11953
= 11877 2148
= 11825 4725
= 11884 4727
imp 2120 11957
imp 11956 11958
= 11844 8
+ 11844 1
= 11961 11
imp 2120 11962
imp 11960 11963
all 11964
= 11863 8
+ 11863 20
= 11967 11
imp 187 11968
imp 11966 11969
all 11970
all 11971
spec 194 11877 231
spec 11972 1 11973
spec 11965 2148 11974
spec 11959 1898 11975
= 11825 0
+ 54 11831
+ 54 11824
= 11979 0
= 11831 4754
= 11824 0
= 11979 1499
imp 11982 11983
imp 1498 11984
= 11843 0
+ 54 11843
= 11987 11
imp 11986 11988
imp 1503 11989
all 11990
spec 1514 11831 1515
spec 11991 1300 11992
spec 11985 4754 11993
mp 1496 11994 1573
+ 11312 771
+ 4753 770
= 11997 4753
+ 4759 778
= 11999 4759
+ 11318 782
= 12001 4762
imp 12000 12002
imp 559 12003
+ 4768 790
= 12005 8
+ 11325 794
= 12007 437
imp 12006 12008
imp 559 12009
all 12010
+ 4778 803
= 12012 8
+ 11333 807
= 12014 217
imp 12013 12015
imp 578 12016
all 12017
all 12018
spec 11350 770 11351
spec 12019 54 12020
spec 12011 4753 12021
spec 12004 0 12022
mp 559 12023 627
+ 4797 832
= 12025 4797
imp 11568 12026
imp 400 12027
+ 4804 839
= 12029 437
imp 11574 12030
imp 400 12031
all 12032
+ 4812 847
= 12034 217
imp 11581 12035
imp 442 12036
all 12037
all 12038
spec 11387 769 11388
spec 12039 54 12040
spec 12033 4752 12041
spec 12028 8 12042
mp 400 12043 508
mp 11566 12044 11621
mp 11998 12024 12045
= 11824 11420
imp 88 12047
imp 11419 12048
= 11843 11
imp 187 12050
imp 11424 12051
all 12052
spec 11435 0 11436
spec 12053 11312 12054
spec 12049 771 12055
mp 11417 12056 11475
mp 954 12057 1678
subst 11982 11996 4754 12046 12058
mp 11981 11995 12059
subst 11980 4755 2148 4849 12060
spec 197 11831 231
subst 11977 11978 2148 12061 12062
mp 11955 11976 12063
mp 2116 12064 2830
subst 11885 8633 2148 8712 12065
subst 11885 2148 11876 11954 12066
mp 11882 11883 12067
intro 12068
mp 11842 11880 12069
+ 2917 0
= 12071 7244
imp 12072 83
all 12073
imp 12074 83
= 3406 7237
imp 12076 83
all 12077
imp 12078 83
+ 7237 8
= 11851 12080
imp 12081 83
all 12082
imp 12083 83
imp 3368 12084
imp 12079 12085
+ 11284 0
= 12087 7257
imp 12088 83
all 12089
imp 12090 83
+ 11637 0
+ 7257 8
= 12092 12093
imp 12094 83
all 12095
imp 12096 83
imp 92 12097
imp 12091 12098
all 12099
+ 5221 111
+ 12101 0
= 12102 96
imp 12103 83
all 12104
imp 12105 83
+ 12101 20
+ 12107 0
= 12108 119
imp 12109 83
all 12110
imp 12111 83
imp 92 12112
imp 12106 12113
all 12114
all 12115
spec 128 3374 231
spec 12116 11299 12117
spec 12100 9 12118
spec 12086 0 12119
= 3386 117
imp 12121 83
all 12122
imp 12123 83
= 3400 6300
imp 12125 83
all 12126
imp 12127 83
= 3406 10546
imp 12129 83
all 12130
imp 12131 83
imp 92 12132
imp 12128 12133
= 11177 6318
imp 12135 83
all 12136
imp 12137 83
+ 11084 0
= 12139 7803
imp 12140 83
all 12141
imp 12142 83
imp 92 12143
imp 12138 12144
all 12145
= 11189 96
imp 12147 83
all 12148
imp 12149 83
= 11194 119
imp 12151 83
all 12152
imp 12153 83
imp 92 12154
imp 12150 12155
all 12156
all 12157
spec 128 321 231
spec 12158 119 12159
spec 12146 0 12160
spec 12134 20 12161
= 3400 4514
imp 12163 83
all 12164
imp 12165 83
imp 270 12166
imp 10588 12167
spec 10605 96 10619
spec 12168 8 12169
mp 266 12170 10628
mp 8831 12171 8845
mp 12124 12162 12172
mp 5170 12173 5174
mp 12075 12120 12174
mp 166 12175 231
mp 11838 12070 12176
mp 11830 11832 12177
intro 12178
mp 182 10186 12179
mp 158 11823 12180
intro 12181
+ 9350 207
+ 12183 0
= 12184 5183
imp 12185 83
all 12186
imp 12187 83
= 5185 12183
imp 12189 83
all 12190
imp 12191 83
+ 9374 206
= 5204 12193
imp 12194 83
all 12195
imp 12196 83
+ 12193 0
= 12198 8
imp 12199 83
all 12200
imp 12201 83
imp 12202 5218
imp 12197 12203
+ 9359 111
spec 5235 12205 5238
spec 12204 2603 12206
+ 5237 1
= 12208 12205
spec 12190 1 231
+ 5184 1
= 12211 0
= 0 12183
= 12183 0
+ 9864 3546
+ 9757 3545
= 12216 5436
+ 9762 3553
= 12218 5443
+ 9870 3560
= 12220 5446
imp 12219 12221
imp 678 12222
+ 9770 3569
= 12224 8
+ 9877 3572
= 12226 686
imp 12225 12227
imp 678 12228
all 12229
+ 9779 3581
= 12231 8
+ 9885 3584
= 12233 217
imp 12232 12234
imp 691 12235
all 12236
all 12237
+ 9892 473
= 12239 217
imp 9791 12240
imp 691 12241
all 12242
all 12243
all 12244
spec 713 9757 714
spec 12245 3545 12246
spec 12238 1 12247
spec 12230 5436 12248
spec 12223 0 12249
mp 678 12250 720
+ 2146 3544
= 12252 5435
+ 2152 3552
= 12254 5442
+ 9806 3616
= 12256 5497
imp 12255 12257
imp 678 12258
+ 2161 3568
= 12260 8
+ 9811 3624
= 12262 686
imp 12261 12263
imp 678 12264
all 12265
+ 2171 3580
= 12267 8
+ 9817 3632
= 12269 217
imp 12268 12270
imp 691 12271
all 12272
all 12273
spec 9927 3544 9928
spec 12274 1 12275
spec 12266 5435 12276
spec 12259 8 12277
mp 678 12278 720
+ 2238 3659
= 12280 5539
imp 7496 12281
imp 400 12282
+ 2245 3667
= 12284 437
imp 7502 12285
imp 400 12286
all 12287
+ 2253 3675
= 12289 217
imp 7509 12290
imp 442 12291
all 12292
all 12293
spec 4714 3543 4715
spec 12294 54 12295
spec 12288 5434 12296
spec 12283 20 12297
mp 400 12298 508
mp 7494 12299 7541
mp 12253 12279 12300
mp 12217 12251 12301
= 12183 9939
imp 1504 12303
imp 9938 12304
= 12193 11
imp 4468 12306
imp 9943 12307
all 12308
spec 9954 111 9955
spec 12309 9864 12310
spec 12305 3546 12311
mp 9936 12312 10023
mp 3774 12313 3866
subst 12214 12215 5437 12302 12314
refl 12205
law 12316
subst 12213 12205 5437 12315 12317
= 12211 5616
imp 2120 12319
imp 5615 12320
+ 5203 1
= 12322 11
imp 2120 12323
imp 5620 12324
all 12325
spec 5632 1 5633
spec 12326 5437 12327
spec 12321 1898 12328
mp 5613 12329 6195
mp 2116 12330 2830
subst 12212 10827 5437 10906 12331
subst 12212 5437 12205 12318 12332
mp 12209 12210 12333
intro 12334
mp 12192 12207 12335
= 10536 3344
imp 12337 83
all 12338
imp 12339 83
= 10541 5201
imp 12341 83
all 12342
imp 12343 83
= 12198 6211
imp 12345 83
all 12346
imp 12347 83
imp 6291 12348
imp 12344 12349
= 10553 5221
imp 12351 83
all 12352
imp 12353 83
= 10558 6224
imp 12355 83
all 12356
imp 12357 83
imp 92 12358
imp 12354 12359
all 12360
spec 10580 345 10581
spec 12361 111 12362
spec 12350 20 12363
spec 10594 111 10620
mp 266 12365 10628
mp 237 12366 231
mp 12340 12364 12367
mp 258 12368 231
mp 12188 12336 12369
mp 5189 5190 12370
intro 12371
mp 6287 6299 12372
mp 252 231 12373
mp 253 12182 12374
intro 12375
mp 238 12376 9298
mp 88 231 12377
intro 12378
mp 261 11245 12379
intro 12380
dne 12381
intro 12382
mp 260 12383 9313
intro 12384
mp 254 12385 9321
intro 12386
mp 247 12387 9331
intro 12388
mp 239 12389 9339
intro 12390
mp 229 9342 12391
intro 12392
intro 12393
intro 12394
gen 12395
gen 12396
gen 12397
gen 12398
gen 12399
intro 12400
* 444 8
+ 12402 207
* 206 8
+ 12404 111
+ 12403 12405
= 12406 0
* 208 0
+ 12408 210
* 9119 8
+ 12410 9087
= 12411 0
+ 70 210
* 96 8
+ 12414 9087
+ 12414 0
= 12415 12416
refl 12413
law 12418
subst 12417 210 8 231 12419
+ 64 9087
= 12411 12421
refl 12409
law 12423
subst 12422 208 20 231 12424
subst 12412 12413 217 12420 12425
* 0 207
* 0 206
+ 12428 345
+ 12427 12429
= 0 12411
+ 12427 12428
+ 12432 345
* 8 206
* 8 444
+ 12434 12435
+ 12436 0
+ 12435 0
+ 12434 12438
= 12437 12439
* 20 444
+ 12441 8
+ 12442 0
+ 12441 11
= 12443 12444
all 12445
spec 26 12427 231
spec 12446 12428 12447
spec 12440 345 12448
+ 12432 210
+ 12436 9087
= 12451 12437
+ 0 207
= 240 12453
spec 18 111 231
spec 12454 96 12455
refl 12450
law 12457
subst 12452 210 345 12456 12458
+ 0 9087
= 12411 12460
= 12410 0
* 5201 0
* 5221 8
= 12464 0
+ 214 212
+ 12404 12402
= 12467 0
+ 12427 212
+ 12434 12402
+ 12434 0
= 12470 12471
* 444 0
* 0 444
= 12473 12474
spec 66 206 231
spec 12475 0 12476
refl 12469
law 12478
subst 12472 212 12428 12477 12479
+ 0 12402
= 12467 12481
= 212 12428
spec 66 207 231
spec 12483 0 12484
refl 12466
law 12486
subst 12482 214 12427 12485 12487
subst 12468 12469 12432 12480 12488
* 5221 0
+ 212 12473
= 12490 12491
* 6681 0
+ 12473 59
= 12493 12494
all 12495
spec 80 207 231
spec 12496 206 12497
spec 12492 0 12498
subst 12465 12466 12432 12489 12499
= 12410 64
+ 0 444
= 4508 12502
spec 18 206 231
spec 12503 207 12504
refl 12408
law 12506
subst 12501 208 5201 12505 12507
subst 12462 12463 12432 12500 12508
subst 12461 12408 12432 12509 12424
subst 12412 12450 12433 12459 12510
subst 12412 12433 12430 12449 12511
subst 12431 12409 12430 12512 12424
+ 12428 111
+ 12427 96
+ 12514 12515
+ 12435 207
+ 12434 111
+ 12517 12518
= 12519 0
+ 12427 345
+ 12428 12521
+ 12435 12471
= 12523 12439
* 20 464
+ 12525 11
+ 12525 0
+ 8 12527
= 12526 12528
all 12529
spec 37 12428 231
spec 12530 12427 12531
spec 12524 345 12532
+ 111 12515
+ 12428 12534
+ 207 12518
+ 12435 12536
= 12537 12438
= 12536 0
+ 12427 210
+ 12434 9087
= 12541 12471
refl 12540
law 12543
subst 12542 210 345 12456 12544
+ 207 12471
+ 12434 240
= 12546 12547
+ 206 11
+ 8 4497
= 12549 12550
all 12551
spec 37 111 231
spec 12552 12427 12553
spec 12548 96 12554
subst 12539 12540 12521 12545 12555
refl 12535
law 12557
subst 12538 12534 12521 12556 12558
+ 12517 0
+ 12435 240
= 12560 12561
+ 12525 8
+ 12563 0
= 12564 12526
all 12565
spec 26 12428 231
spec 12566 111 12567
spec 12562 12515 12568
subst 12520 12535 12522 12559 12569
subst 12520 12522 12430 12533 12570
+ 12514 215
+ 12517 12405
= 12573 12560
+ 0 111
= 12405 12575
refl 215
law 12577
subst 12576 214 12427 12485 12578
refl 12572
law 12580
subst 12574 215 12515 12579 12581
+ 0 12405
= 12406 12583
= 12403 12453
refl 213
law 12586
subst 12585 212 12428 12477 12587
refl 216
law 12589
subst 12584 213 12514 12588 12590
subst 12407 12572 12516 12582 12591
subst 12407 12516 12430 12571 12592
subst 12407 12430 12409 12513 12593
subst 12407 12409 217 12426 12594
intro 12595
intro 12596
gen 12597
gen 12598
gen 12599
gen 12600
gen 12601
gen 12602
gen 12603
mp 227 12401 12604
intro 12605
+ 391 8
= 0 12607
= 12607 0
spec 6 0 231
= 12607 16
refl 200
law 12612
subst 12611 199 1 1266 12613
subst 12609 5 0 12610 12614
subst 12608 200 0 12615 12613
subst 187 0 200 12616 231
intro 12617
gen 12618
gen 12619
gen 12620
mp 205 12606 12621
intro 12622
+ 0 54
spec 18 0 231
spec 17 54 12625
+ 8 54
= 0 12627
= 12627 0
s 2
s 1227
= 12631 147
refl 12630
law 12633
subst 12632 2 0 1650 12634
addS 0 1
law 12636
subst 12629 12630 147 12635 12637
refl 12624
law 12639
subst 12628 12624 147 12638 12640
subst 9468 12624 196 12626 12641
gen 12642
mp 198 12623 12643
intro 12644
= 210 0
= 321 28
refl 297
law 12648
subst 12647 20 0 231 12649
+ 0 96
= 210 12651
refl 188
law 12653
subst 12652 96 8 231 12654
subst 12646 297 11 12650 12655
intro 12656
intro 12657
gen 12658
gen 12659
gen 12660
gen 12661
mp 195 12645 12662
intro 12663
imp 158 83
spec 180 0 231
spec 179 8 12666
mp 12665 12667 231
mp 166 231 12668
intro 12669
dne 12670
intro 12671
gen 12672
gen 12673
mp 185 12664 12674
intro 12675
imp 3446 83
spec 169 0 231
spec 168 8 12678
imp 105 83
imp 12680 5170
spec 160 8 231
spec 12681 0 12682
mp 154 12683 231
mp 158 12679 12684
subst 3446 0 8 231 3460
mp 88 2975 12686
mp 92 231 12687
intro 12688
mp 12677 12685 12689
intro 12690
gen 12691
gen 12692
mp 181 12676 12693
intro 12694
= 131 20
imp 12696 83
all 12697
imp 12698 83
spec 143 8 231
= 248 20
imp 12701 83
all 12702
imp 12703 83
imp 92 3368
imp 12704 12705
imp 92 288
imp 2947 12707
all 12708
spec 109 9 231
spec 12709 0 12710
spec 12706 8 12711
imp 187 83
imp 12713 3368
imp 105 12714
spec 169 8 231
spec 12715 0 12716
mp 92 12717 231
mp 162 12718 231
mp 166 12712 12719
mp 158 12720 231
mp 12699 12700 12721
intro 12722
dne 12723
intro 12724
intro 12725
gen 12726
gen 12727
mp 174 12695 12728
intro 12729
spec 152 0 231
mp 146 12731 231
spec 3000 0 231
+ 232 8
= 12734 0
= 0 96
= 0 117
refl 119
law 12738
subst 12737 119 20 231 12739
refl 20
law 12741
subst 12736 20 119 12740 12742
= 12734 112
subst 253 8 147 231 2983
+ 54 12651
+ 96 147
+ 111 9
= 0 12748
= 12748 0
+ 96 196
+ 111 9618
= 12752 0
+ 54 97
+ 54 3434
= 12755 196
= 112 12575
spec 18 96 231
spec 12757 0 12758
refl 12754
law 12760
subst 12756 97 12651 12759 12761
+ 111 196
+ 54 112
= 12763 12764
+ 207 11
+ 8 240
= 12766 12767
all 12768
spec 37 96 231
spec 12769 54 12770
spec 12765 0 12771
subst 12753 12754 12746 12762 12772
= 12748 112
refl 12747
law 12775
subst 12774 147 196 12642 12776
subst 12750 12751 12746 12773 12777
subst 12749 12747 12746 12778 12776
+ 697 0
+ 1296 8
= 12781 0
+ 1296 0
= 12783 12764
+ 9618 0
+ 54 11
= 12785 12786
all 12787
spec 26 54 231
spec 12788 96 12789
spec 12784 0 12790
subst 12782 12754 12746 12762 12791
= 12734 16
+ 96 54
spec 12757 54 12758
+ 111 54
= 0 12796
= 12796 0
s 1591
s 3817
= 12800 147
refl 12799
law 12802
subst 12801 1591 96 1593 12803
addS 96 1
law 12805
subst 12798 12799 245 12804 12806
refl 12794
law 12808
subst 12797 12794 245 12807 12809
subst 746 12794 697 12795 12810
refl 248
law 12812
subst 12793 245 697 12811 12813
subst 12735 12780 12746 12792 12814
subst 12735 12746 12747 12779 12815
subst 12744 147 8 12745 12816
subst 12735 119 20 12743 12817
mp 12701 12733 12818
intro 12819
mp 3002 231 12820
intro 12821
gen 12822
mp 150 12732 12823
intro 12824
dne 12825
mp 12704 231 12826
intro 12827
= 96 97
subst 3446 0 1 231 3460
= 0 1591
refl 1852
law 12832
subst 12831 1852 20 1854 12833
subst 12829 1 0 12830 12834
subst 1827 28 8 231 12835
mp 40 231 12836
intro 12837
dne 12838
mp 12704 231 12839
intro 12840
mp 146 12828 12841
intro 12842
dne 12843
mp 12704 231 12844
intro 12845
gen 12846
mp 91 231 12847
intro 12848
dne 12849
intro 12850
intro 12851
gen 12852
gen 12853
mp 170 12730 12854
intro 12855
= 11 130
imp 12857 83
all 12858
imp 12859 83
imp 182 12860
all 12861
imp 160 12862
all 12863
imp 86 83
= 11 1
imp 12866 83
all 12867
imp 12868 83
imp 12865 12869
all 12870
ind 160
spec 86 0 231
mp 86 231 12873
intro 12874
dne 12875
intro 12876
gen 12877
mp 12871 12872 12878
= 28 245
imp 12880 83
all 12881
imp 12882 83
= 11 232
imp 12884 83
all 12885
imp 12886 83
spec 137 0 231
spec 136 20 12888
imp 9054 83
imp 12890 293
spec 12891 0 231
= 233 9
imp 12893 83
all 12894
imp 12895 83
imp 9054 12896
spec 137 20 231
spec 12897 0 12898
mp 105 12899 231
subst 288 147 8 12745 12900
mp 12704 231 12901
intro 12902
mp 12680 12892 12903
mp 5170 12889 12904
subst 12887 147 8 12745 12905
mp 12883 231 12906
intro 12907
gen 12908
mp 150 12732 12909
intro 12910
dne 12911
mp 12860 231 12912
intro 12913
spec 86 9 231
subst 2893 1 0 12830 12915
mp 12860 231 12916
intro 12917
mp 146 12914 12918
intro 12919
dne 12920
intro 12921
gen 12922
intro 12923
gen 12924
mp 12864 12879 12925
mp 161 12856 12926
intro 12927
= 147 1
imp 12929 83
= 9 147
imp 12931 83
all 12932
imp 12933 83
imp 12930 12934
imp 152 12935
all 12936
imp 2819 83
= 1 147
imp 12939 83
all 12940
imp 12941 83
imp 12938 12942
ind 152
mp 2819 231 2825
intro 12945
dne 12946
intro 12947
mp 12943 12944 12948
= 147 147
spec 12932 0 231
refl 147
law 12952
mp 12950 12951 12953
intro 12954
intro 12955
intro 12956
gen 12957
mp 12937 12949 12958
mp 153 12928 12959
intro 12960
nz 0
law 12962
+ 8 147
= 12964 1227
+ 0 9
= 12966 2
= 9 1
imp 12967 12968
+ 0 130
= 12970 16
= 130 8
imp 12971 12972
all 12973
spec 49 147 231
spec 12974 1 12975
spec 12969 8 12976
+ 20 9
= 12978 0
+ 130 8
= 12980 0
= 0 1852
refl 1227
law 12983
subst 12982 1227 8 1229 12984
subst 12981 8 1227 12985 231
+ 54 16
= 0 12980
+ 1509 8
= 12989 0
+ 54 21
= 12991 196
= 28 45
spec 18 8 231
spec 12993 0 12994
refl 12786
law 12996
subst 12992 11 16 12995 12997
+ 1509 0
+ 54 28
= 12999 13000
spec 12788 8 12789
spec 13001 0 13002
subst 12990 12786 12987 12998 13003
= 12980 16
spec 12993 54 12994
+ 20 54
= 0 13007
= 13007 0
s 1852
= 13010 147
refl 12631
law 13012
subst 13011 1227 8 1229 13013
addS 8 1
law 13015
subst 13009 12631 9 13014 13016
refl 12627
law 13018
subst 13008 12627 9 13017 13019
subst 3455 12627 9618 13006 13020
refl 10
law 13022
subst 13005 9 9618 13021 13023
subst 12981 12785 12987 13004 13024
subst 12988 10 12987 13025 13023
+ 8 196
+ 20 9618
= 13028 0
+ 20 196
= 13030 13000
+ 96 11
+ 8 97
= 13032 13033
all 13034
spec 37 8 231
spec 13035 54 13036
spec 13031 0 13037
subst 13029 12786 12987 12998 13038
= 12978 28
refl 12964
law 13041
subst 13040 147 196 12642 13042
subst 12979 13027 12987 13039 13043
subst 12979 12987 10 13026 13044
subst 12979 10 1227 12986 13045
mp 12965 12977 13046
mp 12929 12963 13047
mp 83 231 13048
intro 13049
gen 13050
mp 141 231 13051
intro 13052
dne 13053
intro 13054
gen 13055
mp 144 12961 13056
intro 13057
= 248 130
imp 13059 83
all 13060
imp 13061 83
spec 13060 0 231
+ 245 8
= 13064 147
= 0 119
refl 28
law 13067
subst 13066 28 8 231 13068
subst 253 8 28 13069 2983
= 13064 0
+ 54 45
s 28
s 119
= 0 13074
= 13074 0
+ 45 54
+ 7901 54
= 13078 0
+ 0 1509
= 13027 12786
spec 37 0 231
spec 36 54 13082
spec 13081 20 13083
+ 0 13007
+ 8 12794
= 13086 11
= 97 12651
spec 18 20 231
spec 13088 54 13089
refl 13085
law 13091
subst 13087 13007 1509 13090 13092
= 7902 13033
spec 26 0 231
spec 25 20 13095
spec 13094 54 13096
subst 13079 13085 13080 13093 13097
subst 13079 13080 13072 13084 13098
s 45
= 0 13078
+ 45 1
s 13102
+ 7901 1
s 13104
= 13105 147
add0 45
law 13107
refl 13103
law 13109
subst 13106 13102 45 13108 13110
addS 45 1
law 13112
subst 13079 13103 13100 13111 13113
refl 13077
law 13115
subst 13101 13077 13100 13114 13116
= 13074 147
spec 13088 0 13089
refl 13073
law 13120
subst 13118 28 45 13119 13121
subst 13076 13100 13077 13117 13122
subst 13076 13077 13072 13099 13123
subst 13075 13073 13072 13124 13121
+ 697 8
= 13126 0
+ 54 119
= 13128 196
refl 13000
law 13130
subst 13129 28 45 13119 13131
= 12780 12754
spec 12788 20 12789
spec 13133 0 13134
subst 13127 13000 13072 13132 13135
= 13064 16
= 0 12794
= 12794 0
= 12799 147
refl 13010
law 13141
subst 13140 1852 20 1854 13142
addS 20 1
law 13144
subst 13139 13010 130 13143 13145
refl 13007
law 13147
subst 13138 13007 130 13146 13148
subst 740 13007 1509 13090 13149
refl 131
law 13151
subst 13137 130 1509 13150 13152
subst 13071 12999 13072 13136 13153
subst 13071 13072 13073 13125 13154
subst 13065 28 8 13070 13155
mp 132 13063 13156
intro 13157
mp 13062 231 13158
intro 13159
gen 13160
mp 91 231 13161
intro 13162
dne 13163
intro 13164
gen 13165
gen 13166
mp 138 13058 13167
intro 13168
= 10096 117
imp 13170 83
all 13171
imp 13172 83
= 10108 6300
imp 13174 83
all 13175
imp 13176 83
+ 6300 11
= 13178 117
spec 13175 11 231
+ 6318 21
= 13181 12651
= 0 207
= 0 6176
refl 4514
law 13185
subst 13184 4514 111 231 13186
refl 111
law 13188
subst 13183 111 4514 13187 13189
= 13181 10146
= 0 3434
refl 97
law 13193
subst 13192 97 20 231 13194
subst 12736 20 97 13195 12742
= 13181 0
+ 8 3473
+ 0 13198
+ 4514 97
+ 6176 3434
= 0 13201
= 13201 0
+ 8 207
+ 13204 12651
+ 20 206
+ 8 111
+ 13206 13207
= 13208 0
+ 0 3473
+ 8 13210
spec 13035 0 13036
spec 35 3473 13212
+ 207 12651
+ 8 13214
+ 206 13207
+ 20 13216
= 13217 28
= 13216 0
+ 0 6300
+ 8 6318
= 13221 11
+ 0 206
= 4497 13223
spec 18 207 231
spec 13224 96 13225
refl 13220
law 13227
subst 13222 6300 3473 13226 13228
+ 444 11
+ 8 4508
= 13230 13231
all 13232
spec 37 207 231
spec 13233 0 13234
spec 12551 96 13235
subst 13219 13220 13210 13229 13236
refl 13215
law 13238
subst 13218 13214 13210 13237 13239
+ 13206 0
+ 20 4497
= 13241 13242
+ 119 0
= 13244 13032
all 13245
spec 26 8 231
spec 13246 207 13247
spec 13243 12651 13248
subst 13209 13215 13211 13240 13249
subst 13209 13211 13199 13213 13250
+ 13204 97
+ 13206 3434
= 13253 13241
refl 13252
law 13255
subst 13254 97 12651 12759 13256
+ 0 3434
= 13201 13258
spec 13224 8 13225
refl 13200
law 13261
subst 13259 4514 13204 13260 13262
subst 13203 13252 13205 13257 13263
subst 13203 13205 13199 13251 13264
subst 13202 13200 13199 13265 13262
+ 3473 16
+ 3492 297
= 13268 0
+ 0 13204
+ 96 13270
+ 8 13206
+ 111 13272
= 13273 0
+ 96 13204
+ 0 13275
+ 111 13206
+ 8 13277
= 13278 11
+ 111 28
+ 20 112
= 13280 13281
spec 12769 8 12770
spec 13282 207 13283
refl 13276
law 13285
subst 13279 13275 13198 13284 13286
+ 111 11
+ 8 112
= 13288 13289
spec 12769 0 12770
spec 13290 13204 13291
subst 13274 13276 13199 13287 13292
+ 207 16
+ 96 13294
+ 206 297
+ 111 13296
= 13297 112
= 13296 0
+ 0 4514
+ 8 6176
= 13301 11
refl 13300
law 13303
subst 13302 4514 13204 13260 13304
spec 12551 8 13235
subst 13299 13300 13270 13305 13306
refl 13295
law 13308
subst 13298 13294 13270 13307 13309
+ 111 4497
= 8796 13311
+ 4514 0
= 13313 12766
all 13314
spec 26 96 231
spec 13315 207 13316
spec 13312 16 13317
subst 13269 13295 13271 13310 13318
subst 13269 13271 13199 13293 13319
+ 3473 11
+ 3492 21
= 13322 8796
refl 13321
law 13324
subst 13323 11 16 12995 13325
+ 0 21
= 13181 13327
refl 13178
law 13329
subst 13328 6300 3473 13226 13330
subst 13197 13321 13267 13326 13331
subst 13197 13267 13199 13320 13332
subst 13197 13199 13200 13266 13333
subst 13191 97 20 13196 13334
subst 13182 4514 111 13190 13335
mp 13179 13180 13336
intro 13337
mp 13177 231 13338
intro 13339
gen 13340
mp 100 231 13341
intro 13342
dne 13343
mp 13173 231 13344
intro 13345
gen 13346
mp 115 231 13347
intro 13348
dne 13349
intro 13350
intro 13351
gen 13352
gen 13353
gen 13354
gen 13355
mp 129 13169 13356
intro 13357
= 13288 20
spec 256 11 231
+ 207 21
= 13361 0
= 13361 16
= 0 2959
refl 3434
law 13365
subst 13364 3434 96 231 13366
subst 10624 96 3434 13367 10626
+ 0 13207
+ 3434 0
+ 2959 8
= 0 13371
= 13371 0
+ 13207 0
+ 20 207
+ 13375 8
= 13376 0
+ 8 12575
spec 35 111 13212
+ 20 4514
= 13380 28
spec 12454 0 12455
refl 13289
law 13383
subst 13381 112 12575 13382 13384
+ 13375 0
+ 20 240
= 13386 13387
spec 13246 111 13247
spec 13388 0 13389
subst 13377 13289 13378 13385 13390
subst 13377 13378 13369 13379 13391
= 13371 16
spec 12454 8 12455
refl 13370
law 13395
subst 13393 3434 13207 13394 13396
subst 13373 13374 13369 13392 13397
subst 13372 13370 13369 13398 13396
+ 111 16
+ 207 297
= 13401 0
+ 8 2959
= 13403 11
refl 13258
law 13405
subst 13404 3434 13207 13394 13406
spec 12552 0 12553
spec 12768 8 13408
subst 13402 13258 13369 13407 13409
= 13361 240
refl 13288
law 13412
subst 13411 11 16 12995 13413
subst 13362 13400 13369 13410 13414
subst 13362 13369 13370 13399 13415
subst 13363 3434 96 13368 13416
subst 13362 97 20 13196 13417
mp 13359 13360 13418
intro 13419
mp 258 231 13420
intro 13421
gen 13422
mp 100 231 13423
intro 13424
dne 13425
mp 8831 231 13426
intro 13427
gen 13428
mp 100 231 13429
intro 13430
dne 13431
intro 13432
intro 13433
gen 13434
gen 13435
gen 13436
mp 110 13358 13437
intro 13438
= 1227 0
spec 90 1 231
= 1852 0
subst 13442 8 0 231 1229
mp 13440 13441 13443
intro 13444
intro 13445
gen 13446
gen 13447
mp 95 13439 13448
intro 13449
spec 84 0 231
mp 6 13451 12610
intro 13452
gen 13453
mp 87 13450 13454
intro 13455
* 188 8
= 13457 0
* 0 21
* 8 188
= 13460 0
* 0 20
+ 13462 64
* 8 96
* 8 20
+ 13464 13465
= 13466 0
+ 70 64
+ 12414 13465
= 13469 12416
spec 66 0 231
spec 65 8 13471
refl 13468
law 13473
subst 13470 64 59 13472 13474
+ 0 13465
= 13466 13476
spec 65 20 13471
refl 13463
law 13479
subst 13477 13462 70 13478 13480
subst 13467 13468 77 13475 13481
* 8 97
+ 13464 59
= 13483 13484
spec 74 0 231
spec 73 20 13486
spec 13485 8 13487
subst 13461 13463 77 13482 13488
* 188 0
* 0 188
= 13490 13491
spec 66 21 231
spec 13492 0 13493
subst 13458 13459 77 13489 13494
gen 13495
gen 13496
gen 13497
mp 81 13456 13498
intro 13499
* 20 12964
* 20 147
+ 69 13502
= 13501 13503
imp 72 13504
all 13505
* 8 2
* 8 1
+ 59 13508
= 13507 13509
ind 72
* 20 1227
= 13512 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 13516 13517
* 20 1
= 0 13519
mul0 8
law 13521
refl 13508
law 13523
subst 13520 13508 1 13522 13524
refl 13515
law 13526
subst 13518 1 13508 13525 13527
= 0 13516
add0 59
law 13530
subst 13529 13515 59 13531 13527
subst 13514 13515 13509 13528 13532
= 13512 70
refl 13507
law 13535
subst 13534 2 0 1650 13536
subst 13513 59 13509 13533 13537
mp 13510 13511 13538
* 96 12978
= 13540 0
* 20 12
s 21
* 96 13543
= 13544 0
+ 68 20
* 96 21
+ 13547 96
= 13548 0
+ 71 20
* 96 20
+ 13551 12414
+ 13552 96
= 13553 0
+ 70 20
+ 69 13555
+ 12414 96
+ 13551 13557
+ 13551 0
= 13558 13559
* 96 9
= 0 13561
mulS 20 0
law 13563
refl 13502
law 13565
subst 13562 13502 13555 13564 13566
refl 13556
law 13568
subst 13560 13555 13502 13567 13569
+ 13552 0
+ 13551 12416
= 13571 13572
* 111 96
+ 13574 8
+ 13575 0
+ 13574 11
= 13576 13577
all 13578
spec 26 69 231
spec 13579 70 13580
spec 13573 20 13581
subst 13554 13556 13503 13570 13582
= 13548 12651
refl 13546
law 13585
subst 13584 68 71 231 13586
subst 13549 13550 13503 13583 13587
mulS 20 11
law 13589
subst 13545 13546 13503 13588 13590
* 96 0
= 13540 13592
addS 8 0
law 13594
refl 13501
law 13596
subst 13593 12964 12 13595 13597
subst 13541 13542 13503 13591 13598
intro 13599
gen 13600
mp 13506 13539 13601
gen 13602
gen 13603
mp 75 13500 13604
intro 13605
* 8 147
* 147 8
= 13607 13608
imp 65 13609
all 13610
* 0 1
= 13612 51
ind 65
= 13508 0
= 0 390
refl 51
law 13617
subst 13616 51 1 1288 13618
mul0 0
law 13620
subst 13615 1 51 13619 13621
mp 13613 13614 13622
* 20 9
= 13624 0
+ 59 8
+ 69 20
= 13627 0
+ 64 8
* 9 20
= 0 13630
spec 62 0 231
spec 61 8 13632
refl 13608
law 13634
subst 13631 13608 13629 13633 13635
= 13627 45
refl 13626
law 13638
subst 13637 59 64 231 13639
subst 13628 13629 13608 13636 13640
mulS 8 0
law 13642
subst 13625 13626 13608 13641 13643
intro 13644
gen 13645
mp 13611 13623 13646
gen 13647
mp 67 13606 13648
intro 13649
* 9 147
+ 13607 147
= 13651 13652
imp 61 13653
all 13654
* 147 1
+ 13612 1
= 13656 13657
ind 61
* 9 1
= 13660 0
+ 13508 1
= 0 13662
add0 13612
law 13664
refl 13657
law 13666
subst 13663 13657 13612 13665 13667
= 0 13508
refl 13612
law 13670
subst 13669 13612 1 13621 13671
subst 2120 13612 13657 13668 13672
mul0 147
law 13674
subst 13661 1 13657 13673 13675
mp 13658 13659 13676
* 130 9
= 13678 0
+ 58 9
* 130 8
+ 13681 130
= 13682 0
+ 60 9
+ 69 8
+ 13685 130
= 13686 0
+ 60 8
s 13688
+ 13685 20
s 13690
= 13691 0
+ 13626 0
s 13693
+ 13627 8
s 13695
= 13696 0
+ 13626 147
+ 13627 9
= 13699 12966
= 0 13624
refl 13607
law 13702
subst 13701 13607 13626 13643 13703
refl 13698
law 13705
subst 13700 13626 13607 13704 13706
= 0 13699
addS 13626 0
law 13709
subst 13708 13698 13694 13710 13706
subst 13697 13698 13652 13707 13711
= 13691 147
+ 13685 0
+ 13517 8
= 13714 13715
+ 13551 8
+ 13717 0
+ 13559 8
= 13718 13719
all 13720
spec 32 59 231
spec 13721 0 13722
spec 13716 8 13723
refl 13689
law 13725
subst 13713 13688 13693 13724 13726
subst 13692 13694 13652 13712 13727
addS 60 8
law 13729
subst 13687 13689 13652 13728 13730
= 13682 12970
refl 13680
law 13733
subst 13732 58 60 231 13734
subst 13683 13684 13652 13731 13735
mulS 9 0
law 13737
subst 13679 13680 13652 13736 13738
intro 13739
gen 13740
mp 13655 13677 13741
gen 13742
mp 63 13650 13743
intro 13744
* 54 147
= 13746 147
imp 56 13747
all 13748
* 54 1
= 13750 1
ind 56
mul0 54
law 13753
mp 13751 13752 13754
* 54 9
= 13756 0
+ 373 54
= 13758 0
s 3741
+ 373 1
s 13761
= 13762 0
s 55
s 373
= 13765 147
refl 13764
law 13767
subst 13766 55 0 231 13768
= 13762 147
add0 55
law 13771
refl 13760
law 13773
subst 13770 3741 55 13772 13774
subst 13763 13764 147 13769 13775
addS 55 1
law 13777
subst 13759 13760 147 13776 13778
mulS 54 0
law 13780
subst 13757 3743 147 13779 13781
intro 13782
gen 13783
mp 13749 13755 13784
mp 57 13745 13785
intro 13786
* 1 147
= 13788 1
imp 52 13789
all 13790
* 1 1
= 13792 1
ind 52
mul0 1
law 13795
mp 13793 13794 13796
* 1 9
= 13798 0
+ 390 1
= 13800 0
add0 51
law 13802
subst 13801 51 1 231 13803
mulS 1 0
law 13805
subst 13799 929 1 13804 13806
intro 13807
gen 13808
mp 13791 13797 13809
mp 53 13787 13810
intro 13811
= 97 28
imp 13813 228
= 112 11
imp 13815 1209
all 13816
spec 43 20 231
spec 13817 8 13818
spec 13814 0 13819
= 119 0
= 7901 0
spec 17 8 12625
subst 13822 16 11 13823 231
subst 13821 45 11 13824 13119
mp 39 13820 13825
intro 13826
gen 13827
gen 13828
gen 13829
mp 50 13812 13830
intro 13831
+ 20 147
= 13833 12964
imp 13834 40
imp 41 13835
all 13836
= 1227 2
imp 13838 88
ind 41
subst 13442 2 0 1650 231
subst 187 1227 0 13841 12985
intro 13842
mp 13839 13840 13843
= 13073 12
inj 28 11
law 13846
+ 96 9
= 13848 0
subst 13849 12964 12 13595 231
= 0 13848
addS 20 0
law 13852
refl 13833
law 13854
subst 13851 13833 13073 13853 13855
subst 13076 13833 12 13850 13856
mp 13845 13847 13857
mp 39 231 13858
intro 13859
intro 13860
gen 13861
mp 13837 13844 13862
gen 13863
gen 13864
mp 44 13832 13865
intro 13866
+ 96 21
= 13868 0
+ 188 8
= 13870 0
+ 20 97
= 3374 13872
spec 13246 20 13247
spec 13873 0 13874
= 13870 16
spec 13088 8 13089
refl 22
law 13878
subst 13876 21 297 13877 13879
subst 13871 3369 34 13875 13880
= 0 13870
+ 96 28
= 3433 13883
= 13370 13288
all 13885
spec 26 20 231
spec 13886 8 13887
spec 13884 0 13888
subst 13882 22 23 13889 13879
subst 13869 22 34 13881 13890
gen 13891
gen 13892
gen 13893
mp 38 13867 13894
intro 13895
+ 20 16
= 0 11299
spec 13886 0 13887
spec 13245 8 13899
refl 29
law 13901
subst 13898 29 13897 13900 13902
= 13868 97
refl 23
law 13905
subst 13904 11 16 12995 13906
subst 13869 13897 29 13903 13907
subst 13871 23 29 13908 13889
gen 13909
gen 13910
gen 13911
mp 33 13896 13912
intro 13913
+ 21 147
+ 20 12964
= 13915 13916
imp 24 13917
all 13918
+ 11 1
+ 8 2
= 13920 13921
ind 24
+ 21 1
= 13924 0
= 21 28
= 0 1227
refl 2
law 13928
subst 13927 2 0 1650 13929
refl 11
law 13931
subst 13926 0 2 13930 13932
add0 11
law 13934
subst 13925 11 13921 13933 13935
mp 13922 13923 13936
+ 188 9
= 13938 0
s 22
s 13870
= 13941 0
s 23
s 13868
= 13944 0
+ 20 12
+ 96 13543
= 13947 97
= 0 12978
subst 13949 12964 12 13595 13042
refl 13946
law 13951
subst 13948 12 12964 13950 13952
= 0 13947
addS 20 11
law 13955
subst 13954 13946 13943 13956 13952
subst 13945 13946 13916 13953 13957
= 13941 147
refl 13940
law 13960
subst 13959 22 23 231 13961
subst 13942 13943 13916 13958 13962
addS 21 0
law 13964
subst 13939 13940 13916 13963 13965
intro 13966
gen 13967
mp 13919 13937 13968
gen 13969
gen 13970
mp 27 13914 13971
intro 13972
+ 147 8
= 12964 13974
imp 17 13975
all 13976
= 2 5
ind 17
= 0 1221
refl 5
law 13981
subst 13980 5 0 12610 13982
subst 13440 0 5 13983 1650
mp 13978 13979 13984
= 13543 0
s 16
+ 9 20
= 0 13988
spec 14 0 231
spec 13 8 13990
refl 13974
law 13992
subst 13989 13974 13987 13991 13993
= 13543 147
refl 12
law 13996
subst 13995 11 16 231 13997
subst 13986 13987 13974 13994 13998
subst 12979 12 13974 13999 13595
intro 14000
gen 14001
mp 13977 13985 14002
gen 14003
mp 19 13973 14004
intro 14005
+ 9 147
s 12964
= 14007 14008
imp 13 14009
all 14010
+ 147 1
= 14012 12630
ind 13
+ 9 1
= 14015 0
subst 12931 0 2 13930 12953
add0 147
law 14018
subst 14016 147 12630 14017 14019
mp 14013 14014 14020
+ 130 9
= 14022 0
s 10
s 12980
= 14025 0
s 12
s 13543
= 14028 147
refl 14027
law 14030
subst 14029 12 12964 13950 14031
= 14025 147
refl 14024
law 14034
subst 14033 10 12 231 14035
subst 14026 14027 14008 14032 14036
addS 9 0
law 14038
subst 14023 14024 14008 14037 14039
intro 14040
gen 14041
mp 14011 14021 14042
gen 14043
mp 15 14006 14044
intro 14045
+ 1 147
= 14047 147
imp 6 14048
all 14049
ind 6
mp 678 14051 1235
+ 1 9
= 14053 0
s 5
s 1221
= 14056 147
refl 14055
law 14058
subst 14057 5 0 231 14059
addS 1 0
law 14061
subst 14054 14055 147 14060 14062
intro 14063
gen 14064
mp 14050 14052 14065
mp 7 14046 14066
intro 14067
gen 1650
mp 4 14068 14069"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (n4 = n2)) → ((((∀ n5 : Nat, (((n0 + n5) = n2) → False)) → False) → (n4 = (Nat.succ n2))) → False)) → False) → ((((n3 = n4) → (n1 = n2)) → (((n1 = n2) → (n3 = n4)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (n3 = n1)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = (Nat.succ n1)))) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (n4 = n2)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n2)) → (n4 = (Nat.succ n2)))) → (((n3 = n4) → (n1 = n2)) ∧ ((n1 = n2) → (n3 = n4)))))))))) :=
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
