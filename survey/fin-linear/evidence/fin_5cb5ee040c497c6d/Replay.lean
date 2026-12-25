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
v n0
* 2 3
+ 4 0
s 5
+ 4 1
= 6 7
all 8"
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
= 5 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 8 0
= 28 8
imp 101 95
all 102
imp 103 95
imp 100 104
all 105
all 106
v n3
+ 108 0
= 109 20
imp 110 95
all 111
imp 112 95
= 109 8
imp 114 95
all 115
imp 116 95
imp 104 117
imp 113 118
all 119
all 120
all 121
s 20
+ 123 0
= 124 9
imp 125 95
all 126
imp 127 95
imp 104 128
all 129
all 130
= 10 8
imp 132 95
all 133
imp 134 95
imp 135 95
all 136
= 0 1
imp 138 95
s 0
= 8 140
imp 141 95
all 142
imp 143 95
imp 139 144
all 145
imp 104 95
= 11 20
imp 148 95
all 149
imp 150 95
imp 147 151
all 152
all 153
imp 100 95
= 124 8
imp 156 95
all 157
imp 158 95
imp 155 159
imp 104 160
all 161
all 162
imp 151 100
imp 104 164
all 165
all 166
= 10 20
imp 168 95
all 169
imp 170 95
imp 147 171
all 172
all 173
imp 159 95
imp 175 151
all 176
all 177
= 108 8
= 20 0
+ 108 20
= 181 11
imp 180 182
imp 179 183
all 184
all 185
all 186
all 187
+ 57 0
= 140 189
all 190
* 1 20
+ 192 0
= 8 193
imp 100 194
all 195
all 196
all 197
* 108 20
= 199 65
imp 180 200
imp 179 201
all 202
all 203
all 204
all 205
v n5
v n4
* 207 208
= 209 20
* 207 108
= 211 8
* 208 0
+ 213 108
* 207 214
+ 76 8
= 215 216
imp 212 217
imp 210 218
all 219
all 220
all 221
all 222
all 223
all 224
v n6
+ 226 207
= 227 20
+ 208 108
= 229 8
* 226 0
+ 231 208
* 207 0
+ 233 108
+ 232 234
= 235 216
imp 230 236
imp 228 237
all 238
all 239
all 240
all 241
all 242
all 243
all 244
s 57
* 246 8
+ 247 57
+ 248 0
+ 247 1
s 250
= 249 251
imp 252 95
all 253
imp 254 95
+ 251 0
= 256 248
imp 257 95
all 258
imp 259 95
* 246 20
+ 261 1
s 262
+ 263 0
= 264 8
imp 265 95
all 266
imp 267 95
= 11 263
imp 269 95
all 270
imp 271 95
= 251 0
imp 272 273
imp 268 274
* 246 0
+ 276 57
+ 276 1
s 278
hyp
spec 166 279 280
spec 275 277 281
s 248
+ 283 0
= 284 251
imp 285 95
all 286
imp 287 95
imp 288 95
+ 261 57
s 290
+ 291 0
= 292 8
imp 293 95
all 294
imp 295 95
imp 296 95
= 11 290
imp 298 95
all 299
imp 300 95
imp 297 301
spec 177 277 280
spec 302 279 303
s 251
+ 305 0
= 306 251
imp 307 95
all 308
imp 309 95
spec 136 279 280
= 306 283
imp 312 95
all 313
imp 314 95
s 263
+ 316 0
= 317 291
imp 318 95
all 319
imp 320 95
= 317 8
imp 322 95
all 323
imp 324 95
imp 296 325
imp 321 326
* 246 108
+ 328 1
s 329
s 330
+ 331 0
= 332 20
imp 333 95
all 334
imp 335 95
= 332 8
imp 337 95
all 338
imp 339 95
imp 104 340
imp 336 341
all 342
s 277
s 279
spec 121 345 280
spec 343 344 346
spec 327 279 347
+ 345 1
= 349 344
spec 313 1 280
+ 305 1
= 352 0
+ 276 246
= 0 283
= 283 0
+ 57 277
+ 57 248
= 358 0
+ 54 57
+ 360 277
+ 57 57
= 362 246
+ 1 246
= 364 246
= 361 354
imp 363 366
imp 365 367
= 362 8
+ 276 8
= 361 370
imp 369 371
imp 365 372
all 373
= 364 20
= 361 216
imp 369 376
imp 375 377
all 378
all 379
+ 57 108
= 381 8
+ 276 108
+ 360 383
= 384 216
imp 382 385
imp 375 386
all 387
all 388
all 389
+ 54 208
+ 391 383
= 392 216
imp 230 393
imp 375 394
all 395
all 396
all 397
all 398
+ 1 207
= 400 20
+ 391 234
= 402 216
imp 230 403
imp 401 404
all 405
all 406
all 407
all 408
all 409
spec 244 1 280
spec 410 246 411
spec 399 57 412
spec 390 57 413
spec 380 246 414
spec 374 246 415
spec 368 0 416
spec 6 246 280
mp 365 417 418
= 362 0
+ 57 1
s 421
= 422 140
spec 3 57 280
refl 422
law 425
subst 423 421 57 424 426
addS 57 1
law 428
subst 420 422 246 427 429
mp 363 419 430
= 277 277
= 57 360
* 1 8
+ 434 57
= 57 435
= 248 0
+ 435 0
= 358 438
imp 437 439
imp 436 440
= 57 8
= 290 0
+ 57 290
= 444 11
imp 443 445
imp 442 446
all 447
+ 57 20
= 449 11
imp 180 450
imp 442 451
all 452
all 453
spec 187 57 280
spec 454 277 455
spec 448 360 456
spec 441 277 457
= 57 57
= 57 0
+ 434 0
= 57 461
imp 460 462
spec 197 0 280
spec 196 57 464
spec 463 57 465
refl 57
law 467
mp 459 466 468
mp 433 458 469
+ 278 360
+ 1 57
= 472 57
+ 246 1
= 474 246
= 471 277
imp 473 476
imp 475 477
= 472 8
= 471 370
imp 479 480
imp 475 481
all 482
= 474 20
= 471 216
imp 479 485
imp 484 486
all 487
all 488
+ 1 108
= 490 8
+ 54 108
+ 278 492
= 493 216
imp 491 494
imp 484 495
all 496
all 497
all 498
+ 276 208
+ 500 492
= 501 216
imp 230 502
imp 484 503
all 504
all 505
all 506
all 507
+ 246 207
= 509 20
+ 500 234
= 511 216
imp 230 512
imp 510 513
all 514
all 515
all 516
all 517
all 518
spec 244 246 280
spec 519 1 520
spec 508 1 521
spec 499 57 522
spec 489 246 523
spec 483 57 524
spec 478 0 525
spec 3 246 280
mp 475 526 527
spec 6 57 280
mp 473 528 529
= 276 278
= 247 250
+ 250 0
= 248 533
imp 460 534
imp 532 535
= 261 8
= 290 11
imp 460 538
imp 537 539
all 540
= 328 8
+ 328 20
= 543 11
imp 180 544
imp 542 545
all 546
all 547
spec 187 276 280
spec 548 57 549
spec 541 278 550
spec 536 360 551
= 247 0
+ 61 1
* 246 554
* 246 1
= 556 1
* 246 57
= 558 246
= 555 278
imp 557 560
imp 559 561
= 556 8
= 555 370
imp 563 564
imp 559 565
all 566
= 558 20
= 555 216
imp 563 569
imp 568 570
all 571
all 572
+ 61 108
* 246 574
= 575 216
imp 542 576
imp 568 577
all 578
all 579
all 580
* 246 208
= 582 20
* 246 214
= 584 216
imp 542 585
imp 583 586
all 587
all 588
all 589
all 590
spec 224 246 280
spec 591 57 592
spec 581 1 593
spec 573 246 594
spec 567 1 595
spec 562 0 596
spec 59 246 280
mp 559 597 598
spec 52 246 280
mp 557 599 600
= 0 554
= 246 246
= 247 276
imp 100 604
imp 603 605
= 246 8
= 261 65
imp 180 608
imp 607 609
all 610
all 611
spec 205 246 280
spec 612 0 613
spec 611 246 614
spec 606 554 615
refl 246
law 617
mp 603 616 618
* 57 8
+ 620 1
= 0 621
= 621 0
add0 0
law 624
= 621 2
spec 62 0 280
refl 554
law 628
subst 626 61 0 627 629
subst 623 2 0 625 630
subst 622 554 0 631 629
mp 602 619 632
subst 553 555 278 601 633
mp 531 552 634
mp 433 635 469
subst 437 471 277 530 636
mp 432 470 637
subst 359 361 354 431 638
spec 190 277 280
subst 356 357 354 639 640
refl 344
law 642
subst 355 344 354 641 643
+ 54 1
+ 354 645
= 646 354
imp 475 647
imp 475 648
= 474 8
= 646 370
imp 650 651
imp 475 652
all 653
= 646 216
imp 650 655
imp 484 656
all 657
all 658
+ 246 108
= 660 8
+ 354 492
= 662 216
imp 661 663
imp 484 664
all 665
all 666
all 667
spec 508 246 521
spec 668 1 669
spec 659 246 670
spec 654 246 671
spec 649 0 672
mp 475 673 527
mp 475 674 527
= 1 645
= 345 354
+ 247 246
= 305 678
= 1 0
+ 678 0
= 352 681
imp 680 682
imp 679 683
= 316 8
+ 316 1
= 686 11
imp 680 687
imp 685 688
all 689
= 331 8
+ 331 20
= 692 11
imp 180 693
imp 691 694
all 695
all 696
spec 187 345 280
spec 697 1 698
spec 690 354 699
spec 684 645 700
= 305 0
+ 57 279
+ 57 251
= 704 0
= 279 277
= 704 438
imp 273 707
imp 436 708
= 263 0
+ 57 263
= 711 11
imp 710 712
imp 442 713
all 714
spec 454 279 455
spec 715 360 716
spec 709 277 717
mp 433 718 469
+ 57 278
+ 57 250
= 721 0
+ 360 278
= 421 57
= 723 277
imp 724 725
imp 365 726
= 421 8
= 723 370
imp 728 729
imp 365 730
all 731
= 723 216
imp 728 733
imp 375 734
all 735
all 736
spec 390 1 413
spec 737 246 738
spec 732 57 739
spec 727 0 740
mp 365 741 418
mp 724 742 424
= 278 278
= 250 0
= 721 438
imp 745 746
imp 436 747
= 262 0
+ 57 262
= 750 11
imp 749 751
imp 442 752
all 753
spec 454 278 455
spec 754 360 755
spec 748 278 756
mp 433 757 469
+ 278 645
+ 1 1
= 760 1
= 759 278
imp 761 762
imp 475 763
= 760 8
= 759 370
imp 765 766
imp 475 767
all 768
= 759 216
imp 765 770
imp 484 771
all 772
all 773
spec 499 1 522
spec 774 246 775
spec 769 1 776
spec 764 0 777
mp 475 778 527
spec 3 1 280
mp 761 779 780
= 250 533
imp 680 782
imp 532 783
= 262 11
imp 680 785
imp 537 786
all 787
spec 548 1 549
spec 788 278 789
spec 784 645 790
mp 531 791 634
= 1 1
= 1 461
imp 680 794
spec 196 1 464
spec 795 1 796
refl 1
law 798
mp 793 797 799
mp 676 792 800
subst 745 759 278 781 801
mp 744 758 802
subst 722 723 277 743 803
spec 190 278 280
subst 273 720 277 804 805
mp 706 719 806
subst 705 361 354 431 807
spec 190 279 280
subst 702 703 354 808 809
mp 677 701 810
mp 676 811 800
subst 353 646 354 675 812
subst 353 354 344 644 813
mp 350 351 814
intro 815
mp 315 348 816
mp 288 817 280
mp 310 311 818
intro 819
mp 289 304 820
mp 260 282 821
= 306 248
imp 823 95
all 824
imp 825 95
imp 826 95
imp 325 95
imp 828 272
spec 177 279 280
spec 829 277 830
= 284 248
imp 832 95
all 833
imp 834 95
spec 136 277 280
= 284 305
imp 837 95
all 838
imp 839 95
= 292 316
imp 841 95
all 842
imp 843 95
imp 325 296
imp 844 845
+ 328 57
s 847
+ 848 0
= 849 20
imp 850 95
all 851
imp 852 95
= 849 8
imp 854 95
all 855
imp 856 95
imp 104 857
imp 853 858
all 859
spec 121 344 280
spec 860 345 861
spec 846 277 862
+ 344 1
= 864 345
spec 838 1 280
+ 283 1
= 867 0
= 0 305
refl 345
law 870
subst 869 345 354 810 871
= 344 354
= 283 678
= 867 681
imp 680 875
imp 874 876
= 291 8
+ 291 1
= 879 11
imp 680 880
imp 878 881
all 882
= 848 8
+ 848 20
= 885 11
imp 180 886
imp 884 887
all 888
all 889
spec 187 344 280
spec 890 1 891
spec 883 354 892
spec 877 645 893
mp 873 894 641
mp 676 895 800
subst 868 646 354 675 896
subst 868 354 345 872 897
mp 865 866 898
intro 899
mp 840 863 900
mp 826 901 280
mp 835 836 902
intro 903
mp 827 831 904
mp 255 822 905
gen 906
intro 907
v n7
* 909 8
+ 910 207
* 226 8
+ 912 208
+ 911 913
= 914 0
* 227 0
+ 916 229
+ 909 226
* 918 8
+ 207 208
+ 919 920
= 921 0
+ 76 229
* 108 8
+ 924 920
+ 924 0
= 925 926
refl 923
law 928
subst 927 229 8 280 929
+ 70 920
= 921 931
refl 917
law 933
subst 932 227 20 280 934
subst 922 923 216 930 935
* 0 207
* 0 226
+ 108 208
+ 938 939
+ 937 940
= 0 921
+ 937 938
+ 943 939
* 8 226
* 8 909
+ 945 946
+ 947 0
+ 946 0
+ 945 949
= 948 950
* 20 909
+ 952 8
+ 953 0
+ 952 11
= 954 955
all 956
spec 26 937 280
spec 957 938 958
spec 951 939 959
+ 943 229
+ 947 920
= 962 948
+ 207 0
+ 0 207
= 964 965
spec 18 208 280
spec 966 108 967
refl 961
law 969
subst 963 229 939 968 970
+ 0 920
= 921 972
= 919 0
+ 207 226
* 975 0
+ 226 909
* 977 8
= 978 0
+ 233 231
+ 912 910
= 981 0
+ 937 231
+ 945 910
+ 945 0
= 984 985
* 909 0
* 0 909
= 987 988
spec 72 226 280
spec 989 0 990
refl 983
law 992
subst 986 231 938 991 993
+ 0 910
= 981 995
= 231 938
spec 72 207 280
spec 997 0 998
refl 980
law 1000
subst 996 233 937 999 1001
subst 982 983 943 994 1002
* 977 0
+ 231 987
= 1004 1005
+ 909 8
* 1007 0
+ 987 65
= 1008 1009
all 1010
spec 86 207 280
spec 1011 226 1012
spec 1006 0 1013
subst 979 980 943 1003 1014
= 919 70
+ 909 0
+ 0 909
= 1017 1018
spec 18 226 280
spec 1019 207 1020
refl 916
law 1022
subst 1016 227 975 1021 1023
subst 974 976 943 1015 1024
subst 973 916 943 1025 934
subst 922 961 944 971 1026
subst 922 944 941 960 1027
subst 942 917 941 1028 934
+ 938 208
+ 937 108
+ 1030 1031
+ 946 207
+ 945 208
+ 1033 1034
= 1035 0
+ 937 939
+ 938 1037
+ 946 985
= 1039 950
v n8
* 20 1041
+ 1042 11
+ 1042 0
+ 8 1044
= 1043 1045
all 1046
spec 37 938 280
spec 1047 937 1048
spec 1040 939 1049
+ 208 1031
+ 938 1051
+ 207 1034
+ 946 1053
= 1054 949
= 1053 0
+ 937 229
+ 945 920
= 1058 985
refl 1057
law 1060
subst 1059 229 939 968 1061
+ 207 985
+ 945 964
= 1063 1064
+ 226 11
+ 226 0
+ 8 1067
= 1066 1068
all 1069
spec 37 208 280
spec 1070 937 1071
spec 1065 108 1072
subst 1056 1057 1037 1062 1073
refl 1052
law 1075
subst 1055 1051 1037 1074 1076
+ 1033 0
+ 946 964
= 1078 1079
+ 1042 8
+ 1081 0
= 1082 1043
all 1083
spec 26 938 280
spec 1084 208 1085
spec 1080 1031 1086
subst 1036 1052 1038 1077 1087
subst 1036 1038 941 1050 1088
+ 1030 234
+ 1033 913
= 1091 1078
+ 0 208
= 913 1093
refl 234
law 1095
subst 1094 233 937 999 1096
refl 1090
law 1098
subst 1092 234 1031 1097 1099
+ 0 913
= 914 1101
= 911 965
refl 232
law 1104
subst 1103 231 938 991 1105
refl 235
law 1107
subst 1102 232 1030 1106 1108
subst 915 1090 1032 1100 1109
subst 915 1032 941 1089 1110
subst 915 941 917 1029 1111
subst 915 917 216 936 1112
intro 1113
intro 1114
gen 1115
gen 1116
gen 1117
gen 1118
gen 1119
gen 1120
gen 1121
mp 245 908 1122
intro 1123
* 207 8
+ 1125 208
* 226 1126
= 1127 0
* 209 0
+ 1129 211
* 226 207
* 1131 8
* 226 208
+ 1132 1133
= 1134 0
+ 76 211
+ 924 1133
= 1137 926
refl 1136
law 1139
subst 1138 211 8 280 1140
+ 70 1133
= 1134 1142
refl 1130
law 1144
subst 1143 209 20 280 1145
subst 1135 1136 216 1141 1146
* 208 207
* 0 1148
* 108 207
+ 1149 1150
= 0 1134
+ 1149 211
* 207 226
* 8 1154
+ 1155 1133
+ 1155 0
= 1156 1157
spec 997 108 998
refl 1153
law 1160
subst 1158 211 1150 1159 1161
+ 0 1133
= 1134 1163
= 1132 0
* 1148 0
* 1154 8
= 1167 0
* 208 937
* 207 945
= 1170 0
* 0 208
* 1172 207
* 8 207
* 1174 0
* 8 233
= 1175 1176
spec 92 0 280
spec 91 208 1178
spec 1177 207 1179
* 213 207
* 1125 226
= 1182 938
= 233 937
spec 72 208 280
spec 1184 0 1185
refl 1181
law 1187
subst 1183 213 1172 1186 1188
= 0 1182
* 1125 0
* 207 65
= 1191 1192
* 912 0
* 226 65
= 1194 1195
all 1196
spec 92 208 280
spec 1197 0 1198
spec 1193 207 1199
subst 1190 1181 1169 1200 1188
subst 1171 1181 1173 1189 1201
subst 1171 1173 1149 1180 1202
* 208 233
* 207 912
= 1205 233
refl 1204
law 1207
subst 1206 233 937 999 1208
* 1154 0
* 207 231
= 1210 1211
spec 1197 207 1198
spec 1212 0 1213
subst 1168 1204 1169 1209 1214
subst 1168 1169 1149 1203 1215
= 1132 70
spec 997 208 998
refl 1129
law 1219
subst 1217 209 1148 1218 1220
subst 1165 1166 1149 1216 1221
subst 1164 1129 1149 1222 1145
subst 1135 1153 1151 1162 1223
subst 1152 1130 1151 1224 1145
+ 1172 108
* 207 1226
+ 1174 208
* 226 1228
= 1229 0
* 207 1172
+ 1231 211
* 226 1174
+ 1233 1133
= 1234 0
= 1234 1163
= 1233 0
* 0 209
* 8 1131
= 1239 65
refl 1238
law 1241
subst 1240 209 1148 1218 1242
* 937 208
* 945 0
* 8 231
= 1245 1246
spec 91 207 1178
spec 1247 208 1248
* 233 208
* 912 207
= 1251 937
refl 1250
law 1253
subst 1252 233 937 999 1254
= 0 1251
* 910 0
* 909 65
= 1257 1258
all 1259
spec 92 207 280
spec 1260 0 1261
spec 1196 208 1262
subst 1256 1250 1231 1263 1254
subst 1237 1250 1244 1255 1264
subst 1237 1244 1238 1249 1265
subst 1237 1238 1149 1243 1266
refl 1232
law 1268
subst 1236 1231 1149 1267 1269
subst 1235 1153 1151 1162 1270
+ 1174 0
* 226 1272
+ 1233 231
= 1273 1274
* 909 11
+ 910 987
= 1276 1277
all 1278
spec 80 207 280
spec 1279 1172 1280
spec 1275 108 1281
subst 1230 1232 1151 1271 1282
= 1127 231
= 1126 1093
refl 214
law 1286
subst 1285 213 1172 1186 1287
refl 215
law 1289
subst 1284 214 1226 1288 1290
subst 1128 1227 1151 1283 1291
subst 1128 1151 1130 1225 1292
subst 1128 1130 216 1147 1293
intro 1294
intro 1295
gen 1296
gen 1297
gen 1298
gen 1299
gen 1300
gen 1301
mp 225 1124 1302
intro 1303
* 208 108
= 1305 0
* 8 20
* 20 108
= 1308 76
refl 1307
law 1310
subst 1309 20 0 280 1311
* 0 108
= 1305 1313
refl 199
law 1315
subst 1314 108 8 280 1316
subst 1306 1307 65 1312 1317
intro 1318
intro 1319
gen 1320
gen 1321
gen 1322
gen 1323
mp 206 1304 1324
intro 1325
* 1 108
+ 1327 8
= 0 1328
= 1328 0
spec 6 0 280
= 1328 16
spec 55 20 280
refl 193
law 1334
subst 1332 192 1 1333 1335
subst 1330 5 0 1331 1336
subst 1329 193 0 1337 1335
subst 180 0 193 1338 280
intro 1339
gen 1340
gen 1341
gen 1342
mp 198 1326 1343
intro 1344
= 9 0
+ 0 57
spec 18 0 280
spec 17 57 1348
+ 8 57
= 0 1350
= 1350 0
s 2
+ 8 1
s 1354
= 1355 140
refl 1353
law 1357
subst 1356 2 0 625 1358
addS 0 1
law 1360
subst 1352 1353 140 1359 1361
refl 1347
law 1363
subst 1351 1347 140 1362 1364
subst 1346 1347 189 1349 1365
gen 1366
mp 191 1345 1367
intro 1368
= 229 0
+ 8 20
+ 20 108
= 1372 28
refl 1371
law 1374
subst 1373 20 0 280 1375
+ 0 108
= 229 1377
refl 181
law 1379
subst 1378 108 8 280 1380
subst 1370 1371 11 1376 1381
intro 1382
intro 1383
gen 1384
gen 1385
gen 1386
gen 1387
mp 188 1369 1388
intro 1389
imp 151 95
spec 173 0 280
spec 172 8 1392
mp 1391 1393 280
mp 159 280 1394
intro 1395
dne 1396
intro 1397
gen 1398
gen 1399
mp 178 1390 1400
intro 1401
= 0 8
imp 1403 95
spec 162 0 280
spec 161 8 1405
imp 117 95
= 11 108
imp 1408 95
all 1409
imp 1410 95
imp 1407 1411
spec 153 8 280
spec 1412 0 1413
mp 147 1414 280
mp 151 1406 1415
imp 180 117
spec 106 8 280
spec 1417 0 1418
refl 0
law 1420
subst 1403 0 8 280 1421
mp 100 1419 1422
mp 104 280 1423
intro 1424
mp 1404 1416 1425
intro 1426
gen 1427
gen 1428
mp 174 1402 1429
intro 1430
= 124 20
imp 1432 95
all 1433
imp 1434 95
spec 136 8 280
s 108
+ 1437 0
= 1438 20
imp 1439 95
all 1440
imp 1441 95
= 1438 8
imp 1443 95
all 1444
imp 1445 95
imp 104 1446
imp 1442 1447
s 208
+ 1449 0
= 1450 20
imp 1451 95
all 1452
imp 1453 95
= 1450 8
imp 1455 95
all 1456
imp 1457 95
imp 104 1458
imp 1454 1459
all 1460
spec 121 9 280
spec 1461 0 1462
spec 1448 8 1463
imp 180 95
imp 1465 1446
imp 117 1466
spec 162 8 280
spec 1467 0 1468
mp 104 1469 280
mp 155 1470 280
mp 159 1464 1471
mp 151 1472 280
mp 1435 1436 1473
intro 1474
dne 1475
intro 1476
intro 1477
gen 1478
gen 1479
mp 167 1431 1480
intro 1481
spec 145 0 280
mp 139 1483 280
= 1450 108
imp 1485 95
all 1486
imp 1487 95
spec 1486 0 280
+ 1449 8
= 1490 0
+ 108 8
= 0 108
+ 208 20
= 0 1494
refl 1492
law 1496
subst 1495 1492 20 280 1497
refl 20
law 1499
subst 1493 20 1492 1498 1500
+ 208 0
= 1490 1502
= 0 20
refl 8
law 1505
subst 1504 8 140 280 1506
+ 57 1377
+ 108 140
+ 208 9
= 0 1510
= 1510 0
+ 108 189
+ 57 8
+ 208 1514
= 1515 0
+ 57 109
+ 208 8
+ 57 1518
= 1519 189
= 1502 1093
spec 18 108 280
spec 1521 0 1522
refl 1517
law 1524
subst 1520 109 1377 1523 1525
+ 208 189
+ 57 1502
= 1527 1528
+ 207 11
+ 8 964
= 1530 1531
all 1532
spec 37 108 280
spec 1533 57 1534
spec 1529 0 1535
subst 1516 1517 1508 1526 1536
= 1510 1502
refl 1509
law 1539
subst 1538 140 189 1366 1540
subst 1512 1513 1508 1537 1541
subst 1511 1509 1508 1542 1540
+ 381 0
+ 57 208
+ 1545 8
= 1546 0
+ 1545 0
= 1548 1528
+ 1514 0
+ 57 11
= 1550 1551
all 1552
spec 26 57 280
spec 1553 108 1554
spec 1549 0 1555
subst 1547 1517 1508 1526 1556
= 1490 16
= 1449 0
+ 108 57
spec 1521 57 1522
+ 208 57
= 0 1562
= 1562 0
+ 108 1
s 1565
+ 208 1
s 1567
= 1568 140
add0 108
law 1570
refl 1566
law 1572
subst 1569 1565 108 1571 1573
addS 108 1
law 1575
subst 1564 1566 1437 1574 1576
refl 1560
law 1578
subst 1563 1560 1437 1577 1579
subst 1559 1560 381 1561 1580
refl 1438
law 1582
subst 1558 1437 381 1581 1583
subst 1491 1544 1508 1557 1584
subst 1491 1508 1509 1543 1585
subst 1503 140 8 1507 1586
subst 1491 1492 20 1501 1587
mp 1439 1489 1588
intro 1589
mp 1488 280 1590
intro 1591
gen 1592
mp 143 1484 1593
intro 1594
dne 1595
mp 1442 280 1596
intro 1597
= 108 0
= 108 109
subst 1403 0 1 280 1421
= 0 1565
+ 20 1
add0 20
law 1604
refl 1603
law 1606
subst 1602 1603 20 1605 1607
subst 1600 1 0 1601 1608
subst 1599 28 8 280 1609
mp 40 280 1610
intro 1611
dne 1612
mp 1442 280 1613
intro 1614
mp 139 1598 1615
intro 1616
dne 1617
mp 1442 280 1618
intro 1619
gen 1620
mp 103 280 1621
intro 1622
dne 1623
intro 1624
intro 1625
gen 1626
gen 1627
mp 163 1482 1628
intro 1629
= 11 123
imp 1631 95
all 1632
imp 1633 95
imp 175 1634
all 1635
imp 153 1636
all 1637
imp 98 95
= 11 1
imp 1640 95
all 1641
imp 1642 95
imp 1639 1643
all 1644
ind 153
spec 98 0 280
mp 98 280 1647
intro 1648
dne 1649
intro 1650
gen 1651
mp 1645 1646 1652
= 28 1437
imp 1654 95
all 1655
imp 1656 95
= 11 1449
imp 1658 95
all 1659
imp 1660 95
spec 130 0 280
spec 129 20 1662
= 1502 8
imp 1664 95
all 1665
imp 1666 95
imp 1667 95
= 11 208
imp 1669 95
all 1670
imp 1671 95
imp 1668 1672
spec 1673 0 280
= 1450 9
imp 1675 95
all 1676
imp 1677 95
imp 1667 1678
spec 130 20 280
spec 1679 0 1680
mp 117 1681 280
subst 1458 140 8 1507 1682
mp 1442 280 1683
intro 1684
mp 1407 1674 1685
mp 1411 1663 1686
subst 1661 140 8 1507 1687
mp 1657 280 1688
intro 1689
gen 1690
mp 143 1484 1691
intro 1692
dne 1693
mp 1634 280 1694
intro 1695
= 11 1437
imp 1697 95
all 1698
imp 1699 95
spec 98 9 280
subst 1700 1 0 1601 1701
mp 1634 280 1702
intro 1703
mp 139 1696 1704
intro 1705
dne 1706
intro 1707
gen 1708
intro 1709
gen 1710
mp 1638 1653 1711
mp 154 1630 1712
intro 1713
= 140 1
imp 1715 95
= 9 140
imp 1717 95
all 1718
imp 1719 95
imp 1716 1720
imp 145 1721
all 1722
imp 793 95
= 1 140
imp 1725 95
all 1726
imp 1727 95
imp 1724 1728
ind 145
mp 793 280 799
intro 1731
dne 1732
intro 1733
mp 1729 1730 1734
= 140 140
spec 1718 0 280
refl 140
law 1738
mp 1736 1737 1739
intro 1740
intro 1741
intro 1742
gen 1743
mp 1723 1735 1744
mp 146 1714 1745
intro 1746
nz 0
law 1748
+ 8 140
= 1750 1354
+ 0 9
= 1752 2
= 9 1
imp 1753 1754
+ 0 123
= 1756 16
= 123 8
imp 1757 1758
all 1759
spec 49 140 280
spec 1760 1 1761
spec 1755 8 1762
+ 20 9
= 1764 0
+ 123 8
= 1766 0
= 0 1603
add0 8
law 1769
refl 1354
law 1771
subst 1768 1354 8 1770 1772
subst 1767 8 1354 1773 280
+ 57 16
= 0 1766
+ 449 8
= 1777 0
+ 57 21
= 1779 189
= 28 45
spec 18 8 280
spec 1781 0 1782
refl 1551
law 1784
subst 1780 11 16 1783 1785
+ 449 0
+ 57 28
= 1787 1788
spec 1553 8 1554
spec 1789 0 1790
subst 1778 1551 1775 1786 1791
= 1766 16
= 123 0
spec 1781 57 1782
+ 20 57
= 0 1796
= 1796 0
s 1603
= 1799 140
refl 1355
law 1801
subst 1800 1354 8 1770 1802
addS 8 1
law 1804
subst 1798 1355 9 1803 1805
refl 1350
law 1807
subst 1797 1350 9 1806 1808
subst 1794 1350 1514 1795 1809
refl 10
law 1811
subst 1793 9 1514 1810 1812
subst 1767 1550 1775 1792 1813
subst 1776 10 1775 1814 1812
+ 8 189
+ 20 1514
= 1817 0
+ 20 189
= 1819 1788
+ 108 11
+ 8 109
= 1821 1822
all 1823
spec 37 8 280
spec 1824 57 1825
spec 1820 0 1826
subst 1818 1551 1775 1786 1827
= 1764 28
refl 1750
law 1830
subst 1829 140 189 1366 1831
subst 1765 1816 1775 1828 1832
subst 1765 1775 10 1815 1833
subst 1765 10 1354 1774 1834
mp 1751 1763 1835
mp 1715 1749 1836
mp 95 280 1837
intro 1838
gen 1839
mp 134 280 1840
intro 1841
dne 1842
intro 1843
gen 1844
mp 137 1747 1845
intro 1846
= 1438 123
imp 1848 95
all 1849
imp 1850 95
spec 1849 0 280
+ 1437 8
= 1853 140
= 0 1492
refl 28
law 1856
subst 1855 28 8 280 1857
subst 1504 8 28 1858 1506
= 1853 0
+ 57 45
s 28
s 1492
= 0 1863
= 1863 0
+ 45 57
+ 8 108
+ 1867 57
= 1868 0
+ 0 449
= 1816 1551
spec 37 0 280
spec 36 57 1872
spec 1871 20 1873
+ 0 1796
+ 8 1560
= 1876 11
= 109 1377
spec 18 20 280
spec 1878 57 1879
refl 1875
law 1881
subst 1877 1796 449 1880 1882
+ 1867 0
= 1884 1822
spec 26 0 280
spec 25 20 1886
spec 1885 57 1887
subst 1869 1875 1870 1883 1888
subst 1869 1870 1861 1874 1889
s 45
= 0 1868
+ 45 1
s 1893
+ 1867 1
s 1895
= 1896 140
add0 45
law 1898
refl 1894
law 1900
subst 1897 1893 45 1899 1901
addS 45 1
law 1903
subst 1869 1894 1891 1902 1904
refl 1866
law 1906
subst 1892 1866 1891 1905 1907
= 1863 140
spec 1878 0 1879
refl 1862
law 1911
subst 1909 28 45 1910 1912
subst 1865 1891 1866 1908 1913
subst 1865 1866 1861 1890 1914
subst 1864 1862 1861 1915 1912
+ 381 8
= 1917 0
+ 57 1492
= 1919 189
refl 1788
law 1921
subst 1920 28 45 1910 1922
= 1544 1517
spec 1553 20 1554
spec 1924 0 1925
subst 1918 1788 1861 1923 1926
= 1853 16
= 1437 0
= 0 1560
= 1560 0
= 1566 140
refl 1799
law 1933
subst 1932 1603 20 1605 1934
addS 20 1
law 1936
subst 1931 1799 123 1935 1937
refl 1796
law 1939
subst 1930 1796 123 1938 1940
subst 1929 1796 449 1880 1941
refl 124
law 1943
subst 1928 123 449 1942 1944
subst 1860 1787 1861 1927 1945
subst 1860 1861 1862 1916 1946
subst 1854 28 8 1859 1947
mp 125 1852 1948
intro 1949
mp 1851 280 1950
intro 1951
gen 1952
mp 103 280 1953
intro 1954
dne 1955
intro 1956
gen 1957
gen 1958
mp 131 1847 1959
intro 1960
= 1502 20
imp 1962 95
all 1963
imp 1964 95
= 964 108
imp 1966 95
all 1967
imp 1968 95
+ 208 11
= 1970 20
spec 1967 11 280
+ 207 21
= 1973 0
= 0 1518
refl 109
law 1976
subst 1975 109 20 280 1977
subst 1493 20 109 1978 1500
= 1973 16
= 0 208
+ 207 20
= 0 1982
refl 1518
law 1984
subst 1983 1518 108 280 1985
refl 108
law 1987
subst 1981 108 1518 1986 1988
+ 8 208
+ 0 1990
+ 1518 0
+ 1982 8
= 0 1993
= 1993 0
+ 1990 0
+ 20 207
+ 1997 8
= 1998 0
+ 8 1093
spec 1824 0 1825
spec 35 208 2001
+ 8 1502
+ 207 8
+ 20 2004
= 2005 28
spec 966 0 967
refl 2003
law 2008
subst 2006 1502 1093 2007 2009
+ 1997 0
+ 20 964
= 2011 2012
+ 1492 0
= 2014 1821
all 2015
spec 26 8 280
spec 2016 208 2017
spec 2013 0 2018
subst 1999 2003 2000 2010 2019
subst 1999 2000 1991 2002 2020
= 1993 16
spec 966 8 967
refl 1992
law 2024
subst 2022 1518 1990 2023 2025
subst 1995 1996 1991 2021 2026
subst 1994 1992 1991 2027 2025
+ 208 16
+ 207 1371
= 2030 0
+ 0 1518
+ 8 1982
= 2033 11
refl 2032
law 2035
subst 2034 1518 1990 2023 2036
spec 1070 0 1071
spec 1532 8 2038
subst 2031 2032 1991 2037 2039
= 1973 964
refl 1970
law 2042
subst 2041 11 16 1783 2043
subst 1974 2029 1991 2040 2044
subst 1974 1991 1992 2028 2045
subst 1980 1518 108 1989 2046
subst 1974 109 20 1979 2047
mp 1971 1972 2048
intro 2049
mp 1969 280 2050
intro 2051
gen 2052
mp 112 280 2053
intro 2054
dne 2055
mp 1965 280 2056
intro 2057
gen 2058
mp 112 280 2059
intro 2060
dne 2061
intro 2062
intro 2063
gen 2064
gen 2065
gen 2066
mp 122 1961 2067
intro 2068
= 1354 0
spec 102 1 280
= 1603 0
subst 2072 8 0 280 1770
mp 2070 2071 2073
intro 2074
intro 2075
gen 2076
gen 2077
mp 107 2069 2078
intro 2079
spec 96 0 280
mp 6 2081 1331
intro 2082
gen 2083
mp 99 2080 2084
intro 2085
* 75 140
* 8 140
* 20 2088
= 2087 2089
imp 90 2090
all 2091
* 65 1
* 8 51
= 2093 2094
ind 90
* 75 1
= 2097 0
* 8 1
* 20 1
= 2100 76
= 0 2099
mul0 0
law 2103
refl 51
law 2105
subst 2102 51 1 2104 2106
refl 2099
law 2108
subst 2101 1 51 2107 2109
= 0 2100
mul0 8
law 2112
subst 2111 2099 1 2113 2109
subst 680 2099 2094 2110 2114
mul0 65
law 2116
subst 2098 1 2094 2115 2117
mp 2095 2096 2118
* 199 9
= 2120 0
+ 88 75
* 199 8
+ 2123 199
= 2124 0
+ 89 75
* 108 75
+ 2127 199
= 2128 0
+ 65 8
* 20 2130
+ 75 20
* 108 2132
* 108 0
= 2133 2134
* 20 9
= 0 2136
mulS 8 0
law 2138
refl 2088
law 2140
subst 2137 2088 2130 2139 2141
refl 2131
law 2143
subst 2135 2130 2088 2142 2144
= 0 2133
+ 75 0
* 108 2147
+ 2127 2134
= 2148 2149
* 208 11
* 208 8
+ 2152 213
= 2151 2153
all 2154
spec 80 20 280
spec 2155 65 2156
spec 2150 8 2157
subst 2146 2131 2126 2158 2144
subst 2129 2131 2089 2145 2159
+ 0 199
= 2124 2161
refl 2122
law 2163
subst 2162 88 89 280 2164
subst 2125 2126 2089 2160 2165
mulS 75 0
law 2167
subst 2121 2122 2089 2166 2168
intro 2169
gen 2170
mp 2092 2119 2171
gen 2172
gen 2173
mp 93 2086 2174
intro 2175
* 181 8
= 2177 0
* 0 21
* 8 181
= 2180 0
* 0 20
+ 2182 70
* 8 108
+ 2184 1307
= 2185 0
+ 76 70
+ 924 1307
= 2188 926
spec 72 0 280
spec 71 8 2190
refl 2187
law 2192
subst 2189 70 65 2191 2193
+ 0 1307
= 2185 2195
spec 71 20 2190
refl 2183
law 2198
subst 2196 2182 76 2197 2199
subst 2186 2187 83 2194 2200
* 8 109
+ 2184 65
= 2202 2203
spec 80 0 280
spec 79 20 2205
spec 2204 8 2206
subst 2181 2183 83 2201 2207
* 181 0
* 0 181
= 2209 2210
spec 72 21 280
spec 2211 0 2212
subst 2178 2179 83 2208 2213
gen 2214
gen 2215
gen 2216
mp 87 2176 2217
intro 2218
* 20 1750
* 20 140
+ 75 2221
= 2220 2222
imp 78 2223
all 2224
* 8 2
+ 65 2099
= 2226 2227
ind 78
* 20 1354
= 2230 0
= 75 0
+ 65 1
+ 75 1
= 2234 2147
refl 2233
law 2236
subst 2235 1 2099 2114 2237
= 0 2234
add0 65
law 2240
subst 2239 2233 65 2241 2237
subst 2232 2233 2227 2238 2242
= 2230 76
refl 2226
law 2245
subst 2244 2 0 625 2246
subst 2231 65 2227 2243 2247
mp 2228 2229 2248
* 108 1764
= 2250 0
* 20 12
s 21
* 108 2253
= 2254 0
+ 74 20
* 108 21
+ 2257 108
= 2258 0
+ 77 20
+ 199 924
+ 2261 108
= 2262 0
+ 76 20
+ 75 2264
+ 924 108
+ 199 2266
+ 199 0
= 2267 2268
* 108 9
= 0 2270
mulS 20 0
law 2272
refl 2221
law 2274
subst 2271 2221 2264 2273 2275
refl 2265
law 2277
subst 2269 2264 2221 2276 2278
+ 2261 0
+ 199 926
= 2280 2281
+ 1305 8
+ 2283 0
+ 1305 11
= 2284 2285
all 2286
spec 26 75 280
spec 2287 76 2288
spec 2282 20 2289
subst 2263 2265 2222 2279 2290
= 2258 1377
refl 2256
law 2293
subst 2292 74 77 280 2294
subst 2259 2260 2222 2291 2295
mulS 20 11
law 2297
subst 2255 2256 2222 2296 2298
= 2250 2134
addS 8 0
law 2301
refl 2220
law 2303
subst 2300 1750 12 2302 2304
subst 2251 2252 2222 2299 2305
intro 2306
gen 2307
mp 2225 2249 2308
gen 2309
gen 2310
mp 81 2219 2311
intro 2312
* 140 8
= 2088 2314
imp 71 2315
all 2316
= 51 54
ind 71
= 2099 0
= 0 434
spec 55 0 280
refl 54
law 2323
subst 2321 54 1 2322 2324
subst 2320 1 54 2325 2104
mp 2318 2319 2326
= 2136 0
= 2132 0
+ 70 8
* 9 20
= 0 2331
spec 68 0 280
spec 67 8 2333
refl 2314
law 2335
subst 2332 2314 2330 2334 2336
= 2132 45
refl 2130
law 2339
subst 2338 65 70 280 2340
subst 2329 2330 2314 2337 2341
subst 2328 2130 2314 2342 2139
intro 2343
gen 2344
mp 2317 2327 2345
gen 2346
mp 73 2313 2347
intro 2348
* 9 140
+ 2088 140
= 2350 2351
imp 67 2352
all 2353
* 140 1
+ 51 1
= 2355 2356
ind 67
* 9 1
= 2359 0
+ 2099 1
= 0 2361
add0 51
law 2363
refl 2356
law 2365
subst 2362 2356 51 2364 2366
subst 680 51 2356 2367 2107
mul0 140
law 2369
subst 2360 1 2356 2368 2370
mp 2357 2358 2371
* 123 9
= 2373 0
+ 64 9
* 123 8
+ 2376 123
= 2377 0
+ 66 9
+ 75 8
+ 2380 123
= 2381 0
+ 66 8
s 2383
+ 2380 20
s 2385
= 2386 0
+ 2130 0
s 2388
+ 2132 8
s 2390
= 2391 0
+ 2130 140
+ 2132 9
= 2394 1752
refl 2393
law 2396
subst 2395 2130 2088 2142 2397
= 0 2394
addS 2130 0
law 2400
subst 2399 2393 2389 2401 2397
subst 2392 2393 2351 2398 2402
= 2386 140
+ 2380 0
+ 2147 8
= 2405 2406
+ 199 8
+ 2408 0
+ 2268 8
= 2409 2410
all 2411
spec 32 65 280
spec 2412 0 2413
spec 2407 8 2414
refl 2384
law 2416
subst 2404 2383 2388 2415 2417
subst 2387 2389 2351 2403 2418
addS 66 8
law 2420
subst 2382 2384 2351 2419 2421
= 2377 1756
refl 2375
law 2424
subst 2423 64 66 280 2425
subst 2378 2379 2351 2422 2426
mulS 9 0
law 2428
subst 2374 2375 2351 2427 2429
intro 2430
gen 2431
mp 2354 2372 2432
gen 2433
mp 69 2349 2434
intro 2435
* 57 140
= 2437 140
imp 62 2438
all 2439
* 57 1
= 2441 1
ind 62
mul0 57
law 2444
mp 2442 2443 2445
* 57 9
= 2447 0
+ 61 57
+ 620 57
= 2450 0
s 554
s 621
= 2453 0
s 61
s 620
= 2456 140
refl 2455
law 2458
subst 2457 61 0 280 2459
= 2453 140
add0 61
law 2462
refl 2452
law 2464
subst 2461 554 61 2463 2465
subst 2454 2455 140 2460 2466
addS 61 1
law 2468
subst 2451 2452 140 2467 2469
mulS 57 0
law 2471
subst 2448 2449 140 2470 2472
intro 2473
gen 2474
mp 2440 2446 2475
mp 63 2436 2476
intro 2477
* 8 57
= 2479 0
+ 51 0
+ 2099 8
= 2482 0
= 2482 16
refl 2481
law 2485
subst 2484 51 1 2104 2486
subst 2483 5 0 1331 2487
mulS 0 1
law 2489
subst 2480 2481 0 2488 2490
gen 2491
mp 60 2478 2492
intro 2493
* 1 140
= 2495 1
imp 55 2496
all 2497
* 1 1
= 2499 1
ind 55
mul0 1
law 2502
mp 2500 2501 2503
* 1 9
= 2505 0
+ 434 1
= 2507 0
add0 54
law 2509
subst 2508 54 1 280 2510
mulS 1 0
law 2512
subst 2506 645 1 2511 2513
intro 2514
gen 2515
mp 2498 2504 2516
mp 56 2494 2517
intro 2518
gen 2104
mp 53 2519 2520
intro 2521
= 109 28
= 108 20
imp 2523 2524
= 1502 11
= 208 8
imp 2526 2527
all 2528
spec 43 20 280
spec 2529 8 2530
spec 2525 0 2531
= 1492 0
= 1867 0
spec 17 8 1348
subst 2534 16 11 2535 280
subst 2533 45 11 2536 1910
mp 39 2532 2537
intro 2538
gen 2539
gen 2540
gen 2541
mp 50 2522 2542
intro 2543
+ 20 140
= 2545 1750
imp 2546 40
imp 41 2547
all 2548
= 1354 2
imp 2550 100
ind 41
subst 2072 2 0 625 280
subst 180 1354 0 2553 1773
intro 2554
mp 2551 2552 2555
= 1862 12
inj 28 11
law 2558
+ 108 9
= 2560 0
subst 2561 1750 12 2302 280
= 0 2560
addS 20 0
law 2564
refl 2545
law 2566
subst 2563 2545 1862 2565 2567
subst 1865 2545 12 2562 2568
mp 2557 2559 2569
mp 39 280 2570
intro 2571
intro 2572
gen 2573
mp 2549 2556 2574
gen 2575
gen 2576
mp 44 2544 2577
intro 2578
+ 108 21
= 2580 0
+ 181 8
= 2582 0
+ 1371 0
+ 1372 0
+ 20 109
= 2585 2586
spec 2016 20 2017
spec 2587 0 2588
= 2582 16
spec 1878 8 1879
refl 22
law 2592
subst 2590 21 1371 2591 2593
subst 2583 2584 34 2589 2594
= 0 2582
+ 181 0
+ 108 28
= 2597 2598
= 1992 1970
all 2600
spec 26 20 280
spec 2601 8 2602
spec 2599 0 2603
subst 2596 22 23 2604 2593
subst 2581 22 34 2595 2605
gen 2606
gen 2607
gen 2608
mp 38 2579 2609
intro 2610
+ 20 16
+ 1492 20
= 0 2613
spec 2601 0 2602
spec 2015 8 2615
refl 29
law 2617
subst 2614 29 2612 2616 2618
= 2580 109
refl 23
law 2621
subst 2620 11 16 1783 2622
subst 2581 2612 29 2619 2623
subst 2583 23 29 2624 2604
gen 2625
gen 2626
gen 2627
mp 33 2611 2628
intro 2629
+ 21 140
+ 20 1750
= 2631 2632
imp 24 2633
all 2634
+ 11 1
+ 8 2
= 2636 2637
ind 24
+ 21 1
= 2640 0
= 21 28
= 0 1354
refl 2
law 2644
subst 2643 2 0 625 2645
refl 11
law 2647
subst 2642 0 2 2646 2648
add0 11
law 2650
subst 2641 11 2637 2649 2651
mp 2638 2639 2652
+ 181 9
= 2654 0
s 22
s 2582
= 2657 0
s 23
s 2580
= 2660 0
+ 20 12
+ 108 2253
= 2663 109
= 0 1764
subst 2665 1750 12 2302 1831
refl 2662
law 2667
subst 2664 12 1750 2666 2668
= 0 2663
addS 20 11
law 2671
subst 2670 2662 2659 2672 2668
subst 2661 2662 2632 2669 2673
= 2657 140
refl 2656
law 2676
subst 2675 22 23 280 2677
subst 2658 2659 2632 2674 2678
addS 21 0
law 2680
subst 2655 2656 2632 2679 2681
intro 2682
gen 2683
mp 2635 2653 2684
gen 2685
gen 2686
mp 27 2630 2687
intro 2688
+ 140 8
= 1750 2690
imp 17 2691
all 2692
= 2 5
ind 17
+ 1 8
= 0 2696
refl 5
law 2698
subst 2697 5 0 1331 2699
subst 2070 0 5 2700 625
mp 2694 2695 2701
= 2253 0
s 16
+ 9 20
= 0 2705
spec 14 0 280
spec 13 8 2707
refl 2690
law 2709
subst 2706 2690 2704 2708 2710
= 2253 140
refl 12
law 2713
subst 2712 11 16 280 2714
subst 2703 2704 2690 2711 2715
subst 1765 12 2690 2716 2302
intro 2717
gen 2718
mp 2693 2702 2719
gen 2720
mp 19 2689 2721
intro 2722
+ 9 140
s 1750
= 2724 2725
imp 13 2726
all 2727
+ 140 1
= 2729 1353
ind 13
+ 9 1
= 2732 0
subst 1717 0 2 2646 1739
add0 140
law 2735
subst 2733 140 1353 2734 2736
mp 2730 2731 2737
+ 123 9
= 2739 0
s 10
s 1766
= 2742 0
s 12
s 2253
= 2745 140
refl 2744
law 2747
subst 2746 12 1750 2666 2748
= 2742 140
refl 2741
law 2751
subst 2750 10 12 280 2752
subst 2743 2744 2725 2749 2753
addS 9 0
law 2755
subst 2740 2741 2725 2754 2756
intro 2757
gen 2758
mp 2728 2738 2759
gen 2760
mp 15 2723 2761
intro 2762
+ 1 140
= 2764 140
imp 6 2765
all 2766
ind 6
add0 1
law 2769
mp 761 2768 2770
+ 1 9
= 2772 0
s 5
s 2696
= 2775 140
refl 2774
law 2777
subst 2776 5 0 280 2778
addS 1 0
law 2780
subst 2773 2774 140 2779 2781
intro 2782
gen 2783
mp 2767 2771 2784
mp 7 2763 2785
intro 2786
gen 625
mp 4 2787 2788"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + 0)) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + 0)) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) :=
  exportedNegative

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
