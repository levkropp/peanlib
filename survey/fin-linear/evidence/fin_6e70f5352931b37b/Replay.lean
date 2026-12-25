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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 4 2
z
+ 10 11
s 12
s 10
= 13 14
imp 9 15
all 16
all 17
all 18"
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
s 20
+ 111 0
= 112 9
imp 113 83
all 114
imp 115 83
imp 92 116
all 117
all 118
= 10 8
imp 120 83
all 121
imp 122 83
imp 123 83
all 124
= 0 1
imp 126 83
s 0
= 8 128
imp 129 83
all 130
imp 131 83
imp 127 132
all 133
imp 92 83
= 11 20
imp 136 83
all 137
imp 138 83
imp 135 139
all 140
all 141
imp 88 83
= 112 8
imp 144 83
all 145
imp 146 83
imp 143 147
imp 92 148
all 149
all 150
imp 139 88
imp 92 152
all 153
all 154
= 10 20
imp 156 83
all 157
imp 158 83
imp 135 159
all 160
all 161
imp 147 83
imp 163 139
all 164
all 165
= 96 8
= 20 0
+ 96 20
= 169 11
imp 168 170
imp 167 171
all 172
all 173
all 174
all 175
+ 54 0
= 128 177
all 178
* 1 20
+ 180 0
= 8 181
imp 88 182
all 183
all 184
all 185
v n6
v n5
+ 187 188
= 189 20
v n4
+ 191 96
= 192 8
* 187 0
+ 194 191
* 188 0
+ 196 96
+ 195 197
+ 70 8
= 198 199
imp 193 200
imp 190 201
all 202
all 203
all 204
all 205
all 206
all 207
all 208
+ 96 8
s 210
+ 211 0
+ 210 1
s 213
= 212 214
imp 215 83
all 216
imp 217 83
+ 214 0
= 219 211
imp 220 83
all 221
imp 222 83
+ 191 20
+ 224 1
s 225
+ 226 0
= 227 8
imp 228 83
all 229
imp 230 83
= 11 226
imp 232 83
all 233
imp 234 83
= 214 0
imp 235 236
imp 231 237
s 28
+ 28 1
s 240
hyp
spec 154 241 242
spec 238 239 243
s 211
+ 245 0
= 246 214
imp 247 83
all 248
imp 249 83
imp 250 83
s 224
s 252
+ 253 0
= 254 8
imp 255 83
all 256
imp 257 83
imp 258 83
= 11 252
imp 260 83
all 261
imp 262 83
imp 259 263
spec 165 239 242
spec 264 241 265
s 214
+ 267 0
= 268 214
imp 269 83
all 270
imp 271 83
spec 124 241 242
= 268 245
imp 274 83
all 275
imp 276 83
s 226
+ 278 0
= 279 253
imp 280 83
all 281
imp 282 83
= 279 8
imp 284 83
all 285
imp 286 83
imp 258 287
imp 283 288
+ 188 96
+ 290 1
s 291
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
s 239
s 241
spec 109 307 242
spec 305 306 308
spec 289 241 309
+ 307 1
= 311 306
spec 275 1 242
+ 267 1
= 314 0
* 1 8
* 54 20
s 54
+ 317 318
+ 316 319
+ 55 320
= 0 245
= 245 0
+ 54 239
+ 54 211
= 325 0
+ 180 54
+ 316 327
+ 51 328
+ 317 54
+ 316 330
+ 55 331
+ 329 332
+ 328 331
= 334 320
+ 1 54
= 336 54
* 1 96
+ 338 54
+ 180 339
* 54 96
+ 341 54
+ 180 342
+ 340 343
+ 341 318
+ 180 345
= 344 346
+ 51 340
+ 55 343
+ 348 349
+ 55 346
= 350 351
imp 347 352
imp 337 353
* 1 191
+ 355 54
+ 338 356
* 54 191
+ 358 54
+ 338 359
+ 357 360
= 361 8
+ 51 357
+ 55 360
+ 363 364
+ 55 8
= 365 366
imp 362 367
imp 337 368
all 369
= 336 20
* 1 188
+ 372 54
+ 355 373
* 54 188
+ 375 54
+ 355 376
+ 374 377
= 378 8
+ 51 374
+ 55 377
+ 380 381
= 382 199
imp 379 383
imp 371 384
all 385
all 386
* 1 187
+ 388 54
+ 372 389
+ 390 96
= 391 8
+ 51 390
+ 55 96
+ 393 394
= 395 199
imp 392 396
imp 371 397
all 398
all 399
all 400
+ 51 191
+ 402 394
= 403 199
imp 193 404
imp 371 405
all 406
all 407
all 408
all 409
+ 1 188
= 411 20
+ 402 197
= 413 199
imp 193 414
imp 412 415
all 416
all 417
all 418
all 419
all 420
spec 208 1 242
spec 421 54 422
spec 410 328 423
spec 401 331 424
spec 387 54 425
spec 370 320 426
spec 354 0 427
spec 6 54 242
mp 337 428 429
+ 327 330
= 431 319
+ 1 1
= 433 1
+ 339 342
= 435 345
+ 51 339
+ 51 342
+ 437 438
+ 51 345
= 439 440
imp 436 441
imp 434 442
+ 356 359
= 444 8
+ 51 356
+ 51 359
+ 446 447
+ 51 8
= 448 449
imp 445 450
imp 434 451
all 452
= 433 20
+ 373 376
= 455 8
+ 51 373
+ 51 376
+ 457 458
= 459 199
imp 456 460
imp 454 461
all 462
all 463
+ 389 96
= 465 8
+ 51 389
+ 51 96
+ 467 468
= 469 199
imp 466 470
imp 454 471
all 472
all 473
all 474
+ 402 468
= 476 199
imp 193 477
imp 454 478
all 479
all 480
all 481
all 482
spec 421 1 422
spec 483 327 484
spec 475 330 485
spec 464 1 486
spec 453 319 487
spec 443 8 488
spec 3 1 242
mp 434 489 490
+ 54 54
= 492 318
+ 51 54
+ 55 54
+ 494 495
+ 55 318
= 496 497
imp 493 498
imp 337 499
= 492 8
= 496 366
imp 501 502
imp 337 503
all 504
= 496 199
imp 501 506
imp 371 507
all 508
all 509
+ 54 96
= 511 8
+ 494 394
= 513 199
imp 512 514
imp 371 515
all 516
all 517
all 518
spec 410 54 423
spec 519 54 520
spec 510 54 521
spec 505 318 522
spec 500 20 523
mp 337 524 429
= 492 0
+ 54 1
s 527
= 528 128
spec 3 54 242
refl 528
law 531
subst 529 527 54 530 532
addS 54 1
law 534
subst 526 528 318 533 535
mp 493 525 536
mp 432 491 537
mp 335 430 538
= 239 332
= 54 329
+ 316 340
= 54 542
= 211 0
+ 542 0
= 325 545
imp 544 546
imp 543 547
= 54 8
= 252 0
+ 54 252
= 551 11
imp 550 552
imp 549 553
all 554
+ 54 20
= 556 11
imp 168 557
imp 549 558
all 559
all 560
spec 175 54 242
spec 561 239 562
spec 555 329 563
spec 548 332 564
= 54 328
= 54 0
+ 316 0
= 54 568
imp 567 569
spec 185 0 242
spec 184 54 571
spec 570 328 572
= 54 327
= 54 181
imp 567 575
+ 338 0
= 8 577
imp 88 578
all 579
spec 185 8 242
spec 580 54 581
spec 576 327 582
= 54 54
= 54 577
imp 567 585
+ 355 0
= 8 587
imp 88 588
all 589
spec 185 20 242
spec 590 54 591
spec 586 54 592
refl 54
law 594
mp 584 593 595
mp 574 583 596
mp 566 573 597
mp 541 565 598
+ 54 28
+ 54 210
= 601 0
+ 317 1
+ 316 603
+ 55 604
+ 329 605
+ 328 604
= 607 331
+ 341 1
+ 180 609
+ 340 610
= 611 343
+ 55 610
+ 348 613
= 614 349
imp 612 615
imp 337 616
+ 358 1
+ 338 618
+ 357 619
= 620 8
+ 55 619
+ 363 622
= 623 366
imp 621 624
imp 337 625
all 626
+ 375 1
+ 355 628
+ 374 629
= 630 8
+ 55 629
+ 380 632
= 633 199
imp 631 634
imp 371 635
all 636
all 637
spec 401 604 424
spec 638 54 639
spec 627 331 640
spec 617 0 641
mp 337 642 429
+ 327 603
= 644 330
+ 339 609
= 646 342
+ 51 609
+ 437 648
= 649 438
imp 647 650
imp 434 651
+ 356 618
= 653 8
+ 51 618
+ 446 655
= 656 449
imp 654 657
imp 434 658
all 659
+ 373 628
= 661 8
+ 51 628
+ 457 663
= 664 199
imp 662 665
imp 454 666
all 667
all 668
spec 475 603 485
spec 669 1 670
spec 660 330 671
spec 652 8 672
mp 434 673 490
= 527 54
+ 55 1
+ 494 676
= 677 495
imp 675 678
imp 337 679
= 527 8
= 677 366
imp 681 682
imp 337 683
all 684
= 677 199
imp 681 686
imp 371 687
all 688
all 689
spec 519 1 520
spec 690 54 691
spec 685 54 692
spec 680 20 693
mp 337 694 429
mp 675 695 530
mp 645 674 696
mp 608 643 697
= 28 605
= 210 0
= 601 545
imp 700 701
imp 543 702
= 224 0
+ 54 224
= 705 11
imp 704 706
imp 549 707
all 708
spec 561 28 562
spec 709 329 710
spec 703 605 711
mp 541 712 598
+ 51 604
+ 180 1
+ 316 715
+ 55 716
+ 714 717
+ 604 716
= 719 604
+ 338 1
+ 180 721
+ 610 722
= 723 610
+ 51 610
+ 55 722
+ 725 726
= 727 613
imp 724 728
imp 337 729
+ 355 1
+ 338 731
+ 619 732
= 733 8
+ 51 619
+ 55 732
+ 735 736
= 737 366
imp 734 738
imp 337 739
all 740
+ 372 1
+ 355 742
+ 629 743
= 744 8
+ 51 629
+ 55 743
+ 746 747
= 748 199
imp 745 749
imp 371 750
all 751
all 752
* 54 187
+ 754 1
+ 372 755
+ 756 96
= 757 8
+ 51 756
+ 759 394
= 760 199
imp 758 761
imp 371 762
all 763
all 764
all 765
spec 410 604 423
spec 766 716 767
spec 753 54 768
spec 741 604 769
spec 730 0 770
mp 337 771 429
+ 603 715
= 773 603
+ 609 721
= 775 609
+ 51 721
+ 648 777
= 778 648
imp 776 779
imp 434 780
+ 618 731
= 782 8
+ 51 731
+ 655 784
= 785 449
imp 783 786
imp 434 787
all 788
+ 628 742
= 790 8
+ 51 742
+ 663 792
= 793 199
imp 791 794
imp 454 795
all 796
all 797
+ 755 96
= 799 8
+ 51 755
+ 801 468
= 802 199
imp 800 803
imp 454 804
all 805
all 806
all 807
spec 483 603 484
spec 808 715 809
spec 798 1 810
spec 789 603 811
spec 781 8 812
mp 434 813 490
+ 51 1
+ 676 815
= 816 676
imp 434 817
imp 675 818
= 433 8
= 816 366
imp 820 821
imp 675 822
all 823
= 527 20
= 816 199
imp 820 826
imp 825 827
all 828
all 829
+ 1 96
= 831 8
+ 676 468
= 833 199
imp 832 834
imp 825 835
all 836
all 837
all 838
+ 55 191
+ 840 468
= 841 199
imp 193 842
imp 825 843
all 844
all 845
all 846
all 847
+ 54 188
= 849 20
+ 840 197
= 851 199
imp 193 852
imp 850 853
all 854
all 855
all 856
all 857
all 858
spec 208 54 242
spec 859 1 860
spec 848 1 861
spec 839 1 862
spec 830 54 863
spec 824 1 864
spec 819 20 865
mp 675 866 530
mp 434 867 490
mp 774 814 868
mp 720 772 869
= 0 717
= 20 714
+ 316 610
= 96 873
+ 873 0
= 210 875
imp 88 876
imp 874 877
= 191 8
= 224 11
imp 168 880
imp 879 881
all 882
= 188 8
+ 188 20
= 885 11
imp 168 886
imp 884 887
all 888
all 889
spec 175 20 242
spec 890 0 891
spec 883 714 892
spec 878 717 893
= 0 873
= 873 0
+ 1 20
spec 6 20 242
+ 1 604
+ 1 610
= 900 5
= 610 0
+ 1 603
+ 1 609
= 904 5
= 609 0
+ 20 1
add0 20
law 908
= 609 2
spec 56 20 242
refl 603
law 912
subst 910 317 20 911 913
subst 906 907 20 909 914
refl 903
law 916
subst 905 603 20 915 917
+ 0 609
= 610 919
spec 52 8 242
refl 604
law 922
subst 920 316 1 921 923
subst 902 903 897 918 924
subst 902 897 20 898 925
refl 899
law 927
subst 901 604 20 926 928
+ 0 610
= 873 930
spec 52 0 242
refl 714
law 933
subst 931 51 1 932 934
subst 896 899 897 929 935
subst 896 897 20 898 936
subst 895 714 20 937 934
mp 872 894 938
* 54 8
+ 940 722
= 0 941
= 941 0
add0 0
law 944
+ 0 716
+ 8 722
= 947 11
= 722 0
add0 1
law 950
+ 1 715
+ 1 721
= 953 5
= 721 0
= 721 2
spec 52 20 242
refl 715
law 958
subst 956 180 1 957 959
subst 955 433 1 951 960
refl 952
law 962
subst 954 715 1 961 963
+ 0 721
= 722 965
refl 716
law 967
subst 966 316 1 921 968
subst 949 952 433 964 969
subst 949 433 1 951 970
refl 946
law 972
subst 948 716 1 971 973
+ 0 722
= 941 975
spec 56 0 242
refl 717
law 978
subst 976 55 0 977 979
subst 943 946 2 974 980
subst 943 2 0 945 981
subst 942 717 0 982 979
mp 871 939 983
subst 700 718 605 870 984
mp 699 713 985
subst 602 606 332 698 986
spec 178 28 242
subst 544 600 332 987 988
mp 540 599 989
subst 326 333 321 539 990
spec 178 239 242
subst 323 324 321 991 992
refl 306
law 994
subst 322 306 321 993 995
+ 51 716
+ 321 997
+ 320 716
= 999 320
+ 346 722
= 1001 346
+ 51 722
+ 351 1003
= 1004 351
imp 1002 1005
imp 675 1006
+ 358 318
+ 338 1008
+ 1009 732
= 1010 8
+ 55 1009
+ 51 732
+ 1012 1013
= 1014 366
imp 1011 1015
imp 675 1016
all 1017
+ 375 318
+ 355 1019
+ 1020 743
= 1021 8
+ 55 1020
+ 51 743
+ 1023 1024
= 1025 199
imp 1022 1026
imp 825 1027
all 1028
all 1029
+ 754 318
+ 372 1031
+ 1032 96
= 1033 8
+ 55 1032
+ 1035 468
= 1036 199
imp 1034 1037
imp 825 1038
all 1039
all 1040
all 1041
spec 848 320 861
spec 1042 716 1043
spec 1030 54 1044
spec 1018 320 1045
spec 1007 0 1046
mp 675 1047 530
+ 319 715
= 1049 319
+ 345 721
= 1051 345
+ 440 777
= 1053 440
imp 1052 1054
imp 434 1055
+ 1008 731
= 1057 8
+ 51 1008
+ 1059 784
= 1060 449
imp 1058 1061
imp 434 1062
all 1063
+ 1019 742
= 1065 8
+ 51 1019
+ 1067 792
= 1068 199
imp 1066 1069
imp 454 1070
all 1071
all 1072
+ 1031 96
= 1074 8
+ 51 1031
+ 1076 468
= 1077 199
imp 1075 1078
imp 454 1079
all 1080
all 1081
all 1082
spec 483 319 484
spec 1083 715 1084
spec 1073 1 1085
spec 1064 319 1086
spec 1056 8 1087
mp 434 1088 490
+ 318 1
= 1090 318
+ 497 815
= 1092 497
imp 1091 1093
imp 675 1094
= 1090 8
= 1092 366
imp 1096 1097
imp 675 1098
all 1099
= 1092 199
imp 1096 1101
imp 825 1102
all 1103
all 1104
+ 318 96
= 1106 8
+ 497 468
= 1108 199
imp 1107 1109
imp 825 1110
all 1111
all 1112
all 1113
spec 848 318 861
spec 1114 1 1115
spec 1105 54 1116
spec 1100 318 1117
spec 1095 20 1118
mp 675 1119 530
spec 3 318 242
mp 1091 1120 1121
mp 1050 1089 1122
mp 1000 1048 1123
= 1 997
= 307 321
+ 940 346
= 267 1127
= 1 0
+ 1127 0
= 314 1130
imp 1129 1131
imp 1128 1132
= 278 8
+ 278 1
= 1135 11
imp 1129 1136
imp 1134 1137
all 1138
= 293 8
+ 293 20
= 1141 11
imp 168 1142
imp 1140 1143
all 1144
all 1145
spec 175 307 242
spec 1146 1 1147
spec 1139 321 1148
spec 1133 997 1149
= 267 0
+ 54 241
+ 54 214
= 1153 0
= 241 332
= 1153 545
imp 236 1156
imp 543 1157
= 226 0
+ 54 226
= 1160 11
imp 1159 1161
imp 549 1162
all 1163
spec 561 241 562
spec 1164 329 1165
spec 1158 332 1166
mp 541 1167 598
+ 54 240
+ 54 213
= 1170 0
= 240 605
= 213 0
= 1170 545
imp 1173 1174
imp 543 1175
= 225 0
+ 54 225
= 1178 11
imp 1177 1179
imp 549 1180
all 1181
spec 561 240 562
spec 1182 329 1183
spec 1176 605 1184
mp 541 1185 598
+ 605 997
+ 613 1003
= 1188 613
imp 724 1189
imp 675 1190
+ 622 1013
= 1192 366
imp 734 1193
imp 675 1194
all 1195
+ 632 1024
= 1197 199
imp 745 1198
imp 825 1199
all 1200
all 1201
+ 55 756
+ 1203 468
= 1204 199
imp 758 1205
imp 825 1206
all 1207
all 1208
all 1209
spec 848 604 861
spec 1210 716 1211
spec 1202 54 1212
spec 1196 604 1213
spec 1191 0 1214
mp 675 1215 530
mp 720 1216 869
+ 940 610
= 210 1218
+ 1218 0
= 213 1220
imp 1129 1221
imp 1219 1222
= 224 8
= 225 11
imp 1129 1225
imp 1224 1226
all 1227
= 290 8
+ 290 20
= 1230 11
imp 168 1231
imp 1229 1232
all 1233
all 1234
spec 175 28 242
spec 1235 1 1236
spec 1228 605 1237
spec 1223 997 1238
mp 699 1239 985
= 1 716
= 1 568
imp 1129 1242
spec 184 1 571
spec 1243 716 1244
= 1 715
= 1 181
imp 1129 1247
spec 580 1 581
spec 1248 715 1249
= 1 1
= 1 577
imp 1129 1252
spec 590 1 591
spec 1253 1 1254
refl 1
law 1256
mp 1251 1255 1257
mp 1246 1250 1258
mp 1241 1245 1259
mp 1125 1240 1260
subst 1173 1187 605 1217 1261
mp 1172 1186 1262
subst 1171 606 332 698 1263
spec 178 240 242
subst 236 1169 332 1264 1265
mp 1155 1168 1266
subst 1154 333 321 539 1267
spec 178 241 242
subst 1151 1152 321 1268 1269
mp 1126 1150 1270
mp 1125 1271 1260
subst 315 998 321 1124 1272
subst 315 321 306 996 1273
mp 312 313 1274
intro 1275
mp 277 310 1276
mp 250 1277 242
mp 272 273 1278
intro 1279
mp 251 266 1280
mp 223 244 1281
= 268 211
imp 1283 83
all 1284
imp 1285 83
imp 1286 83
imp 287 83
imp 1288 235
spec 165 241 242
spec 1289 239 1290
= 246 211
imp 1292 83
all 1293
imp 1294 83
spec 124 239 242
= 246 267
imp 1297 83
all 1298
imp 1299 83
= 254 278
imp 1301 83
all 1302
imp 1303 83
imp 287 258
imp 1304 1305
s 290
s 1307
+ 1308 0
= 1309 20
imp 1310 83
all 1311
imp 1312 83
= 1309 8
imp 1314 83
all 1315
imp 1316 83
imp 92 1317
imp 1313 1318
all 1319
spec 109 306 242
spec 1320 307 1321
spec 1306 239 1322
+ 306 1
= 1324 307
spec 1298 1 242
+ 245 1
= 1327 0
= 0 267
refl 307
law 1330
subst 1329 307 321 1270 1331
= 306 321
= 245 1127
= 1327 1130
imp 1129 1335
imp 1334 1336
= 253 8
+ 253 1
= 1339 11
imp 1129 1340
imp 1338 1341
all 1342
= 1308 8
+ 1308 20
= 1345 11
imp 168 1346
imp 1344 1347
all 1348
all 1349
spec 175 306 242
spec 1350 1 1351
spec 1343 321 1352
spec 1337 997 1353
mp 1333 1354 993
mp 1125 1355 1260
subst 1328 998 321 1124 1356
subst 1328 321 307 1332 1357
mp 1325 1326 1358
intro 1359
mp 1300 1323 1360
mp 1286 1361 242
mp 1295 1296 1362
intro 1363
mp 1287 1291 1364
mp 218 1282 1365
intro 1366
gen 1367
gen 1368
gen 1369
intro 1370
v n7
* 1372 8
+ 1373 188
* 187 8
+ 1375 191
+ 1374 1376
= 1377 0
* 189 0
+ 1379 192
+ 1372 187
* 1381 8
+ 188 191
+ 1382 1383
= 1384 0
+ 70 192
* 96 8
+ 1387 1383
+ 1387 0
= 1388 1389
refl 1386
law 1391
subst 1390 192 8 242 1392
+ 64 1383
= 1384 1394
refl 1380
law 1396
subst 1395 189 20 242 1397
subst 1385 1386 199 1393 1398
* 0 188
* 0 187
+ 96 191
+ 1401 1402
+ 1400 1403
= 0 1384
+ 1400 1401
+ 1406 1402
* 8 187
* 8 1372
+ 1408 1409
+ 1410 0
+ 1409 0
+ 1408 1412
= 1411 1413
* 20 1372
+ 1415 8
+ 1416 0
+ 1415 11
= 1417 1418
all 1419
spec 26 1400 242
spec 1420 1401 1421
spec 1414 1402 1422
+ 1406 192
+ 1410 1383
= 1425 1411
+ 188 0
+ 0 188
= 1427 1428
spec 18 191 242
spec 1429 96 1430
refl 1424
law 1432
subst 1426 192 1402 1431 1433
+ 0 1383
= 1384 1435
= 1382 0
+ 188 187
* 1438 0
+ 187 1372
* 1440 8
= 1441 0
+ 196 194
+ 1375 1373
= 1444 0
+ 1400 194
+ 1408 1373
+ 1408 0
= 1447 1448
* 1372 0
* 0 1372
= 1450 1451
spec 66 187 242
spec 1452 0 1453
refl 1446
law 1455
subst 1449 194 1401 1454 1456
+ 0 1373
= 1444 1458
= 194 1401
spec 66 188 242
spec 1460 0 1461
refl 1443
law 1463
subst 1459 196 1400 1462 1464
subst 1445 1446 1406 1457 1465
* 1440 0
+ 194 1450
= 1467 1468
+ 1372 8
* 1470 0
+ 1450 59
= 1471 1472
all 1473
spec 80 188 242
spec 1474 187 1475
spec 1469 0 1476
subst 1442 1443 1406 1466 1477
= 1382 64
+ 1372 0
+ 0 1372
= 1480 1481
spec 18 187 242
spec 1482 188 1483
refl 1379
law 1485
subst 1479 189 1438 1484 1486
subst 1437 1439 1406 1478 1487
subst 1436 1379 1406 1488 1397
subst 1385 1424 1407 1434 1489
subst 1385 1407 1404 1423 1490
subst 1405 1380 1404 1491 1397
+ 1401 191
+ 1400 96
+ 1493 1494
+ 1409 188
+ 1408 191
+ 1496 1497
= 1498 0
+ 1400 1402
+ 1401 1500
+ 1409 1448
= 1502 1413
v n8
* 20 1504
+ 1505 11
+ 1505 0
+ 8 1507
= 1506 1508
all 1509
spec 37 1401 242
spec 1510 1400 1511
spec 1503 1402 1512
+ 191 1494
+ 1401 1514
+ 188 1497
+ 1409 1516
= 1517 1412
= 1516 0
+ 1400 192
+ 1408 1383
= 1521 1448
refl 1520
law 1523
subst 1522 192 1402 1431 1524
+ 188 1448
+ 1408 1427
= 1526 1527
+ 187 11
+ 187 0
+ 8 1530
= 1529 1531
all 1532
spec 37 191 242
spec 1533 1400 1534
spec 1528 96 1535
subst 1519 1520 1500 1525 1536
refl 1515
law 1538
subst 1518 1514 1500 1537 1539
+ 1496 0
+ 1409 1427
= 1541 1542
+ 1505 8
+ 1544 0
= 1545 1506
all 1546
spec 26 1401 242
spec 1547 191 1548
spec 1543 1494 1549
subst 1499 1515 1501 1540 1550
subst 1499 1501 1404 1513 1551
+ 1493 197
+ 1496 1376
= 1554 1541
+ 0 191
= 1376 1556
refl 197
law 1558
subst 1557 196 1400 1462 1559
refl 1553
law 1561
subst 1555 197 1494 1560 1562
+ 0 1376
= 1377 1564
= 1374 1428
refl 195
law 1567
subst 1566 194 1401 1454 1568
refl 198
law 1570
subst 1565 195 1493 1569 1571
subst 1378 1553 1495 1563 1572
subst 1378 1495 1404 1552 1573
subst 1378 1404 1380 1492 1574
subst 1378 1380 199 1399 1575
intro 1576
intro 1577
gen 1578
gen 1579
gen 1580
gen 1581
gen 1582
gen 1583
gen 1584
mp 209 1371 1585
intro 1586
+ 338 8
= 0 1588
= 1588 0
spec 6 0 242
= 1588 16
refl 181
law 1593
subst 1592 180 1 957 1594
subst 1590 5 0 1591 1595
subst 1589 181 0 1596 1594
subst 168 0 181 1597 242
intro 1598
gen 1599
gen 1600
gen 1601
mp 186 1587 1602
intro 1603
= 9 0
+ 0 54
spec 18 0 242
spec 17 54 1607
+ 8 54
= 0 1609
= 1609 0
s 2
+ 8 1
s 1613
= 1614 128
refl 1612
law 1616
subst 1615 2 0 945 1617
addS 0 1
law 1619
subst 1611 1612 128 1618 1620
refl 1606
law 1622
subst 1610 1606 128 1621 1623
subst 1605 1606 177 1608 1624
gen 1625
mp 179 1604 1626
intro 1627
= 192 0
+ 8 20
+ 20 96
= 1631 28
refl 1630
law 1633
subst 1632 20 0 242 1634
+ 0 96
= 192 1636
refl 169
law 1638
subst 1637 96 8 242 1639
subst 1629 1630 11 1635 1640
intro 1641
intro 1642
gen 1643
gen 1644
gen 1645
gen 1646
mp 176 1628 1647
intro 1648
imp 139 83
spec 161 0 242
spec 160 8 1651
mp 1650 1652 242
mp 147 242 1653
intro 1654
dne 1655
intro 1656
gen 1657
gen 1658
mp 166 1649 1659
intro 1660
= 0 8
imp 1662 83
spec 150 0 242
spec 149 8 1664
imp 105 83
= 11 96
imp 1667 83
all 1668
imp 1669 83
imp 1666 1670
spec 141 8 242
spec 1671 0 1672
mp 135 1673 242
mp 139 1665 1674
imp 168 105
spec 94 8 242
spec 1676 0 1677
refl 0
law 1679
subst 1662 0 8 242 1680
mp 88 1678 1681
mp 92 242 1682
intro 1683
mp 1663 1675 1684
intro 1685
gen 1686
gen 1687
mp 162 1661 1688
intro 1689
= 112 20
imp 1691 83
all 1692
imp 1693 83
spec 124 8 242
s 96
+ 1696 0
= 1697 20
imp 1698 83
all 1699
imp 1700 83
= 1697 8
imp 1702 83
all 1703
imp 1704 83
imp 92 1705
imp 1701 1706
s 191
+ 1708 0
= 1709 20
imp 1710 83
all 1711
imp 1712 83
= 1709 8
imp 1714 83
all 1715
imp 1716 83
imp 92 1717
imp 1713 1718
all 1719
spec 109 9 242
spec 1720 0 1721
spec 1707 8 1722
imp 168 83
imp 1724 1705
imp 105 1725
spec 150 8 242
spec 1726 0 1727
mp 92 1728 242
mp 143 1729 242
mp 147 1723 1730
mp 139 1731 242
mp 1694 1695 1732
intro 1733
dne 1734
intro 1735
intro 1736
gen 1737
gen 1738
mp 155 1690 1739
intro 1740
spec 133 0 242
mp 127 1742 242
= 1709 96
imp 1744 83
all 1745
imp 1746 83
spec 1745 0 242
+ 1708 8
= 1749 0
= 0 96
= 0 224
refl 210
law 1753
subst 1752 210 20 242 1754
refl 20
law 1756
subst 1751 20 210 1755 1757
+ 191 0
= 1749 1759
= 0 20
refl 8
law 1762
subst 1761 8 128 242 1763
+ 54 1636
+ 96 128
+ 191 9
= 0 1767
= 1767 0
+ 96 177
+ 54 8
+ 191 1771
= 1772 0
+ 54 97
+ 191 8
+ 54 1775
= 1776 177
= 1759 1556
spec 18 96 242
spec 1778 0 1779
refl 1774
law 1781
subst 1777 97 1636 1780 1782
+ 191 177
+ 54 1759
= 1784 1785
+ 188 11
+ 8 1427
= 1787 1788
all 1789
spec 37 96 242
spec 1790 54 1791
spec 1786 0 1792
subst 1773 1774 1765 1783 1793
= 1767 1759
refl 1766
law 1796
subst 1795 128 177 1625 1797
subst 1769 1770 1765 1794 1798
subst 1768 1766 1765 1799 1797
+ 511 0
+ 54 191
+ 1802 8
= 1803 0
+ 1802 0
= 1805 1785
+ 1771 0
+ 54 11
= 1807 1808
all 1809
spec 26 54 242
spec 1810 96 1811
spec 1806 0 1812
subst 1804 1774 1765 1783 1813
= 1749 16
= 1708 0
+ 96 54
spec 1778 54 1779
+ 191 54
= 0 1819
= 1819 0
+ 96 1
s 1822
+ 191 1
s 1824
= 1825 128
add0 96
law 1827
refl 1823
law 1829
subst 1826 1822 96 1828 1830
addS 96 1
law 1832
subst 1821 1823 1696 1831 1833
refl 1817
law 1835
subst 1820 1817 1696 1834 1836
subst 1816 1817 511 1818 1837
refl 1697
law 1839
subst 1815 1696 511 1838 1840
subst 1750 1801 1765 1814 1841
subst 1750 1765 1766 1800 1842
subst 1760 128 8 1764 1843
subst 1750 210 20 1758 1844
mp 1698 1748 1845
intro 1846
mp 1747 242 1847
intro 1848
gen 1849
mp 131 1743 1850
intro 1851
dne 1852
mp 1701 242 1853
intro 1854
= 96 0
= 96 97
subst 1662 0 1 242 1680
= 0 1822
refl 907
law 1860
subst 1859 907 20 909 1861
subst 1857 1 0 1858 1862
subst 1856 28 8 242 1863
mp 40 242 1864
intro 1865
dne 1866
mp 1701 242 1867
intro 1868
mp 127 1855 1869
intro 1870
dne 1871
mp 1701 242 1872
intro 1873
gen 1874
mp 91 242 1875
intro 1876
dne 1877
intro 1878
intro 1879
gen 1880
gen 1881
mp 151 1741 1882
intro 1883
= 11 111
imp 1885 83
all 1886
imp 1887 83
imp 163 1888
all 1889
imp 141 1890
all 1891
imp 86 83
= 11 1
imp 1894 83
all 1895
imp 1896 83
imp 1893 1897
all 1898
ind 141
spec 86 0 242
mp 86 242 1901
intro 1902
dne 1903
intro 1904
gen 1905
mp 1899 1900 1906
= 28 1696
imp 1908 83
all 1909
imp 1910 83
= 11 1708
imp 1912 83
all 1913
imp 1914 83
spec 118 0 242
spec 117 20 1916
= 1759 8
imp 1918 83
all 1919
imp 1920 83
imp 1921 83
= 11 191
imp 1923 83
all 1924
imp 1925 83
imp 1922 1926
spec 1927 0 242
= 1709 9
imp 1929 83
all 1930
imp 1931 83
imp 1921 1932
spec 118 20 242
spec 1933 0 1934
mp 105 1935 242
subst 1717 128 8 1764 1936
mp 1701 242 1937
intro 1938
mp 1666 1928 1939
mp 1670 1917 1940
subst 1915 128 8 1764 1941
mp 1911 242 1942
intro 1943
gen 1944
mp 131 1743 1945
intro 1946
dne 1947
mp 1888 242 1948
intro 1949
= 11 1696
imp 1951 83
all 1952
imp 1953 83
spec 86 9 242
subst 1954 1 0 1858 1955
mp 1888 242 1956
intro 1957
mp 127 1950 1958
intro 1959
dne 1960
intro 1961
gen 1962
intro 1963
gen 1964
mp 1892 1907 1965
mp 142 1884 1966
intro 1967
= 128 1
imp 1969 83
= 9 128
imp 1971 83
all 1972
imp 1973 83
imp 1970 1974
imp 133 1975
all 1976
imp 1251 83
= 1 128
imp 1979 83
all 1980
imp 1981 83
imp 1978 1982
ind 133
mp 1251 242 1257
intro 1985
dne 1986
intro 1987
mp 1983 1984 1988
= 128 128
spec 1972 0 242
refl 128
law 1992
mp 1990 1991 1993
intro 1994
intro 1995
intro 1996
gen 1997
mp 1977 1989 1998
mp 134 1968 1999
intro 2000
nz 0
law 2002
+ 8 128
= 2004 1613
+ 0 9
= 2006 2
= 9 1
imp 2007 2008
+ 0 111
= 2010 16
= 111 8
imp 2011 2012
all 2013
spec 49 128 242
spec 2014 1 2015
spec 2009 8 2016
+ 20 9
= 2018 0
+ 111 8
= 2020 0
= 0 907
add0 8
law 2023
refl 1613
law 2025
subst 2022 1613 8 2024 2026
subst 2021 8 1613 2027 242
+ 54 16
= 0 2020
+ 556 8
= 2031 0
+ 54 21
= 2033 177
= 28 45
spec 18 8 242
spec 2035 0 2036
refl 1808
law 2038
subst 2034 11 16 2037 2039
+ 556 0
= 2041 600
spec 1810 8 1811
spec 2042 0 2043
subst 2032 1808 2029 2040 2044
= 2020 16
= 111 0
spec 2035 54 2036
+ 20 54
= 0 2049
= 2049 0
s 907
= 2052 128
refl 1614
law 2054
subst 2053 1613 8 2024 2055
addS 8 1
law 2057
subst 2051 1614 9 2056 2058
refl 1609
law 2060
subst 2050 1609 9 2059 2061
subst 2047 1609 1771 2048 2062
refl 10
law 2064
subst 2046 9 1771 2063 2065
subst 2021 1807 2029 2045 2066
subst 2030 10 2029 2067 2065
+ 8 177
+ 20 1771
= 2070 0
+ 20 177
= 2072 600
+ 96 11
+ 8 97
= 2074 2075
all 2076
spec 37 8 242
spec 2077 54 2078
spec 2073 0 2079
subst 2071 1808 2029 2040 2080
= 2018 28
refl 2004
law 2083
subst 2082 128 177 1625 2084
subst 2019 2069 2029 2081 2085
subst 2019 2029 10 2068 2086
subst 2019 10 1613 2028 2087
mp 2005 2017 2088
mp 1969 2003 2089
mp 83 242 2090
intro 2091
gen 2092
mp 122 242 2093
intro 2094
dne 2095
intro 2096
gen 2097
mp 125 2001 2098
intro 2099
= 1697 111
imp 2101 83
all 2102
imp 2103 83
spec 2102 0 242
+ 1696 8
= 2106 128
= 0 210
refl 28
law 2109
subst 2108 28 8 242 2110
subst 1761 8 28 2111 1763
= 2106 0
+ 54 45
= 0 211
+ 45 54
+ 8 96
+ 2117 54
= 2118 0
+ 0 556
= 2069 1808
spec 37 0 242
spec 36 54 2122
spec 2121 20 2123
+ 0 2049
+ 8 1817
= 2126 11
= 97 1636
spec 18 20 242
spec 2128 54 2129
refl 2125
law 2131
subst 2127 2049 556 2130 2132
+ 2117 0
= 2134 2075
spec 26 0 242
spec 25 20 2136
spec 2135 54 2137
subst 2119 2125 2120 2133 2138
subst 2119 2120 2114 2124 2139
s 45
= 0 2118
+ 45 1
s 2143
+ 2117 1
s 2145
= 2146 128
add0 45
law 2148
refl 2144
law 2150
subst 2147 2143 45 2149 2151
addS 45 1
law 2153
subst 2119 2144 2141 2152 2154
refl 2116
law 2156
subst 2142 2116 2141 2155 2157
= 211 128
spec 2128 0 2129
refl 239
law 2161
subst 2159 28 45 2160 2162
subst 544 2141 2116 2158 2163
subst 544 2116 2114 2140 2164
subst 2115 239 2114 2165 2162
+ 511 8
= 2167 0
= 601 177
refl 600
law 2170
subst 2169 28 45 2160 2171
= 1801 1774
spec 1810 20 1811
spec 2173 0 2174
subst 2168 600 2114 2172 2175
= 2106 16
= 1696 0
= 0 1817
= 1817 0
= 1823 128
refl 2052
law 2182
subst 2181 907 20 909 2183
addS 20 1
law 2185
subst 2180 2052 111 2184 2186
refl 2049
law 2188
subst 2179 2049 111 2187 2189
subst 2178 2049 556 2130 2190
refl 112
law 2192
subst 2177 111 556 2191 2193
subst 2113 2041 2114 2176 2194
subst 2113 2114 239 2166 2195
subst 2107 28 8 2112 2196
mp 113 2105 2197
intro 2198
mp 2104 242 2199
intro 2200
gen 2201
mp 91 242 2202
intro 2203
dne 2204
intro 2205
gen 2206
gen 2207
mp 119 2100 2208
intro 2209
= 1759 20
imp 2211 83
all 2212
imp 2213 83
= 1427 96
imp 2215 83
all 2216
imp 2217 83
+ 191 11
= 2219 20
spec 2216 11 242
+ 188 21
= 2222 0
= 0 1775
refl 97
law 2225
subst 2224 97 20 242 2226
subst 1751 20 97 2227 1757
= 2222 16
= 0 191
= 0 885
refl 1775
law 2232
subst 2231 1775 96 242 2233
refl 96
law 2235
subst 2230 96 1775 2234 2236
+ 8 191
+ 0 2238
+ 1775 0
+ 885 8
= 0 2241
= 2241 0
+ 2238 0
+ 20 188
+ 2245 8
= 2246 0
+ 8 1556
spec 2077 0 2078
spec 35 191 2249
+ 8 1759
+ 188 8
+ 20 2252
= 2253 28
spec 1429 0 1430
refl 2251
law 2256
subst 2254 1759 1556 2255 2257
+ 2245 0
+ 20 1427
= 2259 2260
+ 210 0
= 2262 2074
all 2263
spec 26 8 242
spec 2264 191 2265
spec 2261 0 2266
subst 2247 2251 2248 2258 2267
subst 2247 2248 2239 2250 2268
= 2241 16
spec 1429 8 1430
refl 2240
law 2272
subst 2270 1775 2238 2271 2273
subst 2243 2244 2239 2269 2274
subst 2242 2240 2239 2275 2273
+ 191 16
+ 188 1630
= 2278 0
+ 0 1775
+ 8 885
= 2281 11
refl 2280
law 2283
subst 2282 1775 2238 2271 2284
spec 1533 0 1534
spec 1789 8 2286
subst 2279 2280 2239 2285 2287
= 2222 1427
refl 2219
law 2290
subst 2289 11 16 2037 2291
subst 2223 2277 2239 2288 2292
subst 2223 2239 2240 2276 2293
subst 2229 1775 96 2237 2294
subst 2223 97 20 2228 2295
mp 2220 2221 2296
intro 2297
mp 2218 242 2298
intro 2299
gen 2300
mp 100 242 2301
intro 2302
dne 2303
mp 2214 242 2304
intro 2305
gen 2306
mp 100 242 2307
intro 2308
dne 2309
intro 2310
intro 2311
gen 2312
gen 2313
gen 2314
mp 110 2210 2315
intro 2316
= 1613 0
spec 90 1 242
= 907 0
subst 2320 8 0 242 2024
mp 2318 2319 2321
intro 2322
intro 2323
gen 2324
gen 2325
mp 95 2317 2326
intro 2327
spec 84 0 242
mp 6 2329 1591
intro 2330
gen 2331
mp 87 2328 2332
intro 2333
* 169 8
= 2335 0
* 0 21
* 8 169
= 2338 0
* 0 20
+ 2340 64
* 8 96
* 8 20
+ 2342 2343
= 2344 0
+ 70 64
+ 1387 2343
= 2347 1389
spec 66 0 242
spec 65 8 2349
refl 2346
law 2351
subst 2348 64 59 2350 2352
+ 0 2343
= 2344 2354
spec 65 20 2349
refl 2341
law 2357
subst 2355 2340 70 2356 2358
subst 2345 2346 77 2353 2359
* 8 97
+ 2342 59
= 2361 2362
spec 74 0 242
spec 73 20 2364
spec 2363 8 2365
subst 2339 2341 77 2360 2366
* 169 0
* 0 169
= 2368 2369
spec 66 21 242
spec 2370 0 2371
subst 2336 2337 77 2367 2372
gen 2373
gen 2374
gen 2375
mp 81 2334 2376
intro 2377
* 20 2004
* 20 128
+ 69 2380
= 2379 2381
imp 72 2382
all 2383
* 8 2
* 8 1
+ 59 2386
= 2385 2387
ind 72
* 20 1613
= 2390 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2394 2395
* 20 1
= 0 2397
mul0 8
law 2399
refl 2386
law 2401
subst 2398 2386 1 2400 2402
refl 2393
law 2404
subst 2396 1 2386 2403 2405
= 0 2394
add0 59
law 2408
subst 2407 2393 59 2409 2405
subst 2392 2393 2387 2406 2410
= 2390 70
refl 2385
law 2413
subst 2412 2 0 945 2414
subst 2391 59 2387 2411 2415
mp 2388 2389 2416
* 96 2018
= 2418 0
* 20 12
s 21
* 96 2421
= 2422 0
+ 68 20
* 96 21
+ 2425 96
= 2426 0
+ 71 20
* 96 20
+ 2429 1387
+ 2430 96
= 2431 0
+ 70 20
+ 69 2433
+ 1387 96
+ 2429 2435
+ 2429 0
= 2436 2437
* 96 9
= 0 2439
mulS 20 0
law 2441
refl 2380
law 2443
subst 2440 2380 2433 2442 2444
refl 2434
law 2446
subst 2438 2433 2380 2445 2447
+ 2430 0
+ 2429 1389
= 2449 2450
* 191 96
+ 2452 8
+ 2453 0
+ 2452 11
= 2454 2455
all 2456
spec 26 69 242
spec 2457 70 2458
spec 2451 20 2459
subst 2432 2434 2381 2448 2460
= 2426 1636
refl 2424
law 2463
subst 2462 68 71 242 2464
subst 2427 2428 2381 2461 2465
mulS 20 11
law 2467
subst 2423 2424 2381 2466 2468
* 96 0
= 2418 2470
addS 8 0
law 2472
refl 2379
law 2474
subst 2471 2004 12 2473 2475
subst 2419 2420 2381 2469 2476
intro 2477
gen 2478
mp 2384 2417 2479
gen 2480
gen 2481
mp 75 2378 2482
intro 2483
* 8 128
* 128 8
= 2485 2486
imp 65 2487
all 2488
* 0 1
= 2490 51
ind 65
= 2386 0
= 0 316
refl 51
law 2495
subst 2494 51 1 932 2496
mul0 0
law 2498
subst 2493 1 51 2497 2499
mp 2491 2492 2500
* 20 9
= 2502 0
+ 59 8
+ 69 20
= 2505 0
+ 64 8
* 9 20
= 0 2508
spec 62 0 242
spec 61 8 2510
refl 2486
law 2512
subst 2509 2486 2507 2511 2513
= 2505 45
refl 2504
law 2516
subst 2515 59 64 242 2517
subst 2506 2507 2486 2514 2518
mulS 8 0
law 2520
subst 2503 2504 2486 2519 2521
intro 2522
gen 2523
mp 2489 2501 2524
gen 2525
mp 67 2484 2526
intro 2527
* 9 128
+ 2485 128
= 2529 2530
imp 61 2531
all 2532
* 128 1
+ 2490 1
= 2534 2535
ind 61
* 9 1
= 2538 0
+ 2386 1
= 0 2540
add0 2490
law 2542
refl 2535
law 2544
subst 2541 2535 2490 2543 2545
= 0 2386
refl 2490
law 2548
subst 2547 2490 1 2499 2549
subst 1129 2490 2535 2546 2550
mul0 128
law 2552
subst 2539 1 2535 2551 2553
mp 2536 2537 2554
* 111 9
= 2556 0
+ 58 9
* 111 8
+ 2559 111
= 2560 0
+ 60 9
+ 69 8
+ 2563 111
= 2564 0
+ 60 8
s 2566
+ 2563 20
s 2568
= 2569 0
+ 2504 0
s 2571
+ 2505 8
s 2573
= 2574 0
+ 2504 128
+ 2505 9
= 2577 2006
= 0 2502
refl 2485
law 2580
subst 2579 2485 2504 2521 2581
refl 2576
law 2583
subst 2578 2504 2485 2582 2584
= 0 2577
addS 2504 0
law 2587
subst 2586 2576 2572 2588 2584
subst 2575 2576 2530 2585 2589
= 2569 128
+ 2563 0
+ 2395 8
= 2592 2593
+ 2429 8
+ 2595 0
+ 2437 8
= 2596 2597
all 2598
spec 32 59 242
spec 2599 0 2600
spec 2594 8 2601
refl 2567
law 2603
subst 2591 2566 2571 2602 2604
subst 2570 2572 2530 2590 2605
addS 60 8
law 2607
subst 2565 2567 2530 2606 2608
= 2560 2010
refl 2558
law 2611
subst 2610 58 60 242 2612
subst 2561 2562 2530 2609 2613
mulS 9 0
law 2615
subst 2557 2558 2530 2614 2616
intro 2617
gen 2618
mp 2533 2555 2619
gen 2620
mp 63 2528 2621
intro 2622
* 54 128
= 2624 128
imp 56 2625
all 2626
* 54 1
= 2628 1
ind 56
mul0 54
law 2631
mp 2629 2630 2632
* 54 9
= 2634 0
+ 940 54
= 2636 0
s 676
+ 940 1
s 2639
= 2640 0
s 55
s 940
= 2643 128
refl 2642
law 2645
subst 2644 55 0 242 2646
= 2640 128
add0 55
law 2649
refl 2638
law 2651
subst 2648 676 55 2650 2652
subst 2641 2642 128 2647 2653
addS 55 1
law 2655
subst 2637 2638 128 2654 2656
mulS 54 0
law 2658
subst 2635 495 128 2657 2659
intro 2660
gen 2661
mp 2627 2633 2662
mp 57 2623 2663
intro 2664
* 1 128
= 2666 1
imp 52 2667
all 2668
* 1 1
= 2670 1
ind 52
mul0 1
law 2673
mp 2671 2672 2674
* 1 9
= 2676 0
+ 316 1
= 2678 0
add0 51
law 2680
subst 2679 51 1 242 2681
mulS 1 0
law 2683
subst 2677 815 1 2682 2684
intro 2685
gen 2686
mp 2669 2675 2687
mp 53 2665 2688
intro 2689
= 97 28
= 96 20
imp 2691 2692
= 1759 11
imp 2694 879
all 2695
spec 43 20 242
spec 2696 8 2697
spec 2693 0 2698
= 2117 0
spec 17 8 1607
subst 2700 16 11 2701 242
subst 700 45 11 2702 2160
mp 39 2699 2703
intro 2704
gen 2705
gen 2706
gen 2707
mp 50 2690 2708
intro 2709
+ 20 128
= 2711 2004
imp 2712 40
imp 41 2713
all 2714
= 1613 2
imp 2716 88
ind 41
subst 2320 2 0 945 242
subst 168 1613 0 2719 2027
intro 2720
mp 2717 2718 2721
= 239 12
inj 28 11
law 2724
+ 96 9
= 2726 0
subst 2727 2004 12 2473 242
= 0 2726
addS 20 0
law 2730
refl 2711
law 2732
subst 2729 2711 239 2731 2733
subst 544 2711 12 2728 2734
mp 2723 2725 2735
mp 39 242 2736
intro 2737
intro 2738
gen 2739
mp 2715 2722 2740
gen 2741
gen 2742
mp 44 2710 2743
intro 2744
+ 96 21
= 2746 0
+ 169 8
= 2748 0
+ 1630 0
+ 1631 0
+ 20 97
= 2751 2752
spec 2264 20 2265
spec 2753 0 2754
= 2748 16
spec 2128 8 2129
refl 22
law 2758
subst 2756 21 1630 2757 2759
subst 2749 2750 34 2755 2760
= 0 2748
+ 169 0
+ 96 28
= 2763 2764
= 2240 2219
all 2766
spec 26 20 242
spec 2767 8 2768
spec 2765 0 2769
subst 2762 22 23 2770 2759
subst 2747 22 34 2761 2771
gen 2772
gen 2773
gen 2774
mp 38 2745 2775
intro 2776
+ 20 16
+ 210 20
= 0 2779
spec 2767 0 2768
spec 2263 8 2781
refl 29
law 2783
subst 2780 29 2778 2782 2784
= 2746 97
refl 23
law 2787
subst 2786 11 16 2037 2788
subst 2747 2778 29 2785 2789
subst 2749 23 29 2790 2770
gen 2791
gen 2792
gen 2793
mp 33 2777 2794
intro 2795
+ 21 128
+ 20 2004
= 2797 2798
imp 24 2799
all 2800
+ 11 1
+ 8 2
= 2802 2803
ind 24
+ 21 1
= 2806 0
= 21 28
= 0 1613
refl 2
law 2810
subst 2809 2 0 945 2811
refl 11
law 2813
subst 2808 0 2 2812 2814
add0 11
law 2816
subst 2807 11 2803 2815 2817
mp 2804 2805 2818
+ 169 9
= 2820 0
s 22
s 2748
= 2823 0
s 23
s 2746
= 2826 0
+ 20 12
+ 96 2421
= 2829 97
= 0 2018
subst 2831 2004 12 2473 2084
refl 2828
law 2833
subst 2830 12 2004 2832 2834
= 0 2829
addS 20 11
law 2837
subst 2836 2828 2825 2838 2834
subst 2827 2828 2798 2835 2839
= 2823 128
refl 2822
law 2842
subst 2841 22 23 242 2843
subst 2824 2825 2798 2840 2844
addS 21 0
law 2846
subst 2821 2822 2798 2845 2847
intro 2848
gen 2849
mp 2801 2819 2850
gen 2851
gen 2852
mp 27 2796 2853
intro 2854
+ 128 8
= 2004 2856
imp 17 2857
all 2858
= 2 5
ind 17
+ 1 8
= 0 2862
refl 5
law 2864
subst 2863 5 0 1591 2865
subst 2318 0 5 2866 945
mp 2860 2861 2867
= 2421 0
s 16
+ 9 20
= 0 2871
spec 14 0 242
spec 13 8 2873
refl 2856
law 2875
subst 2872 2856 2870 2874 2876
= 2421 128
refl 12
law 2879
subst 2878 11 16 242 2880
subst 2869 2870 2856 2877 2881
subst 2019 12 2856 2882 2473
intro 2883
gen 2884
mp 2859 2868 2885
gen 2886
mp 19 2855 2887
intro 2888
+ 9 128
s 2004
= 2890 2891
imp 13 2892
all 2893
+ 128 1
= 2895 1612
ind 13
+ 9 1
= 2898 0
subst 1971 0 2 2812 1993
add0 128
law 2901
subst 2899 128 1612 2900 2902
mp 2896 2897 2903
+ 111 9
= 2905 0
s 10
s 2020
= 2908 0
s 12
s 2421
= 2911 128
refl 2910
law 2913
subst 2912 12 2004 2832 2914
= 2908 128
refl 2907
law 2917
subst 2916 10 12 242 2918
subst 2909 2910 2891 2915 2919
addS 9 0
law 2921
subst 2906 2907 2891 2920 2922
intro 2923
gen 2924
mp 2894 2904 2925
gen 2926
mp 15 2889 2927
intro 2928
+ 1 128
= 2930 128
imp 6 2931
all 2932
ind 6
mp 434 2934 951
+ 1 9
= 2936 0
s 5
s 2862
= 2939 128
refl 2938
law 2941
subst 2940 5 0 242 2942
addS 1 0
law 2944
subst 2937 2938 128 2943 2945
intro 2946
gen 2947
mp 2933 2935 2948
mp 7 2929 2949
intro 2950
gen 945
mp 4 2951 2952"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((Nat.succ ((n0 + n2) + 0)) = (Nat.succ (n0 + n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((Nat.succ ((n0 + n2) + 0)) = (Nat.succ (n0 + n2))))))) :=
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
