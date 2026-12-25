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
z
s 5
+ 4 6
= 3 7
bot
imp 8 9
all 10
imp 11 9
v n2
s 13
+ 14 2
= 15 7
imp 16 9
all 17
imp 18 9
v n1
s 20
+ 21 2
= 22 4
imp 23 9
all 24
imp 25 9
= 22 0
imp 27 9
all 28
imp 29 9
+ 20 5
s 31
= 15 32
imp 33 9
all 34
imp 35 9
= 15 0
imp 37 9
all 38
imp 39 9
imp 36 40
imp 30 41
imp 26 42
imp 19 43
imp 12 44
all 45
all 46
all 47
all 48"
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
imp 101 83
= 112 8
imp 221 83
all 222
imp 223 83
imp 224 83
= 10 111
imp 226 83
all 227
imp 228 83
imp 225 229
hyp
spec 176 20 231
spec 230 8 232
+ 8 1
s 234
+ 96 235
+ 236 20
s 237
+ 238 0
= 239 237
imp 240 83
all 241
imp 242 83
s 2
+ 20 244
+ 245 8
spec 143 246 231
+ 9 130
+ 248 96
+ 249 0
= 250 237
imp 251 83
all 252
imp 253 83
= 239 249
imp 255 83
all 256
imp 257 83
+ 20 1
s 259
+ 111 260
+ 261 96
s 262
+ 263 0
s 96
+ 130 265
+ 266 111
= 264 267
imp 268 83
all 269
imp 270 83
+ 267 0
= 272 8
imp 273 83
all 274
imp 275 83
= 264 8
imp 277 83
all 278
imp 279 83
imp 276 280
imp 271 281
+ 96 1
s 283
+ 199 284
+ 285 111
s 286
+ 287 0
= 288 20
imp 289 83
all 290
imp 291 83
= 288 8
imp 293 83
all 294
imp 295 83
imp 92 296
imp 292 297
all 298
+ 147 9
+ 300 20
s 246
spec 109 302 231
spec 299 301 303
spec 282 246 304
+ 302 1
= 306 301
spec 256 1 231
+ 238 1
= 309 0
* 54 8
* 54 20
* 1 96
s 54
+ 313 314
+ 312 315
+ 311 316
+ 55 317
= 0 249
= 249 0
+ 191 315
+ 311 321
+ 55 322
* 1 8
+ 313 1
+ 312 325
+ 324 326
+ 51 327
+ 323 328
+ 322 327
= 330 317
+ 54 1
= 332 54
* 1 111
+ 334 314
+ 313 335
+ 312 336
* 54 96
+ 334 1
+ 338 339
+ 191 340
+ 337 341
+ 338 335
+ 312 343
= 342 344
+ 55 337
+ 51 341
+ 346 347
+ 55 344
= 348 349
imp 345 350
imp 333 351
* 1 199
+ 353 314
+ 334 354
+ 338 355
* 54 111
+ 353 1
+ 357 358
+ 313 359
+ 356 360
= 361 8
+ 55 356
+ 51 360
+ 363 364
+ 55 8
= 365 366
imp 362 367
imp 333 368
all 369
= 332 20
* 1 198
+ 372 314
+ 353 373
+ 357 374
* 54 199
+ 372 1
+ 376 377
+ 334 378
+ 375 379
= 380 8
+ 55 375
+ 51 379
+ 382 383
= 384 209
imp 381 385
imp 371 386
all 387
all 388
v n7
* 1 390
+ 391 314
+ 372 392
+ 376 393
+ 394 96
= 395 8
+ 55 394
+ 51 96
+ 397 398
= 399 209
imp 396 400
imp 371 401
all 402
all 403
all 404
+ 55 111
+ 406 398
= 407 209
imp 203 408
imp 371 409
all 410
all 411
all 412
all 413
+ 54 199
= 415 20
+ 406 207
= 417 209
imp 203 418
imp 416 419
all 420
all 421
all 422
all 423
all 424
spec 218 54 231
spec 425 1 426
spec 414 322 427
spec 405 327 428
spec 389 54 429
spec 370 317 430
spec 352 0 431
spec 3 54 231
mp 333 432 433
+ 321 326
= 435 316
+ 336 340
= 437 343
+ 55 336
+ 51 340
+ 439 440
+ 55 343
= 441 442
imp 438 443
imp 333 444
+ 355 359
= 446 8
+ 55 355
+ 51 359
+ 448 449
= 450 366
imp 447 451
imp 333 452
all 453
+ 374 378
= 455 8
+ 55 374
+ 51 378
+ 457 458
= 459 209
imp 456 460
imp 371 461
all 462
all 463
+ 393 96
= 465 8
+ 55 393
+ 467 398
= 468 209
imp 466 469
imp 371 470
all 471
all 472
all 473
spec 414 321 427
spec 474 326 475
spec 464 54 476
spec 454 316 477
spec 445 8 478
mp 333 479 433
+ 315 325
= 481 315
+ 1 54
= 483 54
+ 335 339
= 485 335
+ 51 335
+ 55 339
+ 487 488
+ 55 335
= 489 490
imp 486 491
imp 484 492
+ 354 358
= 494 8
+ 51 354
+ 55 358
+ 496 497
= 498 366
imp 495 499
imp 484 500
all 501
= 483 20
+ 373 377
= 504 8
+ 51 373
+ 55 377
+ 506 507
= 508 209
imp 505 509
imp 503 510
all 511
all 512
+ 392 96
= 514 8
+ 51 392
+ 55 96
+ 516 517
= 518 209
imp 515 519
imp 503 520
all 521
all 522
all 523
+ 51 111
+ 525 517
= 526 209
imp 203 527
imp 503 528
all 529
all 530
all 531
all 532
+ 1 199
= 534 20
+ 525 207
= 536 209
imp 203 537
imp 535 538
all 539
all 540
all 541
all 542
all 543
spec 218 1 231
spec 544 54 545
spec 533 315 546
spec 524 325 547
spec 513 54 548
spec 502 315 549
spec 493 20 550
spec 6 54 231
mp 484 551 552
+ 314 1
= 554 314
+ 1 1
= 556 1
+ 51 314
+ 51 1
+ 558 559
= 560 558
imp 555 561
imp 557 562
= 554 8
+ 51 8
= 560 565
imp 564 566
imp 557 567
all 568
= 556 20
= 560 209
imp 564 571
imp 570 572
all 573
all 574
+ 314 96
= 576 8
+ 558 398
= 578 209
imp 577 579
imp 570 580
all 581
all 582
all 583
+ 525 398
= 585 209
imp 203 586
imp 570 587
all 588
all 589
all 590
all 591
spec 544 1 545
spec 592 314 593
spec 584 1 594
spec 575 1 595
spec 569 314 596
spec 563 96 597
spec 3 1 231
mp 557 598 599
spec 3 314 231
mp 555 600 601
mp 482 553 602
mp 436 480 603
mp 331 434 604
= 20 328
= 300 323
+ 311 337
= 248 608
= 96 0
+ 608 0
= 249 611
imp 610 612
imp 609 613
= 266 8
= 111 0
= 267 11
imp 616 617
imp 615 618
all 619
s 111
+ 265 621
= 622 8
+ 622 20
= 624 11
imp 179 625
imp 623 626
all 627
all 628
spec 186 300 231
spec 629 20 630
spec 620 323 631
spec 614 328 632
= 248 0
+ 313 54
+ 191 635
+ 324 636
+ 55 637
+ 311 636
+ 51 639
+ 638 640
+ 637 639
= 642 322
+ 334 54
+ 313 644
+ 191 645
+ 312 645
+ 646 647
= 648 337
+ 55 646
+ 51 647
+ 650 651
= 652 346
imp 649 653
imp 333 654
+ 353 54
+ 334 656
+ 313 657
+ 338 657
+ 658 659
= 660 8
+ 55 658
+ 51 659
+ 662 663
= 664 366
imp 661 665
imp 333 666
all 667
+ 372 54
+ 353 669
+ 334 670
+ 357 670
+ 671 672
= 673 8
+ 55 671
+ 51 672
+ 675 676
= 677 209
imp 674 678
imp 371 679
all 680
all 681
+ 391 54
+ 372 683
+ 353 684
+ 685 96
= 686 8
+ 55 685
+ 688 398
= 689 209
imp 687 690
imp 371 691
all 692
all 693
all 694
spec 414 637 427
spec 695 639 696
spec 682 54 697
spec 668 322 698
spec 655 0 699
mp 333 700 433
+ 636 636
= 702 321
+ 645 645
= 704 336
+ 51 645
+ 55 645
+ 706 707
= 708 439
imp 705 709
imp 484 710
+ 657 657
= 712 8
+ 51 657
+ 55 657
+ 714 715
= 716 366
imp 713 717
imp 484 718
all 719
+ 670 670
= 721 8
+ 51 670
+ 55 670
+ 723 724
= 725 209
imp 722 726
imp 503 727
all 728
all 729
+ 684 96
= 731 8
+ 51 684
+ 733 517
= 734 209
imp 732 735
imp 503 736
all 737
all 738
all 739
spec 533 636 546
spec 740 636 741
spec 730 54 742
spec 720 321 743
spec 711 8 744
mp 484 745 552
+ 635 635
= 747 315
+ 644 644
= 749 335
+ 51 644
+ 751 751
= 752 487
imp 750 753
imp 557 754
+ 656 656
= 756 8
+ 51 656
+ 758 758
= 759 565
imp 757 760
imp 557 761
all 762
+ 669 669
= 764 8
+ 51 669
+ 766 766
= 767 209
imp 765 768
imp 570 769
all 770
all 771
+ 683 96
= 773 8
+ 51 683
+ 775 398
= 776 209
imp 774 777
imp 570 778
all 779
all 780
all 781
spec 592 635 593
spec 782 635 783
spec 772 1 784
spec 763 315 785
spec 755 20 786
mp 557 787 599
+ 54 54
= 789 314
+ 51 54
+ 791 791
= 792 558
imp 790 793
imp 557 794
= 789 8
= 792 565
imp 796 797
imp 557 798
all 799
= 792 209
imp 796 801
imp 570 802
all 803
all 804
+ 54 96
= 806 8
+ 791 398
= 808 209
imp 807 809
imp 570 810
all 811
all 812
all 813
spec 592 54 593
spec 814 54 815
spec 805 1 816
spec 800 314 817
spec 795 96 818
mp 557 819 599
= 789 0
s 332
= 822 147
refl 822
law 824
subst 823 332 54 433 825
addS 54 1
law 827
subst 821 822 314 826 828
mp 790 820 829
mp 748 788 830
mp 703 746 831
mp 643 701 832
= 9 640
= 147 638
+ 311 646
= 9 836
= 130 0
+ 836 0
= 248 839
imp 838 840
imp 837 841
= 130 8
= 265 0
= 266 11
imp 844 845
imp 843 846
all 847
= 265 8
+ 265 20
= 850 11
imp 179 851
imp 849 852
all 853
all 854
spec 186 147 231
spec 855 9 856
spec 848 638 857
spec 842 640 858
= 9 0
+ 54 8
= 861 0
+ 51 637
+ 191 325
+ 324 864
+ 55 865
+ 863 866
+ 637 865
= 868 637
+ 313 339
+ 191 870
+ 646 871
= 872 646
+ 51 646
+ 55 871
+ 874 875
= 876 650
imp 873 877
imp 484 878
+ 334 358
+ 313 880
+ 658 881
= 882 8
+ 51 658
+ 55 881
+ 884 885
= 886 366
imp 883 887
imp 484 888
all 889
+ 353 377
+ 334 891
+ 671 892
= 893 8
+ 51 671
+ 55 892
+ 895 896
= 897 209
imp 894 898
imp 503 899
all 900
all 901
+ 51 685
+ 903 517
= 904 209
imp 687 905
imp 503 906
all 907
all 908
all 909
spec 533 637 546
spec 910 865 911
spec 902 54 912
spec 890 637 913
spec 879 0 914
mp 484 915 552
+ 636 864
= 917 636
+ 645 870
= 919 645
+ 51 870
+ 706 921
= 922 706
imp 920 923
imp 557 924
+ 657 880
= 926 8
+ 51 880
+ 714 928
= 929 565
imp 927 930
imp 557 931
all 932
+ 670 891
= 934 8
+ 51 891
+ 723 936
= 937 209
imp 935 938
imp 570 939
all 940
all 941
+ 733 398
= 943 209
imp 732 944
imp 570 945
all 946
all 947
all 948
spec 592 636 593
spec 949 864 950
spec 942 1 951
spec 933 636 952
spec 925 8 953
mp 557 954 599
+ 635 325
= 956 635
+ 644 339
= 958 644
+ 51 339
+ 751 960
= 961 751
imp 959 962
imp 557 963
+ 656 358
= 965 8
+ 51 358
+ 758 967
= 968 565
imp 966 969
imp 557 970
all 971
+ 669 377
= 973 8
+ 51 377
+ 766 975
= 976 209
imp 974 977
imp 570 978
all 979
all 980
spec 782 325 783
spec 981 1 982
spec 972 635 983
spec 964 20 984
mp 557 985 599
+ 791 559
= 987 791
imp 333 988
imp 557 989
= 332 8
= 987 565
imp 991 992
imp 557 993
all 994
= 987 209
imp 991 996
imp 570 997
all 998
all 999
spec 814 1 815
spec 1000 1 1001
spec 995 54 1002
spec 990 96 1003
mp 557 1004 599
mp 333 1005 433
mp 957 986 1006
mp 918 955 1007
mp 869 916 1008
= 0 866
= 54 863
+ 324 646
= 54 1012
+ 1012 0
= 861 1014
imp 88 1015
imp 1013 1016
= 54 8
+ 54 20
= 1019 11
imp 179 1020
imp 1018 1021
all 1022
all 1023
spec 186 54 231
spec 1024 0 1025
spec 1023 863 1026
spec 1017 866 1027
= 54 637
= 54 0
+ 324 0
= 54 1031
imp 1030 1032
spec 196 0 231
spec 195 54 1034
spec 1033 637 1035
= 54 636
= 54 192
imp 1030 1038
+ 313 0
= 8 1040
imp 88 1041
all 1042
spec 196 8 231
spec 1043 54 1044
spec 1039 636 1045
= 54 635
= 54 1040
imp 1030 1048
+ 334 0
= 8 1050
imp 88 1051
all 1052
spec 196 20 231
spec 1053 54 1054
spec 1049 635 1055
= 54 54
= 54 1050
imp 1030 1058
+ 353 0
= 8 1060
imp 88 1061
all 1062
spec 196 96 231
spec 1063 54 1064
spec 1059 54 1065
refl 54
law 1067
mp 1057 1066 1068
mp 1047 1056 1069
mp 1037 1046 1070
mp 1029 1036 1071
mp 1011 1028 1072
+ 311 871
= 0 1074
= 1074 0
add0 0
law 1077
+ 0 865
+ 8 871
= 1080 11
= 871 0
add0 1
law 1083
+ 1 864
+ 1 870
= 1086 5
= 870 0
+ 1 325
+ 1 339
= 1090 5
= 339 0
= 339 2
spec 52 96 231
refl 325
law 1095
subst 1093 313 1 1094 1096
subst 1092 556 1 1084 1097
refl 1089
law 1099
subst 1091 325 1 1098 1100
+ 0 339
= 870 1102
spec 52 20 231
refl 864
law 1105
subst 1103 191 1 1104 1106
subst 1088 1089 556 1101 1107
subst 1088 556 1 1084 1108
refl 1085
law 1110
subst 1087 864 1 1109 1111
+ 0 870
= 871 1113
spec 52 8 231
refl 865
law 1116
subst 1114 324 1 1115 1117
subst 1082 1085 556 1112 1118
subst 1082 556 1 1084 1119
refl 1079
law 1121
subst 1081 865 1 1120 1122
+ 0 871
= 1074 1124
spec 56 0 231
refl 866
law 1127
subst 1125 55 0 1126 1128
subst 1076 1079 2 1123 1129
subst 1076 2 0 1078 1130
subst 1075 866 0 1131 1128
mp 1010 1073 1132
subst 862 867 638 1009 1133
spec 189 0 231
subst 860 188 638 1134 1135
mp 835 859 1136
= 1019 0
+ 311 864
+ 51 1139
+ 863 1140
+ 637 1139
= 1142 639
+ 312 870
+ 646 1144
= 1145 647
+ 51 1144
+ 874 1147
= 1148 651
imp 1146 1149
imp 557 1150
+ 338 880
+ 658 1152
= 1153 8
+ 51 1152
+ 884 1155
= 1156 565
imp 1154 1157
imp 557 1158
all 1159
+ 357 891
+ 671 1161
= 1162 8
+ 51 1161
+ 895 1164
= 1165 209
imp 1163 1166
imp 570 1167
all 1168
all 1169
+ 903 398
= 1171 209
imp 687 1172
imp 570 1173
all 1174
all 1175
all 1176
spec 592 637 593
spec 1177 1139 1178
spec 1170 1 1179
spec 1160 639 1180
spec 1151 0 1181
mp 557 1182 599
+ 55 870
+ 706 1184
= 1185 707
imp 920 1186
imp 484 1187
+ 55 880
+ 714 1189
= 1190 366
imp 927 1191
imp 484 1192
all 1193
+ 55 891
+ 723 1195
= 1196 209
imp 935 1197
imp 503 1198
all 1199
all 1200
spec 740 864 741
spec 1201 54 1202
spec 1194 636 1203
spec 1188 8 1204
mp 484 1205 552
mp 918 1206 1007
mp 1143 1183 1207
= 8 1140
= 1019 1014
imp 179 1210
imp 1013 1211
= 806 11
imp 610 1213
imp 1018 1214
all 1215
spec 1024 8 1025
spec 1216 863 1217
spec 1212 1140 1218
mp 1011 1219 1072
+ 324 1144
= 0 1221
= 1221 0
+ 1 8
spec 6 8 231
+ 1 1139
+ 1 1144
= 1227 5
= 1144 0
add0 8
law 1230
+ 8 864
+ 20 870
= 1233 28
refl 1232
law 1235
subst 1234 864 1 1109 1236
= 1144 1113
spec 56 8 231
refl 1139
law 1240
subst 1238 311 8 1239 1241
subst 1229 1232 234 1237 1242
subst 1229 234 8 1231 1243
refl 1226
law 1245
subst 1228 1139 8 1244 1246
+ 0 1144
= 1221 1248
spec 52 0 231
refl 1140
law 1251
subst 1249 51 1 1250 1252
subst 1223 1226 1224 1247 1253
subst 1223 1224 8 1225 1254
subst 1222 1140 8 1255 1252
mp 1209 1220 1256
subst 1138 1141 640 1208 1257
spec 189 8 231
subst 838 861 640 1258 1259
mp 834 1137 1260
subst 634 641 323 833 1261
mp 607 633 1262
+ 324 341
= 0 1264
= 1264 0
+ 1 20
spec 6 20 231
+ 1 327
+ 1 341
= 1270 5
= 341 0
+ 1 326
+ 1 340
= 1274 5
= 340 0
add0 20
law 1277
+ 20 325
+ 96 339
= 1280 97
refl 1279
law 1282
subst 1281 325 1 1098 1283
= 340 1102
spec 56 20 231
refl 326
law 1287
subst 1285 312 20 1286 1288
subst 1276 1279 259 1284 1289
subst 1276 259 20 1278 1290
refl 1273
law 1292
subst 1275 326 20 1291 1293
+ 0 340
= 341 1295
refl 327
law 1297
subst 1296 324 1 1115 1298
subst 1272 1273 1267 1294 1299
subst 1272 1267 20 1268 1300
refl 1269
law 1302
subst 1271 327 20 1301 1303
+ 0 341
= 1264 1305
refl 328
law 1307
subst 1306 51 1 1250 1308
subst 1266 1269 1267 1304 1309
subst 1266 1267 20 1268 1310
subst 1265 328 20 1311 1308
mp 606 1263 1312
subst 320 329 318 605 1313
refl 301
law 1315
subst 319 301 318 1314 1316
+ 51 865
+ 318 1318
+ 317 865
= 1320 317
+ 344 871
= 1322 344
+ 51 871
+ 349 1324
= 1325 349
imp 1323 1326
imp 333 1327
+ 357 354
+ 338 1329
+ 1330 881
= 1331 8
+ 55 1330
+ 51 881
+ 1333 1334
= 1335 366
imp 1332 1336
imp 333 1337
all 1338
+ 376 373
+ 357 1340
+ 1341 892
= 1342 8
+ 55 1341
+ 51 892
+ 1344 1345
= 1346 209
imp 1343 1347
imp 371 1348
all 1349
all 1350
* 54 198
+ 1352 392
+ 376 1353
+ 1354 96
= 1355 8
+ 55 1354
+ 1357 398
= 1358 209
imp 1356 1359
imp 371 1360
all 1361
all 1362
all 1363
spec 414 317 427
spec 1364 865 1365
spec 1351 54 1366
spec 1339 317 1367
spec 1328 0 1368
mp 333 1369 433
+ 316 864
= 1371 316
+ 343 870
= 1373 343
+ 442 921
= 1375 442
imp 1374 1376
imp 333 1377
+ 1329 880
= 1379 8
+ 55 1329
+ 1381 928
= 1382 366
imp 1380 1383
imp 333 1384
all 1385
+ 1340 891
= 1387 8
+ 55 1340
+ 1389 936
= 1390 209
imp 1388 1391
imp 371 1392
all 1393
all 1394
+ 1353 96
= 1396 8
+ 55 1353
+ 1398 398
= 1399 209
imp 1397 1400
imp 371 1401
all 1402
all 1403
all 1404
spec 414 316 427
spec 1405 864 1406
spec 1395 54 1407
spec 1386 316 1408
spec 1378 8 1409
mp 333 1410 433
+ 490 960
= 1412 490
imp 486 1413
imp 333 1414
+ 55 354
+ 1416 967
= 1417 366
imp 495 1418
imp 333 1419
all 1420
+ 55 373
+ 1422 975
= 1423 209
imp 505 1424
imp 371 1425
all 1426
all 1427
+ 55 392
+ 1429 398
= 1430 209
imp 515 1431
imp 371 1432
all 1433
all 1434
all 1435
spec 414 315 427
spec 1436 325 1437
spec 1428 54 1438
spec 1421 315 1439
spec 1415 20 1440
mp 333 1441 433
mp 482 1442 602
mp 1372 1411 1443
mp 1321 1370 1444
= 1 1318
= 302 318
+ 311 344
= 238 1448
= 1 0
+ 1448 0
= 309 1451
imp 1450 1452
imp 1449 1453
= 263 8
+ 263 1
= 1456 11
imp 1450 1457
imp 1455 1458
all 1459
= 287 8
+ 287 20
= 1462 11
imp 179 1463
imp 1461 1464
all 1465
all 1466
spec 186 302 231
spec 1467 1 1468
spec 1460 318 1469
spec 1454 1318 1470
= 238 0
+ 54 246
+ 54 237
= 1474 0
+ 312 635
+ 311 1476
+ 55 1477
+ 863 1478
+ 637 1477
= 1480 317
+ 338 644
+ 312 1482
+ 646 1483
= 1484 344
+ 55 1483
+ 874 1486
= 1487 349
imp 1485 1488
imp 484 1489
+ 357 656
+ 338 1491
+ 658 1492
= 1493 8
+ 55 1492
+ 884 1495
= 1496 366
imp 1494 1497
imp 484 1498
all 1499
+ 376 669
+ 357 1501
+ 671 1502
= 1503 8
+ 55 1502
+ 895 1505
= 1506 209
imp 1504 1507
imp 503 1508
all 1509
all 1510
spec 910 1477 911
spec 1511 54 1512
spec 1500 317 1513
spec 1490 0 1514
mp 484 1515 552
+ 636 1476
= 1517 316
+ 645 1482
= 1519 343
+ 55 1482
+ 706 1521
= 1522 442
imp 1520 1523
imp 484 1524
+ 657 1491
= 1526 8
+ 55 1491
+ 714 1528
= 1529 366
imp 1527 1530
imp 484 1531
all 1532
+ 670 1501
= 1534 8
+ 55 1501
+ 723 1536
= 1537 209
imp 1535 1538
imp 503 1539
all 1540
all 1541
spec 740 1476 741
spec 1542 54 1543
spec 1533 316 1544
spec 1525 8 1545
mp 484 1546 552
+ 55 644
+ 751 1548
= 1549 490
imp 750 1550
imp 484 1551
+ 55 656
+ 758 1553
= 1554 366
imp 757 1555
imp 484 1556
all 1557
+ 55 669
+ 766 1559
= 1560 209
imp 765 1561
imp 503 1562
all 1563
all 1564
+ 775 517
= 1566 209
imp 774 1567
imp 503 1568
all 1569
all 1570
all 1571
spec 533 635 546
spec 1572 635 1573
spec 1565 54 1574
spec 1558 315 1575
spec 1552 20 1576
mp 484 1577 552
mp 748 1578 830
mp 1518 1547 1579
mp 1481 1516 1580
= 246 1478
= 237 0
= 1474 1014
imp 1583 1584
imp 1013 1585
= 262 0
+ 54 262
= 1588 11
imp 1587 1589
imp 1018 1590
all 1591
spec 1024 246 1025
spec 1592 863 1593
spec 1586 1478 1594
mp 1011 1595 1072
+ 324 1476
+ 55 1597
+ 1598 1140
+ 1597 1139
= 1600 1477
+ 191 1482
+ 1602 1144
= 1603 1483
+ 55 1602
+ 1605 1147
= 1606 1486
imp 1604 1607
imp 333 1608
+ 313 1491
+ 1610 1152
= 1611 8
+ 55 1610
+ 1613 1155
= 1614 366
imp 1612 1615
imp 333 1616
all 1617
+ 334 1501
+ 1619 1161
= 1620 8
+ 55 1619
+ 1622 1164
= 1623 209
imp 1621 1624
imp 371 1625
all 1626
all 1627
+ 1352 683
+ 353 1629
+ 1630 96
= 1631 8
+ 55 1630
+ 1633 398
= 1634 209
imp 1632 1635
imp 371 1636
all 1637
all 1638
all 1639
spec 414 1597 427
spec 1640 1139 1641
spec 1628 54 1642
spec 1618 1477 1643
spec 1609 0 1644
mp 333 1645 433
+ 1476 864
= 1647 1476
+ 1482 870
= 1649 1482
+ 51 1482
+ 1651 1184
= 1652 1521
imp 1650 1653
imp 484 1654
+ 1491 880
= 1656 8
+ 51 1491
+ 1658 1189
= 1659 366
imp 1657 1660
imp 484 1661
all 1662
+ 1501 891
= 1664 8
+ 51 1501
+ 1666 1195
= 1667 209
imp 1665 1668
imp 503 1669
all 1670
all 1671
+ 1629 96
= 1673 8
+ 51 1629
+ 1675 517
= 1676 209
imp 1674 1677
imp 503 1678
all 1679
all 1680
all 1681
spec 533 1476 546
spec 1682 864 1683
spec 1672 54 1684
spec 1663 1476 1685
spec 1655 8 1686
mp 484 1687 552
+ 1548 960
= 1689 1548
imp 959 1690
imp 333 1691
+ 1553 967
= 1693 366
imp 966 1694
imp 333 1695
all 1696
+ 1559 975
= 1698 209
imp 974 1699
imp 371 1700
all 1701
all 1702
+ 55 683
+ 1704 398
= 1705 209
imp 774 1706
imp 371 1707
all 1708
all 1709
all 1710
spec 414 635 427
spec 1711 325 1712
spec 1703 54 1713
spec 1697 635 1714
spec 1692 20 1715
mp 333 1716 433
mp 957 1717 1006
mp 1648 1688 1718
mp 1601 1646 1719
= 245 1598
+ 311 1602
= 236 1722
+ 1722 0
= 237 1724
imp 179 1725
imp 1723 1726
= 261 8
= 262 11
imp 610 1729
imp 1728 1730
all 1731
= 285 8
+ 285 20
= 1734 11
imp 179 1735
imp 1733 1736
all 1737
all 1738
spec 186 245 231
spec 1739 8 1740
spec 1732 1598 1741
spec 1727 1140 1742
= 236 0
+ 328 638
+ 327 637
= 1746 1597
+ 341 646
= 1748 1602
+ 347 650
= 1750 1605
imp 1749 1751
imp 484 1752
+ 360 658
= 1754 8
+ 364 662
= 1756 366
imp 1755 1757
imp 484 1758
all 1759
+ 379 671
= 1761 8
+ 383 675
= 1763 209
imp 1762 1764
imp 503 1765
all 1766
all 1767
+ 391 1
+ 1352 1769
+ 353 1770
+ 1771 96
= 1772 8
+ 51 1771
+ 1774 517
= 1775 209
imp 1773 1776
imp 503 1777
all 1778
all 1779
all 1780
spec 533 327 546
spec 1781 637 1782
spec 1768 54 1783
spec 1760 1597 1784
spec 1753 0 1785
mp 484 1786 552
+ 326 636
= 1788 1476
+ 340 645
= 1790 1482
+ 440 706
= 1792 1651
imp 1791 1793
imp 557 1794
+ 359 657
= 1796 8
+ 449 714
= 1798 565
imp 1797 1799
imp 557 1800
all 1801
+ 378 670
= 1803 8
+ 458 723
= 1805 209
imp 1804 1806
imp 570 1807
all 1808
all 1809
+ 1770 96
= 1811 8
+ 51 1770
+ 1813 398
= 1814 209
imp 1812 1815
imp 570 1816
all 1817
all 1818
all 1819
spec 592 326 593
spec 1820 636 1821
spec 1810 1 1822
spec 1802 1476 1823
spec 1795 8 1824
mp 557 1825 599
+ 325 635
= 1827 635
+ 339 644
= 1829 644
+ 488 751
= 1831 1548
imp 1830 1832
imp 333 1833
+ 358 656
= 1835 8
+ 497 758
= 1837 366
imp 1836 1838
imp 333 1839
all 1840
+ 377 669
= 1842 8
+ 507 766
= 1844 209
imp 1843 1845
imp 371 1846
all 1847
all 1848
+ 1769 96
= 1850 8
+ 55 1769
+ 1852 398
= 1853 209
imp 1851 1854
imp 371 1855
all 1856
all 1857
all 1858
spec 414 325 427
spec 1859 635 1860
spec 1849 54 1861
spec 1841 635 1862
spec 1834 20 1863
mp 333 1864 433
+ 559 791
= 1866 791
imp 484 1867
imp 557 1868
= 483 8
= 1866 565
imp 1870 1871
imp 557 1872
all 1873
= 1866 209
imp 1870 1875
imp 570 1876
all 1877
all 1878
+ 1 96
= 1880 8
+ 559 398
= 1882 209
imp 1881 1883
imp 570 1884
all 1885
all 1886
all 1887
spec 592 1 593
spec 1888 54 1889
spec 1879 1 1890
spec 1874 54 1891
spec 1869 96 1892
mp 557 1893 599
mp 484 1894 552
mp 1828 1865 1895
mp 1789 1826 1896
mp 1747 1787 1897
= 244 638
= 96 1264
= 235 0
+ 1264 0
= 236 1902
imp 1901 1903
imp 1900 1904
= 111 8
= 260 0
= 261 11
imp 1907 1908
imp 1906 1909
all 1910
= 199 8
+ 199 20
= 1913 11
imp 179 1914
imp 1912 1915
all 1916
all 1917
spec 186 20 231
spec 1918 244 1919
spec 1911 328 1920
spec 1905 638 1921
mp 606 1922 1312
+ 54 2
+ 54 234
= 1925 0
= 2 866
= 234 0
= 1925 1014
imp 1928 1929
imp 1013 1930
= 259 0
+ 54 259
= 1933 11
imp 1932 1934
imp 1018 1935
all 1936
spec 1024 2 1025
spec 1937 863 1938
spec 1931 866 1939
mp 1011 1940 1072
+ 866 1318
+ 865 865
= 1943 865
+ 871 871
= 1945 871
+ 875 1324
= 1947 875
imp 1946 1948
imp 333 1949
+ 881 881
= 1951 8
+ 885 1334
= 1953 366
imp 1952 1954
imp 333 1955
all 1956
+ 892 892
= 1958 8
+ 896 1345
= 1960 209
imp 1959 1961
imp 371 1962
all 1963
all 1964
+ 372 1769
+ 353 1966
+ 1967 96
= 1968 8
+ 55 1967
+ 1970 398
= 1971 209
imp 1969 1972
imp 371 1973
all 1974
all 1975
all 1976
spec 414 865 427
spec 1977 865 1978
spec 1965 54 1979
spec 1957 865 1980
spec 1950 0 1981
mp 333 1982 433
+ 864 864
= 1984 864
+ 870 870
= 1986 870
+ 921 921
= 1988 921
imp 1987 1989
imp 557 1990
+ 880 880
= 1992 8
+ 928 928
= 1994 565
imp 1993 1995
imp 557 1996
all 1997
+ 891 891
= 1999 8
+ 936 936
= 2001 209
imp 2000 2002
imp 570 2003
all 2004
all 2005
+ 1966 96
= 2007 8
+ 51 1966
+ 2009 398
= 2010 209
imp 2008 2011
imp 570 2012
all 2013
all 2014
all 2015
spec 592 864 593
spec 2016 864 2017
spec 2006 1 2018
spec 1998 864 2019
spec 1991 8 2020
mp 557 2021 599
+ 325 325
= 2023 325
+ 339 339
= 2025 339
+ 960 960
= 2027 960
imp 2026 2028
imp 557 2029
+ 358 358
= 2031 8
+ 967 967
= 2033 565
imp 2032 2034
imp 557 2035
all 2036
+ 377 377
= 2038 8
+ 975 975
= 2040 209
imp 2039 2041
imp 570 2042
all 2043
all 2044
+ 51 1769
+ 2046 398
= 2047 209
imp 1851 2048
imp 570 2049
all 2050
all 2051
all 2052
spec 592 325 593
spec 2053 325 2054
spec 2045 1 2055
spec 2037 325 2056
spec 2030 20 2057
mp 557 2058 599
+ 559 559
= 2060 559
imp 557 2061
imp 557 2062
= 556 8
= 2060 565
imp 2064 2065
imp 557 2066
all 2067
= 2060 209
imp 2064 2069
imp 570 2070
all 2071
all 2072
spec 1888 1 1889
spec 2073 1 2074
spec 2068 1 2075
spec 2063 96 2076
mp 557 2077 599
mp 557 2078 599
mp 2024 2059 2079
mp 1985 2022 2080
mp 1944 1983 2081
= 8 1074
+ 1074 0
= 234 2084
imp 1450 2085
imp 2083 2086
= 259 11
imp 1450 2088
imp 40 2089
all 2090
spec 186 0 231
spec 185 1 2092
spec 2091 866 2093
spec 2087 1318 2094
mp 1010 2095 1132
= 1 865
= 1 1031
imp 1450 2098
spec 195 1 1034
spec 2099 865 2100
= 1 864
= 1 192
imp 1450 2103
spec 1043 1 1044
spec 2104 864 2105
= 1 325
= 1 1040
imp 1450 2108
spec 1053 1 1054
spec 2109 325 2110
= 1 1
= 1 1050
imp 1450 2113
spec 1063 1 1064
spec 2114 1 2115
refl 1
law 2117
mp 2112 2116 2118
mp 2107 2111 2119
mp 2102 2106 2120
mp 2097 2101 2121
mp 1446 2096 2122
subst 1928 1942 866 2082 2123
mp 1927 1941 2124
subst 1926 867 638 1009 2125
spec 189 2 231
subst 1901 1924 638 2126 2127
mp 1899 1923 2128
subst 1744 1745 1598 1898 2129
mp 1721 1743 2130
mp 1209 2131 1256
subst 1583 1599 1478 1720 2132
mp 1582 1596 2133
subst 1475 1479 318 1581 2134
spec 189 246 231
subst 1472 1473 318 2135 2136
mp 1447 1471 2137
mp 1446 2138 2122
subst 310 1319 318 1445 2139
subst 310 318 301 1317 2140
mp 307 308 2141
intro 2142
mp 258 305 2143
+ 248 0
= 2145 236
imp 2146 83
all 2147
imp 2148 83
+ 266 0
= 2150 261
imp 2151 83
all 2152
imp 2153 83
+ 261 8
= 272 2155
imp 2156 83
all 2157
imp 2158 83
imp 224 2159
imp 2154 2160
+ 622 0
= 2162 285
imp 2163 83
all 2164
imp 2165 83
+ 624 0
+ 285 8
= 2167 2168
imp 2169 83
all 2170
imp 2171 83
imp 92 2172
imp 2166 2173
all 2174
s 199
+ 621 2176
+ 2177 0
= 2178 96
imp 2179 83
all 2180
imp 2181 83
+ 2177 20
+ 2183 0
= 2184 119
imp 2185 83
all 2186
imp 2187 83
imp 92 2188
imp 2182 2189
all 2190
all 2191
spec 128 300 231
spec 2192 245 2193
spec 2175 20 2194
spec 2161 8 2195
= 131 235
imp 2197 83
all 2198
imp 2199 83
= 10 96
imp 2201 83
all 2202
imp 2203 83
= 131 111
imp 2205 83
all 2206
imp 2207 83
+ 265 0
= 2209 8
imp 2210 83
all 2211
imp 2212 83
+ 111 8
= 2150 2214
imp 2215 83
all 2216
imp 2217 83
imp 2213 2218
imp 2208 2219
= 2209 199
imp 2221 83
all 2222
imp 2223 83
+ 850 0
+ 199 8
= 2225 2226
imp 2227 83
all 2228
imp 2229 83
imp 92 2230
imp 2224 2231
all 2232
+ 621 0
= 2234 96
imp 2235 83
all 2236
imp 2237 83
+ 621 20
+ 2239 0
= 2240 119
imp 2241 83
all 2242
imp 2243 83
imp 92 2244
imp 2238 2245
all 2246
all 2247
spec 128 147 231
spec 2248 20 2249
spec 2233 9 2250
spec 2220 244 2251
mp 2204 2252 231
mp 2200 2253 231
mp 2149 2196 2254
mp 101 2255 231
mp 254 2144 2256
mp 243 247 2257
intro 2258
mp 220 233 2259
intro 2260
intro 2261
intro 2262
intro 2263
intro 2264
gen 2265
gen 2266
gen 2267
gen 2268
intro 2269
* 390 8
+ 2271 199
* 198 8
+ 2273 111
+ 2272 2274
= 2275 0
* 200 0
+ 2277 202
+ 390 198
* 2279 8
+ 199 111
+ 2280 2281
= 2282 0
+ 70 202
* 96 8
+ 2285 2281
+ 2285 0
= 2286 2287
refl 2284
law 2289
subst 2288 202 8 231 2290
+ 64 2281
= 2282 2292
refl 2278
law 2294
subst 2293 200 20 231 2295
subst 2283 2284 209 2291 2296
* 0 199
* 0 198
+ 96 111
+ 2299 2300
+ 2298 2301
= 0 2282
+ 2298 2299
+ 2304 2300
* 8 198
* 8 390
+ 2306 2307
+ 2308 0
+ 2307 0
+ 2306 2310
= 2309 2311
* 20 390
+ 2313 8
+ 2314 0
+ 2313 11
= 2315 2316
all 2317
spec 26 2298 231
spec 2318 2299 2319
spec 2312 2300 2320
+ 2304 202
+ 2308 2281
= 2323 2309
+ 199 0
+ 0 199
= 2325 2326
spec 18 111 231
spec 2327 96 2328
refl 2322
law 2330
subst 2324 202 2300 2329 2331
+ 0 2281
= 2282 2333
= 2280 0
+ 199 198
* 2336 0
+ 198 390
* 2338 8
= 2339 0
+ 206 204
+ 2273 2271
= 2342 0
+ 2298 204
+ 2306 2271
+ 2306 0
= 2345 2346
* 390 0
* 0 390
= 2348 2349
spec 66 198 231
spec 2350 0 2351
refl 2344
law 2353
subst 2347 204 2299 2352 2354
+ 0 2271
= 2342 2356
= 204 2299
spec 66 199 231
spec 2358 0 2359
refl 2341
law 2361
subst 2357 206 2298 2360 2362
subst 2343 2344 2304 2355 2363
* 2338 0
+ 204 2348
= 2365 2366
+ 390 8
* 2368 0
+ 2348 59
= 2369 2370
all 2371
spec 80 199 231
spec 2372 198 2373
spec 2367 0 2374
subst 2340 2341 2304 2364 2375
= 2280 64
+ 390 0
+ 0 390
= 2378 2379
spec 18 198 231
spec 2380 199 2381
refl 2277
law 2383
subst 2377 200 2336 2382 2384
subst 2335 2337 2304 2376 2385
subst 2334 2277 2304 2386 2295
subst 2283 2322 2305 2332 2387
subst 2283 2305 2302 2321 2388
subst 2303 2278 2302 2389 2295
+ 2299 111
+ 2298 96
+ 2391 2392
+ 2307 199
+ 2306 111
+ 2394 2395
= 2396 0
+ 2298 2300
+ 2299 2398
+ 2307 2346
= 2400 2311
v n8
* 20 2402
+ 2403 11
+ 2403 0
+ 8 2405
= 2404 2406
all 2407
spec 37 2299 231
spec 2408 2298 2409
spec 2401 2300 2410
+ 111 2392
+ 2299 2412
+ 199 2395
+ 2307 2414
= 2415 2310
= 2414 0
+ 2298 202
+ 2306 2281
= 2419 2346
refl 2418
law 2421
subst 2420 202 2300 2329 2422
+ 199 2346
+ 2306 2325
= 2424 2425
+ 198 11
+ 198 0
+ 8 2428
= 2427 2429
all 2430
spec 37 111 231
spec 2431 2298 2432
spec 2426 96 2433
subst 2417 2418 2398 2423 2434
refl 2413
law 2436
subst 2416 2412 2398 2435 2437
+ 2394 0
+ 2307 2325
= 2439 2440
+ 2403 8
+ 2442 0
= 2443 2404
all 2444
spec 26 2299 231
spec 2445 111 2446
spec 2441 2392 2447
subst 2397 2413 2399 2438 2448
subst 2397 2399 2302 2411 2449
+ 2391 207
+ 2394 2274
= 2452 2439
+ 0 111
= 2274 2454
refl 207
law 2456
subst 2455 206 2298 2360 2457
refl 2451
law 2459
subst 2453 207 2392 2458 2460
+ 0 2274
= 2275 2462
= 2272 2326
refl 205
law 2465
subst 2464 204 2299 2352 2466
refl 208
law 2468
subst 2463 205 2391 2467 2469
subst 2276 2451 2393 2461 2470
subst 2276 2393 2302 2450 2471
subst 2276 2302 2278 2390 2472
subst 2276 2278 209 2297 2473
intro 2474
intro 2475
gen 2476
gen 2477
gen 2478
gen 2479
gen 2480
gen 2481
gen 2482
mp 219 2270 2483
intro 2484
+ 313 8
= 0 2486
= 2486 0
spec 6 0 231
= 2486 16
refl 192
law 2491
subst 2490 191 1 1104 2492
subst 2488 5 0 2489 2493
subst 2487 192 0 2494 2492
subst 179 0 192 2495 231
intro 2496
gen 2497
gen 2498
gen 2499
mp 197 2485 2500
intro 2501
+ 0 54
spec 18 0 231
spec 17 54 2504
+ 8 54
= 0 2506
= 2506 0
= 235 147
refl 244
law 2510
subst 2509 2 0 1078 2511
addS 0 1
law 2513
subst 2508 244 147 2512 2514
refl 2503
law 2516
subst 2507 2503 147 2515 2517
subst 860 2503 188 2505 2518
gen 2519
mp 190 2502 2520
intro 2521
= 202 0
+ 8 20
+ 20 96
= 2525 28
refl 2524
law 2527
subst 2526 20 0 231 2528
+ 0 96
= 202 2530
refl 180
law 2532
subst 2531 96 8 231 2533
subst 2523 2524 11 2529 2534
intro 2535
intro 2536
gen 2537
gen 2538
gen 2539
gen 2540
mp 187 2522 2541
intro 2542
= 0 8
imp 2544 83
spec 169 0 231
spec 168 8 2546
imp 105 83
= 11 96
imp 2549 83
all 2550
imp 2551 83
imp 2548 2552
spec 160 8 231
spec 2553 0 2554
mp 154 2555 231
mp 158 2547 2556
imp 179 105
spec 94 8 231
spec 2558 0 2559
refl 0
law 2561
subst 2544 0 8 231 2562
mp 88 2560 2563
mp 92 231 2564
intro 2565
mp 2545 2557 2566
intro 2567
gen 2568
gen 2569
mp 177 2543 2570
intro 2571
= 2209 20
imp 2573 83
all 2574
imp 2575 83
spec 152 0 231
mp 146 2577 231
spec 2236 0 231
+ 621 8
= 2580 0
= 0 96
= 0 117
refl 119
law 2584
subst 2583 119 20 231 2585
refl 20
law 2587
subst 2582 20 119 2586 2588
= 2580 112
= 0 20
refl 8
law 2592
subst 2591 8 147 231 2593
+ 54 2530
+ 96 147
+ 111 9
= 0 2597
= 2597 0
+ 96 188
+ 111 861
= 2601 0
+ 54 97
+ 54 2214
= 2604 188
= 112 2454
spec 18 96 231
spec 2606 0 2607
refl 2603
law 2609
subst 2605 97 2530 2608 2610
+ 111 188
+ 54 112
= 2612 2613
+ 199 11
+ 8 2325
= 2615 2616
all 2617
spec 37 96 231
spec 2618 54 2619
spec 2614 0 2620
subst 2602 2603 2595 2611 2621
= 2597 112
refl 2596
law 2624
subst 2623 147 188 2519 2625
subst 2599 2600 2595 2622 2626
subst 2598 2596 2595 2627 2625
+ 806 0
+ 54 111
+ 2630 8
= 2631 0
+ 2630 0
= 2633 2613
+ 861 0
+ 54 11
= 2635 2636
all 2637
spec 26 54 231
spec 2638 96 2639
spec 2634 0 2640
subst 2632 2603 2595 2611 2641
= 2580 16
= 621 0
+ 96 54
spec 2606 54 2607
+ 111 54
= 0 2647
= 2647 0
+ 111 1
s 2650
= 2651 147
add0 96
law 2653
refl 284
law 2655
subst 2652 283 96 2654 2656
addS 96 1
law 2658
subst 2649 284 265 2657 2659
refl 2645
law 2661
subst 2648 2645 265 2660 2662
subst 2644 2645 806 2646 2663
refl 2209
law 2665
subst 2643 265 806 2664 2666
subst 2581 2629 2595 2642 2667
subst 2581 2595 2596 2628 2668
subst 2590 147 8 2594 2669
subst 2581 119 20 2589 2670
mp 2573 2579 2671
intro 2672
mp 2238 231 2673
intro 2674
gen 2675
mp 150 2578 2676
intro 2677
dne 2678
mp 2576 231 2679
intro 2680
= 96 97
subst 2544 0 1 231 2562
= 0 283
refl 259
law 2685
subst 2684 259 20 1278 2686
subst 2682 1 0 2683 2687
subst 610 28 8 231 2688
mp 40 231 2689
intro 2690
dne 2691
mp 2576 231 2692
intro 2693
mp 146 2681 2694
intro 2695
dne 2696
mp 2576 231 2697
intro 2698
gen 2699
mp 91 231 2700
intro 2701
dne 2702
intro 2703
intro 2704
gen 2705
gen 2706
mp 170 2572 2707
intro 2708
imp 166 83
= 11 130
imp 2711 83
all 2712
imp 2713 83
imp 2710 2714
all 2715
imp 160 2716
all 2717
imp 86 83
= 11 1
imp 2720 83
all 2721
imp 2722 83
imp 2719 2723
all 2724
ind 160
spec 86 0 231
mp 86 231 2727
intro 2728
dne 2729
intro 2730
gen 2731
mp 2725 2726 2732
= 28 265
imp 2734 83
all 2735
imp 2736 83
= 11 621
imp 2738 83
all 2739
imp 2740 83
spec 137 0 231
spec 136 20 2742
= 11 111
imp 2744 83
all 2745
imp 2746 83
imp 225 2747
spec 2748 0 231
= 2234 8
imp 2750 83
all 2751
imp 2752 83
= 2234 9
imp 2754 83
all 2755
imp 2756 83
imp 224 2757
spec 137 20 231
spec 2758 0 2759
mp 105 2760 231
subst 2753 147 8 2594 2761
mp 2576 231 2762
intro 2763
mp 2548 2749 2764
mp 2552 2743 2765
subst 2741 147 8 2594 2766
mp 2737 231 2767
intro 2768
gen 2769
mp 150 2578 2770
intro 2771
dne 2772
mp 2714 231 2773
intro 2774
= 11 265
imp 2776 83
all 2777
imp 2778 83
spec 86 9 231
subst 2779 1 0 2683 2780
mp 2714 231 2781
intro 2782
mp 146 2775 2783
intro 2784
dne 2785
intro 2786
gen 2787
intro 2788
gen 2789
mp 2718 2733 2790
mp 161 2709 2791
intro 2792
= 147 1
imp 2794 83
= 9 147
imp 2796 83
all 2797
imp 2798 83
imp 2795 2799
imp 152 2800
all 2801
imp 2112 83
= 1 147
imp 2804 83
all 2805
imp 2806 83
imp 2803 2807
ind 152
mp 2112 231 2118
intro 2810
dne 2811
intro 2812
mp 2808 2809 2813
= 147 147
spec 2797 0 231
refl 147
law 2817
mp 2815 2816 2818
intro 2819
intro 2820
intro 2821
gen 2822
mp 2802 2814 2823
mp 153 2793 2824
intro 2825
nz 0
law 2827
+ 8 147
= 2829 234
+ 0 9
= 2831 2
= 9 1
imp 2832 2833
+ 0 130
= 2835 16
imp 2836 843
all 2837
spec 49 147 231
spec 2838 1 2839
spec 2834 8 2840
+ 20 9
= 2842 0
+ 130 8
= 2844 0
= 0 259
refl 234
law 2847
subst 2846 234 8 1231 2848
subst 2845 8 234 2849 231
+ 54 16
= 0 2844
+ 1019 8
= 2853 0
+ 54 21
= 2855 188
= 28 45
spec 18 8 231
spec 2857 0 2858
refl 2636
law 2860
subst 2856 11 16 2859 2861
+ 1019 0
+ 54 28
= 2863 2864
spec 2638 8 2639
spec 2865 0 2866
subst 2854 2636 2851 2862 2867
= 2844 16
spec 2857 54 2858
+ 20 54
= 0 2871
= 2871 0
= 260 147
refl 235
law 2875
subst 2874 234 8 1231 2876
addS 8 1
law 2878
subst 2873 235 9 2877 2879
refl 2506
law 2881
subst 2872 2506 9 2880 2882
subst 838 2506 861 2870 2883
refl 10
law 2885
subst 2869 9 861 2884 2886
subst 2845 2635 2851 2868 2887
subst 2852 10 2851 2888 2886
+ 8 188
+ 20 861
= 2891 0
+ 20 188
= 2893 2864
+ 96 11
+ 8 97
= 2895 2896
all 2897
spec 37 8 231
spec 2898 54 2899
spec 2894 0 2900
subst 2892 2636 2851 2862 2901
= 2842 28
refl 2829
law 2904
subst 2903 147 188 2519 2905
subst 2843 2890 2851 2902 2906
subst 2843 2851 10 2889 2907
subst 2843 10 234 2850 2908
mp 2830 2841 2909
mp 2794 2828 2910
mp 83 231 2911
intro 2912
gen 2913
mp 141 231 2914
intro 2915
dne 2916
intro 2917
gen 2918
mp 144 2826 2919
intro 2920
= 2209 130
imp 2922 83
all 2923
imp 2924 83
spec 2923 0 231
+ 265 8
= 2927 147
= 0 119
refl 28
law 2930
subst 2929 28 8 231 2931
subst 2591 8 28 2932 2593
= 2927 0
+ 54 45
s 28
s 119
= 0 2937
= 2937 0
+ 45 54
+ 8 96
+ 2941 54
= 2942 0
+ 0 1019
= 2890 2636
spec 37 0 231
spec 36 54 2946
spec 2945 20 2947
+ 0 2871
+ 8 2645
= 2950 11
= 97 2530
spec 18 20 231
spec 2952 54 2953
refl 2949
law 2955
subst 2951 2871 1019 2954 2956
+ 2941 0
= 2958 2896
spec 26 0 231
spec 25 20 2960
spec 2959 54 2961
subst 2943 2949 2944 2957 2962
subst 2943 2944 2935 2948 2963
s 45
= 0 2942
+ 45 1
s 2967
+ 2941 1
s 2969
= 2970 147
add0 45
law 2972
refl 2968
law 2974
subst 2971 2967 45 2973 2975
addS 45 1
law 2977
subst 2943 2968 2965 2976 2978
refl 2940
law 2980
subst 2966 2940 2965 2979 2981
= 2937 147
spec 2952 0 2953
refl 2936
law 2985
subst 2983 28 45 2984 2986
subst 2939 2965 2940 2982 2987
subst 2939 2940 2935 2964 2988
subst 2938 2936 2935 2989 2986
+ 806 8
= 2991 0
+ 54 119
= 2993 188
refl 2864
law 2995
subst 2994 28 45 2984 2996
= 2629 2603
spec 2638 20 2639
spec 2998 0 2999
subst 2992 2864 2935 2997 3000
= 2927 16
= 0 2645
= 2645 0
= 284 147
refl 260
law 3006
subst 3005 259 20 1278 3007
addS 20 1
law 3009
subst 3004 260 130 3008 3010
refl 2871
law 3012
subst 3003 2871 130 3011 3013
subst 844 2871 1019 2954 3014
refl 131
law 3016
subst 3002 130 1019 3015 3017
subst 2934 2863 2935 3001 3018
subst 2934 2935 2936 2990 3019
subst 2928 28 8 2933 3020
mp 132 2926 3021
intro 3022
mp 2925 231 3023
intro 3024
gen 3025
mp 91 231 3026
intro 3027
dne 3028
intro 3029
gen 3030
gen 3031
mp 138 2921 3032
intro 3033
+ 199 96
+ 3035 0
= 3036 117
imp 3037 83
all 3038
imp 3039 83
+ 198 111
+ 3041 0
= 3042 3035
imp 3043 83
all 3044
imp 3045 83
+ 3035 11
= 3047 117
spec 3044 11 231
+ 3041 21
= 3050 2530
= 0 199
+ 198 20
= 0 3053
refl 2226
law 3055
subst 3054 2226 111 231 3056
refl 111
law 3058
subst 3052 111 2226 3057 3059
+ 3053 0
= 3050 3061
= 0 2214
refl 97
law 3064
subst 3063 97 20 231 3065
subst 2582 20 97 3066 2588
= 3050 0
+ 96 199
+ 8 3069
+ 0 3070
+ 2226 97
+ 3053 2214
= 0 3073
= 3073 0
+ 8 199
+ 3076 2530
+ 20 198
+ 8 111
+ 3078 3079
= 3080 0
+ 0 3069
+ 8 3082
spec 2898 0 2899
spec 35 3069 3084
+ 199 2530
+ 8 3086
+ 198 3079
+ 20 3088
= 3089 28
= 3088 0
+ 0 3035
+ 8 3041
= 3093 11
+ 0 198
= 2428 3095
spec 18 199 231
spec 3096 96 3097
refl 3092
law 3099
subst 3094 3035 3069 3098 3100
+ 390 11
+ 8 2378
= 3102 3103
all 3104
spec 37 199 231
spec 3105 0 3106
spec 2430 96 3107
subst 3091 3092 3082 3101 3108
refl 3087
law 3110
subst 3090 3086 3082 3109 3111
+ 3078 0
+ 20 2428
= 3113 3114
+ 119 0
= 3116 2895
all 3117
spec 26 8 231
spec 3118 199 3119
spec 3115 2530 3120
subst 3081 3087 3083 3112 3121
subst 3081 3083 3071 3085 3122
+ 3076 97
+ 3078 2214
= 3125 3113
refl 3124
law 3127
subst 3126 97 2530 2608 3128
+ 0 2214
= 3073 3130
spec 3096 8 3097
refl 3072
law 3133
subst 3131 2226 3076 3132 3134
subst 3075 3124 3077 3129 3135
subst 3075 3077 3071 3123 3136
subst 3074 3072 3071 3137 3134
+ 3069 16
+ 111 198
+ 3140 2524
= 3141 0
+ 0 3076
+ 96 3143
+ 8 3078
+ 111 3145
= 3146 0
+ 96 3076
+ 0 3148
+ 111 3078
+ 8 3150
= 3151 11
+ 111 28
+ 20 112
= 3153 3154
spec 2618 8 2619
spec 3155 199 3156
refl 3149
law 3158
subst 3152 3148 3070 3157 3159
+ 111 11
+ 8 112
= 3161 3162
spec 2618 0 2619
spec 3163 3076 3164
subst 3147 3149 3071 3160 3165
+ 199 16
+ 96 3167
+ 198 2524
+ 111 3169
= 3170 112
= 3169 0
+ 0 2226
+ 8 3053
= 3174 11
refl 3173
law 3176
subst 3175 2226 3076 3132 3177
spec 2430 8 3107
subst 3172 3173 3143 3178 3179
refl 3168
law 3181
subst 3171 3167 3143 3180 3182
+ 3140 0
+ 111 2428
= 3184 3185
+ 2226 0
= 3187 2615
all 3188
spec 26 96 231
spec 3189 199 3190
spec 3186 16 3191
subst 3142 3168 3144 3183 3192
subst 3142 3144 3071 3166 3193
+ 3069 11
+ 3140 21
= 3196 3184
refl 3195
law 3198
subst 3197 11 16 2859 3199
+ 0 21
= 3050 3201
refl 3047
law 3203
subst 3202 3035 3069 3098 3204
subst 3068 3195 3139 3200 3205
subst 3068 3139 3071 3194 3206
subst 3068 3071 3072 3138 3207
subst 3062 97 20 3067 3208
subst 3051 2226 111 3060 3209
mp 3048 3049 3210
intro 3211
mp 3046 231 3212
intro 3213
gen 3214
mp 100 231 3215
intro 3216
dne 3217
mp 3040 231 3218
intro 3219
gen 3220
mp 115 231 3221
intro 3222
dne 3223
intro 3224
intro 3225
gen 3226
gen 3227
gen 3228
gen 3229
mp 129 3034 3230
intro 3231
= 112 20
imp 3233 83
all 3234
imp 3235 83
= 2325 96
imp 3237 83
all 3238
imp 3239 83
= 3161 20
spec 3238 11 231
+ 199 21
= 3243 0
= 3243 16
= 0 111
= 0 1913
refl 2214
law 3248
subst 3247 2214 96 231 3249
refl 96
law 3251
subst 3246 96 2214 3250 3252
+ 0 3079
+ 2214 0
+ 1913 8
= 0 3256
= 3256 0
+ 3079 0
+ 20 199
+ 3260 8
= 3261 0
+ 8 2454
spec 35 111 3084
+ 20 2226
= 3265 28
spec 2327 0 2328
refl 3162
law 3268
subst 3266 112 2454 3267 3269
+ 3260 0
+ 20 2325
= 3271 3272
spec 3118 111 3119
spec 3273 0 3274
subst 3262 3162 3263 3270 3275
subst 3262 3263 3254 3264 3276
= 3256 16
spec 2327 8 2328
refl 3255
law 3280
subst 3278 2214 3079 3279 3281
subst 3258 3259 3254 3277 3282
subst 3257 3255 3254 3283 3281
+ 111 16
+ 199 2524
= 3286 0
+ 8 1913
= 3288 11
refl 3130
law 3290
subst 3289 2214 3079 3279 3291
spec 2431 0 2432
spec 2617 8 3293
subst 3287 3130 3254 3292 3294
= 3243 2325
refl 3161
law 3297
subst 3296 11 16 2859 3298
subst 3244 3285 3254 3295 3299
subst 3244 3254 3255 3284 3300
subst 3245 2214 96 3253 3301
subst 3244 97 20 3067 3302
mp 3241 3242 3303
intro 3304
mp 3240 231 3305
intro 3306
gen 3307
mp 100 231 3308
intro 3309
dne 3310
mp 3236 231 3311
intro 3312
gen 3313
mp 100 231 3314
intro 3315
dne 3316
intro 3317
intro 3318
gen 3319
gen 3320
gen 3321
mp 110 3232 3322
intro 3323
spec 90 1 231
subst 1932 8 0 231 1231
mp 1928 3325 3326
intro 3327
intro 3328
gen 3329
gen 3330
mp 95 3324 3331
intro 3332
spec 84 0 231
mp 6 3334 2489
intro 3335
gen 3336
mp 87 3333 3337
intro 3338
* 180 8
= 3340 0
* 0 21
* 8 180
= 3343 0
* 0 20
+ 3345 64
* 8 96
* 8 20
+ 3347 3348
= 3349 0
+ 70 64
+ 2285 3348
= 3352 2287
spec 66 0 231
spec 65 8 3354
refl 3351
law 3356
subst 3353 64 59 3355 3357
+ 0 3348
= 3349 3359
spec 65 20 3354
refl 3346
law 3362
subst 3360 3345 70 3361 3363
subst 3350 3351 77 3358 3364
* 8 97
+ 3347 59
= 3366 3367
spec 74 0 231
spec 73 20 3369
spec 3368 8 3370
subst 3344 3346 77 3365 3371
* 180 0
* 0 180
= 3373 3374
spec 66 21 231
spec 3375 0 3376
subst 3341 3342 77 3372 3377
gen 3378
gen 3379
gen 3380
mp 81 3339 3381
intro 3382
* 20 2829
* 20 147
+ 69 3385
= 3384 3386
imp 72 3387
all 3388
* 8 2
* 8 1
+ 59 3391
= 3390 3392
ind 72
* 20 234
= 3395 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3399 3400
* 20 1
= 0 3402
mul0 8
law 3404
refl 3391
law 3406
subst 3403 3391 1 3405 3407
refl 3398
law 3409
subst 3401 1 3391 3408 3410
= 0 3399
add0 59
law 3413
subst 3412 3398 59 3414 3410
subst 3397 3398 3392 3411 3415
= 3395 70
refl 3390
law 3418
subst 3417 2 0 1078 3419
subst 3396 59 3392 3416 3420
mp 3393 3394 3421
* 96 2842
= 3423 0
* 20 12
s 21
* 96 3426
= 3427 0
+ 68 20
* 96 21
+ 3430 96
= 3431 0
+ 71 20
* 96 20
+ 3434 2285
+ 3435 96
= 3436 0
+ 70 20
+ 69 3438
+ 2285 96
+ 3434 3440
+ 3434 0
= 3441 3442
* 96 9
= 0 3444
mulS 20 0
law 3446
refl 3385
law 3448
subst 3445 3385 3438 3447 3449
refl 3439
law 3451
subst 3443 3438 3385 3450 3452
+ 3435 0
+ 3434 2287
= 3454 3455
* 111 96
+ 3457 8
+ 3458 0
+ 3457 11
= 3459 3460
all 3461
spec 26 69 231
spec 3462 70 3463
spec 3456 20 3464
subst 3437 3439 3386 3453 3465
= 3431 2530
refl 3429
law 3468
subst 3467 68 71 231 3469
subst 3432 3433 3386 3466 3470
mulS 20 11
law 3472
subst 3428 3429 3386 3471 3473
* 96 0
= 3423 3475
addS 8 0
law 3477
refl 3384
law 3479
subst 3476 2829 12 3478 3480
subst 3424 3425 3386 3474 3481
intro 3482
gen 3483
mp 3389 3422 3484
gen 3485
gen 3486
mp 75 3383 3487
intro 3488
* 8 147
* 147 8
= 3490 3491
imp 65 3492
all 3493
* 0 1
= 3495 51
ind 65
= 3391 0
= 0 324
refl 51
law 3500
subst 3499 51 1 1250 3501
mul0 0
law 3503
subst 3498 1 51 3502 3504
mp 3496 3497 3505
* 20 9
= 3507 0
+ 59 8
+ 69 20
= 3510 0
+ 64 8
* 9 20
= 0 3513
spec 62 0 231
spec 61 8 3515
refl 3491
law 3517
subst 3514 3491 3512 3516 3518
= 3510 45
refl 3509
law 3521
subst 3520 59 64 231 3522
subst 3511 3512 3491 3519 3523
mulS 8 0
law 3525
subst 3508 3509 3491 3524 3526
intro 3527
gen 3528
mp 3494 3506 3529
gen 3530
mp 67 3489 3531
intro 3532
* 9 147
+ 3490 147
= 3534 3535
imp 61 3536
all 3537
* 147 1
+ 3495 1
= 3539 3540
ind 61
* 9 1
= 3543 0
+ 3391 1
= 0 3545
add0 3495
law 3547
refl 3540
law 3549
subst 3546 3540 3495 3548 3550
= 0 3391
refl 3495
law 3553
subst 3552 3495 1 3504 3554
subst 1450 3495 3540 3551 3555
mul0 147
law 3557
subst 3544 1 3540 3556 3558
mp 3541 3542 3559
* 130 9
= 3561 0
+ 58 9
* 130 8
+ 3564 130
= 3565 0
+ 60 9
+ 69 8
+ 3568 130
= 3569 0
+ 60 8
s 3571
+ 3568 20
s 3573
= 3574 0
+ 3509 0
s 3576
+ 3510 8
s 3578
= 3579 0
+ 3509 147
+ 3510 9
= 3582 2831
= 0 3507
refl 3490
law 3585
subst 3584 3490 3509 3526 3586
refl 3581
law 3588
subst 3583 3509 3490 3587 3589
= 0 3582
addS 3509 0
law 3592
subst 3591 3581 3577 3593 3589
subst 3580 3581 3535 3590 3594
= 3574 147
+ 3568 0
+ 3400 8
= 3597 3598
+ 3434 8
+ 3600 0
+ 3442 8
= 3601 3602
all 3603
spec 32 59 231
spec 3604 0 3605
spec 3599 8 3606
refl 3572
law 3608
subst 3596 3571 3576 3607 3609
subst 3575 3577 3535 3595 3610
addS 60 8
law 3612
subst 3570 3572 3535 3611 3613
= 3565 2835
refl 3563
law 3616
subst 3615 58 60 231 3617
subst 3566 3567 3535 3614 3618
mulS 9 0
law 3620
subst 3562 3563 3535 3619 3621
intro 3622
gen 3623
mp 3538 3560 3624
gen 3625
mp 63 3533 3626
intro 3627
* 54 147
= 3629 147
imp 56 3630
all 3631
* 54 1
= 3633 1
ind 56
mul0 54
law 3636
mp 3634 3635 3637
* 54 9
= 3639 0
+ 55 54
+ 311 54
= 3642 0
+ 55 1
s 3644
+ 311 1
s 3646
= 3647 0
s 55
s 311
= 3650 147
refl 3649
law 3652
subst 3651 55 0 231 3653
= 3647 147
add0 55
law 3656
refl 3645
law 3658
subst 3655 3644 55 3657 3659
subst 3648 3649 147 3654 3660
addS 55 1
law 3662
subst 3643 3645 147 3661 3663
mulS 54 0
law 3665
subst 3640 3641 147 3664 3666
intro 3667
gen 3668
mp 3632 3638 3669
mp 57 3628 3670
intro 3671
* 1 147
= 3673 1
imp 52 3674
all 3675
* 1 1
= 3677 1
ind 52
mul0 1
law 3680
mp 3678 3679 3681
* 1 9
= 3683 0
+ 324 1
= 3685 0
add0 51
law 3687
subst 3686 51 1 231 3688
mulS 1 0
law 3690
subst 3684 559 1 3689 3691
intro 3692
gen 3693
mp 3676 3682 3694
mp 53 3672 3695
intro 3696
= 97 28
= 96 20
imp 3698 3699
= 112 11
imp 3701 1906
all 3702
spec 43 20 231
spec 3703 8 3704
spec 3700 0 3705
= 119 0
= 2941 0
spec 17 8 2504
subst 3708 16 11 3709 231
subst 3707 45 11 3710 2984
mp 39 3706 3711
intro 3712
gen 3713
gen 3714
gen 3715
mp 50 3697 3716
intro 3717
+ 20 147
= 3719 2829
imp 3720 40
imp 41 3721
all 3722
= 234 2
imp 3724 88
ind 41
subst 1932 2 0 1078 231
subst 179 234 0 3727 2849
intro 3728
mp 3725 3726 3729
= 2936 12
inj 28 11
law 3732
+ 96 9
= 3734 0
subst 3735 2829 12 3478 231
= 0 3734
addS 20 0
law 3738
refl 3719
law 3740
subst 3737 3719 2936 3739 3741
subst 2939 3719 12 3736 3742
mp 3731 3733 3743
mp 39 231 3744
intro 3745
intro 3746
gen 3747
mp 3723 3730 3748
gen 3749
gen 3750
mp 44 3718 3751
intro 3752
+ 96 21
= 3754 0
+ 180 8
= 3756 0
+ 2524 0
+ 2525 0
+ 20 97
= 3759 3760
spec 3118 20 3119
spec 3761 0 3762
= 3756 16
spec 2952 8 2953
refl 22
law 3766
subst 3764 21 2524 3765 3767
subst 3757 3758 34 3763 3768
= 0 3756
+ 180 0
+ 96 28
= 3771 3772
= 3255 3161
all 3774
spec 26 20 231
spec 3775 8 3776
spec 3773 0 3777
subst 3770 22 23 3778 3767
subst 3755 22 34 3769 3779
gen 3780
gen 3781
gen 3782
mp 38 3753 3783
intro 3784
+ 20 16
+ 119 20
= 0 3787
spec 3775 0 3776
spec 3117 8 3789
refl 29
law 3791
subst 3788 29 3786 3790 3792
= 3754 97
refl 23
law 3795
subst 3794 11 16 2859 3796
subst 3755 3786 29 3793 3797
subst 3757 23 29 3798 3778
gen 3799
gen 3800
gen 3801
mp 33 3785 3802
intro 3803
+ 21 147
+ 20 2829
= 3805 3806
imp 24 3807
all 3808
+ 11 1
+ 8 2
= 3810 3811
ind 24
+ 21 1
= 3814 0
= 21 28
= 0 234
refl 2
law 3818
subst 3817 2 0 1078 3819
refl 11
law 3821
subst 3816 0 2 3820 3822
add0 11
law 3824
subst 3815 11 3811 3823 3825
mp 3812 3813 3826
+ 180 9
= 3828 0
s 22
s 3756
= 3831 0
s 23
s 3754
= 3834 0
+ 20 12
+ 96 3426
= 3837 97
= 0 2842
subst 3839 2829 12 3478 2905
refl 3836
law 3841
subst 3838 12 2829 3840 3842
= 0 3837
addS 20 11
law 3845
subst 3844 3836 3833 3846 3842
subst 3835 3836 3806 3843 3847
= 3831 147
refl 3830
law 3850
subst 3849 22 23 231 3851
subst 3832 3833 3806 3848 3852
addS 21 0
law 3854
subst 3829 3830 3806 3853 3855
intro 3856
gen 3857
mp 3809 3827 3858
gen 3859
gen 3860
mp 27 3804 3861
intro 3862
+ 147 8
= 2829 3864
imp 17 3865
all 3866
= 2 5
ind 17
= 0 1224
refl 5
law 3871
subst 3870 5 0 2489 3872
subst 1928 0 5 3873 1078
mp 3868 3869 3874
= 3426 0
s 16
+ 9 20
= 0 3878
spec 14 0 231
spec 13 8 3880
refl 3864
law 3882
subst 3879 3864 3877 3881 3883
= 3426 147
refl 12
law 3886
subst 3885 11 16 231 3887
subst 3876 3877 3864 3884 3888
subst 2843 12 3864 3889 3478
intro 3890
gen 3891
mp 3867 3875 3892
gen 3893
mp 19 3863 3894
intro 3895
+ 9 147
s 2829
= 3897 3898
imp 13 3899
all 3900
+ 147 1
= 3902 244
ind 13
+ 9 1
= 3905 0
subst 2796 0 2 3820 2818
add0 147
law 3908
subst 3906 147 244 3907 3909
mp 3903 3904 3910
+ 130 9
= 3912 0
s 10
s 2844
= 3915 0
s 12
s 3426
= 3918 147
refl 3917
law 3920
subst 3919 12 2829 3840 3921
= 3915 147
refl 3914
law 3924
subst 3923 10 12 231 3925
subst 3916 3917 3898 3922 3926
addS 9 0
law 3928
subst 3913 3914 3898 3927 3929
intro 3930
gen 3931
mp 3901 3911 3932
gen 3933
mp 15 3896 3934
intro 3935
+ 1 147
= 3937 147
imp 6 3938
all 3939
ind 6
mp 557 3941 1084
+ 1 9
= 3943 0
s 5
s 1224
= 3946 147
refl 3945
law 3948
subst 3947 5 0 231 3949
addS 1 0
law 3951
subst 3944 3945 147 3950 3952
intro 3953
gen 3954
mp 3940 3942 3955
mp 7 3936 3956
intro 3957
gen 1078
mp 4 3958 3959"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (n3 + 0))) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (n3 + 0)))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n1))))))))))) :=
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
