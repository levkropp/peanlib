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
z
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
imp 9 16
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
= 28 1
imp 220 83
all 221
imp 222 83
imp 223 83
imp 105 83
= 10 96
imp 226 83
all 227
imp 228 83
imp 225 229
hyp
spec 176 8 231
spec 230 1 232
+ 20 1
s 234
+ 235 0
= 236 234
imp 237 83
all 238
imp 239 83
+ 8 1
spec 143 241 231
+ 9 20
+ 243 0
= 244 234
imp 245 83
all 246
imp 247 83
= 236 243
imp 249 83
all 250
imp 251 83
+ 96 1
s 253
+ 254 0
+ 130 96
= 255 256
imp 257 83
all 258
imp 259 83
+ 256 0
= 261 8
imp 262 83
all 263
imp 264 83
= 255 8
imp 266 83
all 267
imp 268 83
imp 265 269
imp 260 270
+ 111 1
s 272
+ 273 0
= 274 20
imp 275 83
all 276
imp 277 83
= 274 8
imp 279 83
all 280
imp 281 83
imp 92 282
imp 278 283
all 284
+ 147 8
s 241
spec 109 287 231
spec 285 286 288
spec 271 241 289
+ 287 0
= 291 286
spec 250 0 231
+ 235 8
= 294 0
* 54 8
+ 296 54
+ 55 297
= 0 243
= 243 0
* 1 8
+ 301 54
+ 55 302
+ 296 1
+ 51 304
+ 303 305
+ 302 304
= 307 297
+ 54 1
= 309 54
+ 191 54
* 54 20
+ 312 1
+ 311 313
+ 312 54
= 314 315
+ 55 311
+ 51 313
+ 317 318
+ 55 315
= 319 320
imp 316 321
imp 310 322
* 1 96
+ 324 54
* 54 96
+ 326 1
+ 325 327
= 328 8
+ 55 325
+ 51 327
+ 330 331
+ 55 8
= 332 333
imp 329 334
imp 310 335
all 336
= 309 20
* 1 111
+ 339 54
* 54 111
+ 341 1
+ 340 342
= 343 8
+ 55 340
+ 51 342
+ 345 346
= 347 209
imp 344 348
imp 338 349
all 350
all 351
* 1 199
+ 353 54
+ 354 96
= 355 8
+ 55 354
+ 51 96
+ 357 358
= 359 209
imp 356 360
imp 338 361
all 362
all 363
all 364
+ 55 111
+ 366 358
= 367 209
imp 203 368
imp 338 369
all 370
all 371
all 372
all 373
+ 54 199
= 375 20
+ 366 207
= 377 209
imp 203 378
imp 376 379
all 380
all 381
all 382
all 383
all 384
spec 218 54 231
spec 385 1 386
spec 374 302 387
spec 365 304 388
spec 352 54 389
spec 337 297 390
spec 323 0 391
spec 3 54 231
mp 310 392 393
+ 1 54
= 395 54
+ 51 54
+ 55 1
+ 397 398
+ 55 54
= 399 400
imp 310 401
imp 396 402
= 309 8
= 399 333
imp 404 405
imp 396 406
all 407
= 395 20
= 399 209
imp 404 410
imp 409 411
all 412
all 413
+ 54 96
= 415 8
+ 55 96
+ 397 417
= 418 209
imp 416 419
imp 409 420
all 421
all 422
all 423
+ 51 111
+ 425 417
= 426 209
imp 203 427
imp 409 428
all 429
all 430
all 431
all 432
+ 1 199
= 434 20
+ 425 207
= 436 209
imp 203 437
imp 435 438
all 439
all 440
all 441
all 442
all 443
spec 218 1 231
spec 444 54 445
spec 433 54 446
spec 424 1 447
spec 414 54 448
spec 408 54 449
spec 403 8 450
spec 6 54 231
mp 396 451 452
mp 310 453 393
mp 308 394 454
= 8 305
= 147 303
+ 296 311
= 9 458
+ 458 0
= 243 460
imp 179 461
imp 459 462
= 130 8
= 96 0
= 256 11
imp 465 466
imp 464 467
all 468
s 96
= 470 8
+ 470 20
= 472 11
imp 179 473
imp 471 474
all 475
all 476
spec 186 147 231
spec 477 8 478
spec 469 303 479
spec 463 305 480
= 9 0
+ 54 8
= 483 0
+ 51 302
+ 301 1
+ 55 486
+ 485 487
+ 302 486
= 489 302
+ 191 1
+ 311 491
= 492 311
+ 51 311
+ 55 491
+ 494 495
= 496 317
imp 493 497
imp 396 498
+ 324 1
+ 325 500
= 501 8
+ 51 325
+ 55 500
+ 503 504
= 505 333
imp 502 506
imp 396 507
all 508
+ 339 1
+ 340 510
= 511 8
+ 51 340
+ 55 510
+ 513 514
= 515 209
imp 512 516
imp 409 517
all 518
all 519
+ 51 354
+ 521 417
= 522 209
imp 356 523
imp 409 524
all 525
all 526
all 527
spec 433 302 446
spec 528 486 529
spec 520 54 530
spec 509 302 531
spec 499 0 532
mp 396 533 452
+ 1 1
= 535 1
+ 51 1
+ 397 537
= 538 397
imp 310 539
imp 536 540
+ 51 8
= 538 542
imp 404 543
imp 536 544
all 545
= 535 20
= 538 209
imp 404 548
imp 547 549
all 550
all 551
+ 397 358
= 553 209
imp 416 554
imp 547 555
all 556
all 557
all 558
+ 425 358
= 560 209
imp 203 561
imp 547 562
all 563
all 564
all 565
all 566
spec 444 1 445
spec 567 54 568
spec 559 1 569
spec 552 1 570
spec 546 54 571
spec 541 8 572
spec 3 1 231
mp 536 573 574
mp 310 575 393
mp 490 534 576
= 0 487
= 54 485
+ 301 311
= 54 580
+ 580 0
= 483 582
imp 88 583
imp 581 584
= 54 8
+ 54 20
= 587 11
imp 179 588
imp 586 589
all 590
all 591
spec 186 54 231
spec 592 0 593
spec 591 485 594
spec 585 487 595
= 54 302
= 54 0
+ 301 0
= 54 599
imp 598 600
spec 196 0 231
spec 195 54 602
spec 601 302 603
= 54 54
= 54 192
imp 598 606
+ 324 0
= 8 608
imp 88 609
all 610
spec 196 8 231
spec 611 54 612
spec 607 54 613
refl 54
law 615
mp 605 614 616
mp 597 604 617
mp 579 596 618
+ 296 491
= 0 620
= 620 0
add0 0
law 623
+ 0 486
+ 8 491
= 626 11
= 491 0
add0 1
law 629
= 491 2
spec 52 8 231
refl 486
law 633
subst 631 301 1 632 634
subst 628 535 1 630 635
refl 625
law 637
subst 627 486 1 636 638
+ 0 491
= 620 640
spec 56 0 231
refl 487
law 643
subst 641 55 0 642 644
subst 622 625 2 639 645
subst 622 2 0 624 646
subst 621 487 0 647 644
mp 578 619 648
subst 484 488 303 577 649
spec 189 0 231
subst 482 188 303 650 651
mp 457 481 652
+ 301 313
= 0 654
= 654 0
+ 1 8
spec 6 8 231
+ 1 304
+ 1 313
= 660 5
= 313 0
add0 8
law 663
= 313 2
spec 56 8 231
refl 304
law 667
subst 665 296 8 666 668
subst 662 241 8 664 669
refl 659
law 671
subst 661 304 8 670 672
+ 0 313
= 654 674
spec 52 0 231
refl 305
law 677
subst 675 51 1 676 678
subst 656 659 657 673 679
subst 656 657 8 658 680
subst 655 305 8 681 678
mp 456 653 682
subst 300 306 298 455 683
refl 286
law 685
subst 299 286 298 684 686
+ 51 297
+ 688 487
+ 297 486
= 690 297
+ 315 491
= 692 315
+ 51 315
+ 694 495
= 695 320
imp 693 696
imp 396 697
+ 326 54
+ 699 500
= 700 8
+ 51 699
+ 702 504
= 703 333
imp 701 704
imp 396 705
all 706
+ 341 54
+ 708 510
= 709 8
+ 51 708
+ 711 514
= 712 209
imp 710 713
imp 409 714
all 715
all 716
* 54 199
+ 718 54
+ 719 96
= 720 8
+ 51 719
+ 722 417
= 723 209
imp 721 724
imp 409 725
all 726
all 727
all 728
spec 433 297 446
spec 729 486 730
spec 717 54 731
spec 707 297 732
spec 698 0 733
mp 396 734 452
+ 400 537
= 736 400
imp 310 737
imp 310 738
= 736 333
imp 404 740
imp 310 741
all 742
= 736 209
imp 404 744
imp 338 745
all 746
all 747
+ 400 358
= 749 209
imp 416 750
imp 338 751
all 752
all 753
all 754
spec 374 54 387
spec 755 1 756
spec 748 54 757
spec 743 54 758
spec 739 8 759
mp 310 760 393
mp 310 761 393
mp 691 735 762
= 287 688
+ 301 315
= 235 765
+ 765 0
= 294 767
imp 88 768
imp 766 769
= 254 8
+ 254 20
= 772 11
imp 179 773
imp 771 774
all 775
= 273 8
+ 273 20
= 778 11
imp 179 779
imp 777 780
all 781
all 782
spec 186 287 231
spec 783 0 784
spec 776 688 785
spec 770 487 786
= 235 0
+ 54 241
+ 54 234
= 790 0
+ 485 305
+ 494 318
= 793 694
imp 316 794
imp 536 795
+ 503 331
= 797 542
imp 329 798
imp 536 799
all 800
+ 513 346
= 802 209
imp 344 803
imp 547 804
all 805
all 806
+ 521 358
= 808 209
imp 356 809
imp 547 810
all 811
all 812
all 813
spec 567 302 568
spec 814 304 815
spec 807 1 816
spec 801 297 817
spec 796 0 818
mp 536 819 574
mp 308 820 454
= 241 305
= 234 0
= 790 582
imp 823 824
imp 581 825
= 253 0
+ 54 253
= 828 11
imp 827 829
imp 586 830
all 831
spec 592 241 593
spec 832 485 833
spec 826 305 834
mp 579 835 618
+ 51 486
+ 305 837
+ 304 486
= 839 304
+ 313 491
= 841 313
+ 51 491
+ 318 843
= 844 318
imp 842 845
imp 536 846
+ 327 500
= 848 8
+ 51 500
+ 331 850
= 851 542
imp 849 852
imp 536 853
all 854
+ 342 510
= 856 8
+ 51 510
+ 346 858
= 859 209
imp 857 860
imp 547 861
all 862
all 863
+ 718 1
+ 865 96
= 866 8
+ 51 865
+ 868 358
= 869 209
imp 867 870
imp 547 871
all 872
all 873
all 874
spec 567 304 568
spec 875 486 876
spec 864 1 877
spec 855 304 878
spec 847 0 879
mp 536 880 574
+ 398 537
= 882 398
imp 536 883
imp 310 884
= 535 8
= 882 333
imp 886 887
imp 310 888
all 889
= 882 209
imp 886 891
imp 338 892
all 893
all 894
+ 1 96
= 896 8
+ 398 358
= 898 209
imp 897 899
imp 338 900
all 901
all 902
all 903
spec 374 1 387
spec 904 1 905
spec 895 54 906
spec 890 1 907
spec 885 8 908
mp 310 909 393
mp 536 910 574
mp 840 881 911
= 1 837
= 20 654
= 1 0
+ 654 0
= 234 916
imp 915 917
imp 914 918
= 253 11
imp 915 920
imp 178 921
all 922
= 111 8
= 117 11
imp 179 925
imp 924 926
all 927
all 928
spec 186 8 231
spec 929 1 930
spec 923 305 931
spec 919 837 932
mp 456 933 682
= 1 486
= 1 599
imp 915 936
spec 195 1 602
spec 937 486 938
= 1 1
= 1 192
imp 915 941
spec 611 1 612
spec 942 1 943
refl 1
law 945
mp 940 944 946
mp 935 939 947
mp 913 934 948
subst 823 838 305 912 949
mp 822 836 950
subst 791 792 688 821 951
spec 189 241 231
subst 788 789 688 952 953
mp 764 787 954
mp 578 955 648
subst 295 689 298 763 956
subst 295 298 286 687 957
mp 292 293 958
intro 959
mp 252 290 960
= 131 96
imp 962 83
all 963
imp 964 83
= 261 119
imp 966 83
all 967
imp 968 83
imp 105 969
imp 965 970
+ 470 0
= 972 111
imp 973 83
all 974
imp 975 83
+ 472 0
+ 111 8
= 977 978
imp 979 83
all 980
imp 981 83
imp 92 982
imp 976 983
all 984
s 111
+ 986 0
= 987 96
imp 988 83
all 989
imp 990 83
+ 986 20
+ 992 0
= 993 119
imp 994 83
all 995
imp 996 83
imp 92 997
imp 991 998
all 999
all 1000
spec 128 147 231
spec 1001 8 1002
spec 985 8 1003
spec 971 1 1004
mp 174 1005 231
mp 223 1006 231
mp 248 961 1007
mp 240 242 1008
intro 1009
mp 224 233 1010
intro 1011
gen 1012
gen 1013
intro 1014
v n7
* 1016 8
+ 1017 199
* 198 8
+ 1019 111
+ 1018 1020
= 1021 0
* 200 0
+ 1023 202
+ 1016 198
* 1025 8
+ 199 111
+ 1026 1027
= 1028 0
+ 70 202
* 96 8
+ 1031 1027
+ 1031 0
= 1032 1033
refl 1030
law 1035
subst 1034 202 8 231 1036
+ 64 1027
= 1028 1038
refl 1024
law 1040
subst 1039 200 20 231 1041
subst 1029 1030 209 1037 1042
* 0 199
* 0 198
+ 96 111
+ 1045 1046
+ 1044 1047
= 0 1028
+ 1044 1045
+ 1050 1046
* 8 198
* 8 1016
+ 1052 1053
+ 1054 0
+ 1053 0
+ 1052 1056
= 1055 1057
* 20 1016
+ 1059 8
+ 1060 0
+ 1059 11
= 1061 1062
all 1063
spec 26 1044 231
spec 1064 1045 1065
spec 1058 1046 1066
+ 1050 202
+ 1054 1027
= 1069 1055
+ 199 0
+ 0 199
= 1071 1072
spec 18 111 231
spec 1073 96 1074
refl 1068
law 1076
subst 1070 202 1046 1075 1077
+ 0 1027
= 1028 1079
= 1026 0
+ 199 198
* 1082 0
+ 198 1016
* 1084 8
= 1085 0
+ 206 204
+ 1019 1017
= 1088 0
+ 1044 204
+ 1052 1017
+ 1052 0
= 1091 1092
* 1016 0
* 0 1016
= 1094 1095
spec 66 198 231
spec 1096 0 1097
refl 1090
law 1099
subst 1093 204 1045 1098 1100
+ 0 1017
= 1088 1102
= 204 1045
spec 66 199 231
spec 1104 0 1105
refl 1087
law 1107
subst 1103 206 1044 1106 1108
subst 1089 1090 1050 1101 1109
* 1084 0
+ 204 1094
= 1111 1112
+ 1016 8
* 1114 0
+ 1094 59
= 1115 1116
all 1117
spec 80 199 231
spec 1118 198 1119
spec 1113 0 1120
subst 1086 1087 1050 1110 1121
= 1026 64
+ 1016 0
+ 0 1016
= 1124 1125
spec 18 198 231
spec 1126 199 1127
refl 1023
law 1129
subst 1123 200 1082 1128 1130
subst 1081 1083 1050 1122 1131
subst 1080 1023 1050 1132 1041
subst 1029 1068 1051 1078 1133
subst 1029 1051 1048 1067 1134
subst 1049 1024 1048 1135 1041
+ 1045 111
+ 1044 96
+ 1137 1138
+ 1053 199
+ 1052 111
+ 1140 1141
= 1142 0
+ 1044 1046
+ 1045 1144
+ 1053 1092
= 1146 1057
v n8
* 20 1148
+ 1149 11
+ 1149 0
+ 8 1151
= 1150 1152
all 1153
spec 37 1045 231
spec 1154 1044 1155
spec 1147 1046 1156
+ 111 1138
+ 1045 1158
+ 199 1141
+ 1053 1160
= 1161 1056
= 1160 0
+ 1044 202
+ 1052 1027
= 1165 1092
refl 1164
law 1167
subst 1166 202 1046 1075 1168
+ 199 1092
+ 1052 1071
= 1170 1171
+ 198 11
+ 198 0
+ 8 1174
= 1173 1175
all 1176
spec 37 111 231
spec 1177 1044 1178
spec 1172 96 1179
subst 1163 1164 1144 1169 1180
refl 1159
law 1182
subst 1162 1158 1144 1181 1183
+ 1140 0
+ 1053 1071
= 1185 1186
+ 1149 8
+ 1188 0
= 1189 1150
all 1190
spec 26 1045 231
spec 1191 111 1192
spec 1187 1138 1193
subst 1143 1159 1145 1184 1194
subst 1143 1145 1048 1157 1195
+ 1137 207
+ 1140 1020
= 1198 1185
+ 0 111
= 1020 1200
refl 207
law 1202
subst 1201 206 1044 1106 1203
refl 1197
law 1205
subst 1199 207 1138 1204 1206
+ 0 1020
= 1021 1208
= 1018 1072
refl 205
law 1211
subst 1210 204 1045 1098 1212
refl 208
law 1214
subst 1209 205 1137 1213 1215
subst 1022 1197 1139 1207 1216
subst 1022 1139 1048 1196 1217
subst 1022 1048 1024 1136 1218
subst 1022 1024 209 1043 1219
intro 1220
intro 1221
gen 1222
gen 1223
gen 1224
gen 1225
gen 1226
gen 1227
gen 1228
mp 219 1015 1229
intro 1230
+ 324 8
= 0 1232
= 1232 0
spec 6 0 231
= 1232 16
spec 52 20 231
refl 192
law 1238
subst 1236 191 1 1237 1239
subst 1234 5 0 1235 1240
subst 1233 192 0 1241 1239
subst 179 0 192 1242 231
intro 1243
gen 1244
gen 1245
gen 1246
mp 197 1231 1247
intro 1248
+ 0 54
spec 18 0 231
spec 17 54 1251
+ 8 54
= 0 1253
= 1253 0
s 2
= 287 147
refl 1256
law 1258
subst 1257 2 0 624 1259
addS 0 1
law 1261
subst 1255 1256 147 1260 1262
refl 1250
law 1264
subst 1254 1250 147 1263 1265
subst 482 1250 188 1252 1266
gen 1267
mp 190 1249 1268
intro 1269
= 202 0
+ 8 20
+ 20 96
= 1273 28
refl 1272
law 1275
subst 1274 20 0 231 1276
+ 0 96
= 202 1278
refl 180
law 1280
subst 1279 96 8 231 1281
subst 1271 1272 11 1277 1282
intro 1283
intro 1284
gen 1285
gen 1286
gen 1287
gen 1288
mp 187 1270 1289
intro 1290
= 0 8
imp 1292 83
spec 169 0 231
spec 168 8 1294
= 11 96
imp 1296 83
all 1297
imp 1298 83
imp 225 1299
spec 160 8 231
spec 1300 0 1301
mp 154 1302 231
mp 158 1295 1303
imp 179 105
spec 94 8 231
spec 1305 0 1306
refl 0
law 1308
subst 1292 0 8 231 1309
mp 88 1307 1310
mp 92 231 1311
intro 1312
mp 1293 1304 1313
intro 1314
gen 1315
gen 1316
mp 177 1291 1317
intro 1318
= 972 20
imp 1320 83
all 1321
imp 1322 83
spec 152 0 231
mp 146 1324 231
spec 989 0 231
+ 986 8
= 1327 0
= 0 96
= 0 117
refl 119
law 1331
subst 1330 119 20 231 1332
refl 20
law 1334
subst 1329 20 119 1333 1335
= 1327 112
= 0 20
refl 8
law 1339
subst 1338 8 147 231 1340
+ 54 1278
+ 96 147
+ 111 9
= 0 1344
= 1344 0
+ 96 188
+ 111 483
= 1348 0
+ 54 97
+ 54 978
= 1351 188
= 112 1200
spec 18 96 231
spec 1353 0 1354
refl 1350
law 1356
subst 1352 97 1278 1355 1357
+ 111 188
+ 54 112
= 1359 1360
+ 199 11
+ 8 1071
= 1362 1363
all 1364
spec 37 96 231
spec 1365 54 1366
spec 1361 0 1367
subst 1349 1350 1342 1358 1368
= 1344 112
refl 1343
law 1371
subst 1370 147 188 1267 1372
subst 1346 1347 1342 1369 1373
subst 1345 1343 1342 1374 1372
+ 415 0
+ 54 111
+ 1377 8
= 1378 0
+ 1377 0
= 1380 1360
+ 483 0
+ 54 11
= 1382 1383
all 1384
spec 26 54 231
spec 1385 96 1386
spec 1381 0 1387
subst 1379 1350 1342 1358 1388
= 1327 16
= 986 0
+ 96 54
spec 1353 54 1354
+ 111 54
= 0 1394
= 1394 0
= 273 147
add0 96
law 1398
refl 254
law 1400
subst 1397 253 96 1399 1401
addS 96 1
law 1403
subst 1396 254 470 1402 1404
refl 1392
law 1406
subst 1395 1392 470 1405 1407
subst 1391 1392 415 1393 1408
refl 972
law 1410
subst 1390 470 415 1409 1411
subst 1328 1376 1342 1389 1412
subst 1328 1342 1343 1375 1413
subst 1337 147 8 1341 1414
subst 1328 119 20 1336 1415
mp 1320 1326 1416
intro 1417
mp 991 231 1418
intro 1419
gen 1420
mp 150 1325 1421
intro 1422
dne 1423
mp 1323 231 1424
intro 1425
= 96 97
subst 1292 0 1 231 1309
= 0 253
add0 20
law 1430
refl 234
law 1432
subst 1429 234 20 1431 1433
subst 1427 1 0 1428 1434
subst 465 28 8 231 1435
mp 40 231 1436
intro 1437
dne 1438
mp 1323 231 1439
intro 1440
mp 146 1426 1441
intro 1442
dne 1443
mp 1323 231 1444
intro 1445
gen 1446
mp 91 231 1447
intro 1448
dne 1449
intro 1450
intro 1451
gen 1452
gen 1453
mp 170 1319 1454
intro 1455
imp 166 83
= 11 130
imp 1458 83
all 1459
imp 1460 83
imp 1457 1461
all 1462
imp 160 1463
all 1464
imp 86 83
= 11 1
imp 1467 83
all 1468
imp 1469 83
imp 1466 1470
all 1471
ind 160
spec 86 0 231
mp 86 231 1474
intro 1475
dne 1476
intro 1477
gen 1478
mp 1472 1473 1479
= 28 470
imp 1481 83
all 1482
imp 1483 83
= 11 986
imp 1485 83
all 1486
imp 1487 83
spec 137 0 231
spec 136 20 1489
= 112 8
imp 1491 83
all 1492
imp 1493 83
imp 1494 83
= 11 111
imp 1496 83
all 1497
imp 1498 83
imp 1495 1499
spec 1500 0 231
= 987 8
imp 1502 83
all 1503
imp 1504 83
= 987 9
imp 1506 83
all 1507
imp 1508 83
imp 1494 1509
spec 137 20 231
spec 1510 0 1511
mp 105 1512 231
subst 1505 147 8 1341 1513
mp 1323 231 1514
intro 1515
mp 225 1501 1516
mp 1299 1490 1517
subst 1488 147 8 1341 1518
mp 1484 231 1519
intro 1520
gen 1521
mp 150 1325 1522
intro 1523
dne 1524
mp 1461 231 1525
intro 1526
= 11 470
imp 1528 83
all 1529
imp 1530 83
spec 86 9 231
subst 1531 1 0 1428 1532
mp 1461 231 1533
intro 1534
mp 146 1527 1535
intro 1536
dne 1537
intro 1538
gen 1539
intro 1540
gen 1541
mp 1465 1480 1542
mp 161 1456 1543
intro 1544
= 147 1
imp 1546 83
= 9 147
imp 1548 83
all 1549
imp 1550 83
imp 1547 1551
imp 152 1552
all 1553
imp 940 83
= 1 147
imp 1556 83
all 1557
imp 1558 83
imp 1555 1559
ind 152
mp 940 231 946
intro 1562
dne 1563
intro 1564
mp 1560 1561 1565
= 147 147
spec 1549 0 231
refl 147
law 1569
mp 1567 1568 1570
intro 1571
intro 1572
intro 1573
gen 1574
mp 1554 1566 1575
mp 153 1545 1576
intro 1577
nz 0
law 1579
+ 8 147
= 1581 241
+ 0 9
= 1583 2
= 9 1
imp 1584 1585
+ 0 130
= 1587 16
imp 1588 464
all 1589
spec 49 147 231
spec 1590 1 1591
spec 1586 8 1592
+ 20 9
= 1594 0
+ 130 8
= 1596 0
= 0 234
refl 241
law 1599
subst 1598 241 8 664 1600
subst 1597 8 241 1601 231
+ 54 16
= 0 1596
+ 587 8
= 1605 0
+ 54 21
= 1607 188
= 28 45
spec 18 8 231
spec 1609 0 1610
refl 1383
law 1612
subst 1608 11 16 1611 1613
+ 587 0
+ 54 28
= 1615 1616
spec 1385 8 1386
spec 1617 0 1618
subst 1606 1383 1603 1614 1619
= 1596 16
= 130 0
spec 1609 54 1610
+ 20 54
= 0 1624
= 1624 0
= 235 147
refl 287
law 1628
subst 1627 241 8 664 1629
addS 8 1
law 1631
subst 1626 287 9 1630 1632
refl 1253
law 1634
subst 1625 1253 9 1633 1635
subst 1622 1253 483 1623 1636
refl 10
law 1638
subst 1621 9 483 1637 1639
subst 1597 1382 1603 1620 1640
subst 1604 10 1603 1641 1639
+ 8 188
+ 20 483
= 1644 0
+ 20 188
= 1646 1616
+ 96 11
+ 8 97
= 1648 1649
all 1650
spec 37 8 231
spec 1651 54 1652
spec 1647 0 1653
subst 1645 1383 1603 1614 1654
= 1594 28
refl 1581
law 1657
subst 1656 147 188 1267 1658
subst 1595 1643 1603 1655 1659
subst 1595 1603 10 1642 1660
subst 1595 10 241 1602 1661
mp 1582 1593 1662
mp 1546 1580 1663
mp 83 231 1664
intro 1665
gen 1666
mp 141 231 1667
intro 1668
dne 1669
intro 1670
gen 1671
mp 144 1578 1672
intro 1673
= 972 130
imp 1675 83
all 1676
imp 1677 83
spec 1676 0 231
+ 470 8
= 1680 147
= 0 119
refl 28
law 1683
subst 1682 28 8 231 1684
subst 1338 8 28 1685 1340
= 1680 0
+ 54 45
s 28
s 119
= 0 1690
= 1690 0
+ 45 54
+ 8 96
+ 1694 54
= 1695 0
+ 0 587
= 1643 1383
spec 37 0 231
spec 36 54 1699
spec 1698 20 1700
+ 0 1624
+ 8 1392
= 1703 11
= 97 1278
spec 18 20 231
spec 1705 54 1706
refl 1702
law 1708
subst 1704 1624 587 1707 1709
+ 1694 0
= 1711 1649
spec 26 0 231
spec 25 20 1713
spec 1712 54 1714
subst 1696 1702 1697 1710 1715
subst 1696 1697 1688 1701 1716
s 45
= 0 1695
+ 45 1
s 1720
+ 1694 1
s 1722
= 1723 147
add0 45
law 1725
refl 1721
law 1727
subst 1724 1720 45 1726 1728
addS 45 1
law 1730
subst 1696 1721 1718 1729 1731
refl 1693
law 1733
subst 1719 1693 1718 1732 1734
= 1690 147
spec 1705 0 1706
refl 1689
law 1738
subst 1736 28 45 1737 1739
subst 1692 1718 1693 1735 1740
subst 1692 1693 1688 1717 1741
subst 1691 1689 1688 1742 1739
+ 415 8
= 1744 0
+ 54 119
= 1746 188
refl 1616
law 1748
subst 1747 28 45 1737 1749
= 1376 1350
spec 1385 20 1386
spec 1751 0 1752
subst 1745 1616 1688 1750 1753
= 1680 16
= 470 0
= 0 1392
= 1392 0
= 254 147
refl 235
law 1760
subst 1759 234 20 1431 1761
addS 20 1
law 1763
subst 1758 235 130 1762 1764
refl 1624
law 1766
subst 1757 1624 130 1765 1767
subst 1756 1624 587 1707 1768
refl 131
law 1770
subst 1755 130 587 1769 1771
subst 1687 1615 1688 1754 1772
subst 1687 1688 1689 1743 1773
subst 1681 28 8 1686 1774
mp 132 1679 1775
intro 1776
mp 1678 231 1777
intro 1778
gen 1779
mp 91 231 1780
intro 1781
dne 1782
intro 1783
gen 1784
gen 1785
mp 138 1674 1786
intro 1787
+ 199 96
+ 1789 0
= 1790 117
imp 1791 83
all 1792
imp 1793 83
+ 198 111
+ 1795 0
= 1796 1789
imp 1797 83
all 1798
imp 1799 83
+ 1789 11
= 1801 117
spec 1798 11 231
+ 1795 21
= 1804 1278
+ 199 8
= 0 199
+ 198 20
= 0 1808
refl 1806
law 1810
subst 1809 1806 111 231 1811
refl 111
law 1813
subst 1807 111 1806 1812 1814
+ 1808 0
= 1804 1816
= 0 978
refl 97
law 1819
subst 1818 97 20 231 1820
subst 1329 20 97 1821 1335
= 1804 0
+ 96 199
+ 8 1824
+ 0 1825
+ 1806 97
+ 1808 978
= 0 1828
= 1828 0
+ 8 199
+ 1831 1278
+ 20 198
+ 8 111
+ 1833 1834
= 1835 0
+ 0 1824
+ 8 1837
spec 1651 0 1652
spec 35 1824 1839
+ 199 1278
+ 8 1841
+ 198 1834
+ 20 1843
= 1844 28
= 1843 0
+ 0 1789
+ 8 1795
= 1848 11
+ 0 198
= 1174 1850
spec 18 199 231
spec 1851 96 1852
refl 1847
law 1854
subst 1849 1789 1824 1853 1855
+ 1016 11
+ 8 1124
= 1857 1858
all 1859
spec 37 199 231
spec 1860 0 1861
spec 1176 96 1862
subst 1846 1847 1837 1856 1863
refl 1842
law 1865
subst 1845 1841 1837 1864 1866
+ 1833 0
+ 20 1174
= 1868 1869
+ 119 0
= 1871 1648
all 1872
spec 26 8 231
spec 1873 199 1874
spec 1870 1278 1875
subst 1836 1842 1838 1867 1876
subst 1836 1838 1826 1840 1877
+ 1831 97
+ 1833 978
= 1880 1868
refl 1879
law 1882
subst 1881 97 1278 1355 1883
+ 0 978
= 1828 1885
spec 1851 8 1852
refl 1827
law 1888
subst 1886 1806 1831 1887 1889
subst 1830 1879 1832 1884 1890
subst 1830 1832 1826 1878 1891
subst 1829 1827 1826 1892 1889
+ 1824 16
+ 111 198
+ 1895 1272
= 1896 0
+ 0 1831
+ 96 1898
+ 8 1833
+ 111 1900
= 1901 0
+ 96 1831
+ 0 1903
+ 111 1833
+ 8 1905
= 1906 11
+ 111 28
+ 20 112
= 1908 1909
spec 1365 8 1366
spec 1910 199 1911
refl 1904
law 1913
subst 1907 1903 1825 1912 1914
+ 111 11
+ 8 112
= 1916 1917
spec 1365 0 1366
spec 1918 1831 1919
subst 1902 1904 1826 1915 1920
+ 199 16
+ 96 1922
+ 198 1272
+ 111 1924
= 1925 112
= 1924 0
+ 0 1806
+ 8 1808
= 1929 11
refl 1928
law 1931
subst 1930 1806 1831 1887 1932
spec 1176 8 1862
subst 1927 1928 1898 1933 1934
refl 1923
law 1936
subst 1926 1922 1898 1935 1937
+ 1895 0
+ 111 1174
= 1939 1940
+ 1806 0
= 1942 1362
all 1943
spec 26 96 231
spec 1944 199 1945
spec 1941 16 1946
subst 1897 1923 1899 1938 1947
subst 1897 1899 1826 1921 1948
+ 1824 11
+ 1895 21
= 1951 1939
refl 1950
law 1953
subst 1952 11 16 1611 1954
+ 0 21
= 1804 1956
refl 1801
law 1958
subst 1957 1789 1824 1853 1959
subst 1823 1950 1894 1955 1960
subst 1823 1894 1826 1949 1961
subst 1823 1826 1827 1893 1962
subst 1817 97 20 1822 1963
subst 1805 1806 111 1815 1964
mp 1802 1803 1965
intro 1966
mp 1800 231 1967
intro 1968
gen 1969
mp 100 231 1970
intro 1971
dne 1972
mp 1794 231 1973
intro 1974
gen 1975
mp 115 231 1976
intro 1977
dne 1978
intro 1979
intro 1980
gen 1981
gen 1982
gen 1983
gen 1984
mp 129 1788 1985
intro 1986
= 112 20
imp 1988 83
all 1989
imp 1990 83
= 1071 96
imp 1992 83
all 1993
imp 1994 83
= 1916 20
spec 1993 11 231
+ 199 21
= 1998 0
= 1998 16
= 0 111
+ 199 20
= 0 2002
refl 978
law 2004
subst 2003 978 96 231 2005
refl 96
law 2007
subst 2001 96 978 2006 2008
+ 0 1834
+ 978 0
+ 2002 8
= 0 2012
= 2012 0
+ 1834 0
+ 20 199
+ 2016 8
= 2017 0
+ 8 1200
spec 35 111 1839
+ 20 1806
= 2021 28
spec 1073 0 1074
refl 1917
law 2024
subst 2022 112 1200 2023 2025
+ 2016 0
+ 20 1071
= 2027 2028
spec 1873 111 1874
spec 2029 0 2030
subst 2018 1917 2019 2026 2031
subst 2018 2019 2010 2020 2032
= 2012 16
spec 1073 8 1074
refl 2011
law 2036
subst 2034 978 1834 2035 2037
subst 2014 2015 2010 2033 2038
subst 2013 2011 2010 2039 2037
+ 111 16
+ 199 1272
= 2042 0
+ 8 2002
= 2044 11
refl 1885
law 2046
subst 2045 978 1834 2035 2047
spec 1177 0 1178
spec 1364 8 2049
subst 2043 1885 2010 2048 2050
= 1998 1071
refl 1916
law 2053
subst 2052 11 16 1611 2054
subst 1999 2041 2010 2051 2055
subst 1999 2010 2011 2040 2056
subst 2000 978 96 2009 2057
subst 1999 97 20 1822 2058
mp 1996 1997 2059
intro 2060
mp 1995 231 2061
intro 2062
gen 2063
mp 100 231 2064
intro 2065
dne 2066
mp 1991 231 2067
intro 2068
gen 2069
mp 100 231 2070
intro 2071
dne 2072
intro 2073
intro 2074
gen 2075
gen 2076
gen 2077
mp 110 1987 2078
intro 2079
= 241 0
spec 90 1 231
subst 823 8 0 231 664
mp 2081 2082 2083
intro 2084
intro 2085
gen 2086
gen 2087
mp 95 2080 2088
intro 2089
spec 84 0 231
mp 6 2091 1235
intro 2092
gen 2093
mp 87 2090 2094
intro 2095
* 180 8
= 2097 0
* 0 21
* 8 180
= 2100 0
* 0 20
+ 2102 64
* 8 96
* 8 20
+ 2104 2105
= 2106 0
+ 70 64
+ 1031 2105
= 2109 1033
spec 66 0 231
spec 65 8 2111
refl 2108
law 2113
subst 2110 64 59 2112 2114
+ 0 2105
= 2106 2116
spec 65 20 2111
refl 2103
law 2119
subst 2117 2102 70 2118 2120
subst 2107 2108 77 2115 2121
* 8 97
+ 2104 59
= 2123 2124
spec 74 0 231
spec 73 20 2126
spec 2125 8 2127
subst 2101 2103 77 2122 2128
* 180 0
* 0 180
= 2130 2131
spec 66 21 231
spec 2132 0 2133
subst 2098 2099 77 2129 2134
gen 2135
gen 2136
gen 2137
mp 81 2096 2138
intro 2139
* 20 1581
* 20 147
+ 69 2142
= 2141 2143
imp 72 2144
all 2145
* 8 2
* 8 1
+ 59 2148
= 2147 2149
ind 72
* 20 241
= 2152 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2156 2157
* 20 1
= 0 2159
mul0 8
law 2161
refl 2148
law 2163
subst 2160 2148 1 2162 2164
refl 2155
law 2166
subst 2158 1 2148 2165 2167
= 0 2156
add0 59
law 2170
subst 2169 2155 59 2171 2167
subst 2154 2155 2149 2168 2172
= 2152 70
refl 2147
law 2175
subst 2174 2 0 624 2176
subst 2153 59 2149 2173 2177
mp 2150 2151 2178
* 96 1594
= 2180 0
* 20 12
s 21
* 96 2183
= 2184 0
+ 68 20
* 96 21
+ 2187 96
= 2188 0
+ 71 20
* 96 20
+ 2191 1031
+ 2192 96
= 2193 0
+ 70 20
+ 69 2195
+ 1031 96
+ 2191 2197
+ 2191 0
= 2198 2199
* 96 9
= 0 2201
mulS 20 0
law 2203
refl 2142
law 2205
subst 2202 2142 2195 2204 2206
refl 2196
law 2208
subst 2200 2195 2142 2207 2209
+ 2192 0
+ 2191 1033
= 2211 2212
* 111 96
+ 2214 8
+ 2215 0
+ 2214 11
= 2216 2217
all 2218
spec 26 69 231
spec 2219 70 2220
spec 2213 20 2221
subst 2194 2196 2143 2210 2222
= 2188 1278
refl 2186
law 2225
subst 2224 68 71 231 2226
subst 2189 2190 2143 2223 2227
mulS 20 11
law 2229
subst 2185 2186 2143 2228 2230
* 96 0
= 2180 2232
addS 8 0
law 2234
refl 2141
law 2236
subst 2233 1581 12 2235 2237
subst 2181 2182 2143 2231 2238
intro 2239
gen 2240
mp 2146 2179 2241
gen 2242
gen 2243
mp 75 2140 2244
intro 2245
* 8 147
* 147 8
= 2247 2248
imp 65 2249
all 2250
* 0 1
= 2252 51
ind 65
= 2148 0
= 0 301
refl 51
law 2257
subst 2256 51 1 676 2258
mul0 0
law 2260
subst 2255 1 51 2259 2261
mp 2253 2254 2262
* 20 9
= 2264 0
+ 59 8
+ 69 20
= 2267 0
+ 64 8
* 9 20
= 0 2270
spec 62 0 231
spec 61 8 2272
refl 2248
law 2274
subst 2271 2248 2269 2273 2275
= 2267 45
refl 2266
law 2278
subst 2277 59 64 231 2279
subst 2268 2269 2248 2276 2280
mulS 8 0
law 2282
subst 2265 2266 2248 2281 2283
intro 2284
gen 2285
mp 2251 2263 2286
gen 2287
mp 67 2246 2288
intro 2289
* 9 147
+ 2247 147
= 2291 2292
imp 61 2293
all 2294
* 147 1
+ 2252 1
= 2296 2297
ind 61
* 9 1
= 2300 0
+ 2148 1
= 0 2302
add0 2252
law 2304
refl 2297
law 2306
subst 2303 2297 2252 2305 2307
= 0 2148
refl 2252
law 2310
subst 2309 2252 1 2261 2311
subst 915 2252 2297 2308 2312
mul0 147
law 2314
subst 2301 1 2297 2313 2315
mp 2298 2299 2316
* 130 9
= 2318 0
+ 58 9
* 130 8
+ 2321 130
= 2322 0
+ 60 9
+ 69 8
+ 2325 130
= 2326 0
+ 60 8
s 2328
+ 2325 20
s 2330
= 2331 0
+ 2266 0
s 2333
+ 2267 8
s 2335
= 2336 0
+ 2266 147
+ 2267 9
= 2339 1583
= 0 2264
refl 2247
law 2342
subst 2341 2247 2266 2283 2343
refl 2338
law 2345
subst 2340 2266 2247 2344 2346
= 0 2339
addS 2266 0
law 2349
subst 2348 2338 2334 2350 2346
subst 2337 2338 2292 2347 2351
= 2331 147
+ 2325 0
+ 2157 8
= 2354 2355
+ 2191 8
+ 2357 0
+ 2199 8
= 2358 2359
all 2360
spec 32 59 231
spec 2361 0 2362
spec 2356 8 2363
refl 2329
law 2365
subst 2353 2328 2333 2364 2366
subst 2332 2334 2292 2352 2367
addS 60 8
law 2369
subst 2327 2329 2292 2368 2370
= 2322 1587
refl 2320
law 2373
subst 2372 58 60 231 2374
subst 2323 2324 2292 2371 2375
mulS 9 0
law 2377
subst 2319 2320 2292 2376 2378
intro 2379
gen 2380
mp 2295 2317 2381
gen 2382
mp 63 2290 2383
intro 2384
* 54 147
= 2386 147
imp 56 2387
all 2388
* 54 1
= 2390 1
ind 56
mul0 54
law 2393
mp 2391 2392 2394
* 54 9
= 2396 0
= 297 0
s 398
s 304
= 2400 0
s 55
s 296
= 2403 147
refl 2402
law 2405
subst 2404 55 0 231 2406
= 2400 147
add0 55
law 2409
refl 2399
law 2411
subst 2408 398 55 2410 2412
subst 2401 2402 147 2407 2413
addS 55 1
law 2415
subst 2398 2399 147 2414 2416
mulS 54 0
law 2418
subst 2397 400 147 2417 2419
intro 2420
gen 2421
mp 2389 2395 2422
mp 57 2385 2423
intro 2424
* 1 147
= 2426 1
imp 52 2427
all 2428
* 1 1
= 2430 1
ind 52
mul0 1
law 2433
mp 2431 2432 2434
* 1 9
= 2436 0
= 486 0
add0 51
law 2439
subst 2438 51 1 231 2440
mulS 1 0
law 2442
subst 2437 537 1 2441 2443
intro 2444
gen 2445
mp 2429 2435 2446
mp 53 2425 2447
intro 2448
= 97 28
= 96 20
imp 2450 2451
= 112 11
imp 2453 924
all 2454
spec 43 20 231
spec 2455 8 2456
spec 2452 0 2457
= 119 0
= 1694 0
spec 17 8 1251
subst 2460 16 11 2461 231
subst 2459 45 11 2462 1737
mp 39 2458 2463
intro 2464
gen 2465
gen 2466
gen 2467
mp 50 2449 2468
intro 2469
+ 20 147
= 2471 1581
imp 2472 40
imp 41 2473
all 2474
= 241 2
imp 2476 88
ind 41
subst 823 2 0 624 231
subst 179 241 0 2479 1601
intro 2480
mp 2477 2478 2481
= 1689 12
inj 28 11
law 2484
+ 96 9
= 2486 0
subst 2487 1581 12 2235 231
= 0 2486
addS 20 0
law 2490
refl 2471
law 2492
subst 2489 2471 1689 2491 2493
subst 1692 2471 12 2488 2494
mp 2483 2485 2495
mp 39 231 2496
intro 2497
intro 2498
gen 2499
mp 2475 2482 2500
gen 2501
gen 2502
mp 44 2470 2503
intro 2504
+ 96 21
= 2506 0
+ 180 8
= 2508 0
+ 1272 0
+ 1273 0
+ 20 97
= 2511 2512
spec 1873 20 1874
spec 2513 0 2514
= 2508 16
spec 1705 8 1706
refl 22
law 2518
subst 2516 21 1272 2517 2519
subst 2509 2510 34 2515 2520
= 0 2508
+ 180 0
+ 96 28
= 2523 2524
= 2011 1916
all 2526
spec 26 20 231
spec 2527 8 2528
spec 2525 0 2529
subst 2522 22 23 2530 2519
subst 2507 22 34 2521 2531
gen 2532
gen 2533
gen 2534
mp 38 2505 2535
intro 2536
+ 20 16
+ 119 20
= 0 2539
spec 2527 0 2528
spec 1872 8 2541
refl 29
law 2543
subst 2540 29 2538 2542 2544
= 2506 97
refl 23
law 2547
subst 2546 11 16 1611 2548
subst 2507 2538 29 2545 2549
subst 2509 23 29 2550 2530
gen 2551
gen 2552
gen 2553
mp 33 2537 2554
intro 2555
+ 21 147
+ 20 1581
= 2557 2558
imp 24 2559
all 2560
+ 11 1
+ 8 2
= 2562 2563
ind 24
+ 21 1
= 2566 0
= 21 28
= 0 241
refl 2
law 2570
subst 2569 2 0 624 2571
refl 11
law 2573
subst 2568 0 2 2572 2574
add0 11
law 2576
subst 2567 11 2563 2575 2577
mp 2564 2565 2578
+ 180 9
= 2580 0
s 22
s 2508
= 2583 0
s 23
s 2506
= 2586 0
+ 20 12
+ 96 2183
= 2589 97
= 0 1594
subst 2591 1581 12 2235 1658
refl 2588
law 2593
subst 2590 12 1581 2592 2594
= 0 2589
addS 20 11
law 2597
subst 2596 2588 2585 2598 2594
subst 2587 2588 2558 2595 2599
= 2583 147
refl 2582
law 2602
subst 2601 22 23 231 2603
subst 2584 2585 2558 2600 2604
addS 21 0
law 2606
subst 2581 2582 2558 2605 2607
intro 2608
gen 2609
mp 2561 2579 2610
gen 2611
gen 2612
mp 27 2556 2613
intro 2614
= 1581 286
imp 17 2616
all 2617
= 2 5
ind 17
= 0 657
refl 5
law 2622
subst 2621 5 0 1235 2623
subst 2081 0 5 2624 624
mp 2619 2620 2625
= 2183 0
s 16
spec 14 0 231
spec 13 8 2629
subst 299 286 2628 2630 686
= 2183 147
refl 12
law 2633
subst 2632 11 16 231 2634
subst 2627 2628 286 2631 2635
subst 1595 12 286 2636 2235
intro 2637
gen 2638
mp 2618 2626 2639
gen 2640
mp 19 2615 2641
intro 2642
+ 9 147
s 1581
= 2644 2645
imp 13 2646
all 2647
+ 147 1
= 2649 1256
ind 13
+ 9 1
= 2652 0
subst 1548 0 2 2572 1570
add0 147
law 2655
subst 2653 147 1256 2654 2656
mp 2650 2651 2657
+ 130 9
= 2659 0
s 10
s 1596
= 2662 0
s 12
s 2183
= 2665 147
refl 2664
law 2667
subst 2666 12 1581 2592 2668
= 2662 147
refl 2661
law 2671
subst 2670 10 12 231 2672
subst 2663 2664 2645 2669 2673
addS 9 0
law 2675
subst 2660 2661 2645 2674 2676
intro 2677
gen 2678
mp 2648 2658 2679
gen 2680
mp 15 2643 2681
intro 2682
+ 1 147
= 2684 147
imp 6 2685
all 2686
ind 6
mp 536 2688 630
+ 1 9
= 2690 0
s 5
s 657
= 2693 147
refl 2692
law 2695
subst 2694 5 0 231 2696
addS 1 0
law 2698
subst 2691 2692 147 2697 2699
intro 2700
gen 2701
mp 2687 2689 2702
mp 7 2683 2703
intro 2704
gen 624
mp 4 2705 2706"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0))))) :=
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
