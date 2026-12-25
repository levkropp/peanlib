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


namespace Replay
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
= 2 0
imp 10 6
imp 9 11
all 12
all 13"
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
= 8 0
= 28 8
bot
imp 83 84
all 85
imp 86 84
imp 82 87
all 88
all 89
v n3
+ 91 0
= 92 20
imp 93 84
all 94
imp 95 84
= 92 8
imp 97 84
all 98
imp 99 84
imp 87 100
imp 96 101
all 102
all 103
all 104
v n4
+ 106 0
= 107 91
imp 108 84
all 109
imp 110 84
+ 106 20
+ 112 0
+ 91 8
= 113 114
imp 115 84
all 116
imp 117 84
imp 87 118
imp 111 119
all 120
all 121
all 122
all 123
= 10 8
imp 125 84
all 126
imp 127 84
imp 128 84
all 129
= 91 8
= 20 0
+ 91 20
= 133 11
imp 132 134
imp 131 135
all 136
all 137
all 138
all 139
s 0
+ 54 0
= 141 142
all 143
* 1 20
+ 145 0
= 8 146
imp 82 147
all 148
all 149
all 150
v n6
v n5
+ 152 153
= 154 20
+ 106 91
= 156 8
* 152 0
+ 158 106
* 153 0
+ 160 91
+ 159 161
+ 70 8
= 162 163
imp 157 164
imp 155 165
all 166
all 167
all 168
all 169
all 170
all 171
all 172
s 21
+ 174 0
= 175 21
imp 176 84
all 177
imp 178 84
hyp
spec 129 11 180
+ 9 20
+ 182 0
= 183 21
imp 184 84
all 185
imp 186 84
= 175 182
imp 188 84
all 189
imp 190 84
s 133
+ 192 0
s 20
+ 194 91
= 193 195
imp 196 84
all 197
imp 198 84
+ 195 0
= 200 8
imp 201 84
all 202
imp 203 84
= 193 8
imp 205 84
all 206
imp 207 84
imp 204 208
imp 199 209
s 156
+ 211 0
= 212 20
imp 213 84
all 214
imp 215 84
= 212 8
imp 217 84
all 218
imp 219 84
imp 87 220
imp 216 221
all 222
+ 141 8
spec 104 12 180
spec 223 224 225
spec 210 11 226
+ 12 1
= 228 224
spec 189 1 180
+ 174 1
= 231 0
* 54 8
+ 233 54
+ 55 234
= 0 182
= 182 0
* 1 8
+ 238 54
+ 55 239
+ 233 1
+ 51 241
+ 240 242
+ 239 241
= 244 234
+ 54 1
= 246 54
+ 145 54
* 54 20
+ 249 1
+ 248 250
+ 249 54
= 251 252
+ 55 248
+ 51 250
+ 254 255
+ 55 252
= 256 257
imp 253 258
imp 247 259
* 1 91
+ 261 54
* 54 91
+ 263 1
+ 262 264
= 265 8
+ 55 262
+ 51 264
+ 267 268
+ 55 8
= 269 270
imp 266 271
imp 247 272
all 273
= 246 20
* 1 106
+ 276 54
* 54 106
+ 278 1
+ 277 279
= 280 8
+ 55 277
+ 51 279
+ 282 283
= 284 163
imp 281 285
imp 275 286
all 287
all 288
* 1 153
+ 290 54
+ 291 91
= 292 8
+ 55 291
+ 51 91
+ 294 295
= 296 163
imp 293 297
imp 275 298
all 299
all 300
all 301
+ 55 106
+ 303 295
= 304 163
imp 157 305
imp 275 306
all 307
all 308
all 309
all 310
+ 54 153
= 312 20
+ 303 161
= 314 163
imp 157 315
imp 313 316
all 317
all 318
all 319
all 320
all 321
spec 172 54 180
spec 322 1 323
spec 311 239 324
spec 302 241 325
spec 289 54 326
spec 274 234 327
spec 260 0 328
spec 3 54 180
mp 247 329 330
+ 1 54
= 332 54
+ 51 54
+ 55 1
+ 334 335
+ 55 54
= 336 337
imp 247 338
imp 333 339
= 246 8
= 336 270
imp 341 342
imp 333 343
all 344
= 332 20
= 336 163
imp 341 347
imp 346 348
all 349
all 350
+ 54 91
= 352 8
+ 55 91
+ 334 354
= 355 163
imp 353 356
imp 346 357
all 358
all 359
all 360
+ 51 106
+ 362 354
= 363 163
imp 157 364
imp 346 365
all 366
all 367
all 368
all 369
+ 1 153
= 371 20
+ 362 161
= 373 163
imp 157 374
imp 372 375
all 376
all 377
all 378
all 379
all 380
spec 172 1 180
spec 381 54 382
spec 370 54 383
spec 361 1 384
spec 351 54 385
spec 345 54 386
spec 340 8 387
spec 6 54 180
mp 333 388 389
mp 247 390 330
mp 245 331 391
= 8 242
= 141 240
+ 233 248
= 9 395
+ 395 0
= 182 397
imp 132 398
imp 396 399
= 194 8
= 91 0
= 195 11
imp 402 403
imp 401 404
all 405
s 91
= 407 8
+ 407 20
= 409 11
imp 132 410
imp 408 411
all 412
all 413
spec 139 141 180
spec 414 8 415
spec 406 240 416
spec 400 242 417
= 9 0
+ 54 8
= 420 0
+ 51 239
+ 238 1
+ 55 423
+ 422 424
+ 239 423
= 426 239
+ 145 1
+ 248 428
= 429 248
+ 51 248
+ 55 428
+ 431 432
= 433 254
imp 430 434
imp 333 435
+ 261 1
+ 262 437
= 438 8
+ 51 262
+ 55 437
+ 440 441
= 442 270
imp 439 443
imp 333 444
all 445
+ 276 1
+ 277 447
= 448 8
+ 51 277
+ 55 447
+ 450 451
= 452 163
imp 449 453
imp 346 454
all 455
all 456
+ 51 291
+ 458 354
= 459 163
imp 293 460
imp 346 461
all 462
all 463
all 464
spec 370 239 383
spec 465 423 466
spec 457 54 467
spec 446 239 468
spec 436 0 469
mp 333 470 389
+ 1 1
= 472 1
+ 51 1
+ 334 474
= 475 334
imp 247 476
imp 473 477
+ 51 8
= 475 479
imp 341 480
imp 473 481
all 482
= 472 20
= 475 163
imp 341 485
imp 484 486
all 487
all 488
+ 334 295
= 490 163
imp 353 491
imp 484 492
all 493
all 494
all 495
+ 362 295
= 497 163
imp 157 498
imp 484 499
all 500
all 501
all 502
all 503
spec 381 1 382
spec 504 54 505
spec 496 1 506
spec 489 1 507
spec 483 54 508
spec 478 8 509
spec 3 1 180
mp 473 510 511
mp 247 512 330
mp 427 471 513
= 0 424
= 54 422
+ 238 248
= 54 517
+ 517 0
= 420 519
imp 82 520
imp 518 521
= 54 8
+ 54 20
= 524 11
imp 132 525
imp 523 526
all 527
all 528
spec 139 54 180
spec 529 0 530
spec 528 422 531
spec 522 424 532
= 54 239
= 54 0
+ 238 0
= 54 536
imp 535 537
spec 150 0 180
spec 149 54 539
spec 538 239 540
= 54 54
= 54 146
imp 535 543
+ 261 0
= 8 545
imp 82 546
all 547
spec 150 8 180
spec 548 54 549
spec 544 54 550
refl 54
law 552
mp 542 551 553
mp 534 541 554
mp 516 533 555
+ 233 428
= 0 557
= 557 0
add0 0
law 560
+ 0 423
+ 8 428
= 563 11
= 428 0
add0 1
law 566
= 428 2
spec 52 8 180
refl 423
law 570
subst 568 238 1 569 571
subst 565 472 1 567 572
refl 562
law 574
subst 564 423 1 573 575
+ 0 428
= 557 577
spec 56 0 180
refl 424
law 580
subst 578 55 0 579 581
subst 559 562 2 576 582
subst 559 2 0 561 583
subst 558 424 0 584 581
mp 515 556 585
subst 421 425 240 514 586
spec 143 0 180
subst 419 142 240 587 588
mp 394 418 589
+ 238 250
= 0 591
= 591 0
+ 1 8
spec 6 8 180
+ 1 241
+ 1 250
= 597 5
= 250 0
+ 8 1
add0 8
law 601
= 250 2
spec 56 8 180
refl 241
law 605
subst 603 233 8 604 606
subst 599 600 8 602 607
refl 596
law 609
subst 598 241 8 608 610
+ 0 250
= 591 612
spec 52 0 180
refl 242
law 615
subst 613 51 1 614 616
subst 593 596 594 611 617
subst 593 594 8 595 618
subst 592 242 8 619 616
mp 393 590 620
subst 237 243 235 392 621
refl 224
law 623
subst 236 224 235 622 624
+ 51 423
+ 235 626
+ 234 423
= 628 234
+ 252 428
= 630 252
+ 51 428
+ 257 632
= 633 257
imp 631 634
imp 247 635
+ 263 54
+ 637 437
= 638 8
+ 55 637
+ 51 437
+ 640 641
= 642 270
imp 639 643
imp 247 644
all 645
+ 278 54
+ 647 447
= 648 8
+ 55 647
+ 51 447
+ 650 651
= 652 163
imp 649 653
imp 275 654
all 655
all 656
* 54 153
+ 658 54
+ 659 91
= 660 8
+ 55 659
+ 662 295
= 663 163
imp 661 664
imp 275 665
all 666
all 667
all 668
spec 311 234 324
spec 669 423 670
spec 657 54 671
spec 646 234 672
spec 636 0 673
mp 247 674 330
+ 337 474
= 676 337
imp 247 677
imp 247 678
= 676 270
imp 341 680
imp 247 681
all 682
= 676 163
imp 341 684
imp 275 685
all 686
all 687
+ 337 295
= 689 163
imp 353 690
imp 275 691
all 692
all 693
all 694
spec 311 54 324
spec 695 1 696
spec 688 54 697
spec 683 54 698
spec 679 8 699
mp 247 700 330
mp 247 701 330
mp 629 675 702
= 1 626
= 12 235
+ 233 252
= 174 706
= 1 0
+ 706 0
= 231 709
imp 708 710
imp 707 711
= 192 8
+ 192 1
= 714 11
imp 708 715
imp 713 716
all 717
= 211 8
+ 211 20
= 720 11
imp 132 721
imp 719 722
all 723
all 724
spec 139 12 180
spec 725 1 726
spec 718 235 727
spec 712 626 728
= 174 0
+ 54 11
+ 54 21
= 732 0
+ 55 241
+ 422 734
+ 55 250
+ 431 736
= 737 257
imp 253 738
imp 333 739
+ 55 264
+ 440 741
= 742 270
imp 266 743
imp 333 744
all 745
+ 55 279
+ 450 747
= 748 163
imp 281 749
imp 346 750
all 751
all 752
spec 465 241 466
spec 753 54 754
spec 746 234 755
spec 740 0 756
mp 333 757 389
mp 245 758 391
= 11 734
= 21 0
= 732 519
imp 761 762
imp 518 763
= 133 0
+ 54 133
= 766 11
imp 765 767
imp 523 768
all 769
spec 529 11 530
spec 770 422 771
spec 764 734 772
mp 516 773 555
+ 242 424
+ 241 423
= 776 241
+ 250 428
= 778 250
+ 255 432
= 780 736
imp 779 781
imp 333 782
+ 264 437
= 784 8
+ 268 441
= 786 270
imp 785 787
imp 333 788
all 789
+ 279 447
= 791 8
+ 283 451
= 793 163
imp 792 794
imp 346 795
all 796
all 797
+ 658 1
+ 799 91
= 800 8
+ 51 799
+ 802 354
= 803 163
imp 801 804
imp 346 805
all 806
all 807
all 808
spec 370 241 383
spec 809 423 810
spec 798 54 811
spec 790 241 812
spec 783 0 813
mp 333 814 389
+ 335 474
= 816 335
imp 473 817
imp 247 818
= 472 8
= 816 270
imp 820 821
imp 247 822
all 823
= 816 163
imp 820 825
imp 275 826
all 827
all 828
+ 1 91
= 830 8
+ 335 295
= 832 163
imp 831 833
imp 275 834
all 835
all 836
all 837
spec 311 1 324
spec 838 1 839
spec 829 54 840
spec 824 1 841
spec 819 8 842
mp 247 843 330
mp 473 844 511
mp 777 815 845
= 20 591
+ 591 0
= 21 848
imp 82 849
imp 847 850
= 106 8
= 112 11
imp 132 853
imp 852 854
all 855
all 856
spec 139 8 180
spec 857 0 858
spec 137 242 859
spec 851 424 860
mp 393 861 620
mp 515 862 585
subst 761 775 734 846 863
mp 760 774 864
subst 733 735 235 759 865
spec 143 11 180
subst 730 731 235 866 867
mp 705 729 868
= 1 423
= 1 536
imp 708 871
spec 149 1 539
spec 872 423 873
= 1 1
= 1 146
imp 708 876
spec 548 1 549
spec 877 1 878
refl 1
law 880
mp 875 879 881
mp 870 874 882
mp 704 869 883
subst 232 627 235 703 884
subst 232 235 224 625 885
mp 229 230 886
intro 887
mp 191 227 888
= 10 20
imp 890 84
all 891
imp 892 84
+ 194 0
= 894 91
imp 895 84
all 896
imp 897 84
= 200 114
imp 899 84
all 900
imp 901 84
imp 100 902
imp 898 903
+ 407 0
= 905 106
imp 906 84
all 907
imp 908 84
+ 409 0
+ 106 8
= 910 911
imp 912 84
all 913
imp 914 84
imp 87 915
imp 909 916
all 917
s 106
+ 919 0
= 920 91
imp 921 84
all 922
imp 923 84
+ 919 20
+ 925 0
= 926 114
imp 927 84
all 928
imp 929 84
imp 87 930
imp 924 931
all 932
all 933
spec 123 141 180
spec 934 8 935
spec 918 8 936
spec 904 0 937
mp 893 938 180
imp 132 100
spec 89 8 180
spec 940 0 941
= 0 8
refl 0
law 944
subst 943 0 8 180 945
mp 82 942 946
mp 87 939 947
mp 187 889 948
mp 179 181 949
intro 950
intro 951
gen 952
gen 953
intro 954
v n7
* 956 8
+ 957 153
* 152 8
+ 959 106
+ 958 960
= 961 0
* 154 0
+ 963 156
+ 956 152
* 965 8
+ 153 106
+ 966 967
= 968 0
+ 70 156
* 91 8
+ 971 967
+ 971 0
= 972 973
refl 970
law 975
subst 974 156 8 180 976
+ 64 967
= 968 978
refl 964
law 980
subst 979 154 20 180 981
subst 969 970 163 977 982
* 0 153
* 0 152
+ 91 106
+ 985 986
+ 984 987
= 0 968
+ 984 985
+ 990 986
* 8 152
* 8 956
+ 992 993
+ 994 0
+ 993 0
+ 992 996
= 995 997
* 20 956
+ 999 8
+ 1000 0
+ 999 11
= 1001 1002
all 1003
spec 26 984 180
spec 1004 985 1005
spec 998 986 1006
+ 990 156
+ 994 967
= 1009 995
+ 153 0
+ 0 153
= 1011 1012
spec 18 106 180
spec 1013 91 1014
refl 1008
law 1016
subst 1010 156 986 1015 1017
+ 0 967
= 968 1019
= 966 0
+ 153 152
* 1022 0
+ 152 956
* 1024 8
= 1025 0
+ 160 158
+ 959 957
= 1028 0
+ 984 158
+ 992 957
+ 992 0
= 1031 1032
* 956 0
* 0 956
= 1034 1035
spec 66 152 180
spec 1036 0 1037
refl 1030
law 1039
subst 1033 158 985 1038 1040
+ 0 957
= 1028 1042
= 158 985
spec 66 153 180
spec 1044 0 1045
refl 1027
law 1047
subst 1043 160 984 1046 1048
subst 1029 1030 990 1041 1049
* 1024 0
+ 158 1034
= 1051 1052
+ 956 8
* 1054 0
+ 1034 59
= 1055 1056
all 1057
spec 80 153 180
spec 1058 152 1059
spec 1053 0 1060
subst 1026 1027 990 1050 1061
= 966 64
+ 956 0
+ 0 956
= 1064 1065
spec 18 152 180
spec 1066 153 1067
refl 963
law 1069
subst 1063 154 1022 1068 1070
subst 1021 1023 990 1062 1071
subst 1020 963 990 1072 981
subst 969 1008 991 1018 1073
subst 969 991 988 1007 1074
subst 989 964 988 1075 981
+ 985 106
+ 984 91
+ 1077 1078
+ 993 153
+ 992 106
+ 1080 1081
= 1082 0
+ 984 986
+ 985 1084
+ 993 1032
= 1086 997
v n8
* 20 1088
+ 1089 11
+ 1089 0
+ 8 1091
= 1090 1092
all 1093
spec 37 985 180
spec 1094 984 1095
spec 1087 986 1096
+ 106 1078
+ 985 1098
+ 153 1081
+ 993 1100
= 1101 996
= 1100 0
+ 984 156
+ 992 967
= 1105 1032
refl 1104
law 1107
subst 1106 156 986 1015 1108
+ 153 1032
+ 992 1011
= 1110 1111
+ 152 11
+ 152 0
+ 8 1114
= 1113 1115
all 1116
spec 37 106 180
spec 1117 984 1118
spec 1112 91 1119
subst 1103 1104 1084 1109 1120
refl 1099
law 1122
subst 1102 1098 1084 1121 1123
+ 1080 0
+ 993 1011
= 1125 1126
+ 1089 8
+ 1128 0
= 1129 1090
all 1130
spec 26 985 180
spec 1131 106 1132
spec 1127 1078 1133
subst 1083 1099 1085 1124 1134
subst 1083 1085 988 1097 1135
+ 1077 161
+ 1080 960
= 1138 1125
+ 0 106
= 960 1140
refl 161
law 1142
subst 1141 160 984 1046 1143
refl 1137
law 1145
subst 1139 161 1078 1144 1146
+ 0 960
= 961 1148
= 958 1012
refl 159
law 1151
subst 1150 158 985 1038 1152
refl 162
law 1154
subst 1149 159 1077 1153 1155
subst 962 1137 1079 1147 1156
subst 962 1079 988 1136 1157
subst 962 988 964 1076 1158
subst 962 964 163 983 1159
intro 1160
intro 1161
gen 1162
gen 1163
gen 1164
gen 1165
gen 1166
gen 1167
gen 1168
mp 173 955 1169
intro 1170
+ 261 8
= 0 1172
= 1172 0
spec 6 0 180
= 1172 16
spec 52 20 180
refl 146
law 1178
subst 1176 145 1 1177 1179
subst 1174 5 0 1175 1180
subst 1173 146 0 1181 1179
subst 132 0 146 1182 180
intro 1183
gen 1184
gen 1185
gen 1186
mp 151 1171 1187
intro 1188
+ 0 54
spec 18 0 180
spec 17 54 1191
+ 8 54
= 0 1193
= 1193 0
s 2
s 600
= 1197 141
refl 1196
law 1199
subst 1198 2 0 561 1200
addS 0 1
law 1202
subst 1195 1196 141 1201 1203
refl 1190
law 1205
subst 1194 1190 141 1204 1206
subst 419 1190 142 1192 1207
gen 1208
mp 144 1189 1209
intro 1210
= 156 0
+ 8 20
+ 20 91
= 1214 28
refl 1213
law 1216
subst 1215 20 0 180 1217
+ 0 91
= 156 1219
refl 133
law 1221
subst 1220 91 8 180 1222
subst 1212 1213 11 1218 1223
intro 1224
intro 1225
gen 1226
gen 1227
gen 1228
gen 1229
mp 140 1211 1230
intro 1231
= 141 1
nz 0
law 1234
+ 8 141
= 1236 600
+ 0 9
= 1238 2
= 9 1
imp 1239 1240
+ 0 194
= 1242 16
imp 1243 401
all 1244
spec 49 141 180
spec 1245 1 1246
spec 1241 8 1247
+ 20 9
= 1249 0
+ 194 8
= 1251 0
+ 20 1
= 0 1253
refl 600
law 1255
subst 1254 600 8 602 1256
subst 1252 8 600 1257 180
+ 54 16
= 0 1251
+ 420 0
+ 524 8
= 1262 0
= 732 142
= 28 45
spec 18 8 180
spec 1265 0 1266
refl 731
law 1268
subst 1264 11 16 1267 1269
+ 524 0
+ 54 28
= 1271 1272
= 1261 731
all 1274
spec 26 54 180
spec 1275 8 1276
spec 1273 0 1277
subst 1263 731 1259 1270 1278
= 1251 16
= 194 0
spec 1265 54 1266
+ 20 54
= 0 1283
= 1283 0
s 1253
= 1286 141
refl 1197
law 1288
subst 1287 600 8 602 1289
addS 8 1
law 1291
subst 1285 1197 9 1290 1292
refl 1193
law 1294
subst 1284 1193 9 1293 1295
subst 1281 1193 420 1282 1296
refl 10
law 1298
subst 1280 9 420 1297 1299
subst 1252 1261 1259 1279 1300
subst 1260 10 1259 1301 1299
+ 8 142
+ 20 420
= 1304 0
+ 20 142
= 1306 1272
+ 91 11
+ 8 92
= 1308 1309
all 1310
spec 37 8 180
spec 1311 54 1312
spec 1307 0 1313
subst 1305 731 1259 1270 1314
= 1249 28
refl 1236
law 1317
subst 1316 141 142 1208 1318
subst 1250 1303 1259 1315 1319
subst 1250 1259 10 1302 1320
subst 1250 10 600 1258 1321
mp 1237 1248 1322
mp 1233 1235 1323
mp 84 180 1324
intro 1325
gen 1326
mp 127 180 1327
intro 1328
dne 1329
intro 1330
gen 1331
mp 130 1232 1332
intro 1333
+ 153 91
+ 1335 0
= 1336 112
imp 1337 84
all 1338
imp 1339 84
+ 152 106
+ 1341 0
= 1342 1335
imp 1343 84
all 1344
imp 1345 84
+ 1335 11
= 1347 112
spec 1344 11 180
+ 1341 21
= 1350 1219
+ 153 8
= 0 153
+ 152 20
= 0 1354
refl 1352
law 1356
subst 1355 1352 106 180 1357
refl 106
law 1359
subst 1353 106 1352 1358 1360
+ 1354 0
= 1350 1362
= 0 91
= 0 911
refl 92
law 1366
subst 1365 92 20 180 1367
refl 20
law 1369
subst 1364 20 92 1368 1370
= 1350 0
+ 91 153
+ 8 1373
+ 0 1374
+ 1352 92
+ 1354 911
= 0 1377
= 1377 0
+ 8 153
+ 1380 1219
+ 20 152
+ 8 106
+ 1382 1383
= 1384 0
+ 0 1373
+ 8 1386
spec 1311 0 1312
spec 35 1373 1388
+ 153 1219
+ 8 1390
+ 152 1383
+ 20 1392
= 1393 28
= 1392 0
+ 0 1335
+ 8 1341
= 1397 11
+ 0 152
= 1114 1399
spec 18 153 180
spec 1400 91 1401
refl 1396
law 1403
subst 1398 1335 1373 1402 1404
+ 956 11
+ 8 1064
= 1406 1407
all 1408
spec 37 153 180
spec 1409 0 1410
spec 1116 91 1411
subst 1395 1396 1386 1405 1412
refl 1391
law 1414
subst 1394 1390 1386 1413 1415
+ 1382 0
+ 20 1114
= 1417 1418
+ 114 0
= 1420 1308
all 1421
spec 26 8 180
spec 1422 153 1423
spec 1419 1219 1424
subst 1385 1391 1387 1416 1425
subst 1385 1387 1375 1389 1426
+ 1380 92
+ 1382 911
= 1429 1417
= 107 1140
spec 18 91 180
spec 1431 0 1432
refl 1428
law 1434
subst 1430 92 1219 1433 1435
+ 0 911
= 1377 1437
spec 1400 8 1401
refl 1376
law 1440
subst 1438 1352 1380 1439 1441
subst 1379 1428 1381 1436 1442
subst 1379 1381 1375 1427 1443
subst 1378 1376 1375 1444 1441
+ 1373 16
+ 106 152
+ 1447 1213
= 1448 0
+ 0 1380
+ 91 1450
+ 8 1382
+ 106 1452
= 1453 0
+ 91 1380
+ 0 1455
+ 106 1382
+ 8 1457
= 1458 11
+ 106 28
+ 20 107
= 1460 1461
+ 153 11
+ 8 1011
= 1463 1464
all 1465
spec 37 91 180
spec 1466 8 1467
spec 1462 153 1468
refl 1456
law 1470
subst 1459 1455 1374 1469 1471
+ 106 11
+ 8 107
= 1473 1474
spec 1466 0 1467
spec 1475 1380 1476
subst 1454 1456 1375 1472 1477
+ 153 16
+ 91 1479
+ 152 1213
+ 106 1481
= 1482 107
= 1481 0
+ 0 1352
+ 8 1354
= 1486 11
refl 1485
law 1488
subst 1487 1352 1380 1439 1489
spec 1116 8 1411
subst 1484 1485 1450 1490 1491
refl 1480
law 1493
subst 1483 1479 1450 1492 1494
+ 1447 0
+ 106 1114
= 1496 1497
+ 1352 0
= 1499 1463
all 1500
spec 26 91 180
spec 1501 153 1502
spec 1498 16 1503
subst 1449 1480 1451 1495 1504
subst 1449 1451 1375 1478 1505
+ 1373 11
+ 1447 21
= 1508 1496
refl 1507
law 1510
subst 1509 11 16 1267 1511
+ 0 21
= 1350 1513
refl 1347
law 1515
subst 1514 1335 1373 1402 1516
subst 1372 1507 1446 1512 1517
subst 1372 1446 1375 1506 1518
subst 1372 1375 1376 1445 1519
subst 1363 92 20 1371 1520
subst 1351 1352 106 1361 1521
mp 1348 1349 1522
intro 1523
mp 1346 180 1524
intro 1525
gen 1526
mp 95 180 1527
intro 1528
dne 1529
mp 1340 180 1530
intro 1531
gen 1532
mp 110 180 1533
intro 1534
dne 1535
intro 1536
intro 1537
gen 1538
gen 1539
gen 1540
gen 1541
mp 124 1334 1542
intro 1543
= 107 20
imp 1545 84
all 1546
imp 1547 84
= 1011 91
imp 1549 84
all 1550
imp 1551 84
= 1473 20
spec 1550 11 180
+ 153 21
= 1555 0
= 1555 16
= 0 106
+ 153 20
= 0 1559
refl 911
law 1561
subst 1560 911 91 180 1562
refl 91
law 1564
subst 1558 91 911 1563 1565
+ 0 1383
+ 911 0
+ 1559 8
= 0 1569
= 1569 0
+ 1383 0
+ 20 153
+ 1573 8
= 1574 0
+ 8 1140
spec 35 106 1388
+ 20 1352
= 1578 28
spec 1013 0 1014
refl 1474
law 1581
subst 1579 107 1140 1580 1582
+ 1573 0
+ 20 1011
= 1584 1585
spec 1422 106 1423
spec 1586 0 1587
subst 1575 1474 1576 1583 1588
subst 1575 1576 1567 1577 1589
= 1569 16
spec 1013 8 1014
refl 1568
law 1593
subst 1591 911 1383 1592 1594
subst 1571 1572 1567 1590 1595
subst 1570 1568 1567 1596 1594
+ 106 16
+ 153 1213
= 1599 0
+ 8 1559
= 1601 11
refl 1437
law 1603
subst 1602 911 1383 1592 1604
spec 1117 0 1118
spec 1465 8 1606
subst 1600 1437 1567 1605 1607
= 1555 1011
refl 1473
law 1610
subst 1609 11 16 1267 1611
subst 1556 1598 1567 1608 1612
subst 1556 1567 1568 1597 1613
subst 1557 911 91 1566 1614
subst 1556 92 20 1371 1615
mp 1553 1554 1616
intro 1617
mp 1552 180 1618
intro 1619
gen 1620
mp 95 180 1621
intro 1622
dne 1623
mp 1548 180 1624
intro 1625
gen 1626
mp 95 180 1627
intro 1628
dne 1629
intro 1630
intro 1631
gen 1632
gen 1633
gen 1634
mp 105 1544 1635
intro 1636
= 600 0
spec 85 1 180
= 1253 0
subst 1640 8 0 180 602
mp 1638 1639 1641
intro 1642
intro 1643
gen 1644
gen 1645
mp 90 1637 1646
intro 1647
* 133 8
= 1649 0
* 0 21
* 8 133
= 1652 0
* 0 20
+ 1654 64
* 8 91
* 8 20
+ 1656 1657
= 1658 0
+ 70 64
+ 971 1657
= 1661 973
spec 66 0 180
spec 65 8 1663
refl 1660
law 1665
subst 1662 64 59 1664 1666
+ 0 1657
= 1658 1668
spec 65 20 1663
refl 1655
law 1671
subst 1669 1654 70 1670 1672
subst 1659 1660 77 1667 1673
* 8 92
+ 1656 59
= 1675 1676
spec 74 0 180
spec 73 20 1678
spec 1677 8 1679
subst 1653 1655 77 1674 1680
* 133 0
* 0 133
= 1682 1683
spec 66 21 180
spec 1684 0 1685
subst 1650 1651 77 1681 1686
gen 1687
gen 1688
gen 1689
mp 81 1648 1690
intro 1691
* 20 1236
* 20 141
+ 69 1694
= 1693 1695
imp 72 1696
all 1697
* 8 2
* 8 1
+ 59 1700
= 1699 1701
ind 72
* 20 600
= 1704 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1708 1709
* 20 1
= 0 1711
mul0 8
law 1713
refl 1700
law 1715
subst 1712 1700 1 1714 1716
refl 1707
law 1718
subst 1710 1 1700 1717 1719
= 0 1708
add0 59
law 1722
subst 1721 1707 59 1723 1719
subst 1706 1707 1701 1720 1724
= 1704 70
refl 1699
law 1727
subst 1726 2 0 561 1728
subst 1705 59 1701 1725 1729
mp 1702 1703 1730
* 91 1249
= 1732 0
* 20 12
* 91 174
= 1735 0
+ 68 20
* 91 21
+ 1738 91
= 1739 0
+ 71 20
* 91 20
+ 1742 971
+ 1743 91
= 1744 0
+ 70 20
+ 69 1746
+ 971 91
+ 1742 1748
+ 1742 0
= 1749 1750
* 91 9
= 0 1752
mulS 20 0
law 1754
refl 1694
law 1756
subst 1753 1694 1746 1755 1757
refl 1747
law 1759
subst 1751 1746 1694 1758 1760
+ 1743 0
+ 1742 973
= 1762 1763
* 106 91
+ 1765 8
+ 1766 0
+ 1765 11
= 1767 1768
all 1769
spec 26 69 180
spec 1770 70 1771
spec 1764 20 1772
subst 1745 1747 1695 1761 1773
= 1739 1219
refl 1737
law 1776
subst 1775 68 71 180 1777
subst 1740 1741 1695 1774 1778
mulS 20 11
law 1780
subst 1736 1737 1695 1779 1781
* 91 0
= 1732 1783
addS 8 0
law 1785
refl 1693
law 1787
subst 1784 1236 12 1786 1788
subst 1733 1734 1695 1782 1789
intro 1790
gen 1791
mp 1698 1731 1792
gen 1793
gen 1794
mp 75 1692 1795
intro 1796
* 8 141
* 141 8
= 1798 1799
imp 65 1800
all 1801
* 0 1
= 1803 51
ind 65
= 1700 0
= 0 238
refl 51
law 1808
subst 1807 51 1 614 1809
mul0 0
law 1811
subst 1806 1 51 1810 1812
mp 1804 1805 1813
* 20 9
= 1815 0
+ 59 8
+ 69 20
= 1818 0
+ 64 8
* 9 20
= 0 1821
spec 62 0 180
spec 61 8 1823
refl 1799
law 1825
subst 1822 1799 1820 1824 1826
= 1818 45
refl 1817
law 1829
subst 1828 59 64 180 1830
subst 1819 1820 1799 1827 1831
mulS 8 0
law 1833
subst 1816 1817 1799 1832 1834
intro 1835
gen 1836
mp 1802 1814 1837
gen 1838
mp 67 1797 1839
intro 1840
* 9 141
+ 1798 141
= 1842 1843
imp 61 1844
all 1845
* 141 1
+ 1803 1
= 1847 1848
ind 61
* 9 1
= 1851 0
+ 1700 1
= 0 1853
add0 1803
law 1855
refl 1848
law 1857
subst 1854 1848 1803 1856 1858
= 0 1700
refl 1803
law 1861
subst 1860 1803 1 1812 1862
subst 708 1803 1848 1859 1863
mul0 141
law 1865
subst 1852 1 1848 1864 1866
mp 1849 1850 1867
* 194 9
= 1869 0
+ 58 9
* 194 8
+ 1872 194
= 1873 0
+ 60 9
+ 69 8
+ 1876 194
= 1877 0
+ 60 8
s 1879
+ 1876 20
s 1881
= 1882 0
+ 1817 0
s 1884
+ 1818 8
s 1886
= 1887 0
+ 1817 141
+ 1818 9
= 1890 1238
= 0 1815
refl 1798
law 1893
subst 1892 1798 1817 1834 1894
refl 1889
law 1896
subst 1891 1817 1798 1895 1897
= 0 1890
addS 1817 0
law 1900
subst 1899 1889 1885 1901 1897
subst 1888 1889 1843 1898 1902
= 1882 141
+ 1876 0
+ 1709 8
= 1905 1906
+ 1742 8
+ 1908 0
+ 1750 8
= 1909 1910
all 1911
spec 32 59 180
spec 1912 0 1913
spec 1907 8 1914
refl 1880
law 1916
subst 1904 1879 1884 1915 1917
subst 1883 1885 1843 1903 1918
addS 60 8
law 1920
subst 1878 1880 1843 1919 1921
= 1873 1242
refl 1871
law 1924
subst 1923 58 60 180 1925
subst 1874 1875 1843 1922 1926
mulS 9 0
law 1928
subst 1870 1871 1843 1927 1929
intro 1930
gen 1931
mp 1846 1868 1932
gen 1933
mp 63 1841 1934
intro 1935
* 54 141
= 1937 141
imp 56 1938
all 1939
* 54 1
= 1941 1
ind 56
mul0 54
law 1944
mp 1942 1943 1945
* 54 9
= 1947 0
= 234 0
s 335
s 241
= 1951 0
s 55
s 233
= 1954 141
refl 1953
law 1956
subst 1955 55 0 180 1957
= 1951 141
add0 55
law 1960
refl 1950
law 1962
subst 1959 335 55 1961 1963
subst 1952 1953 141 1958 1964
addS 55 1
law 1966
subst 1949 1950 141 1965 1967
mulS 54 0
law 1969
subst 1948 337 141 1968 1970
intro 1971
gen 1972
mp 1940 1946 1973
mp 57 1936 1974
intro 1975
* 1 141
= 1977 1
imp 52 1978
all 1979
* 1 1
= 1981 1
ind 52
mul0 1
law 1984
mp 1982 1983 1985
* 1 9
= 1987 0
= 423 0
add0 51
law 1990
subst 1989 51 1 180 1991
mulS 1 0
law 1993
subst 1988 474 1 1992 1994
intro 1995
gen 1996
mp 1980 1986 1997
mp 53 1976 1998
intro 1999
= 92 28
= 91 20
imp 2001 2002
= 107 11
imp 2004 852
all 2005
spec 43 20 180
spec 2006 8 2007
spec 2003 0 2008
= 114 0
+ 8 91
= 2011 0
spec 17 8 1191
subst 2012 16 11 2013 180
= 92 1219
spec 18 20 180
spec 2015 0 2016
subst 2010 45 11 2014 2017
mp 39 2009 2018
intro 2019
gen 2020
gen 2021
gen 2022
mp 50 2000 2023
intro 2024
+ 20 141
= 2026 1236
imp 2027 40
imp 41 2028
all 2029
= 600 2
imp 2031 82
ind 41
subst 1640 2 0 561 180
subst 132 600 0 2034 1257
intro 2035
mp 2032 2033 2036
s 28
= 2038 12
inj 28 11
law 2040
s 114
= 2042 0
+ 91 9
= 2044 0
subst 2045 1236 12 1786 180
= 0 2044
addS 20 0
law 2048
refl 2026
law 2050
subst 2047 2026 2038 2049 2051
subst 2043 2026 12 2046 2052
mp 2039 2041 2053
mp 39 180 2054
intro 2055
intro 2056
gen 2057
mp 2030 2037 2058
gen 2059
gen 2060
mp 44 2025 2061
intro 2062
+ 91 21
= 2064 0
+ 133 8
= 2066 0
+ 1213 0
+ 1214 0
+ 20 92
= 2069 2070
spec 1422 20 1423
spec 2071 0 2072
= 2066 16
spec 2015 8 2016
refl 22
law 2076
subst 2074 21 1213 2075 2077
subst 2067 2068 34 2073 2078
= 0 2066
+ 133 0
+ 91 28
= 2081 2082
= 1568 1473
all 2084
spec 26 20 180
spec 2085 8 2086
spec 2083 0 2087
subst 2080 22 23 2088 2077
subst 2065 22 34 2079 2089
gen 2090
gen 2091
gen 2092
mp 38 2063 2093
intro 2094
+ 20 16
+ 114 20
= 0 2097
spec 2085 0 2086
spec 1421 8 2099
refl 29
law 2101
subst 2098 29 2096 2100 2102
= 2064 92
refl 23
law 2105
subst 2104 11 16 1267 2106
subst 2065 2096 29 2103 2107
subst 2067 23 29 2108 2088
gen 2109
gen 2110
gen 2111
mp 33 2095 2112
intro 2113
+ 21 141
+ 20 1236
= 2115 2116
imp 24 2117
all 2118
+ 11 1
+ 8 2
= 2120 2121
ind 24
+ 21 1
= 2124 0
= 21 28
= 0 600
refl 2
law 2128
subst 2127 2 0 561 2129
refl 11
law 2131
subst 2126 0 2 2130 2132
add0 11
law 2134
subst 2125 11 2121 2133 2135
mp 2122 2123 2136
+ 133 9
= 2138 0
s 22
s 2066
= 2141 0
s 23
s 2064
= 2144 0
+ 20 12
+ 91 174
= 2147 92
= 0 1249
subst 2149 1236 12 1786 1318
refl 2146
law 2151
subst 2148 12 1236 2150 2152
= 0 2147
addS 20 11
law 2155
subst 2154 2146 2143 2156 2152
subst 2145 2146 2116 2153 2157
= 2141 141
refl 2140
law 2160
subst 2159 22 23 180 2161
subst 2142 2143 2116 2158 2162
addS 21 0
law 2164
subst 2139 2140 2116 2163 2165
intro 2166
gen 2167
mp 2119 2137 2168
gen 2169
gen 2170
mp 27 2114 2171
intro 2172
= 1236 224
imp 17 2174
all 2175
= 2 5
ind 17
= 0 594
refl 5
law 2180
subst 2179 5 0 1175 2181
subst 1638 0 5 2182 561
mp 2177 2178 2183
s 16
spec 14 0 180
spec 13 8 2186
subst 236 224 2185 2187 624
= 174 141
refl 12
law 2190
subst 2189 11 16 180 2191
subst 730 2185 224 2188 2192
subst 1250 12 224 2193 1786
intro 2194
gen 2195
mp 2176 2184 2196
gen 2197
mp 19 2173 2198
intro 2199
+ 9 141
s 1236
= 2201 2202
imp 13 2203
all 2204
+ 141 1
= 2206 1196
ind 13
+ 9 1
= 2209 0
= 9 141
refl 141
law 2212
subst 2211 0 2 2130 2213
add0 141
law 2215
subst 2210 141 1196 2214 2216
mp 2207 2208 2217
+ 194 9
= 2219 0
s 10
s 1251
= 2222 0
s 12
s 174
= 2225 141
refl 2224
law 2227
subst 2226 12 1236 2150 2228
= 2222 141
refl 2221
law 2231
subst 2230 10 12 180 2232
subst 2223 2224 2202 2229 2233
addS 9 0
law 2235
subst 2220 2221 2202 2234 2236
intro 2237
gen 2238
mp 2205 2218 2239
gen 2240
mp 15 2200 2241
intro 2242
+ 1 141
= 2244 141
imp 6 2245
all 2246
ind 6
mp 473 2248 567
+ 1 9
= 2250 0
s 5
s 594
= 2253 141
refl 2252
law 2255
subst 2254 5 0 180 2256
addS 1 0
law 2258
subst 2251 2252 141 2257 2259
intro 2260
gen 2261
mp 2247 2249 2262
mp 7 2243 2263
intro 2264
gen 561
mp 4 2265 2266"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((n1 = n0) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((n1 = n0) → False)))) :=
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
