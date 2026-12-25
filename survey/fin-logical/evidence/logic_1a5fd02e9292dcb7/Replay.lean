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
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
s 10
* 11 0
s 12
+ 13 2
= 14 4
imp 15 6
all 16
imp 17 6
imp 9 18
all 19"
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
* 57 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 5 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 8 0
= 28 8
imp 98 92
all 99
imp 100 92
imp 97 101
all 102
all 103
v n3
+ 105 0
= 106 20
imp 107 92
all 108
imp 109 92
= 106 8
imp 111 92
all 112
imp 113 92
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 0
= 121 105
imp 122 92
all 123
imp 124 92
+ 120 20
+ 126 0
+ 105 8
= 127 128
imp 129 92
all 130
imp 131 92
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
s 20
+ 139 0
= 140 9
imp 141 92
all 142
imp 143 92
imp 101 144
all 145
all 146
= 10 8
imp 148 92
all 149
imp 150 92
imp 151 92
all 152
= 0 1
imp 154 92
s 0
= 8 156
imp 157 92
all 158
imp 159 92
imp 155 160
all 161
imp 101 92
= 11 20
imp 164 92
all 165
imp 166 92
imp 163 167
all 168
all 169
imp 97 92
= 140 8
imp 172 92
all 173
imp 174 92
imp 171 175
imp 101 176
all 177
all 178
= 10 20
imp 180 92
all 181
imp 182 92
imp 163 183
all 184
all 185
= 105 8
= 20 0
+ 105 20
= 189 11
imp 188 190
imp 187 191
all 192
all 193
all 194
all 195
+ 57 0
= 156 197
all 198
* 1 20
+ 200 0
= 8 201
imp 97 202
all 203
all 204
all 205
* 105 20
= 207 62
imp 188 208
imp 187 209
all 210
all 211
all 212
all 213
v n5
* 215 120
= 216 20
* 215 105
= 218 8
* 120 0
+ 220 105
* 215 221
+ 73 8
= 222 223
imp 219 224
imp 217 225
all 226
all 227
all 228
all 229
all 230
all 231
v n6
+ 233 215
= 234 20
+ 120 105
= 236 8
* 233 0
+ 238 120
* 215 0
+ 240 105
+ 239 241
= 242 223
imp 237 243
imp 235 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
s 57
s 253
* 254 1
= 11 255
imp 256 92
all 257
imp 258 92
imp 259 92
hyp
spec 185 0 261
spec 184 255 262
+ 8 255
s 264
+ 265 0
= 266 264
imp 267 92
all 268
imp 269 92
+ 0 255
spec 152 271 261
+ 57 8
+ 273 0
= 274 264
imp 275 92
all 276
imp 277 92
= 266 273
imp 279 92
all 280
imp 281 92
+ 20 255
s 283
+ 284 0
+ 57 20
= 285 286
imp 287 92
all 288
imp 289 92
+ 286 0
= 291 8
imp 292 92
all 293
imp 294 92
= 285 8
imp 296 92
all 297
imp 298 92
imp 295 299
imp 290 300
+ 105 255
s 302
+ 303 0
= 304 20
imp 305 92
all 306
imp 307 92
= 304 8
imp 309 92
all 310
imp 311 92
imp 101 312
imp 308 313
all 314
s 271
spec 118 316 261
spec 315 197 317
spec 301 271 318
+ 316 1
= 320 197
spec 280 1 261
+ 265 1
= 323 0
+ 58 57
= 0 273
= 273 0
+ 54 57
+ 58 1
+ 328 329
+ 57 1
= 331 57
+ 1 57
= 333 57
= 330 325
imp 332 335
imp 334 336
= 331 8
+ 58 8
= 330 339
imp 338 340
imp 334 341
all 342
= 333 20
= 330 223
imp 338 345
imp 344 346
all 347
all 348
+ 57 105
= 350 8
+ 58 105
+ 328 352
= 353 223
imp 351 354
imp 344 355
all 356
all 357
all 358
+ 54 120
+ 360 352
= 361 223
imp 237 362
imp 344 363
all 364
all 365
all 366
all 367
+ 1 215
= 369 20
+ 360 241
= 371 223
imp 237 372
imp 370 373
all 374
all 375
all 376
all 377
all 378
spec 251 1 261
spec 379 57 380
spec 368 57 381
spec 359 1 382
spec 349 57 383
spec 343 57 384
spec 337 0 385
spec 6 57 261
mp 334 386 387
spec 3 57 261
mp 332 388 389
= 0 329
= 57 328
* 1 8
+ 393 57
= 57 394
+ 394 0
= 273 396
imp 97 397
imp 395 398
= 57 8
= 286 11
imp 188 401
imp 400 402
all 403
all 404
spec 195 57 261
spec 405 0 406
spec 404 328 407
spec 399 329 408
= 57 57
= 57 0
+ 393 0
= 57 412
imp 411 413
spec 205 0 261
spec 204 57 415
spec 414 57 416
refl 57
law 418
mp 410 417 419
mp 392 409 420
* 57 8
+ 422 1
= 0 423
= 423 0
add0 0
law 426
= 423 2
spec 59 0 261
refl 329
law 430
subst 428 58 0 429 431
subst 425 2 0 427 432
subst 424 329 0 433 431
mp 391 421 434
subst 327 330 325 390 435
refl 197
law 437
subst 326 197 325 436 438
+ 54 1
+ 325 440
= 441 325
imp 332 442
imp 332 443
= 441 339
imp 338 445
imp 332 446
all 447
= 331 20
= 441 223
imp 338 450
imp 449 451
all 452
all 453
+ 54 105
+ 325 455
= 456 223
imp 351 457
imp 449 458
all 459
all 460
all 461
+ 58 120
+ 463 455
= 464 223
imp 237 465
imp 449 466
all 467
all 468
all 469
all 470
+ 57 215
= 472 20
+ 463 241
= 474 223
imp 237 475
imp 473 476
all 477
all 478
all 479
all 480
all 481
spec 251 57 261
spec 482 1 483
spec 471 57 484
spec 462 1 485
spec 454 57 486
spec 448 57 487
spec 444 0 488
mp 332 489 389
mp 332 490 389
= 1 440
= 316 325
+ 422 57
= 265 494
= 1 0
+ 494 0
= 323 497
imp 496 498
imp 495 499
= 284 8
+ 284 1
= 502 11
imp 496 503
imp 501 504
all 505
= 303 8
+ 303 20
= 508 11
imp 188 509
imp 507 510
all 511
all 512
spec 195 316 261
spec 513 1 514
spec 506 325 515
spec 500 440 516
= 265 0
+ 57 271
+ 57 264
= 520 0
= 271 329
= 264 0
= 520 396
imp 523 524
imp 395 525
= 283 0
+ 57 283
= 528 11
imp 527 529
imp 400 530
all 531
spec 405 271 406
spec 532 328 533
spec 526 329 534
mp 392 535 420
+ 329 440
+ 1 1
= 538 1
= 537 329
imp 539 540
imp 332 541
= 538 8
= 537 339
imp 543 544
imp 332 545
all 546
= 537 223
imp 543 548
imp 449 549
all 550
all 551
+ 1 105
= 553 8
+ 329 455
= 555 223
imp 554 556
imp 449 557
all 558
all 559
all 560
spec 471 1 484
spec 561 1 562
spec 552 57 563
spec 547 1 564
spec 542 0 565
mp 332 566 389
spec 3 1 261
mp 539 567 568
= 255 440
= 8 423
= 255 0
+ 423 0
= 264 573
imp 572 574
imp 571 575
= 283 11
imp 572 577
imp 40 578
all 579
spec 195 0 261
spec 194 255 581
spec 580 329 582
spec 576 440 583
mp 391 584 434
* 254 440
= 255 1
= 586 440
imp 587 588
imp 587 589
= 255 8
+ 54 8
= 586 592
imp 591 593
imp 587 594
all 595
= 255 20
= 586 223
imp 591 598
imp 597 599
all 600
all 601
* 254 105
= 603 8
* 254 455
= 605 223
imp 604 606
imp 597 607
all 608
all 609
all 610
* 254 120
= 612 20
* 254 221
= 614 223
imp 604 615
imp 613 616
all 617
all 618
all 619
all 620
spec 231 254 261
spec 621 1 622
spec 611 1 623
spec 602 1 624
spec 596 1 625
spec 590 0 626
spec 52 254 261
mp 587 627 628
mp 587 629 628
= 254 254
* 254 0
= 255 632
imp 496 633
imp 631 634
= 254 8
= 255 62
imp 496 637
imp 636 638
all 639
* 254 20
= 641 62
imp 188 642
imp 636 643
all 644
all 645
spec 213 254 261
spec 646 1 647
spec 640 254 648
spec 635 440 649
refl 254
law 651
mp 631 650 652
= 1 1
= 1 412
imp 496 655
spec 204 1 415
spec 656 1 657
refl 1
law 659
mp 654 658 660
mp 492 653 661
subst 572 586 440 630 662
mp 570 585 663
subst 523 537 329 569 664
mp 522 536 665
subst 521 330 325 390 666
spec 198 271 261
subst 518 519 325 667 668
mp 493 517 669
mp 492 670 661
subst 324 441 325 491 671
subst 324 325 197 439 672
mp 321 322 673
intro 674
mp 282 319 675
= 197 8
imp 677 92
all 678
imp 679 92
= 197 20
imp 681 92
all 682
imp 683 92
= 291 21
imp 685 92
all 686
imp 687 92
imp 101 688
imp 684 689
= 197 105
imp 691 92
all 692
imp 693 92
= 291 128
imp 695 92
all 696
imp 697 92
imp 101 698
imp 694 699
all 700
all 701
spec 137 57 261
spec 702 0 703
spec 701 0 704
spec 690 255 705
mp 680 706 261
mp 259 707 261
mp 278 676 708
mp 270 272 709
intro 710
mp 260 263 711
intro 712
gen 713
intro 714
v n7
* 716 8
+ 717 215
* 233 8
+ 719 120
+ 718 720
= 721 0
* 234 0
+ 723 236
+ 716 233
* 725 8
+ 215 120
+ 726 727
= 728 0
+ 73 236
* 105 8
+ 731 727
+ 731 0
= 732 733
refl 730
law 735
subst 734 236 8 261 736
+ 67 727
= 728 738
refl 724
law 740
subst 739 234 20 261 741
subst 729 730 223 737 742
* 0 215
* 0 233
+ 105 120
+ 745 746
+ 744 747
= 0 728
+ 744 745
+ 750 746
* 8 233
* 8 716
+ 752 753
+ 754 0
+ 753 0
+ 752 756
= 755 757
* 20 716
+ 759 8
+ 760 0
+ 759 11
= 761 762
all 763
spec 26 744 261
spec 764 745 765
spec 758 746 766
+ 750 236
+ 754 727
= 769 755
+ 215 0
+ 0 215
= 771 772
spec 18 120 261
spec 773 105 774
refl 768
law 776
subst 770 236 746 775 777
+ 0 727
= 728 779
= 726 0
+ 215 233
* 782 0
+ 233 716
* 784 8
= 785 0
+ 240 238
+ 719 717
= 788 0
+ 744 238
+ 752 717
+ 752 0
= 791 792
* 716 0
* 0 716
= 794 795
spec 69 233 261
spec 796 0 797
refl 790
law 799
subst 793 238 745 798 800
+ 0 717
= 788 802
= 238 745
spec 69 215 261
spec 804 0 805
refl 787
law 807
subst 803 240 744 806 808
subst 789 790 750 801 809
* 784 0
+ 238 794
= 811 812
+ 716 8
* 814 0
+ 794 62
= 815 816
all 817
spec 83 215 261
spec 818 233 819
spec 813 0 820
subst 786 787 750 810 821
= 726 67
+ 716 0
+ 0 716
= 824 825
spec 18 233 261
spec 826 215 827
refl 723
law 829
subst 823 234 782 828 830
subst 781 783 750 822 831
subst 780 723 750 832 741
subst 729 768 751 778 833
subst 729 751 748 767 834
subst 749 724 748 835 741
+ 745 120
+ 744 105
+ 837 838
+ 753 215
+ 752 120
+ 840 841
= 842 0
+ 744 746
+ 745 844
+ 753 792
= 846 757
v n8
* 20 848
+ 849 11
+ 849 0
+ 8 851
= 850 852
all 853
spec 37 745 261
spec 854 744 855
spec 847 746 856
+ 120 838
+ 745 858
+ 215 841
+ 753 860
= 861 756
= 860 0
+ 744 236
+ 752 727
= 865 792
refl 864
law 867
subst 866 236 746 775 868
+ 215 792
+ 752 771
= 870 871
+ 233 11
+ 233 0
+ 8 874
= 873 875
all 876
spec 37 120 261
spec 877 744 878
spec 872 105 879
subst 863 864 844 869 880
refl 859
law 882
subst 862 858 844 881 883
+ 840 0
+ 753 771
= 885 886
+ 849 8
+ 888 0
= 889 850
all 890
spec 26 745 261
spec 891 120 892
spec 887 838 893
subst 843 859 845 884 894
subst 843 845 748 857 895
+ 837 241
+ 840 720
= 898 885
+ 0 120
= 720 900
refl 241
law 902
subst 901 240 744 806 903
refl 897
law 905
subst 899 241 838 904 906
+ 0 720
= 721 908
= 718 772
refl 239
law 911
subst 910 238 745 798 912
refl 242
law 914
subst 909 239 837 913 915
subst 722 897 839 907 916
subst 722 839 748 896 917
subst 722 748 724 836 918
subst 722 724 223 743 919
intro 920
intro 921
gen 922
gen 923
gen 924
gen 925
gen 926
gen 927
gen 928
mp 252 715 929
intro 930
* 215 8
+ 932 120
* 233 933
= 934 0
* 216 0
+ 936 218
* 233 215
* 938 8
* 233 120
+ 939 940
= 941 0
+ 73 218
+ 731 940
= 944 733
refl 943
law 946
subst 945 218 8 261 947
+ 67 940
= 941 949
refl 937
law 951
subst 950 216 20 261 952
subst 942 943 223 948 953
* 120 215
* 0 955
* 105 215
+ 956 957
= 0 941
+ 956 218
* 215 233
* 8 961
+ 962 940
+ 962 0
= 963 964
spec 804 105 805
refl 960
law 967
subst 965 218 957 966 968
+ 0 940
= 941 970
= 939 0
* 955 0
* 961 8
= 974 0
* 120 744
* 215 752
= 977 0
* 0 120
* 979 215
* 8 215
* 981 0
* 8 240
= 982 983
spec 89 0 261
spec 88 120 985
spec 984 215 986
* 220 215
* 932 233
= 989 745
= 240 744
spec 69 120 261
spec 991 0 992
refl 988
law 994
subst 990 220 979 993 995
= 0 989
* 932 0
* 215 62
= 998 999
* 719 0
* 233 62
= 1001 1002
all 1003
spec 89 120 261
spec 1004 0 1005
spec 1000 215 1006
subst 997 988 976 1007 995
subst 978 988 980 996 1008
subst 978 980 956 987 1009
* 120 240
* 215 719
= 1012 240
refl 1011
law 1014
subst 1013 240 744 806 1015
* 961 0
* 215 238
= 1017 1018
spec 1004 215 1005
spec 1019 0 1020
subst 975 1011 976 1016 1021
subst 975 976 956 1010 1022
= 939 67
spec 804 120 805
refl 936
law 1026
subst 1024 216 955 1025 1027
subst 972 973 956 1023 1028
subst 971 936 956 1029 952
subst 942 960 958 969 1030
subst 959 937 958 1031 952
+ 979 105
* 215 1033
+ 981 120
* 233 1035
= 1036 0
* 215 979
+ 1038 218
* 233 981
+ 1040 940
= 1041 0
= 1041 970
= 1040 0
* 0 216
* 8 938
= 1046 62
refl 1045
law 1048
subst 1047 216 955 1025 1049
* 744 120
* 752 0
* 8 238
= 1052 1053
spec 88 215 985
spec 1054 120 1055
* 240 120
* 719 215
= 1058 744
refl 1057
law 1060
subst 1059 240 744 806 1061
= 0 1058
* 717 0
* 716 62
= 1064 1065
all 1066
spec 89 215 261
spec 1067 0 1068
spec 1003 120 1069
subst 1063 1057 1038 1070 1061
subst 1044 1057 1051 1062 1071
subst 1044 1051 1045 1056 1072
subst 1044 1045 956 1050 1073
refl 1039
law 1075
subst 1043 1038 956 1074 1076
subst 1042 960 958 969 1077
+ 981 0
* 233 1079
+ 1040 238
= 1080 1081
* 716 11
+ 717 794
= 1083 1084
all 1085
spec 77 215 261
spec 1086 979 1087
spec 1082 105 1088
subst 1037 1039 958 1078 1089
= 934 238
= 933 900
refl 221
law 1093
subst 1092 220 979 993 1094
refl 222
law 1096
subst 1091 221 1033 1095 1097
subst 935 1034 958 1090 1098
subst 935 958 937 1032 1099
subst 935 937 223 954 1100
intro 1101
intro 1102
gen 1103
gen 1104
gen 1105
gen 1106
gen 1107
gen 1108
mp 232 931 1109
intro 1110
* 120 105
= 1112 0
* 8 20
* 20 105
= 1115 73
refl 1114
law 1117
subst 1116 20 0 261 1118
* 0 105
= 1112 1120
refl 207
law 1122
subst 1121 105 8 261 1123
subst 1113 1114 62 1119 1124
intro 1125
intro 1126
gen 1127
gen 1128
gen 1129
gen 1130
mp 214 1111 1131
intro 1132
* 1 105
+ 1134 8
= 0 1135
= 1135 0
spec 6 0 261
= 1135 16
spec 55 20 261
refl 201
law 1141
subst 1139 200 1 1140 1142
subst 1137 5 0 1138 1143
subst 1136 201 0 1144 1142
subst 188 0 201 1145 261
intro 1146
gen 1147
gen 1148
gen 1149
mp 206 1133 1150
intro 1151
= 9 0
+ 0 57
spec 18 0 261
spec 17 57 1155
+ 8 57
= 0 1157
= 1157 0
s 2
+ 8 1
s 1161
= 1162 156
refl 1160
law 1164
subst 1163 2 0 427 1165
addS 0 1
law 1167
subst 1159 1160 156 1166 1168
refl 1154
law 1170
subst 1158 1154 156 1169 1171
subst 1153 1154 197 1156 1172
gen 1173
mp 199 1152 1174
intro 1175
= 236 0
+ 8 20
+ 20 105
= 1179 28
refl 1178
law 1181
subst 1180 20 0 261 1182
+ 0 105
= 236 1184
refl 189
law 1186
subst 1185 105 8 261 1187
subst 1177 1178 11 1183 1188
intro 1189
intro 1190
gen 1191
gen 1192
gen 1193
gen 1194
mp 196 1176 1195
intro 1196
= 0 8
imp 1198 92
spec 178 0 261
spec 177 8 1200
imp 114 92
= 11 105
imp 1203 92
all 1204
imp 1205 92
imp 1202 1206
spec 169 8 261
spec 1207 0 1208
mp 163 1209 261
mp 167 1201 1210
imp 188 114
spec 103 8 261
spec 1212 0 1213
refl 0
law 1215
subst 1198 0 8 261 1216
mp 97 1214 1217
mp 101 261 1218
intro 1219
mp 1199 1211 1220
intro 1221
gen 1222
gen 1223
mp 186 1197 1224
intro 1225
s 105
+ 1227 0
= 1228 20
imp 1229 92
all 1230
imp 1231 92
spec 161 0 261
mp 155 1233 261
s 120
+ 1235 0
= 1236 105
imp 1237 92
all 1238
imp 1239 92
spec 1238 0 261
+ 1235 8
= 1242 0
= 0 105
= 0 126
refl 128
law 1246
subst 1245 128 20 261 1247
refl 20
law 1249
subst 1244 20 128 1248 1250
= 1242 121
= 0 20
refl 8
law 1254
subst 1253 8 156 261 1255
+ 57 1184
+ 105 156
+ 120 9
= 0 1259
= 1259 0
+ 105 197
+ 120 273
= 1263 0
+ 57 106
+ 120 8
+ 57 1266
= 1267 197
= 121 900
spec 18 105 261
spec 1269 0 1270
refl 1265
law 1272
subst 1268 106 1184 1271 1273
+ 120 197
+ 57 121
= 1275 1276
+ 215 11
+ 8 771
= 1278 1279
all 1280
spec 37 105 261
spec 1281 57 1282
spec 1277 0 1283
subst 1264 1265 1257 1274 1284
= 1259 121
refl 1258
law 1287
subst 1286 156 197 1173 1288
subst 1261 1262 1257 1285 1289
subst 1260 1258 1257 1290 1288
+ 350 0
+ 57 120
+ 1293 8
= 1294 0
+ 1293 0
= 1296 1276
+ 57 11
= 274 1298
all 1299
spec 26 57 261
spec 1300 105 1301
spec 1297 0 1302
subst 1295 1265 1257 1274 1303
= 1242 16
= 1235 0
+ 105 57
spec 1269 57 1270
+ 120 57
= 0 1309
= 1309 0
+ 105 1
s 1312
+ 120 1
s 1314
= 1315 156
add0 105
law 1317
refl 1313
law 1319
subst 1316 1312 105 1318 1320
addS 105 1
law 1322
subst 1311 1313 1227 1321 1323
refl 1307
law 1325
subst 1310 1307 1227 1324 1326
subst 1306 1307 350 1308 1327
refl 1228
law 1329
subst 1305 1227 350 1328 1330
subst 1243 1292 1257 1304 1331
subst 1243 1257 1258 1291 1332
subst 1252 156 8 1256 1333
subst 1243 128 20 1251 1334
mp 1229 1241 1335
intro 1336
mp 1240 261 1337
intro 1338
gen 1339
mp 159 1234 1340
intro 1341
dne 1342
mp 1232 261 1343
intro 1344
= 105 0
= 105 106
subst 1198 0 1 261 1216
= 0 1312
+ 20 1
add0 20
law 1351
refl 1350
law 1353
subst 1349 1350 20 1352 1354
subst 1347 1 0 1348 1355
subst 1346 28 8 261 1356
mp 40 261 1357
intro 1358
dne 1359
mp 1232 261 1360
intro 1361
mp 155 1345 1362
intro 1363
dne 1364
mp 1232 261 1365
intro 1366
gen 1367
mp 100 261 1368
intro 1369
dne 1370
intro 1371
intro 1372
gen 1373
gen 1374
mp 179 1226 1375
intro 1376
imp 175 92
= 11 139
imp 1379 92
all 1380
imp 1381 92
imp 1378 1382
all 1383
imp 169 1384
all 1385
imp 95 92
= 11 1
imp 1388 92
all 1389
imp 1390 92
imp 1387 1391
all 1392
ind 169
spec 95 0 261
mp 95 261 1395
intro 1396
dne 1397
intro 1398
gen 1399
mp 1393 1394 1400
= 28 1227
imp 1402 92
all 1403
imp 1404 92
= 11 1235
imp 1406 92
all 1407
imp 1408 92
spec 146 0 261
spec 145 20 1410
= 121 8
imp 1412 92
all 1413
imp 1414 92
imp 1415 92
= 11 120
imp 1417 92
all 1418
imp 1419 92
imp 1416 1420
spec 1421 0 261
= 1236 8
imp 1423 92
all 1424
imp 1425 92
= 1236 9
imp 1427 92
all 1428
imp 1429 92
imp 1415 1430
spec 146 20 261
spec 1431 0 1432
mp 114 1433 261
subst 1426 156 8 1256 1434
mp 1232 261 1435
intro 1436
mp 1202 1422 1437
mp 1206 1411 1438
subst 1409 156 8 1256 1439
mp 1405 261 1440
intro 1441
gen 1442
mp 159 1234 1443
intro 1444
dne 1445
mp 1382 261 1446
intro 1447
= 11 1227
imp 1449 92
all 1450
imp 1451 92
spec 95 9 261
subst 1452 1 0 1348 1453
mp 1382 261 1454
intro 1455
mp 155 1448 1456
intro 1457
dne 1458
intro 1459
gen 1460
intro 1461
gen 1462
mp 1386 1401 1463
mp 170 1377 1464
intro 1465
= 156 1
imp 1467 92
= 9 156
imp 1469 92
all 1470
imp 1471 92
imp 1468 1472
imp 161 1473
all 1474
imp 654 92
= 1 156
imp 1477 92
all 1478
imp 1479 92
imp 1476 1480
ind 161
mp 654 261 660
intro 1483
dne 1484
intro 1485
mp 1481 1482 1486
= 156 156
spec 1470 0 261
refl 156
law 1490
mp 1488 1489 1491
intro 1492
intro 1493
intro 1494
gen 1495
mp 1475 1487 1496
mp 162 1466 1497
intro 1498
nz 0
law 1500
+ 8 156
= 1502 1161
+ 0 9
= 1504 2
= 9 1
imp 1505 1506
+ 0 139
= 1508 16
= 139 8
imp 1509 1510
all 1511
spec 49 156 261
spec 1512 1 1513
spec 1507 8 1514
+ 20 9
= 1516 0
+ 139 8
= 1518 0
= 0 1350
add0 8
law 1521
refl 1161
law 1523
subst 1520 1161 8 1522 1524
subst 1519 8 1161 1525 261
+ 57 16
= 0 1518
+ 286 8
= 1529 0
+ 57 21
= 1531 197
= 28 45
spec 18 8 261
spec 1533 0 1534
refl 1298
law 1536
subst 1532 11 16 1535 1537
+ 57 28
= 291 1539
spec 1300 8 1301
spec 1540 0 1541
subst 1530 1298 1527 1538 1542
= 1518 16
= 139 0
spec 1533 57 1534
+ 20 57
= 0 1547
= 1547 0
s 1350
= 1550 156
refl 1162
law 1552
subst 1551 1161 8 1522 1553
addS 8 1
law 1555
subst 1549 1162 9 1554 1556
refl 1157
law 1558
subst 1548 1157 9 1557 1559
subst 1545 1157 273 1546 1560
refl 10
law 1562
subst 1544 9 273 1561 1563
subst 1519 274 1527 1543 1564
subst 1528 10 1527 1565 1563
+ 8 197
+ 20 273
= 1568 0
+ 20 197
= 1570 1539
+ 105 11
+ 8 106
= 1572 1573
all 1574
spec 37 8 261
spec 1575 57 1576
spec 1571 0 1577
subst 1569 1298 1527 1538 1578
= 1516 28
refl 1502
law 1581
subst 1580 156 197 1173 1582
subst 1517 1567 1527 1579 1583
subst 1517 1527 10 1566 1584
subst 1517 10 1161 1526 1585
mp 1503 1515 1586
mp 1467 1501 1587
mp 92 261 1588
intro 1589
gen 1590
mp 150 261 1591
intro 1592
dne 1593
intro 1594
gen 1595
mp 153 1499 1596
intro 1597
= 1228 139
imp 1599 92
all 1600
imp 1601 92
spec 1600 0 261
+ 1227 8
= 1604 156
= 0 128
refl 28
law 1607
subst 1606 28 8 261 1608
subst 1253 8 28 1609 1255
= 1604 0
+ 57 45
s 28
s 128
= 0 1614
= 1614 0
+ 45 57
+ 8 105
+ 1618 57
= 1619 0
+ 0 286
= 1567 1298
spec 37 0 261
spec 36 57 1623
spec 1622 20 1624
+ 0 1547
+ 8 1307
= 1627 11
= 106 1184
spec 18 20 261
spec 1629 57 1630
refl 1626
law 1632
subst 1628 1547 286 1631 1633
+ 1618 0
= 1635 1573
spec 26 0 261
spec 25 20 1637
spec 1636 57 1638
subst 1620 1626 1621 1634 1639
subst 1620 1621 1612 1625 1640
s 45
= 0 1619
+ 45 1
s 1644
+ 1618 1
s 1646
= 1647 156
add0 45
law 1649
refl 1645
law 1651
subst 1648 1644 45 1650 1652
addS 45 1
law 1654
subst 1620 1645 1642 1653 1655
refl 1617
law 1657
subst 1643 1617 1642 1656 1658
= 1614 156
spec 1629 0 1630
refl 1613
law 1662
subst 1660 28 45 1661 1663
subst 1616 1642 1617 1659 1664
subst 1616 1617 1612 1641 1665
subst 1615 1613 1612 1666 1663
+ 350 8
= 1668 0
+ 57 128
= 1670 197
refl 1539
law 1672
subst 1671 28 45 1661 1673
= 1292 1265
spec 1300 20 1301
spec 1675 0 1676
subst 1669 1539 1612 1674 1677
= 1604 16
= 1227 0
= 0 1307
= 1307 0
= 1313 156
refl 1550
law 1684
subst 1683 1350 20 1352 1685
addS 20 1
law 1687
subst 1682 1550 139 1686 1688
refl 1547
law 1690
subst 1681 1547 139 1689 1691
subst 1680 1547 286 1631 1692
refl 140
law 1694
subst 1679 139 286 1693 1695
subst 1611 291 1612 1678 1696
subst 1611 1612 1613 1667 1697
subst 1605 28 8 1610 1698
mp 141 1603 1699
intro 1700
mp 1602 261 1701
intro 1702
gen 1703
mp 100 261 1704
intro 1705
dne 1706
intro 1707
gen 1708
gen 1709
mp 147 1598 1710
intro 1711
+ 215 105
+ 1713 0
= 1714 126
imp 1715 92
all 1716
imp 1717 92
+ 233 120
+ 1719 0
= 1720 1713
imp 1721 92
all 1722
imp 1723 92
+ 1713 11
= 1725 126
spec 1722 11 261
+ 1719 21
= 1728 1184
+ 215 8
= 0 215
+ 233 20
= 0 1732
refl 1730
law 1734
subst 1733 1730 120 261 1735
refl 120
law 1737
subst 1731 120 1730 1736 1738
+ 1732 0
= 1728 1740
= 0 1266
refl 106
law 1743
subst 1742 106 20 261 1744
subst 1244 20 106 1745 1250
= 1728 0
+ 105 215
+ 8 1748
+ 0 1749
+ 1730 106
+ 1732 1266
= 0 1752
= 1752 0
+ 8 215
+ 1755 1184
+ 20 233
+ 8 120
+ 1757 1758
= 1759 0
+ 0 1748
+ 8 1761
spec 1575 0 1576
spec 35 1748 1763
+ 215 1184
+ 8 1765
+ 233 1758
+ 20 1767
= 1768 28
= 1767 0
+ 0 1713
+ 8 1719
= 1772 11
+ 0 233
= 874 1774
spec 18 215 261
spec 1775 105 1776
refl 1771
law 1778
subst 1773 1713 1748 1777 1779
+ 716 11
+ 8 824
= 1781 1782
all 1783
spec 37 215 261
spec 1784 0 1785
spec 876 105 1786
subst 1770 1771 1761 1780 1787
refl 1766
law 1789
subst 1769 1765 1761 1788 1790
+ 1757 0
+ 20 874
= 1792 1793
+ 128 0
= 1795 1572
all 1796
spec 26 8 261
spec 1797 215 1798
spec 1794 1184 1799
subst 1760 1766 1762 1791 1800
subst 1760 1762 1750 1764 1801
+ 1755 106
+ 1757 1266
= 1804 1792
refl 1803
law 1806
subst 1805 106 1184 1271 1807
+ 0 1266
= 1752 1809
spec 1775 8 1776
refl 1751
law 1812
subst 1810 1730 1755 1811 1813
subst 1754 1803 1756 1808 1814
subst 1754 1756 1750 1802 1815
subst 1753 1751 1750 1816 1813
+ 1748 16
+ 120 233
+ 1819 1178
= 1820 0
+ 0 1755
+ 105 1822
+ 8 1757
+ 120 1824
= 1825 0
+ 105 1755
+ 0 1827
+ 120 1757
+ 8 1829
= 1830 11
+ 120 28
+ 20 121
= 1832 1833
spec 1281 8 1282
spec 1834 215 1835
refl 1828
law 1837
subst 1831 1827 1749 1836 1838
+ 120 11
+ 8 121
= 1840 1841
spec 1281 0 1282
spec 1842 1755 1843
subst 1826 1828 1750 1839 1844
+ 215 16
+ 105 1846
+ 233 1178
+ 120 1848
= 1849 121
= 1848 0
+ 0 1730
+ 8 1732
= 1853 11
refl 1852
law 1855
subst 1854 1730 1755 1811 1856
spec 876 8 1786
subst 1851 1852 1822 1857 1858
refl 1847
law 1860
subst 1850 1846 1822 1859 1861
+ 1819 0
+ 120 874
= 1863 1864
+ 1730 0
= 1866 1278
all 1867
spec 26 105 261
spec 1868 215 1869
spec 1865 16 1870
subst 1821 1847 1823 1862 1871
subst 1821 1823 1750 1845 1872
+ 1748 11
+ 1819 21
= 1875 1863
refl 1874
law 1877
subst 1876 11 16 1535 1878
+ 0 21
= 1728 1880
refl 1725
law 1882
subst 1881 1713 1748 1777 1883
subst 1747 1874 1818 1879 1884
subst 1747 1818 1750 1873 1885
subst 1747 1750 1751 1817 1886
subst 1741 106 20 1746 1887
subst 1729 1730 120 1739 1888
mp 1726 1727 1889
intro 1890
mp 1724 261 1891
intro 1892
gen 1893
mp 109 261 1894
intro 1895
dne 1896
mp 1718 261 1897
intro 1898
gen 1899
mp 124 261 1900
intro 1901
dne 1902
intro 1903
intro 1904
gen 1905
gen 1906
gen 1907
gen 1908
mp 138 1712 1909
intro 1910
= 121 20
imp 1912 92
all 1913
imp 1914 92
= 771 105
imp 1916 92
all 1917
imp 1918 92
= 1840 20
spec 1917 11 261
+ 215 21
= 1922 0
= 1922 16
= 0 120
+ 215 20
= 0 1926
refl 1266
law 1928
subst 1927 1266 105 261 1929
refl 105
law 1931
subst 1925 105 1266 1930 1932
+ 0 1758
+ 1266 0
+ 1926 8
= 0 1936
= 1936 0
+ 1758 0
+ 20 215
+ 1940 8
= 1941 0
+ 8 900
spec 35 120 1763
+ 20 1730
= 1945 28
spec 773 0 774
refl 1841
law 1948
subst 1946 121 900 1947 1949
+ 1940 0
+ 20 771
= 1951 1952
spec 1797 120 1798
spec 1953 0 1954
subst 1942 1841 1943 1950 1955
subst 1942 1943 1934 1944 1956
= 1936 16
spec 773 8 774
refl 1935
law 1960
subst 1958 1266 1758 1959 1961
subst 1938 1939 1934 1957 1962
subst 1937 1935 1934 1963 1961
+ 120 16
+ 215 1178
= 1966 0
+ 8 1926
= 1968 11
refl 1809
law 1970
subst 1969 1266 1758 1959 1971
spec 877 0 878
spec 1280 8 1973
subst 1967 1809 1934 1972 1974
= 1922 771
refl 1840
law 1977
subst 1976 11 16 1535 1978
subst 1923 1965 1934 1975 1979
subst 1923 1934 1935 1964 1980
subst 1924 1266 105 1933 1981
subst 1923 106 20 1746 1982
mp 1920 1921 1983
intro 1984
mp 1919 261 1985
intro 1986
gen 1987
mp 109 261 1988
intro 1989
dne 1990
mp 1915 261 1991
intro 1992
gen 1993
mp 109 261 1994
intro 1995
dne 1996
intro 1997
intro 1998
gen 1999
gen 2000
gen 2001
mp 119 1911 2002
intro 2003
= 1161 0
spec 99 1 261
= 1350 0
subst 2007 8 0 261 1522
mp 2005 2006 2008
intro 2009
intro 2010
gen 2011
gen 2012
mp 104 2004 2013
intro 2014
spec 93 0 261
mp 6 2016 1138
intro 2017
gen 2018
mp 96 2015 2019
intro 2020
* 72 156
* 8 156
* 20 2023
= 2022 2024
imp 87 2025
all 2026
* 62 1
* 8 51
= 2028 2029
ind 87
* 72 1
= 2032 0
* 8 1
* 20 1
= 2035 73
= 0 2034
mul0 0
law 2038
refl 51
law 2040
subst 2037 51 1 2039 2041
refl 2034
law 2043
subst 2036 1 51 2042 2044
= 0 2035
mul0 8
law 2047
subst 2046 2034 1 2048 2044
subst 496 2034 2029 2045 2049
mul0 62
law 2051
subst 2033 1 2029 2050 2052
mp 2030 2031 2053
* 207 9
= 2055 0
+ 85 72
* 207 8
+ 2058 207
= 2059 0
+ 86 72
* 105 72
+ 2062 207
= 2063 0
+ 62 8
* 20 2065
+ 72 20
* 105 2067
* 105 0
= 2068 2069
* 20 9
= 0 2071
mulS 8 0
law 2073
refl 2023
law 2075
subst 2072 2023 2065 2074 2076
refl 2066
law 2078
subst 2070 2065 2023 2077 2079
= 0 2068
+ 72 0
* 105 2082
+ 2062 2069
= 2083 2084
* 120 11
* 120 8
+ 2087 220
= 2086 2088
all 2089
spec 77 20 261
spec 2090 62 2091
spec 2085 8 2092
subst 2081 2066 2061 2093 2079
subst 2064 2066 2024 2080 2094
+ 0 207
= 2059 2096
refl 2057
law 2098
subst 2097 85 86 261 2099
subst 2060 2061 2024 2095 2100
mulS 72 0
law 2102
subst 2056 2057 2024 2101 2103
intro 2104
gen 2105
mp 2027 2054 2106
gen 2107
gen 2108
mp 90 2021 2109
intro 2110
* 189 8
= 2112 0
* 0 21
* 8 189
= 2115 0
* 0 20
+ 2117 67
* 8 105
+ 2119 1114
= 2120 0
+ 73 67
+ 731 1114
= 2123 733
spec 69 0 261
spec 68 8 2125
refl 2122
law 2127
subst 2124 67 62 2126 2128
+ 0 1114
= 2120 2130
spec 68 20 2125
refl 2118
law 2133
subst 2131 2117 73 2132 2134
subst 2121 2122 80 2129 2135
* 8 106
+ 2119 62
= 2137 2138
spec 77 0 261
spec 76 20 2140
spec 2139 8 2141
subst 2116 2118 80 2136 2142
* 189 0
* 0 189
= 2144 2145
spec 69 21 261
spec 2146 0 2147
subst 2113 2114 80 2143 2148
gen 2149
gen 2150
gen 2151
mp 84 2111 2152
intro 2153
* 20 1502
* 20 156
+ 72 2156
= 2155 2157
imp 75 2158
all 2159
* 8 2
+ 62 2034
= 2161 2162
ind 75
* 20 1161
= 2165 0
= 72 0
+ 62 1
+ 72 1
= 2169 2082
refl 2168
law 2171
subst 2170 1 2034 2049 2172
= 0 2169
add0 62
law 2175
subst 2174 2168 62 2176 2172
subst 2167 2168 2162 2173 2177
= 2165 73
refl 2161
law 2180
subst 2179 2 0 427 2181
subst 2166 62 2162 2178 2182
mp 2163 2164 2183
* 105 1516
= 2185 0
* 20 12
s 21
* 105 2188
= 2189 0
+ 71 20
* 105 21
+ 2192 105
= 2193 0
+ 74 20
+ 207 731
+ 2196 105
= 2197 0
+ 73 20
+ 72 2199
+ 731 105
+ 207 2201
+ 207 0
= 2202 2203
* 105 9
= 0 2205
mulS 20 0
law 2207
refl 2156
law 2209
subst 2206 2156 2199 2208 2210
refl 2200
law 2212
subst 2204 2199 2156 2211 2213
+ 2196 0
+ 207 733
= 2215 2216
+ 1112 8
+ 2218 0
+ 1112 11
= 2219 2220
all 2221
spec 26 72 261
spec 2222 73 2223
spec 2217 20 2224
subst 2198 2200 2157 2214 2225
= 2193 1184
refl 2191
law 2228
subst 2227 71 74 261 2229
subst 2194 2195 2157 2226 2230
mulS 20 11
law 2232
subst 2190 2191 2157 2231 2233
= 2185 2069
addS 8 0
law 2236
refl 2155
law 2238
subst 2235 1502 12 2237 2239
subst 2186 2187 2157 2234 2240
intro 2241
gen 2242
mp 2160 2184 2243
gen 2244
gen 2245
mp 78 2154 2246
intro 2247
* 156 8
= 2023 2249
imp 68 2250
all 2251
= 51 54
ind 68
= 2034 0
= 0 393
spec 55 0 261
refl 54
law 2258
subst 2256 54 1 2257 2259
subst 2255 1 54 2260 2039
mp 2253 2254 2261
= 2071 0
= 2067 0
+ 67 8
* 9 20
= 0 2266
spec 65 0 261
spec 64 8 2268
refl 2249
law 2270
subst 2267 2249 2265 2269 2271
= 2067 45
refl 2065
law 2274
subst 2273 62 67 261 2275
subst 2264 2265 2249 2272 2276
subst 2263 2065 2249 2277 2074
intro 2278
gen 2279
mp 2252 2262 2280
gen 2281
mp 70 2248 2282
intro 2283
* 9 156
+ 2023 156
= 2285 2286
imp 64 2287
all 2288
* 156 1
+ 51 1
= 2290 2291
ind 64
* 9 1
= 2294 0
+ 2034 1
= 0 2296
add0 51
law 2298
refl 2291
law 2300
subst 2297 2291 51 2299 2301
subst 496 51 2291 2302 2042
mul0 156
law 2304
subst 2295 1 2291 2303 2305
mp 2292 2293 2306
* 139 9
= 2308 0
+ 61 9
* 139 8
+ 2311 139
= 2312 0
+ 63 9
+ 72 8
+ 2315 139
= 2316 0
+ 63 8
s 2318
+ 2315 20
s 2320
= 2321 0
+ 2065 0
s 2323
+ 2067 8
s 2325
= 2326 0
+ 2065 156
+ 2067 9
= 2329 1504
refl 2328
law 2331
subst 2330 2065 2023 2077 2332
= 0 2329
addS 2065 0
law 2335
subst 2334 2328 2324 2336 2332
subst 2327 2328 2286 2333 2337
= 2321 156
+ 2315 0
+ 2082 8
= 2340 2341
+ 207 8
+ 2343 0
+ 2203 8
= 2344 2345
all 2346
spec 32 62 261
spec 2347 0 2348
spec 2342 8 2349
refl 2319
law 2351
subst 2339 2318 2323 2350 2352
subst 2322 2324 2286 2338 2353
addS 63 8
law 2355
subst 2317 2319 2286 2354 2356
= 2312 1508
refl 2310
law 2359
subst 2358 61 63 261 2360
subst 2313 2314 2286 2357 2361
mulS 9 0
law 2363
subst 2309 2310 2286 2362 2364
intro 2365
gen 2366
mp 2289 2307 2367
gen 2368
mp 66 2284 2369
intro 2370
* 57 156
= 2372 156
imp 59 2373
all 2374
* 57 1
= 2376 1
ind 59
mul0 57
law 2379
mp 2377 2378 2380
* 57 9
= 2382 0
= 494 0
s 329
s 423
= 2386 0
s 58
s 422
= 2389 156
refl 2388
law 2391
subst 2390 58 0 261 2392
= 2386 156
add0 58
law 2395
refl 2385
law 2397
subst 2394 329 58 2396 2398
subst 2387 2388 156 2393 2399
addS 58 1
law 2401
subst 2384 2385 156 2400 2402
mulS 57 0
law 2404
subst 2383 325 156 2403 2405
intro 2406
gen 2407
mp 2375 2381 2408
mp 60 2371 2409
intro 2410
* 1 156
= 2412 1
imp 55 2413
all 2414
* 1 1
= 2416 1
ind 55
mul0 1
law 2419
mp 2417 2418 2420
* 1 9
= 2422 0
+ 393 1
= 2424 0
add0 54
law 2426
subst 2425 54 1 261 2427
mulS 1 0
law 2429
subst 2423 440 1 2428 2430
intro 2431
gen 2432
mp 2415 2421 2433
mp 56 2411 2434
intro 2435
gen 2039
mp 53 2436 2437
intro 2438
= 106 28
= 105 20
imp 2440 2441
= 121 11
= 120 8
imp 2443 2444
all 2445
spec 43 20 261
spec 2446 8 2447
spec 2442 0 2448
= 128 0
= 1618 0
spec 17 8 1155
subst 2451 16 11 2452 261
subst 2450 45 11 2453 1661
mp 39 2449 2454
intro 2455
gen 2456
gen 2457
gen 2458
mp 50 2439 2459
intro 2460
+ 20 156
= 2462 1502
imp 2463 40
imp 41 2464
all 2465
= 1161 2
imp 2467 97
ind 41
subst 2007 2 0 427 261
subst 188 1161 0 2470 1525
intro 2471
mp 2468 2469 2472
= 1613 12
inj 28 11
law 2475
+ 105 9
= 2477 0
subst 2478 1502 12 2237 261
= 0 2477
addS 20 0
law 2481
refl 2462
law 2483
subst 2480 2462 1613 2482 2484
subst 1616 2462 12 2479 2485
mp 2474 2476 2486
mp 39 261 2487
intro 2488
intro 2489
gen 2490
mp 2466 2473 2491
gen 2492
gen 2493
mp 44 2461 2494
intro 2495
+ 105 21
= 2497 0
+ 189 8
= 2499 0
+ 1178 0
+ 1179 0
+ 20 106
= 2502 2503
spec 1797 20 1798
spec 2504 0 2505
= 2499 16
spec 1629 8 1630
refl 22
law 2509
subst 2507 21 1178 2508 2510
subst 2500 2501 34 2506 2511
= 0 2499
+ 189 0
+ 105 28
= 2514 2515
= 1935 1840
all 2517
spec 26 20 261
spec 2518 8 2519
spec 2516 0 2520
subst 2513 22 23 2521 2510
subst 2498 22 34 2512 2522
gen 2523
gen 2524
gen 2525
mp 38 2496 2526
intro 2527
+ 20 16
+ 128 20
= 0 2530
spec 2518 0 2519
spec 1796 8 2532
refl 29
law 2534
subst 2531 29 2529 2533 2535
= 2497 106
refl 23
law 2538
subst 2537 11 16 1535 2539
subst 2498 2529 29 2536 2540
subst 2500 23 29 2541 2521
gen 2542
gen 2543
gen 2544
mp 33 2528 2545
intro 2546
+ 21 156
+ 20 1502
= 2548 2549
imp 24 2550
all 2551
+ 11 1
+ 8 2
= 2553 2554
ind 24
+ 21 1
= 2557 0
= 21 28
= 0 1161
refl 2
law 2561
subst 2560 2 0 427 2562
refl 11
law 2564
subst 2559 0 2 2563 2565
add0 11
law 2567
subst 2558 11 2554 2566 2568
mp 2555 2556 2569
+ 189 9
= 2571 0
s 22
s 2499
= 2574 0
s 23
s 2497
= 2577 0
+ 20 12
+ 105 2188
= 2580 106
= 0 1516
subst 2582 1502 12 2237 1582
refl 2579
law 2584
subst 2581 12 1502 2583 2585
= 0 2580
addS 20 11
law 2588
subst 2587 2579 2576 2589 2585
subst 2578 2579 2549 2586 2590
= 2574 156
refl 2573
law 2593
subst 2592 22 23 261 2594
subst 2575 2576 2549 2591 2595
addS 21 0
law 2597
subst 2572 2573 2549 2596 2598
intro 2599
gen 2600
mp 2552 2570 2601
gen 2602
gen 2603
mp 27 2547 2604
intro 2605
+ 156 8
= 1502 2607
imp 17 2608
all 2609
= 2 5
ind 17
+ 1 8
= 0 2613
refl 5
law 2615
subst 2614 5 0 1138 2616
subst 2005 0 5 2617 427
mp 2611 2612 2618
= 2188 0
s 16
+ 9 20
= 0 2622
spec 14 0 261
spec 13 8 2624
refl 2607
law 2626
subst 2623 2607 2621 2625 2627
= 2188 156
refl 12
law 2630
subst 2629 11 16 261 2631
subst 2620 2621 2607 2628 2632
subst 1517 12 2607 2633 2237
intro 2634
gen 2635
mp 2610 2619 2636
gen 2637
mp 19 2606 2638
intro 2639
+ 9 156
s 1502
= 2641 2642
imp 13 2643
all 2644
+ 156 1
= 2646 1160
ind 13
+ 9 1
= 2649 0
subst 1469 0 2 2563 1491
add0 156
law 2652
subst 2650 156 1160 2651 2653
mp 2647 2648 2654
+ 139 9
= 2656 0
s 10
s 1518
= 2659 0
s 12
s 2188
= 2662 156
refl 2661
law 2664
subst 2663 12 1502 2583 2665
= 2659 156
refl 2658
law 2668
subst 2667 10 12 261 2669
subst 2660 2661 2642 2666 2670
addS 9 0
law 2672
subst 2657 2658 2642 2671 2673
intro 2674
gen 2675
mp 2645 2655 2676
gen 2677
mp 15 2640 2678
intro 2679
+ 1 156
= 2681 156
imp 6 2682
all 2683
ind 6
add0 1
law 2686
mp 539 2685 2687
+ 1 9
= 2689 0
s 5
s 2613
= 2692 156
refl 2691
law 2694
subst 2693 5 0 261 2695
addS 1 0
law 2697
subst 2690 2691 156 2696 2698
intro 2699
gen 2700
mp 2684 2688 2701
mp 7 2680 2702
intro 2703
gen 427
mp 4 2704 2705"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) + n1) = n0) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) + n1) = n0)))) :=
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
