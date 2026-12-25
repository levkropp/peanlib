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
z
s 5
+ 4 6
= 3 7
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 2
= 15 7
imp 16 9
all 17
imp 18 9
+ 13 5
s 20
+ 0 5
s 22
= 21 23
imp 24 9
= 15 23
imp 26 9
all 27
imp 28 9
+ 13 2
= 30 0
imp 31 9
all 32
imp 33 9
imp 29 34
imp 34 29
imp 36 9
imp 35 37
imp 38 9
imp 25 39
imp 19 40
imp 12 41
all 42
all 43
all 44"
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
+ 20 1
s 224
= 10 225
imp 226 83
all 227
imp 228 83
imp 158 229
imp 229 158
hyp
s 96
+ 233 0
= 234 8
imp 235 83
all 236
imp 237 83
imp 238 83
= 11 96
imp 240 83
all 241
imp 242 83
imp 239 243
spec 180 8 232
spec 244 0 245
+ 225 8
s 247
+ 248 0
= 249 247
imp 250 83
all 251
imp 252 83
+ 8 1
s 254
+ 255 0
spec 143 256 232
+ 9 130
+ 258 0
= 259 247
imp 260 83
all 261
imp 262 83
= 249 258
imp 264 83
all 265
imp 266 83
+ 96 1
s 268
+ 269 20
s 270
+ 271 0
+ 130 233
= 272 273
imp 274 83
all 275
imp 276 83
+ 273 0
= 278 8
imp 279 83
all 280
imp 281 83
= 272 8
imp 283 83
all 284
imp 285 83
imp 282 286
imp 277 287
+ 111 1
s 289
+ 290 96
s 291
+ 292 0
= 293 20
imp 294 83
all 295
imp 296 83
= 293 8
imp 298 83
all 299
imp 300 83
imp 92 301
imp 297 302
all 303
+ 147 9
s 256
spec 109 306 232
spec 304 305 307
spec 288 256 308
+ 306 1
= 310 305
spec 265 1 232
+ 248 1
= 313 0
* 54 8
s 54
+ 195 316
+ 315 317
+ 55 318
= 0 258
= 258 0
* 1 8
+ 195 54
+ 322 323
+ 55 324
+ 315 323
+ 51 326
+ 325 327
+ 324 326
= 329 318
+ 54 1
= 331 54
* 1 96
+ 333 54
+ 195 334
* 54 20
+ 336 334
+ 335 337
+ 333 316
+ 336 339
= 338 340
+ 55 335
+ 51 337
+ 342 343
+ 55 340
= 344 345
imp 341 346
imp 332 347
* 1 111
+ 349 54
+ 333 350
* 54 96
+ 352 350
+ 351 353
= 354 8
+ 55 351
+ 51 353
+ 356 357
+ 55 8
= 358 359
imp 355 360
imp 332 361
all 362
= 331 20
* 1 203
+ 365 54
+ 349 366
* 54 111
+ 368 366
+ 367 369
= 370 8
+ 55 367
+ 51 369
+ 372 373
= 374 213
imp 371 375
imp 364 376
all 377
all 378
* 1 202
+ 380 54
+ 365 381
+ 382 96
= 383 8
+ 55 382
+ 51 96
+ 385 386
= 387 213
imp 384 388
imp 364 389
all 390
all 391
all 392
+ 55 111
+ 394 386
= 395 213
imp 207 396
imp 364 397
all 398
all 399
all 400
all 401
+ 54 203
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
spec 222 54 232
spec 413 1 414
spec 402 324 415
spec 393 326 416
spec 379 54 417
spec 363 318 418
spec 348 0 419
spec 3 54 232
mp 332 420 421
+ 323 323
= 423 317
+ 1 54
= 425 54
+ 334 334
= 427 339
+ 51 334
+ 55 334
+ 429 430
+ 55 339
= 431 432
imp 428 433
imp 426 434
+ 350 350
= 436 8
+ 51 350
+ 55 350
+ 438 439
= 440 359
imp 437 441
imp 426 442
all 443
= 425 20
+ 366 366
= 446 8
+ 51 366
+ 55 366
+ 448 449
= 450 213
imp 447 451
imp 445 452
all 453
all 454
+ 381 96
= 456 8
+ 51 381
+ 55 96
+ 458 459
= 460 213
imp 457 461
imp 445 462
all 463
all 464
all 465
+ 51 111
+ 467 459
= 468 213
imp 207 469
imp 445 470
all 471
all 472
all 473
all 474
+ 1 203
= 476 20
+ 467 211
= 478 213
imp 207 479
imp 477 480
all 481
all 482
all 483
all 484
all 485
spec 222 1 232
spec 486 54 487
spec 475 323 488
spec 466 323 489
spec 455 54 490
spec 444 317 491
spec 435 8 492
spec 6 54 232
mp 426 493 494
+ 54 54
= 496 316
+ 1 1
= 498 1
+ 51 54
+ 500 500
+ 51 316
= 501 502
imp 497 503
imp 499 504
= 496 8
+ 51 8
= 501 507
imp 506 508
imp 499 509
all 510
= 498 20
= 501 213
imp 506 513
imp 512 514
all 515
all 516
+ 54 96
= 518 8
+ 500 386
= 520 213
imp 519 521
imp 512 522
all 523
all 524
all 525
+ 467 386
= 527 213
imp 207 528
imp 512 529
all 530
all 531
all 532
all 533
spec 486 1 487
spec 534 54 535
spec 526 54 536
spec 517 1 537
spec 511 316 538
spec 505 20 539
spec 3 1 232
mp 499 540 541
= 496 0
s 331
= 544 147
refl 544
law 546
subst 545 331 54 421 547
addS 54 1
law 549
subst 543 544 316 548 550
mp 497 542 551
mp 424 495 552
mp 330 422 553
= 9 327
= 147 325
+ 315 335
= 9 557
= 130 0
+ 557 0
= 258 560
imp 559 561
imp 558 562
= 130 8
= 233 0
= 273 11
imp 565 566
imp 564 567
all 568
= 233 8
+ 233 20
= 571 11
imp 183 572
imp 570 573
all 574
all 575
spec 190 147 232
spec 576 9 577
spec 569 325 578
spec 563 327 579
= 9 0
+ 54 8
= 582 0
+ 51 324
+ 195 1
+ 322 585
+ 55 586
+ 584 587
+ 324 586
= 589 324
+ 333 1
+ 195 591
+ 335 592
= 593 335
+ 51 335
+ 55 592
+ 595 596
= 597 342
imp 594 598
imp 426 599
+ 349 1
+ 333 601
+ 351 602
= 603 8
+ 51 351
+ 55 602
+ 605 606
= 607 359
imp 604 608
imp 426 609
all 610
+ 365 1
+ 349 612
+ 367 613
= 614 8
+ 51 367
+ 55 613
+ 616 617
= 618 213
imp 615 619
imp 445 620
all 621
all 622
+ 51 382
+ 624 459
= 625 213
imp 384 626
imp 445 627
all 628
all 629
all 630
spec 475 324 488
spec 631 586 632
spec 623 54 633
spec 611 324 634
spec 600 0 635
mp 426 636 494
+ 323 585
= 638 323
+ 334 591
= 640 334
+ 51 591
+ 429 642
= 643 429
imp 641 644
imp 499 645
+ 350 601
= 647 8
+ 51 601
+ 438 649
= 650 507
imp 648 651
imp 499 652
all 653
+ 366 612
= 655 8
+ 51 612
+ 448 657
= 658 213
imp 656 659
imp 512 660
all 661
all 662
+ 458 386
= 664 213
imp 457 665
imp 512 666
all 667
all 668
all 669
spec 534 323 535
spec 670 585 671
spec 663 1 672
spec 654 323 673
spec 646 8 674
mp 499 675 541
+ 51 1
+ 500 677
= 678 500
imp 332 679
imp 499 680
= 331 8
= 678 507
imp 682 683
imp 499 684
all 685
= 678 213
imp 682 687
imp 512 688
all 689
all 690
spec 526 1 536
spec 691 1 692
spec 686 54 693
spec 681 20 694
mp 499 695 541
mp 332 696 421
mp 639 676 697
mp 590 637 698
= 0 587
= 54 584
+ 322 335
= 54 702
+ 702 0
= 582 704
imp 88 705
imp 703 706
= 54 8
+ 54 20
= 709 11
imp 183 710
imp 708 711
all 712
all 713
spec 190 54 232
spec 714 0 715
spec 713 584 716
spec 707 587 717
= 54 324
= 54 0
+ 322 0
= 54 721
imp 720 722
spec 200 0 232
spec 199 54 724
spec 723 324 725
= 54 323
= 54 196
imp 720 728
+ 333 0
= 8 730
imp 88 731
all 732
spec 200 8 232
spec 733 54 734
spec 729 323 735
= 54 54
= 54 730
imp 720 738
+ 349 0
= 8 740
imp 88 741
all 742
spec 200 20 232
spec 743 54 744
spec 739 54 745
refl 54
law 747
mp 737 746 748
mp 727 736 749
mp 719 726 750
mp 701 718 751
+ 315 592
= 0 753
= 753 0
add0 0
law 756
+ 0 586
+ 8 592
= 759 11
= 592 0
add0 1
law 762
+ 1 585
+ 1 591
= 765 5
= 591 0
= 591 2
spec 52 20 232
refl 585
law 770
subst 768 195 1 769 771
subst 767 498 1 763 772
refl 764
law 774
subst 766 585 1 773 775
+ 0 591
= 592 777
spec 52 8 232
refl 586
law 780
subst 778 322 1 779 781
subst 761 764 498 776 782
subst 761 498 1 763 783
refl 758
law 785
subst 760 586 1 784 786
+ 0 592
= 753 788
spec 56 0 232
refl 587
law 791
subst 789 55 0 790 792
subst 755 758 2 787 793
subst 755 2 0 757 794
subst 754 587 0 795 792
mp 700 752 796
subst 583 588 325 699 797
spec 193 0 232
subst 581 192 325 798 799
mp 556 580 800
= 709 0
+ 315 585
+ 51 803
+ 584 804
+ 324 803
= 806 326
+ 336 591
+ 335 808
= 809 337
+ 51 808
+ 595 811
= 812 343
imp 810 813
imp 499 814
+ 352 601
+ 351 816
= 817 8
+ 51 816
+ 605 819
= 820 507
imp 818 821
imp 499 822
all 823
+ 368 612
+ 367 825
= 826 8
+ 51 825
+ 616 828
= 829 213
imp 827 830
imp 512 831
all 832
all 833
+ 624 386
= 835 213
imp 384 836
imp 512 837
all 838
all 839
all 840
spec 534 324 535
spec 841 803 842
spec 834 1 843
spec 824 326 844
spec 815 0 845
mp 499 846 541
+ 55 591
+ 429 848
= 849 430
imp 641 850
imp 426 851
+ 55 601
+ 438 853
= 854 359
imp 648 855
imp 426 856
all 857
+ 55 612
+ 448 859
= 860 213
imp 656 861
imp 445 862
all 863
all 864
spec 466 585 489
spec 865 54 866
spec 858 323 867
spec 852 8 868
mp 426 869 494
mp 639 870 697
mp 807 847 871
= 8 804
= 709 704
imp 183 874
imp 703 875
= 96 0
= 518 11
imp 877 878
imp 708 879
all 880
spec 714 8 715
spec 881 584 882
spec 876 804 883
mp 701 884 751
+ 322 808
= 0 886
= 886 0
+ 1 8
spec 6 8 232
+ 1 803
+ 1 808
= 892 5
= 808 0
add0 8
law 895
+ 8 585
+ 20 591
= 898 28
refl 897
law 900
subst 899 585 1 773 901
= 808 777
spec 56 8 232
refl 803
law 905
subst 903 315 8 904 906
subst 894 897 254 902 907
subst 894 254 8 896 908
refl 891
law 910
subst 893 803 8 909 911
+ 0 808
= 886 913
spec 52 0 232
refl 804
law 916
subst 914 51 1 915 917
subst 888 891 889 912 918
subst 888 889 8 890 919
subst 887 804 8 920 917
mp 873 885 921
subst 802 805 327 872 922
spec 193 8 232
subst 559 582 327 923 924
mp 555 801 925
subst 321 328 319 554 926
refl 305
law 928
subst 320 305 319 927 929
+ 51 586
+ 319 931
+ 318 586
= 933 318
+ 340 592
= 935 340
+ 51 592
+ 345 937
= 938 345
imp 936 939
imp 332 940
+ 349 316
+ 352 942
+ 943 602
= 944 8
+ 55 943
+ 51 602
+ 946 947
= 948 359
imp 945 949
imp 332 950
all 951
+ 365 316
+ 368 953
+ 954 613
= 955 8
+ 55 954
+ 51 613
+ 957 958
= 959 213
imp 956 960
imp 364 961
all 962
all 963
* 54 203
+ 380 316
+ 965 966
+ 967 96
= 968 8
+ 55 967
+ 970 386
= 971 213
imp 969 972
imp 364 973
all 974
all 975
all 976
spec 402 318 415
spec 977 586 978
spec 964 54 979
spec 952 318 980
spec 941 0 981
mp 332 982 421
+ 317 585
= 984 317
+ 339 591
= 986 339
+ 432 642
= 988 432
imp 987 989
imp 332 990
+ 942 601
= 992 8
+ 55 942
+ 994 649
= 995 359
imp 993 996
imp 332 997
all 998
+ 953 612
= 1000 8
+ 55 953
+ 1002 657
= 1003 213
imp 1001 1004
imp 364 1005
all 1006
all 1007
+ 966 96
= 1009 8
+ 55 966
+ 1011 386
= 1012 213
imp 1010 1013
imp 364 1014
all 1015
all 1016
all 1017
spec 402 317 415
spec 1018 585 1019
spec 1008 54 1020
spec 999 317 1021
spec 991 8 1022
mp 332 1023 421
+ 316 1
= 1025 316
+ 502 677
= 1027 502
imp 1026 1028
imp 499 1029
= 1025 8
= 1027 507
imp 1031 1032
imp 499 1033
all 1034
= 1027 213
imp 1031 1036
imp 512 1037
all 1038
all 1039
+ 316 96
= 1041 8
+ 502 386
= 1043 213
imp 1042 1044
imp 512 1045
all 1046
all 1047
all 1048
spec 534 316 535
spec 1049 1 1050
spec 1040 1 1051
spec 1035 316 1052
spec 1030 20 1053
mp 499 1054 541
spec 3 316 232
mp 1026 1055 1056
mp 985 1024 1057
mp 934 983 1058
= 1 931
= 306 319
+ 315 340
= 248 1062
= 1 0
+ 1062 0
= 313 1065
imp 1064 1066
imp 1063 1067
= 271 8
+ 271 1
= 1070 11
imp 1064 1071
imp 1069 1072
all 1073
= 292 8
+ 292 20
= 1076 11
imp 183 1077
imp 1075 1078
all 1079
all 1080
spec 190 306 232
spec 1081 1 1082
spec 1074 319 1083
spec 1068 931 1084
= 248 0
+ 54 256
+ 54 247
= 1088 0
+ 55 326
+ 584 1090
+ 55 337
+ 595 1092
= 1093 345
imp 341 1094
imp 426 1095
+ 55 353
+ 605 1097
= 1098 359
imp 355 1099
imp 426 1100
all 1101
+ 55 369
+ 616 1103
= 1104 213
imp 371 1105
imp 445 1106
all 1107
all 1108
spec 631 326 632
spec 1109 54 1110
spec 1102 318 1111
spec 1096 0 1112
mp 426 1113 494
mp 330 1114 553
= 256 1090
= 247 0
= 1088 704
imp 1117 1118
imp 703 1119
= 270 0
+ 54 270
= 1122 11
imp 1121 1123
imp 708 1124
all 1125
spec 714 256 715
spec 1126 584 1127
spec 1120 1090 1128
mp 701 1129 751
+ 327 587
+ 326 586
= 1132 326
+ 337 592
= 1134 337
+ 343 596
= 1136 1092
imp 1135 1137
imp 426 1138
+ 353 602
= 1140 8
+ 357 606
= 1142 359
imp 1141 1143
imp 426 1144
all 1145
+ 369 613
= 1147 8
+ 373 617
= 1149 213
imp 1148 1150
imp 445 1151
all 1152
all 1153
+ 965 381
+ 1155 96
= 1156 8
+ 51 1155
+ 1158 459
= 1159 213
imp 1157 1160
imp 445 1161
all 1162
all 1163
all 1164
spec 475 326 488
spec 1165 586 1166
spec 1154 54 1167
spec 1146 326 1168
spec 1139 0 1169
mp 426 1170 494
+ 430 642
= 1172 430
imp 641 1173
imp 332 1174
+ 439 649
= 1176 359
imp 648 1177
imp 332 1178
all 1179
+ 449 657
= 1181 213
imp 656 1182
imp 364 1183
all 1184
all 1185
+ 55 381
+ 1187 386
= 1188 213
imp 457 1189
imp 364 1190
all 1191
all 1192
all 1193
spec 402 323 415
spec 1194 585 1195
spec 1186 54 1196
spec 1180 323 1197
spec 1175 8 1198
mp 332 1199 421
mp 639 1200 697
mp 1133 1171 1201
= 255 327
+ 322 337
= 225 1204
+ 1204 0
= 247 1206
imp 88 1207
imp 1205 1208
= 269 8
= 270 11
imp 183 1211
imp 1210 1212
all 1213
= 290 8
+ 290 20
= 1216 11
imp 183 1217
imp 1215 1218
all 1219
all 1220
spec 190 255 232
spec 1221 0 1222
spec 1214 327 1223
spec 1209 587 1224
= 225 0
+ 54 254
+ 54 224
= 1228 0
= 254 804
= 224 0
= 1228 704
imp 1231 1232
imp 703 1233
= 268 0
+ 54 268
= 1236 11
imp 1235 1237
imp 708 1238
all 1239
spec 714 254 715
spec 1240 584 1241
spec 1234 804 1242
mp 701 1243 751
+ 804 931
+ 803 586
= 1246 803
+ 808 592
= 1248 808
+ 811 937
= 1250 811
imp 1249 1251
imp 499 1252
+ 816 602
= 1254 8
+ 819 947
= 1256 507
imp 1255 1257
imp 499 1258
all 1259
+ 825 613
= 1261 8
+ 828 958
= 1263 213
imp 1262 1264
imp 512 1265
all 1266
all 1267
+ 380 1
+ 965 1269
+ 1270 96
= 1271 8
+ 51 1270
+ 1273 386
= 1274 213
imp 1272 1275
imp 512 1276
all 1277
all 1278
all 1279
spec 534 803 535
spec 1280 586 1281
spec 1268 1 1282
spec 1260 803 1283
spec 1253 0 1284
mp 499 1285 541
+ 585 585
= 1287 585
+ 591 591
= 1289 591
+ 848 642
= 1291 848
imp 1290 1292
imp 332 1293
+ 601 601
= 1295 8
+ 853 649
= 1297 359
imp 1296 1298
imp 332 1299
all 1300
+ 612 612
= 1302 8
+ 859 657
= 1304 213
imp 1303 1305
imp 364 1306
all 1307
all 1308
+ 1269 96
= 1310 8
+ 55 1269
+ 1312 386
= 1313 213
imp 1311 1314
imp 364 1315
all 1316
all 1317
all 1318
spec 402 585 415
spec 1319 585 1320
spec 1309 54 1321
spec 1301 585 1322
spec 1294 8 1323
mp 332 1324 421
+ 677 677
= 1326 677
imp 499 1327
imp 499 1328
= 498 8
= 1326 507
imp 1330 1331
imp 499 1332
all 1333
= 1326 213
imp 1330 1335
imp 512 1336
all 1337
all 1338
+ 1 96
= 1340 8
+ 677 386
= 1342 213
imp 1341 1343
imp 512 1344
all 1345
all 1346
all 1347
spec 534 1 535
spec 1348 1 1349
spec 1339 1 1350
spec 1334 1 1351
spec 1329 20 1352
mp 499 1353 541
mp 499 1354 541
mp 1288 1325 1355
mp 1247 1286 1356
= 20 886
+ 886 0
= 224 1359
imp 1064 1360
imp 1358 1361
= 268 11
imp 1064 1363
imp 182 1364
all 1365
= 111 8
= 117 11
imp 183 1368
imp 1367 1369
all 1370
all 1371
spec 190 8 232
spec 1372 1 1373
spec 1366 804 1374
spec 1362 931 1375
mp 873 1376 921
= 1 586
= 1 721
imp 1064 1379
spec 199 1 724
spec 1380 586 1381
= 1 585
= 1 196
imp 1064 1384
spec 733 1 734
spec 1385 585 1386
= 1 1
= 1 730
imp 1064 1389
spec 743 1 744
spec 1390 1 1391
refl 1
law 1393
mp 1388 1392 1394
mp 1383 1387 1395
mp 1378 1382 1396
mp 1060 1377 1397
subst 1231 1245 804 1357 1398
mp 1230 1244 1399
subst 1229 805 327 872 1400
spec 193 254 232
subst 1226 1227 327 1401 1402
mp 1203 1225 1403
mp 700 1404 796
subst 1117 1131 1090 1202 1405
mp 1116 1130 1406
subst 1089 1091 319 1115 1407
spec 193 256 232
subst 1086 1087 319 1408 1409
mp 1061 1085 1410
mp 1060 1411 1397
subst 314 932 319 1059 1412
subst 314 319 305 930 1413
mp 311 312 1414
intro 1415
mp 267 309 1416
= 131 269
imp 1418 83
all 1419
imp 1420 83
+ 269 8
= 278 1422
imp 1423 83
all 1424
imp 1425 83
imp 238 1426
imp 1421 1427
= 234 290
imp 1429 83
all 1430
imp 1431 83
+ 571 0
+ 290 8
= 1433 1434
imp 1435 83
all 1436
imp 1437 83
imp 92 1438
imp 1432 1439
all 1440
s 111
+ 1442 0
= 1443 96
imp 1444 83
all 1445
imp 1446 83
+ 1442 20
+ 1448 0
= 1449 119
imp 1450 83
all 1451
imp 1452 83
imp 92 1453
imp 1447 1454
all 1455
all 1456
spec 128 147 232
spec 1457 255 1458
spec 1441 9 1459
spec 1428 0 1460
mp 229 1461 232
mp 166 1462 232
mp 263 1417 1463
mp 253 257 1464
intro 1465
mp 178 246 1466
intro 1467
mp 231 232 1468
+ 225 0
= 1470 8
imp 1471 83
all 1472
imp 1473 83
imp 1474 83
+ 269 0
= 1476 8
imp 1477 83
all 1478
imp 1479 83
imp 1480 83
= 10 269
imp 1482 83
all 1483
imp 1484 83
imp 1481 1485
spec 176 255 232
spec 1486 0 1487
s 21
+ 1489 0
= 1490 21
imp 1491 83
all 1492
imp 1493 83
spec 143 11 232
+ 8 225
+ 1496 0
= 1497 21
imp 1498 83
all 1499
imp 1500 83
= 1490 1496
imp 1502 83
all 1503
imp 1504 83
s 184
+ 1506 0
+ 20 269
= 1507 1508
imp 1509 83
all 1510
imp 1511 83
+ 1508 0
= 1513 8
imp 1514 83
all 1515
imp 1516 83
= 1507 8
imp 1518 83
all 1519
imp 1520 83
imp 1517 1521
imp 1512 1522
s 206
+ 1524 0
= 1525 20
imp 1526 83
all 1527
imp 1528 83
= 1525 8
imp 1530 83
all 1531
imp 1532 83
imp 92 1533
imp 1529 1534
all 1535
+ 0 255
spec 109 12 232
spec 1536 1537 1538
spec 1523 11 1539
+ 12 1
= 1541 1537
spec 1503 1 232
+ 1489 1
= 1544 0
= 0 1496
= 1496 0
+ 587 327
+ 586 326
= 1549 326
+ 592 337
= 1551 337
+ 596 343
= 1553 1092
imp 1552 1554
imp 332 1555
+ 602 353
= 1557 8
+ 606 357
= 1559 359
imp 1558 1560
imp 332 1561
all 1562
+ 613 369
= 1564 8
+ 617 373
= 1566 213
imp 1565 1567
imp 364 1568
all 1569
all 1570
+ 365 1269
+ 1572 96
= 1573 8
+ 55 1572
+ 1575 386
= 1576 213
imp 1574 1577
imp 364 1578
all 1579
all 1580
all 1581
spec 402 586 415
spec 1582 326 1583
spec 1571 54 1584
spec 1563 326 1585
spec 1556 0 1586
mp 332 1587 421
+ 585 323
= 1589 323
+ 591 334
= 1591 334
+ 642 430
= 1593 430
imp 1592 1594
imp 426 1595
+ 601 350
= 1597 8
+ 649 439
= 1599 359
imp 1598 1600
imp 426 1601
all 1602
+ 612 366
= 1604 8
+ 657 449
= 1606 213
imp 1605 1607
imp 445 1608
all 1609
all 1610
+ 51 1269
+ 1612 459
= 1613 213
imp 1311 1614
imp 445 1615
all 1616
all 1617
all 1618
spec 475 585 488
spec 1619 323 1620
spec 1611 54 1621
spec 1603 323 1622
spec 1596 8 1623
mp 426 1624 494
+ 677 500
= 1626 500
imp 426 1627
imp 499 1628
= 425 8
= 1626 507
imp 1630 1631
imp 499 1632
all 1633
= 1626 213
imp 1630 1635
imp 512 1636
all 1637
all 1638
spec 1348 54 1349
spec 1639 1 1640
spec 1634 54 1641
spec 1629 20 1642
mp 499 1643 541
mp 426 1644 494
mp 1590 1625 1645
mp 1550 1588 1646
= 8 753
+ 753 0
= 1496 1649
imp 1226 1650
imp 1648 1651
= 269 0
= 1508 11
imp 1653 1654
imp 40 1655
all 1656
spec 190 0 232
spec 189 255 1658
spec 1657 587 1659
spec 1652 327 1660
mp 700 1661 796
mp 1203 1662 1403
subst 1547 1548 1090 1647 1663
refl 1537
law 1665
subst 1546 1537 1090 1664 1666
+ 1090 931
+ 1092 937
= 1669 1092
imp 1135 1670
imp 332 1671
+ 1097 947
= 1673 359
imp 1141 1674
imp 332 1675
all 1676
+ 1103 958
= 1678 213
imp 1148 1679
imp 364 1680
all 1681
all 1682
+ 55 1155
+ 1684 386
= 1685 213
imp 1157 1686
imp 364 1687
all 1688
all 1689
all 1690
spec 402 326 415
spec 1691 586 1692
spec 1683 54 1693
spec 1677 326 1694
spec 1672 0 1695
mp 332 1696 421
mp 1133 1697 1201
= 12 1090
+ 315 337
= 1489 1700
+ 1700 0
= 1544 1702
imp 1064 1703
imp 1701 1704
= 1506 8
+ 1506 1
= 1707 11
imp 1064 1708
imp 1706 1709
all 1710
= 1524 8
+ 1524 20
= 1713 11
imp 183 1714
imp 1712 1715
all 1716
all 1717
spec 190 12 232
spec 1718 1 1719
spec 1711 1090 1720
spec 1705 931 1721
= 1489 0
+ 54 11
+ 54 21
= 1725 0
+ 55 803
+ 584 1727
+ 55 808
+ 595 1729
= 1730 1092
imp 810 1731
imp 426 1732
+ 55 816
+ 605 1734
= 1735 359
imp 818 1736
imp 426 1737
all 1738
+ 55 825
+ 616 1740
= 1741 213
imp 827 1742
imp 445 1743
all 1744
all 1745
spec 631 803 632
spec 1746 54 1747
spec 1739 326 1748
spec 1733 0 1749
mp 426 1750 494
mp 807 1751 871
= 11 1727
= 21 0
= 1725 704
imp 1754 1755
imp 703 1756
= 184 0
+ 54 184
= 1759 11
imp 1758 1760
imp 708 1761
all 1762
spec 714 11 715
spec 1763 584 1764
spec 1757 1727 1765
mp 701 1766 751
+ 804 587
+ 811 596
= 1769 1729
imp 1249 1770
imp 426 1771
+ 819 606
= 1773 359
imp 1255 1774
imp 426 1775
all 1776
+ 828 617
= 1778 213
imp 1262 1779
imp 445 1780
all 1781
all 1782
+ 1273 459
= 1784 213
imp 1272 1785
imp 445 1786
all 1787
all 1788
all 1789
spec 475 803 488
spec 1790 586 1791
spec 1783 54 1792
spec 1777 803 1793
spec 1772 0 1794
mp 426 1795 494
mp 1247 1796 1356
= 21 1359
imp 88 1798
imp 1358 1799
spec 1372 0 1373
spec 188 804 1801
spec 1800 587 1802
mp 873 1803 921
mp 700 1804 796
subst 1754 1768 1727 1797 1805
mp 1753 1767 1806
subst 1726 1728 1090 1752 1807
spec 193 11 232
subst 1723 1724 1090 1808 1809
mp 1699 1722 1810
mp 1060 1811 1397
subst 1545 1668 1090 1698 1812
subst 1545 1090 1537 1667 1813
mp 1542 1543 1814
intro 1815
mp 1505 1540 1816
= 28 96
imp 1818 83
all 1819
imp 1820 83
= 1513 119
imp 1822 83
all 1823
imp 1824 83
imp 1480 1825
imp 1821 1826
= 97 111
imp 1828 83
all 1829
imp 1830 83
+ 184 0
+ 111 8
= 1832 1833
imp 1834 83
all 1835
imp 1836 83
imp 92 1837
imp 1831 1838
all 1839
spec 128 0 232
spec 127 8 1841
spec 1840 255 1842
spec 1827 0 1843
mp 158 1844 232
mp 1474 1845 232
mp 1501 1817 1846
mp 1494 1495 1847
intro 1848
mp 1475 1488 1849
intro 1850
mp 230 1469 1851
intro 1852
intro 1853
intro 1854
intro 1855
gen 1856
gen 1857
gen 1858
intro 1859
v n7
* 1861 8
+ 1862 203
* 202 8
+ 1864 111
+ 1863 1865
= 1866 0
* 204 0
+ 1868 206
+ 1861 202
* 1870 8
+ 203 111
+ 1871 1872
= 1873 0
+ 70 206
* 96 8
+ 1876 1872
+ 1876 0
= 1877 1878
refl 1875
law 1880
subst 1879 206 8 232 1881
+ 64 1872
= 1873 1883
refl 1869
law 1885
subst 1884 204 20 232 1886
subst 1874 1875 213 1882 1887
* 0 203
* 0 202
+ 96 111
+ 1890 1891
+ 1889 1892
= 0 1873
+ 1889 1890
+ 1895 1891
* 8 202
* 8 1861
+ 1897 1898
+ 1899 0
+ 1898 0
+ 1897 1901
= 1900 1902
* 20 1861
+ 1904 8
+ 1905 0
+ 1904 11
= 1906 1907
all 1908
spec 26 1889 232
spec 1909 1890 1910
spec 1903 1891 1911
+ 1895 206
+ 1899 1872
= 1914 1900
+ 203 0
+ 0 203
= 1916 1917
spec 18 111 232
spec 1918 96 1919
refl 1913
law 1921
subst 1915 206 1891 1920 1922
+ 0 1872
= 1873 1924
= 1871 0
+ 203 202
* 1927 0
+ 202 1861
* 1929 8
= 1930 0
+ 210 208
+ 1864 1862
= 1933 0
+ 1889 208
+ 1897 1862
+ 1897 0
= 1936 1937
* 1861 0
* 0 1861
= 1939 1940
spec 66 202 232
spec 1941 0 1942
refl 1935
law 1944
subst 1938 208 1890 1943 1945
+ 0 1862
= 1933 1947
= 208 1890
spec 66 203 232
spec 1949 0 1950
refl 1932
law 1952
subst 1948 210 1889 1951 1953
subst 1934 1935 1895 1946 1954
* 1929 0
+ 208 1939
= 1956 1957
+ 1861 8
* 1959 0
+ 1939 59
= 1960 1961
all 1962
spec 80 203 232
spec 1963 202 1964
spec 1958 0 1965
subst 1931 1932 1895 1955 1966
= 1871 64
+ 1861 0
+ 0 1861
= 1969 1970
spec 18 202 232
spec 1971 203 1972
refl 1868
law 1974
subst 1968 204 1927 1973 1975
subst 1926 1928 1895 1967 1976
subst 1925 1868 1895 1977 1886
subst 1874 1913 1896 1923 1978
subst 1874 1896 1893 1912 1979
subst 1894 1869 1893 1980 1886
+ 1890 111
+ 1889 96
+ 1982 1983
+ 1898 203
+ 1897 111
+ 1985 1986
= 1987 0
+ 1889 1891
+ 1890 1989
+ 1898 1937
= 1991 1902
v n8
* 20 1993
+ 1994 11
+ 1994 0
+ 8 1996
= 1995 1997
all 1998
spec 37 1890 232
spec 1999 1889 2000
spec 1992 1891 2001
+ 111 1983
+ 1890 2003
+ 203 1986
+ 1898 2005
= 2006 1901
= 2005 0
+ 1889 206
+ 1897 1872
= 2010 1937
refl 2009
law 2012
subst 2011 206 1891 1920 2013
+ 203 1937
+ 1897 1916
= 2015 2016
+ 202 11
+ 202 0
+ 8 2019
= 2018 2020
all 2021
spec 37 111 232
spec 2022 1889 2023
spec 2017 96 2024
subst 2008 2009 1989 2014 2025
refl 2004
law 2027
subst 2007 2003 1989 2026 2028
+ 1985 0
+ 1898 1916
= 2030 2031
+ 1994 8
+ 2033 0
= 2034 1995
all 2035
spec 26 1890 232
spec 2036 111 2037
spec 2032 1983 2038
subst 1988 2004 1990 2029 2039
subst 1988 1990 1893 2002 2040
+ 1982 211
+ 1985 1865
= 2043 2030
+ 0 111
= 1865 2045
refl 211
law 2047
subst 2046 210 1889 1951 2048
refl 2042
law 2050
subst 2044 211 1983 2049 2051
+ 0 1865
= 1866 2053
= 1863 1917
refl 209
law 2056
subst 2055 208 1890 1943 2057
refl 212
law 2059
subst 2054 209 1982 2058 2060
subst 1867 2042 1984 2052 2061
subst 1867 1984 1893 2041 2062
subst 1867 1893 1869 1981 2063
subst 1867 1869 213 1888 2064
intro 2065
intro 2066
gen 2067
gen 2068
gen 2069
gen 2070
gen 2071
gen 2072
gen 2073
mp 223 1860 2074
intro 2075
+ 333 8
= 0 2077
= 2077 0
spec 6 0 232
= 2077 16
refl 196
law 2082
subst 2081 195 1 769 2083
subst 2079 5 0 2080 2084
subst 2078 196 0 2085 2083
subst 183 0 196 2086 232
intro 2087
gen 2088
gen 2089
gen 2090
mp 201 2076 2091
intro 2092
+ 0 54
spec 18 0 232
spec 17 54 2095
+ 8 54
= 0 2097
= 2097 0
s 2
= 255 147
refl 2100
law 2102
subst 2101 2 0 757 2103
addS 0 1
law 2105
subst 2099 2100 147 2104 2106
refl 2094
law 2108
subst 2098 2094 147 2107 2109
subst 581 2094 192 2096 2110
gen 2111
mp 194 2093 2112
intro 2113
= 206 0
+ 8 20
+ 20 96
= 2117 28
refl 2116
law 2119
subst 2118 20 0 232 2120
+ 0 96
= 206 2122
refl 184
law 2124
subst 2123 96 8 232 2125
subst 2115 2116 11 2121 2126
intro 2127
intro 2128
gen 2129
gen 2130
gen 2131
gen 2132
mp 191 2114 2133
intro 2134
imp 158 83
spec 176 0 232
spec 175 8 2137
mp 2136 2138 232
mp 166 232 2139
intro 2140
dne 2141
intro 2142
gen 2143
gen 2144
mp 181 2135 2145
intro 2146
= 0 8
imp 2148 83
spec 169 0 232
spec 168 8 2150
imp 105 83
imp 2152 243
spec 160 8 232
spec 2153 0 2154
mp 154 2155 232
mp 158 2151 2156
imp 183 105
spec 94 8 232
spec 2158 0 2159
refl 0
law 2161
subst 2148 0 8 232 2162
mp 88 2160 2163
mp 92 232 2164
intro 2165
mp 2149 2157 2166
intro 2167
gen 2168
gen 2169
mp 177 2147 2170
intro 2171
= 234 20
imp 2173 83
all 2174
imp 2175 83
spec 152 0 232
mp 146 2177 232
spec 1445 0 232
+ 1442 8
= 2180 0
= 0 96
= 0 117
refl 119
law 2184
subst 2183 119 20 232 2185
refl 20
law 2187
subst 2182 20 119 2186 2188
= 2180 112
= 0 20
refl 8
law 2192
subst 2191 8 147 232 2193
+ 54 2122
+ 96 147
+ 111 9
= 0 2197
= 2197 0
+ 96 192
+ 111 582
= 2201 0
+ 54 97
+ 54 1833
= 2204 192
= 112 2045
spec 18 96 232
spec 2206 0 2207
refl 2203
law 2209
subst 2205 97 2122 2208 2210
+ 111 192
+ 54 112
= 2212 2213
+ 203 11
+ 8 1916
= 2215 2216
all 2217
spec 37 96 232
spec 2218 54 2219
spec 2214 0 2220
subst 2202 2203 2195 2211 2221
= 2197 112
refl 2196
law 2224
subst 2223 147 192 2111 2225
subst 2199 2200 2195 2222 2226
subst 2198 2196 2195 2227 2225
+ 518 0
+ 54 111
+ 2230 8
= 2231 0
+ 2230 0
= 2233 2213
+ 582 0
= 2235 1724
all 2236
spec 26 54 232
spec 2237 96 2238
spec 2234 0 2239
subst 2232 2203 2195 2211 2240
= 2180 16
= 1442 0
+ 96 54
spec 2206 54 2207
+ 111 54
= 0 2246
= 2246 0
= 290 147
add0 96
law 2250
refl 269
law 2252
subst 2249 268 96 2251 2253
addS 96 1
law 2255
subst 2248 269 233 2254 2256
refl 2244
law 2258
subst 2247 2244 233 2257 2259
subst 2243 2244 518 2245 2260
refl 234
law 2262
subst 2242 233 518 2261 2263
subst 2181 2229 2195 2241 2264
subst 2181 2195 2196 2228 2265
subst 2190 147 8 2194 2266
subst 2181 119 20 2189 2267
mp 2173 2179 2268
intro 2269
mp 1447 232 2270
intro 2271
gen 2272
mp 150 2178 2273
intro 2274
dne 2275
mp 2176 232 2276
intro 2277
= 96 97
subst 2148 0 1 232 2162
= 0 268
add0 20
law 2282
refl 224
law 2284
subst 2281 224 20 2283 2285
subst 2279 1 0 2280 2286
subst 877 28 8 232 2287
mp 40 232 2288
intro 2289
dne 2290
mp 2176 232 2291
intro 2292
mp 146 2278 2293
intro 2294
dne 2295
mp 2176 232 2296
intro 2297
gen 2298
mp 91 232 2299
intro 2300
dne 2301
intro 2302
intro 2303
gen 2304
gen 2305
mp 170 2172 2306
intro 2307
= 11 130
imp 2309 83
all 2310
imp 2311 83
imp 178 2312
all 2313
imp 160 2314
all 2315
imp 86 83
= 11 1
imp 2318 83
all 2319
imp 2320 83
imp 2317 2321
all 2322
ind 160
spec 86 0 232
mp 86 232 2325
intro 2326
dne 2327
intro 2328
gen 2329
mp 2323 2324 2330
= 28 233
imp 2332 83
all 2333
imp 2334 83
= 11 1442
imp 2336 83
all 2337
imp 2338 83
spec 137 0 232
spec 136 20 2340
= 112 8
imp 2342 83
all 2343
imp 2344 83
imp 2345 83
= 11 111
imp 2347 83
all 2348
imp 2349 83
imp 2346 2350
spec 2351 0 232
= 1443 8
imp 2353 83
all 2354
imp 2355 83
= 1443 9
imp 2357 83
all 2358
imp 2359 83
imp 2345 2360
spec 137 20 232
spec 2361 0 2362
mp 105 2363 232
subst 2356 147 8 2194 2364
mp 2176 232 2365
intro 2366
mp 2152 2352 2367
mp 243 2341 2368
subst 2339 147 8 2194 2369
mp 2335 232 2370
intro 2371
gen 2372
mp 150 2178 2373
intro 2374
dne 2375
mp 2312 232 2376
intro 2377
= 11 233
imp 2379 83
all 2380
imp 2381 83
spec 86 9 232
subst 2382 1 0 2280 2383
mp 2312 232 2384
intro 2385
mp 146 2378 2386
intro 2387
dne 2388
intro 2389
gen 2390
intro 2391
gen 2392
mp 2316 2331 2393
mp 161 2308 2394
intro 2395
= 147 1
imp 2397 83
= 9 147
imp 2399 83
all 2400
imp 2401 83
imp 2398 2402
imp 152 2403
all 2404
imp 1388 83
= 1 147
imp 2407 83
all 2408
imp 2409 83
imp 2406 2410
ind 152
mp 1388 232 1394
intro 2413
dne 2414
intro 2415
mp 2411 2412 2416
= 147 147
spec 2400 0 232
refl 147
law 2420
mp 2418 2419 2421
intro 2422
intro 2423
intro 2424
gen 2425
mp 2405 2417 2426
mp 153 2396 2427
intro 2428
nz 0
law 2430
+ 8 147
= 2432 254
+ 0 9
= 2434 2
= 9 1
imp 2435 2436
+ 0 130
= 2438 16
imp 2439 564
all 2440
spec 49 147 232
spec 2441 1 2442
spec 2437 8 2443
+ 20 9
= 2445 0
+ 130 8
= 2447 0
= 0 224
refl 254
law 2450
subst 2449 254 8 896 2451
subst 2448 8 254 2452 232
+ 54 16
= 0 2447
+ 709 8
= 2456 0
= 1725 192
= 28 45
spec 18 8 232
spec 2459 0 2460
refl 1724
law 2462
subst 2458 11 16 2461 2463
+ 709 0
+ 54 28
= 2465 2466
spec 2237 8 2238
spec 2467 0 2468
subst 2457 1724 2454 2464 2469
= 2447 16
spec 2459 54 2460
+ 20 54
= 0 2473
= 2473 0
= 225 147
refl 255
law 2477
subst 2476 254 8 896 2478
addS 8 1
law 2480
subst 2475 255 9 2479 2481
refl 2097
law 2483
subst 2474 2097 9 2482 2484
subst 559 2097 582 2472 2485
refl 10
law 2487
subst 2471 9 582 2486 2488
subst 2448 2235 2454 2470 2489
subst 2455 10 2454 2490 2488
+ 8 192
+ 20 582
= 2493 0
+ 20 192
= 2495 2466
+ 96 11
+ 8 97
= 2497 2498
all 2499
spec 37 8 232
spec 2500 54 2501
spec 2496 0 2502
subst 2494 1724 2454 2464 2503
= 2445 28
refl 2432
law 2506
subst 2505 147 192 2111 2507
subst 2446 2492 2454 2504 2508
subst 2446 2454 10 2491 2509
subst 2446 10 254 2453 2510
mp 2433 2444 2511
mp 2397 2431 2512
mp 83 232 2513
intro 2514
gen 2515
mp 141 232 2516
intro 2517
dne 2518
intro 2519
gen 2520
mp 144 2429 2521
intro 2522
= 234 130
imp 2524 83
all 2525
imp 2526 83
spec 2525 0 232
+ 233 8
= 2529 147
= 0 119
refl 28
law 2532
subst 2531 28 8 232 2533
subst 2191 8 28 2534 2193
= 2529 0
+ 54 45
s 28
s 119
= 0 2539
= 2539 0
+ 45 54
+ 8 96
+ 2543 54
= 2544 0
+ 0 709
= 2492 1724
spec 37 0 232
spec 36 54 2548
spec 2547 20 2549
+ 0 2473
+ 8 2244
= 2552 11
= 97 2122
spec 18 20 232
spec 2554 54 2555
refl 2551
law 2557
subst 2553 2473 709 2556 2558
+ 2543 0
= 2560 2498
spec 26 0 232
spec 25 20 2562
spec 2561 54 2563
subst 2545 2551 2546 2559 2564
subst 2545 2546 2537 2550 2565
s 45
= 0 2544
+ 45 1
s 2569
+ 2543 1
s 2571
= 2572 147
add0 45
law 2574
refl 2570
law 2576
subst 2573 2569 45 2575 2577
addS 45 1
law 2579
subst 2545 2570 2567 2578 2580
refl 2542
law 2582
subst 2568 2542 2567 2581 2583
= 2539 147
spec 2554 0 2555
refl 2538
law 2587
subst 2585 28 45 2586 2588
subst 2541 2567 2542 2584 2589
subst 2541 2542 2537 2566 2590
subst 2540 2538 2537 2591 2588
+ 518 8
= 2593 0
+ 54 119
= 2595 192
refl 2466
law 2597
subst 2596 28 45 2586 2598
= 2229 2203
spec 2237 20 2238
spec 2600 0 2601
subst 2594 2466 2537 2599 2602
= 2529 16
= 0 2244
= 2244 0
= 269 147
refl 225
law 2608
subst 2607 224 20 2283 2609
addS 20 1
law 2611
subst 2606 225 130 2610 2612
refl 2473
law 2614
subst 2605 2473 130 2613 2615
subst 565 2473 709 2556 2616
refl 131
law 2618
subst 2604 130 709 2617 2619
subst 2536 2465 2537 2603 2620
subst 2536 2537 2538 2592 2621
subst 2530 28 8 2535 2622
mp 132 2528 2623
intro 2624
mp 2527 232 2625
intro 2626
gen 2627
mp 91 232 2628
intro 2629
dne 2630
intro 2631
gen 2632
gen 2633
mp 138 2523 2634
intro 2635
+ 203 96
+ 2637 0
= 2638 117
imp 2639 83
all 2640
imp 2641 83
+ 202 111
+ 2643 0
= 2644 2637
imp 2645 83
all 2646
imp 2647 83
+ 2637 11
= 2649 117
spec 2646 11 232
+ 2643 21
= 2652 2122
+ 203 8
= 0 203
+ 202 20
= 0 2656
refl 2654
law 2658
subst 2657 2654 111 232 2659
refl 111
law 2661
subst 2655 111 2654 2660 2662
+ 2656 0
= 2652 2664
= 0 1833
refl 97
law 2667
subst 2666 97 20 232 2668
subst 2182 20 97 2669 2188
= 2652 0
+ 96 203
+ 8 2672
+ 0 2673
+ 2654 97
+ 2656 1833
= 0 2676
= 2676 0
+ 8 203
+ 2679 2122
+ 20 202
+ 8 111
+ 2681 2682
= 2683 0
+ 0 2672
+ 8 2685
spec 2500 0 2501
spec 35 2672 2687
+ 203 2122
+ 8 2689
+ 202 2682
+ 20 2691
= 2692 28
= 2691 0
+ 0 2637
+ 8 2643
= 2696 11
+ 0 202
= 2019 2698
spec 18 203 232
spec 2699 96 2700
refl 2695
law 2702
subst 2697 2637 2672 2701 2703
+ 1861 11
+ 8 1969
= 2705 2706
all 2707
spec 37 203 232
spec 2708 0 2709
spec 2021 96 2710
subst 2694 2695 2685 2704 2711
refl 2690
law 2713
subst 2693 2689 2685 2712 2714
+ 2681 0
+ 20 2019
= 2716 2717
+ 119 0
= 2719 2497
all 2720
spec 26 8 232
spec 2721 203 2722
spec 2718 2122 2723
subst 2684 2690 2686 2715 2724
subst 2684 2686 2674 2688 2725
+ 2679 97
+ 2681 1833
= 2728 2716
refl 2727
law 2730
subst 2729 97 2122 2208 2731
+ 0 1833
= 2676 2733
spec 2699 8 2700
refl 2675
law 2736
subst 2734 2654 2679 2735 2737
subst 2678 2727 2680 2732 2738
subst 2678 2680 2674 2726 2739
subst 2677 2675 2674 2740 2737
+ 2672 16
+ 111 202
+ 2743 2116
= 2744 0
+ 0 2679
+ 96 2746
+ 8 2681
+ 111 2748
= 2749 0
+ 96 2679
+ 0 2751
+ 111 2681
+ 8 2753
= 2754 11
+ 111 28
+ 20 112
= 2756 2757
spec 2218 8 2219
spec 2758 203 2759
refl 2752
law 2761
subst 2755 2751 2673 2760 2762
+ 111 11
+ 8 112
= 2764 2765
spec 2218 0 2219
spec 2766 2679 2767
subst 2750 2752 2674 2763 2768
+ 203 16
+ 96 2770
+ 202 2116
+ 111 2772
= 2773 112
= 2772 0
+ 0 2654
+ 8 2656
= 2777 11
refl 2776
law 2779
subst 2778 2654 2679 2735 2780
spec 2021 8 2710
subst 2775 2776 2746 2781 2782
refl 2771
law 2784
subst 2774 2770 2746 2783 2785
+ 2743 0
+ 111 2019
= 2787 2788
+ 2654 0
= 2790 2215
all 2791
spec 26 96 232
spec 2792 203 2793
spec 2789 16 2794
subst 2745 2771 2747 2786 2795
subst 2745 2747 2674 2769 2796
+ 2672 11
+ 2743 21
= 2799 2787
refl 2798
law 2801
subst 2800 11 16 2461 2802
+ 0 21
= 2652 2804
refl 2649
law 2806
subst 2805 2637 2672 2701 2807
subst 2671 2798 2742 2803 2808
subst 2671 2742 2674 2797 2809
subst 2671 2674 2675 2741 2810
subst 2665 97 20 2670 2811
subst 2653 2654 111 2663 2812
mp 2650 2651 2813
intro 2814
mp 2648 232 2815
intro 2816
gen 2817
mp 100 232 2818
intro 2819
dne 2820
mp 2642 232 2821
intro 2822
gen 2823
mp 115 232 2824
intro 2825
dne 2826
intro 2827
intro 2828
gen 2829
gen 2830
gen 2831
gen 2832
mp 129 2636 2833
intro 2834
= 112 20
imp 2836 83
all 2837
imp 2838 83
= 1916 96
imp 2840 83
all 2841
imp 2842 83
= 2764 20
spec 2841 11 232
+ 203 21
= 2846 0
= 2846 16
= 0 111
+ 203 20
= 0 2850
refl 1833
law 2852
subst 2851 1833 96 232 2853
refl 96
law 2855
subst 2849 96 1833 2854 2856
+ 0 2682
+ 1833 0
+ 2850 8
= 0 2860
= 2860 0
+ 2682 0
+ 20 203
+ 2864 8
= 2865 0
+ 8 2045
spec 35 111 2687
+ 20 2654
= 2869 28
spec 1918 0 1919
refl 2765
law 2872
subst 2870 112 2045 2871 2873
+ 2864 0
+ 20 1916
= 2875 2876
spec 2721 111 2722
spec 2877 0 2878
subst 2866 2765 2867 2874 2879
subst 2866 2867 2858 2868 2880
= 2860 16
spec 1918 8 1919
refl 2859
law 2884
subst 2882 1833 2682 2883 2885
subst 2862 2863 2858 2881 2886
subst 2861 2859 2858 2887 2885
+ 111 16
+ 203 2116
= 2890 0
+ 8 2850
= 2892 11
refl 2733
law 2894
subst 2893 1833 2682 2883 2895
spec 2022 0 2023
spec 2217 8 2897
subst 2891 2733 2858 2896 2898
= 2846 1916
refl 2764
law 2901
subst 2900 11 16 2461 2902
subst 2847 2889 2858 2899 2903
subst 2847 2858 2859 2888 2904
subst 2848 1833 96 2857 2905
subst 2847 97 20 2670 2906
mp 2844 2845 2907
intro 2908
mp 2843 232 2909
intro 2910
gen 2911
mp 100 232 2912
intro 2913
dne 2914
mp 2839 232 2915
intro 2916
gen 2917
mp 100 232 2918
intro 2919
dne 2920
intro 2921
intro 2922
gen 2923
gen 2924
gen 2925
mp 110 2835 2926
intro 2927
= 254 0
spec 90 1 232
subst 1231 8 0 232 896
mp 2929 2930 2931
intro 2932
intro 2933
gen 2934
gen 2935
mp 95 2928 2936
intro 2937
spec 84 0 232
mp 6 2939 2080
intro 2940
gen 2941
mp 87 2938 2942
intro 2943
* 184 8
= 2945 0
* 0 21
* 8 184
= 2948 0
* 0 20
+ 2950 64
* 8 96
* 8 20
+ 2952 2953
= 2954 0
+ 70 64
+ 1876 2953
= 2957 1878
spec 66 0 232
spec 65 8 2959
refl 2956
law 2961
subst 2958 64 59 2960 2962
+ 0 2953
= 2954 2964
spec 65 20 2959
refl 2951
law 2967
subst 2965 2950 70 2966 2968
subst 2955 2956 77 2963 2969
* 8 97
+ 2952 59
= 2971 2972
spec 74 0 232
spec 73 20 2974
spec 2973 8 2975
subst 2949 2951 77 2970 2976
* 184 0
* 0 184
= 2978 2979
spec 66 21 232
spec 2980 0 2981
subst 2946 2947 77 2977 2982
gen 2983
gen 2984
gen 2985
mp 81 2944 2986
intro 2987
* 20 2432
* 20 147
+ 69 2990
= 2989 2991
imp 72 2992
all 2993
* 8 2
* 8 1
+ 59 2996
= 2995 2997
ind 72
* 20 254
= 3000 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3004 3005
* 20 1
= 0 3007
mul0 8
law 3009
refl 2996
law 3011
subst 3008 2996 1 3010 3012
refl 3003
law 3014
subst 3006 1 2996 3013 3015
= 0 3004
add0 59
law 3018
subst 3017 3003 59 3019 3015
subst 3002 3003 2997 3016 3020
= 3000 70
refl 2995
law 3023
subst 3022 2 0 757 3024
subst 3001 59 2997 3021 3025
mp 2998 2999 3026
* 96 2445
= 3028 0
* 20 12
* 96 1489
= 3031 0
+ 68 20
* 96 21
+ 3034 96
= 3035 0
+ 71 20
* 96 20
+ 3038 1876
+ 3039 96
= 3040 0
+ 70 20
+ 69 3042
+ 1876 96
+ 3038 3044
+ 3038 0
= 3045 3046
* 96 9
= 0 3048
mulS 20 0
law 3050
refl 2990
law 3052
subst 3049 2990 3042 3051 3053
refl 3043
law 3055
subst 3047 3042 2990 3054 3056
+ 3039 0
+ 3038 1878
= 3058 3059
* 111 96
+ 3061 8
+ 3062 0
+ 3061 11
= 3063 3064
all 3065
spec 26 69 232
spec 3066 70 3067
spec 3060 20 3068
subst 3041 3043 2991 3057 3069
= 3035 2122
refl 3033
law 3072
subst 3071 68 71 232 3073
subst 3036 3037 2991 3070 3074
mulS 20 11
law 3076
subst 3032 3033 2991 3075 3077
* 96 0
= 3028 3079
addS 8 0
law 3081
refl 2989
law 3083
subst 3080 2432 12 3082 3084
subst 3029 3030 2991 3078 3085
intro 3086
gen 3087
mp 2994 3027 3088
gen 3089
gen 3090
mp 75 2988 3091
intro 3092
* 8 147
* 147 8
= 3094 3095
imp 65 3096
all 3097
* 0 1
= 3099 51
ind 65
= 2996 0
= 0 322
refl 51
law 3104
subst 3103 51 1 915 3105
mul0 0
law 3107
subst 3102 1 51 3106 3108
mp 3100 3101 3109
* 20 9
= 3111 0
+ 59 8
+ 69 20
= 3114 0
+ 64 8
* 9 20
= 0 3117
spec 62 0 232
spec 61 8 3119
refl 3095
law 3121
subst 3118 3095 3116 3120 3122
= 3114 45
refl 3113
law 3125
subst 3124 59 64 232 3126
subst 3115 3116 3095 3123 3127
mulS 8 0
law 3129
subst 3112 3113 3095 3128 3130
intro 3131
gen 3132
mp 3098 3110 3133
gen 3134
mp 67 3093 3135
intro 3136
* 9 147
+ 3094 147
= 3138 3139
imp 61 3140
all 3141
* 147 1
+ 3099 1
= 3143 3144
ind 61
* 9 1
= 3147 0
+ 2996 1
= 0 3149
add0 3099
law 3151
refl 3144
law 3153
subst 3150 3144 3099 3152 3154
= 0 2996
refl 3099
law 3157
subst 3156 3099 1 3108 3158
subst 1064 3099 3144 3155 3159
mul0 147
law 3161
subst 3148 1 3144 3160 3162
mp 3145 3146 3163
* 130 9
= 3165 0
+ 58 9
* 130 8
+ 3168 130
= 3169 0
+ 60 9
+ 69 8
+ 3172 130
= 3173 0
+ 60 8
s 3175
+ 3172 20
s 3177
= 3178 0
+ 3113 0
s 3180
+ 3114 8
s 3182
= 3183 0
+ 3113 147
+ 3114 9
= 3186 2434
= 0 3111
refl 3094
law 3189
subst 3188 3094 3113 3130 3190
refl 3185
law 3192
subst 3187 3113 3094 3191 3193
= 0 3186
addS 3113 0
law 3196
subst 3195 3185 3181 3197 3193
subst 3184 3185 3139 3194 3198
= 3178 147
+ 3172 0
+ 3005 8
= 3201 3202
+ 3038 8
+ 3204 0
+ 3046 8
= 3205 3206
all 3207
spec 32 59 232
spec 3208 0 3209
spec 3203 8 3210
refl 3176
law 3212
subst 3200 3175 3180 3211 3213
subst 3179 3181 3139 3199 3214
addS 60 8
law 3216
subst 3174 3176 3139 3215 3217
= 3169 2438
refl 3167
law 3220
subst 3219 58 60 232 3221
subst 3170 3171 3139 3218 3222
mulS 9 0
law 3224
subst 3166 3167 3139 3223 3225
intro 3226
gen 3227
mp 3142 3164 3228
gen 3229
mp 63 3137 3230
intro 3231
* 54 147
= 3233 147
imp 56 3234
all 3235
* 54 1
= 3237 1
ind 56
mul0 54
law 3240
mp 3238 3239 3241
* 54 9
= 3243 0
+ 55 54
+ 315 54
= 3246 0
+ 55 1
s 3248
+ 315 1
s 3250
= 3251 0
s 55
s 315
= 3254 147
refl 3253
law 3256
subst 3255 55 0 232 3257
= 3251 147
add0 55
law 3260
refl 3249
law 3262
subst 3259 3248 55 3261 3263
subst 3252 3253 147 3258 3264
addS 55 1
law 3266
subst 3247 3249 147 3265 3267
mulS 54 0
law 3269
subst 3244 3245 147 3268 3270
intro 3271
gen 3272
mp 3236 3242 3273
mp 57 3232 3274
intro 3275
* 1 147
= 3277 1
imp 52 3278
all 3279
* 1 1
= 3281 1
ind 52
mul0 1
law 3284
mp 3282 3283 3285
* 1 9
= 3287 0
+ 322 1
= 3289 0
add0 51
law 3291
subst 3290 51 1 232 3292
mulS 1 0
law 3294
subst 3288 677 1 3293 3295
intro 3296
gen 3297
mp 3280 3286 3298
mp 53 3276 3299
intro 3300
= 97 28
= 96 20
imp 3302 3303
= 112 11
imp 3305 1367
all 3306
spec 43 20 232
spec 3307 8 3308
spec 3304 0 3309
= 119 0
= 2543 0
spec 17 8 2095
subst 3312 16 11 3313 232
subst 3311 45 11 3314 2586
mp 39 3310 3315
intro 3316
gen 3317
gen 3318
gen 3319
mp 50 3301 3320
intro 3321
+ 20 147
= 3323 2432
imp 3324 40
imp 41 3325
all 3326
= 254 2
imp 3328 88
ind 41
subst 1231 2 0 757 232
subst 183 254 0 3331 2452
intro 3332
mp 3329 3330 3333
= 2538 12
inj 28 11
law 3336
+ 96 9
= 3338 0
subst 3339 2432 12 3082 232
= 0 3338
addS 20 0
law 3342
refl 3323
law 3344
subst 3341 3323 2538 3343 3345
subst 2541 3323 12 3340 3346
mp 3335 3337 3347
mp 39 232 3348
intro 3349
intro 3350
gen 3351
mp 3327 3334 3352
gen 3353
gen 3354
mp 44 3322 3355
intro 3356
+ 96 21
= 3358 0
+ 184 8
= 3360 0
+ 2116 0
+ 2117 0
+ 20 97
= 3363 3364
spec 2721 20 2722
spec 3365 0 3366
= 3360 16
spec 2554 8 2555
refl 22
law 3370
subst 3368 21 2116 3369 3371
subst 3361 3362 34 3367 3372
= 0 3360
+ 96 28
= 1832 3375
= 2859 2764
all 3377
spec 26 20 232
spec 3378 8 3379
spec 3376 0 3380
subst 3374 22 23 3381 3371
subst 3359 22 34 3373 3382
gen 3383
gen 3384
gen 3385
mp 38 3357 3386
intro 3387
+ 20 16
+ 119 20
= 0 3390
spec 3378 0 3379
spec 2720 8 3392
refl 29
law 3394
subst 3391 29 3389 3393 3395
= 3358 97
refl 23
law 3398
subst 3397 11 16 2461 3399
subst 3359 3389 29 3396 3400
subst 3361 23 29 3401 3381
gen 3402
gen 3403
gen 3404
mp 33 3388 3405
intro 3406
+ 21 147
+ 20 2432
= 3408 3409
imp 24 3410
all 3411
+ 11 1
+ 8 2
= 3413 3414
ind 24
+ 21 1
= 3417 0
= 21 28
= 0 254
refl 2
law 3421
subst 3420 2 0 757 3422
refl 11
law 3424
subst 3419 0 2 3423 3425
add0 11
law 3427
subst 3418 11 3414 3426 3428
mp 3415 3416 3429
+ 184 9
= 3431 0
s 22
s 3360
= 3434 0
s 23
s 3358
= 3437 0
+ 20 12
+ 96 1489
= 3440 97
= 0 2445
subst 3442 2432 12 3082 2507
refl 3439
law 3444
subst 3441 12 2432 3443 3445
= 0 3440
addS 20 11
law 3448
subst 3447 3439 3436 3449 3445
subst 3438 3439 3409 3446 3450
= 3434 147
refl 3433
law 3453
subst 3452 22 23 232 3454
subst 3435 3436 3409 3451 3455
addS 21 0
law 3457
subst 3432 3433 3409 3456 3458
intro 3459
gen 3460
mp 3412 3430 3461
gen 3462
gen 3463
mp 27 3407 3464
intro 3465
+ 147 8
= 2432 3467
imp 17 3468
all 3469
= 2 5
ind 17
= 0 889
refl 5
law 3474
subst 3473 5 0 2080 3475
subst 2929 0 5 3476 757
mp 3471 3472 3477
s 16
+ 9 20
= 0 3480
spec 14 0 232
spec 13 8 3482
refl 3467
law 3484
subst 3481 3467 3479 3483 3485
= 1489 147
refl 12
law 3488
subst 3487 11 16 232 3489
subst 1723 3479 3467 3486 3490
subst 2446 12 3467 3491 3082
intro 3492
gen 3493
mp 3470 3478 3494
gen 3495
mp 19 3466 3496
intro 3497
+ 9 147
s 2432
= 3499 3500
imp 13 3501
all 3502
+ 147 1
= 3504 2100
ind 13
+ 9 1
= 3507 0
subst 2399 0 2 3423 2421
add0 147
law 3510
subst 3508 147 2100 3509 3511
mp 3505 3506 3512
+ 130 9
= 3514 0
s 10
s 2447
= 3517 0
s 12
s 1489
= 3520 147
refl 3519
law 3522
subst 3521 12 2432 3443 3523
= 3517 147
refl 3516
law 3526
subst 3525 10 12 232 3527
subst 3518 3519 3500 3524 3528
addS 9 0
law 3530
subst 3515 3516 3500 3529 3531
intro 3532
gen 3533
mp 3503 3513 3534
gen 3535
mp 15 3498 3536
intro 3537
+ 1 147
= 3539 147
imp 6 3540
all 3541
ind 6
mp 499 3543 763
+ 1 9
= 3545 0
s 5
s 889
= 3548 147
refl 3547
law 3550
subst 3549 5 0 232 3551
addS 1 0
law 3553
subst 3546 3547 147 3552 3554
intro 3555
gen 3556
mp 3542 3544 3557
mp 7 3538 3558
intro 3559
gen 757
mp 4 3560 3561"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → ((((Nat.succ (n1 + 0)) = (Nat.succ (n0 + 0))) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (n1 + 0))) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (n1 + 0))) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ 0)))) → ((((Nat.succ (n1 + 0)) = (Nat.succ (n0 + 0))) → False) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (n1 + 0)))) → (∃ n3 : Nat, ((n2 + n3) = n1))) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (n1 + 0)))))))))))) :=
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
