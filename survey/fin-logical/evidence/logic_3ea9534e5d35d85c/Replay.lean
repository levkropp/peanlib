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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
v n3
+ 17 0
s 18
+ 19 2
+ 17 10
= 20 21
imp 22 6
all 23
imp 24 6
= 3 10
imp 26 6
all 27
imp 28 6
imp 25 29
imp 29 25
imp 31 6
imp 30 32
imp 33 6
imp 16 34
imp 9 35
all 36
all 37
all 38
all 39"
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
s 180
+ 220 0
= 221 119
imp 222 83
all 223
imp 224 83
imp 166 225
imp 225 166
hyp
imp 158 83
spec 176 0 228
spec 175 8 230
+ 119 20
s 232
+ 233 0
= 234 232
imp 235 83
all 236
imp 237 83
spec 143 29 228
+ 220 8
+ 240 0
= 241 232
imp 242 83
all 243
imp 244 83
= 234 240
imp 246 83
all 247
imp 248 83
+ 117 96
s 250
+ 251 0
s 202
+ 253 20
= 252 254
imp 255 83
all 256
imp 257 83
+ 254 0
= 259 8
imp 260 83
all 261
imp 262 83
= 252 8
imp 264 83
all 265
imp 266 83
imp 263 267
imp 258 268
+ 199 96
+ 270 111
s 271
+ 272 0
= 273 20
imp 274 83
all 275
imp 276 83
= 273 8
imp 278 83
all 279
imp 280 83
imp 92 281
imp 277 282
all 283
s 21
+ 285 0
s 29
spec 109 287 228
spec 284 286 288
spec 269 29 289
+ 287 1
= 291 286
spec 247 1 228
+ 233 1
= 294 0
* 54 8
* 54 20
* 1 96
+ 298 54
+ 297 299
+ 296 300
+ 55 301
= 0 240
= 240 0
+ 51 301
* 1 8
+ 298 1
+ 191 307
+ 306 308
+ 55 309
+ 305 310
+ 301 309
= 312 301
+ 1 54
= 314 54
* 54 96
* 1 111
+ 317 54
+ 316 318
+ 297 319
+ 317 1
+ 298 321
+ 191 322
+ 320 323
= 324 320
+ 51 320
+ 55 323
+ 326 327
+ 55 320
= 328 329
imp 325 330
imp 315 331
* 54 111
* 1 199
+ 334 54
+ 333 335
+ 316 336
+ 334 1
+ 317 338
+ 298 339
+ 337 340
= 341 8
+ 51 337
+ 55 340
+ 343 344
+ 55 8
= 345 346
imp 342 347
imp 315 348
all 349
= 314 20
* 54 199
* 1 198
+ 353 54
+ 352 354
+ 333 355
+ 353 1
+ 334 357
+ 317 358
+ 356 359
= 360 8
+ 51 356
+ 55 359
+ 362 363
= 364 209
imp 361 365
imp 351 366
all 367
all 368
* 54 198
v n7
* 1 371
+ 372 54
+ 370 373
+ 352 374
+ 375 96
= 376 8
+ 51 375
+ 55 96
+ 378 379
= 380 209
imp 377 381
imp 351 382
all 383
all 384
all 385
+ 51 111
+ 387 379
= 388 209
imp 203 389
imp 351 390
all 391
all 392
all 393
all 394
+ 1 199
= 396 20
+ 387 207
= 398 209
imp 203 399
imp 397 400
all 401
all 402
all 403
all 404
all 405
spec 218 1 228
spec 406 54 407
spec 395 301 408
spec 386 309 409
spec 369 54 410
spec 350 301 411
spec 332 0 412
spec 6 54 228
mp 315 413 414
+ 300 308
= 416 300
+ 54 1
= 418 54
+ 319 322
= 420 319
+ 55 319
+ 51 322
+ 422 423
= 424 422
imp 421 425
imp 419 426
+ 336 339
= 428 8
+ 55 336
+ 51 339
+ 430 431
= 432 346
imp 429 433
imp 419 434
all 435
= 418 20
+ 355 358
= 438 8
+ 55 355
+ 51 358
+ 440 441
= 442 209
imp 439 443
imp 437 444
all 445
all 446
+ 374 96
= 448 8
+ 55 374
+ 51 96
+ 450 451
= 452 209
imp 449 453
imp 437 454
all 455
all 456
all 457
+ 55 111
+ 459 451
= 460 209
imp 203 461
imp 437 462
all 463
all 464
all 465
all 466
+ 54 199
= 468 20
+ 459 207
= 470 209
imp 203 471
imp 469 472
all 473
all 474
all 475
all 476
all 477
spec 218 54 228
spec 478 1 479
spec 467 300 480
spec 458 308 481
spec 447 54 482
spec 436 300 483
spec 427 8 484
spec 3 54 228
mp 419 485 486
+ 299 307
= 488 299
+ 318 321
= 490 318
+ 55 318
+ 51 321
+ 492 493
= 494 492
imp 491 495
imp 419 496
+ 335 338
= 498 8
+ 55 335
+ 51 338
+ 500 501
= 502 346
imp 499 503
imp 419 504
all 505
+ 354 357
= 507 8
+ 55 354
+ 51 357
+ 509 510
= 511 209
imp 508 512
imp 437 513
all 514
all 515
+ 373 96
= 517 8
+ 55 373
+ 519 451
= 520 209
imp 518 521
imp 437 522
all 523
all 524
all 525
spec 467 299 480
spec 526 307 527
spec 516 54 528
spec 506 299 529
spec 497 20 530
mp 419 531 486
+ 1 1
= 533 1
+ 51 54
+ 51 1
+ 535 536
= 537 535
imp 419 538
imp 534 539
= 418 8
+ 51 8
= 537 542
imp 541 543
imp 534 544
all 545
= 533 20
= 537 209
imp 541 548
imp 547 549
all 550
all 551
+ 54 96
= 553 8
+ 535 451
= 555 209
imp 554 556
imp 547 557
all 558
all 559
all 560
+ 387 451
= 562 209
imp 203 563
imp 547 564
all 565
all 566
all 567
all 568
spec 406 1 407
spec 569 54 570
spec 561 1 571
spec 552 1 572
spec 546 54 573
spec 540 96 574
spec 3 1 228
mp 534 575 576
mp 419 577 486
mp 489 532 578
mp 417 487 579
mp 313 415 580
= 0 310
= 285 305
+ 306 320
= 220 584
+ 584 0
= 240 586
imp 88 587
imp 585 588
= 253 8
= 254 11
imp 179 591
imp 590 592
all 593
+ 199 111
s 595
= 596 8
+ 596 20
= 598 11
imp 179 599
imp 597 600
all 601
all 602
spec 186 285 228
spec 603 0 604
spec 594 305 605
spec 589 310 606
= 220 0
+ 54 21
+ 54 180
= 610 0
+ 191 299
+ 306 612
+ 51 613
+ 297 307
+ 296 615
+ 51 616
+ 614 617
+ 613 616
= 619 301
+ 298 318
+ 191 621
+ 316 321
+ 297 623
+ 622 624
= 625 320
+ 51 622
+ 51 624
+ 627 628
= 629 326
imp 626 630
imp 534 631
+ 317 335
+ 298 633
+ 333 338
+ 316 635
+ 634 636
= 637 8
+ 51 634
+ 51 636
+ 639 640
= 641 542
imp 638 642
imp 534 643
all 644
+ 334 354
+ 317 646
+ 352 357
+ 333 648
+ 647 649
= 650 8
+ 51 647
+ 51 649
+ 652 653
= 654 209
imp 651 655
imp 547 656
all 657
all 658
+ 353 373
+ 334 660
+ 661 96
= 662 8
+ 51 661
+ 664 451
= 665 209
imp 663 666
imp 547 667
all 668
all 669
all 670
spec 569 613 570
spec 671 616 672
spec 659 1 673
spec 645 301 674
spec 632 0 675
mp 534 676 576
+ 612 615
= 678 300
+ 621 623
= 680 319
+ 51 621
+ 55 623
+ 682 683
= 684 422
imp 681 685
imp 315 686
+ 633 635
= 688 8
+ 51 633
+ 55 635
+ 690 691
= 692 346
imp 689 693
imp 315 694
all 695
+ 646 648
= 697 8
+ 51 646
+ 55 648
+ 699 700
= 701 209
imp 698 702
imp 351 703
all 704
all 705
+ 660 96
= 707 8
+ 51 660
+ 709 379
= 710 209
imp 708 711
imp 351 712
all 713
all 714
all 715
spec 395 612 408
spec 716 615 717
spec 706 54 718
spec 696 300 719
spec 687 8 720
mp 315 721 414
+ 51 318
+ 55 321
+ 723 724
= 725 492
imp 491 726
imp 315 727
+ 51 335
+ 55 338
+ 729 730
= 731 346
imp 499 732
imp 315 733
all 734
+ 51 354
+ 55 357
+ 736 737
= 738 209
imp 508 739
imp 351 740
all 741
all 742
+ 51 373
+ 744 379
= 745 209
imp 518 746
imp 351 747
all 748
all 749
all 750
spec 395 299 408
spec 751 307 752
spec 743 54 753
spec 735 299 754
spec 728 20 755
mp 315 756 414
mp 489 757 578
mp 679 722 758
mp 620 677 759
= 21 617
= 54 614
+ 306 622
= 54 763
= 180 0
+ 763 0
= 610 766
imp 765 767
imp 764 768
= 54 8
= 202 0
+ 54 202
= 772 11
imp 771 773
imp 770 774
all 775
+ 54 20
= 777 11
imp 179 778
imp 770 779
all 780
all 781
spec 186 54 228
spec 782 21 783
spec 776 614 784
spec 769 617 785
= 54 613
= 54 0
+ 306 0
= 54 789
imp 788 790
spec 196 0 228
spec 195 54 792
spec 791 613 793
= 54 612
= 54 192
imp 788 796
+ 298 0
= 8 798
imp 88 799
all 800
spec 196 8 228
spec 801 54 802
spec 797 612 803
= 54 299
= 54 798
imp 788 806
+ 317 0
= 8 808
imp 88 809
all 810
spec 196 20 228
spec 811 54 812
spec 807 299 813
= 54 54
= 54 808
imp 788 816
+ 334 0
= 8 818
imp 88 819
all 820
spec 196 96 228
spec 821 54 822
spec 817 54 823
refl 54
law 825
mp 815 824 826
mp 805 814 827
mp 795 804 828
mp 787 794 829
mp 762 786 830
+ 306 615
+ 51 832
+ 296 308
+ 51 834
+ 833 835
+ 832 834
= 837 616
+ 191 623
+ 297 322
+ 839 840
= 841 624
+ 51 839
+ 51 840
+ 843 844
= 845 628
imp 842 846
imp 534 847
+ 298 635
+ 316 339
+ 849 850
= 851 8
+ 51 849
+ 51 850
+ 853 854
= 855 542
imp 852 856
imp 534 857
all 858
+ 317 648
+ 333 358
+ 860 861
= 862 8
+ 51 860
+ 51 861
+ 864 865
= 866 209
imp 863 867
imp 547 868
all 869
all 870
+ 372 1
+ 370 872
+ 334 873
+ 874 96
= 875 8
+ 51 874
+ 877 451
= 878 209
imp 876 879
imp 547 880
all 881
all 882
all 883
spec 569 832 570
spec 884 834 885
spec 871 1 886
spec 859 616 887
spec 848 0 888
mp 534 889 576
+ 615 308
= 891 615
+ 623 322
= 893 623
+ 51 623
+ 55 322
+ 895 896
= 897 683
imp 894 898
imp 315 899
+ 635 339
= 901 8
+ 51 635
+ 55 339
+ 903 904
= 905 346
imp 902 906
imp 315 907
all 908
+ 648 358
= 910 8
+ 51 648
+ 55 358
+ 912 913
= 914 209
imp 911 915
imp 351 916
all 917
all 918
+ 873 96
= 920 8
+ 51 873
+ 922 379
= 923 209
imp 921 924
imp 351 925
all 926
all 927
all 928
spec 395 615 408
spec 929 308 930
spec 919 54 931
spec 909 615 932
spec 900 8 933
mp 315 934 414
+ 307 307
= 936 307
+ 321 321
= 938 321
+ 724 493
= 940 724
imp 939 941
imp 419 942
+ 338 338
= 944 8
+ 730 501
= 946 346
imp 945 947
imp 419 948
all 949
+ 357 357
= 951 8
+ 737 510
= 953 209
imp 952 954
imp 437 955
all 956
all 957
+ 872 96
= 959 8
+ 55 872
+ 961 451
= 962 209
imp 960 963
imp 437 964
all 965
all 966
all 967
spec 467 307 480
spec 968 307 969
spec 958 54 970
spec 950 307 971
spec 943 20 972
mp 419 973 486
+ 536 536
= 975 536
imp 534 976
imp 534 977
= 533 8
= 975 542
imp 979 980
imp 534 981
all 982
= 975 209
imp 979 984
imp 547 985
all 986
all 987
+ 1 96
= 989 8
+ 536 451
= 991 209
imp 990 992
imp 547 993
all 994
all 995
all 996
spec 569 1 570
spec 997 1 998
spec 988 1 999
spec 983 1 1000
spec 978 96 1001
mp 534 1002 576
mp 534 1003 576
mp 937 974 1004
mp 892 935 1005
mp 838 890 1006
= 8 835
= 20 833
+ 306 839
= 96 1010
+ 1010 0
= 180 1012
imp 179 1013
imp 1011 1014
= 111 8
= 96 0
= 202 11
imp 1017 1018
imp 1016 1019
all 1020
= 199 8
+ 199 20
= 1023 11
imp 179 1024
imp 1022 1025
all 1026
all 1027
spec 186 20 228
spec 1028 8 1029
spec 1021 833 1030
spec 1015 835 1031
= 0 1010
= 1010 0
+ 1 20
spec 6 20 228
+ 1 832
+ 1 839
= 1038 5
= 839 0
+ 1 615
+ 1 623
= 1042 5
= 623 0
+ 20 1
add0 20
law 1046
+ 20 307
+ 96 321
= 1049 97
= 321 0
add0 1
law 1052
= 321 2
spec 52 96 228
refl 307
law 1056
subst 1054 298 1 1055 1057
subst 1051 533 1 1053 1058
refl 1048
law 1060
subst 1050 307 1 1059 1061
+ 0 321
= 623 1063
spec 56 20 228
refl 615
law 1066
subst 1064 297 20 1065 1067
subst 1044 1048 1045 1062 1068
subst 1044 1045 20 1047 1069
refl 1041
law 1071
subst 1043 615 20 1070 1072
+ 0 623
= 839 1074
spec 52 8 228
refl 832
law 1077
subst 1075 306 1 1076 1078
subst 1040 1041 1035 1073 1079
subst 1040 1035 20 1036 1080
refl 1037
law 1082
subst 1039 832 20 1081 1083
+ 0 839
= 1010 1085
spec 52 0 228
refl 833
law 1088
subst 1086 51 1 1087 1089
subst 1034 1037 1035 1084 1090
subst 1034 1035 20 1036 1091
subst 1033 833 20 1092 1089
mp 1009 1032 1093
+ 306 840
= 0 1095
= 1095 0
+ 1 8
spec 6 8 228
+ 1 834
+ 1 840
= 1101 5
= 840 0
+ 8 1
add0 8
law 1105
+ 8 308
+ 20 322
= 1108 28
= 322 0
+ 1 307
+ 1 321
= 1112 5
refl 1111
law 1114
subst 1113 307 1 1059 1115
= 322 1063
spec 52 20 228
refl 308
law 1119
subst 1117 191 1 1118 1120
subst 1110 1111 533 1116 1121
subst 1110 533 1 1053 1122
refl 1107
law 1124
subst 1109 308 1 1123 1125
+ 0 322
= 840 1127
spec 56 8 228
refl 834
law 1130
subst 1128 296 8 1129 1131
subst 1103 1107 1104 1126 1132
subst 1103 1104 8 1106 1133
refl 1100
law 1135
subst 1102 834 8 1134 1136
+ 0 840
= 1095 1138
refl 835
law 1140
subst 1139 51 1 1087 1141
subst 1097 1100 1098 1137 1142
subst 1097 1098 8 1099 1143
subst 1096 835 8 1144 1141
mp 1008 1094 1145
subst 765 836 617 1007 1146
mp 761 831 1147
subst 611 618 305 760 1148
spec 189 21 228
subst 608 609 305 1149 1150
mp 583 607 1151
+ 296 323
= 0 1153
= 1153 0
add0 0
law 1156
+ 0 309
+ 8 323
= 1159 11
= 323 0
+ 1 308
+ 1 322
= 1163 5
refl 1162
law 1165
subst 1164 308 1 1123 1166
= 323 1127
refl 309
law 1169
subst 1168 306 1 1076 1170
subst 1161 1162 533 1167 1171
subst 1161 533 1 1053 1172
refl 1158
law 1174
subst 1160 309 1 1173 1175
+ 0 323
= 1153 1177
spec 56 0 228
refl 310
law 1180
subst 1178 55 0 1179 1181
subst 1155 1158 2 1176 1182
subst 1155 2 0 1157 1183
subst 1154 310 0 1184 1181
mp 582 1152 1185
subst 304 311 302 581 1186
refl 286
law 1188
subst 303 286 302 1187 1189
+ 51 309
+ 302 1191
+ 51 323
+ 329 1193
= 1194 329
imp 325 1195
imp 419 1196
+ 55 337
+ 51 340
+ 1198 1199
= 1200 346
imp 342 1201
imp 419 1202
all 1203
+ 55 356
+ 51 359
+ 1205 1206
= 1207 209
imp 361 1208
imp 437 1209
all 1210
all 1211
+ 55 375
+ 1213 451
= 1214 209
imp 377 1215
imp 437 1216
all 1217
all 1218
all 1219
spec 467 301 480
spec 1220 309 1221
spec 1212 54 1222
spec 1204 301 1223
spec 1197 0 1224
mp 419 1225 486
mp 313 1226 580
= 1 1191
= 287 302
+ 296 320
= 233 1230
= 1 0
+ 1230 0
= 294 1233
imp 1232 1234
imp 1231 1235
= 251 8
+ 251 1
= 1238 11
imp 1232 1239
imp 1237 1240
all 1241
= 272 8
+ 272 20
= 1244 11
imp 179 1245
imp 1243 1246
all 1247
all 1248
spec 186 287 228
spec 1249 1 1250
spec 1242 302 1251
spec 1236 1191 1252
= 233 0
+ 54 29
+ 54 232
= 1256 0
+ 55 616
+ 614 1258
+ 55 624
+ 627 1260
= 1261 329
imp 626 1262
imp 315 1263
+ 55 636
+ 639 1265
= 1266 346
imp 638 1267
imp 315 1268
all 1269
+ 55 649
+ 652 1271
= 1272 209
imp 651 1273
imp 351 1274
all 1275
all 1276
+ 664 379
= 1278 209
imp 663 1279
imp 351 1280
all 1281
all 1282
all 1283
spec 395 613 408
spec 1284 616 1285
spec 1277 54 1286
spec 1270 301 1287
spec 1264 0 1288
mp 315 1289 414
mp 620 1290 759
= 29 1258
= 232 0
= 1256 766
imp 1293 1294
imp 764 1295
= 250 0
+ 54 250
= 1298 11
imp 1297 1299
imp 770 1300
all 1301
spec 782 29 783
spec 1302 614 1303
spec 1296 1258 1304
mp 762 1305 830
+ 55 832
+ 1307 835
+ 55 839
+ 1309 844
= 1310 1260
imp 842 1311
imp 419 1312
+ 55 849
+ 1314 854
= 1315 346
imp 852 1316
imp 419 1317
all 1318
+ 55 860
+ 1320 865
= 1321 209
imp 863 1322
imp 437 1323
all 1324
all 1325
+ 55 874
+ 1327 451
= 1328 209
imp 876 1329
imp 437 1330
all 1331
all 1332
all 1333
spec 467 832 480
spec 1334 834 1335
spec 1326 54 1336
spec 1319 616 1337
spec 1313 0 1338
mp 419 1339 486
mp 838 1340 1006
= 28 1307
+ 296 839
= 119 1343
+ 1343 0
= 232 1345
imp 179 1346
imp 1344 1347
= 117 8
= 250 11
imp 1017 1350
imp 1349 1351
all 1352
= 270 8
+ 270 20
= 1355 11
imp 179 1356
imp 1354 1357
all 1358
all 1359
spec 186 28 228
spec 1360 8 1361
spec 1353 1307 1362
spec 1348 835 1363
= 119 0
+ 833 310
+ 832 309
= 1367 832
+ 839 323
= 1369 839
+ 843 327
= 1371 1309
imp 1370 1372
imp 315 1373
+ 849 340
= 1375 8
+ 853 344
= 1377 346
imp 1376 1378
imp 315 1379
all 1380
+ 860 359
= 1382 8
+ 864 363
= 1384 209
imp 1383 1385
imp 351 1386
all 1387
all 1388
+ 877 379
= 1390 209
imp 876 1391
imp 351 1392
all 1393
all 1394
all 1395
spec 395 832 408
spec 1396 309 1397
spec 1389 54 1398
spec 1381 832 1399
spec 1374 0 1400
mp 315 1401 414
+ 895 423
= 1403 895
imp 894 1404
imp 534 1405
+ 903 431
= 1407 542
imp 902 1408
imp 534 1409
all 1410
+ 912 441
= 1412 209
imp 911 1413
imp 547 1414
all 1415
all 1416
+ 922 451
= 1418 209
imp 921 1419
imp 547 1420
all 1421
all 1422
all 1423
spec 569 615 570
spec 1424 308 1425
spec 1417 1 1426
spec 1411 615 1427
spec 1406 8 1428
mp 534 1429 576
mp 892 1430 1005
mp 1368 1402 1431
= 119 1012
imp 88 1433
imp 1011 1434
= 117 11
imp 179 1436
imp 1016 1437
all 1438
spec 1028 0 1029
spec 1439 833 1440
spec 1435 310 1441
mp 1009 1442 1093
mp 582 1443 1185
subst 1365 1366 1307 1432 1444
mp 1342 1364 1445
mp 1008 1446 1145
subst 1293 1308 1258 1341 1447
mp 1292 1306 1448
subst 1257 1259 302 1291 1449
spec 189 29 228
subst 1254 1255 302 1450 1451
mp 1229 1253 1452
= 1 309
= 1 789
imp 1232 1455
spec 195 1 792
spec 1456 309 1457
= 1 308
= 1 192
imp 1232 1460
spec 801 1 802
spec 1461 308 1462
= 1 307
= 1 798
imp 1232 1465
spec 811 1 812
spec 1466 307 1467
= 1 1
= 1 808
imp 1232 1470
spec 821 1 822
spec 1471 1 1472
refl 1
law 1474
mp 1469 1473 1475
mp 1464 1468 1476
mp 1459 1463 1477
mp 1454 1458 1478
mp 1228 1453 1479
subst 295 1192 302 1227 1480
subst 295 302 286 1190 1481
mp 292 293 1482
intro 1483
mp 249 290 1484
+ 253 0
= 1486 117
imp 1487 83
all 1488
imp 1489 83
+ 117 8
= 259 1491
imp 1492 83
all 1493
imp 1494 83
imp 92 1495
imp 1490 1496
+ 596 0
= 1498 270
imp 1499 83
all 1500
imp 1501 83
+ 598 0
+ 270 8
= 1503 1504
imp 1505 83
all 1506
imp 1507 83
imp 92 1508
imp 1502 1509
all 1510
s 200
+ 1512 0
= 1513 96
imp 1514 83
all 1515
imp 1516 83
+ 1512 20
+ 1518 0
= 1519 119
imp 1520 83
all 1521
imp 1522 83
imp 92 1523
imp 1517 1524
all 1525
all 1526
spec 128 285 228
spec 1527 28 1528
spec 1511 0 1529
spec 1497 8 1530
mp 225 1531 228
mp 158 1532 228
mp 245 1485 1533
mp 238 239 1534
intro 1535
mp 229 231 1536
intro 1537
mp 227 228 1538
+ 119 0
= 1540 180
imp 1541 83
all 1542
imp 1543 83
imp 1544 83
= 118 8
imp 1546 83
all 1547
imp 1548 83
imp 1549 83
= 10 117
imp 1551 83
all 1552
imp 1553 83
imp 1550 1554
spec 176 28 228
spec 1555 21 1556
+ 8 180
s 1558
+ 1559 0
= 1560 1558
imp 1561 83
all 1562
imp 1563 83
+ 0 21
spec 143 1565 228
+ 130 119
+ 1567 0
= 1568 1558
imp 1569 83
all 1570
imp 1571 83
= 1560 1567
imp 1573 83
all 1574
imp 1575 83
+ 20 202
s 1577
+ 1578 0
s 96
+ 1580 117
= 1579 1581
imp 1582 83
all 1583
imp 1584 83
+ 1581 0
= 1586 8
imp 1587 83
all 1588
imp 1589 83
= 1579 8
imp 1591 83
all 1592
imp 1593 83
imp 1590 1594
imp 1585 1595
+ 96 595
s 1597
+ 1598 0
= 1599 20
imp 1600 83
all 1601
imp 1602 83
= 1599 8
imp 1604 83
all 1605
imp 1606 83
imp 92 1607
imp 1603 1608
all 1609
+ 9 28
s 1565
spec 109 1612 228
spec 1610 1611 1613
spec 1596 1565 1614
+ 1612 1
= 1616 1611
spec 1574 1 228
+ 1559 1
= 1619 0
= 0 1567
= 1567 0
+ 296 612
+ 51 1623
+ 1624 1307
+ 1623 832
= 1626 301
+ 297 621
+ 1628 839
= 1629 320
+ 51 1628
+ 1631 1309
= 1632 329
imp 1630 1633
imp 315 1634
+ 316 633
+ 1636 849
= 1637 8
+ 51 1636
+ 1639 1314
= 1640 346
imp 1638 1641
imp 315 1642
all 1643
+ 333 646
+ 1645 860
= 1646 8
+ 51 1645
+ 1648 1320
= 1649 209
imp 1647 1650
imp 351 1651
all 1652
all 1653
+ 352 660
+ 1655 96
= 1656 8
+ 51 1655
+ 1658 379
= 1659 209
imp 1657 1660
imp 351 1661
all 1662
all 1663
all 1664
spec 395 1623 408
spec 1665 832 1666
spec 1654 54 1667
spec 1644 301 1668
spec 1635 0 1669
mp 315 1670 414
+ 55 621
+ 1672 895
= 1673 422
imp 681 1674
imp 419 1675
+ 55 633
+ 1677 903
= 1678 346
imp 689 1679
imp 419 1680
all 1681
+ 55 646
+ 1683 912
= 1684 209
imp 698 1685
imp 437 1686
all 1687
all 1688
+ 55 660
+ 1690 451
= 1691 209
imp 708 1692
imp 437 1693
all 1694
all 1695
all 1696
spec 467 612 480
spec 1697 615 1698
spec 1689 54 1699
spec 1682 300 1700
spec 1676 8 1701
mp 419 1702 486
mp 679 1703 758
mp 1627 1671 1704
= 9 1624
+ 306 1628
= 130 1707
+ 1707 0
= 1567 1709
imp 1365 1710
imp 1708 1711
= 1580 8
= 117 0
= 1581 11
imp 1714 1715
imp 1713 1716
all 1717
s 111
= 1719 8
+ 1719 20
= 1721 11
imp 179 1722
imp 1720 1723
all 1724
all 1725
spec 186 9 228
spec 1726 28 1727
spec 1718 1624 1728
spec 1712 1307 1729
= 130 0
+ 54 8
= 777 0
+ 614 835
+ 613 834
= 1735 1623
+ 622 840
= 1737 1628
+ 627 844
= 1739 1631
imp 1738 1740
imp 534 1741
+ 634 850
= 1743 8
+ 639 854
= 1745 542
imp 1744 1746
imp 534 1747
all 1748
+ 647 861
= 1750 8
+ 652 865
= 1752 209
imp 1751 1753
imp 547 1754
all 1755
all 1756
spec 671 834 672
spec 1757 1 1758
spec 1749 1623 1759
spec 1742 0 1760
mp 534 1761 576
+ 612 308
= 1763 612
+ 621 322
= 1765 621
+ 682 896
= 1767 1672
imp 1766 1768
imp 315 1769
+ 633 339
= 1771 8
+ 690 904
= 1773 346
imp 1772 1774
imp 315 1775
all 1776
+ 646 358
= 1778 8
+ 699 913
= 1780 209
imp 1779 1781
imp 351 1782
all 1783
all 1784
spec 716 308 717
spec 1785 54 1786
spec 1777 612 1787
spec 1770 8 1788
mp 315 1789 414
+ 723 493
= 1791 723
imp 491 1792
imp 534 1793
+ 729 501
= 1795 542
imp 499 1796
imp 534 1797
all 1798
+ 736 510
= 1800 209
imp 508 1801
imp 547 1802
all 1803
all 1804
+ 744 451
= 1806 209
imp 518 1807
imp 547 1808
all 1809
all 1810
all 1811
spec 569 299 570
spec 1812 307 1813
spec 1805 1 1814
spec 1799 299 1815
spec 1794 20 1816
mp 534 1817 576
mp 489 1818 578
mp 1764 1790 1819
mp 1736 1762 1820
= 777 766
imp 179 1822
imp 764 1823
= 553 11
imp 1017 1825
imp 770 1826
all 1827
spec 782 8 783
spec 1828 614 1829
spec 1824 835 1830
mp 762 1831 830
mp 1008 1832 1145
subst 1733 1734 1624 1821 1833
spec 189 8 228
subst 1731 1732 1624 1834 1835
mp 1706 1730 1836
mp 1342 1837 1445
subst 1622 1625 302 1705 1838
refl 1611
law 1840
subst 1621 1611 302 1839 1841
= 1612 302
= 1559 1230
= 1619 1233
imp 1232 1845
imp 1844 1846
= 1578 8
+ 1578 1
= 1849 11
imp 1232 1850
imp 1848 1851
all 1852
= 1598 8
+ 1598 20
= 1855 11
imp 179 1856
imp 1854 1857
all 1858
all 1859
spec 186 1612 228
spec 1860 1 1861
spec 1853 302 1862
spec 1847 1191 1863
= 1559 0
+ 54 1565
+ 54 1558
= 1867 0
= 1565 1258
= 1558 0
= 1867 766
imp 1870 1871
imp 764 1872
= 1577 0
+ 54 1577
= 1875 11
imp 1874 1876
imp 770 1877
all 1878
spec 782 1565 783
spec 1879 614 1880
spec 1873 1258 1881
mp 762 1882 830
+ 310 617
+ 309 616
= 1885 616
+ 323 624
= 1887 624
+ 327 628
= 1889 1260
imp 1888 1890
imp 419 1891
+ 340 636
= 1893 8
+ 344 640
= 1895 346
imp 1894 1896
imp 419 1897
all 1898
+ 359 649
= 1900 8
+ 363 653
= 1902 209
imp 1901 1903
imp 437 1904
all 1905
all 1906
+ 353 872
+ 334 1908
+ 1909 96
= 1910 8
+ 55 1909
+ 1912 451
= 1913 209
imp 1911 1914
imp 437 1915
all 1916
all 1917
all 1918
spec 467 309 480
spec 1919 616 1920
spec 1907 54 1921
spec 1899 616 1922
spec 1892 0 1923
mp 419 1924 486
+ 308 615
= 1926 615
+ 322 623
= 1928 623
+ 423 683
= 1930 683
imp 1929 1931
imp 315 1932
+ 339 635
= 1934 8
+ 431 691
= 1936 346
imp 1935 1937
imp 315 1938
all 1939
+ 358 648
= 1941 8
+ 441 700
= 1943 209
imp 1942 1944
imp 351 1945
all 1946
all 1947
+ 1908 96
= 1949 8
+ 51 1908
+ 1951 379
= 1952 209
imp 1950 1953
imp 351 1954
all 1955
all 1956
all 1957
spec 395 308 408
spec 1958 615 1959
spec 1948 54 1960
spec 1940 615 1961
spec 1933 8 1962
mp 315 1963 414
+ 493 724
= 1965 724
imp 939 1966
imp 315 1967
+ 501 730
= 1969 346
imp 945 1970
imp 315 1971
all 1972
+ 510 737
= 1974 209
imp 952 1975
imp 351 1976
all 1977
all 1978
+ 51 872
+ 1980 379
= 1981 209
imp 960 1982
imp 351 1983
all 1984
all 1985
all 1986
spec 395 307 408
spec 1987 307 1988
spec 1979 54 1989
spec 1973 307 1990
spec 1968 20 1991
mp 315 1992 414
mp 937 1993 1004
mp 1927 1964 1994
mp 1886 1925 1995
= 8 1153
+ 1153 0
= 1558 1998
imp 765 1999
imp 1997 2000
= 1577 11
imp 771 2002
imp 40 2003
all 2004
spec 186 0 228
spec 185 21 2006
spec 2005 310 2007
spec 2001 617 2008
mp 582 2009 1185
mp 761 2010 1147
subst 1870 1884 1258 1996 2011
mp 1869 1883 2012
subst 1868 1259 302 1291 2013
spec 189 1565 228
subst 1865 1866 302 2014 2015
mp 1843 1864 2016
mp 1228 2017 1479
subst 1620 1192 302 1227 2018
subst 1620 302 1611 1842 2019
mp 1617 1618 2020
intro 2021
mp 1576 1615 2022
+ 1580 0
= 2024 20
imp 2025 83
all 2026
imp 2027 83
= 1586 21
imp 2029 83
all 2030
imp 2031 83
imp 1549 2032
imp 2028 2033
+ 1719 0
= 2035 96
imp 2036 83
all 2037
imp 2038 83
+ 1721 0
= 2040 119
imp 2041 83
all 2042
imp 2043 83
imp 92 2044
imp 2039 2045
all 2046
s 199
+ 2048 0
= 2049 96
imp 2050 83
all 2051
imp 2052 83
+ 2048 20
+ 2054 0
= 2055 119
imp 2056 83
all 2057
imp 2058 83
imp 92 2059
imp 2053 2060
all 2061
all 2062
spec 128 9 228
spec 2063 0 2064
spec 2047 28 2065
spec 2034 21 2066
mp 166 2067 228
mp 1544 2068 228
mp 1572 2023 2069
mp 1564 1566 2070
intro 2071
mp 1545 1557 2072
intro 2073
mp 226 1539 2074
intro 2075
intro 2076
intro 2077
gen 2078
gen 2079
gen 2080
gen 2081
intro 2082
* 371 8
+ 2084 199
* 198 8
+ 2086 111
+ 2085 2087
= 2088 0
* 200 0
+ 2090 202
+ 371 198
* 2092 8
+ 2093 595
= 2094 0
+ 70 202
* 96 8
+ 2097 595
+ 2097 0
= 2098 2099
refl 2096
law 2101
subst 2100 202 8 228 2102
+ 64 595
= 2094 2104
refl 2091
law 2106
subst 2105 200 20 228 2107
subst 2095 2096 209 2103 2108
* 0 199
* 0 198
+ 96 111
+ 2111 2112
+ 2110 2113
= 0 2094
+ 2110 2111
+ 2116 2112
* 8 198
* 8 371
+ 2118 2119
+ 2120 0
+ 2119 0
+ 2118 2122
= 2121 2123
* 20 371
+ 2125 8
+ 2126 0
+ 2125 11
= 2127 2128
all 2129
spec 26 2110 228
spec 2130 2111 2131
spec 2124 2112 2132
+ 2116 202
+ 2120 595
= 2135 2121
+ 199 0
+ 0 199
= 2137 2138
spec 18 111 228
spec 2139 96 2140
refl 2134
law 2142
subst 2136 202 2112 2141 2143
+ 0 595
= 2094 2145
= 2093 0
+ 199 198
* 2148 0
+ 198 371
* 2150 8
= 2151 0
+ 206 204
+ 2086 2084
= 2154 0
+ 2110 204
+ 2118 2084
+ 2118 0
= 2157 2158
* 371 0
* 0 371
= 2160 2161
spec 66 198 228
spec 2162 0 2163
refl 2156
law 2165
subst 2159 204 2111 2164 2166
+ 0 2084
= 2154 2168
= 204 2111
spec 66 199 228
spec 2170 0 2171
refl 2153
law 2173
subst 2169 206 2110 2172 2174
subst 2155 2156 2116 2167 2175
* 2150 0
+ 204 2160
= 2177 2178
+ 371 8
* 2180 0
+ 2160 59
= 2181 2182
all 2183
spec 80 199 228
spec 2184 198 2185
spec 2179 0 2186
subst 2152 2153 2116 2176 2187
= 2093 64
+ 371 0
+ 0 371
= 2190 2191
spec 18 198 228
spec 2192 199 2193
refl 2090
law 2195
subst 2189 200 2148 2194 2196
subst 2147 2149 2116 2188 2197
subst 2146 2090 2116 2198 2107
subst 2095 2134 2117 2144 2199
subst 2095 2117 2114 2133 2200
subst 2115 2091 2114 2201 2107
+ 2111 111
+ 2110 96
+ 2203 2204
+ 2119 199
+ 2118 111
+ 2206 2207
= 2208 0
+ 2110 2112
+ 2111 2210
+ 2119 2158
= 2212 2123
v n8
* 20 2214
+ 2215 11
+ 2215 0
+ 8 2217
= 2216 2218
all 2219
spec 37 2111 228
spec 2220 2110 2221
spec 2213 2112 2222
+ 111 2204
+ 2111 2224
+ 199 2207
+ 2119 2226
= 2227 2122
= 2226 0
+ 2110 202
+ 2118 595
= 2231 2158
refl 2230
law 2233
subst 2232 202 2112 2141 2234
+ 199 2158
+ 2118 2137
= 2236 2237
+ 198 11
+ 198 0
+ 8 2240
= 2239 2241
all 2242
spec 37 111 228
spec 2243 2110 2244
spec 2238 96 2245
subst 2229 2230 2210 2235 2246
refl 2225
law 2248
subst 2228 2224 2210 2247 2249
+ 2206 0
+ 2119 2137
= 2251 2252
+ 2215 8
+ 2254 0
= 2255 2216
all 2256
spec 26 2111 228
spec 2257 111 2258
spec 2253 2204 2259
subst 2209 2225 2211 2250 2260
subst 2209 2211 2114 2223 2261
+ 2203 207
+ 2206 2087
= 2264 2251
+ 0 111
= 2087 2266
refl 207
law 2268
subst 2267 206 2110 2172 2269
refl 2263
law 2271
subst 2265 207 2204 2270 2272
+ 0 2087
= 2088 2274
= 2085 2138
refl 205
law 2277
subst 2276 204 2111 2164 2278
refl 208
law 2280
subst 2275 205 2203 2279 2281
subst 2089 2263 2205 2273 2282
subst 2089 2205 2114 2262 2283
subst 2089 2114 2091 2202 2284
subst 2089 2091 209 2109 2285
intro 2286
intro 2287
gen 2288
gen 2289
gen 2290
gen 2291
gen 2292
gen 2293
gen 2294
mp 219 2083 2295
intro 2296
+ 298 8
= 0 2298
= 2298 0
spec 6 0 228
= 2298 16
refl 192
law 2303
subst 2302 191 1 1118 2304
subst 2300 5 0 2301 2305
subst 2299 192 0 2306 2304
subst 179 0 192 2307 228
intro 2308
gen 2309
gen 2310
gen 2311
mp 197 2297 2312
intro 2313
= 9 0
+ 0 54
spec 18 0 228
spec 17 54 2317
+ 8 54
= 0 2319
= 2319 0
s 2
s 1104
= 2323 147
refl 2322
law 2325
subst 2324 2 0 1157 2326
addS 0 1
law 2328
subst 2321 2322 147 2327 2329
refl 2316
law 2331
subst 2320 2316 147 2330 2332
subst 2315 2316 188 2318 2333
gen 2334
mp 190 2314 2335
intro 2336
+ 8 20
+ 20 96
= 2339 28
refl 2338
law 2341
subst 2340 20 0 228 2342
+ 0 96
= 202 2344
refl 180
law 2346
subst 2345 96 8 228 2347
subst 771 2338 11 2343 2348
intro 2349
intro 2350
gen 2351
gen 2352
gen 2353
gen 2354
mp 187 2337 2355
intro 2356
= 0 8
imp 2358 83
spec 169 0 228
spec 168 8 2360
imp 105 83
= 11 96
imp 2363 83
all 2364
imp 2365 83
imp 2362 2366
spec 160 8 228
spec 2367 0 2368
mp 154 2369 228
mp 158 2361 2370
imp 179 105
spec 94 8 228
spec 2372 0 2373
refl 0
law 2375
subst 2358 0 8 228 2376
mp 88 2374 2377
mp 92 228 2378
intro 2379
mp 2359 2371 2380
intro 2381
gen 2382
gen 2383
mp 177 2357 2384
intro 2385
spec 152 0 228
mp 146 2387 228
spec 2037 0 228
+ 1719 8
= 2390 0
= 0 96
= 0 117
refl 119
law 2394
subst 2393 119 20 228 2395
refl 20
law 2397
subst 2392 20 119 2396 2398
= 2390 112
= 0 20
refl 8
law 2402
subst 2401 8 147 228 2403
+ 54 2344
+ 96 147
+ 111 9
= 0 2407
= 2407 0
+ 96 188
+ 111 1732
= 2411 0
+ 54 97
+ 111 8
+ 54 2414
= 2415 188
= 112 2266
spec 18 96 228
spec 2417 0 2418
refl 2413
law 2420
subst 2416 97 2344 2419 2421
+ 111 188
+ 54 112
= 2423 2424
+ 199 11
+ 8 2137
= 2426 2427
all 2428
spec 37 96 228
spec 2429 54 2430
spec 2425 0 2431
subst 2412 2413 2405 2422 2432
= 2407 112
refl 2406
law 2435
subst 2434 147 188 2334 2436
subst 2409 2410 2405 2433 2437
subst 2408 2406 2405 2438 2436
+ 553 0
+ 54 111
+ 2441 8
= 2442 0
+ 2441 0
= 2444 2424
+ 1732 0
+ 54 11
= 2446 2447
all 2448
spec 26 54 228
spec 2449 96 2450
spec 2445 0 2451
subst 2443 2413 2405 2422 2452
= 2390 16
= 1719 0
+ 96 54
spec 2417 54 2418
+ 111 54
= 0 2458
= 2458 0
+ 96 1
s 2461
+ 111 1
s 2463
= 2464 147
add0 96
law 2466
refl 2462
law 2468
subst 2465 2461 96 2467 2469
addS 96 1
law 2471
subst 2460 2462 1580 2470 2472
refl 2456
law 2474
subst 2459 2456 1580 2473 2475
subst 2455 2456 553 2457 2476
refl 2024
law 2478
subst 2454 1580 553 2477 2479
subst 2391 2440 2405 2453 2480
subst 2391 2405 2406 2439 2481
subst 2400 147 8 2404 2482
subst 2391 119 20 2399 2483
mp 2025 2389 2484
intro 2485
mp 2039 228 2486
intro 2487
gen 2488
mp 150 2388 2489
intro 2490
dne 2491
mp 2028 228 2492
intro 2493
= 96 97
subst 2358 0 1 228 2376
= 0 2461
refl 1045
law 2498
subst 2497 1045 20 1047 2499
subst 2495 1 0 2496 2500
subst 1017 28 8 228 2501
mp 40 228 2502
intro 2503
dne 2504
mp 2028 228 2505
intro 2506
mp 146 2494 2507
intro 2508
dne 2509
mp 2028 228 2510
intro 2511
gen 2512
mp 91 228 2513
intro 2514
dne 2515
intro 2516
intro 2517
gen 2518
gen 2519
mp 170 2386 2520
intro 2521
imp 166 83
= 11 130
imp 2524 83
all 2525
imp 2526 83
imp 2523 2527
all 2528
imp 160 2529
all 2530
imp 86 83
= 11 1
imp 2533 83
all 2534
imp 2535 83
imp 2532 2536
all 2537
ind 160
spec 86 0 228
mp 86 228 2540
intro 2541
dne 2542
intro 2543
gen 2544
mp 2538 2539 2545
= 28 1580
imp 2547 83
all 2548
imp 2549 83
= 11 1719
imp 2551 83
all 2552
imp 2553 83
spec 137 0 228
spec 136 20 2555
= 112 8
imp 2557 83
all 2558
imp 2559 83
imp 2560 83
= 11 111
imp 2562 83
all 2563
imp 2564 83
imp 2561 2565
spec 2566 0 228
= 2035 8
imp 2568 83
all 2569
imp 2570 83
= 2035 9
imp 2572 83
all 2573
imp 2574 83
imp 2560 2575
spec 137 20 228
spec 2576 0 2577
mp 105 2578 228
subst 2571 147 8 2404 2579
mp 2028 228 2580
intro 2581
mp 2362 2567 2582
mp 2366 2556 2583
subst 2554 147 8 2404 2584
mp 2550 228 2585
intro 2586
gen 2587
mp 150 2388 2588
intro 2589
dne 2590
mp 2527 228 2591
intro 2592
= 11 1580
imp 2594 83
all 2595
imp 2596 83
spec 86 9 228
subst 2597 1 0 2496 2598
mp 2527 228 2599
intro 2600
mp 146 2593 2601
intro 2602
dne 2603
intro 2604
gen 2605
intro 2606
gen 2607
mp 2531 2546 2608
mp 161 2522 2609
intro 2610
= 147 1
imp 2612 83
= 9 147
imp 2614 83
all 2615
imp 2616 83
imp 2613 2617
imp 152 2618
all 2619
imp 1469 83
= 1 147
imp 2622 83
all 2623
imp 2624 83
imp 2621 2625
ind 152
mp 1469 228 1475
intro 2628
dne 2629
intro 2630
mp 2626 2627 2631
= 147 147
spec 2615 0 228
refl 147
law 2635
mp 2633 2634 2636
intro 2637
intro 2638
intro 2639
gen 2640
mp 2620 2632 2641
mp 153 2611 2642
intro 2643
nz 0
law 2645
+ 8 147
= 2647 1104
+ 0 9
= 2649 2
= 9 1
imp 2650 2651
+ 0 130
= 2653 16
= 130 8
imp 2654 2655
all 2656
spec 49 147 228
spec 2657 1 2658
spec 2652 8 2659
+ 20 9
= 2661 0
+ 130 8
= 2663 0
= 0 1045
refl 1104
law 2666
subst 2665 1104 8 1106 2667
subst 2664 8 1104 2668 228
+ 54 16
= 0 2663
+ 777 8
= 2672 0
= 609 188
= 28 45
spec 18 8 228
spec 2675 0 2676
refl 2447
law 2678
subst 2674 11 16 2677 2679
+ 777 0
+ 54 28
= 2681 2682
spec 2449 8 2450
spec 2683 0 2684
subst 2673 2447 2670 2680 2685
= 2663 16
spec 2675 54 2676
+ 20 54
= 0 2689
= 2689 0
s 1045
= 2692 147
refl 2323
law 2694
subst 2693 1104 8 1106 2695
addS 8 1
law 2697
subst 2691 2323 9 2696 2698
refl 2319
law 2700
subst 2690 2319 9 2699 2701
subst 1731 2319 1732 2688 2702
refl 10
law 2704
subst 2687 9 1732 2703 2705
subst 2664 2446 2670 2686 2706
subst 2671 10 2670 2707 2705
+ 8 188
+ 20 1732
= 2710 0
+ 20 188
= 2712 2682
+ 96 11
+ 8 97
= 2714 2715
all 2716
spec 37 8 228
spec 2717 54 2718
spec 2713 0 2719
subst 2711 2447 2670 2680 2720
= 2661 28
refl 2647
law 2723
subst 2722 147 188 2334 2724
subst 2662 2709 2670 2721 2725
subst 2662 2670 10 2708 2726
subst 2662 10 1104 2669 2727
mp 2648 2660 2728
mp 2612 2646 2729
mp 83 228 2730
intro 2731
gen 2732
mp 141 228 2733
intro 2734
dne 2735
intro 2736
gen 2737
mp 144 2644 2738
intro 2739
= 2024 130
imp 2741 83
all 2742
imp 2743 83
spec 2742 0 228
+ 1580 8
= 2746 147
= 0 119
refl 28
law 2749
subst 2748 28 8 228 2750
subst 2401 8 28 2751 2403
= 2746 0
+ 54 45
s 28
s 119
= 0 2756
= 2756 0
+ 45 54
+ 8 96
+ 2760 54
= 2761 0
+ 0 777
= 2709 2447
spec 37 0 228
spec 36 54 2765
spec 2764 20 2766
+ 0 2689
+ 8 2456
= 2769 11
= 97 2344
spec 18 20 228
spec 2771 54 2772
refl 2768
law 2774
subst 2770 2689 777 2773 2775
+ 2760 0
= 2777 2715
spec 26 0 228
spec 25 20 2779
spec 2778 54 2780
subst 2762 2768 2763 2776 2781
subst 2762 2763 2754 2767 2782
s 45
= 0 2761
+ 45 1
s 2786
+ 2760 1
s 2788
= 2789 147
add0 45
law 2791
refl 2787
law 2793
subst 2790 2786 45 2792 2794
addS 45 1
law 2796
subst 2762 2787 2784 2795 2797
refl 2759
law 2799
subst 2785 2759 2784 2798 2800
= 2756 147
spec 2771 0 2772
refl 2755
law 2804
subst 2802 28 45 2803 2805
subst 2758 2784 2759 2801 2806
subst 2758 2759 2754 2783 2807
subst 2757 2755 2754 2808 2805
+ 553 8
= 2810 0
+ 54 119
= 2812 188
refl 2682
law 2814
subst 2813 28 45 2803 2815
= 2440 2413
spec 2449 20 2450
spec 2817 0 2818
subst 2811 2682 2754 2816 2819
= 2746 16
= 1580 0
= 0 2456
= 2456 0
= 2462 147
refl 2692
law 2826
subst 2825 1045 20 1047 2827
addS 20 1
law 2829
subst 2824 2692 130 2828 2830
refl 2689
law 2832
subst 2823 2689 130 2831 2833
subst 2822 2689 777 2773 2834
refl 131
law 2836
subst 2821 130 777 2835 2837
subst 2753 2681 2754 2820 2838
subst 2753 2754 2755 2809 2839
subst 2747 28 8 2752 2840
mp 132 2745 2841
intro 2842
mp 2744 228 2843
intro 2844
gen 2845
mp 91 228 2846
intro 2847
dne 2848
intro 2849
gen 2850
gen 2851
mp 138 2740 2852
intro 2853
+ 270 0
= 2855 117
imp 2856 83
all 2857
imp 2858 83
+ 198 111
+ 2860 0
= 2861 270
imp 2862 83
all 2863
imp 2864 83
+ 270 11
= 2866 117
spec 2863 11 228
+ 2860 21
= 2869 2344
+ 199 8
= 0 199
+ 198 20
= 0 2873
refl 2871
law 2875
subst 2874 2871 111 228 2876
refl 111
law 2878
subst 2872 111 2871 2877 2879
+ 2873 0
= 2869 2881
= 0 2414
refl 97
law 2884
subst 2883 97 20 228 2885
subst 2392 20 97 2886 2398
= 2869 0
+ 96 199
+ 8 2889
+ 0 2890
+ 2871 97
+ 2873 2414
= 0 2893
= 2893 0
+ 8 199
+ 2896 2344
+ 20 198
+ 8 111
+ 2898 2899
= 2900 0
+ 0 2889
+ 8 2902
spec 2717 0 2718
spec 35 2889 2904
+ 199 2344
+ 8 2906
+ 198 2899
+ 20 2908
= 2909 28
= 2908 0
+ 0 270
+ 8 2860
= 2913 11
+ 0 198
= 2240 2915
spec 18 199 228
spec 2916 96 2917
refl 2912
law 2919
subst 2914 270 2889 2918 2920
+ 371 11
+ 8 2190
= 2922 2923
all 2924
spec 37 199 228
spec 2925 0 2926
spec 2242 96 2927
subst 2911 2912 2902 2921 2928
refl 2907
law 2930
subst 2910 2906 2902 2929 2931
+ 2898 0
+ 20 2240
= 2933 2934
= 1540 2714
all 2936
spec 26 8 228
spec 2937 199 2938
spec 2935 2344 2939
subst 2901 2907 2903 2932 2940
subst 2901 2903 2891 2905 2941
+ 2896 97
+ 2898 2414
= 2944 2933
refl 2943
law 2946
subst 2945 97 2344 2419 2947
+ 0 2414
= 2893 2949
spec 2916 8 2917
refl 2892
law 2952
subst 2950 2871 2896 2951 2953
subst 2895 2943 2897 2948 2954
subst 2895 2897 2891 2942 2955
subst 2894 2892 2891 2956 2953
+ 2889 16
+ 111 198
+ 2959 2338
= 2960 0
+ 0 2896
+ 96 2962
+ 8 2898
+ 111 2964
= 2965 0
+ 96 2896
+ 0 2967
+ 111 2898
+ 8 2969
= 2970 11
+ 111 28
+ 20 112
= 2972 2973
spec 2429 8 2430
spec 2974 199 2975
refl 2968
law 2977
subst 2971 2967 2890 2976 2978
+ 111 11
+ 8 112
= 2980 2981
spec 2429 0 2430
spec 2982 2896 2983
subst 2966 2968 2891 2979 2984
+ 199 16
+ 96 2986
+ 198 2338
+ 111 2988
= 2989 112
= 2988 0
+ 0 2871
+ 8 2873
= 2993 11
refl 2992
law 2995
subst 2994 2871 2896 2951 2996
spec 2242 8 2927
subst 2991 2992 2962 2997 2998
refl 2987
law 3000
subst 2990 2986 2962 2999 3001
+ 2959 0
+ 111 2240
= 3003 3004
+ 2871 0
= 3006 2426
all 3007
spec 26 96 228
spec 3008 199 3009
spec 3005 16 3010
subst 2961 2987 2963 3002 3011
subst 2961 2963 2891 2985 3012
+ 2889 11
+ 2959 21
= 3015 3003
refl 3014
law 3017
subst 3016 11 16 2677 3018
= 2869 1565
refl 2866
law 3021
subst 3020 270 2889 2918 3022
subst 2888 3014 2958 3019 3023
subst 2888 2958 2891 3013 3024
subst 2888 2891 2892 2957 3025
subst 2882 97 20 2887 3026
subst 2870 2871 111 2880 3027
mp 2867 2868 3028
intro 3029
mp 2865 228 3030
intro 3031
gen 3032
mp 100 228 3033
intro 3034
dne 3035
mp 2859 228 3036
intro 3037
gen 3038
mp 115 228 3039
intro 3040
dne 3041
intro 3042
intro 3043
gen 3044
gen 3045
gen 3046
gen 3047
mp 129 2854 3048
intro 3049
= 112 20
imp 3051 83
all 3052
imp 3053 83
= 2137 96
imp 3055 83
all 3056
imp 3057 83
= 2980 20
spec 3056 11 228
+ 199 21
= 3061 0
= 3061 16
= 0 111
= 0 1023
refl 2414
law 3066
subst 3065 2414 96 228 3067
refl 96
law 3069
subst 3064 96 2414 3068 3070
+ 0 2899
+ 2414 0
+ 1023 8
= 0 3074
= 3074 0
+ 2899 0
+ 20 199
+ 3078 8
= 3079 0
+ 8 2266
spec 35 111 2904
+ 20 2871
= 3083 28
spec 2139 0 2140
refl 2981
law 3086
subst 3084 112 2266 3085 3087
+ 3078 0
+ 20 2137
= 3089 3090
spec 2937 111 2938
spec 3091 0 3092
subst 3080 2981 3081 3088 3093
subst 3080 3081 3072 3082 3094
= 3074 16
spec 2139 8 2140
refl 3073
law 3098
subst 3096 2414 2899 3097 3099
subst 3076 3077 3072 3095 3100
subst 3075 3073 3072 3101 3099
+ 111 16
+ 199 2338
= 3104 0
+ 8 1023
= 3106 11
refl 2949
law 3108
subst 3107 2414 2899 3097 3109
spec 2243 0 2244
spec 2428 8 3111
subst 3105 2949 3072 3110 3112
= 3061 2137
refl 2980
law 3115
subst 3114 11 16 2677 3116
subst 3062 3103 3072 3113 3117
subst 3062 3072 3073 3102 3118
subst 3063 2414 96 3071 3119
subst 3062 97 20 2887 3120
mp 3059 3060 3121
intro 3122
mp 3058 228 3123
intro 3124
gen 3125
mp 100 228 3126
intro 3127
dne 3128
mp 3054 228 3129
intro 3130
gen 3131
mp 100 228 3132
intro 3133
dne 3134
intro 3135
intro 3136
gen 3137
gen 3138
gen 3139
mp 110 3050 3140
intro 3141
= 1104 0
spec 90 1 228
= 1045 0
subst 3145 8 0 228 1106
mp 3143 3144 3146
intro 3147
intro 3148
gen 3149
gen 3150
mp 95 3142 3151
intro 3152
spec 84 0 228
mp 6 3154 2301
intro 3155
gen 3156
mp 87 3153 3157
intro 3158
* 180 8
= 3160 0
* 0 21
* 8 180
= 3163 0
* 0 20
+ 3165 64
* 8 96
* 8 20
+ 3167 3168
= 3169 0
+ 70 64
+ 2097 3168
= 3172 2099
spec 66 0 228
spec 65 8 3174
refl 3171
law 3176
subst 3173 64 59 3175 3177
+ 0 3168
= 3169 3179
spec 65 20 3174
refl 3166
law 3182
subst 3180 3165 70 3181 3183
subst 3170 3171 77 3178 3184
* 8 97
+ 3167 59
= 3186 3187
spec 74 0 228
spec 73 20 3189
spec 3188 8 3190
subst 3164 3166 77 3185 3191
* 180 0
* 0 180
= 3193 3194
spec 66 21 228
spec 3195 0 3196
subst 3161 3162 77 3192 3197
gen 3198
gen 3199
gen 3200
mp 81 3159 3201
intro 3202
* 20 2647
* 20 147
+ 69 3205
= 3204 3206
imp 72 3207
all 3208
* 8 2
* 8 1
+ 59 3211
= 3210 3212
ind 72
* 20 1104
= 3215 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3219 3220
* 20 1
= 0 3222
mul0 8
law 3224
refl 3211
law 3226
subst 3223 3211 1 3225 3227
refl 3218
law 3229
subst 3221 1 3211 3228 3230
= 0 3219
add0 59
law 3233
subst 3232 3218 59 3234 3230
subst 3217 3218 3212 3231 3235
= 3215 70
refl 3210
law 3238
subst 3237 2 0 1157 3239
subst 3216 59 3212 3236 3240
mp 3213 3214 3241
* 96 2661
= 3243 0
* 20 12
* 96 285
= 3246 0
+ 68 20
* 96 21
+ 3249 96
= 3250 0
+ 71 20
* 96 20
+ 3253 2097
+ 3254 96
= 3255 0
+ 70 20
+ 69 3257
+ 2097 96
+ 3253 3259
+ 3253 0
= 3260 3261
* 96 9
= 0 3263
mulS 20 0
law 3265
refl 3205
law 3267
subst 3264 3205 3257 3266 3268
refl 3258
law 3270
subst 3262 3257 3205 3269 3271
+ 3254 0
+ 3253 2099
= 3273 3274
* 111 96
+ 3276 8
+ 3277 0
+ 3276 11
= 3278 3279
all 3280
spec 26 69 228
spec 3281 70 3282
spec 3275 20 3283
subst 3256 3258 3206 3272 3284
= 3250 2344
refl 3248
law 3287
subst 3286 68 71 228 3288
subst 3251 3252 3206 3285 3289
mulS 20 11
law 3291
subst 3247 3248 3206 3290 3292
* 96 0
= 3243 3294
addS 8 0
law 3296
refl 3204
law 3298
subst 3295 2647 12 3297 3299
subst 3244 3245 3206 3293 3300
intro 3301
gen 3302
mp 3209 3242 3303
gen 3304
gen 3305
mp 75 3203 3306
intro 3307
* 8 147
* 147 8
= 3309 3310
imp 65 3311
all 3312
* 0 1
= 3314 51
ind 65
= 3211 0
= 0 306
refl 51
law 3319
subst 3318 51 1 1087 3320
mul0 0
law 3322
subst 3317 1 51 3321 3323
mp 3315 3316 3324
* 20 9
= 3326 0
+ 59 8
+ 69 20
= 3329 0
+ 64 8
* 9 20
= 0 3332
spec 62 0 228
spec 61 8 3334
refl 3310
law 3336
subst 3333 3310 3331 3335 3337
= 3329 45
refl 3328
law 3340
subst 3339 59 64 228 3341
subst 3330 3331 3310 3338 3342
mulS 8 0
law 3344
subst 3327 3328 3310 3343 3345
intro 3346
gen 3347
mp 3313 3325 3348
gen 3349
mp 67 3308 3350
intro 3351
* 9 147
+ 3309 147
= 3353 3354
imp 61 3355
all 3356
* 147 1
+ 3314 1
= 3358 3359
ind 61
* 9 1
= 3362 0
+ 3211 1
= 0 3364
add0 3314
law 3366
refl 3359
law 3368
subst 3365 3359 3314 3367 3369
= 0 3211
refl 3314
law 3372
subst 3371 3314 1 3323 3373
subst 1232 3314 3359 3370 3374
mul0 147
law 3376
subst 3363 1 3359 3375 3377
mp 3360 3361 3378
* 130 9
= 3380 0
+ 58 9
* 130 8
+ 3383 130
= 3384 0
+ 60 9
+ 69 8
+ 3387 130
= 3388 0
+ 60 8
s 3390
+ 3387 20
s 3392
= 3393 0
+ 3328 0
s 3395
+ 3329 8
s 3397
= 3398 0
+ 3328 147
+ 3329 9
= 3401 2649
= 0 3326
refl 3309
law 3404
subst 3403 3309 3328 3345 3405
refl 3400
law 3407
subst 3402 3328 3309 3406 3408
= 0 3401
addS 3328 0
law 3411
subst 3410 3400 3396 3412 3408
subst 3399 3400 3354 3409 3413
= 3393 147
+ 3387 0
+ 3220 8
= 3416 3417
+ 3253 8
+ 3419 0
+ 3261 8
= 3420 3421
all 3422
spec 32 59 228
spec 3423 0 3424
spec 3418 8 3425
refl 3391
law 3427
subst 3415 3390 3395 3426 3428
subst 3394 3396 3354 3414 3429
addS 60 8
law 3431
subst 3389 3391 3354 3430 3432
= 3384 2653
refl 3382
law 3435
subst 3434 58 60 228 3436
subst 3385 3386 3354 3433 3437
mulS 9 0
law 3439
subst 3381 3382 3354 3438 3440
intro 3441
gen 3442
mp 3357 3379 3443
gen 3444
mp 63 3352 3445
intro 3446
* 54 147
= 3448 147
imp 56 3449
all 3450
* 54 1
= 3452 1
ind 56
mul0 54
law 3455
mp 3453 3454 3456
* 54 9
= 3458 0
+ 55 54
+ 296 54
= 3461 0
+ 55 1
s 3463
+ 296 1
s 3465
= 3466 0
s 55
s 296
= 3469 147
refl 3468
law 3471
subst 3470 55 0 228 3472
= 3466 147
add0 55
law 3475
refl 3464
law 3477
subst 3474 3463 55 3476 3478
subst 3467 3468 147 3473 3479
addS 55 1
law 3481
subst 3462 3464 147 3480 3482
mulS 54 0
law 3484
subst 3459 3460 147 3483 3485
intro 3486
gen 3487
mp 3451 3457 3488
mp 57 3447 3489
intro 3490
* 1 147
= 3492 1
imp 52 3493
all 3494
* 1 1
= 3496 1
ind 52
mul0 1
law 3499
mp 3497 3498 3500
* 1 9
= 3502 0
+ 306 1
= 3504 0
add0 51
law 3506
subst 3505 51 1 228 3507
mulS 1 0
law 3509
subst 3503 536 1 3508 3510
intro 3511
gen 3512
mp 3495 3501 3513
mp 53 3491 3514
intro 3515
= 97 28
= 96 20
imp 3517 3518
= 112 11
imp 3520 1016
all 3521
spec 43 20 228
spec 3522 8 3523
spec 3519 0 3524
= 2760 0
spec 17 8 2317
subst 3526 16 11 3527 228
subst 1365 45 11 3528 2803
mp 39 3525 3529
intro 3530
gen 3531
gen 3532
gen 3533
mp 50 3516 3534
intro 3535
+ 20 147
= 3537 2647
imp 3538 40
imp 41 3539
all 3540
= 1104 2
imp 3542 88
ind 41
subst 3145 2 0 1157 228
subst 179 1104 0 3545 2668
intro 3546
mp 3543 3544 3547
= 2755 12
inj 28 11
law 3550
+ 96 9
= 3552 0
subst 3553 2647 12 3297 228
= 0 3552
addS 20 0
law 3556
refl 3537
law 3558
subst 3555 3537 2755 3557 3559
subst 2758 3537 12 3554 3560
mp 3549 3551 3561
mp 39 228 3562
intro 3563
intro 3564
gen 3565
mp 3541 3548 3566
gen 3567
gen 3568
mp 44 3536 3569
intro 3570
+ 96 21
= 3572 0
+ 180 8
= 3574 0
+ 2338 0
+ 2339 0
+ 20 97
= 3577 3578
spec 2937 20 2938
spec 3579 0 3580
= 3574 16
spec 2771 8 2772
refl 22
law 3584
subst 3582 21 2338 3583 3585
subst 3575 3576 34 3581 3586
= 0 3574
+ 180 0
+ 96 28
= 3589 3590
= 3073 2980
all 3592
spec 26 20 228
spec 3593 8 3594
spec 3591 0 3595
subst 3588 22 23 3596 3585
subst 3573 22 34 3587 3597
gen 3598
gen 3599
gen 3600
mp 38 3571 3601
intro 3602
+ 20 16
= 0 232
spec 3593 0 3594
spec 2936 8 3606
refl 29
law 3608
subst 3605 29 3604 3607 3609
= 3572 97
refl 23
law 3612
subst 3611 11 16 2677 3613
subst 3573 3604 29 3610 3614
subst 3575 23 29 3615 3596
gen 3616
gen 3617
gen 3618
mp 33 3603 3619
intro 3620
+ 21 147
+ 20 2647
= 3622 3623
imp 24 3624
all 3625
+ 11 1
+ 8 2
= 3627 3628
ind 24
+ 21 1
= 3631 0
= 21 28
= 0 1104
refl 2
law 3635
subst 3634 2 0 1157 3636
refl 11
law 3638
subst 3633 0 2 3637 3639
add0 11
law 3641
subst 3632 11 3628 3640 3642
mp 3629 3630 3643
+ 180 9
= 3645 0
s 22
s 3574
= 3648 0
s 23
s 3572
= 3651 0
+ 20 12
+ 96 285
= 3654 97
= 0 2661
subst 3656 2647 12 3297 2724
refl 3653
law 3658
subst 3655 12 2647 3657 3659
= 0 3654
addS 20 11
law 3662
subst 3661 3653 3650 3663 3659
subst 3652 3653 3623 3660 3664
= 3648 147
refl 3647
law 3667
subst 3666 22 23 228 3668
subst 3649 3650 3623 3665 3669
addS 21 0
law 3671
subst 3646 3647 3623 3670 3672
intro 3673
gen 3674
mp 3626 3644 3675
gen 3676
gen 3677
mp 27 3621 3678
intro 3679
+ 147 8
= 2647 3681
imp 17 3682
all 3683
= 2 5
ind 17
= 0 1098
refl 5
law 3688
subst 3687 5 0 2301 3689
subst 3143 0 5 3690 1157
mp 3685 3686 3691
= 285 0
s 16
+ 9 20
= 0 3695
spec 14 0 228
spec 13 8 3697
refl 3681
law 3699
subst 3696 3681 3694 3698 3700
= 285 147
refl 12
law 3703
subst 3702 11 16 228 3704
subst 3693 3694 3681 3701 3705
subst 2662 12 3681 3706 3297
intro 3707
gen 3708
mp 3684 3692 3709
gen 3710
mp 19 3680 3711
intro 3712
+ 9 147
s 2647
= 3714 3715
imp 13 3716
all 3717
+ 147 1
= 3719 2322
ind 13
+ 9 1
= 3722 0
subst 2614 0 2 3637 2636
add0 147
law 3725
subst 3723 147 2322 3724 3726
mp 3720 3721 3727
+ 130 9
= 3729 0
s 10
s 2663
= 3732 0
s 12
s 285
= 3735 147
refl 3734
law 3737
subst 3736 12 2647 3657 3738
= 3732 147
refl 3731
law 3741
subst 3740 10 12 228 3742
subst 3733 3734 3715 3739 3743
addS 9 0
law 3745
subst 3730 3731 3715 3744 3746
intro 3747
gen 3748
mp 3718 3728 3749
gen 3750
mp 15 3713 3751
intro 3752
+ 1 147
= 3754 147
imp 6 3755
all 3756
ind 6
mp 534 3758 1053
+ 1 9
= 3760 0
s 5
s 1098
= 3763 147
refl 3762
law 3765
subst 3764 5 0 228 3766
addS 1 0
law 3768
subst 3761 3762 147 3767 3769
intro 3770
gen 3771
mp 3757 3759 3772
mp 7 3753 3773
intro 3774
gen 1157
mp 4 3775 3776"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (n1 + n2)) + n4) = (n1 + n3)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n1 + n2)) + n4) = (n1 + n3)) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → (((∃ n4 : Nat, (((Nat.succ (n1 + n2)) + n4) = (n1 + n3))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))) ∧ ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n1 + n2)) + n4) = (n1 + n3))))))))))) :=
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
