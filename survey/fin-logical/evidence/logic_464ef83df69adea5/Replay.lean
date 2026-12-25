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
z
s 5
+ 4 6
= 3 7
bot
imp 8 9
all 10
imp 11 9
+ 2 5
s 13
+ 0 5
s 15
= 14 16
imp 17 9
= 2 0
imp 19 9
imp 18 20
imp 20 18
imp 22 9
imp 21 23
imp 24 9
imp 12 25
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
= 0 8
imp 228 83
s 2
+ 8 1
s 231
= 230 232
imp 233 83
imp 229 234
imp 234 229
hyp
+ 20 1
s 238
+ 239 0
= 240 232
imp 241 83
all 242
imp 243 83
+ 232 0
= 245 239
imp 246 83
all 247
imp 248 83
= 240 8
imp 250 83
all 251
imp 252 83
= 11 239
imp 254 83
all 255
imp 256 83
= 232 0
imp 257 258
imp 253 259
spec 173 230 237
spec 260 232 261
s 239
+ 263 0
= 264 232
imp 265 83
all 266
imp 267 83
imp 268 83
+ 96 1
s 270
s 271
+ 272 0
= 273 8
imp 274 83
all 275
imp 276 83
imp 277 83
= 11 271
imp 279 83
all 280
imp 281 83
imp 278 282
spec 184 232 237
spec 283 230 284
+ 20 54
+ 286 232
s 287
+ 288 0
= 289 287
imp 290 83
all 291
imp 292 83
+ 8 54
+ 294 230
spec 143 295 237
+ 9 263
+ 297 0
= 298 287
imp 299 83
all 300
imp 301 83
= 289 297
imp 303 83
all 304
imp 305 83
+ 96 54
+ 307 239
s 308
+ 309 0
+ 130 272
= 310 311
imp 312 83
all 313
imp 314 83
+ 311 0
= 316 8
imp 317 83
all 318
imp 319 83
= 310 8
imp 321 83
all 322
imp 323 83
imp 320 324
imp 315 325
+ 111 54
+ 327 271
s 328
+ 329 0
= 330 20
imp 331 83
all 332
imp 333 83
= 330 8
imp 335 83
all 336
imp 337 83
imp 92 338
imp 334 339
all 340
s 232
+ 147 342
s 295
spec 109 344 237
spec 341 343 345
spec 326 295 346
+ 344 1
= 348 343
spec 304 1 237
+ 288 1
= 351 0
* 54 8
s 54
s 354
+ 353 355
+ 55 356
= 0 297
= 297 0
* 1 8
+ 360 54
+ 55 361
+ 353 354
+ 51 363
+ 362 364
+ 361 363
= 366 356
+ 54 1
= 368 54
+ 199 54
* 54 20
+ 371 354
+ 370 372
+ 371 355
= 373 374
+ 55 370
+ 51 372
+ 376 377
+ 55 374
= 378 379
imp 375 380
imp 369 381
* 1 96
+ 383 54
* 54 96
+ 385 354
+ 384 386
= 387 8
+ 55 384
+ 51 386
+ 389 390
+ 55 8
= 391 392
imp 388 393
imp 369 394
all 395
= 368 20
* 1 111
+ 398 54
* 54 111
+ 400 354
+ 399 401
= 402 8
+ 55 399
+ 51 401
+ 404 405
= 406 217
imp 403 407
imp 397 408
all 409
all 410
* 1 207
+ 412 54
+ 413 96
= 414 8
+ 55 413
+ 51 96
+ 416 417
= 418 217
imp 415 419
imp 397 420
all 421
all 422
all 423
+ 55 111
+ 425 417
= 426 217
imp 211 427
imp 397 428
all 429
all 430
all 431
all 432
+ 54 207
= 434 20
+ 425 215
= 436 217
imp 211 437
imp 435 438
all 439
all 440
all 441
all 442
all 443
spec 226 54 237
spec 444 1 445
spec 433 361 446
spec 424 363 447
spec 411 54 448
spec 396 356 449
spec 382 0 450
spec 3 54 237
mp 369 451 452
+ 54 354
= 454 355
+ 1 54
= 456 54
+ 51 54
+ 55 354
+ 458 459
+ 55 355
= 460 461
imp 455 462
imp 457 463
= 454 8
= 460 392
imp 465 466
imp 457 467
all 468
= 456 20
= 460 217
imp 465 471
imp 470 472
all 473
all 474
+ 54 96
= 476 8
+ 55 96
+ 458 478
= 479 217
imp 477 480
imp 470 481
all 482
all 483
all 484
+ 51 111
+ 486 478
= 487 217
imp 211 488
imp 470 489
all 490
all 491
all 492
all 493
+ 1 207
= 495 20
+ 486 215
= 497 217
imp 211 498
imp 496 499
all 500
all 501
all 502
all 503
all 504
spec 226 1 237
spec 505 54 506
spec 494 54 507
spec 485 354 508
spec 475 54 509
spec 469 355 510
spec 464 8 511
spec 6 54 237
mp 457 512 513
= 454 0
+ 354 54
= 516 0
+ 354 1
s 518
= 519 147
spec 3 354 237
refl 519
law 522
subst 520 518 354 521 523
addS 354 1
law 525
subst 517 519 355 524 526
+ 0 54
= 196 528
spec 18 54 237
spec 529 354 530
subst 515 516 355 527 531
mp 455 514 532
mp 367 453 533
= 342 364
= 147 362
+ 353 370
= 9 537
= 263 0
+ 537 0
= 297 540
imp 539 541
imp 538 542
= 130 8
= 272 0
= 311 11
imp 545 546
imp 544 547
all 548
s 96
= 550 8
+ 550 20
= 552 11
imp 187 553
imp 551 554
all 555
all 556
spec 194 147 237
spec 557 342 558
spec 549 362 559
spec 543 364 560
= 9 0
+ 54 8
= 563 0
+ 51 361
+ 360 1
+ 55 566
+ 565 567
+ 361 566
= 569 361
+ 199 1
+ 370 571
= 572 370
+ 51 370
+ 55 571
+ 574 575
= 576 376
imp 573 577
imp 457 578
+ 383 1
+ 384 580
= 581 8
+ 51 384
+ 55 580
+ 583 584
= 585 392
imp 582 586
imp 457 587
all 588
+ 398 1
+ 399 590
= 591 8
+ 51 399
+ 55 590
+ 593 594
= 595 217
imp 592 596
imp 470 597
all 598
all 599
+ 51 413
+ 601 478
= 602 217
imp 415 603
imp 470 604
all 605
all 606
all 607
spec 494 361 507
spec 608 566 609
spec 600 54 610
spec 589 361 611
spec 579 0 612
mp 457 613 513
+ 1 1
= 615 1
+ 51 1
+ 458 617
= 618 458
imp 369 619
imp 616 620
= 368 8
+ 51 8
= 618 623
imp 622 624
imp 616 625
all 626
= 615 20
= 618 217
imp 622 629
imp 628 630
all 631
all 632
+ 458 417
= 634 217
imp 477 635
imp 628 636
all 637
all 638
all 639
+ 486 417
= 641 217
imp 211 642
imp 628 643
all 644
all 645
all 646
all 647
spec 505 1 506
spec 648 54 649
spec 640 1 650
spec 633 1 651
spec 627 54 652
spec 621 8 653
spec 3 1 237
mp 616 654 655
mp 369 656 452
mp 570 614 657
= 0 567
= 54 565
+ 360 370
= 54 661
+ 661 0
= 563 663
imp 88 664
imp 662 665
= 54 8
+ 54 20
= 668 11
imp 187 669
imp 667 670
all 671
all 672
spec 194 54 237
spec 673 0 674
spec 672 565 675
spec 666 567 676
= 54 361
= 54 0
+ 360 0
= 54 680
imp 679 681
spec 204 0 237
spec 203 54 683
spec 682 361 684
= 54 54
= 54 200
imp 679 687
+ 383 0
= 8 689
imp 88 690
all 691
spec 204 8 237
spec 692 54 693
spec 688 54 694
refl 54
law 696
mp 686 695 697
mp 678 685 698
mp 660 677 699
+ 353 571
= 0 701
= 701 0
add0 0
law 704
+ 0 566
+ 8 571
= 707 11
= 571 0
add0 1
law 710
= 571 2
spec 52 8 237
refl 566
law 714
subst 712 360 1 713 715
subst 709 615 1 711 716
refl 706
law 718
subst 708 566 1 717 719
+ 0 571
= 701 721
spec 56 0 237
refl 567
law 724
subst 722 55 0 723 725
subst 703 706 2 720 726
subst 703 2 0 705 727
subst 702 567 0 728 725
mp 659 700 729
subst 564 568 362 658 730
spec 197 0 237
subst 562 196 362 731 732
mp 536 561 733
+ 54 232
+ 54 239
= 736 0
+ 353 54
+ 51 738
+ 565 739
+ 361 738
= 741 363
+ 371 54
+ 370 743
= 744 372
+ 51 743
+ 574 746
= 747 377
imp 745 748
imp 616 749
+ 385 54
+ 384 751
= 752 8
+ 51 751
+ 583 754
= 755 623
imp 753 756
imp 616 757
all 758
+ 400 54
+ 399 760
= 761 8
+ 51 760
+ 593 763
= 764 217
imp 762 765
imp 628 766
all 767
all 768
+ 601 417
= 770 217
imp 415 771
imp 628 772
all 773
all 774
all 775
spec 648 361 649
spec 776 738 777
spec 769 1 778
spec 759 363 779
spec 750 0 780
mp 616 781 655
+ 54 54
= 783 354
+ 55 54
+ 458 785
= 786 459
imp 784 787
imp 457 788
= 783 8
= 786 392
imp 790 791
imp 457 792
all 793
= 786 217
imp 790 795
imp 470 796
all 797
all 798
spec 485 54 508
spec 799 54 800
spec 794 354 801
spec 789 8 802
mp 457 803 513
= 783 0
s 368
= 806 147
refl 806
law 808
subst 807 368 54 452 809
addS 54 1
law 811
subst 805 806 354 810 812
mp 784 804 813
mp 742 782 814
= 232 739
= 239 0
= 736 663
imp 817 818
imp 662 819
= 271 0
+ 54 271
= 822 11
imp 821 823
imp 667 824
all 825
spec 673 232 674
spec 826 565 827
spec 820 739 828
mp 660 829 699
+ 54 231
+ 54 238
= 832 0
+ 353 1
+ 51 834
+ 565 835
+ 361 834
= 837 738
+ 371 1
+ 370 839
= 840 743
+ 51 839
+ 574 842
= 843 746
imp 841 844
imp 616 845
+ 385 1
+ 384 847
= 848 8
+ 51 847
+ 583 850
= 851 623
imp 849 852
imp 616 853
all 854
+ 400 1
+ 399 856
= 857 8
+ 51 856
+ 593 859
= 860 217
imp 858 861
imp 628 862
all 863
all 864
spec 776 834 777
spec 865 1 866
spec 855 738 867
spec 846 0 868
mp 616 869 655
+ 55 1
+ 458 871
= 872 785
imp 369 873
imp 457 874
= 872 392
imp 622 876
imp 457 877
all 878
= 872 217
imp 622 880
imp 470 881
all 882
all 883
spec 485 1 508
spec 884 54 885
spec 879 54 886
spec 875 8 887
mp 457 888 513
mp 369 889 452
mp 838 870 890
= 231 835
= 238 0
= 832 663
imp 893 894
imp 662 895
= 270 0
+ 54 270
= 898 11
imp 897 899
imp 667 900
all 901
spec 673 231 674
spec 902 565 903
spec 896 835 904
mp 660 905 699
+ 51 566
+ 835 907
+ 834 566
= 909 834
+ 839 571
= 911 839
+ 51 571
+ 842 913
= 914 842
imp 912 915
imp 616 916
+ 847 580
= 918 8
+ 51 580
+ 850 920
= 921 623
imp 919 922
imp 616 923
all 924
+ 856 590
= 926 8
+ 51 590
+ 859 928
= 929 217
imp 927 930
imp 628 931
all 932
all 933
* 54 207
+ 935 1
+ 936 96
= 937 8
+ 51 936
+ 939 417
= 940 217
imp 938 941
imp 628 942
all 943
all 944
all 945
spec 648 834 649
spec 946 566 947
spec 934 1 948
spec 925 834 949
spec 917 0 950
mp 616 951 655
+ 871 617
= 953 871
imp 616 954
imp 369 955
= 615 8
= 953 392
imp 957 958
imp 369 959
all 960
= 953 217
imp 957 962
imp 397 963
all 964
all 965
+ 1 96
= 967 8
+ 871 417
= 969 217
imp 968 970
imp 397 971
all 972
all 973
all 974
spec 433 1 446
spec 975 1 976
spec 966 54 977
spec 961 1 978
spec 956 8 979
mp 369 980 452
mp 616 981 655
mp 910 952 982
= 1 907
= 8 835
+ 360 839
= 20 986
= 1 0
+ 986 0
= 238 989
imp 988 990
imp 987 991
= 270 11
imp 988 993
imp 186 994
all 995
= 111 8
= 117 11
imp 187 998
imp 997 999
all 1000
all 1001
spec 194 8 237
spec 1002 1 1003
spec 996 835 1004
spec 992 907 1005
= 0 986
= 986 0
+ 1 8
spec 6 8 237
+ 1 834
+ 1 839
= 1012 5
= 839 0
add0 8
law 1015
= 839 2
spec 56 8 237
refl 834
law 1019
subst 1017 353 8 1018 1020
subst 1014 231 8 1016 1021
refl 1011
law 1023
subst 1013 834 8 1022 1024
+ 0 839
= 986 1026
spec 52 0 237
refl 835
law 1029
subst 1027 51 1 1028 1030
subst 1008 1011 1009 1025 1031
subst 1008 1009 8 1010 1032
subst 1007 835 8 1033 1030
mp 985 1006 1034
= 1 566
= 1 680
imp 988 1037
spec 203 1 683
spec 1038 566 1039
= 1 1
= 1 200
imp 988 1042
spec 692 1 693
spec 1043 1 1044
refl 1
law 1046
mp 1041 1045 1047
mp 1036 1040 1048
mp 984 1035 1049
subst 893 908 835 983 1050
mp 892 906 1051
subst 833 836 739 891 1052
spec 197 231 237
subst 817 831 739 1053 1054
mp 816 830 1055
subst 737 740 364 815 1056
spec 197 232 237
subst 539 735 364 1057 1058
mp 535 734 1059
subst 359 365 357 534 1060
refl 343
law 1062
subst 358 343 357 1061 1063
+ 357 907
+ 356 566
= 1066 356
+ 374 571
= 1068 374
+ 379 913
= 1070 379
imp 1069 1071
imp 369 1072
+ 385 355
+ 1074 580
= 1075 8
+ 55 1074
+ 1077 920
= 1078 392
imp 1076 1079
imp 369 1080
all 1081
+ 400 355
+ 1083 590
= 1084 8
+ 55 1083
+ 1086 928
= 1087 217
imp 1085 1088
imp 397 1089
all 1090
all 1091
+ 935 355
+ 1093 96
= 1094 8
+ 55 1093
+ 1096 417
= 1097 217
imp 1095 1098
imp 397 1099
all 1100
all 1101
all 1102
spec 433 356 446
spec 1103 566 1104
spec 1092 54 1105
spec 1082 356 1106
spec 1073 0 1107
mp 369 1108 452
+ 355 1
= 1110 355
+ 461 617
= 1112 461
imp 1111 1113
imp 369 1114
= 1110 8
= 1112 392
imp 1116 1117
imp 369 1118
all 1119
= 1112 217
imp 1116 1121
imp 397 1122
all 1123
all 1124
+ 355 96
= 1126 8
+ 461 417
= 1128 217
imp 1127 1129
imp 397 1130
all 1131
all 1132
all 1133
spec 433 355 446
spec 1134 1 1135
spec 1125 54 1136
spec 1120 355 1137
spec 1115 8 1138
mp 369 1139 452
spec 3 355 237
mp 1111 1140 1141
mp 1067 1109 1142
= 344 357
+ 353 374
= 288 1145
+ 1145 0
= 351 1147
imp 988 1148
imp 1146 1149
= 309 8
+ 309 1
= 1152 11
imp 988 1153
imp 1151 1154
all 1155
= 329 8
+ 329 20
= 1158 11
imp 187 1159
imp 1157 1160
all 1161
all 1162
spec 194 344 237
spec 1163 1 1164
spec 1156 357 1165
spec 1150 907 1166
= 288 0
+ 54 295
+ 54 287
= 1170 0
+ 55 363
+ 565 1172
+ 55 372
+ 574 1174
= 1175 379
imp 375 1176
imp 457 1177
+ 55 386
+ 583 1179
= 1180 392
imp 388 1181
imp 457 1182
all 1183
+ 55 401
+ 593 1185
= 1186 217
imp 403 1187
imp 470 1188
all 1189
all 1190
spec 608 363 609
spec 1191 54 1192
spec 1184 356 1193
spec 1178 0 1194
mp 457 1195 513
mp 367 1196 533
= 295 1172
= 287 0
= 1170 663
imp 1199 1200
imp 662 1201
= 308 0
+ 54 308
= 1204 11
imp 1203 1205
imp 667 1206
all 1207
spec 673 295 674
spec 1208 565 1209
spec 1202 1172 1210
mp 660 1211 699
+ 739 362
+ 738 361
= 1214 363
+ 743 370
= 1216 372
+ 746 376
= 1218 1174
imp 1217 1219
imp 457 1220
+ 751 384
= 1222 8
+ 754 389
= 1224 392
imp 1223 1225
imp 457 1226
all 1227
+ 760 399
= 1229 8
+ 763 404
= 1231 217
imp 1230 1232
imp 470 1233
all 1234
all 1235
+ 935 54
+ 1237 96
= 1238 8
+ 51 1237
+ 1240 478
= 1241 217
imp 1239 1242
imp 470 1243
all 1244
all 1245
all 1246
spec 494 738 507
spec 1247 361 1248
spec 1236 54 1249
spec 1228 363 1250
spec 1221 0 1251
mp 457 1252 513
+ 785 458
= 1254 459
imp 784 1255
imp 369 1256
= 1254 392
imp 790 1258
imp 369 1259
all 1260
= 1254 217
imp 790 1262
imp 397 1263
all 1264
all 1265
+ 785 417
= 1267 217
imp 477 1268
imp 397 1269
all 1270
all 1271
all 1272
spec 433 54 446
spec 1273 54 1274
spec 1266 54 1275
spec 1261 354 1276
spec 1257 8 1277
mp 369 1278 452
mp 784 1279 813
mp 1215 1253 1280
= 230 362
= 294 739
+ 360 743
= 286 1284
+ 1284 0
= 287 1286
imp 258 1287
imp 1285 1288
= 307 8
= 308 11
imp 817 1291
imp 1290 1292
all 1293
= 327 8
+ 327 20
= 1296 11
imp 187 1297
imp 1295 1298
all 1299
all 1300
spec 194 294 237
spec 1301 230 1302
spec 1294 739 1303
spec 1289 362 1304
= 286 0
+ 835 565
+ 834 361
= 1308 738
+ 839 370
= 1310 743
+ 842 574
= 1312 746
imp 1311 1313
imp 616 1314
+ 847 384
= 1316 8
+ 850 583
= 1318 623
imp 1317 1319
imp 616 1320
all 1321
+ 856 399
= 1323 8
+ 859 593
= 1325 217
imp 1324 1326
imp 628 1327
all 1328
all 1329
spec 946 361 947
spec 1330 1 1331
spec 1322 738 1332
spec 1315 0 1333
mp 616 1334 655
+ 871 458
= 1336 785
imp 457 1337
imp 369 1338
= 456 8
= 1336 392
imp 1340 1341
imp 369 1342
all 1343
= 1336 217
imp 1340 1345
imp 397 1346
all 1347
all 1348
spec 975 54 976
spec 1349 54 1350
spec 1344 54 1351
spec 1339 8 1352
mp 369 1353 452
mp 457 1354 513
mp 1309 1335 1355
= 286 989
imp 679 1357
imp 987 1358
= 307 11
imp 679 1360
imp 186 1361
all 1362
spec 1002 54 1003
spec 1363 835 1364
spec 1359 565 1365
mp 985 1366 1034
mp 660 1367 699
subst 1306 1307 739 1356 1368
mp 1283 1305 1369
+ 54 2
= 831 0
= 2 567
= 231 0
= 831 663
imp 1374 1375
imp 662 1376
= 832 11
imp 893 1378
imp 667 1379
all 1380
spec 673 2 674
spec 1381 565 1382
spec 1377 567 1383
mp 660 1384 699
+ 567 907
+ 566 566
= 1387 566
+ 571 571
= 1389 571
+ 575 913
= 1391 575
imp 1390 1392
imp 369 1393
+ 580 580
= 1395 8
+ 584 920
= 1397 392
imp 1396 1398
imp 369 1399
all 1400
+ 590 590
= 1402 8
+ 594 928
= 1404 217
imp 1403 1405
imp 397 1406
all 1407
all 1408
+ 412 1
+ 1410 96
= 1411 8
+ 55 1410
+ 1413 417
= 1414 217
imp 1412 1415
imp 397 1416
all 1417
all 1418
all 1419
spec 433 566 446
spec 1420 566 1421
spec 1409 54 1422
spec 1401 566 1423
spec 1394 0 1424
mp 369 1425 452
+ 617 617
= 1427 617
imp 616 1428
imp 616 1429
= 1427 623
imp 957 1431
imp 616 1432
all 1433
= 1427 217
imp 957 1435
imp 628 1436
all 1437
all 1438
+ 617 417
= 1440 217
imp 968 1441
imp 628 1442
all 1443
all 1444
all 1445
spec 648 1 649
spec 1446 1 1447
spec 1439 1 1448
spec 1434 1 1449
spec 1430 8 1450
mp 616 1451 655
mp 616 1452 655
mp 1388 1426 1453
= 8 701
+ 701 0
= 231 1456
imp 988 1457
imp 1455 1458
= 238 11
imp 988 1460
imp 40 1461
all 1462
spec 194 0 237
spec 193 1 1464
spec 1463 567 1465
spec 1459 907 1466
mp 659 1467 729
mp 984 1468 1049
subst 1374 1386 567 1454 1469
mp 1373 1385 1470
subst 1372 568 362 658 1471
spec 197 2 237
subst 258 1371 362 1472 1473
mp 1282 1370 1474
subst 1199 1213 1172 1281 1475
mp 1198 1212 1476
subst 1171 1173 357 1197 1477
spec 197 295 237
subst 1168 1169 357 1478 1479
mp 1144 1167 1480
mp 984 1481 1049
subst 352 1065 357 1143 1482
subst 352 357 343 1064 1483
mp 349 350 1484
intro 1485
mp 306 347 1486
= 10 286
imp 1488 83
all 1489
imp 1490 83
= 131 307
imp 1492 83
all 1493
imp 1494 83
+ 307 8
= 316 1496
imp 1497 83
all 1498
imp 1499 83
imp 277 1500
imp 1495 1501
+ 550 0
= 1503 327
imp 1504 83
all 1505
imp 1506 83
+ 552 0
+ 327 8
= 1508 1509
imp 1510 83
all 1511
imp 1512 83
imp 92 1513
imp 1507 1514
all 1515
s 111
+ 1517 0
= 1518 96
imp 1519 83
all 1520
imp 1521 83
+ 1517 20
+ 1523 0
= 1524 119
imp 1525 83
all 1526
imp 1527 83
imp 92 1528
imp 1522 1529
all 1530
all 1531
spec 128 147 237
spec 1532 294 1533
spec 1516 342 1534
spec 1502 230 1535
mp 1491 1536 237
mp 268 1537 237
mp 302 1487 1538
mp 293 296 1539
intro 1540
mp 269 285 1541
mp 249 262 1542
+ 342 0
= 1544 239
imp 1545 83
all 1546
imp 1547 83
imp 1548 83
= 264 8
imp 1550 83
all 1551
imp 1552 83
imp 1553 83
imp 1554 257
spec 184 230 237
spec 1555 232 1556
+ 8 239
s 1558
+ 1559 0
= 1560 1558
imp 1561 83
all 1562
imp 1563 83
+ 0 232
spec 143 1565 237
+ 20 342
+ 1567 0
= 1568 1558
imp 1569 83
all 1570
imp 1571 83
= 1560 1567
imp 1573 83
all 1574
imp 1575 83
+ 20 271
s 1577
+ 1578 0
+ 96 263
= 1579 1580
imp 1581 83
all 1582
imp 1583 83
+ 1580 0
= 1585 8
imp 1586 83
all 1587
imp 1588 83
= 1579 8
imp 1590 83
all 1591
imp 1592 83
imp 1589 1593
imp 1584 1594
+ 111 1
s 1596
+ 96 1597
s 1598
+ 1599 0
= 1600 20
imp 1601 83
all 1602
imp 1603 83
= 1600 8
imp 1605 83
all 1606
imp 1607 83
imp 92 1608
imp 1604 1609
all 1610
s 230
+ 8 1612
s 1565
spec 109 1614 237
spec 1611 1613 1615
spec 1595 1565 1616
+ 1614 1
= 1618 1613
spec 1574 1 237
+ 1559 1
= 1621 0
= 0 1567
= 1567 0
+ 360 354
+ 55 1625
+ 835 1626
+ 834 1625
= 1628 363
+ 199 354
+ 839 1630
= 1631 372
+ 55 1630
+ 842 1633
= 1634 1174
imp 1632 1635
imp 457 1636
+ 383 354
+ 847 1638
= 1639 8
+ 55 1638
+ 850 1641
= 1642 392
imp 1640 1643
imp 457 1644
all 1645
+ 398 354
+ 856 1647
= 1648 8
+ 55 1647
+ 859 1650
= 1651 217
imp 1649 1652
imp 470 1653
all 1654
all 1655
+ 939 478
= 1657 217
imp 938 1658
imp 470 1659
all 1660
all 1661
all 1662
spec 494 834 507
spec 1663 1625 1664
spec 1656 54 1665
spec 1646 363 1666
spec 1637 0 1667
mp 457 1668 513
+ 1 354
= 1670 354
+ 51 354
+ 871 1672
= 1673 459
imp 1671 1674
imp 369 1675
= 1670 8
= 1673 392
imp 1677 1678
imp 369 1679
all 1680
= 1673 217
imp 1677 1682
imp 397 1683
all 1684
all 1685
spec 975 354 976
spec 1686 54 1687
spec 1681 354 1688
spec 1676 8 1689
mp 369 1690 452
spec 6 354 237
mp 1671 1691 1692
mp 1629 1669 1693
= 1612 1626
= 342 0
= 1567 989
imp 1696 1697
imp 987 1698
= 1580 11
imp 539 1700
imp 186 1701
all 1702
spec 1002 1612 1003
spec 1703 835 1704
spec 1699 1626 1705
mp 985 1706 1034
+ 54 230
= 735 0
+ 565 362
+ 361 361
= 1711 1625
+ 370 370
= 1713 1630
+ 574 376
= 1715 1633
imp 1714 1716
imp 457 1717
+ 384 384
= 1719 8
+ 583 389
= 1721 392
imp 1720 1722
imp 457 1723
all 1724
+ 399 399
= 1726 8
+ 593 404
= 1728 217
imp 1727 1729
imp 470 1730
all 1731
all 1732
spec 608 361 609
spec 1733 54 1734
spec 1725 1625 1735
spec 1718 0 1736
mp 457 1737 513
+ 458 458
= 1739 1672
imp 784 1740
imp 616 1741
= 1739 623
imp 790 1743
imp 616 1744
all 1745
= 1739 217
imp 790 1747
imp 628 1748
all 1749
all 1750
spec 640 54 650
spec 1751 1 1752
spec 1746 354 1753
spec 1742 8 1754
mp 616 1755 655
mp 784 1756 813
mp 1712 1738 1757
= 735 663
imp 258 1759
imp 662 1760
= 736 11
imp 817 1762
imp 667 1763
all 1764
spec 673 230 674
spec 1765 565 1766
spec 1761 362 1767
mp 660 1768 699
mp 1282 1769 1474
subst 1709 1710 1626 1758 1770
spec 197 230 237
subst 1696 1708 1626 1771 1772
mp 1695 1707 1773
subst 1624 1627 1172 1694 1774
refl 1613
law 1776
subst 1623 1613 1172 1775 1777
+ 1172 907
+ 363 566
= 1780 363
+ 372 571
= 1782 372
+ 1174 913
= 1784 1174
imp 1783 1785
imp 369 1786
+ 386 580
= 1788 8
+ 1179 920
= 1790 392
imp 1789 1791
imp 369 1792
all 1793
+ 401 590
= 1795 8
+ 1185 928
= 1797 217
imp 1796 1798
imp 397 1799
all 1800
all 1801
+ 935 354
+ 1803 96
= 1804 8
+ 55 1803
+ 1806 417
= 1807 217
imp 1805 1808
imp 397 1809
all 1810
all 1811
all 1812
spec 433 363 446
spec 1813 566 1814
spec 1802 54 1815
spec 1794 363 1816
spec 1787 0 1817
mp 369 1818 452
= 518 354
+ 459 617
= 1821 459
imp 1820 1822
imp 369 1823
= 518 8
= 1821 392
imp 1825 1826
imp 369 1827
all 1828
= 1821 217
imp 1825 1830
imp 397 1831
all 1832
all 1833
+ 354 96
= 1835 8
+ 459 417
= 1837 217
imp 1836 1838
imp 397 1839
all 1840
all 1841
all 1842
spec 433 354 446
spec 1843 1 1844
spec 1834 54 1845
spec 1829 354 1846
spec 1824 8 1847
mp 369 1848 452
mp 1820 1849 521
mp 1781 1819 1850
= 1614 1172
+ 353 372
= 1559 1853
+ 1853 0
= 1621 1855
imp 988 1856
imp 1854 1857
= 1578 8
+ 1578 1
= 1860 11
imp 988 1861
imp 1859 1862
all 1863
= 1599 8
+ 1599 20
= 1866 11
imp 187 1867
imp 1865 1868
all 1869
all 1870
spec 194 1614 237
spec 1871 1 1872
spec 1864 1172 1873
spec 1858 907 1874
= 1559 0
+ 54 1565
+ 54 1558
= 1878 0
+ 55 738
+ 565 1880
+ 55 743
+ 574 1882
= 1883 1174
imp 745 1884
imp 457 1885
+ 55 751
+ 583 1887
= 1888 392
imp 753 1889
imp 457 1890
all 1891
+ 55 760
+ 593 1893
= 1894 217
imp 762 1895
imp 470 1896
all 1897
all 1898
spec 608 738 609
spec 1899 54 1900
spec 1892 363 1901
spec 1886 0 1902
mp 457 1903 513
mp 742 1904 814
= 1565 1880
= 1558 0
= 1878 663
imp 1907 1908
imp 662 1909
= 1577 0
+ 54 1577
= 1912 11
imp 1911 1913
imp 667 1914
all 1915
spec 673 1565 674
spec 1916 565 1917
spec 1910 1880 1918
mp 660 1919 699
+ 567 739
+ 566 738
= 1922 738
+ 571 743
= 1924 743
+ 575 746
= 1926 1882
imp 1925 1927
imp 369 1928
+ 580 751
= 1930 8
+ 584 754
= 1932 392
imp 1931 1933
imp 369 1934
all 1935
+ 590 760
= 1937 8
+ 594 763
= 1939 217
imp 1938 1940
imp 397 1941
all 1942
all 1943
spec 1420 738 1421
spec 1944 54 1945
spec 1936 738 1946
spec 1929 0 1947
mp 369 1948 452
+ 617 785
= 1950 785
imp 457 1951
imp 457 1952
= 1950 392
imp 1340 1954
imp 457 1955
all 1956
= 1950 217
imp 1340 1958
imp 470 1959
all 1960
all 1961
+ 617 478
= 1963 217
imp 968 1964
imp 470 1965
all 1966
all 1967
all 1968
spec 494 1 507
spec 1969 54 1970
spec 1962 54 1971
spec 1957 54 1972
spec 1953 8 1973
mp 457 1974 513
mp 457 1975 513
mp 1923 1949 1976
= 1558 1456
imp 817 1978
imp 1455 1979
= 1577 11
imp 821 1981
imp 40 1982
all 1983
spec 193 232 1464
spec 1984 567 1985
spec 1980 739 1986
mp 659 1987 729
mp 816 1988 1055
subst 1907 1921 1880 1977 1989
mp 1906 1920 1990
subst 1879 1881 1172 1905 1991
spec 197 1565 237
subst 1876 1877 1172 1992 1993
mp 1852 1875 1994
mp 984 1995 1049
subst 1622 1779 1172 1851 1996
subst 1622 1172 1613 1778 1997
mp 1619 1620 1998
intro 1999
mp 1576 1617 2000
= 1585 21
imp 2002 83
all 2003
imp 2004 83
imp 1553 2005
imp 101 2006
+ 207 0
= 2008 96
imp 2009 83
all 2010
imp 2011 83
+ 207 20
+ 2013 0
= 2014 119
imp 2015 83
all 2016
imp 2017 83
imp 92 2018
imp 2012 2019
all 2020
all 2021
spec 128 8 237
spec 2022 0 2023
spec 126 1612 2024
spec 2007 232 2025
imp 187 105
spec 94 8 237
spec 2027 0 2028
refl 0
law 2030
subst 228 0 8 237 2031
mp 88 2029 2032
mp 92 2026 2033
mp 1548 2034 237
mp 1572 2001 2035
mp 1564 1566 2036
intro 2037
mp 1549 1557 2038
mp 244 1543 2039
mp 233 237 2040
intro 2041
intro 2042
mp 236 237 2043
spec 173 0 237
spec 172 8 2045
= 1503 8
imp 2047 83
all 2048
imp 2049 83
imp 2050 83
= 11 96
imp 2052 83
all 2053
imp 2054 83
imp 2051 2055
spec 184 8 237
spec 2056 0 2057
+ 286 8
s 2059
+ 2060 0
= 2061 2059
imp 2062 83
all 2063
imp 2064 83
+ 294 0
spec 143 2066 237
+ 9 130
+ 2068 0
= 2069 2059
imp 2070 83
all 2071
imp 2072 83
= 2061 2068
imp 2074 83
all 2075
imp 2076 83
+ 307 20
s 2078
+ 2079 0
+ 130 550
= 2080 2081
imp 2082 83
all 2083
imp 2084 83
+ 2081 0
= 2086 8
imp 2087 83
all 2088
imp 2089 83
= 2080 8
imp 2091 83
all 2092
imp 2093 83
imp 2090 2094
imp 2085 2095
+ 327 96
s 2097
+ 2098 0
= 2099 20
imp 2100 83
all 2101
imp 2102 83
= 2099 8
imp 2104 83
all 2105
imp 2106 83
imp 92 2107
imp 2103 2108
all 2109
+ 147 9
s 2066
spec 109 2112 237
spec 2110 2111 2113
spec 2096 2066 2114
+ 2112 1
= 2116 2111
spec 2075 1 237
+ 2060 1
= 2119 0
= 0 2068
= 2068 0
+ 362 739
+ 376 746
= 2124 1174
imp 745 2125
imp 369 2126
+ 389 754
= 2128 392
imp 753 2129
imp 369 2130
all 2131
+ 404 763
= 2133 217
imp 762 2134
imp 397 2135
all 2136
all 2137
spec 424 738 447
spec 2138 54 2139
spec 2132 363 2140
spec 2127 0 2141
mp 369 2142 452
mp 742 2143 814
= 9 739
= 130 0
= 2068 540
imp 2146 2147
imp 538 2148
= 550 0
= 2081 11
imp 2150 2151
imp 544 2152
all 2153
spec 557 9 558
spec 2154 362 2155
spec 2149 739 2156
mp 536 2157 733
= 668 0
= 668 663
imp 187 2160
imp 662 2161
= 96 0
= 476 11
imp 2163 2164
imp 667 2165
all 2166
spec 673 8 674
spec 2167 565 2168
spec 2162 835 2169
mp 660 2170 699
mp 985 2171 1034
subst 2159 836 739 891 2172
spec 197 8 237
subst 2146 563 739 2173 2174
mp 2145 2158 2175
subst 2122 2123 1172 2144 2176
refl 2111
law 2178
subst 2121 2111 1172 2177 2179
= 2112 1172
= 2060 1853
= 2119 1855
imp 988 2183
imp 2182 2184
= 2079 8
+ 2079 1
= 2187 11
imp 988 2188
imp 2186 2189
all 2190
= 2098 8
+ 2098 20
= 2193 11
imp 187 2194
imp 2192 2195
all 2196
all 2197
spec 194 2112 237
spec 2198 1 2199
spec 2191 1172 2200
spec 2185 907 2201
= 2060 0
+ 54 2066
+ 54 2059
= 2205 0
= 2066 1880
= 2059 0
= 2205 663
imp 2208 2209
imp 662 2210
= 2078 0
+ 54 2078
= 2213 11
imp 2212 2214
imp 667 2215
all 2216
spec 673 2066 674
spec 2217 565 2218
spec 2211 1880 2219
mp 660 2220 699
+ 739 567
+ 738 566
= 2223 738
+ 743 571
= 2225 743
+ 746 575
= 2227 1882
imp 2226 2228
imp 457 2229
+ 751 580
= 2231 8
+ 754 584
= 2233 392
imp 2232 2234
imp 457 2235
all 2236
+ 760 590
= 2238 8
+ 763 594
= 2240 217
imp 2239 2241
imp 470 2242
all 2243
all 2244
spec 1247 566 1248
spec 2245 54 2246
spec 2237 738 2247
spec 2230 0 2248
mp 457 2249 513
+ 785 617
= 2251 785
imp 369 2252
imp 369 2253
= 2251 392
imp 622 2255
imp 369 2256
all 2257
= 2251 217
imp 622 2259
imp 397 2260
all 2261
all 2262
spec 1273 1 1274
spec 2263 54 2264
spec 2258 54 2265
spec 2254 8 2266
mp 369 2267 452
mp 369 2268 452
mp 2224 2250 2269
= 2059 1286
imp 88 2271
imp 1285 2272
= 2078 11
imp 187 2274
imp 1290 2275
all 2276
spec 1301 0 1302
spec 2277 739 2278
spec 2273 567 2279
mp 1283 2280 1369
mp 659 2281 729
subst 2208 2222 1880 2270 2282
mp 2207 2221 2283
subst 2206 1881 1172 1905 2284
spec 197 2066 237
subst 2203 2204 1172 2285 2286
mp 2181 2202 2287
mp 984 2288 1049
subst 2120 1779 1172 1851 2289
subst 2120 1172 2111 2180 2290
mp 2117 2118 2291
intro 2292
mp 2077 2115 2293
= 2086 1496
imp 2295 83
all 2296
imp 2297 83
imp 2050 2298
imp 1495 2299
spec 1516 9 1534
spec 2300 0 2301
mp 1491 2302 237
mp 166 2303 237
mp 2073 2294 2304
mp 2065 2067 2305
intro 2306
mp 182 2058 2307
mp 158 2046 2308
imp 178 83
spec 184 0 237
spec 183 8 2311
+ 232 20
s 2313
+ 2314 0
= 2315 2313
imp 2316 83
all 2317
imp 2318 83
+ 230 8
spec 143 2320 237
+ 239 9
+ 2322 0
= 2323 2313
imp 2324 83
all 2325
imp 2326 83
= 2315 2322
imp 2328 83
all 2329
imp 2330 83
+ 239 96
s 2332
+ 2333 0
+ 271 130
= 2334 2335
imp 2336 83
all 2337
imp 2338 83
+ 2335 0
= 2340 8
imp 2341 83
all 2342
imp 2343 83
= 2334 8
imp 2345 83
all 2346
imp 2347 83
imp 2344 2348
imp 2339 2349
+ 271 111
s 2351
+ 2352 0
= 2353 20
imp 2354 83
all 2355
imp 2356 83
= 2353 8
imp 2358 83
all 2359
imp 2360 83
imp 92 2361
imp 2357 2362
all 2363
+ 232 147
s 2320
spec 109 2366 237
spec 2364 2365 2367
spec 2350 2320 2368
+ 2366 1
= 2370 2365
spec 2329 1 237
+ 2314 1
= 2373 0
= 0 2322
= 2322 0
= 239 1284
= 2322 1286
imp 562 2378
imp 2377 2379
= 271 8
= 2335 11
imp 2146 2382
imp 2381 2383
all 2384
= 1597 8
+ 1597 20
= 2387 11
imp 187 2388
imp 2386 2389
all 2390
all 2391
spec 194 232 237
spec 2392 147 2393
spec 2385 739 2394
spec 2380 362 2395
mp 816 2396 1055
mp 536 2397 733
subst 2376 1213 1172 1281 2398
refl 2365
law 2400
subst 2375 2365 1172 2399 2401
= 2366 1172
= 2314 1853
= 2373 1855
imp 988 2405
imp 2404 2406
= 2333 8
+ 2333 1
= 2409 11
imp 988 2410
imp 2408 2411
all 2412
= 2352 8
+ 2352 20
= 2415 11
imp 187 2416
imp 2414 2417
all 2418
all 2419
spec 194 2366 237
spec 2420 1 2421
spec 2413 1172 2422
spec 2407 907 2423
= 2314 0
+ 54 2320
+ 54 2313
= 2427 0
= 2320 1880
= 2313 0
= 2427 663
imp 2430 2431
imp 662 2432
= 2332 0
+ 54 2332
= 2435 11
imp 2434 2436
imp 667 2437
all 2438
spec 673 2320 674
spec 2439 565 2440
spec 2433 1880 2441
mp 660 2442 699
+ 362 835
+ 376 842
= 2445 1882
imp 841 2446
imp 369 2447
+ 389 850
= 2449 392
imp 849 2450
imp 369 2451
all 2452
+ 404 859
= 2454 217
imp 858 2455
imp 397 2456
all 2457
all 2458
spec 424 834 447
spec 2459 54 2460
spec 2453 738 2461
spec 2448 0 2462
mp 369 2463 452
mp 838 2464 890
= 232 537
= 2313 540
imp 187 2467
imp 2466 2468
= 239 8
= 2332 11
imp 2163 2471
imp 2470 2472
all 2473
+ 271 20
= 2475 11
imp 187 2476
imp 2381 2477
all 2478
all 2479
spec 194 230 237
spec 2480 8 2481
spec 2474 362 2482
spec 2469 835 2483
mp 1282 2484 1474
mp 985 2485 1034
subst 2430 2444 1880 2465 2486
mp 2429 2443 2487
subst 2428 1881 1172 1905 2488
spec 197 2320 237
subst 2425 2426 1172 2489 2490
mp 2403 2424 2491
mp 984 2492 1049
subst 2374 1779 1172 1851 2493
subst 2374 1172 2365 2402 2494
mp 2371 2372 2495
intro 2496
mp 2331 2369 2497
+ 271 0
= 2499 239
imp 2500 83
all 2501
imp 2502 83
+ 239 8
= 2340 2504
imp 2505 83
all 2506
imp 2507 83
imp 166 2508
imp 2503 2509
+ 1597 0
= 2511 271
imp 2512 83
all 2513
imp 2514 83
+ 2387 0
+ 271 8
= 2516 2517
imp 2518 83
all 2519
imp 2520 83
imp 92 2521
imp 2515 2522
all 2523
+ 207 1
s 2525
+ 2526 0
= 2527 96
imp 2528 83
all 2529
imp 2530 83
+ 2526 20
+ 2532 0
= 2533 119
imp 2534 83
all 2535
imp 2536 83
imp 92 2537
imp 2531 2538
all 2539
all 2540
spec 128 232 237
spec 2541 230 2542
spec 2524 147 2543
spec 2510 8 2544
= 232 230
= 2499 8
imp 2547 83
all 2548
imp 2549 83
imp 817 2550
spec 94 232 237
spec 2551 230 2552
= 0 232
refl 230
law 2555
subst 2554 230 232 237 2556
mp 2546 2553 2557
mp 244 2545 2558
mp 178 2559 237
mp 2327 2498 2560
mp 2319 2321 2561
intro 2562
mp 2310 2312 2563
mp 92 2309 2564
mp 228 237 2565
intro 2566
intro 2567
mp 235 2044 2568
intro 2569
intro 2570
gen 2571
gen 2572
intro 2573
v n7
* 2575 8
+ 2576 207
* 206 8
+ 2578 111
+ 2577 2579
= 2580 0
* 208 0
+ 2582 210
+ 2575 206
* 2584 8
+ 207 111
+ 2585 2586
= 2587 0
+ 70 210
* 96 8
+ 2590 2586
+ 2590 0
= 2591 2592
refl 2589
law 2594
subst 2593 210 8 237 2595
+ 64 2586
= 2587 2597
refl 2583
law 2599
subst 2598 208 20 237 2600
subst 2588 2589 217 2596 2601
* 0 207
* 0 206
+ 96 111
+ 2604 2605
+ 2603 2606
= 0 2587
+ 2603 2604
+ 2609 2605
* 8 206
* 8 2575
+ 2611 2612
+ 2613 0
+ 2612 0
+ 2611 2615
= 2614 2616
* 20 2575
+ 2618 8
+ 2619 0
+ 2618 11
= 2620 2621
all 2622
spec 26 2603 237
spec 2623 2604 2624
spec 2617 2605 2625
+ 2609 210
+ 2613 2586
= 2628 2614
+ 0 207
= 2008 2630
spec 18 111 237
spec 2631 96 2632
refl 2627
law 2634
subst 2629 210 2605 2633 2635
+ 0 2586
= 2587 2637
= 2585 0
+ 207 206
* 2640 0
+ 206 2575
* 2642 8
= 2643 0
+ 214 212
+ 2578 2576
= 2646 0
+ 2603 212
+ 2611 2576
+ 2611 0
= 2649 2650
* 2575 0
* 0 2575
= 2652 2653
spec 66 206 237
spec 2654 0 2655
refl 2648
law 2657
subst 2651 212 2604 2656 2658
+ 0 2576
= 2646 2660
= 212 2604
spec 66 207 237
spec 2662 0 2663
refl 2645
law 2665
subst 2661 214 2603 2664 2666
subst 2647 2648 2609 2659 2667
* 2642 0
+ 212 2652
= 2669 2670
+ 2575 8
* 2672 0
+ 2652 59
= 2673 2674
all 2675
spec 80 207 237
spec 2676 206 2677
spec 2671 0 2678
subst 2644 2645 2609 2668 2679
= 2585 64
+ 2575 0
+ 0 2575
= 2682 2683
spec 18 206 237
spec 2684 207 2685
refl 2582
law 2687
subst 2681 208 2640 2686 2688
subst 2639 2641 2609 2680 2689
subst 2638 2582 2609 2690 2600
subst 2588 2627 2610 2636 2691
subst 2588 2610 2607 2626 2692
subst 2608 2583 2607 2693 2600
+ 2604 111
+ 2603 96
+ 2695 2696
+ 2612 207
+ 2611 111
+ 2698 2699
= 2700 0
+ 2603 2605
+ 2604 2702
+ 2612 2650
= 2704 2616
v n8
* 20 2706
+ 2707 11
+ 2707 0
+ 8 2709
= 2708 2710
all 2711
spec 37 2604 237
spec 2712 2603 2713
spec 2705 2605 2714
+ 111 2696
+ 2604 2716
+ 207 2699
+ 2612 2718
= 2719 2615
= 2718 0
+ 2603 210
+ 2611 2586
= 2723 2650
refl 2722
law 2725
subst 2724 210 2605 2633 2726
+ 207 2650
+ 2611 2008
= 2728 2729
+ 206 11
+ 206 0
+ 8 2732
= 2731 2733
all 2734
spec 37 111 237
spec 2735 2603 2736
spec 2730 96 2737
subst 2721 2722 2702 2727 2738
refl 2717
law 2740
subst 2720 2716 2702 2739 2741
+ 2698 0
+ 2612 2008
= 2743 2744
+ 2707 8
+ 2746 0
= 2747 2708
all 2748
spec 26 2604 237
spec 2749 111 2750
spec 2745 2696 2751
subst 2701 2717 2703 2742 2752
subst 2701 2703 2607 2715 2753
+ 2695 215
+ 2698 2579
= 2756 2743
+ 0 111
= 2579 2758
refl 215
law 2760
subst 2759 214 2603 2664 2761
refl 2755
law 2763
subst 2757 215 2696 2762 2764
+ 0 2579
= 2580 2766
= 2577 2630
refl 213
law 2769
subst 2768 212 2604 2656 2770
refl 216
law 2772
subst 2767 213 2695 2771 2773
subst 2581 2755 2697 2765 2774
subst 2581 2697 2607 2754 2775
subst 2581 2607 2583 2694 2776
subst 2581 2583 217 2602 2777
intro 2778
intro 2779
gen 2780
gen 2781
gen 2782
gen 2783
gen 2784
gen 2785
gen 2786
mp 227 2574 2787
intro 2788
+ 383 8
= 0 2790
= 2790 0
spec 6 0 237
= 2790 16
spec 52 20 237
refl 200
law 2796
subst 2794 199 1 2795 2797
subst 2792 5 0 2793 2798
subst 2791 200 0 2799 2797
subst 187 0 200 2800 237
intro 2801
gen 2802
gen 2803
gen 2804
mp 205 2789 2805
intro 2806
spec 18 0 237
spec 17 54 2808
= 0 294
= 294 0
= 232 147
subst 2812 2 0 705 2556
addS 0 1
law 2814
subst 2811 230 147 2813 2815
refl 528
law 2817
subst 2810 528 147 2816 2818
subst 562 528 196 2809 2819
gen 2820
mp 198 2807 2821
intro 2822
= 210 0
+ 8 20
+ 20 96
= 2826 28
refl 2825
law 2828
subst 2827 20 0 237 2829
+ 0 96
= 210 2831
refl 188
law 2833
subst 2832 96 8 237 2834
subst 2824 2825 11 2830 2835
intro 2836
intro 2837
gen 2838
gen 2839
gen 2840
gen 2841
mp 195 2823 2842
intro 2843
imp 158 83
spec 180 0 237
spec 179 8 2846
mp 2845 2847 237
mp 166 237 2848
intro 2849
dne 2850
intro 2851
gen 2852
gen 2853
mp 185 2844 2854
intro 2855
spec 169 0 237
spec 168 8 2857
imp 105 83
imp 2859 2055
spec 160 8 237
spec 2860 0 2861
mp 154 2862 237
mp 158 2858 2863
mp 92 237 2033
intro 2865
mp 229 2864 2866
intro 2867
gen 2868
gen 2869
mp 181 2856 2870
intro 2871
= 131 20
imp 2873 83
all 2874
imp 2875 83
spec 143 8 237
= 1503 20
imp 2878 83
all 2879
imp 2880 83
imp 92 2050
imp 2881 2882
= 1518 20
imp 2884 83
all 2885
imp 2886 83
= 1518 8
imp 2888 83
all 2889
imp 2890 83
imp 92 2891
imp 2887 2892
all 2893
spec 109 9 237
spec 2894 0 2895
spec 2883 8 2896
imp 187 83
imp 2898 2050
imp 105 2899
spec 169 8 237
spec 2900 0 2901
mp 92 2902 237
mp 162 2903 237
mp 166 2897 2904
mp 158 2905 237
mp 2876 2877 2906
intro 2907
dne 2908
intro 2909
intro 2910
gen 2911
gen 2912
mp 174 2872 2913
intro 2914
spec 152 0 237
mp 146 2916 237
spec 1520 0 237
+ 1517 8
= 2919 0
= 0 96
= 0 117
refl 119
law 2923
subst 2922 119 20 237 2924
refl 20
law 2926
subst 2921 20 119 2925 2927
= 2919 112
= 0 20
refl 8
law 2931
subst 2930 8 147 237 2932
+ 54 2831
+ 96 147
+ 111 9
= 0 2936
= 2936 0
+ 96 196
+ 111 563
= 2940 0
+ 54 97
+ 111 8
+ 54 2943
= 2944 196
= 112 2758
spec 18 96 237
spec 2946 0 2947
refl 2942
law 2949
subst 2945 97 2831 2948 2950
+ 111 196
+ 54 112
= 2952 2953
+ 207 11
+ 8 2008
= 2955 2956
all 2957
spec 37 96 237
spec 2958 54 2959
spec 2954 0 2960
subst 2941 2942 2934 2951 2961
= 2936 112
refl 2935
law 2964
subst 2963 147 196 2820 2965
subst 2938 2939 2934 2962 2966
subst 2937 2935 2934 2967 2965
+ 476 0
+ 54 111
+ 2970 8
= 2971 0
+ 2970 0
= 2973 2953
+ 563 0
+ 54 11
= 2975 2976
all 2977
spec 26 54 237
spec 2978 96 2979
spec 2974 0 2980
subst 2972 2942 2934 2951 2981
= 2919 16
= 1517 0
spec 2946 54 2947
= 0 327
= 327 0
= 1597 147
add0 96
law 2989
refl 271
law 2991
subst 2988 270 96 2990 2992
addS 96 1
law 2994
subst 2987 271 550 2993 2995
refl 307
law 2997
subst 2986 307 550 2996 2998
subst 2984 307 476 2985 2999
refl 1503
law 3001
subst 2983 550 476 3000 3002
subst 2920 2969 2934 2982 3003
subst 2920 2934 2935 2968 3004
subst 2929 147 8 2933 3005
subst 2920 119 20 2928 3006
mp 2878 2918 3007
intro 3008
mp 1522 237 3009
intro 3010
gen 3011
mp 150 2917 3012
intro 3013
dne 3014
mp 2881 237 3015
intro 3016
= 96 97
subst 228 0 1 237 2031
= 0 270
add0 20
law 3021
refl 238
law 3023
subst 3020 238 20 3022 3024
subst 3018 1 0 3019 3025
subst 2163 28 8 237 3026
mp 40 237 3027
intro 3028
dne 3029
mp 2881 237 3030
intro 3031
mp 146 3017 3032
intro 3033
dne 3034
mp 2881 237 3035
intro 3036
gen 3037
mp 91 237 3038
intro 3039
dne 3040
intro 3041
intro 3042
gen 3043
gen 3044
mp 170 2915 3045
intro 3046
= 11 130
imp 3048 83
all 3049
imp 3050 83
imp 182 3051
all 3052
imp 160 3053
all 3054
imp 86 83
= 11 1
imp 3057 83
all 3058
imp 3059 83
imp 3056 3060
all 3061
ind 160
spec 86 0 237
mp 86 237 3064
intro 3065
dne 3066
intro 3067
gen 3068
mp 3062 3063 3069
= 28 550
imp 3071 83
all 3072
imp 3073 83
= 11 1517
imp 3075 83
all 3076
imp 3077 83
spec 137 0 237
spec 136 20 3079
= 112 8
imp 3081 83
all 3082
imp 3083 83
imp 3084 83
= 11 111
imp 3086 83
all 3087
imp 3088 83
imp 3085 3089
spec 3090 0 237
= 1518 9
imp 3092 83
all 3093
imp 3094 83
imp 3084 3095
spec 137 20 237
spec 3096 0 3097
mp 105 3098 237
subst 2891 147 8 2933 3099
mp 2881 237 3100
intro 3101
mp 2859 3091 3102
mp 2055 3080 3103
subst 3078 147 8 2933 3104
mp 3074 237 3105
intro 3106
gen 3107
mp 150 2917 3108
intro 3109
dne 3110
mp 3051 237 3111
intro 3112
= 11 550
imp 3114 83
all 3115
imp 3116 83
spec 86 9 237
subst 3117 1 0 3019 3118
mp 3051 237 3119
intro 3120
mp 146 3113 3121
intro 3122
dne 3123
intro 3124
gen 3125
intro 3126
gen 3127
mp 3055 3070 3128
mp 161 3047 3129
intro 3130
= 147 1
imp 3132 83
= 9 147
imp 3134 83
all 3135
imp 3136 83
imp 3133 3137
imp 152 3138
all 3139
imp 1041 83
= 1 147
imp 3142 83
all 3143
imp 3144 83
imp 3141 3145
ind 152
mp 1041 237 1047
intro 3148
dne 3149
intro 3150
mp 3146 3147 3151
= 147 147
spec 3135 0 237
refl 147
law 3155
mp 3153 3154 3156
intro 3157
intro 3158
intro 3159
gen 3160
mp 3140 3152 3161
mp 153 3131 3162
intro 3163
nz 0
law 3165
+ 8 147
= 3167 231
+ 0 9
= 3169 2
= 9 1
imp 3170 3171
+ 0 130
= 3173 16
imp 3174 544
all 3175
spec 49 147 237
spec 3176 1 3177
spec 3172 8 3178
+ 20 9
= 3180 0
+ 130 8
= 3182 0
= 0 238
refl 231
law 3185
subst 3184 231 8 1016 3186
subst 3183 8 231 3187 237
+ 54 16
= 0 3182
+ 668 8
= 3191 0
+ 54 21
= 3193 196
= 28 45
spec 18 8 237
spec 3195 0 3196
refl 2976
law 3198
subst 3194 11 16 3197 3199
+ 668 0
+ 54 28
= 3201 3202
spec 2978 8 2979
spec 3203 0 3204
subst 3192 2976 3189 3200 3205
= 3182 16
spec 3195 54 3196
= 0 286
= 239 147
refl 232
law 3211
subst 3210 231 8 1016 3212
addS 8 1
law 3214
subst 1306 232 9 3213 3215
refl 294
law 3217
subst 3209 294 9 3216 3218
subst 2146 294 563 3208 3219
refl 10
law 3221
subst 3207 9 563 3220 3222
subst 3183 2975 3189 3206 3223
subst 3190 10 3189 3224 3222
+ 8 196
+ 20 563
= 3227 0
+ 20 196
= 3229 3202
+ 96 11
+ 8 97
= 3231 3232
all 3233
spec 37 8 237
spec 3234 54 3235
spec 3230 0 3236
subst 3228 2976 3189 3200 3237
= 3180 28
refl 3167
law 3240
subst 3239 147 196 2820 3241
subst 3181 3226 3189 3238 3242
subst 3181 3189 10 3225 3243
subst 3181 10 231 3188 3244
mp 3168 3179 3245
mp 3132 3166 3246
mp 83 237 3247
intro 3248
gen 3249
mp 141 237 3250
intro 3251
dne 3252
intro 3253
gen 3254
mp 144 3164 3255
intro 3256
= 1503 130
imp 3258 83
all 3259
imp 3260 83
spec 3259 0 237
+ 550 8
= 3263 147
= 0 119
refl 28
law 3266
subst 3265 28 8 237 3267
subst 2930 8 28 3268 2932
= 3263 0
+ 54 45
s 28
s 119
= 0 3273
= 3273 0
+ 45 54
+ 8 96
+ 3277 54
= 3278 0
+ 0 668
= 3226 2976
spec 37 0 237
spec 36 54 3282
spec 3281 20 3283
+ 0 286
+ 8 307
= 3286 11
= 97 2831
spec 18 20 237
spec 3288 54 3289
refl 3285
law 3291
subst 3287 286 668 3290 3292
+ 3277 0
= 3294 3232
spec 26 0 237
spec 25 20 3296
spec 3295 54 3297
subst 3279 3285 3280 3293 3298
subst 3279 3280 3271 3284 3299
s 45
= 0 3278
+ 45 1
s 3303
+ 3277 1
s 3305
= 3306 147
add0 45
law 3308
refl 3304
law 3310
subst 3307 3303 45 3309 3311
addS 45 1
law 3313
subst 3279 3304 3301 3312 3314
refl 3276
law 3316
subst 3302 3276 3301 3315 3317
= 3273 147
spec 3288 0 3289
refl 3272
law 3321
subst 3319 28 45 3320 3322
subst 3275 3301 3276 3318 3323
subst 3275 3276 3271 3300 3324
subst 3274 3272 3271 3325 3322
+ 476 8
= 3327 0
+ 54 119
= 3329 196
refl 3202
law 3331
subst 3330 28 45 3320 3332
= 2969 2942
spec 2978 20 2979
spec 3334 0 3335
subst 3328 3202 3271 3333 3336
= 3263 16
= 0 307
= 307 0
= 271 147
refl 239
law 3342
subst 3341 238 20 3022 3343
addS 20 1
law 3345
subst 3340 239 130 3344 3346
refl 286
law 3348
subst 3339 286 130 3347 3349
subst 2150 286 668 3290 3350
refl 131
law 3352
subst 3338 130 668 3351 3353
subst 3270 3201 3271 3337 3354
subst 3270 3271 3272 3326 3355
subst 3264 28 8 3269 3356
mp 132 3262 3357
intro 3358
mp 3261 237 3359
intro 3360
gen 3361
mp 91 237 3362
intro 3363
dne 3364
intro 3365
gen 3366
gen 3367
mp 138 3257 3368
intro 3369
+ 207 96
+ 3371 0
= 3372 117
imp 3373 83
all 3374
imp 3375 83
+ 206 111
+ 3377 0
= 3378 3371
imp 3379 83
all 3380
imp 3381 83
+ 3371 11
= 3383 117
spec 3380 11 237
+ 3377 21
= 3386 2831
+ 207 8
= 0 207
+ 206 20
= 0 3390
refl 3388
law 3392
subst 3391 3388 111 237 3393
refl 111
law 3395
subst 3389 111 3388 3394 3396
+ 3390 0
= 3386 3398
= 0 2943
refl 97
law 3401
subst 3400 97 20 237 3402
subst 2921 20 97 3403 2927
= 3386 0
+ 96 207
+ 8 3406
+ 0 3407
+ 3388 97
+ 3390 2943
= 0 3410
= 3410 0
+ 8 207
+ 3413 2831
+ 20 206
+ 8 111
+ 3415 3416
= 3417 0
+ 0 3406
+ 8 3419
spec 3234 0 3235
spec 35 3406 3421
+ 207 2831
+ 8 3423
+ 206 3416
+ 20 3425
= 3426 28
= 3425 0
+ 0 3371
+ 8 3377
= 3430 11
+ 0 206
= 2732 3432
spec 18 207 237
spec 3433 96 3434
refl 3429
law 3436
subst 3431 3371 3406 3435 3437
+ 2575 11
+ 8 2682
= 3439 3440
all 3441
spec 37 207 237
spec 3442 0 3443
spec 2734 96 3444
subst 3428 3429 3419 3438 3445
refl 3424
law 3447
subst 3427 3423 3419 3446 3448
+ 3415 0
+ 20 2732
= 3450 3451
+ 119 0
= 3453 3231
all 3454
spec 26 8 237
spec 3455 207 3456
spec 3452 2831 3457
subst 3418 3424 3420 3449 3458
subst 3418 3420 3408 3422 3459
+ 3413 97
+ 3415 2943
= 3462 3450
refl 3461
law 3464
subst 3463 97 2831 2948 3465
+ 0 2943
= 3410 3467
spec 3433 8 3434
refl 3409
law 3470
subst 3468 3388 3413 3469 3471
subst 3412 3461 3414 3466 3472
subst 3412 3414 3408 3460 3473
subst 3411 3409 3408 3474 3471
+ 3406 16
+ 111 206
+ 3477 2825
= 3478 0
+ 0 3413
+ 96 3480
+ 8 3415
+ 111 3482
= 3483 0
+ 96 3413
+ 0 3485
+ 111 3415
+ 8 3487
= 3488 11
+ 111 28
+ 20 112
= 3490 3491
spec 2958 8 2959
spec 3492 207 3493
refl 3486
law 3495
subst 3489 3485 3407 3494 3496
+ 111 11
+ 8 112
= 3498 3499
spec 2958 0 2959
spec 3500 3413 3501
subst 3484 3486 3408 3497 3502
+ 207 16
+ 96 3504
+ 206 2825
+ 111 3506
= 3507 112
= 3506 0
+ 0 3388
+ 8 3390
= 3511 11
refl 3510
law 3513
subst 3512 3388 3413 3469 3514
spec 2734 8 3444
subst 3509 3510 3480 3515 3516
refl 3505
law 3518
subst 3508 3504 3480 3517 3519
+ 3477 0
+ 111 2732
= 3521 3522
+ 3388 0
= 3524 2955
all 3525
spec 26 96 237
spec 3526 207 3527
spec 3523 16 3528
subst 3479 3505 3481 3520 3529
subst 3479 3481 3408 3503 3530
+ 3406 11
+ 3477 21
= 3533 3521
refl 3532
law 3535
subst 3534 11 16 3197 3536
+ 0 21
= 3386 3538
refl 3383
law 3540
subst 3539 3371 3406 3435 3541
subst 3405 3532 3476 3537 3542
subst 3405 3476 3408 3531 3543
subst 3405 3408 3409 3475 3544
subst 3399 97 20 3404 3545
subst 3387 3388 111 3397 3546
mp 3384 3385 3547
intro 3548
mp 3382 237 3549
intro 3550
gen 3551
mp 100 237 3552
intro 3553
dne 3554
mp 3376 237 3555
intro 3556
gen 3557
mp 115 237 3558
intro 3559
dne 3560
intro 3561
intro 3562
gen 3563
gen 3564
gen 3565
gen 3566
mp 129 3370 3567
intro 3568
= 112 20
imp 3570 83
all 3571
imp 3572 83
= 3498 20
spec 2010 11 237
+ 207 21
= 3576 0
= 3576 16
= 0 111
= 0 2013
refl 2943
law 3581
subst 3580 2943 96 237 3582
refl 96
law 3584
subst 3579 96 2943 3583 3585
+ 0 3416
+ 2943 0
+ 2013 8
= 0 3589
= 3589 0
+ 3416 0
+ 20 207
+ 3593 8
= 3594 0
+ 8 2758
spec 35 111 3421
+ 20 3388
= 3598 28
spec 2631 0 2632
refl 3499
law 3601
subst 3599 112 2758 3600 3602
+ 3593 0
+ 20 2008
= 3604 3605
spec 3455 111 3456
spec 3606 0 3607
subst 3595 3499 3596 3603 3608
subst 3595 3596 3587 3597 3609
= 3589 16
spec 2631 8 2632
refl 3588
law 3613
subst 3611 2943 3416 3612 3614
subst 3591 3592 3587 3610 3615
subst 3590 3588 3587 3616 3614
+ 111 16
+ 207 2825
= 3619 0
+ 8 2013
= 3621 11
refl 3467
law 3623
subst 3622 2943 3416 3612 3624
spec 2735 0 2736
spec 2957 8 3626
subst 3620 3467 3587 3625 3627
= 3576 2008
refl 3498
law 3630
subst 3629 11 16 3197 3631
subst 3577 3618 3587 3628 3632
subst 3577 3587 3588 3617 3633
subst 3578 2943 96 3586 3634
subst 3577 97 20 3404 3635
mp 3574 3575 3636
intro 3637
mp 2012 237 3638
intro 3639
gen 3640
mp 100 237 3641
intro 3642
dne 3643
mp 3573 237 3644
intro 3645
gen 3646
mp 100 237 3647
intro 3648
dne 3649
intro 3650
intro 3651
gen 3652
gen 3653
gen 3654
mp 110 3569 3655
intro 3656
spec 90 1 237
subst 893 8 0 237 1016
mp 1374 3658 3659
intro 3660
intro 3661
gen 3662
gen 3663
mp 95 3657 3664
intro 3665
spec 84 0 237
mp 6 3667 2793
intro 3668
gen 3669
mp 87 3666 3670
intro 3671
* 188 8
= 3673 0
* 0 21
* 8 188
= 3676 0
* 0 20
+ 3678 64
* 8 96
* 8 20
+ 3680 3681
= 3682 0
+ 70 64
+ 2590 3681
= 3685 2592
spec 66 0 237
spec 65 8 3687
refl 3684
law 3689
subst 3686 64 59 3688 3690
+ 0 3681
= 3682 3692
spec 65 20 3687
refl 3679
law 3695
subst 3693 3678 70 3694 3696
subst 3683 3684 77 3691 3697
* 8 97
+ 3680 59
= 3699 3700
spec 74 0 237
spec 73 20 3702
spec 3701 8 3703
subst 3677 3679 77 3698 3704
* 188 0
* 0 188
= 3706 3707
spec 66 21 237
spec 3708 0 3709
subst 3674 3675 77 3705 3710
gen 3711
gen 3712
gen 3713
mp 81 3672 3714
intro 3715
* 20 3167
* 20 147
+ 69 3718
= 3717 3719
imp 72 3720
all 3721
* 8 2
* 8 1
+ 59 3724
= 3723 3725
ind 72
* 20 231
= 3728 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3732 3733
* 20 1
= 0 3735
mul0 8
law 3737
refl 3724
law 3739
subst 3736 3724 1 3738 3740
refl 3731
law 3742
subst 3734 1 3724 3741 3743
= 0 3732
add0 59
law 3746
subst 3745 3731 59 3747 3743
subst 3730 3731 3725 3744 3748
= 3728 70
refl 3723
law 3751
subst 3750 2 0 705 3752
subst 3729 59 3725 3749 3753
mp 3726 3727 3754
* 96 3180
= 3756 0
* 20 12
s 21
* 96 3759
= 3760 0
+ 68 20
* 96 21
+ 3763 96
= 3764 0
+ 71 20
* 96 20
+ 3767 2590
+ 3768 96
= 3769 0
+ 70 20
+ 69 3771
+ 2590 96
+ 3767 3773
+ 3767 0
= 3774 3775
* 96 9
= 0 3777
mulS 20 0
law 3779
refl 3718
law 3781
subst 3778 3718 3771 3780 3782
refl 3772
law 3784
subst 3776 3771 3718 3783 3785
+ 3768 0
+ 3767 2592
= 3787 3788
* 111 96
+ 3790 8
+ 3791 0
+ 3790 11
= 3792 3793
all 3794
spec 26 69 237
spec 3795 70 3796
spec 3789 20 3797
subst 3770 3772 3719 3786 3798
= 3764 2831
refl 3762
law 3801
subst 3800 68 71 237 3802
subst 3765 3766 3719 3799 3803
mulS 20 11
law 3805
subst 3761 3762 3719 3804 3806
* 96 0
= 3756 3808
addS 8 0
law 3810
refl 3717
law 3812
subst 3809 3167 12 3811 3813
subst 3757 3758 3719 3807 3814
intro 3815
gen 3816
mp 3722 3755 3817
gen 3818
gen 3819
mp 75 3716 3820
intro 3821
* 8 147
* 147 8
= 3823 3824
imp 65 3825
all 3826
* 0 1
= 3828 51
ind 65
= 3724 0
= 0 360
refl 51
law 3833
subst 3832 51 1 1028 3834
mul0 0
law 3836
subst 3831 1 51 3835 3837
mp 3829 3830 3838
* 20 9
= 3840 0
+ 59 8
+ 69 20
= 3843 0
+ 64 8
* 9 20
= 0 3846
spec 62 0 237
spec 61 8 3848
refl 3824
law 3850
subst 3847 3824 3845 3849 3851
= 3843 45
refl 3842
law 3854
subst 3853 59 64 237 3855
subst 3844 3845 3824 3852 3856
mulS 8 0
law 3858
subst 3841 3842 3824 3857 3859
intro 3860
gen 3861
mp 3827 3839 3862
gen 3863
mp 67 3822 3864
intro 3865
* 9 147
+ 3823 147
= 3867 3868
imp 61 3869
all 3870
* 147 1
+ 3828 1
= 3872 3873
ind 61
* 9 1
= 3876 0
+ 3724 1
= 0 3878
add0 3828
law 3880
refl 3873
law 3882
subst 3879 3873 3828 3881 3883
= 0 3724
refl 3828
law 3886
subst 3885 3828 1 3837 3887
subst 988 3828 3873 3884 3888
mul0 147
law 3890
subst 3877 1 3873 3889 3891
mp 3874 3875 3892
* 130 9
= 3894 0
+ 58 9
* 130 8
+ 3897 130
= 3898 0
+ 60 9
+ 69 8
+ 3901 130
= 3902 0
+ 60 8
s 3904
+ 3901 20
s 3906
= 3907 0
+ 3842 0
s 3909
+ 3843 8
s 3911
= 3912 0
+ 3842 147
+ 3843 9
= 3915 3169
= 0 3840
refl 3823
law 3918
subst 3917 3823 3842 3859 3919
refl 3914
law 3921
subst 3916 3842 3823 3920 3922
= 0 3915
addS 3842 0
law 3925
subst 3924 3914 3910 3926 3922
subst 3913 3914 3868 3923 3927
= 3907 147
+ 3901 0
+ 3733 8
= 3930 3931
+ 3767 8
+ 3933 0
+ 3775 8
= 3934 3935
all 3936
spec 32 59 237
spec 3937 0 3938
spec 3932 8 3939
refl 3905
law 3941
subst 3929 3904 3909 3940 3942
subst 3908 3910 3868 3928 3943
addS 60 8
law 3945
subst 3903 3905 3868 3944 3946
= 3898 3173
refl 3896
law 3949
subst 3948 58 60 237 3950
subst 3899 3900 3868 3947 3951
mulS 9 0
law 3953
subst 3895 3896 3868 3952 3954
intro 3955
gen 3956
mp 3871 3893 3957
gen 3958
mp 63 3866 3959
intro 3960
* 54 147
= 3962 147
imp 56 3963
all 3964
* 54 1
= 3966 1
ind 56
mul0 54
law 3969
mp 3967 3968 3970
* 54 9
= 3972 0
= 738 0
s 871
s 834
= 3976 0
s 55
s 353
= 3979 147
refl 3978
law 3981
subst 3980 55 0 237 3982
= 3976 147
add0 55
law 3985
refl 3975
law 3987
subst 3984 871 55 3986 3988
subst 3977 3978 147 3983 3989
addS 55 1
law 3991
subst 3974 3975 147 3990 3992
mulS 54 0
law 3994
subst 3973 785 147 3993 3995
intro 3996
gen 3997
mp 3965 3971 3998
mp 57 3961 3999
intro 4000
* 1 147
= 4002 1
imp 52 4003
all 4004
* 1 1
= 4006 1
ind 52
mul0 1
law 4009
mp 4007 4008 4010
* 1 9
= 4012 0
= 566 0
add0 51
law 4015
subst 4014 51 1 237 4016
mulS 1 0
law 4018
subst 4013 617 1 4017 4019
intro 4020
gen 4021
mp 4005 4011 4022
mp 53 4001 4023
intro 4024
= 97 28
= 96 20
imp 4026 4027
= 112 11
imp 4029 997
all 4030
spec 43 20 237
spec 4031 8 4032
spec 4028 0 4033
= 119 0
= 3277 0
spec 17 8 2808
subst 4036 16 11 4037 237
subst 4035 45 11 4038 3320
mp 39 4034 4039
intro 4040
gen 4041
gen 4042
gen 4043
mp 50 4025 4044
intro 4045
+ 20 147
= 4047 3167
imp 4048 40
imp 41 4049
all 4050
= 231 2
imp 4052 88
ind 41
subst 893 2 0 705 237
subst 187 231 0 4055 3187
intro 4056
mp 4053 4054 4057
= 3272 12
inj 28 11
law 4060
+ 96 9
= 4062 0
subst 4063 3167 12 3811 237
= 0 4062
addS 20 0
law 4066
refl 4047
law 4068
subst 4065 4047 3272 4067 4069
subst 3275 4047 12 4064 4070
mp 4059 4061 4071
mp 39 237 4072
intro 4073
intro 4074
gen 4075
mp 4051 4058 4076
gen 4077
gen 4078
mp 44 4046 4079
intro 4080
+ 96 21
= 4082 0
+ 188 8
= 4084 0
+ 2825 0
+ 2826 0
+ 20 97
= 4087 4088
spec 3455 20 3456
spec 4089 0 4090
= 4084 16
spec 3288 8 3289
refl 22
law 4094
subst 4092 21 2825 4093 4095
subst 4085 4086 34 4091 4096
= 0 4084
+ 188 0
+ 96 28
= 4099 4100
= 3588 3498
all 4102
spec 26 20 237
spec 4103 8 4104
spec 4101 0 4105
subst 4098 22 23 4106 4095
subst 4083 22 34 4097 4107
gen 4108
gen 4109
gen 4110
mp 38 4081 4111
intro 4112
+ 20 16
+ 119 20
= 0 4115
spec 4103 0 4104
spec 3454 8 4117
refl 29
law 4119
subst 4116 29 4114 4118 4120
= 4082 97
refl 23
law 4123
subst 4122 11 16 3197 4124
subst 4083 4114 29 4121 4125
subst 4085 23 29 4126 4106
gen 4127
gen 4128
gen 4129
mp 33 4113 4130
intro 4131
+ 21 147
+ 20 3167
= 4133 4134
imp 24 4135
all 4136
+ 11 1
+ 8 2
= 4138 4139
ind 24
+ 21 1
= 4142 0
= 21 28
= 0 231
refl 2
law 4146
subst 4145 2 0 705 4147
refl 11
law 4149
subst 4144 0 2 4148 4150
add0 11
law 4152
subst 4143 11 4139 4151 4153
mp 4140 4141 4154
+ 188 9
= 4156 0
s 22
s 4084
= 4159 0
s 23
s 4082
= 4162 0
+ 20 12
+ 96 3759
= 4165 97
= 0 3180
subst 4167 3167 12 3811 3241
refl 4164
law 4169
subst 4166 12 3167 4168 4170
= 0 4165
addS 20 11
law 4173
subst 4172 4164 4161 4174 4170
subst 4163 4164 4134 4171 4175
= 4159 147
refl 4158
law 4178
subst 4177 22 23 237 4179
subst 4160 4161 4134 4176 4180
addS 21 0
law 4182
subst 4157 4158 4134 4181 4183
intro 4184
gen 4185
mp 4137 4155 4186
gen 4187
gen 4188
mp 27 4132 4189
intro 4190
+ 147 8
= 3167 4192
imp 17 4193
all 4194
= 2 5
ind 17
= 0 1009
refl 5
law 4199
subst 4198 5 0 2793 4200
subst 1374 0 5 4201 705
mp 4196 4197 4202
= 3759 0
s 16
+ 9 20
= 0 4206
spec 14 0 237
spec 13 8 4208
refl 4192
law 4210
subst 4207 4192 4205 4209 4211
= 3759 147
refl 12
law 4214
subst 4213 11 16 237 4215
subst 4204 4205 4192 4212 4216
subst 3181 12 4192 4217 3811
intro 4218
gen 4219
mp 4195 4203 4220
gen 4221
mp 19 4191 4222
intro 4223
+ 9 147
s 3167
= 4225 4226
imp 13 4227
all 4228
+ 147 1
= 4230 230
ind 13
+ 9 1
= 4233 0
subst 3134 0 2 4148 3156
add0 147
law 4236
subst 4234 147 230 4235 4237
mp 4231 4232 4238
+ 130 9
= 4240 0
s 10
s 3182
= 4243 0
s 12
s 3759
= 4246 147
refl 4245
law 4248
subst 4247 12 3167 4168 4249
= 4243 147
refl 4242
law 4252
subst 4251 10 12 237 4253
subst 4244 4245 4226 4250 4254
addS 9 0
law 4256
subst 4241 4242 4226 4255 4257
intro 4258
gen 4259
mp 4229 4239 4260
gen 4261
mp 15 4224 4262
intro 4263
+ 1 147
= 4265 147
imp 6 4266
all 4267
ind 6
mp 616 4269 711
+ 1 9
= 4271 0
s 5
s 1009
= 4274 147
refl 4273
law 4276
subst 4275 5 0 237 4277
addS 1 0
law 4279
subst 4272 4273 147 4278 4280
intro 4281
gen 4282
mp 4268 4270 4283
mp 7 4264 4284
intro 4285
gen 705
mp 4 4286 4287"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → ((((((Nat.succ (n1 + 0)) = (Nat.succ (n0 + 0))) → False) → ((n1 = n0) → False)) → ((((n1 = n0) → False) → (((Nat.succ (n1 + 0)) = (Nat.succ (n0 + 0))) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 + (Nat.succ 0)))) → ((((((Nat.succ (n1 + 0)) = (Nat.succ (n0 + 0))) → False) → ((n1 = n0) → False)) → (((n1 = n0) → False) ∧ ((Nat.succ (n1 + 0)) = (Nat.succ (n0 + 0))))) → False)))) :=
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
