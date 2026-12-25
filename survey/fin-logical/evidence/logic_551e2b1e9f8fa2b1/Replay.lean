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
= 3 13
imp 20 9
all 21
imp 22 9
= 13 0
imp 24 9
imp 23 25
imp 19 26
imp 12 27
all 28
all 29
all 30"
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
+ 91 54
+ 174 8
+ 175 20
s 176
+ 177 0
= 178 176
imp 179 84
all 180
imp 181 84
+ 20 54
+ 183 0
+ 184 8
hyp
spec 129 185 186
s 20
+ 9 188
+ 189 91
+ 190 0
= 191 176
imp 192 84
all 193
imp 194 84
= 178 190
imp 196 84
all 197
imp 198 84
+ 106 54
+ 200 20
+ 201 91
s 202
+ 203 0
s 91
+ 188 205
+ 206 106
= 204 207
imp 208 84
all 209
imp 210 84
+ 207 0
= 212 8
imp 213 84
all 214
imp 215 84
= 204 8
imp 217 84
all 218
imp 219 84
imp 216 220
imp 211 221
+ 153 54
+ 223 91
+ 224 106
s 225
+ 226 0
= 227 20
imp 228 84
all 229
imp 230 84
= 227 8
imp 232 84
all 233
imp 234 84
imp 87 235
imp 231 236
all 237
+ 141 9
+ 239 20
s 185
spec 104 241 186
spec 238 240 242
spec 222 185 243
+ 241 1
= 245 240
spec 197 1 186
+ 177 1
= 248 0
* 54 8
* 54 20
s 54
+ 251 252
+ 250 253
+ 55 254
= 0 190
= 190 0
+ 145 252
+ 250 258
+ 55 259
* 1 8
+ 251 1
+ 261 262
+ 51 263
+ 260 264
+ 259 263
= 266 254
+ 54 1
= 268 54
* 1 91
+ 270 252
+ 251 271
* 54 91
+ 273 1
+ 145 274
+ 272 275
+ 273 252
+ 251 277
= 276 278
+ 55 272
+ 51 275
+ 280 281
+ 55 278
= 282 283
imp 279 284
imp 269 285
* 1 106
+ 287 252
+ 273 288
* 54 106
+ 290 1
+ 270 291
+ 289 292
= 293 8
+ 55 289
+ 51 292
+ 295 296
+ 55 8
= 297 298
imp 294 299
imp 269 300
all 301
= 268 20
* 1 153
+ 304 252
+ 290 305
* 54 153
+ 307 1
+ 287 308
+ 306 309
= 310 8
+ 55 306
+ 51 309
+ 312 313
= 314 163
imp 311 315
imp 303 316
all 317
all 318
* 1 152
+ 320 252
+ 307 321
+ 322 91
= 323 8
+ 55 322
+ 51 91
+ 325 326
= 327 163
imp 324 328
imp 303 329
all 330
all 331
all 332
+ 55 106
+ 334 326
= 335 163
imp 157 336
imp 303 337
all 338
all 339
all 340
all 341
+ 54 153
= 343 20
+ 334 161
= 345 163
imp 157 346
imp 344 347
all 348
all 349
all 350
all 351
all 352
spec 172 54 186
spec 353 1 354
spec 342 259 355
spec 333 263 356
spec 319 54 357
spec 302 254 358
spec 286 0 359
spec 3 54 186
mp 269 360 361
+ 258 262
= 363 253
+ 271 274
= 365 277
+ 55 271
+ 51 274
+ 367 368
+ 55 277
= 369 370
imp 366 371
imp 269 372
+ 288 291
= 374 8
+ 55 288
+ 51 291
+ 376 377
= 378 298
imp 375 379
imp 269 380
all 381
+ 305 308
= 383 8
+ 55 305
+ 51 308
+ 385 386
= 387 163
imp 384 388
imp 303 389
all 390
all 391
+ 321 91
= 393 8
+ 55 321
+ 395 326
= 396 163
imp 394 397
imp 303 398
all 399
all 400
all 401
spec 342 258 355
spec 402 262 403
spec 392 54 404
spec 382 253 405
spec 373 8 406
mp 269 407 361
+ 252 1
= 409 252
+ 1 54
= 411 54
+ 51 252
+ 55 1
+ 413 414
+ 55 252
= 415 416
imp 410 417
imp 412 418
= 409 8
= 415 298
imp 420 421
imp 412 422
all 423
= 411 20
= 415 163
imp 420 426
imp 425 427
all 428
all 429
+ 252 91
= 431 8
+ 55 91
+ 413 433
= 434 163
imp 432 435
imp 425 436
all 437
all 438
all 439
+ 51 106
+ 441 433
= 442 163
imp 157 443
imp 425 444
all 445
all 446
all 447
all 448
+ 1 153
= 450 20
+ 441 161
= 452 163
imp 157 453
imp 451 454
all 455
all 456
all 457
all 458
all 459
spec 172 1 186
spec 460 54 461
spec 449 252 462
spec 440 1 463
spec 430 54 464
spec 424 252 465
spec 419 20 466
spec 6 54 186
mp 412 467 468
spec 3 252 186
mp 410 469 470
mp 364 408 471
mp 267 362 472
= 20 264
= 239 260
+ 250 272
= 189 476
= 91 0
+ 476 0
= 190 479
imp 478 480
imp 477 481
= 206 8
= 106 0
= 207 11
imp 484 485
imp 483 486
all 487
s 106
+ 205 489
= 490 8
+ 490 20
= 492 11
imp 132 493
imp 491 494
all 495
all 496
spec 139 239 186
spec 497 20 498
spec 488 260 499
spec 482 264 500
= 189 0
+ 145 54
+ 261 503
+ 55 504
+ 250 503
+ 51 506
+ 505 507
+ 504 506
= 509 259
+ 270 54
+ 145 511
+ 251 511
+ 512 513
= 514 272
+ 55 512
+ 51 513
+ 516 517
= 518 280
imp 515 519
imp 269 520
+ 287 54
+ 270 522
+ 273 522
+ 523 524
= 525 8
+ 55 523
+ 51 524
+ 527 528
= 529 298
imp 526 530
imp 269 531
all 532
+ 304 54
+ 287 534
+ 290 534
+ 535 536
= 537 8
+ 55 535
+ 51 536
+ 539 540
= 541 163
imp 538 542
imp 303 543
all 544
all 545
+ 320 54
+ 304 547
+ 548 91
= 549 8
+ 55 548
+ 551 326
= 552 163
imp 550 553
imp 303 554
all 555
all 556
all 557
spec 342 504 355
spec 558 506 559
spec 546 54 560
spec 533 259 561
spec 521 0 562
mp 269 563 361
+ 503 503
= 565 258
+ 511 511
= 567 271
+ 51 511
+ 55 511
+ 569 570
= 571 367
imp 568 572
imp 412 573
+ 522 522
= 575 8
+ 51 522
+ 55 522
+ 577 578
= 579 298
imp 576 580
imp 412 581
all 582
+ 534 534
= 584 8
+ 51 534
+ 55 534
+ 586 587
= 588 163
imp 585 589
imp 425 590
all 591
all 592
+ 547 91
= 594 8
+ 51 547
+ 596 433
= 597 163
imp 595 598
imp 425 599
all 600
all 601
all 602
spec 449 503 462
spec 603 503 604
spec 593 54 605
spec 583 258 606
spec 574 8 607
mp 412 608 468
+ 54 54
= 610 252
+ 1 1
= 612 1
+ 51 54
+ 614 614
= 615 413
imp 611 616
imp 613 617
= 610 8
+ 51 8
= 615 620
imp 619 621
imp 613 622
all 623
= 612 20
= 615 163
imp 619 626
imp 625 627
all 628
all 629
+ 54 91
= 631 8
+ 614 326
= 633 163
imp 632 634
imp 625 635
all 636
all 637
all 638
+ 441 326
= 640 163
imp 157 641
imp 625 642
all 643
all 644
all 645
all 646
spec 460 1 461
spec 647 54 648
spec 639 54 649
spec 630 1 650
spec 624 252 651
spec 618 20 652
spec 3 1 186
mp 613 653 654
= 610 0
s 268
= 657 141
refl 657
law 659
subst 658 268 54 361 660
addS 54 1
law 662
subst 656 657 252 661 663
mp 611 655 664
mp 566 609 665
mp 510 564 666
= 9 507
= 141 505
+ 250 512
= 9 670
= 188 0
+ 670 0
= 189 673
imp 672 674
imp 671 675
= 188 8
= 205 0
= 206 11
imp 678 679
imp 677 680
all 681
= 205 8
+ 205 20
= 684 11
imp 132 685
imp 683 686
all 687
all 688
spec 139 141 186
spec 689 9 690
spec 682 505 691
spec 676 507 692
= 9 0
+ 54 8
= 695 0
+ 51 504
+ 145 1
+ 261 698
+ 55 699
+ 697 700
+ 504 699
= 702 504
+ 270 1
+ 145 704
+ 512 705
= 706 512
+ 51 512
+ 55 705
+ 708 709
= 710 516
imp 707 711
imp 412 712
+ 287 1
+ 270 714
+ 523 715
= 716 8
+ 51 523
+ 55 715
+ 718 719
= 720 298
imp 717 721
imp 412 722
all 723
+ 304 1
+ 287 725
+ 535 726
= 727 8
+ 51 535
+ 55 726
+ 729 730
= 731 163
imp 728 732
imp 425 733
all 734
all 735
+ 51 548
+ 737 433
= 738 163
imp 550 739
imp 425 740
all 741
all 742
all 743
spec 449 504 462
spec 744 699 745
spec 736 54 746
spec 724 504 747
spec 713 0 748
mp 412 749 468
+ 503 698
= 751 503
+ 511 704
= 753 511
+ 51 704
+ 569 755
= 756 569
imp 754 757
imp 613 758
+ 522 714
= 760 8
+ 51 714
+ 577 762
= 763 620
imp 761 764
imp 613 765
all 766
+ 534 725
= 768 8
+ 51 725
+ 586 770
= 771 163
imp 769 772
imp 625 773
all 774
all 775
+ 596 326
= 777 163
imp 595 778
imp 625 779
all 780
all 781
all 782
spec 647 503 648
spec 783 698 784
spec 776 1 785
spec 767 503 786
spec 759 8 787
mp 613 788 654
+ 51 1
+ 614 790
= 791 614
imp 269 792
imp 613 793
= 268 8
= 791 620
imp 795 796
imp 613 797
all 798
= 791 163
imp 795 800
imp 625 801
all 802
all 803
spec 639 1 649
spec 804 1 805
spec 799 54 806
spec 794 20 807
mp 613 808 654
mp 269 809 361
mp 752 789 810
mp 703 750 811
= 0 700
= 54 697
+ 261 512
= 54 815
+ 815 0
= 695 817
imp 82 818
imp 816 819
= 54 8
+ 54 20
= 822 11
imp 132 823
imp 821 824
all 825
all 826
spec 139 54 186
spec 827 0 828
spec 826 697 829
spec 820 700 830
= 54 504
= 54 0
+ 261 0
= 54 834
imp 833 835
spec 150 0 186
spec 149 54 837
spec 836 504 838
= 54 503
= 54 146
imp 833 841
+ 270 0
= 8 843
imp 82 844
all 845
spec 150 8 186
spec 846 54 847
spec 842 503 848
= 54 54
= 54 843
imp 833 851
+ 287 0
= 8 853
imp 82 854
all 855
spec 150 20 186
spec 856 54 857
spec 852 54 858
refl 54
law 860
mp 850 859 861
mp 840 849 862
mp 832 839 863
mp 814 831 864
+ 250 705
= 0 866
= 866 0
add0 0
law 869
+ 0 699
+ 8 705
= 872 11
= 705 0
add0 1
law 875
+ 1 698
+ 1 704
= 878 5
= 704 0
= 704 2
spec 52 20 186
refl 698
law 883
subst 881 145 1 882 884
subst 880 612 1 876 885
refl 877
law 887
subst 879 698 1 886 888
+ 0 704
= 705 890
spec 52 8 186
refl 699
law 893
subst 891 261 1 892 894
subst 874 877 612 889 895
subst 874 612 1 876 896
refl 871
law 898
subst 873 699 1 897 899
+ 0 705
= 866 901
spec 56 0 186
refl 700
law 904
subst 902 55 0 903 905
subst 868 871 2 900 906
subst 868 2 0 870 907
subst 867 700 0 908 905
mp 813 865 909
subst 696 701 505 812 910
spec 143 0 186
subst 694 142 505 911 912
mp 669 693 913
= 822 0
+ 250 698
+ 51 916
+ 697 917
+ 504 916
= 919 506
+ 251 704
+ 512 921
= 922 513
+ 51 921
+ 708 924
= 925 517
imp 923 926
imp 613 927
+ 273 714
+ 523 929
= 930 8
+ 51 929
+ 718 932
= 933 620
imp 931 934
imp 613 935
all 936
+ 290 725
+ 535 938
= 939 8
+ 51 938
+ 729 941
= 942 163
imp 940 943
imp 625 944
all 945
all 946
+ 737 326
= 948 163
imp 550 949
imp 625 950
all 951
all 952
all 953
spec 647 504 648
spec 954 916 955
spec 947 1 956
spec 937 506 957
spec 928 0 958
mp 613 959 654
+ 55 704
+ 569 961
= 962 570
imp 754 963
imp 412 964
+ 55 714
+ 577 966
= 967 298
imp 761 968
imp 412 969
all 970
+ 55 725
+ 586 972
= 973 163
imp 769 974
imp 425 975
all 976
all 977
spec 603 698 604
spec 978 54 979
spec 971 503 980
spec 965 8 981
mp 412 982 468
mp 752 983 810
mp 920 960 984
= 8 917
= 822 817
imp 132 987
imp 816 988
= 631 11
imp 478 990
imp 821 991
all 992
spec 827 8 828
spec 993 697 994
spec 989 917 995
mp 814 996 864
+ 261 921
= 0 998
= 998 0
+ 1 8
spec 6 8 186
+ 1 916
+ 1 921
= 1004 5
= 921 0
+ 8 1
add0 8
law 1008
+ 8 698
+ 20 704
= 1011 28
refl 1010
law 1013
subst 1012 698 1 886 1014
= 921 890
spec 56 8 186
refl 916
law 1018
subst 1016 250 8 1017 1019
subst 1006 1010 1007 1015 1020
subst 1006 1007 8 1009 1021
refl 1003
law 1023
subst 1005 916 8 1022 1024
+ 0 921
= 998 1026
spec 52 0 186
refl 917
law 1029
subst 1027 51 1 1028 1030
subst 1000 1003 1001 1025 1031
subst 1000 1001 8 1002 1032
subst 999 917 8 1033 1030
mp 986 997 1034
subst 915 918 507 985 1035
spec 143 8 186
subst 672 695 507 1036 1037
mp 668 914 1038
subst 502 508 260 667 1039
mp 475 501 1040
+ 261 275
= 0 1042
= 1042 0
+ 1 20
spec 6 20 186
+ 1 263
+ 1 275
= 1048 5
= 275 0
+ 1 262
+ 1 274
= 1052 5
= 274 0
+ 20 1
add0 20
law 1056
= 274 2
spec 56 20 186
refl 262
law 1060
subst 1058 251 20 1059 1061
subst 1054 1055 20 1057 1062
refl 1051
law 1064
subst 1053 262 20 1063 1065
+ 0 274
= 275 1067
refl 263
law 1069
subst 1068 261 1 892 1070
subst 1050 1051 1045 1066 1071
subst 1050 1045 20 1046 1072
refl 1047
law 1074
subst 1049 263 20 1073 1075
+ 0 275
= 1042 1077
refl 264
law 1079
subst 1078 51 1 1028 1080
subst 1044 1047 1045 1076 1081
subst 1044 1045 20 1046 1082
subst 1043 264 20 1083 1080
mp 474 1041 1084
subst 257 265 255 473 1085
refl 240
law 1087
subst 256 240 255 1086 1088
+ 51 699
+ 255 1090
+ 254 699
= 1092 254
+ 278 705
= 1094 278
+ 51 705
+ 283 1096
= 1097 283
imp 1095 1098
imp 269 1099
+ 290 252
+ 273 1101
+ 1102 715
= 1103 8
+ 55 1102
+ 51 715
+ 1105 1106
= 1107 298
imp 1104 1108
imp 269 1109
all 1110
+ 307 252
+ 290 1112
+ 1113 726
= 1114 8
+ 55 1113
+ 51 726
+ 1116 1117
= 1118 163
imp 1115 1119
imp 303 1120
all 1121
all 1122
* 54 152
+ 1124 252
+ 307 1125
+ 1126 91
= 1127 8
+ 55 1126
+ 1129 326
= 1130 163
imp 1128 1131
imp 303 1132
all 1133
all 1134
all 1135
spec 342 254 355
spec 1136 699 1137
spec 1123 54 1138
spec 1111 254 1139
spec 1100 0 1140
mp 269 1141 361
+ 253 698
= 1143 253
+ 277 704
= 1145 277
+ 370 755
= 1147 370
imp 1146 1148
imp 269 1149
+ 1101 714
= 1151 8
+ 55 1101
+ 1153 762
= 1154 298
imp 1152 1155
imp 269 1156
all 1157
+ 1112 725
= 1159 8
+ 55 1112
+ 1161 770
= 1162 163
imp 1160 1163
imp 303 1164
all 1165
all 1166
+ 1125 91
= 1168 8
+ 55 1125
+ 1170 326
= 1171 163
imp 1169 1172
imp 303 1173
all 1174
all 1175
all 1176
spec 342 253 355
spec 1177 698 1178
spec 1167 54 1179
spec 1158 253 1180
spec 1150 8 1181
mp 269 1182 361
+ 416 790
= 1184 416
imp 410 1185
imp 269 1186
= 1184 298
imp 420 1188
imp 269 1189
all 1190
= 1184 163
imp 420 1192
imp 303 1193
all 1194
all 1195
+ 416 326
= 1197 163
imp 432 1198
imp 303 1199
all 1200
all 1201
all 1202
spec 342 252 355
spec 1203 1 1204
spec 1196 54 1205
spec 1191 252 1206
spec 1187 20 1207
mp 269 1208 361
mp 410 1209 470
mp 1144 1183 1210
mp 1093 1142 1211
= 1 1090
= 241 255
+ 250 278
= 177 1215
= 1 0
+ 1215 0
= 248 1218
imp 1217 1219
imp 1216 1220
= 203 8
+ 203 1
= 1223 11
imp 1217 1224
imp 1222 1225
all 1226
= 226 8
+ 226 20
= 1229 11
imp 132 1230
imp 1228 1231
all 1232
all 1233
spec 139 241 186
spec 1234 1 1235
spec 1227 255 1236
spec 1221 1090 1237
= 177 0
+ 54 185
+ 54 176
= 1241 0
+ 251 54
+ 250 1243
+ 55 1244
+ 697 1245
+ 504 1244
= 1247 254
+ 273 54
+ 251 1249
+ 512 1250
= 1251 278
+ 55 1250
+ 708 1253
= 1254 283
imp 1252 1255
imp 412 1256
+ 290 54
+ 273 1258
+ 523 1259
= 1260 8
+ 55 1259
+ 718 1262
= 1263 298
imp 1261 1264
imp 412 1265
all 1266
+ 307 54
+ 290 1268
+ 535 1269
= 1270 8
+ 55 1269
+ 729 1272
= 1273 163
imp 1271 1274
imp 425 1275
all 1276
all 1277
spec 744 1244 745
spec 1278 54 1279
spec 1267 254 1280
spec 1257 0 1281
mp 412 1282 468
+ 503 1243
= 1284 253
+ 511 1249
= 1286 277
+ 55 1249
+ 569 1288
= 1289 370
imp 1287 1290
imp 412 1291
+ 522 1258
= 1293 8
+ 55 1258
+ 577 1295
= 1296 298
imp 1294 1297
imp 412 1298
all 1299
+ 534 1268
= 1301 8
+ 55 1268
+ 586 1303
= 1304 163
imp 1302 1305
imp 425 1306
all 1307
all 1308
spec 603 1243 604
spec 1309 54 1310
spec 1300 253 1311
spec 1292 8 1312
mp 412 1313 468
+ 55 54
+ 614 1315
= 1316 416
imp 611 1317
imp 412 1318
= 1316 298
imp 619 1320
imp 412 1321
all 1322
= 1316 163
imp 619 1324
imp 425 1325
all 1326
all 1327
+ 614 433
= 1329 163
imp 632 1330
imp 425 1331
all 1332
all 1333
all 1334
spec 449 54 462
spec 1335 54 1336
spec 1328 54 1337
spec 1323 252 1338
spec 1319 20 1339
mp 412 1340 468
mp 611 1341 664
mp 1285 1314 1342
mp 1248 1283 1343
= 185 1245
= 176 0
= 1241 817
imp 1346 1347
imp 816 1348
= 202 0
+ 54 202
= 1351 11
imp 1350 1352
imp 821 1353
all 1354
spec 827 185 828
spec 1355 697 1356
spec 1349 1245 1357
mp 814 1358 864
+ 261 1243
+ 55 1360
+ 1361 917
+ 1360 916
= 1363 1244
+ 145 1249
+ 1365 921
= 1366 1250
+ 55 1365
+ 1368 924
= 1369 1253
imp 1367 1370
imp 269 1371
+ 270 1258
+ 1373 929
= 1374 8
+ 55 1373
+ 1376 932
= 1377 298
imp 1375 1378
imp 269 1379
all 1380
+ 287 1268
+ 1382 938
= 1383 8
+ 55 1382
+ 1385 941
= 1386 163
imp 1384 1387
imp 303 1388
all 1389
all 1390
+ 1124 54
+ 304 1392
+ 1393 91
= 1394 8
+ 55 1393
+ 1396 326
= 1397 163
imp 1395 1398
imp 303 1399
all 1400
all 1401
all 1402
spec 342 1360 355
spec 1403 916 1404
spec 1391 54 1405
spec 1381 1244 1406
spec 1372 0 1407
mp 269 1408 361
+ 1243 698
= 1410 1243
+ 1249 704
= 1412 1249
+ 51 1249
+ 1414 961
= 1415 1288
imp 1413 1416
imp 412 1417
+ 1258 714
= 1419 8
+ 51 1258
+ 1421 966
= 1422 298
imp 1420 1423
imp 412 1424
all 1425
+ 1268 725
= 1427 8
+ 51 1268
+ 1429 972
= 1430 163
imp 1428 1431
imp 425 1432
all 1433
all 1434
+ 1392 91
= 1436 8
+ 51 1392
+ 1438 433
= 1439 163
imp 1437 1440
imp 425 1441
all 1442
all 1443
all 1444
spec 449 1243 462
spec 1445 698 1446
spec 1435 54 1447
spec 1426 1243 1448
spec 1418 8 1449
mp 412 1450 468
+ 1315 790
= 1452 1315
imp 269 1453
imp 269 1454
= 1452 298
imp 795 1456
imp 269 1457
all 1458
= 1452 163
imp 795 1460
imp 303 1461
all 1462
all 1463
+ 1315 326
= 1465 163
imp 632 1466
imp 303 1467
all 1468
all 1469
all 1470
spec 342 54 355
spec 1471 1 1472
spec 1464 54 1473
spec 1459 54 1474
spec 1455 20 1475
mp 269 1476 361
mp 269 1477 361
mp 1411 1451 1478
mp 1364 1409 1479
= 184 1361
+ 250 1365
= 175 1482
+ 1482 0
= 176 1484
imp 132 1485
imp 1483 1486
= 201 8
= 202 11
imp 478 1489
imp 1488 1490
all 1491
= 224 8
+ 224 20
= 1494 11
imp 132 1495
imp 1493 1496
all 1497
all 1498
spec 139 184 186
spec 1499 8 1500
spec 1492 1361 1501
spec 1487 917 1502
= 175 0
+ 51 1360
+ 1505 700
+ 1360 699
= 1507 1360
+ 1365 705
= 1509 1365
+ 51 1365
+ 1511 709
= 1512 1368
imp 1510 1513
imp 412 1514
+ 1373 715
= 1516 8
+ 51 1373
+ 1518 719
= 1519 298
imp 1517 1520
imp 412 1521
all 1522
+ 1382 726
= 1524 8
+ 51 1382
+ 1526 730
= 1527 163
imp 1525 1528
imp 425 1529
all 1530
all 1531
+ 51 1393
+ 1533 433
= 1534 163
imp 1395 1535
imp 425 1536
all 1537
all 1538
all 1539
spec 449 1360 462
spec 1540 699 1541
spec 1532 54 1542
spec 1523 1360 1543
spec 1515 0 1544
mp 412 1545 468
+ 1414 755
= 1547 1414
imp 1413 1548
imp 613 1549
+ 1421 762
= 1551 620
imp 1420 1552
imp 613 1553
all 1554
+ 1429 770
= 1556 163
imp 1428 1557
imp 625 1558
all 1559
all 1560
+ 1438 326
= 1562 163
imp 1437 1563
imp 625 1564
all 1565
all 1566
all 1567
spec 647 1243 648
spec 1568 698 1569
spec 1561 1 1570
spec 1555 1243 1571
spec 1550 8 1572
mp 613 1573 654
mp 1411 1574 1478
mp 1508 1546 1575
= 183 1505
+ 261 1365
= 174 1578
+ 1578 0
= 175 1580
imp 82 1581
imp 1579 1582
= 200 8
= 201 11
imp 132 1585
imp 1584 1586
all 1587
= 223 8
+ 223 20
= 1590 11
imp 132 1591
imp 1589 1592
all 1593
all 1594
spec 139 183 186
spec 1595 0 1596
spec 1588 1505 1597
spec 1583 700 1598
= 174 0
+ 264 697
+ 263 504
= 1602 1360
+ 275 512
= 1604 1365
+ 281 708
= 1606 1511
imp 1605 1607
imp 613 1608
+ 292 523
= 1610 8
+ 296 718
= 1612 620
imp 1611 1613
imp 613 1614
all 1615
+ 309 535
= 1617 8
+ 313 729
= 1619 163
imp 1618 1620
imp 625 1621
all 1622
all 1623
+ 1124 1
+ 304 1625
+ 1626 91
= 1627 8
+ 51 1626
+ 1629 326
= 1630 163
imp 1628 1631
imp 625 1632
all 1633
all 1634
all 1635
spec 647 263 648
spec 1636 504 1637
spec 1624 1 1638
spec 1616 1360 1639
spec 1609 0 1640
mp 613 1641 654
+ 262 503
= 1643 1243
+ 274 511
= 1645 1249
+ 368 569
= 1647 1414
imp 1646 1648
imp 613 1649
+ 291 522
= 1651 8
+ 377 577
= 1653 620
imp 1652 1654
imp 613 1655
all 1656
+ 308 534
= 1658 8
+ 386 586
= 1660 163
imp 1659 1661
imp 625 1662
all 1663
all 1664
+ 1625 91
= 1666 8
+ 51 1625
+ 1668 326
= 1669 163
imp 1667 1670
imp 625 1671
all 1672
all 1673
all 1674
spec 647 262 648
spec 1675 503 1676
spec 1665 1 1677
spec 1657 1243 1678
spec 1650 8 1679
mp 613 1680 654
+ 414 614
= 1682 1315
imp 412 1683
imp 269 1684
= 411 8
= 1682 298
imp 1686 1687
imp 269 1688
all 1689
= 1682 163
imp 1686 1691
imp 303 1692
all 1693
all 1694
+ 1 91
= 1696 8
+ 414 326
= 1698 163
imp 1697 1699
imp 303 1700
all 1701
all 1702
all 1703
spec 342 1 355
spec 1704 54 1705
spec 1695 54 1706
spec 1690 54 1707
spec 1685 20 1708
mp 269 1709 361
mp 412 1710 468
mp 1644 1681 1711
mp 1603 1642 1712
= 91 1042
+ 1042 0
= 174 1715
imp 833 1716
imp 1714 1717
= 106 8
= 200 11
imp 833 1720
imp 1719 1721
all 1722
= 153 8
+ 153 20
= 1725 11
imp 132 1726
imp 1724 1727
all 1728
all 1729
spec 139 20 186
spec 1730 54 1731
spec 1723 264 1732
spec 1718 697 1733
mp 474 1734 1084
mp 814 1735 864
subst 1600 1601 1505 1713 1736
mp 1577 1599 1737
mp 813 1738 909
subst 1504 1506 1361 1576 1739
mp 1481 1503 1740
mp 986 1741 1034
subst 1346 1362 1245 1480 1742
mp 1345 1359 1743
subst 1242 1246 255 1344 1744
spec 143 185 186
subst 1239 1240 255 1745 1746
mp 1214 1238 1747
= 1 699
= 1 834
imp 1217 1750
spec 149 1 837
spec 1751 699 1752
= 1 698
= 1 146
imp 1217 1755
spec 846 1 847
spec 1756 698 1757
= 1 1
= 1 843
imp 1217 1760
spec 856 1 857
spec 1761 1 1762
refl 1
law 1764
mp 1759 1763 1765
mp 1754 1758 1766
mp 1749 1753 1767
mp 1213 1748 1768
subst 249 1091 255 1212 1769
subst 249 255 240 1089 1770
mp 246 247 1771
intro 1772
mp 199 244 1773
+ 189 0
= 1775 175
imp 1776 84
all 1777
imp 1778 84
+ 206 0
= 1780 201
imp 1781 84
all 1782
imp 1783 84
= 107 8
imp 1785 84
all 1786
imp 1787 84
+ 201 8
= 212 1789
imp 1790 84
all 1791
imp 1792 84
imp 1788 1793
imp 1784 1794
+ 490 0
= 1796 224
imp 1797 84
all 1798
imp 1799 84
+ 492 0
+ 224 8
= 1801 1802
imp 1803 84
all 1804
imp 1805 84
imp 87 1806
imp 1800 1807
all 1808
s 153
+ 489 1810
+ 1811 0
= 1812 91
imp 1813 84
all 1814
imp 1815 84
+ 1811 20
+ 1817 0
= 1818 114
imp 1819 84
all 1820
imp 1821 84
imp 87 1822
imp 1816 1823
all 1824
all 1825
spec 123 239 186
spec 1826 184 1827
spec 1809 20 1828
spec 1795 8 1829
+ 188 0
= 1831 8
imp 1832 84
all 1833
imp 1834 84
= 10 174
imp 1836 84
all 1837
imp 1838 84
= 1831 200
imp 1840 84
all 1841
imp 1842 84
+ 205 0
= 1844 8
imp 1845 84
all 1846
imp 1847 84
+ 200 8
= 1780 1849
imp 1850 84
all 1851
imp 1852 84
imp 1848 1853
imp 1843 1854
= 1844 223
imp 1856 84
all 1857
imp 1858 84
+ 684 0
+ 223 8
= 1860 1861
imp 1862 84
all 1863
imp 1864 84
imp 87 1865
imp 1859 1866
all 1867
+ 489 0
= 1869 91
imp 1870 84
all 1871
imp 1872 84
+ 489 20
+ 1874 0
= 1875 114
imp 1876 84
all 1877
imp 1878 84
imp 87 1879
imp 1873 1880
all 1881
all 1882
spec 123 141 186
spec 1883 183 1884
spec 1868 9 1885
spec 1855 0 1886
mp 1839 1887 186
mp 1835 1888 186
mp 1779 1830 1889
imp 478 1788
spec 89 20 186
spec 1891 8 1892
= 0 20
refl 8
law 1895
subst 1894 8 20 186 1896
mp 40 1893 1897
mp 96 1890 1898
mp 195 1774 1899
mp 182 187 1900
intro 1901
intro 1902
intro 1903
intro 1904
gen 1905
gen 1906
gen 1907
intro 1908
v n7
* 1910 8
+ 1911 153
* 152 8
+ 1913 106
+ 1912 1914
= 1915 0
* 154 0
+ 1917 156
+ 1910 152
* 1919 8
+ 153 106
+ 1920 1921
= 1922 0
+ 70 156
* 91 8
+ 1925 1921
+ 1925 0
= 1926 1927
refl 1924
law 1929
subst 1928 156 8 186 1930
+ 64 1921
= 1922 1932
refl 1918
law 1934
subst 1933 154 20 186 1935
subst 1923 1924 163 1931 1936
* 0 153
* 0 152
+ 91 106
+ 1939 1940
+ 1938 1941
= 0 1922
+ 1938 1939
+ 1944 1940
* 8 152
* 8 1910
+ 1946 1947
+ 1948 0
+ 1947 0
+ 1946 1950
= 1949 1951
* 20 1910
+ 1953 8
+ 1954 0
+ 1953 11
= 1955 1956
all 1957
spec 26 1938 186
spec 1958 1939 1959
spec 1952 1940 1960
+ 1944 156
+ 1948 1921
= 1963 1949
+ 153 0
+ 0 153
= 1965 1966
spec 18 106 186
spec 1967 91 1968
refl 1962
law 1970
subst 1964 156 1940 1969 1971
+ 0 1921
= 1922 1973
= 1920 0
+ 153 152
* 1976 0
+ 152 1910
* 1978 8
= 1979 0
+ 160 158
+ 1913 1911
= 1982 0
+ 1938 158
+ 1946 1911
+ 1946 0
= 1985 1986
* 1910 0
* 0 1910
= 1988 1989
spec 66 152 186
spec 1990 0 1991
refl 1984
law 1993
subst 1987 158 1939 1992 1994
+ 0 1911
= 1982 1996
= 158 1939
spec 66 153 186
spec 1998 0 1999
refl 1981
law 2001
subst 1997 160 1938 2000 2002
subst 1983 1984 1944 1995 2003
* 1978 0
+ 158 1988
= 2005 2006
+ 1910 8
* 2008 0
+ 1988 59
= 2009 2010
all 2011
spec 80 153 186
spec 2012 152 2013
spec 2007 0 2014
subst 1980 1981 1944 2004 2015
= 1920 64
+ 1910 0
+ 0 1910
= 2018 2019
spec 18 152 186
spec 2020 153 2021
refl 1917
law 2023
subst 2017 154 1976 2022 2024
subst 1975 1977 1944 2016 2025
subst 1974 1917 1944 2026 1935
subst 1923 1962 1945 1972 2027
subst 1923 1945 1942 1961 2028
subst 1943 1918 1942 2029 1935
+ 1939 106
+ 1938 91
+ 2031 2032
+ 1947 153
+ 1946 106
+ 2034 2035
= 2036 0
+ 1938 1940
+ 1939 2038
+ 1947 1986
= 2040 1951
v n8
* 20 2042
+ 2043 11
+ 2043 0
+ 8 2045
= 2044 2046
all 2047
spec 37 1939 186
spec 2048 1938 2049
spec 2041 1940 2050
+ 106 2032
+ 1939 2052
+ 153 2035
+ 1947 2054
= 2055 1950
= 2054 0
+ 1938 156
+ 1946 1921
= 2059 1986
refl 2058
law 2061
subst 2060 156 1940 1969 2062
+ 153 1986
+ 1946 1965
= 2064 2065
+ 152 11
+ 152 0
+ 8 2068
= 2067 2069
all 2070
spec 37 106 186
spec 2071 1938 2072
spec 2066 91 2073
subst 2057 2058 2038 2063 2074
refl 2053
law 2076
subst 2056 2052 2038 2075 2077
+ 2034 0
+ 1947 1965
= 2079 2080
+ 2043 8
+ 2082 0
= 2083 2044
all 2084
spec 26 1939 186
spec 2085 106 2086
spec 2081 2032 2087
subst 2037 2053 2039 2078 2088
subst 2037 2039 1942 2051 2089
+ 2031 161
+ 2034 1914
= 2092 2079
+ 0 106
= 1914 2094
refl 161
law 2096
subst 2095 160 1938 2000 2097
refl 2091
law 2099
subst 2093 161 2032 2098 2100
+ 0 1914
= 1915 2102
= 1912 1966
refl 159
law 2105
subst 2104 158 1939 1992 2106
refl 162
law 2108
subst 2103 159 2031 2107 2109
subst 1916 2091 2033 2101 2110
subst 1916 2033 1942 2090 2111
subst 1916 1942 1918 2030 2112
subst 1916 1918 163 1937 2113
intro 2114
intro 2115
gen 2116
gen 2117
gen 2118
gen 2119
gen 2120
gen 2121
gen 2122
mp 173 1909 2123
intro 2124
+ 270 8
= 0 2126
= 2126 0
spec 6 0 186
= 2126 16
refl 146
law 2131
subst 2130 145 1 882 2132
subst 2128 5 0 2129 2133
subst 2127 146 0 2134 2132
subst 132 0 146 2135 186
intro 2136
gen 2137
gen 2138
gen 2139
mp 151 2125 2140
intro 2141
+ 0 54
spec 18 0 186
spec 17 54 2144
+ 8 54
= 0 2146
= 2146 0
s 2
s 1007
= 2150 141
refl 2149
law 2152
subst 2151 2 0 870 2153
addS 0 1
law 2155
subst 2148 2149 141 2154 2156
refl 2143
law 2158
subst 2147 2143 141 2157 2159
subst 694 2143 142 2145 2160
gen 2161
mp 144 2142 2162
intro 2163
= 156 0
+ 8 20
+ 20 91
= 2167 28
refl 2166
law 2169
subst 2168 20 0 186 2170
+ 0 91
= 156 2172
refl 133
law 2174
subst 2173 91 8 186 2175
subst 2165 2166 11 2171 2176
intro 2177
intro 2178
gen 2179
gen 2180
gen 2181
gen 2182
mp 140 2164 2183
intro 2184
= 141 1
nz 0
law 2187
+ 8 141
= 2189 1007
+ 0 9
= 2191 2
= 9 1
imp 2192 2193
+ 0 188
= 2195 16
imp 2196 677
all 2197
spec 49 141 186
spec 2198 1 2199
spec 2194 8 2200
+ 20 9
= 2202 0
+ 188 8
= 2204 0
= 0 1055
refl 1007
law 2207
subst 2206 1007 8 1009 2208
subst 2205 8 1007 2209 186
+ 54 16
= 0 2204
+ 695 0
+ 822 8
= 2214 0
+ 54 11
+ 54 21
= 2217 142
= 28 45
spec 18 8 186
spec 2219 0 2220
refl 2216
law 2222
subst 2218 11 16 2221 2223
+ 822 0
+ 54 28
= 2225 2226
= 2213 2216
all 2228
spec 26 54 186
spec 2229 8 2230
spec 2227 0 2231
subst 2215 2216 2211 2224 2232
= 2204 16
spec 2219 54 2220
= 0 183
= 183 0
s 1055
= 2238 141
refl 2150
law 2240
subst 2239 1007 8 1009 2241
addS 8 1
law 2243
subst 2237 2150 9 2242 2244
refl 2146
law 2246
subst 2236 2146 9 2245 2247
subst 672 2146 695 2235 2248
refl 10
law 2250
subst 2234 9 695 2249 2251
subst 2205 2213 2211 2233 2252
subst 2212 10 2211 2253 2251
+ 8 142
+ 20 695
= 2256 0
+ 20 142
= 2258 2226
+ 91 11
+ 8 92
= 2260 2261
all 2262
spec 37 8 186
spec 2263 54 2264
spec 2259 0 2265
subst 2257 2216 2211 2224 2266
= 2202 28
refl 2189
law 2269
subst 2268 141 142 2161 2270
subst 2203 2255 2211 2267 2271
subst 2203 2211 10 2254 2272
subst 2203 10 1007 2210 2273
mp 2190 2201 2274
mp 2186 2188 2275
mp 84 186 2276
intro 2277
gen 2278
mp 127 186 2279
intro 2280
dne 2281
intro 2282
gen 2283
mp 130 2185 2284
intro 2285
+ 153 91
+ 2287 0
= 2288 112
imp 2289 84
all 2290
imp 2291 84
+ 152 106
+ 2293 0
= 2294 2287
imp 2295 84
all 2296
imp 2297 84
+ 2287 11
= 2299 112
spec 2296 11 186
+ 2293 21
= 2302 2172
+ 153 8
= 0 153
+ 152 20
= 0 2306
refl 2304
law 2308
subst 2307 2304 106 186 2309
refl 106
law 2311
subst 2305 106 2304 2310 2312
+ 2306 0
= 2302 2314
= 0 91
+ 106 8
= 0 2317
refl 92
law 2319
subst 2318 92 20 186 2320
refl 20
law 2322
subst 2316 20 92 2321 2323
= 2302 0
+ 91 153
+ 8 2326
+ 0 2327
+ 2304 92
+ 2306 2317
= 0 2330
= 2330 0
+ 8 153
+ 2333 2172
+ 20 152
+ 8 106
+ 2335 2336
= 2337 0
+ 0 2326
+ 8 2339
spec 2263 0 2264
spec 35 2326 2341
+ 153 2172
+ 8 2343
+ 152 2336
+ 20 2345
= 2346 28
= 2345 0
+ 0 2287
+ 8 2293
= 2350 11
+ 0 152
= 2068 2352
spec 18 153 186
spec 2353 91 2354
refl 2349
law 2356
subst 2351 2287 2326 2355 2357
+ 1910 11
+ 8 2018
= 2359 2360
all 2361
spec 37 153 186
spec 2362 0 2363
spec 2070 91 2364
subst 2348 2349 2339 2358 2365
refl 2344
law 2367
subst 2347 2343 2339 2366 2368
+ 2335 0
+ 20 2068
= 2370 2371
+ 114 0
= 2373 2260
all 2374
spec 26 8 186
spec 2375 153 2376
spec 2372 2172 2377
subst 2338 2344 2340 2369 2378
subst 2338 2340 2328 2342 2379
+ 2333 92
+ 2335 2317
= 2382 2370
= 107 2094
spec 18 91 186
spec 2384 0 2385
refl 2381
law 2387
subst 2383 92 2172 2386 2388
+ 0 2317
= 2330 2390
spec 2353 8 2354
refl 2329
law 2393
subst 2391 2304 2333 2392 2394
subst 2332 2381 2334 2389 2395
subst 2332 2334 2328 2380 2396
subst 2331 2329 2328 2397 2394
+ 2326 16
+ 106 152
+ 2400 2166
= 2401 0
+ 0 2333
+ 91 2403
+ 8 2335
+ 106 2405
= 2406 0
+ 91 2333
+ 0 2408
+ 106 2335
+ 8 2410
= 2411 11
+ 106 28
+ 20 107
= 2413 2414
+ 153 11
+ 8 1965
= 2416 2417
all 2418
spec 37 91 186
spec 2419 8 2420
spec 2415 153 2421
refl 2409
law 2423
subst 2412 2408 2327 2422 2424
+ 106 11
+ 8 107
= 2426 2427
spec 2419 0 2420
spec 2428 2333 2429
subst 2407 2409 2328 2425 2430
+ 153 16
+ 91 2432
+ 152 2166
+ 106 2434
= 2435 107
= 2434 0
+ 0 2304
+ 8 2306
= 2439 11
refl 2438
law 2441
subst 2440 2304 2333 2392 2442
spec 2070 8 2364
subst 2437 2438 2403 2443 2444
refl 2433
law 2446
subst 2436 2432 2403 2445 2447
+ 2400 0
+ 106 2068
= 2449 2450
+ 2304 0
= 2452 2416
all 2453
spec 26 91 186
spec 2454 153 2455
spec 2451 16 2456
subst 2402 2433 2404 2448 2457
subst 2402 2404 2328 2431 2458
+ 2326 11
+ 2400 21
= 2461 2449
refl 2460
law 2463
subst 2462 11 16 2221 2464
+ 0 21
= 2302 2466
refl 2299
law 2468
subst 2467 2287 2326 2355 2469
subst 2325 2460 2399 2465 2470
subst 2325 2399 2328 2459 2471
subst 2325 2328 2329 2398 2472
subst 2315 92 20 2324 2473
subst 2303 2304 106 2313 2474
mp 2300 2301 2475
intro 2476
mp 2298 186 2477
intro 2478
gen 2479
mp 95 186 2480
intro 2481
dne 2482
mp 2292 186 2483
intro 2484
gen 2485
mp 110 186 2486
intro 2487
dne 2488
intro 2489
intro 2490
gen 2491
gen 2492
gen 2493
gen 2494
mp 124 2286 2495
intro 2496
= 107 20
imp 2498 84
all 2499
imp 2500 84
= 1965 91
imp 2502 84
all 2503
imp 2504 84
= 2426 20
spec 2503 11 186
+ 153 21
= 2508 0
= 2508 16
= 0 106
= 0 1725
refl 2317
law 2513
subst 2512 2317 91 186 2514
refl 91
law 2516
subst 2511 91 2317 2515 2517
+ 0 2336
+ 2317 0
+ 1725 8
= 0 2521
= 2521 0
+ 2336 0
+ 20 153
+ 2525 8
= 2526 0
+ 8 2094
spec 35 106 2341
+ 20 2304
= 2530 28
spec 1967 0 1968
refl 2427
law 2533
subst 2531 107 2094 2532 2534
+ 2525 0
+ 20 1965
= 2536 2537
spec 2375 106 2376
spec 2538 0 2539
subst 2527 2427 2528 2535 2540
subst 2527 2528 2519 2529 2541
= 2521 16
spec 1967 8 1968
refl 2520
law 2545
subst 2543 2317 2336 2544 2546
subst 2523 2524 2519 2542 2547
subst 2522 2520 2519 2548 2546
+ 106 16
+ 153 2166
= 2551 0
+ 8 1725
= 2553 11
refl 2390
law 2555
subst 2554 2317 2336 2544 2556
spec 2071 0 2072
spec 2418 8 2558
subst 2552 2390 2519 2557 2559
= 2508 1965
refl 2426
law 2562
subst 2561 11 16 2221 2563
subst 2509 2550 2519 2560 2564
subst 2509 2519 2520 2549 2565
subst 2510 2317 91 2518 2566
subst 2509 92 20 2324 2567
mp 2506 2507 2568
intro 2569
mp 2505 186 2570
intro 2571
gen 2572
mp 95 186 2573
intro 2574
dne 2575
mp 2501 186 2576
intro 2577
gen 2578
mp 95 186 2579
intro 2580
dne 2581
intro 2582
intro 2583
gen 2584
gen 2585
gen 2586
mp 105 2497 2587
intro 2588
= 1007 0
spec 85 1 186
= 1055 0
subst 2592 8 0 186 1009
mp 2590 2591 2593
intro 2594
intro 2595
gen 2596
gen 2597
mp 90 2589 2598
intro 2599
* 133 8
= 2601 0
* 0 21
* 8 133
= 2604 0
* 0 20
+ 2606 64
* 8 91
* 8 20
+ 2608 2609
= 2610 0
+ 70 64
+ 1925 2609
= 2613 1927
spec 66 0 186
spec 65 8 2615
refl 2612
law 2617
subst 2614 64 59 2616 2618
+ 0 2609
= 2610 2620
spec 65 20 2615
refl 2607
law 2623
subst 2621 2606 70 2622 2624
subst 2611 2612 77 2619 2625
* 8 92
+ 2608 59
= 2627 2628
spec 74 0 186
spec 73 20 2630
spec 2629 8 2631
subst 2605 2607 77 2626 2632
* 133 0
* 0 133
= 2634 2635
spec 66 21 186
spec 2636 0 2637
subst 2602 2603 77 2633 2638
gen 2639
gen 2640
gen 2641
mp 81 2600 2642
intro 2643
* 20 2189
* 20 141
+ 69 2646
= 2645 2647
imp 72 2648
all 2649
* 8 2
* 8 1
+ 59 2652
= 2651 2653
ind 72
* 20 1007
= 2656 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2660 2661
* 20 1
= 0 2663
mul0 8
law 2665
refl 2652
law 2667
subst 2664 2652 1 2666 2668
refl 2659
law 2670
subst 2662 1 2652 2669 2671
= 0 2660
add0 59
law 2674
subst 2673 2659 59 2675 2671
subst 2658 2659 2653 2672 2676
= 2656 70
refl 2651
law 2679
subst 2678 2 0 870 2680
subst 2657 59 2653 2677 2681
mp 2654 2655 2682
* 91 2202
= 2684 0
* 20 12
s 21
* 91 2687
= 2688 0
+ 68 20
* 91 21
+ 2691 91
= 2692 0
+ 71 20
* 91 20
+ 2695 1925
+ 2696 91
= 2697 0
+ 70 20
+ 69 2699
+ 1925 91
+ 2695 2701
+ 2695 0
= 2702 2703
* 91 9
= 0 2705
mulS 20 0
law 2707
refl 2646
law 2709
subst 2706 2646 2699 2708 2710
refl 2700
law 2712
subst 2704 2699 2646 2711 2713
+ 2696 0
+ 2695 1927
= 2715 2716
* 106 91
+ 2718 8
+ 2719 0
+ 2718 11
= 2720 2721
all 2722
spec 26 69 186
spec 2723 70 2724
spec 2717 20 2725
subst 2698 2700 2647 2714 2726
= 2692 2172
refl 2690
law 2729
subst 2728 68 71 186 2730
subst 2693 2694 2647 2727 2731
mulS 20 11
law 2733
subst 2689 2690 2647 2732 2734
* 91 0
= 2684 2736
addS 8 0
law 2738
refl 2645
law 2740
subst 2737 2189 12 2739 2741
subst 2685 2686 2647 2735 2742
intro 2743
gen 2744
mp 2650 2683 2745
gen 2746
gen 2747
mp 75 2644 2748
intro 2749
* 8 141
* 141 8
= 2751 2752
imp 65 2753
all 2754
* 0 1
= 2756 51
ind 65
= 2652 0
= 0 261
refl 51
law 2761
subst 2760 51 1 1028 2762
mul0 0
law 2764
subst 2759 1 51 2763 2765
mp 2757 2758 2766
* 20 9
= 2768 0
+ 59 8
+ 69 20
= 2771 0
+ 64 8
* 9 20
= 0 2774
spec 62 0 186
spec 61 8 2776
refl 2752
law 2778
subst 2775 2752 2773 2777 2779
= 2771 45
refl 2770
law 2782
subst 2781 59 64 186 2783
subst 2772 2773 2752 2780 2784
mulS 8 0
law 2786
subst 2769 2770 2752 2785 2787
intro 2788
gen 2789
mp 2755 2767 2790
gen 2791
mp 67 2750 2792
intro 2793
* 9 141
+ 2751 141
= 2795 2796
imp 61 2797
all 2798
* 141 1
+ 2756 1
= 2800 2801
ind 61
* 9 1
= 2804 0
+ 2652 1
= 0 2806
add0 2756
law 2808
refl 2801
law 2810
subst 2807 2801 2756 2809 2811
= 0 2652
refl 2756
law 2814
subst 2813 2756 1 2765 2815
subst 1217 2756 2801 2812 2816
mul0 141
law 2818
subst 2805 1 2801 2817 2819
mp 2802 2803 2820
* 188 9
= 2822 0
+ 58 9
* 188 8
+ 2825 188
= 2826 0
+ 60 9
+ 69 8
+ 2829 188
= 2830 0
+ 60 8
s 2832
+ 2829 20
s 2834
= 2835 0
+ 2770 0
s 2837
+ 2771 8
s 2839
= 2840 0
+ 2770 141
+ 2771 9
= 2843 2191
= 0 2768
refl 2751
law 2846
subst 2845 2751 2770 2787 2847
refl 2842
law 2849
subst 2844 2770 2751 2848 2850
= 0 2843
addS 2770 0
law 2853
subst 2852 2842 2838 2854 2850
subst 2841 2842 2796 2851 2855
= 2835 141
+ 2829 0
+ 2661 8
= 2858 2859
+ 2695 8
+ 2861 0
+ 2703 8
= 2862 2863
all 2864
spec 32 59 186
spec 2865 0 2866
spec 2860 8 2867
refl 2833
law 2869
subst 2857 2832 2837 2868 2870
subst 2836 2838 2796 2856 2871
addS 60 8
law 2873
subst 2831 2833 2796 2872 2874
= 2826 2195
refl 2824
law 2877
subst 2876 58 60 186 2878
subst 2827 2828 2796 2875 2879
mulS 9 0
law 2881
subst 2823 2824 2796 2880 2882
intro 2883
gen 2884
mp 2799 2821 2885
gen 2886
mp 63 2794 2887
intro 2888
* 54 141
= 2890 141
imp 56 2891
all 2892
* 54 1
= 2894 1
ind 56
mul0 54
law 2897
mp 2895 2896 2898
* 54 9
= 2900 0
+ 250 54
= 2902 0
s 414
+ 250 1
s 2905
= 2906 0
s 55
s 250
= 2909 141
refl 2908
law 2911
subst 2910 55 0 186 2912
= 2906 141
add0 55
law 2915
refl 2904
law 2917
subst 2914 414 55 2916 2918
subst 2907 2908 141 2913 2919
addS 55 1
law 2921
subst 2903 2904 141 2920 2922
mulS 54 0
law 2924
subst 2901 1315 141 2923 2925
intro 2926
gen 2927
mp 2893 2899 2928
mp 57 2889 2929
intro 2930
* 1 141
= 2932 1
imp 52 2933
all 2934
* 1 1
= 2936 1
ind 52
mul0 1
law 2939
mp 2937 2938 2940
* 1 9
= 2942 0
+ 261 1
= 2944 0
add0 51
law 2946
subst 2945 51 1 186 2947
mulS 1 0
law 2949
subst 2943 790 1 2948 2950
intro 2951
gen 2952
mp 2935 2941 2953
mp 53 2931 2954
intro 2955
= 92 28
= 91 20
imp 2957 2958
= 107 11
imp 2960 1719
all 2961
spec 43 20 186
spec 2962 8 2963
spec 2959 0 2964
= 114 0
+ 8 91
= 2967 0
spec 17 8 2144
subst 2968 16 11 2969 186
= 92 2172
spec 18 20 186
spec 2971 0 2972
subst 2966 45 11 2970 2973
mp 39 2965 2974
intro 2975
gen 2976
gen 2977
gen 2978
mp 50 2956 2979
intro 2980
+ 20 141
= 2982 2189
imp 2983 40
imp 41 2984
all 2985
= 1007 2
imp 2987 82
ind 41
subst 2592 2 0 870 186
subst 132 1007 0 2990 2209
intro 2991
mp 2988 2989 2992
s 28
= 2994 12
inj 28 11
law 2996
s 114
= 2998 0
+ 91 9
= 3000 0
subst 3001 2189 12 2739 186
= 0 3000
addS 20 0
law 3004
refl 2982
law 3006
subst 3003 2982 2994 3005 3007
subst 2999 2982 12 3002 3008
mp 2995 2997 3009
mp 39 186 3010
intro 3011
intro 3012
gen 3013
mp 2986 2993 3014
gen 3015
gen 3016
mp 44 2981 3017
intro 3018
+ 91 21
= 3020 0
+ 133 8
= 3022 0
+ 2166 0
+ 2167 0
+ 20 92
= 3025 3026
spec 2375 20 2376
spec 3027 0 3028
= 3022 16
spec 2971 8 2972
refl 22
law 3032
subst 3030 21 2166 3031 3033
subst 3023 3024 34 3029 3034
= 0 3022
+ 133 0
+ 91 28
= 3037 3038
= 2520 2426
all 3040
spec 26 20 186
spec 3041 8 3042
spec 3039 0 3043
subst 3036 22 23 3044 3033
subst 3021 22 34 3035 3045
gen 3046
gen 3047
gen 3048
mp 38 3019 3049
intro 3050
+ 20 16
+ 114 20
= 0 3053
spec 3041 0 3042
spec 2374 8 3055
refl 29
law 3057
subst 3054 29 3052 3056 3058
= 3020 92
refl 23
law 3061
subst 3060 11 16 2221 3062
subst 3021 3052 29 3059 3063
subst 3023 23 29 3064 3044
gen 3065
gen 3066
gen 3067
mp 33 3051 3068
intro 3069
+ 21 141
+ 20 2189
= 3071 3072
imp 24 3073
all 3074
+ 11 1
+ 8 2
= 3076 3077
ind 24
+ 21 1
= 3080 0
= 21 28
= 0 1007
refl 2
law 3084
subst 3083 2 0 870 3085
refl 11
law 3087
subst 3082 0 2 3086 3088
add0 11
law 3090
subst 3081 11 3077 3089 3091
mp 3078 3079 3092
+ 133 9
= 3094 0
s 22
s 3022
= 3097 0
s 23
s 3020
= 3100 0
+ 20 12
+ 91 2687
= 3103 92
= 0 2202
subst 3105 2189 12 2739 2270
refl 3102
law 3107
subst 3104 12 2189 3106 3108
= 0 3103
addS 20 11
law 3111
subst 3110 3102 3099 3112 3108
subst 3101 3102 3072 3109 3113
= 3097 141
refl 3096
law 3116
subst 3115 22 23 186 3117
subst 3098 3099 3072 3114 3118
addS 21 0
law 3120
subst 3095 3096 3072 3119 3121
intro 3122
gen 3123
mp 3075 3093 3124
gen 3125
gen 3126
mp 27 3070 3127
intro 3128
+ 141 8
= 2189 3130
imp 17 3131
all 3132
= 2 5
ind 17
= 0 1001
refl 5
law 3137
subst 3136 5 0 2129 3138
subst 2590 0 5 3139 870
mp 3134 3135 3140
= 2687 0
s 16
+ 9 20
= 0 3144
spec 14 0 186
spec 13 8 3146
refl 3130
law 3148
subst 3145 3130 3143 3147 3149
= 2687 141
refl 12
law 3152
subst 3151 11 16 186 3153
subst 3142 3143 3130 3150 3154
subst 2203 12 3130 3155 2739
intro 3156
gen 3157
mp 3133 3141 3158
gen 3159
mp 19 3129 3160
intro 3161
+ 9 141
s 2189
= 3163 3164
imp 13 3165
all 3166
+ 141 1
= 3168 2149
ind 13
+ 9 1
= 3171 0
= 9 141
refl 141
law 3174
subst 3173 0 2 3086 3175
add0 141
law 3177
subst 3172 141 2149 3176 3178
mp 3169 3170 3179
+ 188 9
= 3181 0
s 10
s 2204
= 3184 0
s 12
s 2687
= 3187 141
refl 3186
law 3189
subst 3188 12 2189 3106 3190
= 3184 141
refl 3183
law 3193
subst 3192 10 12 186 3194
subst 3185 3186 3164 3191 3195
addS 9 0
law 3197
subst 3182 3183 3164 3196 3198
intro 3199
gen 3200
mp 3167 3180 3201
gen 3202
mp 15 3162 3203
intro 3204
+ 1 141
= 3206 141
imp 6 3207
all 3208
ind 6
mp 613 3210 876
+ 1 9
= 3212 0
s 5
s 1001
= 3215 141
refl 3214
law 3217
subst 3216 5 0 186 3218
addS 1 0
law 3220
subst 3213 3214 141 3219 3221
intro 3222
gen 3223
mp 3209 3211 3224
mp 7 3205 3225
intro 3226
gen 870
mp 4 3227 3228"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((n1 = n0) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → ((n1 = n0) → False))))))) :=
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
