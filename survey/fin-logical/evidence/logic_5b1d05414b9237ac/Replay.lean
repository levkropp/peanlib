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
+ 0 10
+ 0 2
= 17 18
= 10 2
imp 19 20
imp 20 19
imp 22 6
imp 21 23
imp 24 6
imp 16 25
imp 9 26
all 27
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
= 21 28
imp 88 228
imp 228 88
hyp
= 11 96
imp 232 83
all 233
imp 234 83
imp 235 187
imp 105 236
spec 173 8 231
spec 237 0 238
imp 178 83
spec 184 0 231
spec 183 8 241
+ 119 20
s 243
+ 244 0
= 245 243
imp 246 83
all 247
imp 248 83
spec 143 29 231
+ 188 9
+ 251 0
= 252 243
imp 253 83
all 254
imp 255 83
= 245 251
imp 257 83
all 258
imp 259 83
+ 117 96
s 261
+ 262 0
+ 210 130
= 263 264
imp 265 83
all 266
imp 267 83
+ 264 0
= 269 8
imp 270 83
all 271
imp 272 83
= 263 8
imp 274 83
all 275
imp 276 83
imp 273 277
imp 268 278
+ 207 96
+ 280 111
s 281
+ 282 0
= 283 20
imp 284 83
all 285
imp 286 83
= 283 8
imp 288 83
all 289
imp 290 83
imp 92 291
imp 287 292
all 293
+ 21 147
s 29
spec 109 296 231
spec 294 295 297
spec 279 29 298
+ 296 1
= 300 295
spec 258 1 231
+ 244 1
= 303 0
* 54 8
* 54 20
* 1 96
+ 307 54
+ 306 308
+ 305 309
+ 55 310
= 0 251
= 251 0
+ 307 1
+ 306 314
+ 305 315
+ 51 316
* 1 8
+ 199 308
+ 318 319
+ 55 320
+ 317 321
+ 316 320
= 323 310
+ 1 54
= 325 54
* 54 96
* 1 111
+ 328 1
+ 327 329
+ 306 330
+ 328 54
+ 307 332
+ 199 333
+ 331 334
+ 327 332
+ 306 336
= 335 337
+ 51 331
+ 55 334
+ 339 340
+ 55 337
= 341 342
imp 338 343
imp 326 344
* 54 111
* 1 207
+ 347 1
+ 346 348
+ 327 349
+ 347 54
+ 328 351
+ 307 352
+ 350 353
= 354 8
+ 51 350
+ 55 353
+ 356 357
+ 55 8
= 358 359
imp 355 360
imp 326 361
all 362
= 325 20
* 54 207
* 1 206
+ 366 1
+ 365 367
+ 346 368
+ 366 54
+ 347 370
+ 328 371
+ 369 372
= 373 8
+ 51 369
+ 55 372
+ 375 376
= 377 217
imp 374 378
imp 364 379
all 380
all 381
* 54 206
v n7
* 1 384
+ 385 1
+ 383 386
+ 365 387
+ 388 96
= 389 8
+ 51 388
+ 55 96
+ 391 392
= 393 217
imp 390 394
imp 364 395
all 396
all 397
all 398
+ 51 111
+ 400 392
= 401 217
imp 211 402
imp 364 403
all 404
all 405
all 406
all 407
+ 1 207
= 409 20
+ 400 215
= 411 217
imp 211 412
imp 410 413
all 414
all 415
all 416
all 417
all 418
spec 226 1 231
spec 419 54 420
spec 408 316 421
spec 399 320 422
spec 382 54 423
spec 363 310 424
spec 345 0 425
spec 6 54 231
mp 326 426 427
+ 315 319
= 429 309
+ 54 1
= 431 54
+ 330 333
= 433 336
+ 55 330
+ 51 333
+ 435 436
+ 55 336
= 437 438
imp 434 439
imp 432 440
+ 349 352
= 442 8
+ 55 349
+ 51 352
+ 444 445
= 446 359
imp 443 447
imp 432 448
all 449
= 431 20
+ 368 371
= 452 8
+ 55 368
+ 51 371
+ 454 455
= 456 217
imp 453 457
imp 451 458
all 459
all 460
+ 387 96
= 462 8
+ 55 387
+ 51 96
+ 464 465
= 466 217
imp 463 467
imp 451 468
all 469
all 470
all 471
+ 55 111
+ 473 465
= 474 217
imp 211 475
imp 451 476
all 477
all 478
all 479
all 480
+ 54 207
= 482 20
+ 473 215
= 484 217
imp 211 485
imp 483 486
all 487
all 488
all 489
all 490
all 491
spec 226 54 231
spec 492 1 493
spec 481 315 494
spec 472 319 495
spec 461 54 496
spec 450 309 497
spec 441 8 498
spec 3 54 231
mp 432 499 500
+ 314 308
= 502 308
+ 329 332
= 504 332
+ 55 329
+ 51 332
+ 506 507
+ 55 332
= 508 509
imp 505 510
imp 432 511
+ 348 351
= 513 8
+ 55 348
+ 51 351
+ 515 516
= 517 359
imp 514 518
imp 432 519
all 520
+ 367 370
= 522 8
+ 55 367
+ 51 370
+ 524 525
= 526 217
imp 523 527
imp 451 528
all 529
all 530
+ 386 96
= 532 8
+ 55 386
+ 534 465
= 535 217
imp 533 536
imp 451 537
all 538
all 539
all 540
spec 481 314 494
spec 541 308 542
spec 531 54 543
spec 521 308 544
spec 512 20 545
mp 432 546 500
+ 1 1
= 548 1
+ 51 1
+ 51 54
+ 550 551
= 552 551
imp 326 553
imp 549 554
= 325 8
+ 51 8
= 552 557
imp 556 558
imp 549 559
all 560
= 548 20
= 552 217
imp 556 563
imp 562 564
all 565
all 566
+ 1 96
= 568 8
+ 550 465
= 570 217
imp 569 571
imp 562 572
all 573
all 574
all 575
+ 400 465
= 577 217
imp 211 578
imp 562 579
all 580
all 581
all 582
all 583
spec 419 1 420
spec 584 1 585
spec 576 54 586
spec 567 1 587
spec 561 54 588
spec 555 96 589
spec 3 1 231
mp 549 590 591
mp 326 592 427
mp 503 547 593
mp 430 501 594
mp 324 428 595
= 147 321
= 21 317
+ 318 331
= 188 599
= 9 0
+ 599 0
= 251 602
imp 601 603
imp 600 604
= 130 0
= 264 11
imp 606 607
imp 211 608
all 609
+ 207 111
= 611 8
+ 611 20
= 613 11
imp 187 614
imp 612 615
all 616
all 617
spec 194 21 231
spec 618 147 619
spec 610 317 620
spec 605 321 621
= 188 0
+ 318 315
+ 51 624
+ 199 314
+ 305 626
+ 51 627
+ 625 628
+ 624 627
= 630 316
+ 199 330
+ 307 329
+ 306 633
+ 632 634
= 635 331
+ 51 632
+ 51 634
+ 637 638
= 639 339
imp 636 640
imp 549 641
+ 307 349
+ 328 348
+ 327 644
+ 643 645
= 646 8
+ 51 643
+ 51 645
+ 648 649
= 650 557
imp 647 651
imp 549 652
all 653
+ 328 368
+ 347 367
+ 346 656
+ 655 657
= 658 8
+ 51 655
+ 51 657
+ 660 661
= 662 217
imp 659 663
imp 562 664
all 665
all 666
+ 347 387
+ 668 96
= 669 8
+ 51 668
+ 671 465
= 672 217
imp 670 673
imp 562 674
all 675
all 676
all 677
spec 584 624 585
spec 678 627 679
spec 667 1 680
spec 654 316 681
spec 642 0 682
mp 549 683 591
+ 315 626
= 685 315
+ 330 633
= 687 330
+ 51 330
+ 55 633
+ 689 690
= 691 435
imp 688 692
imp 326 693
+ 349 644
= 695 8
+ 51 349
+ 55 644
+ 697 698
= 699 359
imp 696 700
imp 326 701
all 702
+ 368 656
= 704 8
+ 51 368
+ 55 656
+ 706 707
= 708 217
imp 705 709
imp 364 710
all 711
all 712
+ 51 387
+ 714 392
= 715 217
imp 463 716
imp 364 717
all 718
all 719
all 720
spec 408 315 421
spec 721 626 722
spec 713 54 723
spec 703 315 724
spec 694 8 725
mp 326 726 427
+ 314 314
= 728 314
+ 329 329
= 730 329
+ 51 329
+ 506 732
= 733 506
imp 731 734
imp 432 735
+ 348 348
= 737 8
+ 51 348
+ 515 739
= 740 359
imp 738 741
imp 432 742
all 743
+ 367 367
= 745 8
+ 51 367
+ 524 747
= 748 217
imp 746 749
imp 451 750
all 751
all 752
spec 541 314 542
spec 753 54 754
spec 744 314 755
spec 736 20 756
mp 432 757 500
+ 550 550
= 759 550
imp 549 760
imp 549 761
= 548 8
= 759 557
imp 763 764
imp 549 765
all 766
= 759 217
imp 763 768
imp 562 769
all 770
all 771
spec 576 1 586
spec 772 1 773
spec 767 1 774
spec 762 96 775
mp 549 776 591
mp 549 777 591
mp 729 758 778
mp 686 727 779
mp 631 684 780
= 8 628
= 20 625
+ 318 632
= 96 784
+ 784 0
= 188 786
imp 187 787
imp 785 788
= 111 8
= 96 0
= 210 11
imp 791 792
imp 790 793
all 794
= 207 8
+ 207 20
= 797 11
imp 187 798
imp 796 799
all 800
all 801
spec 194 20 231
spec 802 8 803
spec 795 625 804
spec 789 628 805
= 0 784
= 784 0
+ 1 20
spec 6 20 231
+ 1 624
+ 1 632
= 812 5
= 632 0
+ 1 315
+ 1 330
= 816 5
= 330 0
+ 20 1
add0 20
law 820
+ 20 314
+ 96 329
= 823 97
= 329 0
add0 1
law 826
= 329 2
spec 52 96 231
refl 314
law 830
subst 828 307 1 829 831
subst 825 548 1 827 832
refl 822
law 834
subst 824 314 1 833 835
+ 0 329
= 330 837
spec 56 20 231
refl 315
law 840
subst 838 306 20 839 841
subst 818 822 819 836 842
subst 818 819 20 821 843
refl 815
law 845
subst 817 315 20 844 846
+ 0 330
= 632 848
spec 52 8 231
refl 624
law 851
subst 849 318 1 850 852
subst 814 815 809 847 853
subst 814 809 20 810 854
refl 811
law 856
subst 813 624 20 855 857
+ 0 632
= 784 859
spec 52 0 231
refl 625
law 862
subst 860 51 1 861 863
subst 808 811 809 858 864
subst 808 809 20 810 865
subst 807 625 20 866 863
mp 783 806 867
+ 318 634
= 0 869
= 869 0
+ 1 8
spec 6 8 231
+ 1 627
+ 1 634
= 875 5
= 634 0
+ 8 1
add0 8
law 879
+ 8 626
+ 20 633
= 882 28
= 633 0
+ 1 314
+ 1 329
= 886 5
refl 885
law 888
subst 887 314 1 833 889
= 633 837
spec 52 20 231
refl 626
law 893
subst 891 199 1 892 894
subst 884 885 548 890 895
subst 884 548 1 827 896
refl 881
law 898
subst 883 626 1 897 899
+ 0 633
= 634 901
spec 56 8 231
refl 627
law 904
subst 902 305 8 903 905
subst 877 881 878 900 906
subst 877 878 8 880 907
refl 874
law 909
subst 876 627 8 908 910
+ 0 634
= 869 912
refl 628
law 914
subst 913 51 1 861 915
subst 871 874 872 911 916
subst 871 872 8 873 917
subst 870 628 8 918 915
mp 782 868 919
subst 623 629 317 781 920
mp 598 622 921
+ 54 8
= 923 0
+ 51 320
+ 318 626
+ 55 926
+ 925 927
+ 320 926
= 929 320
+ 199 633
+ 334 931
= 932 334
+ 51 334
+ 55 931
+ 934 935
= 936 340
imp 933 937
imp 326 938
+ 307 644
+ 353 940
= 941 8
+ 51 353
+ 55 940
+ 943 944
= 945 359
imp 942 946
imp 326 947
all 948
+ 328 656
+ 372 950
= 951 8
+ 51 372
+ 55 950
+ 953 954
= 955 217
imp 952 956
imp 364 957
all 958
all 959
+ 385 54
+ 366 961
+ 347 962
+ 963 96
= 964 8
+ 51 963
+ 966 392
= 967 217
imp 965 968
imp 364 969
all 970
all 971
all 972
spec 408 320 421
spec 973 926 974
spec 960 54 975
spec 949 320 976
spec 939 0 977
mp 326 978 427
+ 319 626
= 980 319
+ 333 633
= 982 333
+ 51 633
+ 436 984
= 985 436
imp 983 986
imp 549 987
+ 352 644
= 989 8
+ 51 644
+ 445 991
= 992 557
imp 990 993
imp 549 994
all 995
+ 371 656
= 997 8
+ 51 656
+ 455 999
= 1000 217
imp 998 1001
imp 562 1002
all 1003
all 1004
+ 962 96
= 1006 8
+ 51 962
+ 1008 465
= 1009 217
imp 1007 1010
imp 562 1011
all 1012
all 1013
all 1014
spec 584 319 585
spec 1015 626 1016
spec 1005 1 1017
spec 996 319 1018
spec 988 8 1019
mp 549 1020 591
+ 308 314
= 1022 308
+ 332 329
= 1024 332
+ 507 732
= 1026 507
imp 1025 1027
imp 549 1028
+ 351 348
= 1030 8
+ 516 739
= 1032 557
imp 1031 1033
imp 549 1034
all 1035
+ 370 367
= 1037 8
+ 525 747
= 1039 217
imp 1038 1040
imp 562 1041
all 1042
all 1043
+ 961 96
= 1045 8
+ 51 961
+ 1047 465
= 1048 217
imp 1046 1049
imp 562 1050
all 1051
all 1052
all 1053
spec 584 308 585
spec 1054 314 1055
spec 1044 1 1056
spec 1036 308 1057
spec 1029 20 1058
mp 549 1059 591
+ 551 550
= 1061 551
imp 432 1062
imp 549 1063
= 431 8
= 1061 557
imp 1065 1066
imp 549 1067
all 1068
= 1061 217
imp 1065 1070
imp 562 1071
all 1072
all 1073
+ 54 96
= 1075 8
+ 551 465
= 1077 217
imp 1076 1078
imp 562 1079
all 1080
all 1081
all 1082
spec 584 54 585
spec 1083 1 1084
spec 1074 1 1085
spec 1069 54 1086
spec 1064 96 1087
mp 549 1088 591
mp 432 1089 500
mp 1023 1060 1090
mp 981 1021 1091
mp 930 979 1092
= 0 927
= 54 925
+ 318 334
= 54 1096
+ 1096 0
= 923 1098
imp 88 1099
imp 1097 1100
= 54 8
+ 54 20
= 1103 11
imp 187 1104
imp 1102 1105
all 1106
all 1107
spec 194 54 231
spec 1108 0 1109
spec 1107 925 1110
spec 1101 927 1111
= 54 320
= 54 0
+ 318 0
= 54 1115
imp 1114 1116
spec 204 0 231
spec 203 54 1118
spec 1117 320 1119
= 54 319
= 54 200
imp 1114 1122
+ 307 0
= 8 1124
imp 88 1125
all 1126
spec 204 8 231
spec 1127 54 1128
spec 1123 319 1129
= 54 308
= 54 1124
imp 1114 1132
+ 328 0
= 8 1134
imp 88 1135
all 1136
spec 204 20 231
spec 1137 54 1138
spec 1133 308 1139
= 54 54
= 54 1134
imp 1114 1142
+ 347 0
= 8 1144
imp 88 1145
all 1146
spec 204 96 231
spec 1147 54 1148
spec 1143 54 1149
refl 54
law 1151
mp 1141 1150 1152
mp 1131 1140 1153
mp 1121 1130 1154
mp 1113 1120 1155
mp 1095 1112 1156
+ 305 931
= 0 1158
= 1158 0
add0 0
law 1161
+ 0 926
+ 8 931
= 1164 11
= 931 0
+ 1 626
+ 1 633
= 1168 5
refl 1167
law 1170
subst 1169 626 1 897 1171
= 931 901
refl 926
law 1174
subst 1173 318 1 850 1175
subst 1166 1167 548 1172 1176
subst 1166 548 1 827 1177
refl 1163
law 1179
subst 1165 926 1 1178 1180
+ 0 931
= 1158 1182
spec 56 0 231
refl 927
law 1185
subst 1183 55 0 1184 1186
subst 1160 1163 2 1181 1187
subst 1160 2 0 1162 1188
subst 1159 927 0 1189 1186
mp 1094 1157 1190
subst 924 928 321 1093 1191
spec 197 0 231
subst 601 196 321 1192 1193
mp 597 922 1194
subst 313 322 311 596 1195
refl 295
law 1197
subst 312 295 311 1196 1198
+ 51 926
+ 311 1200
+ 310 926
= 1202 310
+ 337 931
= 1204 337
+ 51 931
+ 342 1206
= 1207 342
imp 1205 1208
imp 432 1209
+ 346 351
+ 327 1211
+ 1212 940
= 1213 8
+ 55 1212
+ 51 940
+ 1215 1216
= 1217 359
imp 1214 1218
imp 432 1219
all 1220
+ 365 370
+ 346 1222
+ 1223 950
= 1224 8
+ 55 1223
+ 51 950
+ 1226 1227
= 1228 217
imp 1225 1229
imp 451 1230
all 1231
all 1232
+ 383 961
+ 365 1234
+ 1235 96
= 1236 8
+ 55 1235
+ 1238 465
= 1239 217
imp 1237 1240
imp 451 1241
all 1242
all 1243
all 1244
spec 481 310 494
spec 1245 926 1246
spec 1233 54 1247
spec 1221 310 1248
spec 1210 0 1249
mp 432 1250 500
+ 309 626
= 1252 309
+ 336 633
= 1254 336
+ 438 984
= 1256 438
imp 1255 1257
imp 432 1258
+ 1211 644
= 1260 8
+ 55 1211
+ 1262 991
= 1263 359
imp 1261 1264
imp 432 1265
all 1266
+ 1222 656
= 1268 8
+ 55 1222
+ 1270 999
= 1271 217
imp 1269 1272
imp 451 1273
all 1274
all 1275
+ 1234 96
= 1277 8
+ 55 1234
+ 1279 465
= 1280 217
imp 1278 1281
imp 451 1282
all 1283
all 1284
all 1285
spec 481 309 494
spec 1286 626 1287
spec 1276 54 1288
spec 1267 309 1289
spec 1259 8 1290
mp 432 1291 500
+ 509 732
= 1293 509
imp 1025 1294
imp 432 1295
+ 55 351
+ 1297 739
= 1298 359
imp 1031 1299
imp 432 1300
all 1301
+ 55 370
+ 1303 747
= 1304 217
imp 1038 1305
imp 451 1306
all 1307
all 1308
+ 55 961
+ 1310 465
= 1311 217
imp 1046 1312
imp 451 1313
all 1314
all 1315
all 1316
spec 481 308 494
spec 1317 314 1318
spec 1309 54 1319
spec 1302 308 1320
spec 1296 20 1321
mp 432 1322 500
mp 1023 1323 1090
mp 1253 1292 1324
mp 1203 1251 1325
= 1 1200
= 296 311
+ 305 337
= 244 1329
= 1 0
+ 1329 0
= 303 1332
imp 1331 1333
imp 1330 1334
= 262 8
+ 262 1
= 1337 11
imp 1331 1338
imp 1336 1339
all 1340
= 282 8
+ 282 20
= 1343 11
imp 187 1344
imp 1342 1345
all 1346
all 1347
spec 194 296 231
spec 1348 1 1349
spec 1341 311 1350
spec 1335 1200 1351
= 244 0
+ 54 29
+ 54 243
= 1355 0
+ 55 316
+ 925 1357
+ 320 316
= 1359 310
+ 334 331
= 1361 337
+ 55 331
+ 934 1363
= 1364 342
imp 1362 1365
imp 326 1366
+ 353 350
= 1368 8
+ 55 350
+ 943 1370
= 1371 359
imp 1369 1372
imp 326 1373
all 1374
+ 372 369
= 1376 8
+ 55 369
+ 953 1378
= 1379 217
imp 1377 1380
imp 364 1381
all 1382
all 1383
spec 973 316 974
spec 1384 54 1385
spec 1375 310 1386
spec 1367 0 1387
mp 326 1388 427
+ 319 315
= 1390 309
+ 333 330
= 1392 336
+ 436 435
= 1394 438
imp 1393 1395
imp 326 1396
+ 352 349
= 1398 8
+ 445 444
= 1400 359
imp 1399 1401
imp 326 1402
all 1403
+ 371 368
= 1405 8
+ 455 454
= 1407 217
imp 1406 1408
imp 364 1409
all 1410
all 1411
+ 1008 392
= 1413 217
imp 1007 1414
imp 364 1415
all 1416
all 1417
all 1418
spec 408 319 421
spec 1419 315 1420
spec 1412 54 1421
spec 1404 309 1422
spec 1397 8 1423
mp 326 1424 427
+ 507 506
= 1426 509
imp 1025 1427
imp 326 1428
+ 516 515
= 1430 359
imp 1031 1431
imp 326 1432
all 1433
+ 525 524
= 1435 217
imp 1038 1436
imp 364 1437
all 1438
all 1439
+ 1047 392
= 1441 217
imp 1046 1442
imp 364 1443
all 1444
all 1445
all 1446
spec 408 308 421
spec 1447 314 1448
spec 1440 54 1449
spec 1434 308 1450
spec 1429 20 1451
mp 326 1452 427
mp 1023 1453 1090
mp 1391 1425 1454
mp 1360 1389 1455
= 29 1357
= 243 0
= 1355 1098
imp 1458 1459
imp 1097 1460
= 261 0
+ 54 261
= 1463 11
imp 1462 1464
imp 1102 1465
all 1466
spec 1108 29 1109
spec 1467 925 1468
spec 1461 1357 1469
mp 1095 1470 1156
+ 55 624
+ 1472 628
+ 55 632
+ 1474 638
= 1475 1363
imp 636 1476
imp 432 1477
+ 55 643
+ 1479 649
= 1480 359
imp 647 1481
imp 432 1482
all 1483
+ 55 655
+ 1485 661
= 1486 217
imp 659 1487
imp 451 1488
all 1489
all 1490
+ 55 668
+ 1492 465
= 1493 217
imp 670 1494
imp 451 1495
all 1496
all 1497
all 1498
spec 481 624 494
spec 1499 627 1500
spec 1491 54 1501
spec 1484 316 1502
spec 1478 0 1503
mp 432 1504 500
mp 631 1505 780
= 28 1472
+ 305 632
= 119 1508
+ 1508 0
= 243 1510
imp 187 1511
imp 1509 1512
= 117 8
= 261 11
imp 791 1515
imp 1514 1516
all 1517
= 280 8
+ 280 20
= 1520 11
imp 187 1521
imp 1519 1522
all 1523
all 1524
spec 194 28 231
spec 1525 8 1526
spec 1518 1472 1527
spec 1513 628 1528
= 119 0
+ 625 927
+ 624 926
= 1532 624
+ 632 931
= 1534 632
+ 637 935
= 1536 1474
imp 1535 1537
imp 326 1538
+ 643 940
= 1540 8
+ 648 944
= 1542 359
imp 1541 1543
imp 326 1544
all 1545
+ 655 950
= 1547 8
+ 660 954
= 1549 217
imp 1548 1550
imp 364 1551
all 1552
all 1553
+ 671 392
= 1555 217
imp 670 1556
imp 364 1557
all 1558
all 1559
all 1560
spec 408 624 421
spec 1561 926 1562
spec 1554 54 1563
spec 1546 624 1564
spec 1539 0 1565
mp 326 1566 427
+ 689 984
= 1568 689
imp 688 1569
imp 549 1570
+ 697 991
= 1572 557
imp 696 1573
imp 549 1574
all 1575
+ 706 999
= 1577 217
imp 705 1578
imp 562 1579
all 1580
all 1581
+ 714 465
= 1583 217
imp 463 1584
imp 562 1585
all 1586
all 1587
all 1588
spec 584 315 585
spec 1589 626 1590
spec 1582 1 1591
spec 1576 315 1592
spec 1571 8 1593
mp 549 1594 591
mp 686 1595 779
mp 1533 1567 1596
= 119 786
imp 88 1598
imp 785 1599
= 117 11
imp 187 1601
imp 790 1602
all 1603
spec 802 0 803
spec 1604 625 1605
spec 1600 927 1606
mp 783 1607 867
mp 1094 1608 1190
subst 1530 1531 1472 1597 1609
mp 1507 1529 1610
mp 782 1611 919
subst 1458 1473 1357 1506 1612
mp 1457 1471 1613
subst 1356 1358 311 1456 1614
spec 197 29 231
subst 1353 1354 311 1615 1616
mp 1328 1352 1617
= 1 926
= 1 1115
imp 1331 1620
spec 203 1 1118
spec 1621 926 1622
= 1 626
= 1 200
imp 1331 1625
spec 1127 1 1128
spec 1626 626 1627
= 1 314
= 1 1124
imp 1331 1630
spec 1137 1 1138
spec 1631 314 1632
= 1 1
= 1 1134
imp 1331 1635
spec 1147 1 1148
spec 1636 1 1637
refl 1
law 1639
mp 1634 1638 1640
mp 1629 1633 1641
mp 1624 1628 1642
mp 1619 1623 1643
mp 1327 1618 1644
subst 304 1201 311 1326 1645
subst 304 311 295 1199 1646
mp 301 302 1647
intro 1648
mp 260 299 1649
+ 188 0
= 1651 119
imp 1652 83
all 1653
imp 1654 83
+ 210 0
= 1656 117
imp 1657 83
all 1658
imp 1659 83
+ 117 8
= 269 1661
imp 1662 83
all 1663
imp 1664 83
imp 166 1665
imp 1660 1666
+ 611 0
= 1668 280
imp 1669 83
all 1670
imp 1671 83
+ 613 0
+ 280 8
= 1673 1674
imp 1675 83
all 1676
imp 1677 83
imp 92 1678
imp 1672 1679
all 1680
+ 208 0
= 1682 96
imp 1683 83
all 1684
imp 1685 83
+ 208 20
+ 1687 0
= 1688 119
imp 1689 83
all 1690
imp 1691 83
imp 92 1692
imp 1686 1693
all 1694
all 1695
spec 128 21 231
spec 1696 28 1697
spec 1681 147 1698
spec 1667 8 1699
= 1656 8
imp 1701 83
all 1702
imp 1703 83
imp 623 1704
spec 94 21 231
spec 1705 28 1706
mp 228 1707 231
mp 1655 1700 1708
mp 178 1709 231
mp 256 1650 1710
mp 249 250 1711
intro 1712
mp 240 242 1713
mp 92 239 1714
s 96
+ 1716 0
= 1717 8
imp 1718 83
all 1719
imp 1720 83
imp 1721 83
imp 1722 235
spec 184 8 231
spec 1723 0 1724
+ 188 8
s 1726
+ 1727 0
= 1728 1726
imp 1729 83
all 1730
imp 1731 83
spec 143 22 231
+ 119 130
+ 1734 0
= 1735 1726
imp 1736 83
all 1737
imp 1738 83
= 1728 1734
imp 1740 83
all 1741
imp 1742 83
+ 210 20
s 1744
+ 1745 0
+ 117 1716
= 1746 1747
imp 1748 83
all 1749
imp 1750 83
+ 1747 0
= 1752 8
imp 1753 83
all 1754
imp 1755 83
= 1746 8
imp 1757 83
all 1758
imp 1759 83
imp 1756 1760
imp 1751 1761
+ 611 96
s 1763
+ 1764 0
= 1765 20
imp 1766 83
all 1767
imp 1768 83
= 1765 8
imp 1770 83
all 1771
imp 1772 83
imp 92 1773
imp 1769 1774
all 1775
+ 28 9
s 22
spec 109 1778 231
spec 1776 1777 1779
spec 1762 22 1780
+ 1778 1
= 1782 1777
spec 1741 1 231
+ 1727 1
= 1785 0
= 0 1734
= 1734 0
+ 305 319
+ 51 1789
+ 1472 1790
+ 624 1789
= 1792 310
+ 306 333
+ 632 1794
= 1795 337
+ 51 1794
+ 1474 1797
= 1798 342
imp 1796 1799
imp 432 1800
+ 327 352
+ 643 1802
= 1803 8
+ 51 1802
+ 1479 1805
= 1806 359
imp 1804 1807
imp 432 1808
all 1809
+ 346 371
+ 655 1811
= 1812 8
+ 51 1811
+ 1485 1814
= 1815 217
imp 1813 1816
imp 451 1817
all 1818
all 1819
spec 1499 1789 1500
spec 1820 54 1821
spec 1810 310 1822
spec 1801 0 1823
mp 432 1824 500
+ 55 333
+ 689 1826
= 1827 438
imp 434 1828
imp 326 1829
+ 55 352
+ 697 1831
= 1832 359
imp 443 1833
imp 326 1834
all 1835
+ 55 371
+ 706 1837
= 1838 217
imp 453 1839
imp 364 1840
all 1841
all 1842
spec 721 319 722
spec 1843 54 1844
spec 1836 309 1845
spec 1830 8 1846
mp 326 1847 427
mp 430 1848 594
mp 1793 1825 1849
= 9 1790
= 1734 1510
imp 606 1852
imp 1509 1853
= 1716 0
= 1747 11
imp 1855 1856
imp 1514 1857
all 1858
spec 1525 9 1526
spec 1859 1472 1860
spec 1854 1790 1861
mp 1507 1862 1610
= 1103 0
+ 925 628
+ 320 627
= 1866 1789
+ 334 634
= 1868 1794
+ 934 638
= 1870 1797
imp 1869 1871
imp 549 1872
+ 353 645
= 1874 8
+ 943 649
= 1876 557
imp 1875 1877
imp 549 1878
all 1879
+ 372 657
= 1881 8
+ 953 661
= 1883 217
imp 1882 1884
imp 562 1885
all 1886
all 1887
+ 966 465
= 1889 217
imp 965 1890
imp 562 1891
all 1892
all 1893
all 1894
spec 584 320 585
spec 1895 627 1896
spec 1888 1 1897
spec 1880 1789 1898
spec 1873 0 1899
mp 549 1900 591
+ 436 690
= 1902 1826
imp 983 1903
imp 326 1904
+ 445 698
= 1906 359
imp 990 1907
imp 326 1908
all 1909
+ 455 707
= 1911 217
imp 998 1912
imp 364 1913
all 1914
all 1915
spec 1419 626 1420
spec 1916 54 1917
spec 1910 319 1918
spec 1905 8 1919
mp 326 1920 427
mp 981 1921 1091
mp 1867 1901 1922
= 1103 1098
imp 187 1924
imp 1097 1925
= 1075 11
imp 791 1927
imp 1102 1928
all 1929
spec 1108 8 1109
spec 1930 925 1931
spec 1926 628 1932
mp 1095 1933 1156
mp 782 1934 919
subst 1864 1865 1790 1923 1935
spec 197 8 231
subst 606 923 1790 1936 1937
mp 1851 1863 1938
subst 1788 1791 311 1850 1939
refl 1777
law 1941
subst 1787 1777 311 1940 1942
= 1778 311
= 1727 1329
= 1785 1332
imp 1331 1946
imp 1945 1947
= 1745 8
+ 1745 1
= 1950 11
imp 1331 1951
imp 1949 1952
all 1953
= 1764 8
+ 1764 20
= 1956 11
imp 187 1957
imp 1955 1958
all 1959
all 1960
spec 194 1778 231
spec 1961 1 1962
spec 1954 311 1963
spec 1948 1200 1964
= 1727 0
+ 54 22
+ 54 1726
= 1968 0
= 22 1357
= 1726 0
= 1968 1098
imp 1971 1972
imp 1097 1973
= 1744 0
+ 54 1744
= 1976 11
imp 1975 1977
imp 1102 1978
all 1979
spec 1108 22 1109
spec 1980 925 1981
spec 1974 1357 1982
mp 1095 1983 1156
+ 317 927
+ 316 926
= 1986 316
+ 331 931
= 1988 331
+ 339 935
= 1990 1363
imp 1989 1991
imp 326 1992
+ 350 940
= 1994 8
+ 356 944
= 1996 359
imp 1995 1997
imp 326 1998
all 1999
+ 369 950
= 2001 8
+ 375 954
= 2003 217
imp 2002 2004
imp 364 2005
all 2006
all 2007
spec 399 926 422
spec 2008 54 2009
spec 2000 316 2010
spec 1993 0 2011
mp 326 2012 427
+ 435 984
= 2014 435
imp 688 2015
imp 432 2016
+ 444 991
= 2018 359
imp 696 2019
imp 432 2020
all 2021
+ 454 999
= 2023 217
imp 705 2024
imp 451 2025
all 2026
all 2027
spec 472 626 495
spec 2028 54 2029
spec 2022 315 2030
spec 2017 8 2031
mp 432 2032 500
mp 686 2033 779
mp 1987 2013 2034
= 1726 602
imp 88 2036
imp 600 2037
= 1744 11
imp 187 2039
imp 211 2040
all 2041
spec 618 0 619
spec 2042 317 2043
spec 2038 927 2044
mp 598 2045 921
mp 1094 2046 1190
subst 1971 1985 1357 2035 2047
mp 1970 1984 2048
subst 1969 1358 311 1456 2049
spec 197 22 231
subst 1966 1967 311 2050 2051
mp 1944 1965 2052
mp 1327 2053 1644
subst 1786 1201 311 1326 2054
subst 1786 311 1777 1943 2055
mp 1783 1784 2056
intro 2057
mp 1743 1781 2058
+ 119 0
= 2060 188
imp 2061 83
all 2062
imp 2063 83
= 118 210
imp 2065 83
all 2066
imp 2067 83
+ 210 8
= 1752 2069
imp 2070 83
all 2071
imp 2072 83
imp 1721 2073
imp 2068 2074
+ 280 0
= 2076 611
imp 2077 83
all 2078
imp 2079 83
+ 1520 0
+ 611 8
= 2081 2082
imp 2083 83
all 2084
imp 2085 83
imp 92 2086
imp 2080 2087
all 2088
+ 206 111
+ 2090 0
= 2091 96
imp 2092 83
all 2093
imp 2094 83
+ 2090 20
+ 2096 0
= 2097 119
imp 2098 83
all 2099
imp 2100 83
imp 92 2101
imp 2095 2102
all 2103
all 2104
spec 128 28 231
spec 2105 21 2106
spec 2089 9 2107
spec 2075 0 2108
= 28 21
= 118 8
imp 2111 83
all 2112
imp 2113 83
imp 1530 2114
spec 94 28 231
spec 2115 21 2116
= 0 188
refl 21
law 2119
subst 2118 21 28 231 2120
mp 2110 2117 2121
mp 2064 2109 2122
mp 166 2123 231
mp 1739 2059 2124
mp 1732 1733 2125
intro 2126
mp 182 1725 2127
mp 158 1715 2128
intro 2129
mp 230 231 2130
= 11 210
imp 2132 83
all 2133
imp 2134 83
imp 2135 623
imp 1704 2136
spec 173 21 231
spec 2137 28 2138
s 119
+ 2140 0
= 2141 188
imp 2142 83
all 2143
imp 2144 83
imp 2145 83
s 117
+ 2147 0
= 2148 8
imp 2149 83
all 2150
imp 2151 83
imp 2152 83
= 11 117
imp 2154 83
all 2155
imp 2156 83
imp 2153 2157
spec 184 28 231
spec 2158 21 2159
+ 8 188
s 2161
+ 2162 0
= 2163 2161
imp 2164 83
all 2165
imp 2166 83
+ 0 21
spec 143 2168 231
+ 20 2140
+ 2170 0
= 2171 2161
imp 2172 83
all 2173
imp 2174 83
= 2163 2170
imp 2176 83
all 2177
imp 2178 83
+ 20 210
s 2180
+ 2181 0
+ 96 2147
= 2182 2183
imp 2184 83
all 2185
imp 2186 83
+ 2183 0
= 2188 8
imp 2189 83
all 2190
imp 2191 83
= 2182 8
imp 2193 83
all 2194
imp 2195 83
imp 2192 2196
imp 2187 2197
+ 96 611
s 2199
+ 2200 0
= 2201 20
imp 2202 83
all 2203
imp 2204 83
= 2201 8
imp 2206 83
all 2207
imp 2208 83
imp 92 2209
imp 2205 2210
all 2211
s 28
+ 8 2213
s 2168
spec 109 2215 231
spec 2212 2214 2216
spec 2198 2168 2217
+ 2215 1
= 2219 2214
spec 2177 1 231
+ 2162 1
= 2222 0
= 0 2170
= 2170 0
+ 318 309
+ 55 2226
+ 628 2227
+ 627 2226
= 2229 310
+ 199 336
+ 634 2231
= 2232 337
+ 55 2231
+ 638 2234
= 2235 342
imp 2233 2236
imp 326 2237
+ 307 1211
+ 645 2239
= 2240 8
+ 55 2239
+ 649 2242
= 2243 359
imp 2241 2244
imp 326 2245
all 2246
+ 328 1222
+ 657 2248
= 2249 8
+ 55 2248
+ 661 2251
= 2252 217
imp 2250 2253
imp 364 2254
all 2255
all 2256
+ 366 386
+ 365 2258
+ 2259 96
= 2260 8
+ 51 2259
+ 2262 392
= 2263 217
imp 2261 2264
imp 364 2265
all 2266
all 2267
all 2268
spec 408 627 421
spec 2269 2226 2270
spec 2257 54 2271
spec 2247 310 2272
spec 2238 0 2273
mp 326 2274 427
+ 626 309
= 2276 309
+ 633 336
= 2278 336
+ 51 336
+ 690 2280
= 2281 438
imp 2279 2282
imp 432 2283
+ 644 1211
= 2285 8
+ 51 1211
+ 698 2287
= 2288 359
imp 2286 2289
imp 432 2290
all 2291
+ 656 1222
= 2293 8
+ 51 1222
+ 707 2295
= 2296 217
imp 2294 2297
imp 451 2298
all 2299
all 2300
+ 2258 96
= 2302 8
+ 55 2258
+ 2304 465
= 2305 217
imp 2303 2306
imp 451 2307
all 2308
all 2309
all 2310
spec 481 626 494
spec 2311 309 2312
spec 2301 54 2313
spec 2292 309 2314
spec 2284 8 2315
mp 432 2316 500
+ 732 509
= 2318 509
imp 505 2319
imp 326 2320
+ 739 1297
= 2322 359
imp 514 2323
imp 326 2324
all 2325
+ 747 1303
= 2327 217
imp 523 2328
imp 364 2329
all 2330
all 2331
+ 51 386
+ 2333 392
= 2334 217
imp 533 2335
imp 364 2336
all 2337
all 2338
all 2339
spec 408 314 421
spec 2340 308 2341
spec 2332 54 2342
spec 2326 308 2343
spec 2321 20 2344
mp 326 2345 427
mp 503 2346 593
mp 2277 2317 2347
mp 2230 2275 2348
= 2213 2227
= 20 869
= 2140 0
+ 869 0
= 2170 2353
imp 2352 2354
imp 2351 2355
= 2147 0
= 2183 11
imp 2357 2358
imp 186 2359
all 2360
all 1604
spec 194 8 231
spec 2362 2213 2363
spec 2361 628 2364
spec 2356 2227 2365
mp 782 2366 919
+ 54 28
+ 54 119
= 2369 0
+ 925 1472
+ 320 624
= 2372 2226
+ 334 632
= 2374 2231
+ 934 1474
= 2376 2234
imp 2375 2377
imp 326 2378
+ 353 643
= 2380 8
+ 943 1479
= 2382 359
imp 2381 2383
imp 326 2384
all 2385
+ 372 655
= 2387 8
+ 953 1485
= 2389 217
imp 2388 2390
imp 364 2391
all 2392
all 2393
spec 973 624 974
spec 2394 54 2395
spec 2386 2226 2396
spec 2379 0 2397
mp 326 2398 427
+ 436 689
= 2400 2280
imp 1393 2401
imp 549 2402
+ 445 697
= 2404 557
imp 1399 2405
imp 549 2406
all 2407
+ 455 706
= 2409 217
imp 1406 2410
imp 562 2411
all 2412
all 2413
spec 1015 315 1016
spec 2414 1 2415
spec 2408 309 2416
spec 2403 8 2417
mp 549 2418 591
mp 1391 2419 1454
mp 2373 2399 2420
= 2369 1098
imp 1530 2422
imp 1097 2423
= 117 0
+ 54 117
= 2426 11
imp 2425 2427
imp 1102 2428
all 2429
spec 1108 28 1109
spec 2430 925 2431
spec 2424 1472 2432
mp 1095 2433 1156
mp 1507 2434 1610
subst 2370 2371 2227 2421 2435
spec 197 28 231
subst 2352 2368 2227 2436 2437
mp 2350 2367 2438
subst 2225 2228 311 2349 2439
refl 2214
law 2441
subst 2224 2214 311 2440 2442
= 2215 311
= 2162 1329
= 2222 1332
imp 1331 2446
imp 2445 2447
= 2181 8
+ 2181 1
= 2450 11
imp 1331 2451
imp 2449 2452
all 2453
= 2200 8
+ 2200 20
= 2456 11
imp 187 2457
imp 2455 2458
all 2459
all 2460
spec 194 2215 231
spec 2461 1 2462
spec 2454 311 2463
spec 2448 1200 2464
= 2162 0
+ 54 2168
+ 54 2161
= 2468 0
= 2168 1357
= 2161 0
= 2468 1098
imp 2471 2472
imp 1097 2473
= 2180 0
+ 54 2180
= 2476 11
imp 2475 2477
imp 1102 2478
all 2479
spec 1108 2168 1109
spec 2480 925 2481
spec 2474 1357 2482
mp 1095 2483 1156
+ 927 317
+ 926 316
= 2486 316
+ 931 331
= 2488 331
+ 935 339
= 2490 1363
imp 2489 2491
imp 432 2492
+ 940 350
= 2494 8
+ 944 356
= 2496 359
imp 2495 2497
imp 432 2498
all 2499
+ 950 369
= 2501 8
+ 954 375
= 2503 217
imp 2502 2504
imp 451 2505
all 2506
all 2507
+ 347 2258
+ 2509 96
= 2510 8
+ 55 2509
+ 2512 465
= 2513 217
imp 2511 2514
imp 451 2515
all 2516
all 2517
all 2518
spec 481 926 494
spec 2519 316 2520
spec 2508 54 2521
spec 2500 316 2522
spec 2493 0 2523
mp 432 2524 500
+ 626 315
= 2526 315
+ 633 330
= 2528 330
+ 984 435
= 2530 435
imp 2529 2531
imp 326 2532
+ 644 349
= 2534 8
+ 991 444
= 2536 359
imp 2535 2537
imp 326 2538
all 2539
+ 656 368
= 2541 8
+ 999 454
= 2543 217
imp 2542 2544
imp 364 2545
all 2546
all 2547
+ 51 2258
+ 2549 392
= 2550 217
imp 2303 2551
imp 364 2552
all 2553
all 2554
all 2555
spec 408 626 421
spec 2556 315 2557
spec 2548 54 2558
spec 2540 315 2559
spec 2533 8 2560
mp 326 2561 427
+ 732 506
= 2563 506
imp 731 2564
imp 326 2565
+ 739 515
= 2567 359
imp 738 2568
imp 326 2569
all 2570
+ 747 524
= 2572 217
imp 746 2573
imp 364 2574
all 2575
all 2576
spec 2340 314 2341
spec 2577 54 2578
spec 2571 314 2579
spec 2566 20 2580
mp 326 2581 427
mp 729 2582 778
mp 2527 2562 2583
mp 2487 2525 2584
= 8 1158
+ 1158 0
= 2161 2587
imp 623 2588
imp 2586 2589
= 210 0
= 2180 11
imp 2591 2592
imp 40 2593
all 2594
spec 194 0 231
spec 193 21 2596
spec 2595 927 2597
spec 2590 317 2598
mp 1094 2599 1190
mp 598 2600 921
subst 2471 2485 1357 2585 2601
mp 2470 2484 2602
subst 2469 1358 311 1456 2603
spec 197 2168 231
subst 2466 2467 311 2604 2605
mp 2444 2465 2606
mp 1327 2607 1644
subst 2223 1201 311 1326 2608
subst 2223 311 2214 2443 2609
mp 2220 2221 2610
intro 2611
mp 2179 2218 2612
= 2188 21
imp 2614 83
all 2615
imp 2616 83
imp 2152 2617
imp 101 2618
+ 207 0
= 2620 96
imp 2621 83
all 2622
imp 2623 83
+ 797 0
= 2625 119
imp 2626 83
all 2627
imp 2628 83
imp 92 2629
imp 2624 2630
all 2631
all 2632
spec 128 8 231
spec 2633 0 2634
spec 126 2213 2635
spec 2619 21 2636
imp 187 105
spec 94 8 231
spec 2638 0 2639
mp 88 2640 231
mp 92 2637 2641
mp 2145 2642 231
mp 2175 2613 2643
mp 2167 2169 2644
intro 2645
mp 2146 2160 2646
mp 1655 2139 2647
s 188
+ 2649 0
= 2650 119
imp 2651 83
all 2652
imp 2653 83
imp 2654 83
s 210
+ 2656 0
= 2657 8
imp 2658 83
all 2659
imp 2660 83
imp 2661 83
imp 2662 2135
spec 184 21 231
spec 2663 28 2664
+ 20 119
s 2666
+ 2667 0
= 2668 2666
imp 2669 83
all 2670
imp 2671 83
spec 143 34 231
+ 8 2649
+ 2674 0
= 2675 2666
imp 2676 83
all 2677
imp 2678 83
= 2668 2674
imp 2680 83
all 2681
imp 2682 83
+ 96 117
s 2684
+ 2685 0
+ 20 2656
= 2686 2687
imp 2688 83
all 2689
imp 2690 83
+ 2687 0
= 2692 8
imp 2693 83
all 2694
imp 2695 83
= 2686 8
imp 2697 83
all 2698
imp 2699 83
imp 2696 2700
imp 2691 2701
+ 111 280
s 2703
+ 2704 0
= 2705 20
imp 2706 83
all 2707
imp 2708 83
= 2705 8
imp 2710 83
all 2711
imp 2712 83
imp 92 2713
imp 2709 2714
all 2715
s 21
+ 0 2717
s 34
spec 109 2719 231
spec 2716 2718 2720
spec 2702 34 2721
+ 2719 1
= 2723 2718
spec 2681 1 231
+ 2667 1
= 2726 0
= 0 2674
= 2674 0
+ 51 310
+ 927 2730
+ 926 310
= 2732 310
+ 931 337
= 2734 337
+ 51 337
+ 935 2736
= 2737 342
imp 2735 2738
imp 432 2739
+ 940 1212
= 2741 8
+ 51 1212
+ 944 2743
= 2744 359
imp 2742 2745
imp 432 2746
all 2747
+ 950 1223
= 2749 8
+ 51 1223
+ 954 2751
= 2752 217
imp 2750 2753
imp 451 2754
all 2755
all 2756
spec 2519 310 2520
spec 2757 54 2758
spec 2748 310 2759
spec 2740 0 2760
mp 432 2761 500
+ 984 438
= 2763 438
imp 2279 2764
imp 326 2765
+ 991 1262
= 2767 359
imp 2286 2768
imp 326 2769
all 2770
+ 999 1270
= 2772 217
imp 2294 2773
imp 364 2774
all 2775
all 2776
spec 2556 309 2557
spec 2777 54 2778
spec 2771 309 2779
spec 2766 8 2780
mp 326 2781 427
mp 2277 2782 2347
mp 2733 2762 2783
= 2717 2730
= 2649 0
= 2674 2587
imp 2786 2787
imp 2586 2788
= 2656 0
= 2687 11
imp 2790 2791
imp 40 2792
all 2793
spec 193 2717 2596
spec 2794 927 2795
spec 2789 2730 2796
mp 1094 2797 1190
+ 54 21
+ 54 188
= 2800 0
+ 925 317
+ 934 339
= 2803 2736
imp 1362 2804
imp 549 2805
+ 943 356
= 2807 557
imp 1369 2808
imp 549 2809
all 2810
+ 953 375
= 2812 217
imp 1377 2813
imp 562 2814
all 2815
all 2816
spec 1895 316 1896
spec 2817 1 2818
spec 2811 310 2819
spec 2806 0 2820
mp 549 2821 591
mp 1360 2822 1455
= 2800 1098
imp 623 2824
imp 1097 2825
+ 54 210
= 2827 11
imp 2591 2828
imp 1102 2829
all 2830
spec 1108 21 1109
spec 2831 925 2832
spec 2826 317 2833
mp 1095 2834 1156
mp 598 2835 921
subst 2801 2802 2730 2823 2836
spec 197 21 231
subst 2786 2799 2730 2837 2838
mp 2785 2798 2839
subst 2729 2731 311 2784 2840
refl 2718
law 2842
subst 2728 2718 311 2841 2843
= 2719 311
= 2667 1329
= 2726 1332
imp 1331 2847
imp 2846 2848
= 2685 8
+ 2685 1
= 2851 11
imp 1331 2852
imp 2850 2853
all 2854
= 2704 8
+ 2704 20
= 2857 11
imp 187 2858
imp 2856 2859
all 2860
all 2861
spec 194 2719 231
spec 2862 1 2863
spec 2855 311 2864
spec 2849 1200 2865
= 2667 0
+ 54 34
+ 54 2666
= 2869 0
= 34 1357
= 2666 0
= 2869 1098
imp 2872 2873
imp 1097 2874
= 2684 0
+ 54 2684
= 2877 11
imp 2876 2878
imp 1102 2879
all 2880
spec 1108 34 1109
spec 2881 925 2882
spec 2875 1357 2883
mp 1095 2884 1156
+ 628 1472
+ 627 624
= 2887 316
+ 634 632
= 2889 331
+ 638 1474
= 2891 1363
imp 2890 2892
imp 326 2893
+ 645 643
= 2895 8
+ 649 1479
= 2897 359
imp 2896 2898
imp 326 2899
all 2900
+ 657 655
= 2902 8
+ 661 1485
= 2904 217
imp 2903 2905
imp 364 2906
all 2907
all 2908
spec 2269 624 2270
spec 2909 54 2910
spec 2901 316 2911
spec 2894 0 2912
mp 326 2913 427
+ 690 689
= 2915 435
imp 2529 2916
imp 432 2917
+ 698 697
= 2919 359
imp 2535 2920
imp 432 2921
all 2922
+ 707 706
= 2924 217
imp 2542 2925
imp 451 2926
all 2927
all 2928
spec 2311 315 2312
spec 2929 54 2930
spec 2923 315 2931
spec 2918 8 2932
mp 432 2933 500
mp 2527 2934 2583
mp 2888 2914 2935
= 2666 2353
imp 1530 2937
imp 2351 2938
= 2684 11
imp 2425 2940
imp 186 2941
all 2942
spec 2362 28 2363
spec 2943 628 2944
spec 2939 1472 2945
mp 782 2946 919
mp 1507 2947 1610
subst 2872 2886 1357 2936 2948
mp 2871 2885 2949
subst 2870 1358 311 1456 2950
spec 197 34 231
subst 2867 2868 311 2951 2952
mp 2845 2866 2953
mp 1327 2954 1644
subst 2727 1201 311 1326 2955
subst 2727 311 2718 2844 2956
mp 2724 2725 2957
intro 2958
mp 2683 2722 2959
= 28 96
imp 2961 83
all 2962
imp 2963 83
= 2692 119
imp 2965 83
all 2966
imp 2967 83
imp 2661 2968
imp 2964 2969
= 97 111
imp 2971 83
all 2972
imp 2973 83
+ 111 8
= 1651 2975
imp 2976 83
all 2977
imp 2978 83
imp 92 2979
imp 2974 2980
all 2981
spec 128 0 231
spec 127 8 2983
spec 2982 2717 2984
spec 2970 28 2985
= 0 8
spec 94 0 231
spec 93 8 2988
= 0 20
refl 8
law 2991
subst 2990 8 0 231 2992
mp 2987 2989 2993
mp 158 2986 2994
mp 2654 2995 231
mp 2679 2960 2996
mp 2672 2673 2997
intro 2998
mp 2655 2665 2999
mp 2064 2648 3000
intro 3001
mp 229 2131 3002
intro 3003
intro 3004
intro 3005
gen 3006
gen 3007
gen 3008
gen 3009
intro 3010
* 384 8
+ 3012 207
* 206 8
+ 3014 111
+ 3013 3015
= 3016 0
* 208 0
+ 3018 210
+ 384 206
* 3020 8
+ 3021 611
= 3022 0
+ 70 210
* 96 8
+ 3025 611
+ 3025 0
= 3026 3027
refl 3024
law 3029
subst 3028 210 8 231 3030
+ 64 611
= 3022 3032
refl 3019
law 3034
subst 3033 208 20 231 3035
subst 3023 3024 217 3031 3036
* 0 207
* 0 206
+ 96 111
+ 3039 3040
+ 3038 3041
= 0 3022
+ 3038 3039
+ 3044 3040
* 8 206
* 8 384
+ 3046 3047
+ 3048 0
+ 3047 0
+ 3046 3050
= 3049 3051
* 20 384
+ 3053 8
+ 3054 0
+ 3053 11
= 3055 3056
all 3057
spec 26 3038 231
spec 3058 3039 3059
spec 3052 3040 3060
+ 3044 210
+ 3048 611
= 3063 3049
+ 0 207
= 2620 3065
spec 18 111 231
spec 3066 96 3067
refl 3062
law 3069
subst 3064 210 3040 3068 3070
+ 0 611
= 3022 3072
= 3021 0
+ 207 206
* 3075 0
+ 206 384
* 3077 8
= 3078 0
+ 214 212
+ 3014 3012
= 3081 0
+ 3038 212
+ 3046 3012
+ 3046 0
= 3084 3085
* 384 0
* 0 384
= 3087 3088
spec 66 206 231
spec 3089 0 3090
refl 3083
law 3092
subst 3086 212 3039 3091 3093
+ 0 3012
= 3081 3095
= 212 3039
spec 66 207 231
spec 3097 0 3098
refl 3080
law 3100
subst 3096 214 3038 3099 3101
subst 3082 3083 3044 3094 3102
* 3077 0
+ 212 3087
= 3104 3105
+ 384 8
* 3107 0
+ 3087 59
= 3108 3109
all 3110
spec 80 207 231
spec 3111 206 3112
spec 3106 0 3113
subst 3079 3080 3044 3103 3114
= 3021 64
+ 384 0
+ 0 384
= 3117 3118
spec 18 206 231
spec 3119 207 3120
refl 3018
law 3122
subst 3116 208 3075 3121 3123
subst 3074 3076 3044 3115 3124
subst 3073 3018 3044 3125 3035
subst 3023 3062 3045 3071 3126
subst 3023 3045 3042 3061 3127
subst 3043 3019 3042 3128 3035
+ 3039 111
+ 3038 96
+ 3130 3131
+ 3047 207
+ 3046 111
+ 3133 3134
= 3135 0
+ 3038 3040
+ 3039 3137
+ 3047 3085
= 3139 3051
v n8
* 20 3141
+ 3142 11
+ 3142 0
+ 8 3144
= 3143 3145
all 3146
spec 37 3039 231
spec 3147 3038 3148
spec 3140 3040 3149
+ 111 3131
+ 3039 3151
+ 207 3134
+ 3047 3153
= 3154 3050
= 3153 0
+ 3038 210
+ 3046 611
= 3158 3085
refl 3157
law 3160
subst 3159 210 3040 3068 3161
+ 207 3085
+ 3046 2620
= 3163 3164
+ 206 11
+ 206 0
+ 8 3167
= 3166 3168
all 3169
spec 37 111 231
spec 3170 3038 3171
spec 3165 96 3172
subst 3156 3157 3137 3162 3173
refl 3152
law 3175
subst 3155 3151 3137 3174 3176
+ 3133 0
+ 3047 2620
= 3178 3179
+ 3142 8
+ 3181 0
= 3182 3143
all 3183
spec 26 3039 231
spec 3184 111 3185
spec 3180 3131 3186
subst 3136 3152 3138 3177 3187
subst 3136 3138 3042 3150 3188
+ 3130 215
+ 3133 3015
= 3191 3178
+ 0 111
= 3015 3193
refl 215
law 3195
subst 3194 214 3038 3099 3196
refl 3190
law 3198
subst 3192 215 3131 3197 3199
+ 0 3015
= 3016 3201
= 3013 3065
refl 213
law 3204
subst 3203 212 3039 3091 3205
refl 216
law 3207
subst 3202 213 3130 3206 3208
subst 3017 3190 3132 3200 3209
subst 3017 3132 3042 3189 3210
subst 3017 3042 3019 3129 3211
subst 3017 3019 217 3037 3212
intro 3213
intro 3214
gen 3215
gen 3216
gen 3217
gen 3218
gen 3219
gen 3220
gen 3221
mp 227 3011 3222
intro 3223
+ 307 8
= 0 3225
= 3225 0
spec 6 0 231
= 3225 16
refl 200
law 3230
subst 3229 199 1 892 3231
subst 3227 5 0 3228 3232
subst 3226 200 0 3233 3231
subst 187 0 200 3234 231
intro 3235
gen 3236
gen 3237
gen 3238
mp 205 3224 3239
intro 3240
+ 0 54
spec 18 0 231
spec 17 54 3243
+ 8 54
= 0 3245
= 3245 0
s 2
s 878
= 3249 147
refl 3248
law 3251
subst 3250 2 0 1162 3252
addS 0 1
law 3254
subst 3247 3248 147 3253 3255
refl 3242
law 3257
subst 3246 3242 147 3256 3258
subst 601 3242 196 3244 3259
gen 3260
mp 198 3241 3261
intro 3262
+ 8 20
+ 20 96
= 3265 28
refl 3264
law 3267
subst 3266 20 0 231 3268
+ 0 96
= 210 3270
refl 188
law 3272
subst 3271 96 8 231 3273
subst 2591 3264 11 3269 3274
intro 3275
intro 3276
gen 3277
gen 3278
gen 3279
gen 3280
mp 195 3263 3281
intro 3282
imp 158 83
spec 180 0 231
spec 179 8 3285
mp 3284 3286 231
mp 166 231 3287
intro 3288
dne 3289
intro 3290
gen 3291
gen 3292
mp 185 3283 3293
intro 3294
imp 2987 83
spec 169 0 231
spec 168 8 3297
imp 105 83
imp 3299 235
spec 160 8 231
spec 3300 0 3301
mp 154 3302 231
mp 158 3298 3303
refl 0
law 3305
subst 2987 0 8 231 3306
mp 88 2640 3307
mp 92 231 3308
intro 3309
mp 3296 3304 3310
intro 3311
gen 3312
gen 3313
mp 181 3295 3314
intro 3315
= 131 20
imp 3317 83
all 3318
imp 3319 83
spec 143 8 231
= 1717 20
imp 3322 83
all 3323
imp 3324 83
imp 92 1721
imp 3325 3326
s 111
+ 3328 0
= 3329 20
imp 3330 83
all 3331
imp 3332 83
= 3329 8
imp 3334 83
all 3335
imp 3336 83
imp 92 3337
imp 3333 3338
all 3339
spec 109 9 231
spec 3340 0 3341
spec 3327 8 3342
imp 187 83
imp 3344 1721
imp 105 3345
spec 169 8 231
spec 3346 0 3347
mp 92 3348 231
mp 162 3349 231
mp 166 3343 3350
mp 158 3351 231
mp 3320 3321 3352
intro 3353
dne 3354
intro 3355
intro 3356
gen 3357
gen 3358
mp 174 3316 3359
intro 3360
spec 152 0 231
mp 146 3362 231
= 3329 96
imp 3364 83
all 3365
imp 3366 83
spec 3365 0 231
+ 3328 8
= 3369 0
= 0 96
= 0 117
refl 119
law 3373
subst 3372 119 20 231 3374
refl 20
law 3376
subst 3371 20 119 3375 3377
= 3369 112
subst 2990 8 147 231 2992
+ 54 3270
+ 96 147
+ 111 9
= 0 3383
= 3383 0
+ 96 196
+ 111 923
= 3387 0
+ 54 97
+ 54 2975
= 3390 196
= 112 3193
spec 18 96 231
spec 3392 0 3393
refl 3389
law 3395
subst 3391 97 3270 3394 3396
+ 111 196
+ 54 112
= 3398 3399
+ 207 11
+ 8 2620
= 3401 3402
all 3403
spec 37 96 231
spec 3404 54 3405
spec 3400 0 3406
subst 3388 3389 3381 3397 3407
= 3383 112
refl 3382
law 3410
subst 3409 147 196 3260 3411
subst 3385 3386 3381 3408 3412
subst 3384 3382 3381 3413 3411
+ 1075 0
+ 54 111
+ 3416 8
= 3417 0
+ 3416 0
= 3419 3399
+ 923 0
+ 54 11
= 3421 3422
all 3423
spec 26 54 231
spec 3424 96 3425
spec 3420 0 3426
subst 3418 3389 3381 3397 3427
= 3369 16
= 3328 0
+ 96 54
spec 3392 54 3393
+ 111 54
= 0 3433
= 3433 0
+ 96 1
s 3436
+ 111 1
s 3438
= 3439 147
add0 96
law 3441
refl 3437
law 3443
subst 3440 3436 96 3442 3444
addS 96 1
law 3446
subst 3435 3437 1716 3445 3447
refl 3431
law 3449
subst 3434 3431 1716 3448 3450
subst 3430 3431 1075 3432 3451
refl 1717
law 3453
subst 3429 1716 1075 3452 3454
subst 3370 3415 3381 3428 3455
subst 3370 3381 3382 3414 3456
subst 3379 147 8 3380 3457
subst 3370 119 20 3378 3458
mp 3322 3368 3459
intro 3460
mp 3367 231 3461
intro 3462
gen 3463
mp 150 3363 3464
intro 3465
dne 3466
mp 3325 231 3467
intro 3468
= 96 97
subst 2987 0 1 231 3306
= 0 3436
refl 819
law 3473
subst 3472 819 20 821 3474
subst 3470 1 0 3471 3475
subst 791 28 8 231 3476
mp 40 231 3477
intro 3478
dne 3479
mp 3325 231 3480
intro 3481
mp 146 3469 3482
intro 3483
dne 3484
mp 3325 231 3485
intro 3486
gen 3487
mp 91 231 3488
intro 3489
dne 3490
intro 3491
intro 3492
gen 3493
gen 3494
mp 170 3361 3495
intro 3496
= 11 130
imp 3498 83
all 3499
imp 3500 83
imp 182 3501
all 3502
imp 160 3503
all 3504
imp 86 83
= 11 1
imp 3507 83
all 3508
imp 3509 83
imp 3506 3510
all 3511
ind 160
spec 86 0 231
mp 86 231 3514
intro 3515
dne 3516
intro 3517
gen 3518
mp 3512 3513 3519
= 28 1716
imp 3521 83
all 3522
imp 3523 83
= 11 3328
imp 3525 83
all 3526
imp 3527 83
spec 137 0 231
spec 136 20 3529
= 112 8
imp 3531 83
all 3532
imp 3533 83
imp 3534 83
= 11 111
imp 3536 83
all 3537
imp 3538 83
imp 3535 3539
spec 3540 0 231
= 3329 9
imp 3542 83
all 3543
imp 3544 83
imp 3534 3545
spec 137 20 231
spec 3546 0 3547
mp 105 3548 231
subst 3337 147 8 3380 3549
mp 3325 231 3550
intro 3551
mp 3299 3541 3552
mp 235 3530 3553
subst 3528 147 8 3380 3554
mp 3524 231 3555
intro 3556
gen 3557
mp 150 3363 3558
intro 3559
dne 3560
mp 3501 231 3561
intro 3562
= 11 1716
imp 3564 83
all 3565
imp 3566 83
spec 86 9 231
subst 3567 1 0 3471 3568
mp 3501 231 3569
intro 3570
mp 146 3563 3571
intro 3572
dne 3573
intro 3574
gen 3575
intro 3576
gen 3577
mp 3505 3520 3578
mp 161 3497 3579
intro 3580
= 147 1
imp 3582 83
= 9 147
imp 3584 83
all 3585
imp 3586 83
imp 3583 3587
imp 152 3588
all 3589
imp 1634 83
= 1 147
imp 3592 83
all 3593
imp 3594 83
imp 3591 3595
ind 152
mp 1634 231 1640
intro 3598
dne 3599
intro 3600
mp 3596 3597 3601
= 147 147
spec 3585 0 231
refl 147
law 3605
mp 3603 3604 3606
intro 3607
intro 3608
intro 3609
gen 3610
mp 3590 3602 3611
mp 153 3581 3612
intro 3613
nz 0
law 3615
+ 8 147
= 3617 878
+ 0 9
= 3619 2
= 9 1
imp 3620 3621
+ 0 130
= 3623 16
= 130 8
imp 3624 3625
all 3626
spec 49 147 231
spec 3627 1 3628
spec 3622 8 3629
+ 20 9
= 3631 0
+ 130 8
= 3633 0
= 0 819
refl 878
law 3636
subst 3635 878 8 880 3637
subst 3634 8 878 3638 231
+ 54 16
= 0 3633
+ 1103 8
= 3642 0
= 2799 196
= 28 45
spec 18 8 231
spec 3645 0 3646
refl 3422
law 3648
subst 3644 11 16 3647 3649
+ 1103 0
= 3651 2368
spec 3424 8 3425
spec 3652 0 3653
subst 3643 3422 3640 3650 3654
= 3633 16
spec 3645 54 3646
+ 20 54
= 0 3658
= 3658 0
s 819
= 3661 147
refl 3249
law 3663
subst 3662 878 8 880 3664
addS 8 1
law 3666
subst 3660 3249 9 3665 3667
refl 3245
law 3669
subst 3659 3245 9 3668 3670
subst 606 3245 923 3657 3671
refl 10
law 3673
subst 3656 9 923 3672 3674
subst 3634 3421 3640 3655 3675
subst 3641 10 3640 3676 3674
+ 8 196
+ 20 923
= 3679 0
+ 20 196
= 3681 2368
+ 96 11
+ 8 97
= 3683 3684
all 3685
spec 37 8 231
spec 3686 54 3687
spec 3682 0 3688
subst 3680 3422 3640 3650 3689
= 3631 28
refl 3617
law 3692
subst 3691 147 196 3260 3693
subst 3632 3678 3640 3690 3694
subst 3632 3640 10 3677 3695
subst 3632 10 878 3639 3696
mp 3618 3630 3697
mp 3582 3616 3698
mp 83 231 3699
intro 3700
gen 3701
mp 141 231 3702
intro 3703
dne 3704
intro 3705
gen 3706
mp 144 3614 3707
intro 3708
= 1717 130
imp 3710 83
all 3711
imp 3712 83
spec 3711 0 231
+ 1716 8
= 3715 147
= 0 119
refl 28
law 3718
subst 3717 28 8 231 3719
subst 2990 8 28 3720 2992
= 3715 0
+ 54 45
= 0 2140
+ 45 54
+ 8 96
+ 3726 54
= 3727 0
+ 0 1103
= 3678 3422
spec 37 0 231
spec 36 54 3731
spec 3730 20 3732
+ 0 3658
+ 8 3431
= 3735 11
= 97 3270
spec 18 20 231
spec 3737 54 3738
refl 3734
law 3740
subst 3736 3658 1103 3739 3741
+ 3726 0
= 3743 3684
spec 26 0 231
spec 25 20 3745
spec 3744 54 3746
subst 3728 3734 3729 3742 3747
subst 3728 3729 3723 3733 3748
s 45
= 0 3727
+ 45 1
s 3752
+ 3726 1
s 3754
= 3755 147
add0 45
law 3757
refl 3753
law 3759
subst 3756 3752 45 3758 3760
addS 45 1
law 3762
subst 3728 3753 3750 3761 3763
refl 3725
law 3765
subst 3751 3725 3750 3764 3766
= 2140 147
spec 3737 0 3738
refl 2213
law 3770
subst 3768 28 45 3769 3771
subst 2352 3750 3725 3767 3772
subst 2352 3725 3723 3749 3773
subst 3724 2213 3723 3774 3771
+ 1075 8
= 3776 0
= 2369 196
refl 2368
law 3779
subst 3778 28 45 3769 3780
= 3415 3389
spec 3424 20 3425
spec 3782 0 3783
subst 3777 2368 3723 3781 3784
= 3715 16
= 0 3431
= 3431 0
= 3437 147
refl 3661
law 3790
subst 3789 819 20 821 3791
addS 20 1
law 3793
subst 3788 3661 130 3792 3794
refl 3658
law 3796
subst 3787 3658 130 3795 3797
subst 1855 3658 1103 3739 3798
refl 131
law 3800
subst 3786 130 1103 3799 3801
subst 3722 3651 3723 3785 3802
subst 3722 3723 2213 3775 3803
subst 3716 28 8 3721 3804
mp 132 3714 3805
intro 3806
mp 3713 231 3807
intro 3808
gen 3809
mp 91 231 3810
intro 3811
dne 3812
intro 3813
gen 3814
gen 3815
mp 138 3709 3816
intro 3817
= 2076 117
imp 3819 83
all 3820
imp 3821 83
= 2091 280
imp 3823 83
all 3824
imp 3825 83
+ 280 11
= 3827 117
spec 3824 11 231
+ 2090 21
= 3830 3270
+ 207 8
= 0 207
+ 206 20
= 0 3834
refl 3832
law 3836
subst 3835 3832 111 231 3837
refl 111
law 3839
subst 3833 111 3832 3838 3840
+ 3834 0
= 3830 3842
= 0 2975
refl 97
law 3845
subst 3844 97 20 231 3846
subst 3371 20 97 3847 3377
= 3830 0
+ 96 207
+ 8 3850
+ 0 3851
+ 3832 97
+ 3834 2975
= 0 3854
= 3854 0
+ 8 207
+ 3857 3270
+ 20 206
+ 8 111
+ 3859 3860
= 3861 0
+ 0 3850
+ 8 3863
spec 3686 0 3687
spec 35 3850 3865
+ 207 3270
+ 8 3867
+ 206 3860
+ 20 3869
= 3870 28
= 3869 0
+ 0 280
+ 8 2090
= 3874 11
+ 0 206
= 3167 3876
spec 18 207 231
spec 3877 96 3878
refl 3873
law 3880
subst 3875 280 3850 3879 3881
+ 384 11
+ 8 3117
= 3883 3884
all 3885
spec 37 207 231
spec 3886 0 3887
spec 3169 96 3888
subst 3872 3873 3863 3882 3889
refl 3868
law 3891
subst 3871 3867 3863 3890 3892
+ 3859 0
+ 20 3167
= 3894 3895
= 2060 3683
all 3897
spec 26 8 231
spec 3898 207 3899
spec 3896 3270 3900
subst 3862 3868 3864 3893 3901
subst 3862 3864 3852 3866 3902
+ 3857 97
+ 3859 2975
= 3905 3894
refl 3904
law 3907
subst 3906 97 3270 3394 3908
+ 0 2975
= 3854 3910
spec 3877 8 3878
refl 3853
law 3913
subst 3911 3832 3857 3912 3914
subst 3856 3904 3858 3909 3915
subst 3856 3858 3852 3903 3916
subst 3855 3853 3852 3917 3914
+ 3850 16
+ 111 206
+ 3920 3264
= 3921 0
+ 0 3857
+ 96 3923
+ 8 3859
+ 111 3925
= 3926 0
+ 96 3857
+ 0 3928
+ 111 3859
+ 8 3930
= 3931 11
+ 111 28
+ 20 112
= 3933 3934
spec 3404 8 3405
spec 3935 207 3936
refl 3929
law 3938
subst 3932 3928 3851 3937 3939
+ 111 11
+ 8 112
= 3941 3942
spec 3404 0 3405
spec 3943 3857 3944
subst 3927 3929 3852 3940 3945
+ 207 16
+ 96 3947
+ 206 3264
+ 111 3949
= 3950 112
= 3949 0
+ 0 3832
+ 8 3834
= 3954 11
refl 3953
law 3956
subst 3955 3832 3857 3912 3957
spec 3169 8 3888
subst 3952 3953 3923 3958 3959
refl 3948
law 3961
subst 3951 3947 3923 3960 3962
+ 3920 0
+ 111 3167
= 3964 3965
+ 3832 0
= 3967 3401
all 3968
spec 26 96 231
spec 3969 207 3970
spec 3966 16 3971
subst 3922 3948 3924 3963 3972
subst 3922 3924 3852 3946 3973
+ 3850 11
+ 3920 21
= 3976 3964
refl 3975
law 3978
subst 3977 11 16 3647 3979
= 3830 2168
refl 3827
law 3982
subst 3981 280 3850 3879 3983
subst 3849 3975 3919 3980 3984
subst 3849 3919 3852 3974 3985
subst 3849 3852 3853 3918 3986
subst 3843 97 20 3848 3987
subst 3831 3832 111 3841 3988
mp 3828 3829 3989
intro 3990
mp 3826 231 3991
intro 3992
gen 3993
mp 100 231 3994
intro 3995
dne 3996
mp 3822 231 3997
intro 3998
gen 3999
mp 115 231 4000
intro 4001
dne 4002
intro 4003
intro 4004
gen 4005
gen 4006
gen 4007
gen 4008
mp 129 3818 4009
intro 4010
= 112 20
imp 4012 83
all 4013
imp 4014 83
= 3941 20
spec 2622 11 231
+ 207 21
= 4018 0
= 4018 16
= 0 111
= 0 797
refl 2975
law 4023
subst 4022 2975 96 231 4024
refl 96
law 4026
subst 4021 96 2975 4025 4027
+ 0 3860
+ 2975 0
+ 797 8
= 0 4031
= 4031 0
+ 3860 0
+ 20 207
+ 4035 8
= 4036 0
+ 8 3193
spec 35 111 3865
+ 20 3832
= 4040 28
spec 3066 0 3067
refl 3942
law 4043
subst 4041 112 3193 4042 4044
+ 4035 0
+ 20 2620
= 4046 4047
spec 3898 111 3899
spec 4048 0 4049
subst 4037 3942 4038 4045 4050
subst 4037 4038 4029 4039 4051
= 4031 16
spec 3066 8 3067
refl 4030
law 4055
subst 4053 2975 3860 4054 4056
subst 4033 4034 4029 4052 4057
subst 4032 4030 4029 4058 4056
+ 111 16
+ 207 3264
= 4061 0
+ 8 797
= 4063 11
refl 3910
law 4065
subst 4064 2975 3860 4054 4066
spec 3170 0 3171
spec 3403 8 4068
subst 4062 3910 4029 4067 4069
= 4018 2620
refl 3941
law 4072
subst 4071 11 16 3647 4073
subst 4019 4060 4029 4070 4074
subst 4019 4029 4030 4059 4075
subst 4020 2975 96 4028 4076
subst 4019 97 20 3848 4077
mp 4016 4017 4078
intro 4079
mp 2624 231 4080
intro 4081
gen 4082
mp 100 231 4083
intro 4084
dne 4085
mp 4015 231 4086
intro 4087
gen 4088
mp 100 231 4089
intro 4090
dne 4091
intro 4092
intro 4093
gen 4094
gen 4095
gen 4096
mp 110 4011 4097
intro 4098
= 878 0
spec 90 1 231
= 819 0
subst 4102 8 0 231 880
mp 4100 4101 4103
intro 4104
intro 4105
gen 4106
gen 4107
mp 95 4099 4108
intro 4109
spec 84 0 231
mp 6 4111 3228
intro 4112
gen 4113
mp 87 4110 4114
intro 4115
* 188 8
= 4117 0
* 0 21
* 8 188
= 4120 0
* 0 20
+ 4122 64
* 8 96
* 8 20
+ 4124 4125
= 4126 0
+ 70 64
+ 3025 4125
= 4129 3027
spec 66 0 231
spec 65 8 4131
refl 4128
law 4133
subst 4130 64 59 4132 4134
+ 0 4125
= 4126 4136
spec 65 20 4131
refl 4123
law 4139
subst 4137 4122 70 4138 4140
subst 4127 4128 77 4135 4141
* 8 97
+ 4124 59
= 4143 4144
spec 74 0 231
spec 73 20 4146
spec 4145 8 4147
subst 4121 4123 77 4142 4148
* 188 0
* 0 188
= 4150 4151
spec 66 21 231
spec 4152 0 4153
subst 4118 4119 77 4149 4154
gen 4155
gen 4156
gen 4157
mp 81 4116 4158
intro 4159
* 20 3617
* 20 147
+ 69 4162
= 4161 4163
imp 72 4164
all 4165
* 8 2
* 8 1
+ 59 4168
= 4167 4169
ind 72
* 20 878
= 4172 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4176 4177
* 20 1
= 0 4179
mul0 8
law 4181
refl 4168
law 4183
subst 4180 4168 1 4182 4184
refl 4175
law 4186
subst 4178 1 4168 4185 4187
= 0 4176
add0 59
law 4190
subst 4189 4175 59 4191 4187
subst 4174 4175 4169 4188 4192
= 4172 70
refl 4167
law 4195
subst 4194 2 0 1162 4196
subst 4173 59 4169 4193 4197
mp 4170 4171 4198
* 96 3631
= 4200 0
* 20 12
* 96 2717
= 4203 0
+ 68 20
* 96 21
+ 4206 96
= 4207 0
+ 71 20
* 96 20
+ 4210 3025
+ 4211 96
= 4212 0
+ 70 20
+ 69 4214
+ 3025 96
+ 4210 4216
+ 4210 0
= 4217 4218
* 96 9
= 0 4220
mulS 20 0
law 4222
refl 4162
law 4224
subst 4221 4162 4214 4223 4225
refl 4215
law 4227
subst 4219 4214 4162 4226 4228
+ 4211 0
+ 4210 3027
= 4230 4231
* 111 96
+ 4233 8
+ 4234 0
+ 4233 11
= 4235 4236
all 4237
spec 26 69 231
spec 4238 70 4239
spec 4232 20 4240
subst 4213 4215 4163 4229 4241
= 4207 3270
refl 4205
law 4244
subst 4243 68 71 231 4245
subst 4208 4209 4163 4242 4246
mulS 20 11
law 4248
subst 4204 4205 4163 4247 4249
* 96 0
= 4200 4251
addS 8 0
law 4253
refl 4161
law 4255
subst 4252 3617 12 4254 4256
subst 4201 4202 4163 4250 4257
intro 4258
gen 4259
mp 4166 4199 4260
gen 4261
gen 4262
mp 75 4160 4263
intro 4264
* 8 147
* 147 8
= 4266 4267
imp 65 4268
all 4269
* 0 1
= 4271 51
ind 65
= 4168 0
= 0 318
refl 51
law 4276
subst 4275 51 1 861 4277
mul0 0
law 4279
subst 4274 1 51 4278 4280
mp 4272 4273 4281
* 20 9
= 4283 0
+ 59 8
+ 69 20
= 4286 0
+ 64 8
* 9 20
= 0 4289
spec 62 0 231
spec 61 8 4291
refl 4267
law 4293
subst 4290 4267 4288 4292 4294
= 4286 45
refl 4285
law 4297
subst 4296 59 64 231 4298
subst 4287 4288 4267 4295 4299
mulS 8 0
law 4301
subst 4284 4285 4267 4300 4302
intro 4303
gen 4304
mp 4270 4282 4305
gen 4306
mp 67 4265 4307
intro 4308
* 9 147
+ 4266 147
= 4310 4311
imp 61 4312
all 4313
* 147 1
+ 4271 1
= 4315 4316
ind 61
* 9 1
= 4319 0
+ 4168 1
= 0 4321
add0 4271
law 4323
refl 4316
law 4325
subst 4322 4316 4271 4324 4326
= 0 4168
refl 4271
law 4329
subst 4328 4271 1 4280 4330
subst 1331 4271 4316 4327 4331
mul0 147
law 4333
subst 4320 1 4316 4332 4334
mp 4317 4318 4335
* 130 9
= 4337 0
+ 58 9
* 130 8
+ 4340 130
= 4341 0
+ 60 9
+ 69 8
+ 4344 130
= 4345 0
+ 60 8
s 4347
+ 4344 20
s 4349
= 4350 0
+ 4285 0
s 4352
+ 4286 8
s 4354
= 4355 0
+ 4285 147
+ 4286 9
= 4358 3619
= 0 4283
refl 4266
law 4361
subst 4360 4266 4285 4302 4362
refl 4357
law 4364
subst 4359 4285 4266 4363 4365
= 0 4358
addS 4285 0
law 4368
subst 4367 4357 4353 4369 4365
subst 4356 4357 4311 4366 4370
= 4350 147
+ 4344 0
+ 4177 8
= 4373 4374
+ 4210 8
+ 4376 0
+ 4218 8
= 4377 4378
all 4379
spec 32 59 231
spec 4380 0 4381
spec 4375 8 4382
refl 4348
law 4384
subst 4372 4347 4352 4383 4385
subst 4351 4353 4311 4371 4386
addS 60 8
law 4388
subst 4346 4348 4311 4387 4389
= 4341 3623
refl 4339
law 4392
subst 4391 58 60 231 4393
subst 4342 4343 4311 4390 4394
mulS 9 0
law 4396
subst 4338 4339 4311 4395 4397
intro 4398
gen 4399
mp 4314 4336 4400
gen 4401
mp 63 4309 4402
intro 4403
* 54 147
= 4405 147
imp 56 4406
all 4407
* 54 1
= 4409 1
ind 56
mul0 54
law 4412
mp 4410 4411 4413
* 54 9
= 4415 0
+ 55 54
+ 305 54
= 4418 0
+ 55 1
s 4420
+ 305 1
s 4422
= 4423 0
s 55
s 305
= 4426 147
refl 4425
law 4428
subst 4427 55 0 231 4429
= 4423 147
add0 55
law 4432
refl 4421
law 4434
subst 4431 4420 55 4433 4435
subst 4424 4425 147 4430 4436
addS 55 1
law 4438
subst 4419 4421 147 4437 4439
mulS 54 0
law 4441
subst 4416 4417 147 4440 4442
intro 4443
gen 4444
mp 4408 4414 4445
mp 57 4404 4446
intro 4447
* 1 147
= 4449 1
imp 52 4450
all 4451
* 1 1
= 4453 1
ind 52
mul0 1
law 4456
mp 4454 4455 4457
* 1 9
= 4459 0
+ 318 1
= 4461 0
add0 51
law 4463
subst 4462 51 1 231 4464
mulS 1 0
law 4466
subst 4460 550 1 4465 4467
intro 4468
gen 4469
mp 4452 4458 4470
mp 53 4448 4471
intro 4472
= 97 28
= 96 20
imp 4474 4475
= 112 11
imp 4477 790
all 4478
spec 43 20 231
spec 4479 8 4480
spec 4476 0 4481
= 3726 0
spec 17 8 3243
subst 4483 16 11 4484 231
subst 1530 45 11 4485 3769
mp 39 4482 4486
intro 4487
gen 4488
gen 4489
gen 4490
mp 50 4473 4491
intro 4492
+ 20 147
= 4494 3617
imp 4495 40
imp 41 4496
all 4497
= 878 2
imp 4499 88
ind 41
subst 4102 2 0 1162 231
subst 187 878 0 4502 3638
intro 4503
mp 4500 4501 4504
= 2213 12
inj 28 11
law 4507
+ 96 9
= 4509 0
subst 4510 3617 12 4254 231
= 0 4509
addS 20 0
law 4513
refl 4494
law 4515
subst 4512 4494 2213 4514 4516
subst 2352 4494 12 4511 4517
mp 4506 4508 4518
mp 39 231 4519
intro 4520
intro 4521
gen 4522
mp 4498 4505 4523
gen 4524
gen 4525
mp 44 4493 4526
intro 4527
+ 96 21
= 4529 0
+ 3264 0
+ 3265 0
+ 20 97
= 4532 4533
spec 3898 20 3899
spec 4534 0 4535
= 1726 16
spec 3737 8 3738
refl 22
law 4539
subst 4537 21 3264 4538 4540
subst 1971 4531 34 4536 4541
= 0 1726
+ 96 28
= 1651 4544
= 4030 3941
all 4546
spec 26 20 231
spec 4547 8 4548
spec 4545 0 4549
subst 4543 22 23 4550 4540
subst 4530 22 34 4542 4551
gen 4552
gen 4553
gen 4554
mp 38 4528 4555
intro 4556
+ 20 16
= 0 243
spec 4547 0 4548
spec 3897 8 4560
refl 29
law 4562
subst 4559 29 4558 4561 4563
= 4529 97
refl 23
law 4566
subst 4565 11 16 3647 4567
subst 4530 4558 29 4564 4568
subst 1971 23 29 4569 4550
gen 4570
gen 4571
gen 4572
mp 33 4557 4573
intro 4574
+ 20 3617
= 295 4576
imp 24 4577
all 4578
+ 11 1
+ 8 2
= 4580 4581
ind 24
+ 21 1
= 4584 0
= 0 878
refl 2
law 4587
subst 4586 2 0 1162 4588
refl 11
law 4590
subst 228 0 2 4589 4591
add0 11
law 4593
subst 4585 11 4581 4592 4594
mp 4582 4583 4595
s 23
s 4529
= 4598 0
+ 20 12
+ 96 2717
= 4601 97
= 0 3631
subst 4603 3617 12 4254 3693
refl 4600
law 4605
subst 4602 12 3617 4604 4606
= 0 4601
addS 20 11
law 4609
subst 4608 4600 4597 4610 4606
subst 4599 4600 4576 4607 4611
= 1727 147
refl 1778
law 4614
subst 4613 22 23 231 4615
subst 1966 4597 4576 4612 4616
addS 21 0
law 4618
subst 313 1778 4576 4617 4619
intro 4620
gen 4621
mp 4579 4596 4622
gen 4623
gen 4624
mp 27 4575 4625
intro 4626
+ 147 8
= 3617 4628
imp 17 4629
all 4630
= 2 5
ind 17
= 0 872
refl 5
law 4635
subst 4634 5 0 3228 4636
subst 4100 0 5 4637 1162
mp 4632 4633 4638
= 2717 0
s 16
+ 9 20
= 0 4642
spec 14 0 231
spec 13 8 4644
refl 4628
law 4646
subst 4643 4628 4641 4645 4647
= 2717 147
refl 12
law 4650
subst 4649 11 16 231 4651
subst 4640 4641 4628 4648 4652
subst 3632 12 4628 4653 4254
intro 4654
gen 4655
mp 4631 4639 4656
gen 4657
mp 19 4627 4658
intro 4659
+ 9 147
s 3617
= 4661 4662
imp 13 4663
all 4664
+ 147 1
= 4666 3248
ind 13
+ 9 1
= 4669 0
subst 3584 0 2 4589 3606
add0 147
law 4672
subst 4670 147 3248 4671 4673
mp 4667 4668 4674
+ 130 9
= 4676 0
s 10
s 3633
= 4679 0
s 12
s 2717
= 4682 147
refl 4681
law 4684
subst 4683 12 3617 4604 4685
= 4679 147
refl 4678
law 4688
subst 4687 10 12 231 4689
subst 4680 4681 4662 4686 4690
addS 9 0
law 4692
subst 4677 4678 4662 4691 4693
intro 4694
gen 4695
mp 4665 4675 4696
gen 4697
mp 15 4660 4698
intro 4699
+ 1 147
= 4701 147
imp 6 4702
all 4703
ind 6
mp 549 4705 827
+ 1 9
= 4707 0
s 5
s 872
= 4710 147
refl 4709
law 4712
subst 4711 5 0 231 4713
addS 1 0
law 4715
subst 4708 4709 147 4714 4716
intro 4717
gen 4718
mp 4704 4706 4719
mp 7 4700 4720
intro 4721
gen 1162
mp 4 4722 4723"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((((n1 + n2) = (n1 + n3)) → (n2 = n3)) → (((n2 = n3) → ((n1 + n2) = (n1 + n3))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((((n1 + n2) = (n1 + n3)) → (n2 = n3)) ∧ ((n2 = n3) → ((n1 + n2) = (n1 + n3)))))))))) :=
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
