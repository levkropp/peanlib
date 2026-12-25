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
+ 0 17
+ 18 2
+ 10 17
= 19 20
imp 21 6
all 22
imp 23 6
+ 0 2
= 25 10
imp 26 6
all 27
imp 28 6
imp 24 29
imp 29 24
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
+ 20 96
+ 224 0
+ 8 96
= 225 226
imp 227 83
all 228
imp 229 83
imp 92 230
imp 230 92
hyp
imp 174 83
spec 180 0 233
spec 179 8 235
+ 226 20
s 237
+ 238 0
= 239 237
imp 240 83
all 241
imp 242 83
+ 45 8
spec 143 244 233
+ 224 9
+ 246 0
= 247 237
imp 248 83
all 249
imp 250 83
= 239 246
imp 252 83
all 253
imp 254 83
+ 20 111
+ 256 96
s 257
+ 258 0
+ 96 111
+ 260 130
= 259 261
imp 262 83
all 263
imp 264 83
+ 261 0
= 266 8
imp 267 83
all 268
imp 269 83
= 259 8
imp 271 83
all 272
imp 273 83
imp 270 274
imp 265 275
+ 96 203
+ 277 111
s 278
+ 279 0
= 280 20
imp 281 83
all 282
imp 283 83
= 280 8
imp 285 83
all 286
imp 287 83
imp 92 288
imp 284 289
all 290
+ 8 20
+ 292 147
s 244
spec 109 294 233
spec 291 293 295
spec 276 244 296
+ 294 1
= 298 293
spec 253 1 233
+ 238 1
= 301 0
* 54 8
* 54 20
* 1 96
+ 305 54
+ 304 306
+ 303 307
+ 55 308
= 0 246
= 246 0
+ 305 1
+ 304 312
+ 303 313
+ 51 314
* 1 8
+ 195 306
+ 316 317
+ 55 318
+ 315 319
+ 314 318
= 321 308
+ 1 54
= 323 54
* 54 96
* 1 111
+ 326 1
+ 325 327
+ 304 328
+ 326 54
+ 305 330
+ 195 331
+ 329 332
+ 325 330
+ 304 334
= 333 335
+ 51 329
+ 55 332
+ 337 338
+ 55 335
= 339 340
imp 336 341
imp 324 342
* 54 111
* 1 203
+ 345 1
+ 344 346
+ 325 347
+ 345 54
+ 326 349
+ 305 350
+ 348 351
= 352 8
+ 51 348
+ 55 351
+ 354 355
+ 55 8
= 356 357
imp 353 358
imp 324 359
all 360
= 323 20
* 54 203
* 1 202
+ 364 1
+ 363 365
+ 344 366
+ 364 54
+ 345 368
+ 326 369
+ 367 370
= 371 8
+ 51 367
+ 55 370
+ 373 374
= 375 213
imp 372 376
imp 362 377
all 378
all 379
* 54 202
v n7
* 1 382
+ 383 1
+ 381 384
+ 363 385
+ 386 96
= 387 8
+ 51 386
+ 55 96
+ 389 390
= 391 213
imp 388 392
imp 362 393
all 394
all 395
all 396
+ 51 111
+ 398 390
= 399 213
imp 207 400
imp 362 401
all 402
all 403
all 404
all 405
+ 1 203
= 407 20
+ 398 211
= 409 213
imp 207 410
imp 408 411
all 412
all 413
all 414
all 415
all 416
spec 222 1 233
spec 417 54 418
spec 406 314 419
spec 397 318 420
spec 380 54 421
spec 361 308 422
spec 343 0 423
spec 6 54 233
mp 324 424 425
+ 313 317
= 427 307
+ 54 1
= 429 54
+ 328 331
= 431 334
+ 55 328
+ 51 331
+ 433 434
+ 55 334
= 435 436
imp 432 437
imp 430 438
+ 347 350
= 440 8
+ 55 347
+ 51 350
+ 442 443
= 444 357
imp 441 445
imp 430 446
all 447
= 429 20
+ 366 369
= 450 8
+ 55 366
+ 51 369
+ 452 453
= 454 213
imp 451 455
imp 449 456
all 457
all 458
+ 385 96
= 460 8
+ 55 385
+ 51 96
+ 462 463
= 464 213
imp 461 465
imp 449 466
all 467
all 468
all 469
+ 55 111
+ 471 463
= 472 213
imp 207 473
imp 449 474
all 475
all 476
all 477
all 478
+ 54 203
= 480 20
+ 471 211
= 482 213
imp 207 483
imp 481 484
all 485
all 486
all 487
all 488
all 489
spec 222 54 233
spec 490 1 491
spec 479 313 492
spec 470 317 493
spec 459 54 494
spec 448 307 495
spec 439 8 496
spec 3 54 233
mp 430 497 498
+ 312 306
= 500 306
+ 327 330
= 502 330
+ 55 327
+ 51 330
+ 504 505
+ 55 330
= 506 507
imp 503 508
imp 430 509
+ 346 349
= 511 8
+ 55 346
+ 51 349
+ 513 514
= 515 357
imp 512 516
imp 430 517
all 518
+ 365 368
= 520 8
+ 55 365
+ 51 368
+ 522 523
= 524 213
imp 521 525
imp 449 526
all 527
all 528
+ 384 96
= 530 8
+ 55 384
+ 532 463
= 533 213
imp 531 534
imp 449 535
all 536
all 537
all 538
spec 479 312 492
spec 539 306 540
spec 529 54 541
spec 519 306 542
spec 510 20 543
mp 430 544 498
+ 1 1
= 546 1
+ 51 1
+ 51 54
+ 548 549
= 550 549
imp 324 551
imp 547 552
= 323 8
+ 51 8
= 550 555
imp 554 556
imp 547 557
all 558
= 546 20
= 550 213
imp 554 561
imp 560 562
all 563
all 564
+ 1 96
= 566 8
+ 548 463
= 568 213
imp 567 569
imp 560 570
all 571
all 572
all 573
+ 398 463
= 575 213
imp 207 576
imp 560 577
all 578
all 579
all 580
all 581
spec 417 1 418
spec 582 1 583
spec 574 54 584
spec 565 1 585
spec 559 54 586
spec 553 96 587
spec 3 1 233
mp 547 588 589
mp 324 590 425
mp 501 545 591
mp 428 499 592
mp 322 426 593
= 147 319
= 292 315
+ 316 329
= 224 597
= 9 0
+ 597 0
= 246 600
imp 599 601
imp 598 602
= 260 8
= 130 0
= 261 11
imp 605 606
imp 604 607
all 608
+ 111 203
= 610 8
+ 610 20
= 612 11
imp 183 613
imp 611 614
all 615
all 616
spec 190 292 233
spec 617 147 618
spec 609 315 619
spec 603 319 620
= 224 0
+ 195 312
+ 303 623
+ 51 624
+ 316 313
+ 51 626
+ 625 627
+ 624 626
= 629 314
+ 305 327
+ 304 631
+ 195 328
+ 632 633
= 634 329
+ 51 632
+ 51 633
+ 636 637
= 638 337
imp 635 639
imp 547 640
+ 326 346
+ 325 642
+ 305 347
+ 643 644
= 645 8
+ 51 643
+ 51 644
+ 647 648
= 649 555
imp 646 650
imp 547 651
all 652
+ 345 365
+ 344 654
+ 326 366
+ 655 656
= 657 8
+ 51 655
+ 51 656
+ 659 660
= 661 213
imp 658 662
imp 560 663
all 664
all 665
+ 364 384
+ 363 667
+ 668 96
= 669 8
+ 51 668
+ 671 463
= 672 213
imp 670 673
imp 560 674
all 675
all 676
all 677
spec 582 624 583
spec 678 626 679
spec 666 1 680
spec 653 314 681
spec 641 0 682
mp 547 683 589
+ 623 313
= 685 313
+ 631 328
= 687 328
+ 55 631
+ 51 328
+ 689 690
= 691 433
imp 688 692
imp 430 693
+ 642 347
= 695 8
+ 55 642
+ 51 347
+ 697 698
= 699 357
imp 696 700
imp 430 701
all 702
+ 654 366
= 704 8
+ 55 654
+ 51 366
+ 706 707
= 708 213
imp 705 709
imp 449 710
all 711
all 712
+ 667 96
= 714 8
+ 55 667
+ 716 463
= 717 213
imp 715 718
imp 449 719
all 720
all 721
all 722
spec 479 623 492
spec 723 313 724
spec 713 54 725
spec 703 313 726
spec 694 8 727
mp 430 728 498
+ 312 312
= 730 312
+ 327 327
= 732 327
+ 51 327
+ 734 504
= 735 504
imp 733 736
imp 324 737
+ 346 346
= 739 8
+ 51 346
+ 741 513
= 742 357
imp 740 743
imp 324 744
all 745
+ 365 365
= 747 8
+ 51 365
+ 749 522
= 750 213
imp 748 751
imp 362 752
all 753
all 754
+ 51 384
+ 756 390
= 757 213
imp 531 758
imp 362 759
all 760
all 761
all 762
spec 406 312 419
spec 763 312 764
spec 755 54 765
spec 746 312 766
spec 738 20 767
mp 324 768 425
+ 548 548
= 770 548
imp 547 771
imp 547 772
= 546 8
= 770 555
imp 774 775
imp 547 776
all 777
= 770 213
imp 774 779
imp 560 780
all 781
all 782
spec 574 1 584
spec 783 1 784
spec 778 1 785
spec 773 96 786
mp 547 787 589
mp 547 788 589
mp 731 769 789
mp 686 729 790
mp 630 684 791
= 20 627
= 8 625
+ 316 632
= 20 795
= 96 0
+ 795 0
= 224 798
imp 797 799
imp 796 800
= 111 0
= 260 11
imp 802 803
imp 182 804
all 805
= 111 8
= 117 11
imp 183 808
imp 807 809
all 810
all 811
spec 190 8 233
spec 812 20 813
spec 806 625 814
spec 801 627 815
= 0 795
= 795 0
+ 1 8
spec 6 8 233
+ 1 624
+ 1 632
= 822 5
= 632 0
+ 8 1
add0 8
law 826
+ 8 623
+ 20 631
= 829 28
= 631 0
add0 1
law 832
+ 1 312
+ 1 327
= 835 5
= 327 0
= 327 2
spec 52 96 233
refl 312
law 840
subst 838 305 1 839 841
subst 837 546 1 833 842
refl 834
law 844
subst 836 312 1 843 845
+ 0 327
= 631 847
spec 52 20 233
refl 623
law 850
subst 848 195 1 849 851
subst 831 834 546 846 852
subst 831 546 1 833 853
refl 828
law 855
subst 830 623 1 854 856
+ 0 631
= 632 858
spec 56 8 233
refl 624
law 861
subst 859 303 8 860 862
subst 824 828 825 857 863
subst 824 825 8 827 864
refl 821
law 866
subst 823 624 8 865 867
+ 0 632
= 795 869
spec 52 0 233
refl 625
law 872
subst 870 51 1 871 873
subst 818 821 819 868 874
subst 818 819 8 820 875
subst 817 625 8 876 873
mp 794 816 877
+ 316 633
= 0 879
= 879 0
+ 1 20
spec 6 20 233
+ 1 626
+ 1 633
= 885 5
= 633 0
+ 1 313
+ 1 328
= 889 5
= 328 0
+ 20 1
add0 20
law 893
+ 20 312
+ 96 327
= 896 97
refl 895
law 898
subst 897 312 1 843 899
= 328 847
spec 56 20 233
refl 313
law 903
subst 901 304 20 902 904
subst 891 895 892 900 905
subst 891 892 20 894 906
refl 888
law 908
subst 890 313 20 907 909
+ 0 328
= 633 911
spec 52 8 233
refl 626
law 914
subst 912 316 1 913 915
subst 887 888 882 910 916
subst 887 882 20 883 917
refl 884
law 919
subst 886 626 20 918 920
+ 0 633
= 879 922
refl 627
law 924
subst 923 51 1 871 925
subst 881 884 882 921 926
subst 881 882 20 883 927
subst 880 627 20 928 925
mp 793 878 929
subst 622 628 315 792 930
mp 596 621 931
+ 54 8
= 933 0
+ 51 318
+ 316 623
+ 55 936
+ 935 937
+ 318 936
= 939 318
+ 195 631
+ 332 941
= 942 332
+ 51 332
+ 55 941
+ 944 945
= 946 338
imp 943 947
imp 324 948
+ 305 642
+ 351 950
= 951 8
+ 51 351
+ 55 950
+ 953 954
= 955 357
imp 952 956
imp 324 957
all 958
+ 326 654
+ 370 960
= 961 8
+ 51 370
+ 55 960
+ 963 964
= 965 213
imp 962 966
imp 362 967
all 968
all 969
+ 383 54
+ 364 971
+ 345 972
+ 973 96
= 974 8
+ 51 973
+ 976 390
= 977 213
imp 975 978
imp 362 979
all 980
all 981
all 982
spec 406 318 419
spec 983 936 984
spec 970 54 985
spec 959 318 986
spec 949 0 987
mp 324 988 425
+ 317 623
= 990 317
+ 331 631
= 992 331
+ 51 631
+ 434 994
= 995 434
imp 993 996
imp 547 997
+ 350 642
= 999 8
+ 51 642
+ 443 1001
= 1002 555
imp 1000 1003
imp 547 1004
all 1005
+ 369 654
= 1007 8
+ 51 654
+ 453 1009
= 1010 213
imp 1008 1011
imp 560 1012
all 1013
all 1014
+ 972 96
= 1016 8
+ 51 972
+ 1018 463
= 1019 213
imp 1017 1020
imp 560 1021
all 1022
all 1023
all 1024
spec 582 317 583
spec 1025 623 1026
spec 1015 1 1027
spec 1006 317 1028
spec 998 8 1029
mp 547 1030 589
+ 306 312
= 1032 306
+ 330 327
= 1034 330
+ 505 734
= 1036 505
imp 1035 1037
imp 547 1038
+ 349 346
= 1040 8
+ 514 741
= 1042 555
imp 1041 1043
imp 547 1044
all 1045
+ 368 365
= 1047 8
+ 523 749
= 1049 213
imp 1048 1050
imp 560 1051
all 1052
all 1053
+ 971 96
= 1055 8
+ 51 971
+ 1057 463
= 1058 213
imp 1056 1059
imp 560 1060
all 1061
all 1062
all 1063
spec 582 306 583
spec 1064 312 1065
spec 1054 1 1066
spec 1046 306 1067
spec 1039 20 1068
mp 547 1069 589
+ 549 548
= 1071 549
imp 430 1072
imp 547 1073
= 429 8
= 1071 555
imp 1075 1076
imp 547 1077
all 1078
= 1071 213
imp 1075 1080
imp 560 1081
all 1082
all 1083
+ 54 96
= 1085 8
+ 549 463
= 1087 213
imp 1086 1088
imp 560 1089
all 1090
all 1091
all 1092
spec 582 54 583
spec 1093 1 1094
spec 1084 1 1095
spec 1079 54 1096
spec 1074 96 1097
mp 547 1098 589
mp 430 1099 498
mp 1033 1070 1100
mp 991 1031 1101
mp 940 989 1102
= 0 937
= 54 935
+ 316 332
= 54 1106
+ 1106 0
= 933 1108
imp 88 1109
imp 1107 1110
= 54 8
+ 54 20
= 1113 11
imp 183 1114
imp 1112 1115
all 1116
all 1117
spec 190 54 233
spec 1118 0 1119
spec 1117 935 1120
spec 1111 937 1121
= 54 318
= 54 0
+ 316 0
= 54 1125
imp 1124 1126
spec 200 0 233
spec 199 54 1128
spec 1127 318 1129
= 54 317
= 54 196
imp 1124 1132
+ 305 0
= 8 1134
imp 88 1135
all 1136
spec 200 8 233
spec 1137 54 1138
spec 1133 317 1139
= 54 306
= 54 1134
imp 1124 1142
+ 326 0
= 8 1144
imp 88 1145
all 1146
spec 200 20 233
spec 1147 54 1148
spec 1143 306 1149
= 54 54
= 54 1144
imp 1124 1152
+ 345 0
= 8 1154
imp 88 1155
all 1156
spec 200 96 233
spec 1157 54 1158
spec 1153 54 1159
refl 54
law 1161
mp 1151 1160 1162
mp 1141 1150 1163
mp 1131 1140 1164
mp 1123 1130 1165
mp 1105 1122 1166
+ 303 941
= 0 1168
= 1168 0
add0 0
law 1171
+ 0 936
+ 8 941
= 1174 11
= 941 0
+ 1 623
+ 1 631
= 1178 5
refl 1177
law 1180
subst 1179 623 1 854 1181
= 941 858
refl 936
law 1184
subst 1183 316 1 913 1185
subst 1176 1177 546 1182 1186
subst 1176 546 1 833 1187
refl 1173
law 1189
subst 1175 936 1 1188 1190
+ 0 941
= 1168 1192
spec 56 0 233
refl 937
law 1195
subst 1193 55 0 1194 1196
subst 1170 1173 2 1191 1197
subst 1170 2 0 1172 1198
subst 1169 937 0 1199 1196
mp 1104 1167 1200
subst 934 938 319 1103 1201
spec 193 0 233
subst 599 192 319 1202 1203
mp 595 932 1204
subst 311 320 309 594 1205
refl 293
law 1207
subst 310 293 309 1206 1208
+ 51 936
+ 309 1210
+ 308 936
= 1212 308
+ 335 941
= 1214 335
+ 51 941
+ 340 1216
= 1217 340
imp 1215 1218
imp 430 1219
+ 344 349
+ 325 1221
+ 1222 950
= 1223 8
+ 55 1222
+ 51 950
+ 1225 1226
= 1227 357
imp 1224 1228
imp 430 1229
all 1230
+ 363 368
+ 344 1232
+ 1233 960
= 1234 8
+ 55 1233
+ 51 960
+ 1236 1237
= 1238 213
imp 1235 1239
imp 449 1240
all 1241
all 1242
+ 381 971
+ 363 1244
+ 1245 96
= 1246 8
+ 55 1245
+ 1248 463
= 1249 213
imp 1247 1250
imp 449 1251
all 1252
all 1253
all 1254
spec 479 308 492
spec 1255 936 1256
spec 1243 54 1257
spec 1231 308 1258
spec 1220 0 1259
mp 430 1260 498
+ 307 623
= 1262 307
+ 334 631
= 1264 334
+ 436 994
= 1266 436
imp 1265 1267
imp 430 1268
+ 1221 642
= 1270 8
+ 55 1221
+ 1272 1001
= 1273 357
imp 1271 1274
imp 430 1275
all 1276
+ 1232 654
= 1278 8
+ 55 1232
+ 1280 1009
= 1281 213
imp 1279 1282
imp 449 1283
all 1284
all 1285
+ 1244 96
= 1287 8
+ 55 1244
+ 1289 463
= 1290 213
imp 1288 1291
imp 449 1292
all 1293
all 1294
all 1295
spec 479 307 492
spec 1296 623 1297
spec 1286 54 1298
spec 1277 307 1299
spec 1269 8 1300
mp 430 1301 498
+ 507 734
= 1303 507
imp 1035 1304
imp 430 1305
+ 55 349
+ 1307 741
= 1308 357
imp 1041 1309
imp 430 1310
all 1311
+ 55 368
+ 1313 749
= 1314 213
imp 1048 1315
imp 449 1316
all 1317
all 1318
+ 55 971
+ 1320 463
= 1321 213
imp 1056 1322
imp 449 1323
all 1324
all 1325
all 1326
spec 479 306 492
spec 1327 312 1328
spec 1319 54 1329
spec 1312 306 1330
spec 1306 20 1331
mp 430 1332 498
mp 1033 1333 1100
mp 1263 1302 1334
mp 1213 1261 1335
= 1 1210
= 294 309
+ 303 335
= 238 1339
= 1 0
+ 1339 0
= 301 1342
imp 1341 1343
imp 1340 1344
= 258 8
+ 258 1
= 1347 11
imp 1341 1348
imp 1346 1349
all 1350
= 279 8
+ 279 20
= 1353 11
imp 183 1354
imp 1352 1355
all 1356
all 1357
spec 190 294 233
spec 1358 1 1359
spec 1351 309 1360
spec 1345 1210 1361
= 238 0
+ 54 244
+ 54 237
= 1365 0
+ 55 314
+ 935 1367
+ 318 314
= 1369 308
+ 332 329
= 1371 335
+ 55 329
+ 944 1373
= 1374 340
imp 1372 1375
imp 324 1376
+ 351 348
= 1378 8
+ 55 348
+ 953 1380
= 1381 357
imp 1379 1382
imp 324 1383
all 1384
+ 370 367
= 1386 8
+ 55 367
+ 963 1388
= 1389 213
imp 1387 1390
imp 362 1391
all 1392
all 1393
spec 983 314 984
spec 1394 54 1395
spec 1385 308 1396
spec 1377 0 1397
mp 324 1398 425
+ 317 313
= 1400 307
+ 331 328
= 1402 334
+ 434 433
= 1404 436
imp 1403 1405
imp 324 1406
+ 350 347
= 1408 8
+ 443 442
= 1410 357
imp 1409 1411
imp 324 1412
all 1413
+ 369 366
= 1415 8
+ 453 452
= 1417 213
imp 1416 1418
imp 362 1419
all 1420
all 1421
+ 1018 390
= 1423 213
imp 1017 1424
imp 362 1425
all 1426
all 1427
all 1428
spec 406 317 419
spec 1429 313 1430
spec 1422 54 1431
spec 1414 307 1432
spec 1407 8 1433
mp 324 1434 425
+ 505 504
= 1436 507
imp 1035 1437
imp 324 1438
+ 514 513
= 1440 357
imp 1041 1441
imp 324 1442
all 1443
+ 523 522
= 1445 213
imp 1048 1446
imp 362 1447
all 1448
all 1449
+ 1057 390
= 1451 213
imp 1056 1452
imp 362 1453
all 1454
all 1455
all 1456
spec 406 306 419
spec 1457 312 1458
spec 1450 54 1459
spec 1444 306 1460
spec 1439 20 1461
mp 324 1462 425
mp 1033 1463 1100
mp 1401 1435 1464
mp 1370 1399 1465
= 244 1367
= 237 0
= 1365 1108
imp 1468 1469
imp 1107 1470
= 257 0
+ 54 257
= 1473 11
imp 1472 1474
imp 1112 1475
all 1476
spec 1118 244 1119
spec 1477 935 1478
spec 1471 1367 1479
mp 1105 1480 1166
+ 55 626
+ 1482 625
+ 626 624
= 1484 314
+ 633 632
= 1486 329
+ 55 633
+ 1488 636
= 1489 1373
imp 1487 1490
imp 430 1491
+ 644 643
= 1493 8
+ 55 644
+ 1495 647
= 1496 357
imp 1494 1497
imp 430 1498
all 1499
+ 656 655
= 1501 8
+ 55 656
+ 1503 659
= 1504 213
imp 1502 1505
imp 449 1506
all 1507
all 1508
+ 345 385
+ 1510 96
= 1511 8
+ 55 1510
+ 1513 463
= 1514 213
imp 1512 1515
imp 449 1516
all 1517
all 1518
all 1519
spec 479 626 492
spec 1520 624 1521
spec 1509 54 1522
spec 1500 314 1523
spec 1492 0 1524
mp 430 1525 498
+ 313 623
= 1527 313
+ 328 631
= 1529 328
+ 690 689
= 1531 433
imp 1530 1532
imp 324 1533
+ 347 642
= 1535 8
+ 698 697
= 1537 357
imp 1536 1538
imp 324 1539
all 1540
+ 366 654
= 1542 8
+ 707 706
= 1544 213
imp 1543 1545
imp 362 1546
all 1547
all 1548
+ 51 385
+ 1550 390
= 1551 213
imp 461 1552
imp 362 1553
all 1554
all 1555
all 1556
spec 406 313 419
spec 1557 623 1558
spec 1549 54 1559
spec 1541 313 1560
spec 1534 8 1561
mp 324 1562 425
+ 504 734
= 1564 504
imp 733 1565
imp 430 1566
+ 513 741
= 1568 357
imp 740 1569
imp 430 1570
all 1571
+ 522 749
= 1573 213
imp 748 1574
imp 449 1575
all 1576
all 1577
spec 539 312 540
spec 1578 54 1579
spec 1572 312 1580
spec 1567 20 1581
mp 430 1582 498
mp 731 1583 789
mp 1528 1563 1584
mp 1485 1526 1585
= 45 1482
+ 303 633
= 226 1588
+ 1588 0
= 237 1590
imp 183 1591
imp 1589 1592
= 256 8
= 257 11
imp 797 1595
imp 1594 1596
all 1597
= 277 8
+ 277 20
= 1600 11
imp 183 1601
imp 1599 1602
all 1603
all 1604
spec 190 45 233
spec 1605 8 1606
spec 1598 1482 1607
spec 1593 625 1608
= 226 0
+ 937 627
+ 936 626
= 1612 626
+ 941 633
= 1614 633
+ 945 637
= 1616 1488
imp 1615 1617
imp 430 1618
+ 950 644
= 1620 8
+ 954 648
= 1622 357
imp 1621 1623
imp 430 1624
all 1625
+ 960 656
= 1627 8
+ 964 660
= 1629 213
imp 1628 1630
imp 449 1631
all 1632
all 1633
+ 345 667
+ 1635 96
= 1636 8
+ 55 1635
+ 1638 463
= 1639 213
imp 1637 1640
imp 449 1641
all 1642
all 1643
all 1644
spec 479 936 492
spec 1645 626 1646
spec 1634 54 1647
spec 1626 626 1648
spec 1619 0 1649
mp 430 1650 498
+ 994 690
= 1652 690
imp 688 1653
imp 547 1654
+ 1001 698
= 1656 555
imp 696 1657
imp 547 1658
all 1659
+ 1009 707
= 1661 213
imp 705 1662
imp 560 1663
all 1664
all 1665
+ 51 667
+ 1667 463
= 1668 213
imp 715 1669
imp 560 1670
all 1671
all 1672
all 1673
spec 582 623 583
spec 1674 313 1675
spec 1666 1 1676
spec 1660 313 1677
spec 1655 8 1678
mp 547 1679 589
mp 686 1680 790
mp 1613 1651 1681
= 8 1168
+ 1168 0
= 226 1684
imp 797 1685
imp 1683 1686
= 256 11
imp 802 1688
imp 40 1689
all 1690
spec 190 0 233
spec 189 20 1692
spec 1691 937 1693
spec 1687 627 1694
mp 1104 1695 1200
mp 793 1696 929
subst 1610 1611 1482 1682 1697
mp 1587 1609 1698
mp 794 1699 877
subst 1468 1483 1367 1586 1700
mp 1467 1481 1701
subst 1366 1368 309 1466 1702
spec 193 244 233
subst 1363 1364 309 1703 1704
mp 1338 1362 1705
= 1 936
= 1 1125
imp 1341 1708
spec 199 1 1128
spec 1709 936 1710
= 1 623
= 1 196
imp 1341 1713
spec 1137 1 1138
spec 1714 623 1715
= 1 312
= 1 1134
imp 1341 1718
spec 1147 1 1148
spec 1719 312 1720
= 1 1
= 1 1144
imp 1341 1723
spec 1157 1 1158
spec 1724 1 1725
refl 1
law 1727
mp 1722 1726 1728
mp 1717 1721 1729
mp 1712 1716 1730
mp 1707 1711 1731
mp 1337 1706 1732
subst 302 1211 309 1336 1733
subst 302 309 293 1209 1734
mp 299 300 1735
intro 1736
mp 255 297 1737
+ 260 0
= 1739 256
imp 1740 83
all 1741
imp 1742 83
+ 256 8
= 266 1744
imp 1745 83
all 1746
imp 1747 83
imp 166 1748
imp 1743 1749
+ 610 0
= 1751 277
imp 1752 83
all 1753
imp 1754 83
+ 612 0
+ 277 8
= 1756 1757
imp 1758 83
all 1759
imp 1760 83
imp 92 1761
imp 1755 1762
all 1763
+ 203 202
+ 1765 0
= 1766 96
imp 1767 83
all 1768
imp 1769 83
+ 1765 20
+ 1771 0
= 1772 119
imp 1773 83
all 1774
imp 1775 83
imp 92 1776
imp 1770 1777
all 1778
all 1779
spec 128 292 233
spec 1780 45 1781
spec 1764 147 1782
spec 1750 8 1783
mp 230 1784 233
mp 174 1785 233
mp 251 1738 1786
mp 243 245 1787
intro 1788
mp 234 236 1789
intro 1790
mp 232 233 1791
s 226
+ 1793 0
= 1794 224
imp 1795 83
all 1796
imp 1797 83
imp 1798 83
s 256
+ 1800 0
= 1801 8
imp 1802 83
all 1803
imp 1804 83
imp 1805 83
= 11 256
imp 1807 83
all 1808
imp 1809 83
imp 1806 1810
spec 180 45 233
spec 1811 292 1812
+ 8 224
s 1814
+ 1815 0
= 1816 1814
imp 1817 83
all 1818
imp 1819 83
+ 0 292
spec 143 1821 233
+ 20 1793
+ 1823 0
= 1824 1814
imp 1825 83
all 1826
imp 1827 83
= 1816 1823
imp 1829 83
all 1830
imp 1831 83
+ 20 260
s 1833
+ 1834 0
+ 96 1800
= 1835 1836
imp 1837 83
all 1838
imp 1839 83
+ 1836 0
= 1841 8
imp 1842 83
all 1843
imp 1844 83
= 1835 8
imp 1846 83
all 1847
imp 1848 83
imp 1845 1849
imp 1840 1850
+ 96 610
s 1852
+ 1853 0
= 1854 20
imp 1855 83
all 1856
imp 1857 83
= 1854 8
imp 1859 83
all 1860
imp 1861 83
imp 92 1862
imp 1858 1863
all 1864
s 45
+ 8 1866
s 1821
spec 109 1868 233
spec 1865 1867 1869
spec 1851 1821 1870
+ 1868 1
= 1872 1867
spec 1830 1 233
+ 1815 1
= 1875 0
= 0 1823
= 1823 0
+ 316 307
+ 55 1879
+ 625 1880
+ 624 1879
= 1882 308
+ 195 334
+ 632 1884
= 1885 335
+ 55 1884
+ 636 1887
= 1888 340
imp 1886 1889
imp 324 1890
+ 305 1221
+ 643 1892
= 1893 8
+ 55 1892
+ 647 1895
= 1896 357
imp 1894 1897
imp 324 1898
all 1899
+ 326 1232
+ 655 1901
= 1902 8
+ 55 1901
+ 659 1904
= 1905 213
imp 1903 1906
imp 362 1907
all 1908
all 1909
+ 671 390
= 1911 213
imp 670 1912
imp 362 1913
all 1914
all 1915
all 1916
spec 406 624 419
spec 1917 1879 1918
spec 1910 54 1919
spec 1900 308 1920
spec 1891 0 1921
mp 324 1922 425
+ 623 307
= 1924 307
+ 631 334
= 1926 334
+ 51 334
+ 689 1928
= 1929 436
imp 1927 1930
imp 430 1931
+ 642 1221
= 1933 8
+ 51 1221
+ 697 1935
= 1936 357
imp 1934 1937
imp 430 1938
all 1939
+ 654 1232
= 1941 8
+ 51 1232
+ 706 1943
= 1944 213
imp 1942 1945
imp 449 1946
all 1947
all 1948
spec 723 307 724
spec 1949 54 1950
spec 1940 307 1951
spec 1932 8 1952
mp 430 1953 498
+ 734 507
= 1955 507
imp 503 1956
imp 324 1957
+ 741 1307
= 1959 357
imp 512 1960
imp 324 1961
all 1962
+ 749 1313
= 1964 213
imp 521 1965
imp 362 1966
all 1967
all 1968
spec 763 306 764
spec 1969 54 1970
spec 1963 306 1971
spec 1958 20 1972
mp 324 1973 425
mp 501 1974 591
mp 1925 1954 1975
mp 1883 1923 1976
= 1866 1880
= 1793 0
= 1823 798
imp 1979 1980
imp 796 1981
= 1800 0
= 1836 11
imp 1983 1984
imp 182 1985
all 1986
spec 812 1866 813
spec 1987 625 1988
spec 1982 1880 1989
mp 794 1990 877
+ 54 45
+ 54 226
= 1993 0
+ 935 1482
+ 318 626
= 1996 1879
+ 332 633
= 1998 1884
+ 944 1488
= 2000 1887
imp 1999 2001
imp 324 2002
+ 351 644
= 2004 8
+ 953 1495
= 2006 357
imp 2005 2007
imp 324 2008
all 2009
+ 370 656
= 2011 8
+ 963 1503
= 2013 213
imp 2012 2014
imp 362 2015
all 2016
all 2017
spec 983 626 984
spec 2018 54 2019
spec 2010 1879 2020
spec 2003 0 2021
mp 324 2022 425
+ 434 690
= 2024 1928
imp 1403 2025
imp 547 2026
+ 443 698
= 2028 555
imp 1409 2029
imp 547 2030
all 2031
+ 453 707
= 2033 213
imp 1416 2034
imp 560 2035
all 2036
all 2037
spec 1025 313 1026
spec 2038 1 2039
spec 2032 307 2040
spec 2027 8 2041
mp 547 2042 589
mp 1401 2043 1464
mp 1997 2023 2044
= 1993 1108
imp 1610 2046
imp 1107 2047
= 256 0
+ 54 256
= 2050 11
imp 2049 2051
imp 1112 2052
all 2053
spec 1118 45 1119
spec 2054 935 2055
spec 2048 1482 2056
mp 1105 2057 1166
mp 1587 2058 1698
subst 1994 1995 1880 2045 2059
spec 193 45 233
subst 1979 1992 1880 2060 2061
mp 1978 1991 2062
subst 1878 1881 309 1977 2063
refl 1867
law 2065
subst 1877 1867 309 2064 2066
= 1868 309
= 1815 1339
= 1875 1342
imp 1341 2070
imp 2069 2071
= 1834 8
+ 1834 1
= 2074 11
imp 1341 2075
imp 2073 2076
all 2077
= 1853 8
+ 1853 20
= 2080 11
imp 183 2081
imp 2079 2082
all 2083
all 2084
spec 190 1868 233
spec 2085 1 2086
spec 2078 309 2087
spec 2072 1210 2088
= 1815 0
+ 54 1821
+ 54 1814
= 2092 0
= 1821 1367
= 1814 0
= 2092 1108
imp 2095 2096
imp 1107 2097
= 1833 0
+ 54 1833
= 2100 11
imp 2099 2101
imp 1112 2102
all 2103
spec 1118 1821 1119
spec 2104 935 2105
spec 2098 1367 2106
mp 1105 2107 1166
+ 937 315
+ 936 314
= 2110 314
+ 941 329
= 2112 329
+ 945 337
= 2114 1373
imp 2113 2115
imp 430 2116
+ 950 348
= 2118 8
+ 954 354
= 2120 357
imp 2119 2121
imp 430 2122
all 2123
+ 960 367
= 2125 8
+ 964 373
= 2127 213
imp 2126 2128
imp 449 2129
all 2130
all 2131
spec 1645 314 1646
spec 2132 54 2133
spec 2124 314 2134
spec 2117 0 2135
mp 430 2136 498
+ 994 433
= 2138 433
imp 688 2139
imp 324 2140
+ 1001 442
= 2142 357
imp 696 2143
imp 324 2144
all 2145
+ 1009 452
= 2147 213
imp 705 2148
imp 362 2149
all 2150
all 2151
+ 1667 390
= 2153 213
imp 715 2154
imp 362 2155
all 2156
all 2157
all 2158
spec 406 623 419
spec 2159 313 2160
spec 2152 54 2161
spec 2146 313 2162
spec 2141 8 2163
mp 324 2164 425
mp 686 2165 790
mp 2111 2137 2166
= 1814 1684
imp 622 2168
imp 1683 2169
= 260 0
= 1833 11
imp 2171 2172
imp 40 2173
all 2174
spec 189 292 1692
spec 2175 937 2176
spec 2170 315 2177
mp 1104 2178 1200
mp 596 2179 931
subst 2095 2109 1367 2167 2180
mp 2094 2108 2181
subst 2093 1368 309 1466 2182
spec 193 1821 233
subst 2090 2091 309 2183 2184
mp 2068 2089 2185
mp 1337 2186 1732
subst 1876 1211 309 1336 2187
subst 1876 309 1867 2067 2188
mp 1873 1874 2189
intro 2190
mp 1832 1871 2191
= 1841 21
imp 2193 83
all 2194
imp 2195 83
imp 1805 2196
imp 101 2197
+ 203 0
= 2199 96
imp 2200 83
all 2201
imp 2202 83
+ 203 20
+ 2204 0
= 2205 119
imp 2206 83
all 2207
imp 2208 83
imp 92 2209
imp 2203 2210
all 2211
all 2212
spec 128 8 233
spec 2213 0 2214
spec 126 1866 2215
spec 2198 292 2216
mp 92 2217 233
mp 1798 2218 233
mp 1828 2192 2219
mp 1820 1822 2220
intro 2221
mp 1799 1813 2222
intro 2223
mp 231 1792 2224
intro 2225
intro 2226
intro 2227
gen 2228
gen 2229
gen 2230
gen 2231
intro 2232
* 382 8
+ 2234 203
* 202 8
+ 2236 111
+ 2235 2237
= 2238 0
* 204 0
+ 2240 206
+ 382 202
* 2242 8
+ 203 111
+ 2243 2244
= 2245 0
+ 70 206
* 96 8
+ 2248 2244
+ 2248 0
= 2249 2250
refl 2247
law 2252
subst 2251 206 8 233 2253
+ 64 2244
= 2245 2255
refl 2241
law 2257
subst 2256 204 20 233 2258
subst 2246 2247 213 2254 2259
* 0 203
* 0 202
+ 2262 260
+ 2261 2263
= 0 2245
+ 2261 2262
+ 2266 260
* 8 202
* 8 382
+ 2268 2269
+ 2270 0
+ 2269 0
+ 2268 2272
= 2271 2273
* 20 382
+ 2275 8
+ 2276 0
+ 2275 11
= 2277 2278
all 2279
spec 26 2261 233
spec 2280 2262 2281
spec 2274 260 2282
+ 2266 206
+ 2270 2244
= 2285 2271
+ 0 203
= 2199 2287
spec 18 111 233
spec 2288 96 2289
refl 2284
law 2291
subst 2286 206 260 2290 2292
+ 0 2244
= 2245 2294
= 2243 0
* 1765 0
+ 202 382
* 2298 8
= 2299 0
+ 210 208
+ 2236 2234
= 2302 0
+ 2261 208
+ 2268 2234
+ 2268 0
= 2305 2306
* 382 0
* 0 382
= 2308 2309
spec 66 202 233
spec 2310 0 2311
refl 2304
law 2313
subst 2307 208 2262 2312 2314
+ 0 2234
= 2302 2316
= 208 2262
spec 66 203 233
spec 2318 0 2319
refl 2301
law 2321
subst 2317 210 2261 2320 2322
subst 2303 2304 2266 2315 2323
* 2298 0
+ 208 2308
= 2325 2326
+ 382 8
* 2328 0
+ 2308 59
= 2329 2330
all 2331
spec 80 203 233
spec 2332 202 2333
spec 2327 0 2334
subst 2300 2301 2266 2324 2335
= 2243 64
+ 382 0
+ 0 382
= 2338 2339
spec 18 202 233
spec 2340 203 2341
refl 2240
law 2343
subst 2337 204 1765 2342 2344
subst 2296 2297 2266 2336 2345
subst 2295 2240 2266 2346 2258
subst 2246 2284 2267 2293 2347
subst 2246 2267 2264 2283 2348
subst 2265 2241 2264 2349 2258
+ 2262 111
+ 2261 96
+ 2351 2352
+ 2269 203
+ 2268 111
+ 2354 2355
= 2356 0
+ 2261 260
+ 2262 2358
+ 2269 2306
= 2360 2273
v n8
* 20 2362
+ 2363 11
+ 2363 0
+ 8 2365
= 2364 2366
all 2367
spec 37 2262 233
spec 2368 2261 2369
spec 2361 260 2370
+ 111 2352
+ 2262 2372
+ 203 2355
+ 2269 2374
= 2375 2272
= 2374 0
+ 2261 206
+ 2268 2244
= 2379 2306
refl 2378
law 2381
subst 2380 206 260 2290 2382
+ 203 2306
+ 2268 2199
= 2384 2385
+ 202 11
+ 202 0
+ 8 2388
= 2387 2389
all 2390
spec 37 111 233
spec 2391 2261 2392
spec 2386 96 2393
subst 2377 2378 2358 2383 2394
refl 2373
law 2396
subst 2376 2372 2358 2395 2397
+ 2354 0
+ 2269 2199
= 2399 2400
+ 2363 8
+ 2402 0
= 2403 2364
all 2404
spec 26 2262 233
spec 2405 111 2406
spec 2401 2352 2407
subst 2357 2373 2359 2398 2408
subst 2357 2359 2264 2371 2409
+ 2351 211
+ 2354 2237
= 2412 2399
+ 0 111
= 2237 2414
refl 211
law 2416
subst 2415 210 2261 2320 2417
refl 2411
law 2419
subst 2413 211 2352 2418 2420
+ 0 2237
= 2238 2422
= 2235 2287
refl 209
law 2425
subst 2424 208 2262 2312 2426
refl 212
law 2428
subst 2423 209 2351 2427 2429
subst 2239 2411 2353 2421 2430
subst 2239 2353 2264 2410 2431
subst 2239 2264 2241 2350 2432
subst 2239 2241 213 2260 2433
intro 2434
intro 2435
gen 2436
gen 2437
gen 2438
gen 2439
gen 2440
gen 2441
gen 2442
mp 223 2233 2443
intro 2444
+ 305 8
= 0 2446
= 2446 0
spec 6 0 233
= 2446 16
refl 196
law 2451
subst 2450 195 1 849 2452
subst 2448 5 0 2449 2453
subst 2447 196 0 2454 2452
subst 183 0 196 2455 233
intro 2456
gen 2457
gen 2458
gen 2459
mp 201 2445 2460
intro 2461
+ 0 54
spec 18 0 233
spec 17 54 2464
+ 8 54
= 0 2466
= 2466 0
s 2
s 825
= 2470 147
refl 2469
law 2472
subst 2471 2 0 1172 2473
addS 0 1
law 2475
subst 2468 2469 147 2474 2476
refl 2463
law 2478
subst 2467 2463 147 2477 2479
subst 599 2463 192 2465 2480
gen 2481
mp 194 2462 2482
intro 2483
= 206 0
= 224 28
refl 292
law 2487
subst 2486 20 0 233 2488
+ 0 96
= 206 2490
refl 184
law 2492
subst 2491 96 8 233 2493
subst 2485 292 11 2489 2494
intro 2495
intro 2496
gen 2497
gen 2498
gen 2499
gen 2500
mp 191 2484 2501
intro 2502
imp 158 83
spec 176 0 233
spec 175 8 2505
mp 2504 2506 233
mp 166 233 2507
intro 2508
dne 2509
intro 2510
gen 2511
gen 2512
mp 181 2503 2513
intro 2514
= 0 8
imp 2516 83
spec 169 0 233
spec 168 8 2518
imp 105 83
= 11 96
imp 2521 83
all 2522
imp 2523 83
imp 2520 2524
spec 160 8 233
spec 2525 0 2526
mp 154 2527 233
mp 158 2519 2528
imp 183 105
spec 94 8 233
spec 2530 0 2531
refl 0
law 2533
subst 2516 0 8 233 2534
mp 88 2532 2535
mp 92 233 2536
intro 2537
mp 2517 2529 2538
intro 2539
gen 2540
gen 2541
mp 177 2515 2542
intro 2543
s 96
+ 2545 0
= 2546 20
imp 2547 83
all 2548
imp 2549 83
spec 152 0 233
mp 146 2551 233
s 111
+ 2553 0
= 2554 96
imp 2555 83
all 2556
imp 2557 83
spec 2556 0 233
+ 2553 8
= 2560 0
= 0 96
= 0 117
refl 119
law 2564
subst 2563 119 20 233 2565
refl 20
law 2567
subst 2562 20 119 2566 2568
= 2560 112
= 0 20
refl 8
law 2572
subst 2571 8 147 233 2573
+ 54 2490
+ 96 147
+ 111 9
= 0 2577
= 2577 0
+ 96 192
+ 111 933
= 2581 0
+ 54 97
+ 111 8
+ 54 2584
= 2585 192
= 112 2414
spec 18 96 233
spec 2587 0 2588
refl 2583
law 2590
subst 2586 97 2490 2589 2591
+ 111 192
+ 54 112
= 2593 2594
+ 203 11
+ 8 2199
= 2596 2597
all 2598
spec 37 96 233
spec 2599 54 2600
spec 2595 0 2601
subst 2582 2583 2575 2592 2602
= 2577 112
refl 2576
law 2605
subst 2604 147 192 2481 2606
subst 2579 2580 2575 2603 2607
subst 2578 2576 2575 2608 2606
+ 1085 0
+ 54 111
+ 2611 8
= 2612 0
+ 2611 0
= 2614 2594
+ 933 0
+ 54 11
= 2616 2617
all 2618
spec 26 54 233
spec 2619 96 2620
spec 2615 0 2621
subst 2613 2583 2575 2592 2622
= 2560 16
= 2553 0
+ 96 54
spec 2587 54 2588
+ 111 54
= 0 2628
= 2628 0
+ 96 1
s 2631
+ 111 1
s 2633
= 2634 147
add0 96
law 2636
refl 2632
law 2638
subst 2635 2631 96 2637 2639
addS 96 1
law 2641
subst 2630 2632 2545 2640 2642
refl 2626
law 2644
subst 2629 2626 2545 2643 2645
subst 2625 2626 1085 2627 2646
refl 2546
law 2648
subst 2624 2545 1085 2647 2649
subst 2561 2610 2575 2623 2650
subst 2561 2575 2576 2609 2651
subst 2570 147 8 2574 2652
subst 2561 119 20 2569 2653
mp 2547 2559 2654
intro 2655
mp 2558 233 2656
intro 2657
gen 2658
mp 150 2552 2659
intro 2660
dne 2661
mp 2550 233 2662
intro 2663
= 96 97
subst 2516 0 1 233 2534
= 0 2631
refl 892
law 2668
subst 2667 892 20 894 2669
subst 2665 1 0 2666 2670
subst 797 28 8 233 2671
mp 40 233 2672
intro 2673
dne 2674
mp 2550 233 2675
intro 2676
mp 146 2664 2677
intro 2678
dne 2679
mp 2550 233 2680
intro 2681
gen 2682
mp 91 233 2683
intro 2684
dne 2685
intro 2686
intro 2687
gen 2688
gen 2689
mp 170 2544 2690
intro 2691
= 11 130
imp 2693 83
all 2694
imp 2695 83
imp 178 2696
all 2697
imp 160 2698
all 2699
imp 86 83
= 11 1
imp 2702 83
all 2703
imp 2704 83
imp 2701 2705
all 2706
ind 160
spec 86 0 233
mp 86 233 2709
intro 2710
dne 2711
intro 2712
gen 2713
mp 2707 2708 2714
= 28 2545
imp 2716 83
all 2717
imp 2718 83
= 11 2553
imp 2720 83
all 2721
imp 2722 83
spec 137 0 233
spec 136 20 2724
= 112 8
imp 2726 83
all 2727
imp 2728 83
imp 2729 83
= 11 111
imp 2731 83
all 2732
imp 2733 83
imp 2730 2734
spec 2735 0 233
= 2554 8
imp 2737 83
all 2738
imp 2739 83
= 2554 9
imp 2741 83
all 2742
imp 2743 83
imp 2729 2744
spec 137 20 233
spec 2745 0 2746
mp 105 2747 233
subst 2740 147 8 2574 2748
mp 2550 233 2749
intro 2750
mp 2520 2736 2751
mp 2524 2725 2752
subst 2723 147 8 2574 2753
mp 2719 233 2754
intro 2755
gen 2756
mp 150 2552 2757
intro 2758
dne 2759
mp 2696 233 2760
intro 2761
= 11 2545
imp 2763 83
all 2764
imp 2765 83
spec 86 9 233
subst 2766 1 0 2666 2767
mp 2696 233 2768
intro 2769
mp 146 2762 2770
intro 2771
dne 2772
intro 2773
gen 2774
intro 2775
gen 2776
mp 2700 2715 2777
mp 161 2692 2778
intro 2779
= 147 1
imp 2781 83
= 9 147
imp 2783 83
all 2784
imp 2785 83
imp 2782 2786
imp 152 2787
all 2788
imp 1722 83
= 1 147
imp 2791 83
all 2792
imp 2793 83
imp 2790 2794
ind 152
mp 1722 233 1728
intro 2797
dne 2798
intro 2799
mp 2795 2796 2800
= 147 147
spec 2784 0 233
refl 147
law 2804
mp 2802 2803 2805
intro 2806
intro 2807
intro 2808
gen 2809
mp 2789 2801 2810
mp 153 2780 2811
intro 2812
nz 0
law 2814
+ 8 147
= 2816 825
+ 0 9
= 2818 2
= 9 1
imp 2819 2820
+ 0 130
= 2822 16
= 130 8
imp 2823 2824
all 2825
spec 49 147 233
spec 2826 1 2827
spec 2821 8 2828
+ 20 9
= 2830 0
+ 130 8
= 2832 0
= 0 892
refl 825
law 2835
subst 2834 825 8 827 2836
subst 2833 8 825 2837 233
+ 54 16
= 0 2832
+ 1113 8
= 2841 0
+ 54 21
= 2843 192
= 28 45
spec 18 8 233
spec 2845 0 2846
refl 2617
law 2848
subst 2844 11 16 2847 2849
+ 1113 0
+ 54 28
= 2851 2852
spec 2619 8 2620
spec 2853 0 2854
subst 2842 2617 2839 2850 2855
= 2832 16
spec 2845 54 2846
+ 20 54
= 0 2859
= 2859 0
s 892
= 2862 147
refl 2470
law 2864
subst 2863 825 8 827 2865
addS 8 1
law 2867
subst 2861 2470 9 2866 2868
refl 2466
law 2870
subst 2860 2466 9 2869 2871
subst 605 2466 933 2858 2872
refl 10
law 2874
subst 2857 9 933 2873 2875
subst 2833 2616 2839 2856 2876
subst 2840 10 2839 2877 2875
+ 8 192
+ 20 933
= 2880 0
+ 20 192
= 2882 2852
+ 96 11
+ 8 97
= 2884 2885
all 2886
spec 37 8 233
spec 2887 54 2888
spec 2883 0 2889
subst 2881 2617 2839 2850 2890
= 2830 28
refl 2816
law 2893
subst 2892 147 192 2481 2894
subst 2831 2879 2839 2891 2895
subst 2831 2839 10 2878 2896
subst 2831 10 825 2838 2897
mp 2817 2829 2898
mp 2781 2815 2899
mp 83 233 2900
intro 2901
gen 2902
mp 141 233 2903
intro 2904
dne 2905
intro 2906
gen 2907
mp 144 2813 2908
intro 2909
= 2546 130
imp 2911 83
all 2912
imp 2913 83
spec 2912 0 233
+ 2545 8
= 2916 147
= 0 119
refl 28
law 2919
subst 2918 28 8 233 2920
subst 2571 8 28 2921 2573
= 2916 0
s 28
s 119
= 0 2925
= 2925 0
+ 45 54
+ 226 54
= 2929 0
+ 0 1113
= 2879 2617
spec 37 0 233
spec 36 54 2933
spec 2932 20 2934
+ 0 2859
+ 8 2626
= 2937 11
= 97 2490
spec 18 20 233
spec 2939 54 2940
refl 2936
law 2942
subst 2938 2859 1113 2941 2943
+ 226 0
= 2945 2885
spec 26 0 233
spec 25 20 2947
spec 2946 54 2948
subst 2930 2936 2931 2944 2949
subst 2930 2931 1992 2935 2950
= 0 2929
+ 45 1
s 2953
+ 226 1
s 2955
= 2956 147
add0 45
law 2958
refl 2954
law 2960
subst 2957 2953 45 2959 2961
addS 45 1
law 2963
subst 2930 2954 1866 2962 2964
refl 2928
law 2966
subst 2952 2928 1866 2965 2967
= 2925 147
spec 2939 0 2940
refl 2924
law 2971
subst 2969 28 45 2970 2972
subst 2927 1866 2928 2968 2973
subst 2927 2928 1992 2951 2974
subst 2926 2924 1992 2975 2972
+ 1085 8
= 2977 0
+ 54 119
= 2979 192
refl 2852
law 2981
subst 2980 28 45 2970 2982
= 2610 2583
spec 2619 20 2620
spec 2984 0 2985
subst 2978 2852 1992 2983 2986
= 2916 16
= 2545 0
= 0 2626
= 2626 0
= 2632 147
refl 2862
law 2993
subst 2992 892 20 894 2994
addS 20 1
law 2996
subst 2991 2862 130 2995 2997
refl 2859
law 2999
subst 2990 2859 130 2998 3000
subst 2989 2859 1113 2941 3001
refl 131
law 3003
subst 2988 130 1113 3002 3004
subst 2923 2851 1992 2987 3005
subst 2923 1992 2924 2976 3006
subst 2917 28 8 2922 3007
mp 132 2915 3008
intro 3009
mp 2914 233 3010
intro 3011
gen 3012
mp 91 233 3013
intro 3014
dne 3015
intro 3016
gen 3017
gen 3018
mp 138 2910 3019
intro 3020
+ 203 96
+ 3022 0
= 3023 117
imp 3024 83
all 3025
imp 3026 83
+ 202 111
+ 3028 0
= 3029 3022
imp 3030 83
all 3031
imp 3032 83
+ 3022 11
= 3034 117
spec 3031 11 233
+ 3028 21
= 3037 2490
+ 203 8
= 0 203
+ 202 20
= 0 3041
refl 3039
law 3043
subst 3042 3039 111 233 3044
refl 111
law 3046
subst 3040 111 3039 3045 3047
+ 3041 0
= 3037 3049
= 0 2584
refl 97
law 3052
subst 3051 97 20 233 3053
subst 2562 20 97 3054 2568
= 3037 0
+ 8 277
+ 0 3057
+ 3039 97
+ 3041 2584
= 0 3060
= 3060 0
+ 8 203
+ 3063 2490
+ 20 202
+ 8 111
+ 3065 3066
= 3067 0
+ 0 277
+ 8 3069
spec 2887 0 2888
spec 35 277 3071
+ 203 2490
+ 8 3073
+ 202 3066
+ 20 3075
= 3076 28
= 3075 0
+ 0 3022
+ 8 3028
= 3080 11
+ 0 202
= 2388 3082
spec 18 203 233
spec 3083 96 3084
refl 3079
law 3086
subst 3081 3022 277 3085 3087
+ 382 11
+ 8 2338
= 3089 3090
all 3091
spec 37 203 233
spec 3092 0 3093
spec 2390 96 3094
subst 3078 3079 3069 3088 3095
refl 3074
law 3097
subst 3077 3073 3069 3096 3098
+ 3065 0
+ 20 2388
= 3100 3101
+ 119 0
= 3103 2884
all 3104
spec 26 8 233
spec 3105 203 3106
spec 3102 2490 3107
subst 3068 3074 3070 3099 3108
subst 3068 3070 3058 3072 3109
+ 3063 97
+ 3065 2584
= 3112 3100
refl 3111
law 3114
subst 3113 97 2490 2589 3115
+ 0 2584
= 3060 3117
spec 3083 8 3084
refl 3059
law 3120
subst 3118 3039 3063 3119 3121
subst 3062 3111 3064 3116 3122
subst 3062 3064 3058 3110 3123
subst 3061 3059 3058 3124 3121
+ 277 16
+ 111 202
+ 3127 292
= 3128 0
+ 0 3063
+ 96 3130
+ 8 3065
+ 111 3132
= 3133 0
+ 96 3063
+ 0 3135
+ 111 3065
+ 8 3137
= 3138 11
+ 111 28
+ 20 112
= 3140 3141
spec 2599 8 2600
spec 3142 203 3143
refl 3136
law 3145
subst 3139 3135 3057 3144 3146
+ 111 11
+ 8 112
= 3148 3149
spec 2599 0 2600
spec 3150 3063 3151
subst 3134 3136 3058 3147 3152
+ 203 16
+ 96 3154
+ 202 292
+ 111 3156
= 3157 112
= 3156 0
+ 0 3039
+ 8 3041
= 3161 11
refl 3160
law 3163
subst 3162 3039 3063 3119 3164
spec 2390 8 3094
subst 3159 3160 3130 3165 3166
refl 3155
law 3168
subst 3158 3154 3130 3167 3169
+ 3127 0
+ 111 2388
= 3171 3172
+ 3039 0
= 3174 2596
all 3175
spec 26 96 233
spec 3176 203 3177
spec 3173 16 3178
subst 3129 3155 3131 3170 3179
subst 3129 3131 3058 3153 3180
+ 277 11
+ 3127 21
= 3183 3171
refl 3182
law 3185
subst 3184 11 16 2847 3186
+ 0 21
= 3037 3188
refl 3034
law 3190
subst 3189 3022 277 3085 3191
subst 3056 3182 3126 3187 3192
subst 3056 3126 3058 3181 3193
subst 3056 3058 3059 3125 3194
subst 3050 97 20 3055 3195
subst 3038 3039 111 3048 3196
mp 3035 3036 3197
intro 3198
mp 3033 233 3199
intro 3200
gen 3201
mp 100 233 3202
intro 3203
dne 3204
mp 3027 233 3205
intro 3206
gen 3207
mp 115 233 3208
intro 3209
dne 3210
intro 3211
intro 3212
gen 3213
gen 3214
gen 3215
gen 3216
mp 129 3021 3217
intro 3218
= 112 20
imp 3220 83
all 3221
imp 3222 83
= 3148 20
spec 2201 11 233
+ 203 21
= 3226 0
= 3226 16
= 0 111
= 0 2204
refl 2584
law 3231
subst 3230 2584 96 233 3232
refl 96
law 3234
subst 3229 96 2584 3233 3235
+ 0 3066
+ 2584 0
+ 2204 8
= 0 3239
= 3239 0
+ 3066 0
+ 20 203
+ 3243 8
= 3244 0
+ 8 2414
spec 35 111 3071
+ 20 3039
= 3248 28
spec 2288 0 2289
refl 3149
law 3251
subst 3249 112 2414 3250 3252
+ 3243 0
+ 20 2199
= 3254 3255
spec 3105 111 3106
spec 3256 0 3257
subst 3245 3149 3246 3253 3258
subst 3245 3246 3237 3247 3259
= 3239 16
spec 2288 8 2289
refl 3238
law 3263
subst 3261 2584 3066 3262 3264
subst 3241 3242 3237 3260 3265
subst 3240 3238 3237 3266 3264
+ 111 16
+ 203 292
= 3269 0
+ 8 2204
= 3271 11
refl 3117
law 3273
subst 3272 2584 3066 3262 3274
spec 2391 0 2392
spec 2598 8 3276
subst 3270 3117 3237 3275 3277
= 3226 2199
refl 3148
law 3280
subst 3279 11 16 2847 3281
subst 3227 3268 3237 3278 3282
subst 3227 3237 3238 3267 3283
subst 3228 2584 96 3236 3284
subst 3227 97 20 3055 3285
mp 3224 3225 3286
intro 3287
mp 2203 233 3288
intro 3289
gen 3290
mp 100 233 3291
intro 3292
dne 3293
mp 3223 233 3294
intro 3295
gen 3296
mp 100 233 3297
intro 3298
dne 3299
intro 3300
intro 3301
gen 3302
gen 3303
gen 3304
mp 110 3219 3305
intro 3306
= 825 0
spec 90 1 233
= 892 0
subst 3310 8 0 233 827
mp 3308 3309 3311
intro 3312
intro 3313
gen 3314
gen 3315
mp 95 3307 3316
intro 3317
spec 84 0 233
mp 6 3319 2449
intro 3320
gen 3321
mp 87 3318 3322
intro 3323
* 184 8
= 3325 0
* 0 21
* 8 184
= 3328 0
* 0 20
+ 3330 64
* 8 96
* 8 20
+ 3332 3333
= 3334 0
+ 70 64
+ 2248 3333
= 3337 2250
spec 66 0 233
spec 65 8 3339
refl 3336
law 3341
subst 3338 64 59 3340 3342
+ 0 3333
= 3334 3344
spec 65 20 3339
refl 3331
law 3347
subst 3345 3330 70 3346 3348
subst 3335 3336 77 3343 3349
* 8 97
+ 3332 59
= 3351 3352
spec 74 0 233
spec 73 20 3354
spec 3353 8 3355
subst 3329 3331 77 3350 3356
* 184 0
* 0 184
= 3358 3359
spec 66 21 233
spec 3360 0 3361
subst 3326 3327 77 3357 3362
gen 3363
gen 3364
gen 3365
mp 81 3324 3366
intro 3367
* 20 2816
* 20 147
+ 69 3370
= 3369 3371
imp 72 3372
all 3373
* 8 2
* 8 1
+ 59 3376
= 3375 3377
ind 72
* 20 825
= 3380 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3384 3385
* 20 1
= 0 3387
mul0 8
law 3389
refl 3376
law 3391
subst 3388 3376 1 3390 3392
refl 3383
law 3394
subst 3386 1 3376 3393 3395
= 0 3384
add0 59
law 3398
subst 3397 3383 59 3399 3395
subst 3382 3383 3377 3396 3400
= 3380 70
refl 3375
law 3403
subst 3402 2 0 1172 3404
subst 3381 59 3377 3401 3405
mp 3378 3379 3406
* 96 2830
= 3408 0
* 20 12
s 21
* 96 3411
= 3412 0
+ 68 20
* 96 21
+ 3415 96
= 3416 0
+ 71 20
* 96 20
+ 3419 2248
+ 3420 96
= 3421 0
+ 70 20
+ 69 3423
+ 2248 96
+ 3419 3425
+ 3419 0
= 3426 3427
* 96 9
= 0 3429
mulS 20 0
law 3431
refl 3370
law 3433
subst 3430 3370 3423 3432 3434
refl 3424
law 3436
subst 3428 3423 3370 3435 3437
+ 3420 0
+ 3419 2250
= 3439 3440
* 111 96
+ 3442 8
+ 3443 0
+ 3442 11
= 3444 3445
all 3446
spec 26 69 233
spec 3447 70 3448
spec 3441 20 3449
subst 3422 3424 3371 3438 3450
= 3416 2490
refl 3414
law 3453
subst 3452 68 71 233 3454
subst 3417 3418 3371 3451 3455
mulS 20 11
law 3457
subst 3413 3414 3371 3456 3458
* 96 0
= 3408 3460
addS 8 0
law 3462
refl 3369
law 3464
subst 3461 2816 12 3463 3465
subst 3409 3410 3371 3459 3466
intro 3467
gen 3468
mp 3374 3407 3469
gen 3470
gen 3471
mp 75 3368 3472
intro 3473
* 8 147
* 147 8
= 3475 3476
imp 65 3477
all 3478
* 0 1
= 3480 51
ind 65
= 3376 0
= 0 316
refl 51
law 3485
subst 3484 51 1 871 3486
mul0 0
law 3488
subst 3483 1 51 3487 3489
mp 3481 3482 3490
* 20 9
= 3492 0
+ 59 8
+ 69 20
= 3495 0
+ 64 8
* 9 20
= 0 3498
spec 62 0 233
spec 61 8 3500
refl 3476
law 3502
subst 3499 3476 3497 3501 3503
= 3495 45
refl 3494
law 3506
subst 3505 59 64 233 3507
subst 3496 3497 3476 3504 3508
mulS 8 0
law 3510
subst 3493 3494 3476 3509 3511
intro 3512
gen 3513
mp 3479 3491 3514
gen 3515
mp 67 3474 3516
intro 3517
* 9 147
+ 3475 147
= 3519 3520
imp 61 3521
all 3522
* 147 1
+ 3480 1
= 3524 3525
ind 61
* 9 1
= 3528 0
+ 3376 1
= 0 3530
add0 3480
law 3532
refl 3525
law 3534
subst 3531 3525 3480 3533 3535
= 0 3376
refl 3480
law 3538
subst 3537 3480 1 3489 3539
subst 1341 3480 3525 3536 3540
mul0 147
law 3542
subst 3529 1 3525 3541 3543
mp 3526 3527 3544
* 130 9
= 3546 0
+ 58 9
* 130 8
+ 3549 130
= 3550 0
+ 60 9
+ 69 8
+ 3553 130
= 3554 0
+ 60 8
s 3556
+ 3553 20
s 3558
= 3559 0
+ 3494 0
s 3561
+ 3495 8
s 3563
= 3564 0
+ 3494 147
+ 3495 9
= 3567 2818
= 0 3492
refl 3475
law 3570
subst 3569 3475 3494 3511 3571
refl 3566
law 3573
subst 3568 3494 3475 3572 3574
= 0 3567
addS 3494 0
law 3577
subst 3576 3566 3562 3578 3574
subst 3565 3566 3520 3575 3579
= 3559 147
+ 3553 0
+ 3385 8
= 3582 3583
+ 3419 8
+ 3585 0
+ 3427 8
= 3586 3587
all 3588
spec 32 59 233
spec 3589 0 3590
spec 3584 8 3591
refl 3557
law 3593
subst 3581 3556 3561 3592 3594
subst 3560 3562 3520 3580 3595
addS 60 8
law 3597
subst 3555 3557 3520 3596 3598
= 3550 2822
refl 3548
law 3601
subst 3600 58 60 233 3602
subst 3551 3552 3520 3599 3603
mulS 9 0
law 3605
subst 3547 3548 3520 3604 3606
intro 3607
gen 3608
mp 3523 3545 3609
gen 3610
mp 63 3518 3611
intro 3612
* 54 147
= 3614 147
imp 56 3615
all 3616
* 54 1
= 3618 1
ind 56
mul0 54
law 3621
mp 3619 3620 3622
* 54 9
= 3624 0
+ 55 54
+ 303 54
= 3627 0
+ 55 1
s 3629
+ 303 1
s 3631
= 3632 0
s 55
s 303
= 3635 147
refl 3634
law 3637
subst 3636 55 0 233 3638
= 3632 147
add0 55
law 3641
refl 3630
law 3643
subst 3640 3629 55 3642 3644
subst 3633 3634 147 3639 3645
addS 55 1
law 3647
subst 3628 3630 147 3646 3648
mulS 54 0
law 3650
subst 3625 3626 147 3649 3651
intro 3652
gen 3653
mp 3617 3623 3654
mp 57 3613 3655
intro 3656
* 1 147
= 3658 1
imp 52 3659
all 3660
* 1 1
= 3662 1
ind 52
mul0 1
law 3665
mp 3663 3664 3666
* 1 9
= 3668 0
+ 316 1
= 3670 0
add0 51
law 3672
subst 3671 51 1 233 3673
mulS 1 0
law 3675
subst 3669 548 1 3674 3676
intro 3677
gen 3678
mp 3661 3667 3679
mp 53 3657 3680
intro 3681
= 97 28
= 96 20
imp 3683 3684
= 112 11
imp 3686 807
all 3687
spec 43 20 233
spec 3688 8 3689
spec 3685 0 3690
= 119 0
spec 17 8 2464
subst 1610 16 11 3693 233
subst 3692 45 11 3694 2970
mp 39 3691 3695
intro 3696
gen 3697
gen 3698
gen 3699
mp 50 3682 3700
intro 3701
+ 20 147
= 3703 2816
imp 3704 40
imp 41 3705
all 3706
= 825 2
imp 3708 88
ind 41
subst 3310 2 0 1172 233
subst 183 825 0 3711 2837
intro 3712
mp 3709 3710 3713
= 2924 12
inj 28 11
law 3716
+ 96 9
= 3718 0
subst 3719 2816 12 3463 233
= 0 3718
addS 20 0
law 3722
refl 3703
law 3724
subst 3721 3703 2924 3723 3725
subst 2927 3703 12 3720 3726
mp 3715 3717 3727
mp 39 233 3728
intro 3729
intro 3730
gen 3731
mp 3707 3714 3732
gen 3733
gen 3734
mp 44 3702 3735
intro 3736
+ 96 21
= 3738 0
+ 184 8
= 3740 0
+ 292 0
+ 20 97
= 225 3743
spec 3105 20 3106
spec 3744 0 3745
= 3740 16
spec 2939 8 2940
refl 22
law 3749
subst 3747 21 292 3748 3750
subst 3741 3742 34 3746 3751
= 0 3740
+ 184 0
+ 96 28
= 3754 3755
= 3238 3148
all 3757
spec 26 20 233
spec 3758 8 3759
spec 3756 0 3760
subst 3753 22 23 3761 3750
subst 3739 22 34 3752 3762
gen 3763
gen 3764
gen 3765
mp 38 3737 3766
intro 3767
+ 20 16
+ 119 20
= 0 3770
spec 3758 0 3759
spec 3104 8 3772
refl 29
law 3774
subst 3771 29 3769 3773 3775
= 3738 97
refl 23
law 3778
subst 3777 11 16 2847 3779
subst 3739 3769 29 3776 3780
subst 3741 23 29 3781 3761
gen 3782
gen 3783
gen 3784
mp 33 3768 3785
intro 3786
+ 21 147
+ 20 2816
= 3788 3789
imp 24 3790
all 3791
+ 11 1
+ 8 2
= 3793 3794
ind 24
+ 21 1
= 3797 0
= 21 28
= 0 825
refl 2
law 3801
subst 3800 2 0 1172 3802
refl 11
law 3804
subst 3799 0 2 3803 3805
add0 11
law 3807
subst 3798 11 3794 3806 3808
mp 3795 3796 3809
+ 184 9
= 3811 0
s 22
s 3740
= 3814 0
s 23
s 3738
= 3817 0
+ 20 12
+ 96 3411
= 3820 97
= 0 2830
subst 3822 2816 12 3463 2894
refl 3819
law 3824
subst 3821 12 2816 3823 3825
= 0 3820
addS 20 11
law 3828
subst 3827 3819 3816 3829 3825
subst 3818 3819 3789 3826 3830
= 3814 147
refl 3813
law 3833
subst 3832 22 23 233 3834
subst 3815 3816 3789 3831 3835
addS 21 0
law 3837
subst 3812 3813 3789 3836 3838
intro 3839
gen 3840
mp 3792 3810 3841
gen 3842
gen 3843
mp 27 3787 3844
intro 3845
+ 147 8
= 2816 3847
imp 17 3848
all 3849
= 2 5
ind 17
= 0 819
refl 5
law 3854
subst 3853 5 0 2449 3855
subst 3308 0 5 3856 1172
mp 3851 3852 3857
= 3411 0
s 16
+ 9 20
= 0 3861
spec 14 0 233
spec 13 8 3863
refl 3847
law 3865
subst 3862 3847 3860 3864 3866
= 3411 147
refl 12
law 3869
subst 3868 11 16 233 3870
subst 3859 3860 3847 3867 3871
subst 2831 12 3847 3872 3463
intro 3873
gen 3874
mp 3850 3858 3875
gen 3876
mp 19 3846 3877
intro 3878
+ 9 147
s 2816
= 3880 3881
imp 13 3882
all 3883
+ 147 1
= 3885 2469
ind 13
+ 9 1
= 3888 0
subst 2783 0 2 3803 2805
add0 147
law 3891
subst 3889 147 2469 3890 3892
mp 3886 3887 3893
+ 130 9
= 3895 0
s 10
s 2832
= 3898 0
s 12
s 3411
= 3901 147
refl 3900
law 3903
subst 3902 12 2816 3823 3904
= 3898 147
refl 3897
law 3907
subst 3906 10 12 233 3908
subst 3899 3900 3881 3905 3909
addS 9 0
law 3911
subst 3896 3897 3881 3910 3912
intro 3913
gen 3914
mp 3884 3894 3915
gen 3916
mp 15 3879 3917
intro 3918
+ 1 147
= 3920 147
imp 6 3921
all 3922
ind 6
mp 547 3924 833
+ 1 9
= 3926 0
s 5
s 819
= 3929 147
refl 3928
law 3931
subst 3930 5 0 233 3932
addS 1 0
law 3934
subst 3927 3928 147 3933 3935
intro 3936
gen 3937
mp 3923 3925 3938
mp 7 3919 3939
intro 3940
gen 1172
mp 4 3941 3942"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((((∀ n4 : Nat, ((((n2 + n1) + n4) = (n3 + n1)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)) → ((((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((n2 + n1) + n4) = (n3 + n1)) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → (((∃ n4 : Nat, (((n2 + n1) + n4) = (n3 + n1))) → (∃ n4 : Nat, ((n2 + n4) = n3))) ∧ ((∃ n4 : Nat, ((n2 + n4) = n3)) → (∃ n4 : Nat, (((n2 + n1) + n4) = (n3 + n1))))))))))) :=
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
