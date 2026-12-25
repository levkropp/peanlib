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
s 18
+ 19 2
+ 10 17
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
+ 20 96
s 220
+ 221 0
+ 8 96
= 222 223
imp 224 83
all 225
imp 226 83
imp 166 227
imp 227 166
hyp
imp 158 83
spec 176 0 230
spec 175 8 232
+ 223 20
s 234
+ 235 0
= 236 234
imp 237 83
all 238
imp 239 83
+ 45 8
spec 143 241 230
+ 221 8
+ 243 0
= 244 234
imp 245 83
all 246
imp 247 83
= 236 243
imp 249 83
all 250
imp 251 83
+ 20 111
+ 253 96
s 254
+ 255 0
+ 96 111
s 257
+ 258 20
= 256 259
imp 260 83
all 261
imp 262 83
+ 259 0
= 264 8
imp 265 83
all 266
imp 267 83
= 256 8
imp 269 83
all 270
imp 271 83
imp 268 272
imp 263 273
+ 96 199
+ 275 111
s 276
+ 277 0
= 278 20
imp 279 83
all 280
imp 281 83
= 278 8
imp 283 83
all 284
imp 285 83
imp 92 286
imp 282 287
all 288
+ 8 20
s 290
+ 291 0
s 241
spec 109 293 230
spec 289 292 294
spec 274 241 295
+ 293 1
= 297 292
spec 250 1 230
+ 235 1
= 300 0
* 54 8
* 54 20
* 1 96
+ 304 54
+ 303 305
+ 302 306
+ 55 307
= 0 243
= 243 0
+ 51 307
* 1 8
+ 304 1
+ 191 313
+ 312 314
+ 55 315
+ 311 316
+ 307 315
= 318 307
+ 1 54
= 320 54
* 54 96
* 1 111
+ 323 54
+ 322 324
+ 303 325
+ 323 1
+ 304 327
+ 191 328
+ 326 329
= 330 326
+ 51 326
+ 55 329
+ 332 333
+ 55 326
= 334 335
imp 331 336
imp 321 337
* 54 111
* 1 199
+ 340 54
+ 339 341
+ 322 342
+ 340 1
+ 323 344
+ 304 345
+ 343 346
= 347 8
+ 51 343
+ 55 346
+ 349 350
+ 55 8
= 351 352
imp 348 353
imp 321 354
all 355
= 320 20
* 54 199
* 1 198
+ 359 54
+ 358 360
+ 339 361
+ 359 1
+ 340 363
+ 323 364
+ 362 365
= 366 8
+ 51 362
+ 55 365
+ 368 369
= 370 209
imp 367 371
imp 357 372
all 373
all 374
* 54 198
v n7
* 1 377
+ 378 54
+ 376 379
+ 358 380
+ 381 96
= 382 8
+ 51 381
+ 55 96
+ 384 385
= 386 209
imp 383 387
imp 357 388
all 389
all 390
all 391
+ 51 111
+ 393 385
= 394 209
imp 203 395
imp 357 396
all 397
all 398
all 399
all 400
+ 1 199
= 402 20
+ 393 207
= 404 209
imp 203 405
imp 403 406
all 407
all 408
all 409
all 410
all 411
spec 218 1 230
spec 412 54 413
spec 401 307 414
spec 392 315 415
spec 375 54 416
spec 356 307 417
spec 338 0 418
spec 6 54 230
mp 321 419 420
+ 306 314
= 422 306
+ 54 1
= 424 54
+ 325 328
= 426 325
+ 55 325
+ 51 328
+ 428 429
= 430 428
imp 427 431
imp 425 432
+ 342 345
= 434 8
+ 55 342
+ 51 345
+ 436 437
= 438 352
imp 435 439
imp 425 440
all 441
= 424 20
+ 361 364
= 444 8
+ 55 361
+ 51 364
+ 446 447
= 448 209
imp 445 449
imp 443 450
all 451
all 452
+ 380 96
= 454 8
+ 55 380
+ 51 96
+ 456 457
= 458 209
imp 455 459
imp 443 460
all 461
all 462
all 463
+ 55 111
+ 465 457
= 466 209
imp 203 467
imp 443 468
all 469
all 470
all 471
all 472
+ 54 199
= 474 20
+ 465 207
= 476 209
imp 203 477
imp 475 478
all 479
all 480
all 481
all 482
all 483
spec 218 54 230
spec 484 1 485
spec 473 306 486
spec 464 314 487
spec 453 54 488
spec 442 306 489
spec 433 8 490
spec 3 54 230
mp 425 491 492
+ 305 313
= 494 305
+ 324 327
= 496 324
+ 55 324
+ 51 327
+ 498 499
= 500 498
imp 497 501
imp 425 502
+ 341 344
= 504 8
+ 55 341
+ 51 344
+ 506 507
= 508 352
imp 505 509
imp 425 510
all 511
+ 360 363
= 513 8
+ 55 360
+ 51 363
+ 515 516
= 517 209
imp 514 518
imp 443 519
all 520
all 521
+ 379 96
= 523 8
+ 55 379
+ 525 457
= 526 209
imp 524 527
imp 443 528
all 529
all 530
all 531
spec 473 305 486
spec 532 313 533
spec 522 54 534
spec 512 305 535
spec 503 20 536
mp 425 537 492
+ 1 1
= 539 1
+ 51 54
+ 51 1
+ 541 542
= 543 541
imp 425 544
imp 540 545
= 424 8
+ 51 8
= 543 548
imp 547 549
imp 540 550
all 551
= 539 20
= 543 209
imp 547 554
imp 553 555
all 556
all 557
+ 54 96
= 559 8
+ 541 457
= 561 209
imp 560 562
imp 553 563
all 564
all 565
all 566
+ 393 457
= 568 209
imp 203 569
imp 553 570
all 571
all 572
all 573
all 574
spec 412 1 413
spec 575 54 576
spec 567 1 577
spec 558 1 578
spec 552 54 579
spec 546 96 580
spec 3 1 230
mp 540 581 582
mp 425 583 492
mp 495 538 584
mp 423 493 585
mp 319 421 586
= 0 316
= 291 311
+ 312 326
= 221 590
+ 590 0
= 243 592
imp 88 593
imp 591 594
= 258 8
= 259 11
imp 179 597
imp 596 598
all 599
+ 111 199
s 601
= 602 8
+ 602 20
= 604 11
imp 179 605
imp 603 606
all 607
all 608
spec 186 291 230
spec 609 0 610
spec 600 311 611
spec 595 316 612
= 221 0
+ 54 290
+ 54 220
= 616 0
+ 191 305
+ 312 618
+ 51 619
+ 303 313
+ 302 621
+ 51 622
+ 620 623
+ 619 622
= 625 307
+ 304 324
+ 191 627
+ 322 327
+ 303 629
+ 628 630
= 631 326
+ 51 628
+ 51 630
+ 633 634
= 635 332
imp 632 636
imp 540 637
+ 323 341
+ 304 639
+ 339 344
+ 322 641
+ 640 642
= 643 8
+ 51 640
+ 51 642
+ 645 646
= 647 548
imp 644 648
imp 540 649
all 650
+ 340 360
+ 323 652
+ 358 363
+ 339 654
+ 653 655
= 656 8
+ 51 653
+ 51 655
+ 658 659
= 660 209
imp 657 661
imp 553 662
all 663
all 664
+ 359 379
+ 340 666
+ 667 96
= 668 8
+ 51 667
+ 670 457
= 671 209
imp 669 672
imp 553 673
all 674
all 675
all 676
spec 575 619 576
spec 677 622 678
spec 665 1 679
spec 651 307 680
spec 638 0 681
mp 540 682 582
+ 618 621
= 684 306
+ 627 629
= 686 325
+ 51 627
+ 55 629
+ 688 689
= 690 428
imp 687 691
imp 321 692
+ 639 641
= 694 8
+ 51 639
+ 55 641
+ 696 697
= 698 352
imp 695 699
imp 321 700
all 701
+ 652 654
= 703 8
+ 51 652
+ 55 654
+ 705 706
= 707 209
imp 704 708
imp 357 709
all 710
all 711
+ 666 96
= 713 8
+ 51 666
+ 715 385
= 716 209
imp 714 717
imp 357 718
all 719
all 720
all 721
spec 401 618 414
spec 722 621 723
spec 712 54 724
spec 702 306 725
spec 693 8 726
mp 321 727 420
+ 51 324
+ 55 327
+ 729 730
= 731 498
imp 497 732
imp 321 733
+ 51 341
+ 55 344
+ 735 736
= 737 352
imp 505 738
imp 321 739
all 740
+ 51 360
+ 55 363
+ 742 743
= 744 209
imp 514 745
imp 357 746
all 747
all 748
+ 51 379
+ 750 385
= 751 209
imp 524 752
imp 357 753
all 754
all 755
all 756
spec 401 305 414
spec 757 313 758
spec 749 54 759
spec 741 305 760
spec 734 20 761
mp 321 762 420
mp 495 763 584
mp 685 728 764
mp 626 683 765
= 290 623
= 54 620
+ 312 628
= 54 769
= 220 0
+ 769 0
= 616 772
imp 771 773
imp 770 774
= 54 8
= 257 0
+ 54 257
= 778 11
imp 777 779
imp 776 780
all 781
+ 54 20
= 783 11
imp 179 784
imp 776 785
all 786
all 787
spec 186 54 230
spec 788 290 789
spec 782 620 790
spec 775 623 791
= 54 619
= 54 0
+ 312 0
= 54 795
imp 794 796
spec 196 0 230
spec 195 54 798
spec 797 619 799
= 54 618
= 54 192
imp 794 802
+ 304 0
= 8 804
imp 88 805
all 806
spec 196 8 230
spec 807 54 808
spec 803 618 809
= 54 305
= 54 804
imp 794 812
+ 323 0
= 8 814
imp 88 815
all 816
spec 196 20 230
spec 817 54 818
spec 813 305 819
= 54 54
= 54 814
imp 794 822
+ 340 0
= 8 824
imp 88 825
all 826
spec 196 96 230
spec 827 54 828
spec 823 54 829
refl 54
law 831
mp 821 830 832
mp 811 820 833
mp 801 810 834
mp 793 800 835
mp 768 792 836
+ 302 314
+ 51 838
+ 312 621
+ 51 840
+ 839 841
+ 838 840
= 843 622
+ 303 328
+ 191 629
+ 845 846
= 847 630
+ 51 845
+ 51 846
+ 849 850
= 851 634
imp 848 852
imp 540 853
+ 322 345
+ 304 641
+ 855 856
= 857 8
+ 51 855
+ 51 856
+ 859 860
= 861 548
imp 858 862
imp 540 863
all 864
+ 339 364
+ 323 654
+ 866 867
= 868 8
+ 51 866
+ 51 867
+ 870 871
= 872 209
imp 869 873
imp 553 874
all 875
all 876
+ 378 1
+ 359 878
+ 358 879
+ 880 96
= 881 8
+ 51 880
+ 883 457
= 884 209
imp 882 885
imp 553 886
all 887
all 888
all 889
spec 575 838 576
spec 890 840 891
spec 877 1 892
spec 865 622 893
spec 854 0 894
mp 540 895 582
+ 314 621
= 897 621
+ 328 629
= 899 629
+ 55 328
+ 51 629
+ 901 902
= 903 689
imp 900 904
imp 425 905
+ 345 641
= 907 8
+ 55 345
+ 51 641
+ 909 910
= 911 352
imp 908 912
imp 425 913
all 914
+ 364 654
= 916 8
+ 55 364
+ 51 654
+ 918 919
= 920 209
imp 917 921
imp 443 922
all 923
all 924
+ 879 96
= 926 8
+ 55 879
+ 928 457
= 929 209
imp 927 930
imp 443 931
all 932
all 933
all 934
spec 473 314 486
spec 935 621 936
spec 925 54 937
spec 915 621 938
spec 906 8 939
mp 425 940 492
+ 313 313
= 942 313
+ 327 327
= 944 327
+ 499 730
= 946 730
imp 945 947
imp 321 948
+ 344 344
= 950 8
+ 507 736
= 952 352
imp 951 953
imp 321 954
all 955
+ 363 363
= 957 8
+ 516 743
= 959 209
imp 958 960
imp 357 961
all 962
all 963
+ 878 96
= 965 8
+ 51 878
+ 967 385
= 968 209
imp 966 969
imp 357 970
all 971
all 972
all 973
spec 401 313 414
spec 974 313 975
spec 964 54 976
spec 956 313 977
spec 949 20 978
mp 321 979 420
+ 542 542
= 981 542
imp 540 982
imp 540 983
= 539 8
= 981 548
imp 985 986
imp 540 987
all 988
= 981 209
imp 985 990
imp 553 991
all 992
all 993
+ 1 96
= 995 8
+ 542 457
= 997 209
imp 996 998
imp 553 999
all 1000
all 1001
all 1002
spec 575 1 576
spec 1003 1 1004
spec 994 1 1005
spec 989 1 1006
spec 984 96 1007
mp 540 1008 582
mp 540 1009 582
mp 943 980 1010
mp 898 941 1011
mp 844 896 1012
= 20 841
= 8 839
+ 312 845
= 20 1016
= 96 0
+ 1016 0
= 220 1019
imp 1018 1020
imp 1017 1021
= 111 0
= 257 11
imp 1023 1024
imp 178 1025
all 1026
= 111 8
= 117 11
imp 179 1029
imp 1028 1030
all 1031
all 1032
spec 186 8 230
spec 1033 20 1034
spec 1027 839 1035
spec 1022 841 1036
= 0 1016
= 1016 0
+ 1 8
spec 6 8 230
+ 1 838
+ 1 845
= 1043 5
= 845 0
+ 8 1
add0 8
law 1047
+ 8 314
+ 20 328
= 1050 28
= 328 0
add0 1
law 1053
+ 1 313
+ 1 327
= 1056 5
= 327 0
= 327 2
spec 52 96 230
refl 313
law 1061
subst 1059 304 1 1060 1062
subst 1058 539 1 1054 1063
refl 1055
law 1065
subst 1057 313 1 1064 1066
+ 0 327
= 328 1068
spec 52 20 230
refl 314
law 1071
subst 1069 191 1 1070 1072
subst 1052 1055 539 1067 1073
subst 1052 539 1 1054 1074
refl 1049
law 1076
subst 1051 314 1 1075 1077
+ 0 328
= 845 1079
spec 56 8 230
refl 838
law 1082
subst 1080 302 8 1081 1083
subst 1045 1049 1046 1078 1084
subst 1045 1046 8 1048 1085
refl 1042
law 1087
subst 1044 838 8 1086 1088
+ 0 845
= 1016 1090
spec 52 0 230
refl 839
law 1093
subst 1091 51 1 1092 1094
subst 1039 1042 1040 1089 1095
subst 1039 1040 8 1041 1096
subst 1038 839 8 1097 1094
mp 1015 1037 1098
+ 312 846
= 0 1100
= 1100 0
+ 1 20
spec 6 20 230
+ 1 840
+ 1 846
= 1106 5
= 846 0
+ 1 621
+ 1 629
= 1110 5
= 629 0
+ 20 1
add0 20
law 1114
+ 20 313
+ 96 327
= 1117 97
refl 1116
law 1119
subst 1118 313 1 1064 1120
= 629 1068
spec 56 20 230
refl 621
law 1124
subst 1122 303 20 1123 1125
subst 1112 1116 1113 1121 1126
subst 1112 1113 20 1115 1127
refl 1109
law 1129
subst 1111 621 20 1128 1130
+ 0 629
= 846 1132
spec 52 8 230
refl 840
law 1135
subst 1133 312 1 1134 1136
subst 1108 1109 1103 1131 1137
subst 1108 1103 20 1104 1138
refl 1105
law 1140
subst 1107 840 20 1139 1141
+ 0 846
= 1100 1143
refl 841
law 1145
subst 1144 51 1 1092 1146
subst 1102 1105 1103 1142 1147
subst 1102 1103 20 1104 1148
subst 1101 841 20 1149 1146
mp 1014 1099 1150
subst 771 842 623 1013 1151
mp 767 837 1152
subst 617 624 311 766 1153
spec 189 290 230
subst 614 615 311 1154 1155
mp 589 613 1156
+ 302 329
= 0 1158
= 1158 0
add0 0
law 1161
+ 0 315
+ 8 329
= 1164 11
= 329 0
+ 1 314
+ 1 328
= 1168 5
refl 1167
law 1170
subst 1169 314 1 1075 1171
= 329 1079
refl 315
law 1174
subst 1173 312 1 1134 1175
subst 1166 1167 539 1172 1176
subst 1166 539 1 1054 1177
refl 1163
law 1179
subst 1165 315 1 1178 1180
+ 0 329
= 1158 1182
spec 56 0 230
refl 316
law 1185
subst 1183 55 0 1184 1186
subst 1160 1163 2 1181 1187
subst 1160 2 0 1162 1188
subst 1159 316 0 1189 1186
mp 588 1157 1190
subst 310 317 308 587 1191
refl 292
law 1193
subst 309 292 308 1192 1194
+ 51 315
+ 308 1196
+ 51 329
+ 335 1198
= 1199 335
imp 331 1200
imp 425 1201
+ 55 343
+ 51 346
+ 1203 1204
= 1205 352
imp 348 1206
imp 425 1207
all 1208
+ 55 362
+ 51 365
+ 1210 1211
= 1212 209
imp 367 1213
imp 443 1214
all 1215
all 1216
+ 55 381
+ 1218 457
= 1219 209
imp 383 1220
imp 443 1221
all 1222
all 1223
all 1224
spec 473 307 486
spec 1225 315 1226
spec 1217 54 1227
spec 1209 307 1228
spec 1202 0 1229
mp 425 1230 492
mp 319 1231 586
= 1 1196
= 293 308
+ 302 326
= 235 1235
= 1 0
+ 1235 0
= 300 1238
imp 1237 1239
imp 1236 1240
= 255 8
+ 255 1
= 1243 11
imp 1237 1244
imp 1242 1245
all 1246
= 277 8
+ 277 20
= 1249 11
imp 179 1250
imp 1248 1251
all 1252
all 1253
spec 186 293 230
spec 1254 1 1255
spec 1247 308 1256
spec 1241 1196 1257
= 235 0
+ 54 241
+ 54 234
= 1261 0
+ 55 622
+ 620 1263
+ 55 630
+ 633 1265
= 1266 335
imp 632 1267
imp 321 1268
+ 55 642
+ 645 1270
= 1271 352
imp 644 1272
imp 321 1273
all 1274
+ 55 655
+ 658 1276
= 1277 209
imp 657 1278
imp 357 1279
all 1280
all 1281
+ 670 385
= 1283 209
imp 669 1284
imp 357 1285
all 1286
all 1287
all 1288
spec 401 619 414
spec 1289 622 1290
spec 1282 54 1291
spec 1275 307 1292
spec 1269 0 1293
mp 321 1294 420
mp 626 1295 765
= 241 1263
= 234 0
= 1261 772
imp 1298 1299
imp 770 1300
= 254 0
+ 54 254
= 1303 11
imp 1302 1304
imp 776 1305
all 1306
spec 788 241 789
spec 1307 620 1308
spec 1301 1263 1309
mp 768 1310 836
+ 55 840
+ 1312 839
+ 840 838
= 1314 622
+ 846 845
= 1316 630
+ 55 846
+ 1318 849
= 1319 1265
imp 1317 1320
imp 425 1321
+ 856 855
= 1323 8
+ 55 856
+ 1325 859
= 1326 352
imp 1324 1327
imp 425 1328
all 1329
+ 867 866
= 1331 8
+ 55 867
+ 1333 870
= 1334 209
imp 1332 1335
imp 443 1336
all 1337
all 1338
+ 376 878
+ 340 1340
+ 1341 96
= 1342 8
+ 55 1341
+ 1344 457
= 1345 209
imp 1343 1346
imp 443 1347
all 1348
all 1349
all 1350
spec 473 840 486
spec 1351 838 1352
spec 1339 54 1353
spec 1330 622 1354
spec 1322 0 1355
mp 425 1356 492
+ 621 314
= 1358 621
+ 629 328
= 1360 629
+ 902 901
= 1362 689
imp 1361 1363
imp 321 1364
+ 641 345
= 1366 8
+ 910 909
= 1368 352
imp 1367 1369
imp 321 1370
all 1371
+ 654 364
= 1373 8
+ 919 918
= 1375 209
imp 1374 1376
imp 357 1377
all 1378
all 1379
+ 1340 96
= 1381 8
+ 51 1340
+ 1383 385
= 1384 209
imp 1382 1385
imp 357 1386
all 1387
all 1388
all 1389
spec 401 621 414
spec 1390 314 1391
spec 1380 54 1392
spec 1372 621 1393
spec 1365 8 1394
mp 321 1395 420
+ 730 499
= 1397 730
imp 945 1398
imp 425 1399
+ 736 507
= 1401 352
imp 951 1402
imp 425 1403
all 1404
+ 743 516
= 1406 209
imp 958 1407
imp 443 1408
all 1409
all 1410
+ 55 878
+ 1412 457
= 1413 209
imp 966 1414
imp 443 1415
all 1416
all 1417
all 1418
spec 473 313 486
spec 1419 313 1420
spec 1411 54 1421
spec 1405 313 1422
spec 1400 20 1423
mp 425 1424 492
mp 943 1425 1010
mp 1359 1396 1426
mp 1315 1357 1427
= 45 1312
+ 302 846
= 223 1430
+ 1430 0
= 234 1432
imp 179 1433
imp 1431 1434
= 253 8
= 254 11
imp 1018 1437
imp 1436 1438
all 1439
= 275 8
+ 275 20
= 1442 11
imp 179 1443
imp 1441 1444
all 1445
all 1446
spec 186 45 230
spec 1447 8 1448
spec 1440 1312 1449
spec 1435 839 1450
= 223 0
+ 316 841
+ 315 840
= 1454 840
+ 329 846
= 1456 846
+ 333 850
= 1458 1318
imp 1457 1459
imp 425 1460
+ 346 856
= 1462 8
+ 350 860
= 1464 352
imp 1463 1465
imp 425 1466
all 1467
+ 365 867
= 1469 8
+ 369 871
= 1471 209
imp 1470 1472
imp 443 1473
all 1474
all 1475
+ 340 879
+ 1477 96
= 1478 8
+ 55 1477
+ 1480 457
= 1481 209
imp 1479 1482
imp 443 1483
all 1484
all 1485
all 1486
spec 473 315 486
spec 1487 840 1488
spec 1476 54 1489
spec 1468 840 1490
spec 1461 0 1491
mp 425 1492 492
+ 429 902
= 1494 902
imp 900 1495
imp 540 1496
+ 437 910
= 1498 548
imp 908 1499
imp 540 1500
all 1501
+ 447 919
= 1503 209
imp 917 1504
imp 553 1505
all 1506
all 1507
+ 51 879
+ 1509 457
= 1510 209
imp 927 1511
imp 553 1512
all 1513
all 1514
all 1515
spec 575 314 576
spec 1516 621 1517
spec 1508 1 1518
spec 1502 621 1519
spec 1497 8 1520
mp 540 1521 582
mp 898 1522 1011
mp 1455 1493 1523
= 8 1158
+ 1158 0
= 223 1526
imp 1018 1527
imp 1525 1528
= 253 11
imp 1023 1530
imp 40 1531
all 1532
spec 186 0 230
spec 185 20 1534
spec 1533 316 1535
spec 1529 841 1536
mp 588 1537 1190
mp 1014 1538 1150
subst 1452 1453 1312 1524 1539
mp 1429 1451 1540
mp 1015 1541 1098
subst 1298 1313 1263 1428 1542
mp 1297 1311 1543
subst 1262 1264 308 1296 1544
spec 189 241 230
subst 1259 1260 308 1545 1546
mp 1234 1258 1547
= 1 315
= 1 795
imp 1237 1550
spec 195 1 798
spec 1551 315 1552
= 1 314
= 1 192
imp 1237 1555
spec 807 1 808
spec 1556 314 1557
= 1 313
= 1 804
imp 1237 1560
spec 817 1 818
spec 1561 313 1562
= 1 1
= 1 814
imp 1237 1565
spec 827 1 828
spec 1566 1 1567
refl 1
law 1569
mp 1564 1568 1570
mp 1559 1563 1571
mp 1554 1558 1572
mp 1549 1553 1573
mp 1233 1548 1574
subst 301 1197 308 1232 1575
subst 301 308 292 1195 1576
mp 298 299 1577
intro 1578
mp 252 296 1579
+ 258 0
= 1581 253
imp 1582 83
all 1583
imp 1584 83
+ 253 8
= 264 1586
imp 1587 83
all 1588
imp 1589 83
imp 92 1590
imp 1585 1591
+ 602 0
= 1593 275
imp 1594 83
all 1595
imp 1596 83
+ 604 0
+ 275 8
= 1598 1599
imp 1600 83
all 1601
imp 1602 83
imp 92 1603
imp 1597 1604
all 1605
+ 199 198
s 1607
+ 1608 0
= 1609 96
imp 1610 83
all 1611
imp 1612 83
+ 1608 20
+ 1614 0
= 1615 119
imp 1616 83
all 1617
imp 1618 83
imp 92 1619
imp 1613 1620
all 1621
all 1622
spec 128 291 230
spec 1623 45 1624
spec 1606 0 1625
spec 1592 8 1626
mp 227 1627 230
mp 158 1628 230
mp 248 1580 1629
mp 240 242 1630
intro 1631
mp 231 233 1632
intro 1633
mp 229 230 1634
+ 223 0
= 1636 220
imp 1637 83
all 1638
imp 1639 83
imp 1640 83
+ 253 0
= 1642 8
imp 1643 83
all 1644
imp 1645 83
imp 1646 83
= 10 253
imp 1648 83
all 1649
imp 1650 83
imp 1647 1651
spec 176 45 230
spec 1652 290 1653
+ 8 220
s 1655
+ 1656 0
= 1657 1655
imp 1658 83
all 1659
imp 1660 83
+ 0 290
spec 143 1662 230
+ 130 223
+ 1664 0
= 1665 1655
imp 1666 83
all 1667
imp 1668 83
= 1657 1664
imp 1670 83
all 1671
imp 1672 83
+ 20 257
s 1674
+ 1675 0
s 96
+ 1677 253
= 1676 1678
imp 1679 83
all 1680
imp 1681 83
+ 1678 0
= 1683 8
imp 1684 83
all 1685
imp 1686 83
= 1676 8
imp 1688 83
all 1689
imp 1690 83
imp 1687 1691
imp 1682 1692
+ 96 601
s 1694
+ 1695 0
= 1696 20
imp 1697 83
all 1698
imp 1699 83
= 1696 8
imp 1701 83
all 1702
imp 1703 83
imp 92 1704
imp 1700 1705
all 1706
+ 9 45
s 1662
spec 109 1709 230
spec 1707 1708 1710
spec 1693 1662 1711
+ 1709 1
= 1713 1708
spec 1671 1 230
+ 1656 1
= 1716 0
= 0 1664
= 1664 0
+ 302 618
+ 51 1720
+ 1721 1312
+ 1720 840
= 1723 307
+ 303 627
+ 1725 846
= 1726 326
+ 51 1725
+ 1728 1318
= 1729 335
imp 1727 1730
imp 321 1731
+ 322 639
+ 1733 856
= 1734 8
+ 51 1733
+ 1736 1325
= 1737 352
imp 1735 1738
imp 321 1739
all 1740
+ 339 652
+ 1742 867
= 1743 8
+ 51 1742
+ 1745 1333
= 1746 209
imp 1744 1747
imp 357 1748
all 1749
all 1750
+ 358 666
+ 1752 96
= 1753 8
+ 51 1752
+ 1755 385
= 1756 209
imp 1754 1757
imp 357 1758
all 1759
all 1760
all 1761
spec 401 1720 414
spec 1762 840 1763
spec 1751 54 1764
spec 1741 307 1765
spec 1732 0 1766
mp 321 1767 420
+ 55 627
+ 1769 902
= 1770 428
imp 687 1771
imp 425 1772
+ 55 639
+ 1774 910
= 1775 352
imp 695 1776
imp 425 1777
all 1778
+ 55 652
+ 1780 919
= 1781 209
imp 704 1782
imp 443 1783
all 1784
all 1785
+ 55 666
+ 1787 457
= 1788 209
imp 714 1789
imp 443 1790
all 1791
all 1792
all 1793
spec 473 618 486
spec 1794 621 1795
spec 1786 54 1796
spec 1779 306 1797
spec 1773 8 1798
mp 425 1799 492
mp 685 1800 764
mp 1724 1768 1801
= 9 1721
+ 312 1725
= 130 1804
+ 1804 0
= 1664 1806
imp 1452 1807
imp 1805 1808
= 1677 8
= 253 0
= 1678 11
imp 1811 1812
imp 1810 1813
all 1814
s 111
= 1816 8
+ 1816 20
= 1818 11
imp 179 1819
imp 1817 1820
all 1821
all 1822
spec 186 9 230
spec 1823 45 1824
spec 1815 1721 1825
spec 1809 1312 1826
= 130 0
+ 54 8
= 783 0
+ 620 839
+ 619 838
= 1832 1720
+ 628 845
= 1834 1725
+ 633 849
= 1836 1728
imp 1835 1837
imp 540 1838
+ 640 855
= 1840 8
+ 645 859
= 1842 548
imp 1841 1843
imp 540 1844
all 1845
+ 653 866
= 1847 8
+ 658 870
= 1849 209
imp 1848 1850
imp 553 1851
all 1852
all 1853
spec 677 838 678
spec 1854 1 1855
spec 1846 1720 1856
spec 1839 0 1857
mp 540 1858 582
+ 618 314
= 1860 618
+ 627 328
= 1862 627
+ 688 901
= 1864 1769
imp 1863 1865
imp 321 1866
+ 639 345
= 1868 8
+ 696 909
= 1870 352
imp 1869 1871
imp 321 1872
all 1873
+ 652 364
= 1875 8
+ 705 918
= 1877 209
imp 1876 1878
imp 357 1879
all 1880
all 1881
spec 722 314 723
spec 1882 54 1883
spec 1874 618 1884
spec 1867 8 1885
mp 321 1886 420
+ 729 499
= 1888 729
imp 497 1889
imp 540 1890
+ 735 507
= 1892 548
imp 505 1893
imp 540 1894
all 1895
+ 742 516
= 1897 209
imp 514 1898
imp 553 1899
all 1900
all 1901
+ 750 457
= 1903 209
imp 524 1904
imp 553 1905
all 1906
all 1907
all 1908
spec 575 305 576
spec 1909 313 1910
spec 1902 1 1911
spec 1896 305 1912
spec 1891 20 1913
mp 540 1914 582
mp 495 1915 584
mp 1861 1887 1916
mp 1833 1859 1917
= 783 772
imp 179 1919
imp 770 1920
= 559 11
imp 1018 1922
imp 776 1923
all 1924
spec 788 8 789
spec 1925 620 1926
spec 1921 839 1927
mp 768 1928 836
mp 1015 1929 1098
subst 1830 1831 1721 1918 1930
spec 189 8 230
subst 1828 1829 1721 1931 1932
mp 1803 1827 1933
mp 1429 1934 1540
subst 1719 1722 308 1802 1935
refl 1708
law 1937
subst 1718 1708 308 1936 1938
= 1709 308
= 1656 1235
= 1716 1238
imp 1237 1942
imp 1941 1943
= 1675 8
+ 1675 1
= 1946 11
imp 1237 1947
imp 1945 1948
all 1949
= 1695 8
+ 1695 20
= 1952 11
imp 179 1953
imp 1951 1954
all 1955
all 1956
spec 186 1709 230
spec 1957 1 1958
spec 1950 308 1959
spec 1944 1196 1960
= 1656 0
+ 54 1662
+ 54 1655
= 1964 0
= 1662 1263
= 1655 0
= 1964 772
imp 1967 1968
imp 770 1969
= 1674 0
+ 54 1674
= 1972 11
imp 1971 1973
imp 776 1974
all 1975
spec 788 1662 789
spec 1976 620 1977
spec 1970 1263 1978
mp 768 1979 836
+ 316 623
+ 315 622
= 1982 622
+ 329 630
= 1984 630
+ 333 634
= 1986 1265
imp 1985 1987
imp 425 1988
+ 346 642
= 1990 8
+ 350 646
= 1992 352
imp 1991 1993
imp 425 1994
all 1995
+ 365 655
= 1997 8
+ 369 659
= 1999 209
imp 1998 2000
imp 443 2001
all 2002
all 2003
spec 1487 622 1488
spec 2004 54 2005
spec 1996 622 2006
spec 1989 0 2007
mp 425 2008 492
+ 429 689
= 2010 689
imp 900 2011
imp 321 2012
+ 437 697
= 2014 352
imp 908 2015
imp 321 2016
all 2017
+ 447 706
= 2019 209
imp 917 2020
imp 357 2021
all 2022
all 2023
+ 1509 385
= 2025 209
imp 927 2026
imp 357 2027
all 2028
all 2029
all 2030
spec 401 314 414
spec 2031 621 2032
spec 2024 54 2033
spec 2018 621 2034
spec 2013 8 2035
mp 321 2036 420
mp 898 2037 1011
mp 1983 2009 2038
= 1655 1526
imp 771 2040
imp 1525 2041
= 1674 11
imp 777 2043
imp 40 2044
all 2045
spec 185 290 1534
spec 2046 316 2047
spec 2042 623 2048
mp 588 2049 1190
mp 767 2050 1152
subst 1967 1981 1263 2039 2051
mp 1966 1980 2052
subst 1965 1264 308 1296 2053
spec 189 1662 230
subst 1962 1963 308 2054 2055
mp 1940 1961 2056
mp 1233 2057 1574
subst 1717 1197 308 1232 2058
subst 1717 308 1708 1939 2059
mp 1714 1715 2060
intro 2061
mp 1673 1712 2062
+ 1677 0
= 2064 20
imp 2065 83
all 2066
imp 2067 83
= 1683 21
imp 2069 83
all 2070
imp 2071 83
imp 1646 2072
imp 2068 2073
+ 1816 0
= 2075 96
imp 2076 83
all 2077
imp 2078 83
+ 1818 0
= 2080 119
imp 2081 83
all 2082
imp 2083 83
imp 92 2084
imp 2079 2085
all 2086
s 199
+ 2088 0
= 2089 96
imp 2090 83
all 2091
imp 2092 83
+ 2088 20
+ 2094 0
= 2095 119
imp 2096 83
all 2097
imp 2098 83
imp 92 2099
imp 2093 2100
all 2101
all 2102
spec 128 9 230
spec 2103 0 2104
spec 2087 45 2105
spec 2074 290 2106
mp 166 2107 230
mp 1640 2108 230
mp 1669 2063 2109
mp 1661 1663 2110
intro 2111
mp 1641 1654 2112
intro 2113
mp 228 1635 2114
intro 2115
intro 2116
intro 2117
gen 2118
gen 2119
gen 2120
gen 2121
intro 2122
* 377 8
+ 2124 199
* 198 8
+ 2126 111
+ 2125 2127
= 2128 0
* 200 0
+ 2130 202
+ 377 198
* 2132 8
+ 199 111
+ 2133 2134
= 2135 0
+ 70 202
* 96 8
+ 2138 2134
+ 2138 0
= 2139 2140
refl 2137
law 2142
subst 2141 202 8 230 2143
+ 64 2134
= 2135 2145
refl 2131
law 2147
subst 2146 200 20 230 2148
subst 2136 2137 209 2144 2149
* 0 199
* 0 198
+ 2152 257
+ 2151 2153
= 0 2135
+ 2151 2152
+ 2156 257
* 8 198
* 8 377
+ 2158 2159
+ 2160 0
+ 2159 0
+ 2158 2162
= 2161 2163
* 20 377
+ 2165 8
+ 2166 0
+ 2165 11
= 2167 2168
all 2169
spec 26 2151 230
spec 2170 2152 2171
spec 2164 257 2172
+ 2156 202
+ 2160 2134
= 2175 2161
+ 199 0
+ 0 199
= 2177 2178
spec 18 111 230
spec 2179 96 2180
refl 2174
law 2182
subst 2176 202 257 2181 2183
+ 0 2134
= 2135 2185
= 2133 0
* 1607 0
+ 198 377
* 2189 8
= 2190 0
+ 206 204
+ 2126 2124
= 2193 0
+ 2151 204
+ 2158 2124
+ 2158 0
= 2196 2197
* 377 0
* 0 377
= 2199 2200
spec 66 198 230
spec 2201 0 2202
refl 2195
law 2204
subst 2198 204 2152 2203 2205
+ 0 2124
= 2193 2207
= 204 2152
spec 66 199 230
spec 2209 0 2210
refl 2192
law 2212
subst 2208 206 2151 2211 2213
subst 2194 2195 2156 2206 2214
* 2189 0
+ 204 2199
= 2216 2217
+ 377 8
* 2219 0
+ 2199 59
= 2220 2221
all 2222
spec 80 199 230
spec 2223 198 2224
spec 2218 0 2225
subst 2191 2192 2156 2215 2226
= 2133 64
+ 377 0
+ 0 377
= 2229 2230
spec 18 198 230
spec 2231 199 2232
refl 2130
law 2234
subst 2228 200 1607 2233 2235
subst 2187 2188 2156 2227 2236
subst 2186 2130 2156 2237 2148
subst 2136 2174 2157 2184 2238
subst 2136 2157 2154 2173 2239
subst 2155 2131 2154 2240 2148
+ 2152 111
+ 2151 96
+ 2242 2243
+ 2159 199
+ 2158 111
+ 2245 2246
= 2247 0
+ 2151 257
+ 2152 2249
+ 2159 2197
= 2251 2163
v n8
* 20 2253
+ 2254 11
+ 2254 0
+ 8 2256
= 2255 2257
all 2258
spec 37 2152 230
spec 2259 2151 2260
spec 2252 257 2261
+ 111 2243
+ 2152 2263
+ 199 2246
+ 2159 2265
= 2266 2162
= 2265 0
+ 2151 202
+ 2158 2134
= 2270 2197
refl 2269
law 2272
subst 2271 202 257 2181 2273
+ 199 2197
+ 2158 2177
= 2275 2276
+ 198 11
+ 198 0
+ 8 2279
= 2278 2280
all 2281
spec 37 111 230
spec 2282 2151 2283
spec 2277 96 2284
subst 2268 2269 2249 2274 2285
refl 2264
law 2287
subst 2267 2263 2249 2286 2288
+ 2245 0
+ 2159 2177
= 2290 2291
+ 2254 8
+ 2293 0
= 2294 2255
all 2295
spec 26 2152 230
spec 2296 111 2297
spec 2292 2243 2298
subst 2248 2264 2250 2289 2299
subst 2248 2250 2154 2262 2300
+ 2242 207
+ 2245 2127
= 2303 2290
+ 0 111
= 2127 2305
refl 207
law 2307
subst 2306 206 2151 2211 2308
refl 2302
law 2310
subst 2304 207 2243 2309 2311
+ 0 2127
= 2128 2313
= 2125 2178
refl 205
law 2316
subst 2315 204 2152 2203 2317
refl 208
law 2319
subst 2314 205 2242 2318 2320
subst 2129 2302 2244 2312 2321
subst 2129 2244 2154 2301 2322
subst 2129 2154 2131 2241 2323
subst 2129 2131 209 2150 2324
intro 2325
intro 2326
gen 2327
gen 2328
gen 2329
gen 2330
gen 2331
gen 2332
gen 2333
mp 219 2123 2334
intro 2335
+ 304 8
= 0 2337
= 2337 0
spec 6 0 230
= 2337 16
refl 192
law 2342
subst 2341 191 1 1070 2343
subst 2339 5 0 2340 2344
subst 2338 192 0 2345 2343
subst 179 0 192 2346 230
intro 2347
gen 2348
gen 2349
gen 2350
mp 197 2336 2351
intro 2352
= 9 0
+ 0 54
spec 18 0 230
spec 17 54 2356
+ 8 54
= 0 2358
= 2358 0
s 2
s 1046
= 2362 147
refl 2361
law 2364
subst 2363 2 0 1162 2365
addS 0 1
law 2367
subst 2360 2361 147 2366 2368
refl 2355
law 2370
subst 2359 2355 147 2369 2371
subst 2354 2355 188 2357 2372
gen 2373
mp 190 2353 2374
intro 2375
= 202 0
= 220 28
refl 290
law 2379
subst 2378 20 0 230 2380
+ 0 96
= 202 2382
refl 180
law 2384
subst 2383 96 8 230 2385
subst 2377 290 11 2381 2386
intro 2387
intro 2388
gen 2389
gen 2390
gen 2391
gen 2392
mp 187 2376 2393
intro 2394
= 0 8
imp 2396 83
spec 169 0 230
spec 168 8 2398
imp 105 83
= 11 96
imp 2401 83
all 2402
imp 2403 83
imp 2400 2404
spec 160 8 230
spec 2405 0 2406
mp 154 2407 230
mp 158 2399 2408
imp 179 105
spec 94 8 230
spec 2410 0 2411
refl 0
law 2413
subst 2396 0 8 230 2414
mp 88 2412 2415
mp 92 230 2416
intro 2417
mp 2397 2409 2418
intro 2419
gen 2420
gen 2421
mp 177 2395 2422
intro 2423
spec 152 0 230
mp 146 2425 230
spec 2077 0 230
+ 1816 8
= 2428 0
= 0 96
= 0 117
refl 119
law 2432
subst 2431 119 20 230 2433
refl 20
law 2435
subst 2430 20 119 2434 2436
= 2428 112
= 0 20
refl 8
law 2440
subst 2439 8 147 230 2441
+ 54 2382
+ 96 147
+ 111 9
= 0 2445
= 2445 0
+ 96 188
+ 111 1829
= 2449 0
+ 54 97
+ 111 8
+ 54 2452
= 2453 188
= 112 2305
spec 18 96 230
spec 2455 0 2456
refl 2451
law 2458
subst 2454 97 2382 2457 2459
+ 111 188
+ 54 112
= 2461 2462
+ 199 11
+ 8 2177
= 2464 2465
all 2466
spec 37 96 230
spec 2467 54 2468
spec 2463 0 2469
subst 2450 2451 2443 2460 2470
= 2445 112
refl 2444
law 2473
subst 2472 147 188 2373 2474
subst 2447 2448 2443 2471 2475
subst 2446 2444 2443 2476 2474
+ 559 0
+ 54 111
+ 2479 8
= 2480 0
+ 2479 0
= 2482 2462
+ 1829 0
+ 54 11
= 2484 2485
all 2486
spec 26 54 230
spec 2487 96 2488
spec 2483 0 2489
subst 2481 2451 2443 2460 2490
= 2428 16
= 1816 0
+ 96 54
spec 2455 54 2456
+ 111 54
= 0 2496
= 2496 0
+ 96 1
s 2499
+ 111 1
s 2501
= 2502 147
add0 96
law 2504
refl 2500
law 2506
subst 2503 2499 96 2505 2507
addS 96 1
law 2509
subst 2498 2500 1677 2508 2510
refl 2494
law 2512
subst 2497 2494 1677 2511 2513
subst 2493 2494 559 2495 2514
refl 2064
law 2516
subst 2492 1677 559 2515 2517
subst 2429 2478 2443 2491 2518
subst 2429 2443 2444 2477 2519
subst 2438 147 8 2442 2520
subst 2429 119 20 2437 2521
mp 2065 2427 2522
intro 2523
mp 2079 230 2524
intro 2525
gen 2526
mp 150 2426 2527
intro 2528
dne 2529
mp 2068 230 2530
intro 2531
= 96 97
subst 2396 0 1 230 2414
= 0 2499
refl 1113
law 2536
subst 2535 1113 20 1115 2537
subst 2533 1 0 2534 2538
subst 1018 28 8 230 2539
mp 40 230 2540
intro 2541
dne 2542
mp 2068 230 2543
intro 2544
mp 146 2532 2545
intro 2546
dne 2547
mp 2068 230 2548
intro 2549
gen 2550
mp 91 230 2551
intro 2552
dne 2553
intro 2554
intro 2555
gen 2556
gen 2557
mp 170 2424 2558
intro 2559
imp 166 83
= 11 130
imp 2562 83
all 2563
imp 2564 83
imp 2561 2565
all 2566
imp 160 2567
all 2568
imp 86 83
= 11 1
imp 2571 83
all 2572
imp 2573 83
imp 2570 2574
all 2575
ind 160
spec 86 0 230
mp 86 230 2578
intro 2579
dne 2580
intro 2581
gen 2582
mp 2576 2577 2583
= 28 1677
imp 2585 83
all 2586
imp 2587 83
= 11 1816
imp 2589 83
all 2590
imp 2591 83
spec 137 0 230
spec 136 20 2593
= 112 8
imp 2595 83
all 2596
imp 2597 83
imp 2598 83
= 11 111
imp 2600 83
all 2601
imp 2602 83
imp 2599 2603
spec 2604 0 230
= 2075 8
imp 2606 83
all 2607
imp 2608 83
= 2075 9
imp 2610 83
all 2611
imp 2612 83
imp 2598 2613
spec 137 20 230
spec 2614 0 2615
mp 105 2616 230
subst 2609 147 8 2442 2617
mp 2068 230 2618
intro 2619
mp 2400 2605 2620
mp 2404 2594 2621
subst 2592 147 8 2442 2622
mp 2588 230 2623
intro 2624
gen 2625
mp 150 2426 2626
intro 2627
dne 2628
mp 2565 230 2629
intro 2630
= 11 1677
imp 2632 83
all 2633
imp 2634 83
spec 86 9 230
subst 2635 1 0 2534 2636
mp 2565 230 2637
intro 2638
mp 146 2631 2639
intro 2640
dne 2641
intro 2642
gen 2643
intro 2644
gen 2645
mp 2569 2584 2646
mp 161 2560 2647
intro 2648
= 147 1
imp 2650 83
= 9 147
imp 2652 83
all 2653
imp 2654 83
imp 2651 2655
imp 152 2656
all 2657
imp 1564 83
= 1 147
imp 2660 83
all 2661
imp 2662 83
imp 2659 2663
ind 152
mp 1564 230 1570
intro 2666
dne 2667
intro 2668
mp 2664 2665 2669
= 147 147
spec 2653 0 230
refl 147
law 2673
mp 2671 2672 2674
intro 2675
intro 2676
intro 2677
gen 2678
mp 2658 2670 2679
mp 153 2649 2680
intro 2681
nz 0
law 2683
+ 8 147
= 2685 1046
+ 0 9
= 2687 2
= 9 1
imp 2688 2689
+ 0 130
= 2691 16
= 130 8
imp 2692 2693
all 2694
spec 49 147 230
spec 2695 1 2696
spec 2690 8 2697
+ 20 9
= 2699 0
+ 130 8
= 2701 0
= 0 1113
refl 1046
law 2704
subst 2703 1046 8 1048 2705
subst 2702 8 1046 2706 230
+ 54 16
= 0 2701
+ 783 8
= 2710 0
+ 54 21
= 2712 188
= 28 45
spec 18 8 230
spec 2714 0 2715
refl 2485
law 2717
subst 2713 11 16 2716 2718
+ 783 0
+ 54 28
= 2720 2721
spec 2487 8 2488
spec 2722 0 2723
subst 2711 2485 2708 2719 2724
= 2701 16
spec 2714 54 2715
+ 20 54
= 0 2728
= 2728 0
s 1113
= 2731 147
refl 2362
law 2733
subst 2732 1046 8 1048 2734
addS 8 1
law 2736
subst 2730 2362 9 2735 2737
refl 2358
law 2739
subst 2729 2358 9 2738 2740
subst 1828 2358 1829 2727 2741
refl 10
law 2743
subst 2726 9 1829 2742 2744
subst 2702 2484 2708 2725 2745
subst 2709 10 2708 2746 2744
+ 8 188
+ 20 1829
= 2749 0
+ 20 188
= 2751 2721
+ 96 11
+ 8 97
= 2753 2754
all 2755
spec 37 8 230
spec 2756 54 2757
spec 2752 0 2758
subst 2750 2485 2708 2719 2759
= 2699 28
refl 2685
law 2762
subst 2761 147 188 2373 2763
subst 2700 2748 2708 2760 2764
subst 2700 2708 10 2747 2765
subst 2700 10 1046 2707 2766
mp 2686 2698 2767
mp 2650 2684 2768
mp 83 230 2769
intro 2770
gen 2771
mp 141 230 2772
intro 2773
dne 2774
intro 2775
gen 2776
mp 144 2682 2777
intro 2778
= 2064 130
imp 2780 83
all 2781
imp 2782 83
spec 2781 0 230
+ 1677 8
= 2785 147
= 0 119
refl 28
law 2788
subst 2787 28 8 230 2789
subst 2439 8 28 2790 2441
= 2785 0
+ 54 45
s 28
s 119
= 0 2795
= 2795 0
+ 45 54
+ 223 54
= 2799 0
+ 0 783
= 2748 2485
spec 37 0 230
spec 36 54 2803
spec 2802 20 2804
+ 0 2728
+ 8 2494
= 2807 11
= 97 2382
spec 18 20 230
spec 2809 54 2810
refl 2806
law 2812
subst 2808 2728 783 2811 2813
= 1636 2754
spec 26 0 230
spec 25 20 2816
spec 2815 54 2817
subst 2800 2806 2801 2814 2818
subst 2800 2801 2793 2805 2819
s 45
= 0 2799
+ 45 1
s 2823
+ 223 1
s 2825
= 2826 147
add0 45
law 2828
refl 2824
law 2830
subst 2827 2823 45 2829 2831
addS 45 1
law 2833
subst 2800 2824 2821 2832 2834
refl 2798
law 2836
subst 2822 2798 2821 2835 2837
= 2795 147
spec 2809 0 2810
refl 2794
law 2841
subst 2839 28 45 2840 2842
subst 2797 2821 2798 2838 2843
subst 2797 2798 2793 2820 2844
subst 2796 2794 2793 2845 2842
+ 559 8
= 2847 0
+ 54 119
= 2849 188
refl 2721
law 2851
subst 2850 28 45 2840 2852
= 2478 2451
spec 2487 20 2488
spec 2854 0 2855
subst 2848 2721 2793 2853 2856
= 2785 16
= 1677 0
= 0 2494
= 2494 0
= 2500 147
refl 2731
law 2863
subst 2862 1113 20 1115 2864
addS 20 1
law 2866
subst 2861 2731 130 2865 2867
refl 2728
law 2869
subst 2860 2728 130 2868 2870
subst 2859 2728 783 2811 2871
refl 131
law 2873
subst 2858 130 783 2872 2874
subst 2792 2720 2793 2857 2875
subst 2792 2793 2794 2846 2876
subst 2786 28 8 2791 2877
mp 132 2784 2878
intro 2879
mp 2783 230 2880
intro 2881
gen 2882
mp 91 230 2883
intro 2884
dne 2885
intro 2886
gen 2887
gen 2888
mp 138 2779 2889
intro 2890
+ 199 96
+ 2892 0
= 2893 117
imp 2894 83
all 2895
imp 2896 83
+ 198 111
+ 2898 0
= 2899 2892
imp 2900 83
all 2901
imp 2902 83
+ 2892 11
= 2904 117
spec 2901 11 230
+ 2898 21
= 2907 2382
+ 199 8
= 0 199
+ 198 20
= 0 2911
refl 2909
law 2913
subst 2912 2909 111 230 2914
refl 111
law 2916
subst 2910 111 2909 2915 2917
+ 2911 0
= 2907 2919
= 0 2452
refl 97
law 2922
subst 2921 97 20 230 2923
subst 2430 20 97 2924 2436
= 2907 0
+ 8 275
+ 0 2927
+ 2909 97
+ 2911 2452
= 0 2930
= 2930 0
+ 8 199
+ 2933 2382
+ 20 198
+ 8 111
+ 2935 2936
= 2937 0
+ 0 275
+ 8 2939
spec 2756 0 2757
spec 35 275 2941
+ 199 2382
+ 8 2943
+ 198 2936
+ 20 2945
= 2946 28
= 2945 0
+ 0 2892
+ 8 2898
= 2950 11
+ 0 198
= 2279 2952
spec 18 199 230
spec 2953 96 2954
refl 2949
law 2956
subst 2951 2892 275 2955 2957
+ 377 11
+ 8 2229
= 2959 2960
all 2961
spec 37 199 230
spec 2962 0 2963
spec 2281 96 2964
subst 2948 2949 2939 2958 2965
refl 2944
law 2967
subst 2947 2943 2939 2966 2968
+ 2935 0
+ 20 2279
= 2970 2971
+ 119 0
= 2973 2753
all 2974
spec 26 8 230
spec 2975 199 2976
spec 2972 2382 2977
subst 2938 2944 2940 2969 2978
subst 2938 2940 2928 2942 2979
+ 2933 97
+ 2935 2452
= 2982 2970
refl 2981
law 2984
subst 2983 97 2382 2457 2985
+ 0 2452
= 2930 2987
spec 2953 8 2954
refl 2929
law 2990
subst 2988 2909 2933 2989 2991
subst 2932 2981 2934 2986 2992
subst 2932 2934 2928 2980 2993
subst 2931 2929 2928 2994 2991
+ 275 16
+ 111 198
+ 2997 290
= 2998 0
+ 0 2933
+ 96 3000
+ 8 2935
+ 111 3002
= 3003 0
+ 96 2933
+ 0 3005
+ 111 2935
+ 8 3007
= 3008 11
+ 111 28
+ 20 112
= 3010 3011
spec 2467 8 2468
spec 3012 199 3013
refl 3006
law 3015
subst 3009 3005 2927 3014 3016
+ 111 11
+ 8 112
= 3018 3019
spec 2467 0 2468
spec 3020 2933 3021
subst 3004 3006 2928 3017 3022
+ 199 16
+ 96 3024
+ 198 290
+ 111 3026
= 3027 112
= 3026 0
+ 0 2909
+ 8 2911
= 3031 11
refl 3030
law 3033
subst 3032 2909 2933 2989 3034
spec 2281 8 2964
subst 3029 3030 3000 3035 3036
refl 3025
law 3038
subst 3028 3024 3000 3037 3039
+ 2997 0
+ 111 2279
= 3041 3042
+ 2909 0
= 3044 2464
all 3045
spec 26 96 230
spec 3046 199 3047
spec 3043 16 3048
subst 2999 3025 3001 3040 3049
subst 2999 3001 2928 3023 3050
+ 275 11
+ 2997 21
= 3053 3041
refl 3052
law 3055
subst 3054 11 16 2716 3056
+ 0 21
= 2907 3058
refl 2904
law 3060
subst 3059 2892 275 2955 3061
subst 2926 3052 2996 3057 3062
subst 2926 2996 2928 3051 3063
subst 2926 2928 2929 2995 3064
subst 2920 97 20 2925 3065
subst 2908 2909 111 2918 3066
mp 2905 2906 3067
intro 3068
mp 2903 230 3069
intro 3070
gen 3071
mp 100 230 3072
intro 3073
dne 3074
mp 2897 230 3075
intro 3076
gen 3077
mp 115 230 3078
intro 3079
dne 3080
intro 3081
intro 3082
gen 3083
gen 3084
gen 3085
gen 3086
mp 129 2891 3087
intro 3088
= 112 20
imp 3090 83
all 3091
imp 3092 83
= 2177 96
imp 3094 83
all 3095
imp 3096 83
= 3018 20
spec 3095 11 230
+ 199 21
= 3100 0
= 3100 16
= 0 111
+ 199 20
= 0 3104
refl 2452
law 3106
subst 3105 2452 96 230 3107
refl 96
law 3109
subst 3103 96 2452 3108 3110
+ 0 2936
+ 2452 0
+ 3104 8
= 0 3114
= 3114 0
+ 2936 0
+ 20 199
+ 3118 8
= 3119 0
+ 8 2305
spec 35 111 2941
+ 20 2909
= 3123 28
spec 2179 0 2180
refl 3019
law 3126
subst 3124 112 2305 3125 3127
+ 3118 0
+ 20 2177
= 3129 3130
spec 2975 111 2976
spec 3131 0 3132
subst 3120 3019 3121 3128 3133
subst 3120 3121 3112 3122 3134
= 3114 16
spec 2179 8 2180
refl 3113
law 3138
subst 3136 2452 2936 3137 3139
subst 3116 3117 3112 3135 3140
subst 3115 3113 3112 3141 3139
+ 111 16
+ 199 290
= 3144 0
+ 8 3104
= 3146 11
refl 2987
law 3148
subst 3147 2452 2936 3137 3149
spec 2282 0 2283
spec 2466 8 3151
subst 3145 2987 3112 3150 3152
= 3100 2177
refl 3018
law 3155
subst 3154 11 16 2716 3156
subst 3101 3143 3112 3153 3157
subst 3101 3112 3113 3142 3158
subst 3102 2452 96 3111 3159
subst 3101 97 20 2925 3160
mp 3098 3099 3161
intro 3162
mp 3097 230 3163
intro 3164
gen 3165
mp 100 230 3166
intro 3167
dne 3168
mp 3093 230 3169
intro 3170
gen 3171
mp 100 230 3172
intro 3173
dne 3174
intro 3175
intro 3176
gen 3177
gen 3178
gen 3179
mp 110 3089 3180
intro 3181
= 1046 0
spec 90 1 230
= 1113 0
subst 3185 8 0 230 1048
mp 3183 3184 3186
intro 3187
intro 3188
gen 3189
gen 3190
mp 95 3182 3191
intro 3192
spec 84 0 230
mp 6 3194 2340
intro 3195
gen 3196
mp 87 3193 3197
intro 3198
* 180 8
= 3200 0
* 0 21
* 8 180
= 3203 0
* 0 20
+ 3205 64
* 8 96
* 8 20
+ 3207 3208
= 3209 0
+ 70 64
+ 2138 3208
= 3212 2140
spec 66 0 230
spec 65 8 3214
refl 3211
law 3216
subst 3213 64 59 3215 3217
+ 0 3208
= 3209 3219
spec 65 20 3214
refl 3206
law 3222
subst 3220 3205 70 3221 3223
subst 3210 3211 77 3218 3224
* 8 97
+ 3207 59
= 3226 3227
spec 74 0 230
spec 73 20 3229
spec 3228 8 3230
subst 3204 3206 77 3225 3231
* 180 0
* 0 180
= 3233 3234
spec 66 21 230
spec 3235 0 3236
subst 3201 3202 77 3232 3237
gen 3238
gen 3239
gen 3240
mp 81 3199 3241
intro 3242
* 20 2685
* 20 147
+ 69 3245
= 3244 3246
imp 72 3247
all 3248
* 8 2
* 8 1
+ 59 3251
= 3250 3252
ind 72
* 20 1046
= 3255 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3259 3260
* 20 1
= 0 3262
mul0 8
law 3264
refl 3251
law 3266
subst 3263 3251 1 3265 3267
refl 3258
law 3269
subst 3261 1 3251 3268 3270
= 0 3259
add0 59
law 3273
subst 3272 3258 59 3274 3270
subst 3257 3258 3252 3271 3275
= 3255 70
refl 3250
law 3278
subst 3277 2 0 1162 3279
subst 3256 59 3252 3276 3280
mp 3253 3254 3281
* 96 2699
= 3283 0
* 20 12
s 21
* 96 3286
= 3287 0
+ 68 20
* 96 21
+ 3290 96
= 3291 0
+ 71 20
* 96 20
+ 3294 2138
+ 3295 96
= 3296 0
+ 70 20
+ 69 3298
+ 2138 96
+ 3294 3300
+ 3294 0
= 3301 3302
* 96 9
= 0 3304
mulS 20 0
law 3306
refl 3245
law 3308
subst 3305 3245 3298 3307 3309
refl 3299
law 3311
subst 3303 3298 3245 3310 3312
+ 3295 0
+ 3294 2140
= 3314 3315
* 111 96
+ 3317 8
+ 3318 0
+ 3317 11
= 3319 3320
all 3321
spec 26 69 230
spec 3322 70 3323
spec 3316 20 3324
subst 3297 3299 3246 3313 3325
= 3291 2382
refl 3289
law 3328
subst 3327 68 71 230 3329
subst 3292 3293 3246 3326 3330
mulS 20 11
law 3332
subst 3288 3289 3246 3331 3333
* 96 0
= 3283 3335
addS 8 0
law 3337
refl 3244
law 3339
subst 3336 2685 12 3338 3340
subst 3284 3285 3246 3334 3341
intro 3342
gen 3343
mp 3249 3282 3344
gen 3345
gen 3346
mp 75 3243 3347
intro 3348
* 8 147
* 147 8
= 3350 3351
imp 65 3352
all 3353
* 0 1
= 3355 51
ind 65
= 3251 0
= 0 312
refl 51
law 3360
subst 3359 51 1 1092 3361
mul0 0
law 3363
subst 3358 1 51 3362 3364
mp 3356 3357 3365
* 20 9
= 3367 0
+ 59 8
+ 69 20
= 3370 0
+ 64 8
* 9 20
= 0 3373
spec 62 0 230
spec 61 8 3375
refl 3351
law 3377
subst 3374 3351 3372 3376 3378
= 3370 45
refl 3369
law 3381
subst 3380 59 64 230 3382
subst 3371 3372 3351 3379 3383
mulS 8 0
law 3385
subst 3368 3369 3351 3384 3386
intro 3387
gen 3388
mp 3354 3366 3389
gen 3390
mp 67 3349 3391
intro 3392
* 9 147
+ 3350 147
= 3394 3395
imp 61 3396
all 3397
* 147 1
+ 3355 1
= 3399 3400
ind 61
* 9 1
= 3403 0
+ 3251 1
= 0 3405
add0 3355
law 3407
refl 3400
law 3409
subst 3406 3400 3355 3408 3410
= 0 3251
refl 3355
law 3413
subst 3412 3355 1 3364 3414
subst 1237 3355 3400 3411 3415
mul0 147
law 3417
subst 3404 1 3400 3416 3418
mp 3401 3402 3419
* 130 9
= 3421 0
+ 58 9
* 130 8
+ 3424 130
= 3425 0
+ 60 9
+ 69 8
+ 3428 130
= 3429 0
+ 60 8
s 3431
+ 3428 20
s 3433
= 3434 0
+ 3369 0
s 3436
+ 3370 8
s 3438
= 3439 0
+ 3369 147
+ 3370 9
= 3442 2687
= 0 3367
refl 3350
law 3445
subst 3444 3350 3369 3386 3446
refl 3441
law 3448
subst 3443 3369 3350 3447 3449
= 0 3442
addS 3369 0
law 3452
subst 3451 3441 3437 3453 3449
subst 3440 3441 3395 3450 3454
= 3434 147
+ 3428 0
+ 3260 8
= 3457 3458
+ 3294 8
+ 3460 0
+ 3302 8
= 3461 3462
all 3463
spec 32 59 230
spec 3464 0 3465
spec 3459 8 3466
refl 3432
law 3468
subst 3456 3431 3436 3467 3469
subst 3435 3437 3395 3455 3470
addS 60 8
law 3472
subst 3430 3432 3395 3471 3473
= 3425 2691
refl 3423
law 3476
subst 3475 58 60 230 3477
subst 3426 3427 3395 3474 3478
mulS 9 0
law 3480
subst 3422 3423 3395 3479 3481
intro 3482
gen 3483
mp 3398 3420 3484
gen 3485
mp 63 3393 3486
intro 3487
* 54 147
= 3489 147
imp 56 3490
all 3491
* 54 1
= 3493 1
ind 56
mul0 54
law 3496
mp 3494 3495 3497
* 54 9
= 3499 0
+ 55 54
+ 302 54
= 3502 0
+ 55 1
s 3504
+ 302 1
s 3506
= 3507 0
s 55
s 302
= 3510 147
refl 3509
law 3512
subst 3511 55 0 230 3513
= 3507 147
add0 55
law 3516
refl 3505
law 3518
subst 3515 3504 55 3517 3519
subst 3508 3509 147 3514 3520
addS 55 1
law 3522
subst 3503 3505 147 3521 3523
mulS 54 0
law 3525
subst 3500 3501 147 3524 3526
intro 3527
gen 3528
mp 3492 3498 3529
mp 57 3488 3530
intro 3531
* 1 147
= 3533 1
imp 52 3534
all 3535
* 1 1
= 3537 1
ind 52
mul0 1
law 3540
mp 3538 3539 3541
* 1 9
= 3543 0
+ 312 1
= 3545 0
add0 51
law 3547
subst 3546 51 1 230 3548
mulS 1 0
law 3550
subst 3544 542 1 3549 3551
intro 3552
gen 3553
mp 3536 3542 3554
mp 53 3532 3555
intro 3556
= 97 28
= 96 20
imp 3558 3559
= 112 11
imp 3561 1028
all 3562
spec 43 20 230
spec 3563 8 3564
spec 3560 0 3565
= 119 0
spec 17 8 2356
subst 1452 16 11 3568 230
subst 3567 45 11 3569 2840
mp 39 3566 3570
intro 3571
gen 3572
gen 3573
gen 3574
mp 50 3557 3575
intro 3576
+ 20 147
= 3578 2685
imp 3579 40
imp 41 3580
all 3581
= 1046 2
imp 3583 88
ind 41
subst 3185 2 0 1162 230
subst 179 1046 0 3586 2706
intro 3587
mp 3584 3585 3588
= 2794 12
inj 28 11
law 3591
+ 96 9
= 3593 0
subst 3594 2685 12 3338 230
= 0 3593
addS 20 0
law 3597
refl 3578
law 3599
subst 3596 3578 2794 3598 3600
subst 2797 3578 12 3595 3601
mp 3590 3592 3602
mp 39 230 3603
intro 3604
intro 3605
gen 3606
mp 3582 3589 3607
gen 3608
gen 3609
mp 44 3577 3610
intro 3611
+ 96 21
= 3613 0
+ 180 8
= 3615 0
+ 290 0
+ 220 0
+ 20 97
= 3618 3619
spec 2975 20 2976
spec 3620 0 3621
= 3615 16
spec 2809 8 2810
refl 22
law 3625
subst 3623 21 290 3624 3626
subst 3616 3617 34 3622 3627
= 0 3615
+ 180 0
+ 96 28
= 3630 3631
= 3113 3018
all 3633
spec 26 20 230
spec 3634 8 3635
spec 3632 0 3636
subst 3629 22 23 3637 3626
subst 3614 22 34 3628 3638
gen 3639
gen 3640
gen 3641
mp 38 3612 3642
intro 3643
+ 20 16
+ 119 20
= 0 3646
spec 3634 0 3635
spec 2974 8 3648
refl 29
law 3650
subst 3647 29 3645 3649 3651
= 3613 97
refl 23
law 3654
subst 3653 11 16 2716 3655
subst 3614 3645 29 3652 3656
subst 3616 23 29 3657 3637
gen 3658
gen 3659
gen 3660
mp 33 3644 3661
intro 3662
+ 21 147
+ 20 2685
= 3664 3665
imp 24 3666
all 3667
+ 11 1
+ 8 2
= 3669 3670
ind 24
+ 21 1
= 3673 0
= 21 28
= 0 1046
refl 2
law 3677
subst 3676 2 0 1162 3678
refl 11
law 3680
subst 3675 0 2 3679 3681
add0 11
law 3683
subst 3674 11 3670 3682 3684
mp 3671 3672 3685
+ 180 9
= 3687 0
s 22
s 3615
= 3690 0
s 23
s 3613
= 3693 0
+ 20 12
+ 96 3286
= 3696 97
= 0 2699
subst 3698 2685 12 3338 2763
refl 3695
law 3700
subst 3697 12 2685 3699 3701
= 0 3696
addS 20 11
law 3704
subst 3703 3695 3692 3705 3701
subst 3694 3695 3665 3702 3706
= 3690 147
refl 3689
law 3709
subst 3708 22 23 230 3710
subst 3691 3692 3665 3707 3711
addS 21 0
law 3713
subst 3688 3689 3665 3712 3714
intro 3715
gen 3716
mp 3668 3686 3717
gen 3718
gen 3719
mp 27 3663 3720
intro 3721
+ 147 8
= 2685 3723
imp 17 3724
all 3725
= 2 5
ind 17
= 0 1040
refl 5
law 3730
subst 3729 5 0 2340 3731
subst 3183 0 5 3732 1162
mp 3727 3728 3733
= 3286 0
s 16
+ 9 20
= 0 3737
spec 14 0 230
spec 13 8 3739
refl 3723
law 3741
subst 3738 3723 3736 3740 3742
= 3286 147
refl 12
law 3745
subst 3744 11 16 230 3746
subst 3735 3736 3723 3743 3747
subst 2700 12 3723 3748 3338
intro 3749
gen 3750
mp 3726 3734 3751
gen 3752
mp 19 3722 3753
intro 3754
+ 9 147
s 2685
= 3756 3757
imp 13 3758
all 3759
+ 147 1
= 3761 2361
ind 13
+ 9 1
= 3764 0
subst 2652 0 2 3679 2674
add0 147
law 3767
subst 3765 147 2361 3766 3768
mp 3762 3763 3769
+ 130 9
= 3771 0
s 10
s 2701
= 3774 0
s 12
s 3286
= 3777 147
refl 3776
law 3779
subst 3778 12 2685 3699 3780
= 3774 147
refl 3773
law 3783
subst 3782 10 12 230 3784
subst 3775 3776 3757 3781 3785
addS 9 0
law 3787
subst 3772 3773 3757 3786 3788
intro 3789
gen 3790
mp 3760 3770 3791
gen 3792
mp 15 3755 3793
intro 3794
+ 1 147
= 3796 147
imp 6 3797
all 3798
ind 6
mp 540 3800 1054
+ 1 9
= 3802 0
s 5
s 1040
= 3805 147
refl 3804
law 3807
subst 3806 5 0 230 3808
addS 1 0
law 3810
subst 3803 3804 147 3809 3811
intro 3812
gen 3813
mp 3799 3801 3814
mp 7 3795 3815
intro 3816
gen 1162
mp 4 3817 3818"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (n2 + n1)) + n4) = (n3 + n1)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n2 + n1)) + n4) = (n3 + n1)) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → (((∃ n4 : Nat, (((Nat.succ (n2 + n1)) + n4) = (n3 + n1))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))) ∧ ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n2 + n1)) + n4) = (n3 + n1))))))))))) :=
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
