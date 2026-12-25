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
  peanis_table% "v n6
s 0
v n4
+ 1 2
v n7
s 4
= 3 5
v n5
s 7
v n3
+ 8 9
= 10 4
v n0
+ 1 12
= 13 7
bot
imp 14 15
all 16
imp 17 15
v n2
= 19 7
imp 18 20
+ 7 12
= 22 0
imp 23 15
all 24
imp 25 15
= 19 8
imp 26 27
imp 28 15
imp 21 29
imp 30 15
s 2
+ 32 12
= 33 4
imp 34 15
all 35
imp 36 15
v n1
= 38 9
imp 37 39
+ 4 12
= 41 2
imp 42 15
all 43
imp 44 15
s 9
= 38 46
imp 45 47
imp 48 15
imp 40 49
imp 50 15
s 38
+ 52 12
= 53 5
= 19 12
imp 54 55
imp 51 56
imp 31 57
imp 11 58
imp 6 59
all 60
all 61
all 62
all 63
all 64
all 65
all 66
all 67"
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
s 206
+ 228 0
= 229 207
imp 230 83
all 231
imp 232 83
= 20 207
imp 233 234
+ 207 0
= 236 206
imp 237 83
all 238
imp 239 83
s 207
= 20 241
imp 240 242
s 111
+ 244 0
v n7
= 245 246
imp 247 83
all 248
imp 249 83
= 8 96
imp 250 251
+ 246 0
= 253 111
imp 254 83
all 255
imp 256 83
s 96
= 8 258
imp 257 259
imp 233 83
hyp
s 246
= 10 263
+ 241 96
= 265 246
+ 228 111
v n8
= 267 268
s 268
= 131 270
= 96 228
= 20 111
= 96 0
imp 273 274
imp 272 275
imp 271 276
imp 269 277
+ 263 207
v n9
= 279 280
s 280
= 10 282
= 111 263
= 8 207
= 111 0
imp 285 286
imp 284 287
imp 283 288
imp 281 289
all 290
+ 270 206
v n10
= 292 293
s 293
= 10 295
= 20 270
= 8 206
imp 298 187
imp 297 299
imp 296 300
imp 294 301
all 302
all 303
+ 282 96
v n11
= 305 306
s 306
= 10 308
= 20 282
imp 251 187
imp 310 311
imp 309 312
imp 307 313
all 314
all 315
all 316
+ 244 96
v n12
= 318 319
s 319
= 10 321
= 20 244
imp 323 311
imp 322 324
imp 320 325
all 326
all 327
all 328
all 329
= 318 207
= 10 241
imp 332 324
imp 331 333
all 334
all 335
all 336
all 337
all 338
= 11 96
imp 340 83
all 341
imp 342 83
= 112 8
imp 344 83
all 345
imp 346 83
= 11 111
imp 348 83
all 349
imp 350 83
imp 351 274
imp 347 352
spec 173 20 262
spec 353 0 354
= 10 96
imp 356 83
all 357
imp 358 83
imp 359 83
spec 184 0 262
spec 183 20 361
+ 130 8
+ 206 363
+ 364 241
+ 365 111
+ 366 96
s 367
+ 368 0
= 369 367
imp 370 83
all 371
imp 372 83
+ 207 10
+ 374 244
+ 375 96
+ 376 20
spec 143 377 262
+ 241 111
+ 379 228
+ 380 96
+ 381 20
+ 382 9
+ 383 0
= 384 367
imp 385 83
all 386
imp 387 83
= 369 383
imp 389 83
all 390
imp 391 83
+ 258 20
+ 246 393
+ 394 228
+ 395 207
+ 396 111
s 397
+ 398 0
+ 228 207
+ 400 263
+ 401 111
+ 402 96
+ 403 130
= 399 404
imp 405 83
all 406
imp 407 83
+ 404 0
= 409 8
imp 410 83
all 411
imp 412 83
= 399 8
imp 414 83
all 415
imp 416 83
imp 413 417
imp 408 418
+ 268 318
+ 420 263
+ 421 206
+ 422 207
s 423
+ 424 0
= 425 20
imp 426 83
all 427
imp 428 83
= 425 8
imp 430 83
all 431
imp 432 83
imp 92 433
imp 429 434
all 435
+ 318 241
+ 437 20
+ 438 8
+ 439 147
s 377
spec 109 441 262
spec 436 440 442
spec 419 377 443
+ 441 1
= 445 440
spec 390 1 262
+ 368 1
= 448 0
* 54 8
* 54 20
* 54 96
* 54 111
* 54 207
s 54
s 455
+ 454 456
+ 453 457
+ 452 458
+ 451 459
+ 450 460
+ 55 461
= 0 383
= 383 0
+ 454 455
+ 453 465
+ 452 466
+ 451 467
+ 450 468
+ 51 469
* 1 8
* 1 96
* 1 111
* 1 207
+ 474 54
+ 473 475
+ 472 476
+ 199 477
+ 471 478
+ 55 479
+ 470 480
+ 469 479
= 482 461
+ 1 54
= 484 54
* 54 206
+ 486 455
+ 454 487
+ 453 488
+ 452 489
+ 451 490
* 1 206
+ 492 54
+ 474 493
+ 473 494
+ 472 495
+ 199 496
+ 491 497
+ 486 456
+ 454 499
+ 453 500
+ 452 501
+ 451 502
= 498 503
+ 51 491
+ 55 497
+ 505 506
+ 55 503
= 507 508
imp 504 509
imp 485 510
* 54 246
+ 512 455
+ 486 513
+ 454 514
+ 453 515
+ 452 516
* 1 246
+ 518 54
+ 492 519
+ 474 520
+ 473 521
+ 472 522
+ 517 523
= 524 8
+ 51 517
+ 55 523
+ 526 527
+ 55 8
= 528 529
imp 525 530
imp 485 531
all 532
= 484 20
* 54 268
+ 535 455
+ 512 536
+ 486 537
+ 454 538
+ 453 539
* 1 268
+ 541 54
+ 518 542
+ 492 543
+ 474 544
+ 473 545
+ 540 546
= 547 8
+ 51 540
+ 55 546
+ 549 550
= 551 217
imp 548 552
imp 534 553
all 554
all 555
* 54 280
+ 557 455
+ 535 558
+ 512 559
+ 486 560
+ 454 561
+ 562 96
= 563 8
+ 51 562
+ 55 96
+ 565 566
= 567 217
imp 564 568
imp 534 569
all 570
all 571
all 572
+ 51 111
+ 574 566
= 575 217
imp 211 576
imp 534 577
all 578
all 579
all 580
all 581
+ 1 207
= 583 20
+ 574 215
= 585 217
imp 211 586
imp 584 587
all 588
all 589
all 590
all 591
all 592
spec 226 1 262
spec 593 54 594
spec 582 469 595
spec 573 479 596
spec 556 54 597
spec 533 461 598
spec 511 0 599
spec 6 54 262
mp 485 600 601
+ 468 478
= 603 460
+ 54 1
= 605 54
+ 490 496
= 607 502
+ 55 490
+ 51 496
+ 609 610
+ 55 502
= 611 612
imp 608 613
imp 606 614
+ 516 522
= 616 8
+ 55 516
+ 51 522
+ 618 619
= 620 529
imp 617 621
imp 606 622
all 623
= 605 20
+ 539 545
= 626 8
+ 55 539
+ 51 545
+ 628 629
= 630 217
imp 627 631
imp 625 632
all 633
all 634
+ 561 96
= 636 8
+ 55 561
+ 51 96
+ 638 639
= 640 217
imp 637 641
imp 625 642
all 643
all 644
all 645
+ 55 111
+ 647 639
= 648 217
imp 211 649
imp 625 650
all 651
all 652
all 653
all 654
+ 54 207
= 656 20
+ 647 215
= 658 217
imp 211 659
imp 657 660
all 661
all 662
all 663
all 664
all 665
spec 226 54 262
spec 666 1 667
spec 655 468 668
spec 646 478 669
spec 635 54 670
spec 624 460 671
spec 615 8 672
spec 3 54 262
mp 606 673 674
+ 467 477
= 676 459
+ 489 495
= 678 501
+ 55 489
+ 51 495
+ 680 681
+ 55 501
= 682 683
imp 679 684
imp 606 685
+ 515 521
= 687 8
+ 55 515
+ 51 521
+ 689 690
= 691 529
imp 688 692
imp 606 693
all 694
+ 538 544
= 696 8
+ 55 538
+ 51 544
+ 698 699
= 700 217
imp 697 701
imp 625 702
all 703
all 704
+ 560 96
= 706 8
+ 55 560
+ 708 639
= 709 217
imp 707 710
imp 625 711
all 712
all 713
all 714
spec 655 467 668
spec 715 477 716
spec 705 54 717
spec 695 459 718
spec 686 20 719
mp 606 720 674
+ 466 476
= 722 458
+ 488 494
= 724 500
+ 55 488
+ 51 494
+ 726 727
+ 55 500
= 728 729
imp 725 730
imp 606 731
+ 514 520
= 733 8
+ 55 514
+ 51 520
+ 735 736
= 737 529
imp 734 738
imp 606 739
all 740
+ 537 543
= 742 8
+ 55 537
+ 51 543
+ 744 745
= 746 217
imp 743 747
imp 625 748
all 749
all 750
+ 559 96
= 752 8
+ 55 559
+ 754 639
= 755 217
imp 753 756
imp 625 757
all 758
all 759
all 760
spec 655 466 668
spec 761 476 762
spec 751 54 763
spec 741 458 764
spec 732 96 765
mp 606 766 674
+ 465 475
= 768 457
+ 487 493
= 770 499
+ 55 487
+ 51 493
+ 772 773
+ 55 499
= 774 775
imp 771 776
imp 606 777
+ 513 519
= 779 8
+ 55 513
+ 51 519
+ 781 782
= 783 529
imp 780 784
imp 606 785
all 786
+ 536 542
= 788 8
+ 55 536
+ 51 542
+ 790 791
= 792 217
imp 789 793
imp 625 794
all 795
all 796
+ 558 96
= 798 8
+ 55 558
+ 800 639
= 801 217
imp 799 802
imp 625 803
all 804
all 805
all 806
spec 655 465 668
spec 807 475 808
spec 797 54 809
spec 787 457 810
spec 778 111 811
mp 606 812 674
+ 455 54
= 814 456
+ 55 455
+ 51 54
+ 816 817
+ 55 456
= 818 819
imp 815 820
imp 606 821
= 814 8
= 818 529
imp 823 824
imp 606 825
all 826
= 818 217
imp 823 828
imp 625 829
all 830
all 831
+ 455 96
= 833 8
+ 816 639
= 835 217
imp 834 836
imp 625 837
all 838
all 839
all 840
spec 655 455 668
spec 841 54 842
spec 832 54 843
spec 827 456 844
spec 822 207 845
mp 606 846 674
= 814 0
+ 455 1
s 849
= 850 147
spec 3 455 262
refl 850
law 853
subst 851 849 455 852 854
addS 455 1
law 856
subst 848 850 456 855 857
mp 815 847 858
mp 769 813 859
mp 723 767 860
mp 677 721 861
mp 604 675 862
mp 483 602 863
= 147 480
= 439 470
+ 471 491
= 382 867
= 9 0
+ 867 0
= 383 870
imp 869 871
imp 868 872
= 403 8
= 130 0
= 404 11
imp 875 876
imp 874 877
all 878
+ 263 206
+ 880 270
+ 881 207
+ 882 111
= 883 8
+ 883 20
= 885 11
imp 187 886
imp 884 887
all 888
all 889
spec 194 439 262
spec 890 147 891
spec 879 470 892
spec 873 480 893
= 382 0
+ 471 468
+ 51 896
+ 474 1
+ 473 898
+ 472 899
+ 199 900
+ 450 901
+ 51 902
+ 897 903
+ 896 902
= 905 469
+ 1 1
= 907 1
+ 199 490
+ 492 1
+ 474 910
+ 473 911
+ 472 912
+ 451 913
+ 909 914
= 915 491
+ 51 909
+ 51 914
+ 917 918
= 919 505
imp 916 920
imp 908 921
+ 472 516
+ 518 1
+ 492 924
+ 474 925
+ 473 926
+ 452 927
+ 923 928
= 929 8
+ 51 923
+ 51 928
+ 931 932
+ 51 8
= 933 934
imp 930 935
imp 908 936
all 937
= 907 20
+ 473 539
+ 541 1
+ 518 941
+ 492 942
+ 474 943
+ 453 944
+ 940 945
= 946 8
+ 51 940
+ 51 945
+ 948 949
= 950 217
imp 947 951
imp 939 952
all 953
all 954
+ 474 561
+ 956 96
= 957 8
+ 51 956
+ 959 639
= 960 217
imp 958 961
imp 939 962
all 963
all 964
all 965
+ 574 639
= 967 217
imp 211 968
imp 939 969
all 970
all 971
all 972
all 973
spec 593 1 594
spec 974 896 975
spec 966 902 976
spec 955 1 977
spec 938 469 978
spec 922 0 979
spec 3 1 262
mp 908 980 981
+ 468 901
= 983 468
+ 490 913
= 985 490
+ 51 490
+ 55 913
+ 987 988
= 989 609
imp 986 990
imp 485 991
+ 516 927
= 993 8
+ 51 516
+ 55 927
+ 995 996
= 997 529
imp 994 998
imp 485 999
all 1000
+ 539 944
= 1002 8
+ 51 539
+ 55 944
+ 1004 1005
= 1006 217
imp 1003 1007
imp 534 1008
all 1009
all 1010
+ 51 561
+ 1012 566
= 1013 217
imp 637 1014
imp 534 1015
all 1016
all 1017
all 1018
spec 582 468 595
spec 1019 901 1020
spec 1011 54 1021
spec 1001 468 1022
spec 992 8 1023
mp 485 1024 601
+ 467 900
= 1026 467
+ 489 912
= 1028 489
+ 51 912
+ 680 1030
= 1031 680
imp 1029 1032
imp 606 1033
+ 515 926
= 1035 8
+ 51 926
+ 689 1037
= 1038 529
imp 1036 1039
imp 606 1040
all 1041
+ 538 943
= 1043 8
+ 51 943
+ 698 1045
= 1046 217
imp 1044 1047
imp 625 1048
all 1049
all 1050
spec 715 900 716
spec 1051 54 1052
spec 1042 467 1053
spec 1034 20 1054
mp 606 1055 674
+ 466 899
= 1057 466
+ 488 911
= 1059 488
+ 51 911
+ 726 1061
= 1062 726
imp 1060 1063
imp 606 1064
+ 514 925
= 1066 8
+ 51 925
+ 735 1068
= 1069 529
imp 1067 1070
imp 606 1071
all 1072
+ 537 942
= 1074 8
+ 51 942
+ 744 1076
= 1077 217
imp 1075 1078
imp 625 1079
all 1080
all 1081
spec 761 899 762
spec 1082 54 1083
spec 1073 466 1084
spec 1065 96 1085
mp 606 1086 674
+ 465 898
= 1088 465
+ 487 910
= 1090 487
+ 51 910
+ 772 1092
= 1093 772
imp 1091 1094
imp 606 1095
+ 513 924
= 1097 8
+ 51 924
+ 781 1099
= 1100 529
imp 1098 1101
imp 606 1102
all 1103
+ 536 941
= 1105 8
+ 51 941
+ 790 1107
= 1108 217
imp 1106 1109
imp 625 1110
all 1111
all 1112
spec 807 898 808
spec 1113 54 1114
spec 1104 465 1115
spec 1096 111 1116
mp 606 1117 674
= 849 455
+ 51 1
+ 816 1120
= 1121 816
imp 1119 1122
imp 606 1123
= 849 8
= 1121 529
imp 1125 1126
imp 606 1127
all 1128
= 1121 217
imp 1125 1130
imp 625 1131
all 1132
all 1133
spec 841 1 842
spec 1134 54 1135
spec 1129 455 1136
spec 1124 207 1137
mp 606 1138 674
mp 1119 1139 852
mp 1089 1118 1140
mp 1058 1087 1141
mp 1027 1056 1142
mp 984 1025 1143
mp 906 982 1144
= 8 903
= 438 897
+ 471 909
= 381 1148
+ 1148 0
= 382 1150
imp 187 1151
imp 1149 1152
= 402 8
= 403 11
imp 274 1155
imp 1154 1156
all 1157
= 882 8
+ 882 20
= 1160 11
imp 187 1161
imp 1159 1162
all 1163
all 1164
spec 194 438 262
spec 1165 8 1166
spec 1158 897 1167
spec 1153 903 1168
= 381 0
+ 199 467
+ 471 1171
+ 51 1172
+ 451 900
+ 471 1174
+ 51 1175
+ 1173 1176
+ 1172 1175
= 1178 896
+ 472 489
+ 199 1180
+ 452 912
+ 199 1182
+ 1181 1183
= 1184 909
+ 51 1181
+ 51 1183
+ 1186 1187
= 1188 917
imp 1185 1189
imp 908 1190
+ 473 515
+ 472 1192
+ 453 926
+ 472 1194
+ 1193 1195
= 1196 8
+ 51 1193
+ 51 1195
+ 1198 1199
= 1200 934
imp 1197 1201
imp 908 1202
all 1203
+ 474 538
+ 473 1205
+ 454 943
+ 473 1207
+ 1206 1208
= 1209 8
+ 51 1206
+ 51 1208
+ 1211 1212
= 1213 217
imp 1210 1214
imp 939 1215
all 1216
all 1217
+ 492 560
+ 474 1219
+ 1220 96
= 1221 8
+ 51 1220
+ 1223 639
= 1224 217
imp 1222 1225
imp 939 1226
all 1227
all 1228
all 1229
spec 974 1172 975
spec 1230 1175 1231
spec 1218 1 1232
spec 1204 896 1233
spec 1191 0 1234
mp 908 1235 981
+ 1171 1174
= 1237 468
+ 1180 1182
= 1239 490
+ 51 1180
+ 51 1182
+ 1241 1242
= 1243 987
imp 1240 1244
imp 908 1245
+ 1192 1194
= 1247 8
+ 51 1192
+ 51 1194
+ 1249 1250
= 1251 934
imp 1248 1252
imp 908 1253
all 1254
+ 1205 1207
= 1256 8
+ 51 1205
+ 51 1207
+ 1258 1259
= 1260 217
imp 1257 1261
imp 939 1262
all 1263
all 1264
+ 1219 96
= 1266 8
+ 51 1219
+ 1268 639
= 1269 217
imp 1267 1270
imp 939 1271
all 1272
all 1273
all 1274
spec 974 1171 975
spec 1275 1174 1276
spec 1265 1 1277
spec 1255 468 1278
spec 1246 8 1279
mp 908 1280 981
+ 51 489
+ 55 912
+ 1282 1283
= 1284 680
imp 1029 1285
imp 485 1286
+ 51 515
+ 55 926
+ 1288 1289
= 1290 529
imp 1036 1291
imp 485 1292
all 1293
+ 51 538
+ 55 943
+ 1295 1296
= 1297 217
imp 1044 1298
imp 534 1299
all 1300
all 1301
+ 51 560
+ 1303 566
= 1304 217
imp 707 1305
imp 534 1306
all 1307
all 1308
all 1309
spec 582 467 595
spec 1310 900 1311
spec 1302 54 1312
spec 1294 467 1313
spec 1287 20 1314
mp 485 1315 601
mp 1027 1316 1142
mp 1238 1281 1317
mp 1179 1236 1318
= 20 1176
= 437 1173
+ 471 1181
= 380 1322
+ 1322 0
= 381 1324
imp 274 1325
imp 1323 1326
= 401 8
= 402 11
imp 286 1329
imp 1328 1330
all 1331
= 881 8
+ 881 20
= 1334 11
imp 187 1335
imp 1333 1336
all 1337
all 1338
spec 194 437 262
spec 1339 20 1340
spec 1332 1173 1341
spec 1327 1176 1342
= 380 0
+ 453 475
+ 452 1345
+ 199 1346
+ 471 1347
+ 51 1348
+ 454 54
+ 473 1350
+ 472 1351
+ 199 1352
+ 471 1353
+ 51 1354
+ 1349 1355
+ 1348 1354
= 1357 1172
+ 454 493
+ 453 1359
+ 472 1360
+ 199 1361
+ 486 54
+ 474 1363
+ 473 1364
+ 472 1365
+ 199 1366
+ 1362 1367
= 1368 1181
+ 51 1362
+ 51 1367
+ 1370 1371
= 1372 1186
imp 1369 1373
imp 908 1374
+ 486 519
+ 454 1376
+ 473 1377
+ 472 1378
+ 512 54
+ 492 1380
+ 474 1381
+ 473 1382
+ 472 1383
+ 1379 1384
= 1385 8
+ 51 1379
+ 51 1384
+ 1387 1388
= 1389 934
imp 1386 1390
imp 908 1391
all 1392
+ 512 542
+ 486 1394
+ 474 1395
+ 473 1396
+ 535 54
+ 518 1398
+ 492 1399
+ 474 1400
+ 473 1401
+ 1397 1402
= 1403 8
+ 51 1397
+ 51 1402
+ 1405 1406
= 1407 217
imp 1404 1408
imp 939 1409
all 1410
all 1411
* 1 280
+ 1413 54
+ 535 1414
+ 512 1415
+ 492 1416
+ 474 1417
+ 1418 96
= 1419 8
+ 51 1418
+ 1421 639
= 1422 217
imp 1420 1423
imp 939 1424
all 1425
all 1426
all 1427
spec 974 1348 975
spec 1428 1354 1429
spec 1412 1 1430
spec 1393 1172 1431
spec 1375 0 1432
mp 908 1433 981
+ 1347 1353
= 1435 1171
+ 1361 1366
= 1437 1180
+ 51 1361
+ 51 1366
+ 1439 1440
= 1441 1241
imp 1438 1442
imp 908 1443
+ 1378 1383
= 1445 8
+ 51 1378
+ 51 1383
+ 1447 1448
= 1449 934
imp 1446 1450
imp 908 1451
all 1452
+ 1396 1401
= 1454 8
+ 51 1396
+ 51 1401
+ 1456 1457
= 1458 217
imp 1455 1459
imp 939 1460
all 1461
all 1462
+ 1417 96
= 1464 8
+ 51 1417
+ 1466 639
= 1467 217
imp 1465 1468
imp 939 1469
all 1470
all 1471
all 1472
spec 974 1347 975
spec 1473 1353 1474
spec 1463 1 1475
spec 1453 1171 1476
spec 1444 8 1477
mp 908 1478 981
+ 1346 1352
= 1480 467
+ 1360 1365
= 1482 489
+ 51 1360
+ 51 1365
+ 1484 1485
= 1486 1282
imp 1483 1487
imp 908 1488
+ 1377 1382
= 1490 8
+ 51 1377
+ 51 1382
+ 1492 1493
= 1494 934
imp 1491 1495
imp 908 1496
all 1497
+ 1395 1400
= 1499 8
+ 51 1395
+ 51 1400
+ 1501 1502
= 1503 217
imp 1500 1504
imp 939 1505
all 1506
all 1507
+ 1416 96
= 1509 8
+ 51 1416
+ 1511 639
= 1512 217
imp 1510 1513
imp 939 1514
all 1515
all 1516
all 1517
spec 974 1346 975
spec 1518 1352 1519
spec 1508 1 1520
spec 1498 467 1521
spec 1489 20 1522
mp 908 1523 981
+ 1345 1351
= 1525 466
+ 1359 1364
= 1527 488
+ 55 1359
+ 51 1364
+ 1529 1530
= 1531 726
imp 1528 1532
imp 606 1533
+ 1376 1381
= 1535 8
+ 55 1376
+ 51 1381
+ 1537 1538
= 1539 529
imp 1536 1540
imp 606 1541
all 1542
+ 1394 1399
= 1544 8
+ 55 1394
+ 51 1399
+ 1546 1547
= 1548 217
imp 1545 1549
imp 625 1550
all 1551
all 1552
+ 1415 96
= 1554 8
+ 55 1415
+ 1556 639
= 1557 217
imp 1555 1558
imp 625 1559
all 1560
all 1561
all 1562
spec 655 1345 668
spec 1563 1351 1564
spec 1553 54 1565
spec 1543 466 1566
spec 1534 96 1567
mp 606 1568 674
+ 475 1350
= 1570 465
+ 493 1363
= 1572 487
+ 55 493
+ 51 1363
+ 1574 1575
= 1576 772
imp 1573 1577
imp 606 1578
+ 519 1380
= 1580 8
+ 55 519
+ 51 1380
+ 1582 1583
= 1584 529
imp 1581 1585
imp 606 1586
all 1587
+ 542 1398
= 1589 8
+ 55 542
+ 51 1398
+ 1591 1592
= 1593 217
imp 1590 1594
imp 625 1595
all 1596
all 1597
+ 1414 96
= 1599 8
+ 55 1414
+ 1601 639
= 1602 217
imp 1600 1603
imp 625 1604
all 1605
all 1606
all 1607
spec 655 475 668
spec 1608 1350 1609
spec 1598 54 1610
spec 1588 465 1611
spec 1579 111 1612
mp 606 1613 674
+ 54 54
= 1615 455
+ 55 54
+ 817 1617
= 1618 816
imp 1616 1619
imp 485 1620
= 1615 8
= 1618 529
imp 1622 1623
imp 485 1624
all 1625
= 1618 217
imp 1622 1627
imp 534 1628
all 1629
all 1630
+ 54 96
= 1632 8
+ 817 566
= 1634 217
imp 1633 1635
imp 534 1636
all 1637
all 1638
all 1639
spec 582 54 595
spec 1640 54 1641
spec 1631 54 1642
spec 1626 455 1643
spec 1621 207 1644
mp 485 1645 601
= 1615 0
s 605
= 1648 147
refl 1648
law 1650
subst 1649 605 54 674 1651
addS 54 1
law 1653
subst 1647 1648 455 1652 1654
mp 1616 1646 1655
mp 1571 1614 1656
mp 1526 1569 1657
mp 1481 1524 1658
mp 1436 1479 1659
mp 1358 1434 1660
= 241 1355
= 318 1349
+ 471 1362
= 379 1664
= 228 0
+ 1664 0
= 380 1667
imp 1666 1668
imp 1665 1669
= 400 8
= 263 0
= 401 11
imp 1672 1673
imp 1671 1674
all 1675
= 880 8
+ 880 20
= 1678 11
imp 187 1679
imp 1677 1680
all 1681
all 1682
spec 194 318 262
spec 1683 241 1684
spec 1676 1349 1685
spec 1670 1355 1686
= 379 0
+ 472 1345
+ 199 1689
+ 471 1690
+ 51 1691
+ 452 899
+ 199 1693
+ 471 1694
+ 51 1695
+ 1692 1696
+ 1691 1695
= 1698 1348
+ 473 1359
+ 472 1700
+ 199 1701
+ 453 911
+ 472 1703
+ 199 1704
+ 1702 1705
= 1706 1362
+ 51 1702
+ 51 1705
+ 1708 1709
= 1710 1370
imp 1707 1711
imp 908 1712
+ 474 1376
+ 473 1714
+ 472 1715
+ 454 925
+ 473 1717
+ 472 1718
+ 1716 1719
= 1720 8
+ 51 1716
+ 51 1719
+ 1722 1723
= 1724 934
imp 1721 1725
imp 908 1726
all 1727
+ 492 1394
+ 474 1729
+ 473 1730
+ 486 942
+ 474 1732
+ 473 1733
+ 1731 1734
= 1735 8
+ 51 1731
+ 51 1734
+ 1737 1738
= 1739 217
imp 1736 1740
imp 939 1741
all 1742
all 1743
+ 518 1415
+ 492 1745
+ 474 1746
+ 1747 96
= 1748 8
+ 51 1747
+ 1750 639
= 1751 217
imp 1749 1752
imp 939 1753
all 1754
all 1755
all 1756
spec 974 1691 975
spec 1757 1695 1758
spec 1744 1 1759
spec 1728 1348 1760
spec 1713 0 1761
mp 908 1762 981
+ 1690 1694
= 1764 1347
+ 1701 1704
= 1766 1361
+ 51 1701
+ 51 1704
+ 1768 1769
= 1770 1439
imp 1767 1771
imp 908 1772
+ 1715 1718
= 1774 8
+ 51 1715
+ 51 1718
+ 1776 1777
= 1778 934
imp 1775 1779
imp 908 1780
all 1781
+ 1730 1733
= 1783 8
+ 51 1730
+ 51 1733
+ 1785 1786
= 1787 217
imp 1784 1788
imp 939 1789
all 1790
all 1791
+ 1746 96
= 1793 8
+ 51 1746
+ 1795 639
= 1796 217
imp 1794 1797
imp 939 1798
all 1799
all 1800
all 1801
spec 974 1690 975
spec 1802 1694 1803
spec 1792 1 1804
spec 1782 1347 1805
spec 1773 8 1806
mp 908 1807 981
+ 1689 1693
= 1809 1346
+ 1700 1703
= 1811 1360
+ 51 1700
+ 51 1703
+ 1813 1814
= 1815 1484
imp 1812 1816
imp 908 1817
+ 1714 1717
= 1819 8
+ 51 1714
+ 51 1717
+ 1821 1822
= 1823 934
imp 1820 1824
imp 908 1825
all 1826
+ 1729 1732
= 1828 8
+ 51 1729
+ 51 1732
+ 1830 1831
= 1832 217
imp 1829 1833
imp 939 1834
all 1835
all 1836
+ 1745 96
= 1838 8
+ 51 1745
+ 1840 639
= 1841 217
imp 1839 1842
imp 939 1843
all 1844
all 1845
all 1846
spec 974 1689 975
spec 1847 1693 1848
spec 1837 1 1849
spec 1827 1346 1850
spec 1818 20 1851
mp 908 1852 981
+ 1345 899
= 1854 1345
+ 1359 911
= 1856 1359
+ 51 1359
+ 55 911
+ 1858 1859
= 1860 1529
imp 1857 1861
imp 485 1862
+ 1376 925
= 1864 8
+ 51 1376
+ 55 925
+ 1866 1867
= 1868 529
imp 1865 1869
imp 485 1870
all 1871
+ 1394 942
= 1873 8
+ 51 1394
+ 55 942
+ 1875 1876
= 1877 217
imp 1874 1878
imp 534 1879
all 1880
all 1881
+ 51 1415
+ 1883 566
= 1884 217
imp 1555 1885
imp 534 1886
all 1887
all 1888
all 1889
spec 582 1345 595
spec 1890 899 1891
spec 1882 54 1892
spec 1872 1345 1893
spec 1863 96 1894
mp 485 1895 601
+ 475 898
= 1897 475
+ 493 910
= 1899 493
+ 1574 1092
= 1901 1574
imp 1900 1902
imp 606 1903
+ 519 924
= 1905 8
+ 1582 1099
= 1907 529
imp 1906 1908
imp 606 1909
all 1910
+ 542 941
= 1912 8
+ 1591 1107
= 1914 217
imp 1913 1915
imp 625 1916
all 1917
all 1918
spec 1608 898 1609
spec 1919 54 1920
spec 1911 475 1921
spec 1904 111 1922
mp 606 1923 674
+ 817 1120
= 1925 817
imp 606 1926
imp 908 1927
= 605 8
= 1925 934
imp 1929 1930
imp 908 1931
all 1932
= 1925 217
imp 1929 1934
imp 939 1935
all 1936
all 1937
+ 817 639
= 1939 217
imp 1633 1940
imp 939 1941
all 1942
all 1943
all 1944
spec 974 54 975
spec 1945 1 1946
spec 1938 1 1947
spec 1933 54 1948
spec 1928 207 1949
mp 908 1950 981
mp 606 1951 674
mp 1898 1924 1952
mp 1855 1896 1953
mp 1810 1853 1954
mp 1765 1808 1955
mp 1699 1763 1956
= 96 1696
= 244 1692
+ 471 1702
= 241 1960
+ 1960 0
= 379 1962
imp 286 1963
imp 1961 1964
= 228 8
= 207 0
= 400 11
imp 1967 1968
imp 1966 1969
all 1970
= 263 8
+ 263 20
= 1973 11
imp 187 1974
imp 1972 1975
all 1976
all 1977
spec 194 244 262
spec 1978 96 1979
spec 1971 1692 1980
spec 1965 1696 1981
= 241 0
+ 54 111
= 656 0
+ 51 479
+ 453 898
+ 472 1987
+ 199 1988
+ 471 1989
+ 51 1990
+ 1986 1991
+ 479 1990
= 1993 1691
+ 454 910
+ 473 1995
+ 472 1996
+ 199 1997
+ 497 1998
= 1999 1702
+ 51 497
+ 51 1998
+ 2001 2002
= 2003 1708
imp 2000 2004
imp 908 2005
+ 486 924
+ 474 2007
+ 473 2008
+ 472 2009
+ 523 2010
= 2011 8
+ 51 523
+ 51 2010
+ 2013 2014
= 2015 934
imp 2012 2016
imp 908 2017
all 2018
+ 512 941
+ 492 2020
+ 474 2021
+ 473 2022
+ 546 2023
= 2024 8
+ 51 546
+ 51 2023
+ 2026 2027
= 2028 217
imp 2025 2029
imp 939 2030
all 2031
all 2032
+ 541 1414
+ 518 2034
+ 492 2035
+ 474 2036
+ 2037 96
= 2038 8
+ 51 2037
+ 2040 639
= 2041 217
imp 2039 2042
imp 939 2043
all 2044
all 2045
all 2046
spec 974 479 975
spec 2047 1990 2048
spec 2033 1 2049
spec 2019 1691 2050
spec 2006 0 2051
mp 908 2052 981
+ 478 1989
= 2054 1690
+ 496 1997
= 2056 1701
+ 51 1997
+ 610 2058
= 2059 1768
imp 2057 2060
imp 908 2061
+ 522 2009
= 2063 8
+ 51 2009
+ 619 2065
= 2066 934
imp 2064 2067
imp 908 2068
all 2069
+ 545 2022
= 2071 8
+ 51 2022
+ 629 2073
= 2074 217
imp 2072 2075
imp 939 2076
all 2077
all 2078
+ 2036 96
= 2080 8
+ 51 2036
+ 2082 639
= 2083 217
imp 2081 2084
imp 939 2085
all 2086
all 2087
all 2088
spec 974 478 975
spec 2089 1989 2090
spec 2079 1 2091
spec 2070 1690 2092
spec 2062 8 2093
mp 908 2094 981
+ 477 1988
= 2096 1689
+ 495 1996
= 2098 1700
+ 51 1996
+ 681 2100
= 2101 1813
imp 2099 2102
imp 908 2103
+ 521 2008
= 2105 8
+ 51 2008
+ 690 2107
= 2108 934
imp 2106 2109
imp 908 2110
all 2111
+ 544 2021
= 2113 8
+ 51 2021
+ 699 2115
= 2116 217
imp 2114 2117
imp 939 2118
all 2119
all 2120
+ 2035 96
= 2122 8
+ 51 2035
+ 2124 639
= 2125 217
imp 2123 2126
imp 939 2127
all 2128
all 2129
all 2130
spec 974 477 975
spec 2131 1988 2132
spec 2121 1 2133
spec 2112 1689 2134
spec 2104 20 2135
mp 908 2136 981
+ 476 1987
= 2138 1345
+ 494 1995
= 2140 1359
+ 51 1995
+ 727 2142
= 2143 1858
imp 2141 2144
imp 908 2145
+ 520 2007
= 2147 8
+ 51 2007
+ 736 2149
= 2150 934
imp 2148 2151
imp 908 2152
all 2153
+ 543 2020
= 2155 8
+ 51 2020
+ 745 2157
= 2158 217
imp 2156 2159
imp 939 2160
all 2161
all 2162
+ 2034 96
= 2164 8
+ 51 2034
+ 2166 639
= 2167 217
imp 2165 2168
imp 939 2169
all 2170
all 2171
all 2172
spec 974 476 975
spec 2173 1987 2174
spec 2163 1 2175
spec 2154 1345 2176
spec 2146 96 2177
mp 908 2178 981
+ 55 910
+ 773 2180
= 2181 1574
imp 1900 2182
imp 485 2183
+ 55 924
+ 782 2185
= 2186 529
imp 1906 2187
imp 485 2188
all 2189
+ 55 941
+ 791 2191
= 2192 217
imp 1913 2193
imp 534 2194
all 2195
all 2196
+ 51 1414
+ 2198 566
= 2199 217
imp 1600 2200
imp 534 2201
all 2202
all 2203
all 2204
spec 582 475 595
spec 2205 898 2206
spec 2197 54 2207
spec 2190 475 2208
spec 2184 111 2209
mp 485 2210 601
mp 1898 2211 1952
mp 2139 2179 2212
mp 2097 2137 2213
mp 2055 2095 2214
mp 1994 2053 2215
= 111 1991
= 54 1986
+ 471 497
= 54 2219
+ 2219 0
= 656 2221
imp 1967 2222
imp 2220 2223
= 54 8
= 206 0
+ 54 206
= 2227 11
imp 2226 2228
imp 2225 2229
all 2230
+ 54 20
= 2232 11
imp 187 2233
imp 2225 2234
all 2235
all 2236
spec 194 54 262
spec 2237 111 2238
spec 2231 1986 2239
spec 2224 1991 2240
= 54 479
= 54 0
+ 471 0
= 54 2244
imp 2243 2245
spec 204 0 262
spec 203 54 2247
spec 2246 479 2248
= 54 478
= 54 200
imp 2243 2251
+ 472 0
= 8 2253
imp 88 2254
all 2255
spec 204 8 262
spec 2256 54 2257
spec 2252 478 2258
= 54 477
= 54 2253
imp 2243 2261
+ 473 0
= 8 2263
imp 88 2264
all 2265
spec 204 20 262
spec 2266 54 2267
spec 2262 477 2268
= 54 476
= 54 2263
imp 2243 2271
+ 474 0
= 8 2273
imp 88 2274
all 2275
spec 204 96 262
spec 2276 54 2277
spec 2272 476 2278
= 54 475
= 54 2273
imp 2243 2281
+ 492 0
= 8 2283
imp 88 2284
all 2285
spec 204 111 262
spec 2286 54 2287
spec 2282 475 2288
= 54 54
= 54 2283
imp 2243 2291
+ 518 0
= 8 2293
imp 88 2294
all 2295
spec 204 207 262
spec 2296 54 2297
spec 2292 54 2298
refl 54
law 2300
mp 2290 2299 2301
mp 2280 2289 2302
mp 2270 2279 2303
mp 2260 2269 2304
mp 2250 2259 2305
mp 2242 2249 2306
mp 2218 2241 2307
+ 471 1998
= 0 2309
= 2309 0
+ 1 111
spec 6 111 262
+ 1 1990
+ 1 1998
= 2315 5
= 1998 0
+ 1 1989
+ 1 1997
= 2319 5
= 1997 0
+ 1 1988
+ 1 1996
= 2323 5
= 1996 0
+ 1 1987
+ 1 1995
= 2327 5
= 1995 0
+ 111 1
add0 111
law 2331
+ 111 898
+ 207 910
= 2334 236
= 910 0
add0 1
law 2337
= 910 2
spec 52 207 262
refl 898
law 2341
subst 2339 474 1 2340 2342
subst 2336 907 1 2338 2343
refl 2333
law 2345
subst 2335 898 1 2344 2346
+ 0 910
= 1995 2348
spec 56 111 262
refl 1987
law 2351
subst 2349 453 111 2350 2352
subst 2329 2333 2330 2347 2353
subst 2329 2330 111 2332 2354
refl 2326
law 2356
subst 2328 1987 111 2355 2357
+ 0 1995
= 1996 2359
spec 52 96 262
refl 1988
law 2362
subst 2360 472 1 2361 2363
subst 2325 2326 2312 2358 2364
subst 2325 2312 111 2313 2365
refl 2322
law 2367
subst 2324 1988 111 2366 2368
+ 0 1996
= 1997 2370
spec 52 20 262
refl 1989
law 2373
subst 2371 199 1 2372 2374
subst 2321 2322 2312 2369 2375
subst 2321 2312 111 2313 2376
refl 2318
law 2378
subst 2320 1989 111 2377 2379
+ 0 1997
= 1998 2381
spec 52 8 262
refl 1990
law 2384
subst 2382 471 1 2383 2385
subst 2317 2318 2312 2380 2386
subst 2317 2312 111 2313 2387
refl 2314
law 2389
subst 2316 1990 111 2388 2390
+ 0 1998
= 2309 2392
spec 52 0 262
refl 1991
law 2395
subst 2393 51 1 2394 2396
subst 2311 2314 2312 2391 2397
subst 2311 2312 111 2313 2398
subst 2310 1991 111 2399 2396
mp 2217 2308 2400
subst 1985 1992 1692 2216 2401
spec 197 111 262
subst 1983 1984 1692 2402 2403
mp 1959 1982 2404
+ 471 1705
= 0 2406
= 2406 0
+ 1 96
spec 6 96 262
+ 1 1695
+ 1 1705
= 2412 5
= 1705 0
+ 1 1694
+ 1 1704
= 2416 5
= 1704 0
+ 1 1693
+ 1 1703
= 2420 5
= 1703 0
+ 96 1
add0 96
law 2424
+ 96 899
+ 111 911
= 2427 112
= 911 0
+ 1 898
+ 1 910
= 2431 5
refl 2430
law 2433
subst 2432 898 1 2344 2434
= 911 2348
spec 52 111 262
refl 899
law 2438
subst 2436 473 1 2437 2439
subst 2429 2430 907 2435 2440
subst 2429 907 1 2338 2441
refl 2426
law 2443
subst 2428 899 1 2442 2444
+ 0 911
= 1703 2446
spec 56 96 262
refl 1693
law 2449
subst 2447 452 96 2448 2450
subst 2422 2426 2423 2445 2451
subst 2422 2423 96 2425 2452
refl 2419
law 2454
subst 2421 1693 96 2453 2455
+ 0 1703
= 1704 2457
refl 1694
law 2459
subst 2458 199 1 2372 2460
subst 2418 2419 2409 2456 2461
subst 2418 2409 96 2410 2462
refl 2415
law 2464
subst 2417 1694 96 2463 2465
+ 0 1704
= 1705 2467
refl 1695
law 2469
subst 2468 471 1 2383 2470
subst 2414 2415 2409 2466 2471
subst 2414 2409 96 2410 2472
refl 2411
law 2474
subst 2413 1695 96 2473 2475
+ 0 1705
= 2406 2477
refl 1696
law 2479
subst 2478 51 1 2394 2480
subst 2408 2411 2409 2476 2481
subst 2408 2409 96 2410 2482
subst 2407 1696 96 2483 2480
mp 1958 2405 2484
subst 1688 1697 1349 1957 2485
mp 1663 1687 2486
= 2227 0
+ 454 1
+ 473 2489
+ 472 2490
+ 199 2491
+ 471 2492
+ 51 2493
+ 1986 2494
+ 479 2493
= 2496 1354
+ 486 1
+ 474 2498
+ 473 2499
+ 472 2500
+ 199 2501
+ 497 2502
= 2503 1367
+ 51 2502
+ 2001 2505
= 2506 1371
imp 2504 2507
imp 908 2508
+ 512 1
+ 492 2510
+ 474 2511
+ 473 2512
+ 472 2513
+ 523 2514
= 2515 8
+ 51 2514
+ 2013 2517
= 2518 934
imp 2516 2519
imp 908 2520
all 2521
+ 535 1
+ 518 2523
+ 492 2524
+ 474 2525
+ 473 2526
+ 546 2527
= 2528 8
+ 51 2527
+ 2026 2530
= 2531 217
imp 2529 2532
imp 939 2533
all 2534
all 2535
spec 2047 2493 2048
spec 2536 1 2537
spec 2522 1354 2538
spec 2509 0 2539
mp 908 2540 981
+ 478 2492
= 2542 1353
+ 496 2501
= 2544 1366
+ 51 2501
+ 610 2546
= 2547 1440
imp 2545 2548
imp 908 2549
+ 522 2513
= 2551 8
+ 51 2513
+ 619 2553
= 2554 934
imp 2552 2555
imp 908 2556
all 2557
+ 545 2526
= 2559 8
+ 51 2526
+ 629 2561
= 2562 217
imp 2560 2563
imp 939 2564
all 2565
all 2566
spec 2089 2492 2090
spec 2567 1 2568
spec 2558 1353 2569
spec 2550 8 2570
mp 908 2571 981
+ 477 2491
= 2573 1352
+ 495 2500
= 2575 1365
+ 51 2500
+ 681 2577
= 2578 1485
imp 2576 2579
imp 908 2580
+ 521 2512
= 2582 8
+ 51 2512
+ 690 2584
= 2585 934
imp 2583 2586
imp 908 2587
all 2588
+ 544 2525
= 2590 8
+ 51 2525
+ 699 2592
= 2593 217
imp 2591 2594
imp 939 2595
all 2596
all 2597
spec 2131 2491 2132
spec 2598 1 2599
spec 2589 1352 2600
spec 2581 20 2601
mp 908 2602 981
+ 476 2490
= 2604 1351
+ 494 2499
= 2606 1364
+ 51 2499
+ 727 2608
= 2609 1530
imp 2607 2610
imp 908 2611
+ 520 2511
= 2613 8
+ 51 2511
+ 736 2615
= 2616 934
imp 2614 2617
imp 908 2618
all 2619
+ 543 2524
= 2621 8
+ 51 2524
+ 745 2623
= 2624 217
imp 2622 2625
imp 939 2626
all 2627
all 2628
spec 2173 2490 2174
spec 2629 1 2630
spec 2620 1351 2631
spec 2612 96 2632
mp 908 2633 981
+ 475 2489
= 2635 1350
+ 493 2498
= 2637 1363
+ 51 2498
+ 773 2639
= 2640 1575
imp 2638 2641
imp 908 2642
+ 519 2510
= 2644 8
+ 51 2510
+ 782 2646
= 2647 934
imp 2645 2648
imp 908 2649
all 2650
+ 542 2523
= 2652 8
+ 51 2523
+ 791 2654
= 2655 217
imp 2653 2656
imp 939 2657
all 2658
all 2659
+ 2198 639
= 2661 217
imp 1600 2662
imp 939 2663
all 2664
all 2665
all 2666
spec 974 475 975
spec 2667 2489 2668
spec 2660 1 2669
spec 2651 1350 2670
spec 2643 111 2671
mp 908 2672 981
+ 55 1
+ 817 2674
= 2675 1617
imp 606 2676
imp 485 2677
= 2675 529
imp 1929 2679
imp 485 2680
all 2681
= 2675 217
imp 1929 2683
imp 534 2684
all 2685
all 2686
spec 1640 1 1641
spec 2687 54 2688
spec 2682 54 2689
spec 2678 207 2690
mp 485 2691 601
mp 606 2692 674
mp 2636 2673 2693
mp 2605 2634 2694
mp 2574 2603 2695
mp 2543 2572 2696
mp 2497 2541 2697
= 207 2494
= 2227 2221
imp 2226 2700
imp 2220 2701
= 246 0
+ 54 246
= 2704 11
imp 2703 2705
imp 2225 2706
all 2707
spec 2237 207 2238
spec 2708 1986 2709
spec 2702 2494 2710
mp 2218 2711 2307
+ 471 2502
= 0 2713
= 2713 0
spec 6 207 262
+ 1 2493
+ 1 2502
= 2718 5
= 2502 0
+ 1 2492
+ 1 2501
= 2722 5
= 2501 0
+ 1 2491
+ 1 2500
= 2726 5
= 2500 0
+ 1 2490
+ 1 2499
= 2730 5
= 2499 0
+ 1 2489
+ 1 2498
= 2734 5
= 2498 0
+ 207 1
add0 207
law 2738
= 2498 2
spec 56 207 262
refl 2489
law 2742
subst 2740 454 207 2741 2743
subst 2736 2737 207 2739 2744
refl 2733
law 2746
subst 2735 2489 207 2745 2747
+ 0 2498
= 2499 2749
refl 2490
law 2751
subst 2750 473 1 2437 2752
subst 2732 2733 583 2748 2753
subst 2732 583 207 2716 2754
refl 2729
law 2756
subst 2731 2490 207 2755 2757
+ 0 2499
= 2500 2759
refl 2491
law 2761
subst 2760 472 1 2361 2762
subst 2728 2729 583 2758 2763
subst 2728 583 207 2716 2764
refl 2725
law 2766
subst 2727 2491 207 2765 2767
+ 0 2500
= 2501 2769
refl 2492
law 2771
subst 2770 199 1 2372 2772
subst 2724 2725 583 2768 2773
subst 2724 583 207 2716 2774
refl 2721
law 2776
subst 2723 2492 207 2775 2777
+ 0 2501
= 2502 2779
refl 2493
law 2781
subst 2780 471 1 2383 2782
subst 2720 2721 583 2778 2783
subst 2720 583 207 2716 2784
refl 2717
law 2786
subst 2719 2493 207 2785 2787
+ 0 2502
= 2713 2789
refl 2494
law 2791
subst 2790 51 1 2394 2792
subst 2715 2717 583 2788 2793
subst 2715 583 207 2716 2794
subst 2714 2494 207 2795 2792
mp 2699 2712 2796
subst 2488 2495 1355 2698 2797
spec 197 207 262
subst 1666 656 1355 2798 2799
mp 1662 2487 2800
subst 1344 1356 1173 1661 2801
mp 1321 1343 2802
+ 471 1183
= 0 2804
= 2804 0
+ 1 20
spec 6 20 262
+ 1 1175
+ 1 1183
= 2810 5
= 1183 0
+ 1 1174
+ 1 1182
= 2814 5
= 1182 0
+ 20 1
add0 20
law 2818
+ 20 900
+ 96 912
= 2821 97
= 912 0
+ 1 899
+ 1 911
= 2825 5
refl 2824
law 2827
subst 2826 899 1 2442 2828
= 912 2446
refl 900
law 2831
subst 2830 472 1 2361 2832
subst 2823 2824 907 2829 2833
subst 2823 907 1 2338 2834
refl 2820
law 2836
subst 2822 900 1 2835 2837
+ 0 912
= 1182 2839
spec 56 20 262
refl 1174
law 2842
subst 2840 451 20 2841 2843
subst 2816 2820 2817 2838 2844
subst 2816 2817 20 2819 2845
refl 2813
law 2847
subst 2815 1174 20 2846 2848
+ 0 1182
= 1183 2850
refl 1175
law 2852
subst 2851 471 1 2383 2853
subst 2812 2813 2807 2849 2854
subst 2812 2807 20 2808 2855
refl 2809
law 2857
subst 2811 1175 20 2856 2858
+ 0 1183
= 2804 2860
refl 1176
law 2862
subst 2861 51 1 2394 2863
subst 2806 2809 2807 2859 2864
subst 2806 2807 20 2808 2865
subst 2805 1176 20 2866 2863
mp 1320 2803 2867
subst 1170 1177 897 1319 2868
mp 1147 1169 2869
+ 471 914
= 0 2871
= 2871 0
+ 1 8
spec 6 8 262
+ 1 902
+ 1 914
= 2877 5
= 914 0
+ 8 1
add0 8
law 2881
+ 8 901
+ 20 913
= 2884 28
= 913 0
+ 1 900
+ 1 912
= 2888 5
refl 2887
law 2890
subst 2889 900 1 2835 2891
= 913 2839
refl 901
law 2894
subst 2893 199 1 2372 2895
subst 2886 2887 907 2892 2896
subst 2886 907 1 2338 2897
refl 2883
law 2899
subst 2885 901 1 2898 2900
+ 0 913
= 914 2902
spec 56 8 262
refl 902
law 2905
subst 2903 450 8 2904 2906
subst 2879 2883 2880 2901 2907
subst 2879 2880 8 2882 2908
refl 2876
law 2910
subst 2878 902 8 2909 2911
+ 0 914
= 2871 2913
refl 903
law 2915
subst 2914 51 1 2394 2916
subst 2873 2876 2874 2912 2917
subst 2873 2874 8 2875 2918
subst 2872 903 8 2919 2916
mp 1146 2870 2920
subst 895 904 470 1145 2921
mp 866 894 2922
+ 54 8
= 2924 0
+ 471 901
+ 55 2926
+ 1986 2927
+ 479 2926
= 2929 479
+ 199 913
+ 497 2931
= 2932 497
+ 55 2931
+ 2001 2934
= 2935 506
imp 2933 2936
imp 485 2937
+ 472 927
+ 523 2939
= 2940 8
+ 55 2939
+ 2013 2942
= 2943 529
imp 2941 2944
imp 485 2945
all 2946
+ 473 944
+ 546 2948
= 2949 8
+ 55 2948
+ 2026 2951
= 2952 217
imp 2950 2953
imp 534 2954
all 2955
all 2956
+ 2040 566
= 2958 217
imp 2039 2959
imp 534 2960
all 2961
all 2962
all 2963
spec 582 479 595
spec 2964 2926 2965
spec 2957 54 2966
spec 2947 479 2967
spec 2938 0 2968
mp 485 2969 601
+ 478 901
= 2971 478
+ 496 913
= 2973 496
+ 51 913
+ 610 2975
= 2976 610
imp 2974 2977
imp 908 2978
+ 522 927
= 2980 8
+ 51 927
+ 619 2982
= 2983 934
imp 2981 2984
imp 908 2985
all 2986
+ 545 944
= 2988 8
+ 51 944
+ 629 2990
= 2991 217
imp 2989 2992
imp 939 2993
all 2994
all 2995
spec 2089 901 2090
spec 2996 1 2997
spec 2987 478 2998
spec 2979 8 2999
mp 908 3000 981
+ 477 900
= 3002 477
+ 495 912
= 3004 495
+ 681 1030
= 3006 681
imp 3005 3007
imp 908 3008
+ 521 926
= 3010 8
+ 690 1037
= 3012 934
imp 3011 3013
imp 908 3014
all 3015
+ 544 943
= 3017 8
+ 699 1045
= 3019 217
imp 3018 3020
imp 939 3021
all 3022
all 3023
spec 2131 900 2132
spec 3024 1 3025
spec 3016 477 3026
spec 3009 20 3027
mp 908 3028 981
+ 476 899
= 3030 476
+ 494 911
= 3032 494
+ 727 1061
= 3034 727
imp 3033 3035
imp 908 3036
+ 520 925
= 3038 8
+ 736 1068
= 3040 934
imp 3039 3041
imp 908 3042
all 3043
+ 543 942
= 3045 8
+ 745 1076
= 3047 217
imp 3046 3048
imp 939 3049
all 3050
all 3051
spec 2173 899 2174
spec 3052 1 3053
spec 3044 476 3054
spec 3037 96 3055
mp 908 3056 981
+ 773 1092
= 3058 773
imp 1900 3059
imp 908 3060
+ 782 1099
= 3062 934
imp 1906 3063
imp 908 3064
all 3065
+ 791 1107
= 3067 217
imp 1913 3068
imp 939 3069
all 3070
all 3071
spec 2667 898 2668
spec 3072 1 3073
spec 3066 475 3074
spec 3061 111 3075
mp 908 3076 981
mp 1898 3077 1952
mp 3031 3057 3078
mp 3003 3029 3079
mp 2972 3001 3080
mp 2930 2970 3081
= 0 2927
= 2924 2221
imp 88 3084
imp 2220 3085
spec 2237 0 2238
spec 2236 1986 3087
spec 3086 2927 3088
mp 2218 3089 2307
+ 450 2931
= 0 3091
= 3091 0
add0 0
law 3094
+ 0 2926
+ 8 2931
= 3097 11
= 2931 0
+ 1 901
+ 1 913
= 3101 5
refl 3100
law 3103
subst 3102 901 1 2898 3104
= 2931 2902
refl 2926
law 3107
subst 3106 471 1 2383 3108
subst 3099 3100 907 3105 3109
subst 3099 907 1 2338 3110
refl 3096
law 3112
subst 3098 2926 1 3111 3113
+ 0 2931
= 3091 3115
spec 56 0 262
refl 2927
law 3118
subst 3116 55 0 3117 3119
subst 3093 3096 2 3114 3120
subst 3093 2 0 3095 3121
subst 3092 2927 0 3122 3119
mp 3083 3090 3123
subst 2925 2928 480 3082 3124
spec 197 0 262
subst 869 196 480 3125 3126
mp 865 2923 3127
subst 464 481 462 864 3128
refl 440
law 3130
subst 463 440 462 3129 3131
+ 51 2926
+ 462 3133
+ 461 2926
= 3135 461
+ 503 2931
= 3137 503
+ 51 2931
+ 508 3139
= 3140 508
imp 3138 3141
imp 606 3142
+ 512 456
+ 486 3144
+ 454 3145
+ 453 3146
+ 452 3147
+ 3148 2939
= 3149 8
+ 55 3148
+ 51 2939
+ 3151 3152
= 3153 529
imp 3150 3154
imp 606 3155
all 3156
+ 535 456
+ 512 3158
+ 486 3159
+ 454 3160
+ 453 3161
+ 3162 2948
= 3163 8
+ 55 3162
+ 51 2948
+ 3165 3166
= 3167 217
imp 3164 3168
imp 625 3169
all 3170
all 3171
+ 557 456
+ 535 3173
+ 512 3174
+ 486 3175
+ 454 3176
+ 3177 96
= 3178 8
+ 55 3177
+ 3180 639
= 3181 217
imp 3179 3182
imp 625 3183
all 3184
all 3185
all 3186
spec 655 461 668
spec 3187 2926 3188
spec 3172 54 3189
spec 3157 461 3190
spec 3143 0 3191
mp 606 3192 674
+ 460 901
= 3194 460
+ 502 913
= 3196 502
+ 612 2975
= 3198 612
imp 3197 3199
imp 606 3200
+ 3147 927
= 3202 8
+ 55 3147
+ 3204 2982
= 3205 529
imp 3203 3206
imp 606 3207
all 3208
+ 3161 944
= 3210 8
+ 55 3161
+ 3212 2990
= 3213 217
imp 3211 3214
imp 625 3215
all 3216
all 3217
+ 3176 96
= 3219 8
+ 55 3176
+ 3221 639
= 3222 217
imp 3220 3223
imp 625 3224
all 3225
all 3226
all 3227
spec 655 460 668
spec 3228 901 3229
spec 3218 54 3230
spec 3209 460 3231
spec 3201 8 3232
mp 606 3233 674
+ 459 900
= 3235 459
+ 501 912
= 3237 501
+ 683 1030
= 3239 683
imp 3238 3240
imp 606 3241
+ 3146 926
= 3243 8
+ 55 3146
+ 3245 1037
= 3246 529
imp 3244 3247
imp 606 3248
all 3249
+ 3160 943
= 3251 8
+ 55 3160
+ 3253 1045
= 3254 217
imp 3252 3255
imp 625 3256
all 3257
all 3258
+ 3175 96
= 3260 8
+ 55 3175
+ 3262 639
= 3263 217
imp 3261 3264
imp 625 3265
all 3266
all 3267
all 3268
spec 655 459 668
spec 3269 900 3270
spec 3259 54 3271
spec 3250 459 3272
spec 3242 20 3273
mp 606 3274 674
+ 458 899
= 3276 458
+ 500 911
= 3278 500
+ 729 1061
= 3280 729
imp 3279 3281
imp 606 3282
+ 3145 925
= 3284 8
+ 55 3145
+ 3286 1068
= 3287 529
imp 3285 3288
imp 606 3289
all 3290
+ 3159 942
= 3292 8
+ 55 3159
+ 3294 1076
= 3295 217
imp 3293 3296
imp 625 3297
all 3298
all 3299
+ 3174 96
= 3301 8
+ 55 3174
+ 3303 639
= 3304 217
imp 3302 3305
imp 625 3306
all 3307
all 3308
all 3309
spec 655 458 668
spec 3310 899 3311
spec 3300 54 3312
spec 3291 458 3313
spec 3283 96 3314
mp 606 3315 674
+ 457 898
= 3317 457
+ 499 910
= 3319 499
+ 775 1092
= 3321 775
imp 3320 3322
imp 606 3323
+ 3144 924
= 3325 8
+ 55 3144
+ 3327 1099
= 3328 529
imp 3326 3329
imp 606 3330
all 3331
+ 3158 941
= 3333 8
+ 55 3158
+ 3335 1107
= 3336 217
imp 3334 3337
imp 625 3338
all 3339
all 3340
+ 3173 96
= 3342 8
+ 55 3173
+ 3344 639
= 3345 217
imp 3343 3346
imp 625 3347
all 3348
all 3349
all 3350
spec 655 457 668
spec 3351 898 3352
spec 3341 54 3353
spec 3332 457 3354
spec 3324 111 3355
mp 606 3356 674
+ 456 1
= 3358 456
+ 819 1120
= 3360 819
imp 3359 3361
imp 606 3362
= 3358 8
= 3360 529
imp 3364 3365
imp 606 3366
all 3367
= 3360 217
imp 3364 3369
imp 625 3370
all 3371
all 3372
+ 456 96
= 3374 8
+ 819 639
= 3376 217
imp 3375 3377
imp 625 3378
all 3379
all 3380
all 3381
spec 655 456 668
spec 3382 1 3383
spec 3373 54 3384
spec 3368 456 3385
spec 3363 207 3386
mp 606 3387 674
spec 3 456 262
mp 3359 3388 3389
mp 3318 3357 3390
mp 3277 3316 3391
mp 3236 3275 3392
mp 3195 3234 3393
mp 3136 3193 3394
= 1 3133
= 441 462
+ 450 503
= 368 3398
= 1 0
+ 3398 0
= 448 3401
imp 3400 3402
imp 3399 3403
= 398 8
+ 398 1
= 3406 11
imp 3400 3407
imp 3405 3408
all 3409
= 424 8
+ 424 20
= 3412 11
imp 187 3413
imp 3411 3414
all 3415
all 3416
spec 194 441 262
spec 3417 1 3418
spec 3410 462 3419
spec 3404 3133 3420
= 368 0
+ 54 377
+ 54 367
= 3424 0
+ 55 469
+ 1986 3426
+ 479 469
= 3428 461
+ 497 491
= 3430 503
+ 55 491
+ 2001 3432
= 3433 508
imp 3431 3434
imp 485 3435
+ 523 517
= 3437 8
+ 55 517
+ 2013 3439
= 3440 529
imp 3438 3441
imp 485 3442
all 3443
+ 546 540
= 3445 8
+ 55 540
+ 2026 3447
= 3448 217
imp 3446 3449
imp 534 3450
all 3451
all 3452
spec 2964 469 2965
spec 3453 54 3454
spec 3444 461 3455
spec 3436 0 3456
mp 485 3457 601
+ 478 468
= 3459 460
+ 496 490
= 3461 502
+ 610 609
= 3463 612
imp 3462 3464
imp 485 3465
+ 522 516
= 3467 8
+ 619 618
= 3469 529
imp 3468 3470
imp 485 3471
all 3472
+ 545 539
= 3474 8
+ 629 628
= 3476 217
imp 3475 3477
imp 534 3478
all 3479
all 3480
+ 2082 566
= 3482 217
imp 2081 3483
imp 534 3484
all 3485
all 3486
all 3487
spec 582 478 595
spec 3488 468 3489
spec 3481 54 3490
spec 3473 460 3491
spec 3466 8 3492
mp 485 3493 601
+ 477 467
= 3495 459
+ 495 489
= 3497 501
+ 681 680
= 3499 683
imp 3498 3500
imp 485 3501
+ 521 515
= 3503 8
+ 690 689
= 3505 529
imp 3504 3506
imp 485 3507
all 3508
+ 544 538
= 3510 8
+ 699 698
= 3512 217
imp 3511 3513
imp 534 3514
all 3515
all 3516
+ 2124 566
= 3518 217
imp 2123 3519
imp 534 3520
all 3521
all 3522
all 3523
spec 582 477 595
spec 3524 467 3525
spec 3517 54 3526
spec 3509 459 3527
spec 3502 20 3528
mp 485 3529 601
+ 476 466
= 3531 458
+ 494 488
= 3533 500
+ 727 726
= 3535 729
imp 3534 3536
imp 485 3537
+ 520 514
= 3539 8
+ 736 735
= 3541 529
imp 3540 3542
imp 485 3543
all 3544
+ 543 537
= 3546 8
+ 745 744
= 3548 217
imp 3547 3549
imp 534 3550
all 3551
all 3552
+ 2166 566
= 3554 217
imp 2165 3555
imp 534 3556
all 3557
all 3558
all 3559
spec 582 476 595
spec 3560 466 3561
spec 3553 54 3562
spec 3545 458 3563
spec 3538 96 3564
mp 485 3565 601
+ 475 465
= 3567 457
+ 493 487
= 3569 499
+ 773 772
= 3571 775
imp 3570 3572
imp 485 3573
+ 519 513
= 3575 8
+ 782 781
= 3577 529
imp 3576 3578
imp 485 3579
all 3580
+ 542 536
= 3582 8
+ 791 790
= 3584 217
imp 3583 3585
imp 534 3586
all 3587
all 3588
spec 2205 465 2206
spec 3589 54 3590
spec 3581 457 3591
spec 3574 111 3592
mp 485 3593 601
+ 54 455
= 3595 456
+ 817 816
= 3597 819
imp 3596 3598
imp 485 3599
= 3595 8
= 3597 529
imp 3601 3602
imp 485 3603
all 3604
= 3597 217
imp 3601 3606
imp 534 3607
all 3608
all 3609
spec 1640 455 1641
spec 3610 54 3611
spec 3605 456 3612
spec 3600 207 3613
mp 485 3614 601
= 3595 0
+ 0 54
= 196 3617
spec 18 54 262
spec 3618 455 3619
subst 3616 814 456 858 3620
mp 3596 3615 3621
mp 3568 3594 3622
mp 3532 3566 3623
mp 3496 3530 3624
mp 3460 3494 3625
mp 3429 3458 3626
= 377 3426
= 367 0
= 3424 2221
imp 3629 3630
imp 2220 3631
= 397 0
+ 54 397
= 3634 11
imp 3633 3635
imp 2225 3636
all 3637
spec 2237 377 2238
spec 3638 1986 3639
spec 3632 3426 3640
mp 2218 3641 2307
+ 450 1171
+ 55 3643
+ 3644 1176
+ 3643 1175
= 3646 469
+ 451 1180
+ 3648 1183
= 3649 491
+ 55 3648
+ 3651 1187
= 3652 3432
imp 3650 3653
imp 606 3654
+ 452 1192
+ 3656 1195
= 3657 8
+ 55 3656
+ 3659 1199
= 3660 529
imp 3658 3661
imp 606 3662
all 3663
+ 453 1205
+ 3665 1208
= 3666 8
+ 55 3665
+ 3668 1212
= 3669 217
imp 3667 3670
imp 625 3671
all 3672
all 3673
+ 454 1219
+ 3675 96
= 3676 8
+ 55 3675
+ 3678 639
= 3679 217
imp 3677 3680
imp 625 3681
all 3682
all 3683
all 3684
spec 655 3643 668
spec 3685 1175 3686
spec 3674 54 3687
spec 3664 469 3688
spec 3655 0 3689
mp 606 3690 674
+ 55 1180
+ 3692 1242
= 3693 609
imp 1240 3694
imp 606 3695
+ 55 1192
+ 3697 1250
= 3698 529
imp 1248 3699
imp 606 3700
all 3701
+ 55 1205
+ 3703 1259
= 3704 217
imp 1257 3705
imp 625 3706
all 3707
all 3708
+ 55 1219
+ 3710 639
= 3711 217
imp 1267 3712
imp 625 3713
all 3714
all 3715
all 3716
spec 655 1171 668
spec 3717 1174 3718
spec 3709 54 3719
spec 3702 468 3720
spec 3696 8 3721
mp 606 3722 674
mp 1238 3723 1317
mp 3647 3691 3724
= 376 3644
+ 450 3648
= 366 3727
+ 3727 0
= 367 3729
imp 274 3730
imp 3728 3731
= 396 8
= 397 11
imp 286 3734
imp 3733 3735
all 3736
= 422 8
+ 422 20
= 3739 11
imp 187 3740
imp 3738 3741
all 3742
all 3743
spec 194 376 262
spec 3744 20 3745
spec 3737 3644 3746
spec 3732 1176 3747
= 366 0
+ 472 466
+ 199 3750
+ 450 3751
+ 55 3752
+ 3753 1696
+ 3752 1695
= 3755 3643
+ 473 488
+ 472 3757
+ 451 3758
+ 3759 1705
= 3760 3648
+ 55 3759
+ 3762 1709
= 3763 3651
imp 3761 3764
imp 606 3765
+ 474 514
+ 473 3767
+ 452 3768
+ 3769 1719
= 3770 8
+ 55 3769
+ 3772 1723
= 3773 529
imp 3771 3774
imp 606 3775
all 3776
+ 492 537
+ 474 3778
+ 453 3779
+ 3780 1734
= 3781 8
+ 55 3780
+ 3783 1738
= 3784 217
imp 3782 3785
imp 625 3786
all 3787
all 3788
+ 518 559
+ 492 3790
+ 454 3791
+ 3792 96
= 3793 8
+ 55 3792
+ 3795 639
= 3796 217
imp 3794 3797
imp 625 3798
all 3799
all 3800
all 3801
spec 655 3752 668
spec 3802 1695 3803
spec 3789 54 3804
spec 3777 3643 3805
spec 3766 0 3806
mp 606 3807 674
+ 3751 1694
= 3809 1171
+ 3758 1704
= 3811 1180
+ 55 3758
+ 3813 1769
= 3814 3692
imp 3812 3815
imp 606 3816
+ 3768 1718
= 3818 8
+ 55 3768
+ 3820 1777
= 3821 529
imp 3819 3822
imp 606 3823
all 3824
+ 3779 1733
= 3826 8
+ 55 3779
+ 3828 1786
= 3829 217
imp 3827 3830
imp 625 3831
all 3832
all 3833
+ 3791 96
= 3835 8
+ 55 3791
+ 3837 639
= 3838 217
imp 3836 3839
imp 625 3840
all 3841
all 3842
all 3843
spec 655 3751 668
spec 3844 1694 3845
spec 3834 54 3846
spec 3825 1171 3847
spec 3817 8 3848
mp 606 3849 674
+ 3750 1693
= 3851 467
+ 3757 1703
= 3853 489
+ 51 3757
+ 3855 1814
= 3856 1282
imp 3854 3857
imp 908 3858
+ 3767 1717
= 3860 8
+ 51 3767
+ 3862 1822
= 3863 934
imp 3861 3864
imp 908 3865
all 3866
+ 3778 1732
= 3868 8
+ 51 3778
+ 3870 1831
= 3871 217
imp 3869 3872
imp 939 3873
all 3874
all 3875
+ 3790 96
= 3877 8
+ 51 3790
+ 3879 639
= 3880 217
imp 3878 3881
imp 939 3882
all 3883
all 3884
all 3885
spec 974 3750 975
spec 3886 1693 3887
spec 3876 1 3888
spec 3867 467 3889
spec 3859 20 3890
mp 908 3891 981
+ 51 488
+ 3893 1859
= 3894 726
imp 1060 3895
imp 485 3896
+ 51 514
+ 3898 1867
= 3899 529
imp 1067 3900
imp 485 3901
all 3902
+ 51 537
+ 3904 1876
= 3905 217
imp 1075 3906
imp 534 3907
all 3908
all 3909
+ 51 559
+ 3911 566
= 3912 217
imp 753 3913
imp 534 3914
all 3915
all 3916
all 3917
spec 582 466 595
spec 3918 899 3919
spec 3910 54 3920
spec 3903 466 3921
spec 3897 96 3922
mp 485 3923 601
mp 1058 3924 1141
mp 3852 3892 3925
mp 3810 3850 3926
mp 3756 3808 3927
= 375 3753
+ 450 3759
= 365 3930
+ 3930 0
= 366 3932
imp 286 3933
imp 3931 3934
= 395 8
= 396 11
imp 1967 3937
imp 3936 3938
all 3939
= 421 8
+ 421 20
= 3942 11
imp 187 3943
imp 3941 3944
all 3945
all 3946
spec 194 375 262
spec 3947 96 3948
spec 3940 3753 3949
spec 3935 1696 3950
= 365 0
+ 450 1353
+ 55 3953
+ 3954 1692
+ 3953 1691
= 3956 3752
+ 451 1366
+ 3958 1702
= 3959 3759
+ 55 3958
+ 3961 1708
= 3962 3762
imp 3960 3963
imp 606 3964
+ 452 1383
+ 3966 1716
= 3967 8
+ 55 3966
+ 3969 1722
= 3970 529
imp 3968 3971
imp 606 3972
all 3973
+ 453 1401
+ 3975 1731
= 3976 8
+ 55 3975
+ 3978 1737
= 3979 217
imp 3977 3980
imp 625 3981
all 3982
all 3983
+ 557 54
+ 541 3985
+ 518 3986
+ 492 3987
+ 454 3988
+ 3989 96
= 3990 8
+ 55 3989
+ 3992 639
= 3993 217
imp 3991 3994
imp 625 3995
all 3996
all 3997
all 3998
spec 655 3953 668
spec 3999 1691 4000
spec 3984 54 4001
spec 3974 3752 4002
spec 3965 0 4003
mp 606 4004 674
+ 1353 1690
= 4006 3751
+ 1366 1701
= 4008 3758
+ 55 1366
+ 4010 1768
= 4011 3813
imp 4009 4012
imp 606 4013
+ 1383 1715
= 4015 8
+ 55 1383
+ 4017 1776
= 4018 529
imp 4016 4019
imp 606 4020
all 4021
+ 1401 1730
= 4023 8
+ 55 1401
+ 4025 1785
= 4026 217
imp 4024 4027
imp 625 4028
all 4029
all 4030
+ 3988 96
= 4032 8
+ 55 3988
+ 4034 639
= 4035 217
imp 4033 4036
imp 625 4037
all 4038
all 4039
all 4040
spec 655 1353 668
spec 4041 1690 4042
spec 4031 54 4043
spec 4022 3751 4044
spec 4014 8 4045
mp 606 4046 674
+ 1352 1689
= 4048 3750
+ 1365 1700
= 4050 3757
+ 1485 1813
= 4052 3855
imp 4051 4053
imp 908 4054
+ 1382 1714
= 4056 8
+ 1493 1821
= 4058 934
imp 4057 4059
imp 908 4060
all 4061
+ 1400 1729
= 4063 8
+ 1502 1830
= 4065 217
imp 4064 4066
imp 939 4067
all 4068
all 4069
+ 3987 96
= 4071 8
+ 51 3987
+ 4073 639
= 4074 217
imp 4072 4075
imp 939 4076
all 4077
all 4078
all 4079
spec 974 1352 975
spec 4080 1689 4081
spec 4070 1 4082
spec 4062 3750 4083
spec 4055 20 4084
mp 908 4085 981
+ 1351 1345
= 4087 466
+ 1364 1359
= 4089 488
+ 1530 1858
= 4091 3893
imp 4090 4092
imp 908 4093
+ 1381 1376
= 4095 8
+ 1538 1866
= 4097 934
imp 4096 4098
imp 908 4099
all 4100
+ 1399 1394
= 4102 8
+ 1547 1875
= 4104 217
imp 4103 4105
imp 939 4106
all 4107
all 4108
+ 3986 96
= 4110 8
+ 51 3986
+ 4112 639
= 4113 217
imp 4111 4114
imp 939 4115
all 4116
all 4117
all 4118
spec 974 1351 975
spec 4119 1345 4120
spec 4109 1 4121
spec 4101 466 4122
spec 4094 96 4123
mp 908 4124 981
+ 1350 475
= 4126 465
+ 1363 493
= 4128 487
+ 1575 1574
= 4130 772
imp 4129 4131
imp 485 4132
+ 1380 519
= 4134 8
+ 1583 1582
= 4136 529
imp 4135 4137
imp 485 4138
all 4139
+ 1398 542
= 4141 8
+ 1592 1591
= 4143 217
imp 4142 4144
imp 534 4145
all 4146
all 4147
+ 3985 96
= 4149 8
+ 51 3985
+ 4151 566
= 4152 217
imp 4150 4153
imp 534 4154
all 4155
all 4156
all 4157
spec 582 1350 595
spec 4158 475 4159
spec 4148 54 4160
spec 4140 465 4161
spec 4133 111 4162
mp 485 4163 601
+ 1617 817
= 4165 816
imp 1616 4166
imp 606 4167
= 4165 529
imp 1622 4169
imp 606 4170
all 4171
= 4165 217
imp 1622 4173
imp 625 4174
all 4175
all 4176
+ 1617 639
= 4178 217
imp 1633 4179
imp 625 4180
all 4181
all 4182
all 4183
spec 655 54 668
spec 4184 54 4185
spec 4177 54 4186
spec 4172 455 4187
spec 4168 207 4188
mp 606 4189 674
mp 1616 4190 1655
mp 4127 4164 4191
mp 4088 4125 4192
mp 4049 4086 4193
mp 4007 4047 4194
mp 3957 4005 4195
= 374 3954
+ 450 3958
= 364 4198
+ 4198 0
= 365 4200
imp 1983 4201
imp 4199 4202
= 394 8
= 395 11
imp 1666 4205
imp 4204 4206
all 4207
= 420 8
+ 420 20
= 4210 11
imp 187 4211
imp 4209 4212
all 4213
all 4214
spec 194 374 262
spec 4215 244 4216
spec 4208 3954 4217
spec 4203 1692 4218
= 364 0
+ 450 478
+ 55 4221
+ 2494 4222
+ 2493 4221
= 4224 3953
+ 451 496
+ 2502 4226
= 4227 3958
+ 55 4226
+ 2505 4229
= 4230 3961
imp 4228 4231
imp 485 4232
+ 452 522
+ 2514 4234
= 4235 8
+ 55 4234
+ 2517 4237
= 4238 529
imp 4236 4239
imp 485 4240
all 4241
+ 453 545
+ 2527 4243
= 4244 8
+ 55 4243
+ 2530 4246
= 4247 217
imp 4245 4248
imp 534 4249
all 4250
all 4251
+ 557 1
+ 541 4253
+ 518 4254
+ 492 4255
+ 474 4256
+ 4257 96
= 4258 8
+ 51 4257
+ 4260 566
= 4261 217
imp 4259 4262
imp 534 4263
all 4264
all 4265
all 4266
spec 582 2493 595
spec 4267 4221 4268
spec 4252 54 4269
spec 4242 3953 4270
spec 4233 0 4271
mp 485 4272 601
+ 2492 478
= 4274 1353
+ 2501 496
= 4276 1366
+ 55 496
+ 2546 4278
= 4279 4010
imp 4277 4280
imp 485 4281
+ 2513 522
= 4283 8
+ 55 522
+ 2553 4285
= 4286 529
imp 4284 4287
imp 485 4288
all 4289
+ 2526 545
= 4291 8
+ 55 545
+ 2561 4293
= 4294 217
imp 4292 4295
imp 534 4296
all 4297
all 4298
+ 4256 96
= 4300 8
+ 51 4256
+ 4302 566
= 4303 217
imp 4301 4304
imp 534 4305
all 4306
all 4307
all 4308
spec 582 2492 595
spec 4309 478 4310
spec 4299 54 4311
spec 4290 1353 4312
spec 4282 8 4313
mp 485 4314 601
+ 2491 477
= 4316 1352
+ 2500 495
= 4318 1365
+ 2577 681
= 4320 1485
imp 4319 4321
imp 908 4322
+ 2512 521
= 4324 8
+ 2584 690
= 4326 934
imp 4325 4327
imp 908 4328
all 4329
+ 2525 544
= 4331 8
+ 2592 699
= 4333 217
imp 4332 4334
imp 939 4335
all 4336
all 4337
+ 4255 96
= 4339 8
+ 51 4255
+ 4341 639
= 4342 217
imp 4340 4343
imp 939 4344
all 4345
all 4346
all 4347
spec 974 2491 975
spec 4348 477 4349
spec 4338 1 4350
spec 4330 1352 4351
spec 4323 20 4352
mp 908 4353 981
+ 2490 476
= 4355 1351
+ 2499 494
= 4357 1364
+ 2608 727
= 4359 1530
imp 4358 4360
imp 908 4361
+ 2511 520
= 4363 8
+ 2615 736
= 4365 934
imp 4364 4366
imp 908 4367
all 4368
+ 2524 543
= 4370 8
+ 2623 745
= 4372 217
imp 4371 4373
imp 939 4374
all 4375
all 4376
+ 4254 96
= 4378 8
+ 51 4254
+ 4380 639
= 4381 217
imp 4379 4382
imp 939 4383
all 4384
all 4385
all 4386
spec 974 2490 975
spec 4387 476 4388
spec 4377 1 4389
spec 4369 1351 4390
spec 4362 96 4391
mp 908 4392 981
+ 2489 475
= 4394 1350
+ 2498 493
= 4396 1363
+ 2639 773
= 4398 1575
imp 4397 4399
imp 908 4400
+ 2510 519
= 4402 8
+ 2646 782
= 4404 934
imp 4403 4405
imp 908 4406
all 4407
+ 2523 542
= 4409 8
+ 2654 791
= 4411 217
imp 4410 4412
imp 939 4413
all 4414
all 4415
+ 4253 96
= 4417 8
+ 51 4253
+ 4419 639
= 4420 217
imp 4418 4421
imp 939 4422
all 4423
all 4424
all 4425
spec 974 2489 975
spec 4426 475 4427
spec 4416 1 4428
spec 4408 1350 4429
spec 4401 111 4430
mp 908 4431 981
+ 2674 817
= 4433 1617
imp 485 4434
imp 606 4435
= 484 8
= 4433 529
imp 4437 4438
imp 606 4439
all 4440
= 4433 217
imp 4437 4442
imp 625 4443
all 4444
all 4445
= 2409 8
+ 2674 639
= 4448 217
imp 4447 4449
imp 625 4450
all 4451
all 4452
all 4453
spec 655 1 668
spec 4454 54 4455
spec 4446 54 4456
spec 4441 54 4457
spec 4436 207 4458
mp 606 4459 674
mp 485 4460 601
mp 4395 4432 4461
mp 4356 4393 4462
mp 4317 4354 4463
mp 4275 4315 4464
mp 4225 4273 4465
= 10 4222
= 206 2713
= 363 0
+ 2713 0
= 364 4470
imp 4469 4471
imp 4468 4472
= 246 8
= 393 0
= 394 11
imp 4475 4476
imp 4474 4477
all 4478
= 268 8
+ 268 20
= 4481 11
imp 187 4482
imp 4480 4483
all 4484
all 4485
spec 194 207 262
spec 4486 10 4487
spec 4479 2494 4488
spec 4473 4222 4489
mp 2699 4490 2796
+ 51 4221
+ 4492 2927
+ 4221 2926
= 4494 4221
+ 4226 2931
= 4496 4226
+ 51 4226
+ 4498 2934
= 4499 4229
imp 4497 4500
imp 485 4501
+ 4234 2939
= 4503 8
+ 51 4234
+ 4505 2942
= 4506 529
imp 4504 4507
imp 485 4508
all 4509
+ 4243 2948
= 4511 8
+ 51 4243
+ 4513 2951
= 4514 217
imp 4512 4515
imp 534 4516
all 4517
all 4518
+ 454 2036
+ 4520 96
= 4521 8
+ 51 4520
+ 4523 566
= 4524 217
imp 4522 4525
imp 534 4526
all 4527
all 4528
all 4529
spec 582 4221 595
spec 4530 2926 4531
spec 4519 54 4532
spec 4510 4221 4533
spec 4502 0 4534
mp 485 4535 601
+ 4278 2975
= 4537 4278
imp 2974 4538
imp 606 4539
+ 4285 2982
= 4541 529
imp 2981 4542
imp 606 4543
all 4544
+ 4293 2990
= 4546 217
imp 2989 4547
imp 625 4548
all 4549
all 4550
+ 55 2036
+ 4552 639
= 4553 217
imp 2081 4554
imp 625 4555
all 4556
all 4557
all 4558
spec 655 478 668
spec 4559 901 4560
spec 4551 54 4561
spec 4545 478 4562
spec 4540 8 4563
mp 606 4564 674
mp 2972 4565 3080
mp 4495 4536 4566
= 9 4492
+ 471 4226
= 130 4569
+ 4569 0
= 363 4571
imp 88 4572
imp 4570 4573
= 258 8
= 393 11
imp 187 4576
imp 4575 4577
all 4578
= 244 8
+ 244 20
= 4581 11
imp 187 4582
imp 4580 4583
all 4584
all 4585
spec 194 9 262
spec 4586 0 4587
spec 4579 4492 4588
spec 4574 2927 4589
= 2232 0
+ 1986 903
+ 479 902
= 4593 4221
+ 497 914
= 4595 4226
+ 2001 918
= 4597 4498
imp 4596 4598
imp 908 4599
+ 523 928
= 4601 8
+ 2013 932
= 4603 934
imp 4602 4604
imp 908 4605
all 4606
+ 546 945
= 4608 8
+ 2026 949
= 4610 217
imp 4609 4611
imp 939 4612
all 4613
all 4614
spec 2047 902 2048
spec 4615 1 4616
spec 4607 4221 4617
spec 4600 0 4618
mp 908 4619 981
+ 610 988
= 4621 4278
imp 2974 4622
imp 485 4623
+ 619 996
= 4625 529
imp 2981 4626
imp 485 4627
all 4628
+ 629 1005
= 4630 217
imp 2989 4631
imp 534 4632
all 4633
all 4634
spec 3488 901 3489
spec 4635 54 4636
spec 4629 478 4637
spec 4624 8 4638
mp 485 4639 601
mp 2972 4640 3080
mp 4594 4620 4641
= 2232 2221
imp 187 4643
imp 2220 4644
= 1632 11
imp 274 4646
imp 2225 4647
all 4648
spec 2237 8 2238
spec 4649 1986 4650
spec 4645 903 4651
mp 2218 4652 2307
mp 1146 4653 2920
subst 4591 4592 4492 4642 4654
spec 197 8 262
subst 875 2924 4492 4655 4656
mp 4568 4590 4657
mp 3083 4658 3123
subst 4469 4493 4222 4567 4659
mp 4467 4491 4660
subst 4220 4223 3954 4466 4661
mp 4197 4219 4662
mp 1959 4663 2404
subst 3952 3955 3753 4196 4664
mp 3929 3951 4665
mp 1958 4666 2484
subst 3749 3754 3644 3928 4667
mp 3726 3748 4668
mp 1320 4669 2867
subst 3629 3645 3426 3725 4670
mp 3628 3642 4671
subst 3425 3427 462 3627 4672
spec 197 377 262
subst 3422 3423 462 4673 4674
mp 3397 3421 4675
= 1 2926
= 1 2244
imp 3400 4678
spec 203 1 2247
spec 4679 2926 4680
= 1 901
= 1 200
imp 3400 4683
spec 2256 1 2257
spec 4684 901 4685
= 1 900
= 1 2253
imp 3400 4688
spec 2266 1 2267
spec 4689 900 4690
= 1 899
= 1 2263
imp 3400 4693
spec 2276 1 2277
spec 4694 899 4695
= 1 898
= 1 2273
imp 3400 4698
spec 2286 1 2287
spec 4699 898 4700
= 1 1
= 1 2283
imp 3400 4703
spec 2296 1 2297
spec 4704 1 4705
refl 1
law 4707
mp 4702 4706 4708
mp 4697 4701 4709
mp 4692 4696 4710
mp 4687 4691 4711
mp 4682 4686 4712
mp 4677 4681 4713
mp 3396 4676 4714
subst 449 3134 462 3395 4715
subst 449 462 440 3132 4716
mp 446 447 4717
intro 4718
mp 392 444 4719
+ 382 0
= 4721 366
imp 4722 83
all 4723
imp 4724 83
+ 403 0
= 4726 396
imp 4727 83
all 4728
imp 4729 83
+ 396 8
= 409 4731
imp 4732 83
all 4733
imp 4734 83
imp 166 4735
imp 4730 4736
+ 883 0
= 4738 422
imp 4739 83
all 4740
imp 4741 83
+ 885 0
+ 422 8
= 4743 4744
imp 4745 83
all 4746
imp 4747 83
imp 92 4748
imp 4742 4749
all 4750
+ 270 246
+ 4752 282
+ 4753 206
+ 4754 207
+ 4755 0
= 4756 96
imp 4757 83
all 4758
imp 4759 83
+ 4755 20
+ 4761 0
= 4762 119
imp 4763 83
all 4764
imp 4765 83
imp 92 4766
imp 4760 4767
all 4768
all 4769
spec 128 439 262
spec 4770 376 4771
spec 4751 147 4772
spec 4737 20 4773
= 28 111
imp 4775 83
all 4776
imp 4777 83
+ 381 0
= 4779 365
imp 4780 83
all 4781
imp 4782 83
+ 402 0
= 4784 395
imp 4785 83
all 4786
imp 4787 83
+ 395 8
= 4726 4789
imp 4790 83
all 4791
imp 4792 83
imp 105 4793
imp 4788 4794
+ 882 0
= 4796 421
imp 4797 83
all 4798
imp 4799 83
+ 1160 0
+ 421 8
= 4801 4802
imp 4803 83
all 4804
imp 4805 83
imp 92 4806
imp 4800 4807
all 4808
+ 4754 0
= 4810 96
imp 4811 83
all 4812
imp 4813 83
+ 4754 20
+ 4815 0
= 4816 119
imp 4817 83
all 4818
imp 4819 83
imp 92 4820
imp 4814 4821
all 4822
all 4823
spec 128 438 262
spec 4824 375 4825
spec 4809 8 4826
spec 4795 96 4827
= 97 241
imp 4829 83
all 4830
imp 4831 83
+ 380 0
= 4833 364
imp 4834 83
all 4835
imp 4836 83
+ 401 0
= 4838 394
imp 4839 83
all 4840
imp 4841 83
+ 394 8
= 4784 4843
imp 4844 83
all 4845
imp 4846 83
imp 347 4847
imp 4842 4848
+ 881 0
= 4850 420
imp 4851 83
all 4852
imp 4853 83
+ 1334 0
+ 420 8
= 4855 4856
imp 4857 83
all 4858
imp 4859 83
imp 92 4860
imp 4854 4861
all 4862
+ 4753 0
= 4864 96
imp 4865 83
all 4866
imp 4867 83
+ 4753 20
+ 4869 0
= 4870 119
imp 4871 83
all 4872
imp 4873 83
imp 92 4874
imp 4868 4875
all 4876
all 4877
spec 128 437 262
spec 4878 374 4879
spec 4863 20 4880
spec 4849 244 4881
= 229 363
imp 4883 83
all 4884
imp 4885 83
+ 379 0
= 4887 206
imp 4888 83
all 4889
imp 4890 83
+ 400 0
= 4892 246
imp 4893 83
all 4894
imp 4895 83
+ 263 0
= 4897 8
imp 4898 83
all 4899
imp 4900 83
+ 246 8
= 4838 4902
imp 4903 83
all 4904
imp 4905 83
imp 4901 4906
imp 4896 4907
+ 880 0
= 4909 268
imp 4910 83
all 4911
imp 4912 83
+ 1678 0
+ 268 8
= 4914 4915
imp 4916 83
all 4917
imp 4918 83
imp 92 4919
imp 4913 4920
all 4921
+ 4752 0
= 4923 96
imp 4924 83
all 4925
imp 4926 83
+ 4752 20
+ 4928 0
= 4929 119
imp 4930 83
all 4931
imp 4932 83
imp 92 4933
imp 4927 4934
all 4935
all 4936
spec 128 318 262
spec 4937 207 4938
spec 4922 241 4939
spec 4908 10 4940
= 4892 8
imp 4942 83
all 4943
imp 4944 83
imp 1688 4945
spec 94 318 262
spec 4946 207 4947
mp 331 4948 262
mp 4891 4941 4949
= 241 10
imp 1666 4901
spec 94 241 262
spec 4952 10 4953
= 0 363
refl 10
law 4956
subst 4955 10 241 262 4957
mp 4951 4954 4958
mp 4886 4950 4959
mp 4837 4882 4960
imp 274 347
spec 94 20 262
spec 4962 244 4963
mp 323 4964 262
mp 4832 4961 4965
mp 4783 4828 4966
imp 187 105
spec 94 8 262
spec 4968 96 4969
mp 251 4970 262
mp 4778 4967 4971
mp 4725 4774 4972
mp 359 4973 262
mp 388 4720 4974
mp 373 378 4975
intro 4976
mp 360 362 4977
mp 105 355 4978
+ 258 0
= 4980 8
imp 4981 83
all 4982
imp 4983 83
imp 4984 83
= 245 8
imp 4986 83
all 4987
imp 4988 83
imp 4989 83
imp 4990 351
spec 184 20 262
spec 4991 0 4992
+ 382 8
s 4994
+ 4995 0
= 4996 4994
imp 4997 83
all 4998
imp 4999 83
+ 439 0
spec 143 5001 262
+ 366 258
+ 5003 0
= 5004 4994
imp 5005 83
all 5006
imp 5007 83
= 4996 5003
imp 5009 83
all 5010
imp 5011 83
+ 403 20
s 5013
+ 5014 0
+ 396 244
= 5015 5016
imp 5017 83
all 5018
imp 5019 83
+ 5016 0
= 5021 8
imp 5022 83
all 5023
imp 5024 83
= 5015 8
imp 5026 83
all 5027
imp 5028 83
imp 5025 5029
imp 5020 5030
+ 883 96
s 5032
+ 5033 0
= 5034 20
imp 5035 83
all 5036
imp 5037 83
= 5034 8
imp 5039 83
all 5040
imp 5041 83
imp 92 5042
imp 5038 5043
all 5044
+ 376 130
s 5001
spec 109 5047 262
spec 5045 5046 5048
spec 5031 5001 5049
+ 5047 1
= 5051 5046
spec 5010 1 262
+ 4995 1
= 5054 0
= 0 5003
= 5003 0
+ 451 477
+ 471 5058
+ 51 5059
+ 3644 5060
+ 3643 5059
= 5062 461
+ 452 495
+ 199 5064
+ 3648 5065
= 5066 503
+ 51 5065
+ 3651 5068
= 5069 508
imp 5067 5070
imp 606 5071
+ 453 521
+ 472 5073
+ 3656 5074
= 5075 8
+ 51 5074
+ 3659 5077
= 5078 529
imp 5076 5079
imp 606 5080
all 5081
+ 454 544
+ 473 5083
+ 3665 5084
= 5085 8
+ 51 5084
+ 3668 5087
= 5088 217
imp 5086 5089
imp 625 5090
all 5091
all 5092
spec 3685 5059 3686
spec 5093 54 5094
spec 5082 461 5095
spec 5072 0 5096
mp 606 5097 674
+ 1171 5058
= 5099 460
+ 1180 5064
= 5101 502
+ 51 5064
+ 3692 5103
= 5104 612
imp 5102 5105
imp 606 5106
+ 1192 5073
= 5108 8
+ 51 5073
+ 3697 5110
= 5111 529
imp 5109 5112
imp 606 5113
all 5114
+ 1205 5083
= 5116 8
+ 51 5083
+ 3703 5118
= 5119 217
imp 5117 5120
imp 625 5121
all 5122
all 5123
spec 3717 5058 3718
spec 5124 54 5125
spec 5115 460 5126
spec 5107 8 5127
mp 606 5128 674
+ 55 495
+ 1282 5130
= 5131 683
imp 679 5132
imp 485 5133
+ 55 521
+ 1288 5135
= 5136 529
imp 688 5137
imp 485 5138
all 5139
+ 55 544
+ 1295 5141
= 5142 217
imp 697 5143
imp 534 5144
all 5145
all 5146
spec 1310 477 1311
spec 5147 54 5148
spec 5140 459 5149
spec 5134 20 5150
mp 485 5151 601
mp 677 5152 861
mp 5100 5129 5153
mp 5063 5098 5154
= 130 5060
= 258 0
= 5003 3729
imp 5157 5158
imp 3728 5159
= 244 0
= 5016 11
imp 5161 5162
imp 3733 5163
all 5164
spec 3744 130 3745
spec 5165 3644 5166
spec 5160 5060 5167
mp 3726 5168 4668
= 1632 0
+ 1986 1176
+ 479 1175
= 5172 5059
+ 497 1183
= 5174 5065
+ 2001 1187
= 5176 5068
imp 5175 5177
imp 908 5178
+ 523 1195
= 5180 8
+ 2013 1199
= 5182 934
imp 5181 5183
imp 908 5184
all 5185
+ 546 1208
= 5187 8
+ 2026 1212
= 5189 217
imp 5188 5190
imp 939 5191
all 5192
all 5193
spec 2047 1175 2048
spec 5194 1 5195
spec 5186 5059 5196
spec 5179 0 5197
mp 908 5198 981
+ 478 1174
= 5200 5058
+ 496 1182
= 5202 5064
+ 610 1242
= 5204 5103
imp 5203 5205
imp 908 5206
+ 522 1194
= 5208 8
+ 619 1250
= 5210 934
imp 5209 5211
imp 908 5212
all 5213
+ 545 1207
= 5215 8
+ 629 1259
= 5217 217
imp 5216 5218
imp 939 5219
all 5220
all 5221
spec 2089 1174 2090
spec 5222 1 5223
spec 5214 5058 5224
spec 5207 8 5225
mp 908 5226 981
+ 681 1283
= 5228 5130
imp 3005 5229
imp 485 5230
+ 690 1289
= 5232 529
imp 3011 5233
imp 485 5234
all 5235
+ 699 1296
= 5237 217
imp 3018 5238
imp 534 5239
all 5240
all 5241
spec 3524 900 3525
spec 5242 54 5243
spec 5236 477 5244
spec 5231 20 5245
mp 485 5246 601
mp 3003 5247 3079
mp 5201 5227 5248
mp 5173 5199 5249
= 1632 2221
imp 274 5251
imp 2220 5252
= 1984 11
imp 286 5254
imp 2225 5255
all 5256
spec 2237 20 2238
spec 5257 1986 5258
spec 5253 1176 5259
mp 2218 5260 2307
mp 1320 5261 2867
subst 5170 5171 5060 5250 5262
spec 197 20 262
subst 5157 2232 5060 5263 5264
mp 5156 5169 5265
subst 5057 5061 462 5155 5266
refl 5046
law 5268
subst 5056 5046 462 5267 5269
= 5047 462
= 4995 3398
= 5054 3401
imp 3400 5273
imp 5272 5274
= 5014 8
+ 5014 1
= 5277 11
imp 3400 5278
imp 5276 5279
all 5280
= 5033 8
+ 5033 20
= 5283 11
imp 187 5284
imp 5282 5285
all 5286
all 5287
spec 194 5047 262
spec 5288 1 5289
spec 5281 462 5290
spec 5275 3133 5291
= 4995 0
+ 54 5001
+ 54 4994
= 5295 0
= 5001 3426
= 4994 0
= 5295 2221
imp 5298 5299
imp 2220 5300
= 5013 0
+ 54 5013
= 5303 11
imp 5302 5304
imp 2225 5305
all 5306
spec 2237 5001 2238
spec 5307 1986 5308
spec 5301 3426 5309
mp 2218 5310 2307
+ 470 2927
+ 469 2926
= 5313 469
+ 491 2931
= 5315 491
+ 505 2934
= 5317 3432
imp 5316 5318
imp 485 5319
+ 517 2939
= 5321 8
+ 526 2942
= 5323 529
imp 5322 5324
imp 485 5325
all 5326
+ 540 2948
= 5328 8
+ 549 2951
= 5330 217
imp 5329 5331
imp 534 5332
all 5333
all 5334
spec 573 2926 596
spec 5335 54 5336
spec 5327 469 5337
spec 5320 0 5338
mp 485 5339 601
+ 609 2975
= 5341 609
imp 986 5342
imp 606 5343
+ 618 2982
= 5345 529
imp 994 5346
imp 606 5347
all 5348
+ 628 2990
= 5350 217
imp 1003 5351
imp 625 5352
all 5353
all 5354
spec 646 901 669
spec 5355 54 5356
spec 5349 468 5357
spec 5344 8 5358
mp 606 5359 674
mp 984 5360 1143
mp 5314 5340 5361
= 4994 870
imp 88 5363
imp 868 5364
= 5013 11
imp 187 5366
imp 874 5367
all 5368
spec 890 0 891
spec 5369 470 5370
spec 5365 2927 5371
mp 866 5372 2922
mp 3083 5373 3123
subst 5298 5312 3426 5362 5374
mp 5297 5311 5375
subst 5296 3427 462 3627 5376
spec 197 5001 262
subst 5293 5294 462 5377 5378
mp 5271 5292 5379
mp 3396 5380 4714
subst 5055 3134 462 3395 5381
subst 5055 462 5046 5270 5382
mp 5052 5053 5383
intro 5384
mp 5012 5050 5385
+ 366 0
= 5387 382
imp 5388 83
all 5389
imp 5390 83
+ 396 0
= 5392 403
imp 5393 83
all 5394
imp 5395 83
+ 403 8
= 5021 5397
imp 5398 83
all 5399
imp 5400 83
imp 4989 5401
imp 5396 5402
+ 422 0
= 5404 883
imp 5405 83
all 5406
imp 5407 83
+ 3739 0
+ 883 8
= 5409 5410
imp 5411 83
all 5412
imp 5413 83
imp 92 5414
imp 5408 5415
all 5416
+ 280 379
+ 5418 270
+ 5419 246
+ 5420 0
= 5421 96
imp 5422 83
all 5423
imp 5424 83
+ 5420 20
+ 5426 0
= 5427 119
imp 5428 83
all 5429
imp 5430 83
imp 92 5431
imp 5425 5432
all 5433
all 5434
spec 128 376 262
spec 5435 439 5436
spec 5417 130 5437
spec 5403 0 5438
= 112 20
imp 5440 83
all 5441
imp 5442 83
+ 365 0
= 5444 381
imp 5445 83
all 5446
imp 5447 83
+ 395 0
= 5449 402
imp 5450 83
all 5451
imp 5452 83
= 236 8
imp 5454 83
all 5455
imp 5456 83
+ 402 8
= 5392 5458
imp 5459 83
all 5460
imp 5461 83
imp 5457 5462
imp 5453 5463
+ 421 0
= 5465 882
imp 5466 83
all 5467
imp 5468 83
+ 3942 0
+ 882 8
= 5470 5471
imp 5472 83
all 5473
imp 5474 83
imp 92 5475
imp 5469 5476
all 5477
+ 5419 0
= 5479 96
imp 5480 83
all 5481
imp 5482 83
+ 5419 20
+ 5484 0
= 5485 119
imp 5486 83
all 5487
imp 5488 83
imp 92 5489
imp 5483 5490
all 5491
all 5492
spec 128 375 262
spec 5493 438 5494
spec 5478 96 5495
spec 5464 8 5496
+ 241 0
= 5498 96
imp 5499 83
all 5500
imp 5501 83
+ 364 0
= 5503 380
imp 5504 83
all 5505
imp 5506 83
+ 394 0
= 5508 401
imp 5509 83
all 5510
imp 5511 83
= 229 8
imp 5513 83
all 5514
imp 5515 83
+ 401 8
= 5449 5517
imp 5518 83
all 5519
imp 5520 83
imp 5516 5521
imp 5512 5522
+ 420 0
= 5524 881
imp 5525 83
all 5526
imp 5527 83
+ 4210 0
+ 881 8
= 5529 5530
imp 5531 83
all 5532
imp 5533 83
imp 92 5534
imp 5528 5535
all 5536
+ 5418 0
= 5538 96
imp 5539 83
all 5540
imp 5541 83
+ 5418 20
+ 5543 0
= 5544 119
imp 5545 83
all 5546
imp 5547 83
imp 92 5548
imp 5542 5549
all 5550
all 5551
spec 128 374 262
spec 5552 437 5553
spec 5537 244 5554
spec 5523 20 5555
+ 363 0
= 5557 228
imp 5558 83
all 5559
imp 5560 83
+ 206 0
= 5562 379
imp 5563 83
all 5564
imp 5565 83
= 253 400
imp 5567 83
all 5568
imp 5569 83
+ 393 0
= 5571 8
imp 5572 83
all 5573
imp 5574 83
+ 400 8
= 5508 5576
imp 5577 83
all 5578
imp 5579 83
imp 5575 5580
imp 5570 5581
+ 268 0
= 5583 880
imp 5584 83
all 5585
imp 5586 83
+ 4481 0
+ 880 8
= 5588 5589
imp 5590 83
all 5591
imp 5592 83
imp 92 5593
imp 5587 5594
all 5595
+ 280 0
= 5597 96
imp 5598 83
all 5599
imp 5600 83
+ 280 20
+ 5602 0
= 5603 119
imp 5604 83
all 5605
imp 5606 83
imp 92 5607
imp 5601 5608
all 5609
all 5610
spec 128 207 262
spec 5611 318 5612
spec 5596 10 5613
spec 5582 241 5614
= 207 318
= 253 8
imp 5617 83
all 5618
imp 5619 83
imp 2226 5620
spec 94 207 262
spec 5621 318 5622
= 0 379
refl 318
law 5625
subst 5624 318 207 262 5626
mp 5616 5623 5627
mp 5566 5615 5628
imp 4469 5575
spec 94 10 262
spec 5630 241 5631
mp 332 5632 262
mp 5561 5629 5633
mp 5507 5556 5634
= 244 20
imp 1983 5516
spec 94 244 262
spec 5637 20 5638
= 0 96
refl 20
law 5641
subst 5640 20 244 262 5642
mp 5636 5639 5643
mp 5502 5635 5644
mp 5448 5497 5645
imp 286 5457
spec 94 96 262
spec 5647 8 5648
= 0 20
refl 8
law 5651
subst 5650 8 96 262 5652
mp 186 5649 5653
mp 5443 5646 5654
mp 5391 5439 5655
mp 4984 5656 262
mp 5008 5386 5657
mp 5000 5002 5658
intro 5659
mp 4985 4993 5660
mp 343 4979 5661
intro 5662
intro 5663
intro 5664
intro 5665
gen 5666
gen 5667
gen 5668
gen 5669
gen 5670
gen 5671
spec 339 246 5672
spec 330 207 5673
spec 317 96 5674
spec 304 20 5675
spec 291 8 5676
spec 278 0 5677
mp 266 5678 262
mp 264 5679 262
mp 242 5680 262
mp 251 5681 262
intro 5682
= 267 263
= 279 270
= 229 268
= 5562 246
imp 5687 83
all 5688
imp 5689 83
= 10 268
imp 5691 83
all 5692
imp 5693 83
imp 5690 5694
imp 5686 5695
imp 5685 5696
+ 270 8
= 5698 282
= 4897 280
= 28 268
imp 5701 83
all 5702
imp 5703 83
= 10 280
imp 5705 83
all 5706
imp 5707 83
imp 5704 5708
imp 5700 5709
imp 5699 5710
all 5711
+ 282 8
= 5713 295
= 131 293
= 28 96
imp 5716 83
all 5717
imp 5718 83
= 10 293
imp 5720 83
all 5721
imp 5722 83
imp 5719 5723
imp 5715 5724
imp 5714 5725
all 5726
all 5727
+ 258 8
= 5729 308
= 131 306
= 10 111
imp 5732 83
all 5733
imp 5734 83
imp 5719 5735
imp 5731 5736
imp 5730 5737
all 5738
all 5739
all 5740
= 5729 244
= 131 111
imp 5743 5736
imp 5742 5744
all 5745
all 5746
all 5747
all 5748
imp 347 83
imp 5457 83
= 10 207
imp 5752 83
all 5753
imp 5754 83
imp 5751 5755
spec 180 96 262
spec 5756 0 5757
+ 4581 207
+ 5759 96
+ 5760 8
s 5761
+ 5762 0
= 5763 5761
imp 5764 83
all 5765
imp 5766 83
+ 5729 111
+ 5768 20
+ 5769 0
spec 143 5770 262
+ 241 5729
+ 5772 20
+ 5773 111
+ 5774 0
= 5775 5761
imp 5776 83
all 5777
imp 5778 83
= 5763 5774
imp 5780 83
all 5781
imp 5782 83
+ 265 206
+ 5784 111
+ 5785 20
s 5786
+ 5787 0
+ 228 4581
+ 5789 96
+ 5790 207
= 5788 5791
imp 5792 83
all 5793
imp 5794 83
+ 5791 0
= 5796 8
imp 5797 83
all 5798
imp 5799 83
= 5788 8
imp 5801 83
all 5802
imp 5803 83
imp 5800 5804
imp 5795 5805
+ 267 246
+ 5807 207
+ 5808 96
s 5809
+ 5810 0
= 5811 20
imp 5812 83
all 5813
imp 5814 83
= 5811 8
imp 5816 83
all 5817
imp 5818 83
imp 92 5819
imp 5815 5820
all 5821
+ 244 131
+ 5823 8
+ 5824 96
s 5770
spec 109 5826 262
spec 5822 5825 5827
spec 5806 5770 5828
+ 5826 1
= 5830 5825
spec 5781 1 262
+ 5762 1
= 5833 0
+ 453 455
+ 452 5835
+ 451 5836
+ 450 5837
+ 55 5838
= 0 5774
= 5774 0
+ 472 5835
+ 451 5842
+ 450 5843
+ 55 5844
+ 473 1
+ 452 5846
+ 199 5847
+ 471 5848
+ 51 5849
+ 5845 5850
+ 5844 5849
= 5852 5838
+ 473 465
+ 452 5854
+ 451 5855
+ 5856 1989
= 5857 468
+ 55 5856
+ 51 1989
+ 5859 5860
+ 55 468
= 5861 5862
imp 5858 5863
imp 606 5864
+ 474 487
+ 453 5866
+ 452 5867
+ 5868 1997
= 5869 8
+ 55 5868
+ 5871 2058
= 5872 529
imp 5870 5873
imp 606 5874
all 5875
+ 492 513
+ 454 5877
+ 453 5878
+ 5879 2009
= 5880 8
+ 55 5879
+ 5882 2065
= 5883 217
imp 5881 5884
imp 625 5885
all 5886
all 5887
+ 518 536
+ 486 5889
+ 454 5890
+ 5891 96
= 5892 8
+ 55 5891
+ 5894 639
= 5895 217
imp 5893 5896
imp 625 5897
all 5898
all 5899
all 5900
spec 655 5844 668
spec 5901 5849 5902
spec 5888 54 5903
spec 5876 5838 5904
spec 5865 0 5905
mp 606 5906 674
+ 5843 5848
= 5908 5837
+ 5855 1988
= 5910 467
+ 55 5855
+ 51 1988
+ 5912 5913
+ 55 467
= 5914 5915
imp 5911 5916
imp 606 5917
+ 5867 1996
= 5919 8
+ 55 5867
+ 5921 2100
= 5922 529
imp 5920 5923
imp 606 5924
all 5925
+ 5878 2008
= 5927 8
+ 55 5878
+ 5929 2107
= 5930 217
imp 5928 5931
imp 625 5932
all 5933
all 5934
+ 5890 96
= 5936 8
+ 55 5890
+ 5938 639
= 5939 217
imp 5937 5940
imp 625 5941
all 5942
all 5943
all 5944
spec 655 5843 668
spec 5945 5848 5946
spec 5935 54 5947
spec 5926 5837 5948
spec 5918 8 5949
mp 606 5950 674
+ 5842 5847
= 5952 5836
+ 5854 1987
= 5954 466
+ 55 5854
+ 51 1987
+ 5956 5957
+ 55 466
= 5958 5959
imp 5955 5960
imp 606 5961
+ 5866 1995
= 5963 8
+ 55 5866
+ 5965 2142
= 5966 529
imp 5964 5967
imp 606 5968
all 5969
+ 5877 2007
= 5971 8
+ 55 5877
+ 5973 2149
= 5974 217
imp 5972 5975
imp 625 5976
all 5977
all 5978
+ 5889 96
= 5980 8
+ 55 5889
+ 5982 639
= 5983 217
imp 5981 5984
imp 625 5985
all 5986
all 5987
all 5988
spec 655 5842 668
spec 5989 5847 5990
spec 5979 54 5991
spec 5970 5836 5992
spec 5962 20 5993
mp 606 5994 674
+ 5835 5846
= 5996 5835
+ 51 465
+ 55 898
+ 5998 5999
+ 55 465
= 6000 6001
imp 1089 6002
imp 485 6003
= 1090 8
+ 51 487
+ 6006 2180
= 6007 529
imp 6005 6008
imp 485 6009
all 6010
+ 51 513
+ 6012 2185
= 6013 217
imp 1098 6014
imp 534 6015
all 6016
all 6017
+ 536 96
= 6019 8
+ 51 536
+ 6021 566
= 6022 217
imp 6020 6023
imp 534 6024
all 6025
all 6026
all 6027
spec 582 5835 595
spec 6028 5846 6029
spec 6018 54 6030
spec 6011 5835 6031
spec 6004 96 6032
mp 485 6033 601
spec 1124 111 1137
mp 606 6035 674
mp 1119 6036 852
mp 5997 6034 6037
mp 5953 5995 6038
mp 5909 5951 6039
mp 5853 5907 6040
= 96 5850
= 5824 5845
+ 450 5856
= 5773 6044
+ 6044 0
= 5774 6046
imp 286 6047
imp 6045 6048
= 5790 8
= 5791 11
imp 1967 6051
imp 6050 6052
all 6053
+ 263 265
+ 6055 111
= 6056 8
+ 6056 20
= 6058 11
imp 187 6059
imp 6057 6060
all 6061
all 6062
spec 194 5824 262
spec 6063 96 6064
spec 6054 5845 6065
spec 6049 5850 6066
= 5773 0
+ 471 5843
+ 55 6069
+ 472 5846
+ 199 6071
+ 450 6072
+ 51 6073
+ 6070 6074
+ 6069 6073
= 6076 5844
+ 199 5855
+ 6078 1174
= 6079 5856
+ 55 6078
+ 51 1174
+ 6081 6082
= 6083 5859
imp 6080 6084
imp 606 6085
+ 472 5867
+ 6087 1182
= 6088 8
+ 55 6087
+ 6090 1242
= 6091 529
imp 6089 6092
imp 606 6093
all 6094
+ 473 5878
+ 6096 1194
= 6097 8
+ 55 6096
+ 6099 1250
= 6100 217
imp 6098 6101
imp 625 6102
all 6103
all 6104
+ 474 5890
+ 6106 96
= 6107 8
+ 55 6106
+ 6109 639
= 6110 217
imp 6108 6111
imp 625 6112
all 6113
all 6114
all 6115
spec 655 6069 668
spec 6116 6073 6117
spec 6105 54 6118
spec 6095 5844 6119
spec 6086 0 6120
mp 606 6121 674
+ 5843 6072
= 6123 5843
+ 5855 900
= 6125 5855
+ 51 5855
+ 55 900
+ 6127 6128
= 6129 5912
imp 6126 6130
imp 485 6131
+ 5867 912
= 6133 8
+ 51 5867
+ 6135 1283
= 6136 529
imp 6134 6137
imp 485 6138
all 6139
+ 5878 926
= 6141 8
+ 51 5878
+ 6143 1289
= 6144 217
imp 6142 6145
imp 534 6146
all 6147
all 6148
+ 51 5890
+ 6150 566
= 6151 217
imp 5937 6152
imp 534 6153
all 6154
all 6155
all 6156
spec 582 5843 595
spec 6157 6072 6158
spec 6149 54 6159
spec 6140 5843 6160
spec 6132 8 6161
mp 485 6162 601
+ 5842 6071
= 6164 5842
+ 5854 899
= 6166 5854
+ 51 899
+ 5956 6168
= 6169 5956
imp 6167 6170
imp 606 6171
+ 5866 911
= 6173 8
+ 5965 1061
= 6175 529
imp 6174 6176
imp 606 6177
all 6178
+ 5877 925
= 6180 8
+ 5973 1068
= 6182 217
imp 6181 6183
imp 625 6184
all 6185
all 6186
spec 5989 6071 5990
spec 6187 54 6188
spec 6179 5842 6189
spec 6172 20 6190
mp 606 6191 674
+ 51 898
+ 5998 6193
= 6194 5998
imp 1089 6195
imp 908 6196
+ 6006 1092
= 6198 934
imp 6005 6199
imp 908 6200
all 6201
+ 6012 1099
= 6203 217
imp 1098 6204
imp 939 6205
all 6206
all 6207
+ 6021 639
= 6209 217
imp 6020 6210
imp 939 6211
all 6212
all 6213
all 6214
spec 974 5835 975
spec 6215 5846 6216
spec 6208 1 6217
spec 6202 5835 6218
spec 6197 96 6219
mp 908 6220 981
mp 5997 6221 6037
mp 6165 6192 6222
mp 6124 6163 6223
mp 6077 6122 6224
= 8 6074
= 5823 6070
+ 450 6078
= 5772 6228
+ 6228 0
= 5773 6230
imp 187 6231
imp 6229 6232
= 5789 8
= 5790 11
imp 274 6235
imp 6234 6236
all 6237
= 6055 8
+ 6055 20
= 6240 11
imp 187 6241
imp 6239 6242
all 6243
all 6244
spec 194 5823 262
spec 6245 8 6246
spec 6238 6070 6247
spec 6233 6074 6248
= 5772 0
+ 453 54
+ 472 6251
+ 199 6252
+ 471 6253
+ 51 6254
+ 473 54
+ 472 6256
+ 451 6257
+ 471 6258
+ 55 6259
+ 6255 6260
+ 6254 6259
= 6262 6069
+ 452 476
+ 199 6264
+ 1353 6265
= 6266 6078
+ 51 1353
+ 55 6265
+ 6268 6269
= 6270 6081
imp 6267 6271
imp 485 6272
+ 453 494
+ 472 6274
+ 1366 6275
= 6276 8
+ 55 6275
+ 1440 6278
= 6279 529
imp 6277 6280
imp 485 6281
all 6282
+ 454 520
+ 473 6284
+ 1383 6285
= 6286 8
+ 55 6285
+ 1448 6288
= 6289 217
imp 6287 6290
imp 534 6291
all 6292
all 6293
+ 1401 96
= 6295 8
+ 1457 566
= 6297 217
imp 6296 6298
imp 534 6299
all 6300
all 6301
all 6302
spec 582 6254 595
spec 6303 6259 6304
spec 6294 54 6305
spec 6283 6069 6306
spec 6273 0 6307
mp 485 6308 601
+ 6253 6258
= 6310 5843
+ 1352 6264
= 6312 5855
+ 51 1352
+ 51 6264
+ 6314 6315
= 6316 6127
imp 6313 6317
imp 908 6318
+ 1365 6274
= 6320 8
+ 51 6274
+ 1485 6322
= 6323 934
imp 6321 6324
imp 908 6325
all 6326
+ 1382 6284
= 6328 8
+ 51 6284
+ 1493 6330
= 6331 217
imp 6329 6332
imp 939 6333
all 6334
all 6335
+ 1400 96
= 6337 8
+ 1502 639
= 6339 217
imp 6338 6340
imp 939 6341
all 6342
all 6343
all 6344
spec 974 6253 975
spec 6345 6258 6346
spec 6336 1 6347
spec 6327 5843 6348
spec 6319 8 6349
mp 908 6350 981
+ 6252 6257
= 6352 5842
+ 1351 476
= 6354 5854
+ 51 1351
+ 55 476
+ 6356 6357
= 6358 5956
imp 6355 6359
imp 485 6360
+ 1364 494
= 6362 8
+ 55 494
+ 1530 6364
= 6365 529
imp 6363 6366
imp 485 6367
all 6368
+ 1381 520
= 6370 8
+ 55 520
+ 1538 6372
= 6373 217
imp 6371 6374
imp 534 6375
all 6376
all 6377
+ 1399 96
= 6379 8
+ 1547 566
= 6381 217
imp 6380 6382
imp 534 6383
all 6384
all 6385
all 6386
spec 582 6252 595
spec 6387 6257 6388
spec 6378 54 6389
spec 6369 5842 6390
spec 6361 20 6391
mp 485 6392 601
+ 6251 6256
= 6394 5835
+ 51 1350
+ 51 475
+ 6396 6397
= 6398 5998
imp 4127 6399
imp 908 6400
= 4128 8
+ 1575 773
= 6403 934
imp 6402 6404
imp 908 6405
all 6406
+ 1583 782
= 6408 217
imp 4135 6409
imp 939 6410
all 6411
all 6412
+ 1398 96
= 6414 8
+ 1592 639
= 6416 217
imp 6415 6417
imp 939 6418
all 6419
all 6420
all 6421
spec 974 6251 975
spec 6422 6256 6423
spec 6413 1 6424
spec 6407 5835 6425
spec 6401 96 6426
mp 908 6427 981
spec 4168 111 4188
mp 606 6429 674
mp 1616 6430 1655
mp 6395 6428 6431
mp 6353 6393 6432
mp 6311 6351 6433
mp 6263 6309 6434
= 131 6260
= 244 6255
= 241 1354
= 5729 0
+ 1354 0
= 5772 6440
imp 6439 6441
imp 6438 6442
= 4581 0
= 5789 11
imp 6444 6445
imp 1966 6446
all 6447
spec 1978 131 1979
spec 6448 6255 6449
spec 6443 6260 6450
+ 199 6257
+ 471 6452
+ 51 6453
+ 453 1
+ 472 6455
+ 199 6456
+ 471 6457
+ 51 6458
+ 6454 6459
+ 6453 6458
= 6461 6254
+ 51 478
+ 51 2492
+ 6463 6464
= 6465 6268
imp 2543 6466
imp 908 6467
= 2544 8
= 2547 934
imp 6469 6470
imp 908 6471
all 6472
= 2554 217
imp 2552 6474
imp 939 6475
all 6476
all 6477
+ 545 96
= 6479 8
+ 629 639
= 6481 217
imp 6480 6482
imp 939 6483
all 6484
all 6485
all 6486
spec 974 6453 975
spec 6487 6458 6488
spec 6478 1 6489
spec 6473 6254 6490
spec 6468 0 6491
mp 908 6492 981
+ 6452 6457
= 6494 6253
+ 51 477
+ 51 2491
+ 6496 6497
= 6498 6314
imp 2574 6499
imp 908 6500
= 2575 8
= 2578 934
imp 6502 6503
imp 908 6504
all 6505
= 2585 217
imp 2583 6507
imp 939 6508
all 6509
all 6510
+ 544 96
= 6512 8
+ 699 639
= 6514 217
imp 6513 6515
imp 939 6516
all 6517
all 6518
all 6519
spec 974 6452 975
spec 6520 6457 6521
spec 6511 1 6522
spec 6506 6253 6523
spec 6501 8 6524
mp 908 6525 981
+ 6257 6456
= 6527 6252
+ 51 476
+ 51 2490
+ 6529 6530
= 6531 6356
imp 2605 6532
imp 908 6533
= 2606 8
= 2609 934
imp 6535 6536
imp 908 6537
all 6538
= 2616 217
imp 2614 6540
imp 939 6541
all 6542
all 6543
+ 543 96
= 6545 8
+ 745 639
= 6547 217
imp 6546 6548
imp 939 6549
all 6550
all 6551
all 6552
spec 974 6257 975
spec 6553 6456 6554
spec 6544 1 6555
spec 6539 6252 6556
spec 6534 20 6557
mp 908 6558 981
+ 6256 6455
= 6560 6251
+ 51 2489
+ 6397 6562
= 6563 6396
imp 2636 6564
imp 908 6565
= 2637 8
= 2640 934
imp 6567 6568
imp 908 6569
all 6570
= 2647 217
imp 2645 6572
imp 939 6573
all 6574
all 6575
+ 542 96
= 6577 8
+ 791 639
= 6579 217
imp 6578 6580
imp 939 6581
all 6582
all 6583
all 6584
spec 974 6256 975
spec 6585 6455 6586
spec 6576 1 6587
spec 6571 6251 6588
spec 6566 96 6589
mp 908 6590 981
spec 2678 111 2690
mp 485 6592 601
mp 606 6593 674
mp 6561 6591 6594
mp 6528 6559 6595
mp 6495 6526 6596
mp 6462 6493 6597
= 111 6459
= 54 6454
+ 479 0
= 656 6601
imp 1967 6602
imp 2242 6603
spec 2231 6454 2239
spec 6604 6459 6605
= 54 6453
spec 2246 6453 2248
= 54 6452
spec 2252 6452 2258
= 54 6257
spec 2262 6257 2268
= 54 6256
spec 2272 6256 2278
spec 2282 54 2288
mp 2290 6615 2301
mp 6613 6614 6616
mp 6611 6612 6617
mp 6609 6610 6618
mp 6607 6608 6619
mp 6600 6606 6620
= 0 2493
= 2493 0
+ 1 6458
= 2721 5
= 2492 0
+ 1 6457
= 2725 5
= 2491 0
+ 1 6456
= 2729 5
= 2490 0
+ 1 6455
= 2733 5
= 2489 0
= 2489 2
refl 6455
law 6637
subst 6636 453 111 2350 6638
subst 6635 2330 111 2332 6639
refl 6633
law 6641
subst 6634 6455 111 6640 6642
+ 0 2489
= 2490 6644
refl 6456
law 6646
subst 6645 472 1 2361 6647
subst 6632 6633 2312 6643 6648
subst 6632 2312 111 2313 6649
refl 6630
law 6651
subst 6631 6456 111 6650 6652
+ 0 2490
= 2491 6654
refl 6457
law 6656
subst 6655 199 1 2372 6657
subst 6629 6630 2312 6653 6658
subst 6629 2312 111 2313 6659
refl 6627
law 6661
subst 6628 6457 111 6660 6662
+ 0 2491
= 2492 6664
refl 6458
law 6666
subst 6665 471 1 2383 6667
subst 6626 6627 2312 6663 6668
subst 6626 2312 111 2313 6669
refl 6624
law 6671
subst 6625 6458 111 6670 6672
+ 0 2492
= 2493 6674
refl 6459
law 6676
subst 6675 51 1 2394 6677
subst 6623 6624 2312 6673 6678
subst 6623 2312 111 2313 6679
subst 6622 6459 111 6680 6677
mp 6599 6621 6681
subst 1985 6460 6255 6598 6682
subst 1983 1984 6255 6683 2403
mp 6437 6451 6684
+ 51 6259
+ 471 6072
+ 55 6687
+ 6686 6688
+ 6259 6687
= 6690 6259
+ 6265 901
= 6692 6265
+ 51 6265
+ 55 901
+ 6694 6695
= 6696 6269
imp 6693 6697
imp 485 6698
+ 6275 913
= 6700 8
+ 51 6275
+ 6702 988
= 6703 529
imp 6701 6704
imp 485 6705
all 6706
+ 6285 927
= 6708 8
+ 51 6285
+ 6710 996
= 6711 217
imp 6709 6712
imp 534 6713
all 6714
all 6715
+ 486 543
+ 474 6717
+ 6718 96
= 6719 8
+ 51 6718
+ 6721 566
= 6722 217
imp 6720 6723
imp 534 6724
all 6725
all 6726
all 6727
spec 582 6259 595
spec 6728 6687 6729
spec 6716 54 6730
spec 6707 6259 6731
spec 6699 0 6732
mp 485 6733 601
+ 6258 6072
= 6735 6258
+ 6264 900
= 6737 6264
+ 51 900
+ 6315 6739
= 6740 6315
imp 6738 6741
imp 908 6742
+ 6274 912
= 6744 8
+ 6322 1030
= 6746 934
imp 6745 6747
imp 908 6748
all 6749
+ 6284 926
= 6751 8
+ 6330 1037
= 6753 217
imp 6752 6754
imp 939 6755
all 6756
all 6757
+ 6717 96
= 6759 8
+ 51 6717
+ 6761 639
= 6762 217
imp 6760 6763
imp 939 6764
all 6765
all 6766
all 6767
spec 974 6258 975
spec 6768 6072 6769
spec 6758 1 6770
spec 6750 6258 6771
spec 6743 8 6772
mp 908 6773 981
+ 6257 6071
= 6775 6257
+ 6357 6168
= 6777 6357
imp 3031 6778
imp 606 6779
= 3032 8
+ 6364 1061
= 6782 529
imp 6781 6783
imp 606 6784
all 6785
+ 6372 1068
= 6787 217
imp 3039 6788
imp 625 6789
all 6790
all 6791
+ 55 543
+ 6793 639
= 6794 217
imp 6546 6795
imp 625 6796
all 6797
all 6798
all 6799
spec 655 6257 668
spec 6800 6071 6801
spec 6792 54 6802
spec 6786 6257 6803
spec 6780 20 6804
mp 606 6805 674
+ 6256 5846
= 6807 6256
+ 6397 6193
= 6809 6397
imp 1898 6810
imp 908 6811
= 1899 8
= 3058 934
imp 6813 6814
imp 908 6815
all 6816
= 3062 217
imp 1906 6818
imp 939 6819
all 6820
all 6821
spec 6585 5846 6586
spec 6822 1 6823
spec 6817 6256 6824
spec 6812 96 6825
mp 908 6826 981
spec 1928 111 1949
mp 908 6828 981
mp 606 6829 674
mp 6808 6827 6830
mp 6776 6806 6831
mp 6736 6774 6832
mp 6691 6734 6833
= 0 6688
= 130 6686
+ 471 6265
= 258 6837
+ 6837 0
= 5729 6839
imp 88 6840
imp 6838 6841
= 241 8
+ 241 20
= 6844 11
imp 187 6845
imp 6843 6846
all 6847
all 6848
spec 194 130 262
spec 6849 0 6850
spec 4585 6686 6851
spec 6842 6688 6852
+ 451 6071
+ 471 6854
+ 51 6855
+ 6454 6856
+ 6453 6855
= 6858 6259
+ 478 1694
= 6860 6265
+ 51 1694
+ 6463 6862
= 6863 6694
imp 6861 6864
imp 908 6865
+ 496 1704
= 6867 8
+ 610 1769
= 6869 934
imp 6868 6870
imp 908 6871
all 6872
+ 522 1718
= 6874 8
+ 619 1777
= 6876 217
imp 6875 6877
imp 939 6878
all 6879
all 6880
spec 6487 6855 6488
spec 6881 1 6882
spec 6873 6259 6883
spec 6866 0 6884
mp 908 6885 981
+ 6452 6854
= 6887 6258
+ 477 1693
= 6889 6264
+ 51 1693
+ 6496 6891
= 6892 6315
imp 6890 6893
imp 908 6894
+ 495 1703
= 6896 8
+ 681 1814
= 6898 934
imp 6897 6899
imp 908 6900
all 6901
+ 521 1717
= 6903 8
+ 690 1822
= 6905 217
imp 6904 6906
imp 939 6907
all 6908
all 6909
spec 6520 6854 6521
spec 6910 1 6911
spec 6902 6258 6912
spec 6895 8 6913
mp 908 6914 981
+ 55 899
+ 6529 6916
= 6917 6357
imp 3031 6918
imp 485 6919
+ 727 1859
= 6921 529
imp 6781 6922
imp 485 6923
all 6924
+ 736 1867
= 6926 217
imp 3039 6927
imp 534 6928
all 6929
all 6930
+ 745 566
= 6932 217
imp 6546 6933
imp 534 6934
all 6935
all 6936
all 6937
spec 582 6257 595
spec 6938 6071 6939
spec 6931 54 6940
spec 6925 6257 6941
spec 6920 20 6942
mp 485 6943 601
mp 6776 6944 6831
mp 6888 6915 6945
mp 6859 6886 6946
= 20 6856
= 1632 6601
imp 274 6949
imp 2242 6950
spec 5257 6454 5258
spec 6951 6856 6952
mp 6600 6953 6620
= 0 1695
= 1695 0
+ 1 6855
= 2415 5
= 1694 0
+ 1 6854
= 2419 5
= 1693 0
+ 20 6071
= 2426 97
= 899 0
+ 1 5846
= 2430 5
= 898 0
= 898 2
refl 5846
law 6970
subst 6969 473 1 2437 6971
subst 6968 907 1 2338 6972
refl 6966
law 6974
subst 6967 5846 1 6973 6975
+ 0 898
= 899 6977
refl 6071
law 6979
subst 6978 472 1 2361 6980
subst 6965 6966 907 6976 6981
subst 6965 907 1 2338 6982
refl 6963
law 6984
subst 6964 6071 1 6983 6985
+ 0 899
= 1693 6987
refl 6854
law 6989
subst 6988 451 20 2841 6990
subst 6962 6963 2817 6986 6991
subst 6962 2817 20 2819 6992
refl 6960
law 6994
subst 6961 6854 20 6993 6995
+ 0 1693
= 1694 6997
refl 6855
law 6999
subst 6998 471 1 2383 7000
subst 6959 6960 2807 6996 7001
subst 6959 2807 20 2808 7002
refl 6957
law 7004
subst 6958 6855 20 7003 7005
+ 0 1694
= 1695 7007
refl 6856
law 7009
subst 7008 51 1 2394 7010
subst 6956 6957 2807 7006 7011
subst 6956 2807 20 2808 7012
subst 6955 6856 20 7013 7010
mp 6948 6954 7014
subst 5170 6857 6686 6947 7015
subst 5157 2232 6686 7016 5264
mp 6836 6853 7017
= 0 902
= 902 0
+ 0 6687
= 2883 11
= 901 0
+ 1 6072
= 2887 5
= 900 0
+ 1 6071
= 2824 5
refl 7027
law 7029
subst 7028 6071 1 6983 7030
= 900 6987
refl 6072
law 7033
subst 7032 199 1 2372 7034
subst 7026 7027 907 7031 7035
subst 7026 907 1 2338 7036
refl 7024
law 7038
subst 7025 6072 1 7037 7039
+ 0 900
= 901 7041
refl 6687
law 7043
subst 7042 471 1 2383 7044
subst 7023 7024 907 7040 7045
subst 7023 907 1 2338 7046
refl 7021
law 7048
subst 7022 6687 1 7047 7049
+ 0 901
= 902 7051
refl 6688
law 7053
subst 7052 55 0 3117 7054
subst 7020 7021 2 7050 7055
subst 7020 2 0 3095 7056
subst 7019 6688 0 7057 7054
mp 6835 7018 7058
subst 6439 6689 6260 6834 7059
mp 6436 6685 7060
subst 6250 6261 6070 6435 7061
mp 6227 6249 7062
= 0 1175
= 1175 0
+ 1 6073
= 2813 5
= 1174 0
+ 8 6072
= 2820 28
refl 7069
law 7071
subst 7070 6072 1 7037 7072
= 1174 7041
refl 6073
law 7075
subst 7074 450 8 2904 7076
subst 7068 7069 2880 7073 7077
subst 7068 2880 8 2882 7078
refl 7066
law 7080
subst 7067 6073 8 7079 7081
+ 0 1174
= 1175 7083
refl 6074
law 7085
subst 7084 51 1 2394 7086
subst 7065 7066 2874 7082 7087
subst 7065 2874 8 2875 7088
subst 7064 6074 8 7089 7086
mp 6226 7063 7090
subst 6068 6075 5845 6225 7091
mp 6043 6067 7092
= 0 1990
= 1990 0
+ 1 5849
= 2318 5
= 1989 0
+ 1 5848
= 2322 5
= 1988 0
+ 1 5847
= 2326 5
= 1987 0
+ 96 5846
= 2333 112
refl 7105
law 7107
subst 7106 5846 1 6973 7108
= 1987 6977
refl 5847
law 7111
subst 7110 452 96 2448 7112
subst 7104 7105 2423 7109 7113
subst 7104 2423 96 2425 7114
refl 7102
law 7116
subst 7103 5847 96 7115 7117
+ 0 1987
= 1988 7119
refl 5848
law 7121
subst 7120 199 1 2372 7122
subst 7101 7102 2409 7118 7123
subst 7101 2409 96 2410 7124
refl 7099
law 7126
subst 7100 5848 96 7125 7127
+ 0 1988
= 1989 7129
refl 5849
law 7131
subst 7130 471 1 2383 7132
subst 7098 7099 2409 7128 7133
subst 7098 2409 96 2410 7134
refl 7096
law 7136
subst 7097 5849 96 7135 7137
+ 0 1989
= 1990 7139
refl 5850
law 7141
subst 7140 51 1 2394 7142
subst 7095 7096 2409 7138 7143
subst 7095 2409 96 2410 7144
subst 7094 5850 96 7145 7142
mp 6042 7093 7146
subst 5841 5851 5839 6041 7147
refl 5825
law 7149
subst 5840 5825 5839 7148 7150
+ 51 6687
+ 5839 7152
+ 5838 6687
= 7154 5838
+ 51 901
+ 5862 7156
= 7157 5862
imp 984 7158
imp 606 7159
= 985 8
= 5341 529
imp 7161 7162
imp 606 7163
all 7164
= 5345 217
imp 994 7166
imp 625 7167
all 7168
all 7169
+ 539 96
= 7171 8
+ 628 639
= 7173 217
imp 7172 7174
imp 625 7175
all 7176
all 7177
all 7178
spec 655 5838 668
spec 7179 6687 7180
spec 7170 54 7181
spec 7165 5838 7182
spec 7160 0 7183
mp 606 7184 674
+ 5837 6072
= 7186 5837
+ 5915 6739
= 7188 5915
imp 1027 7189
imp 606 7190
= 1028 8
= 1031 529
imp 7192 7193
imp 606 7194
all 7195
= 1038 217
imp 1036 7197
imp 625 7198
all 7199
all 7200
+ 538 96
= 7202 8
+ 698 639
= 7204 217
imp 7203 7205
imp 625 7206
all 7207
all 7208
all 7209
spec 655 5837 668
spec 7210 6072 7211
spec 7201 54 7212
spec 7196 5837 7213
spec 7191 8 7214
mp 606 7215 674
+ 5836 6071
= 7217 5836
+ 5959 6168
= 7219 5959
imp 1058 7220
imp 606 7221
= 1059 8
= 1062 529
imp 7223 7224
imp 606 7225
all 7226
= 1069 217
imp 1067 7228
imp 625 7229
all 7230
all 7231
+ 537 96
= 7233 8
+ 744 639
= 7235 217
imp 7234 7236
imp 625 7237
all 7238
all 7239
all 7240
spec 655 5836 668
spec 7241 6071 7242
spec 7232 54 7243
spec 7227 5836 7244
spec 7222 20 7245
mp 606 7246 674
+ 6001 6193
= 7248 6001
imp 1089 7249
imp 606 7250
= 1093 529
imp 6005 7252
imp 606 7253
all 7254
= 1100 217
imp 1098 7256
imp 625 7257
all 7258
all 7259
+ 790 639
= 7261 217
imp 6020 7262
imp 625 7263
all 7264
all 7265
all 7266
spec 655 5835 668
spec 7267 5846 7268
spec 7260 54 7269
spec 7255 5835 7270
spec 7251 96 7271
mp 606 7272 674
mp 5997 7273 6037
mp 7218 7247 7274
mp 7187 7216 7275
mp 7155 7185 7276
= 1 7152
= 5826 5839
= 5762 469
+ 469 0
= 5833 7281
imp 3400 7282
imp 7280 7283
= 5787 8
+ 5787 1
= 7286 11
imp 3400 7287
imp 7285 7288
all 7289
= 5810 8
+ 5810 20
= 7292 11
imp 187 7293
imp 7291 7294
all 7295
all 7296
spec 194 5826 262
spec 7297 1 7298
spec 7290 5839 7299
spec 7284 7152 7300
= 5762 0
+ 54 5770
+ 54 5761
= 7304 0
+ 452 6251
+ 451 7306
+ 450 7307
+ 55 7308
+ 6454 7309
+ 6453 7308
= 7311 5838
+ 453 1350
+ 452 7313
+ 451 7314
+ 478 7315
= 7316 468
+ 55 7315
+ 6463 7318
= 7319 5862
imp 7317 7320
imp 485 7321
+ 454 1363
+ 453 7323
+ 452 7324
+ 496 7325
= 7326 8
+ 55 7325
+ 610 7328
= 7329 529
imp 7327 7330
imp 485 7331
all 7332
+ 486 1380
+ 454 7334
+ 453 7335
+ 522 7336
= 7337 8
+ 55 7336
+ 619 7339
= 7340 217
imp 7338 7341
imp 534 7342
all 7343
all 7344
+ 629 566
= 7346 217
imp 6480 7347
imp 534 7348
all 7349
all 7350
all 7351
spec 582 6453 595
spec 7352 7308 7353
spec 7345 54 7354
spec 7333 5838 7355
spec 7322 0 7356
mp 485 7357 601
+ 6452 7307
= 7359 5837
+ 477 7314
= 7361 467
+ 55 7314
+ 6496 7363
= 7364 5915
imp 7362 7365
imp 485 7366
+ 495 7324
= 7368 8
+ 55 7324
+ 681 7370
= 7371 529
imp 7369 7372
imp 485 7373
all 7374
+ 521 7335
= 7376 8
+ 55 7335
+ 690 7378
= 7379 217
imp 7377 7380
imp 534 7381
all 7382
all 7383
+ 699 566
= 7385 217
imp 6513 7386
imp 534 7387
all 7388
all 7389
all 7390
spec 582 6452 595
spec 7391 7307 7392
spec 7384 54 7393
spec 7375 5837 7394
spec 7367 8 7395
mp 485 7396 601
+ 6257 7306
= 7398 5836
+ 476 7313
= 7400 466
+ 55 7313
+ 6529 7402
= 7403 5959
imp 7401 7404
imp 485 7405
+ 494 7323
= 7407 8
+ 55 7323
+ 727 7409
= 7410 529
imp 7408 7411
imp 485 7412
all 7413
+ 520 7334
= 7415 8
+ 55 7334
+ 736 7417
= 7418 217
imp 7416 7419
imp 534 7420
all 7421
all 7422
spec 6938 7306 6939
spec 7423 54 7424
spec 7414 5836 7425
spec 7406 20 7426
mp 485 7427 601
+ 6256 6251
= 7429 5835
+ 55 1350
+ 6397 7431
= 7432 6001
imp 1571 7433
imp 485 7434
= 1572 8
+ 55 1363
+ 773 7437
= 7438 529
imp 7436 7439
imp 485 7440
all 7441
+ 55 1380
+ 782 7443
= 7444 217
imp 1581 7445
imp 534 7446
all 7447
all 7448
+ 791 566
= 7450 217
imp 6578 7451
imp 534 7452
all 7453
all 7454
all 7455
spec 582 6256 595
spec 7456 6251 7457
spec 7449 54 7458
spec 7442 5835 7459
spec 7435 96 7460
mp 485 7461 601
spec 1621 111 1644
mp 485 7463 601
mp 1616 7464 1655
mp 7430 7462 7465
mp 7399 7428 7466
mp 7360 7397 7467
mp 7312 7358 7468
= 5770 7309
= 5761 0
= 7304 6601
imp 7471 7472
imp 2242 7473
= 5786 0
+ 54 5786
= 7476 11
imp 7475 7477
imp 2225 7478
all 7479
spec 2237 5770 2238
spec 7480 6454 7481
spec 7474 7309 7482
mp 6600 7483 6620
+ 51 7308
+ 7485 6688
+ 7308 6687
= 7487 7308
+ 7315 901
= 7489 7315
+ 51 7315
+ 7491 6695
= 7492 7318
imp 7490 7493
imp 485 7494
+ 7325 913
= 7496 8
+ 51 7325
+ 7498 988
= 7499 529
imp 7497 7500
imp 485 7501
all 7502
+ 7336 927
= 7504 8
+ 51 7336
+ 7506 996
= 7507 217
imp 7505 7508
imp 534 7509
all 7510
all 7511
+ 512 1398
+ 486 7513
+ 454 7514
+ 7515 96
= 7516 8
+ 51 7515
+ 7518 566
= 7519 217
imp 7517 7520
imp 534 7521
all 7522
all 7523
all 7524
spec 582 7308 595
spec 7525 6687 7526
spec 7512 54 7527
spec 7503 7308 7528
spec 7495 0 7529
mp 485 7530 601
+ 7307 6072
= 7532 7307
+ 7314 900
= 7534 7314
+ 7363 6739
= 7536 7363
imp 7535 7537
imp 606 7538
+ 7324 912
= 7540 8
+ 7370 1030
= 7542 529
imp 7541 7543
imp 606 7544
all 7545
+ 7335 926
= 7547 8
+ 7378 1037
= 7549 217
imp 7548 7550
imp 625 7551
all 7552
all 7553
+ 7514 96
= 7555 8
+ 55 7514
+ 7557 639
= 7558 217
imp 7556 7559
imp 625 7560
all 7561
all 7562
all 7563
spec 655 7307 668
spec 7564 6072 7565
spec 7554 54 7566
spec 7546 7307 7567
spec 7539 8 7568
mp 606 7569 674
+ 7306 6071
= 7571 7306
+ 7313 899
= 7573 7313
+ 7402 6168
= 7575 7402
imp 7574 7576
imp 606 7577
+ 7323 911
= 7579 8
+ 7409 1061
= 7581 529
imp 7580 7582
imp 606 7583
all 7584
+ 7334 925
= 7586 8
+ 7417 1068
= 7588 217
imp 7587 7589
imp 625 7590
all 7591
all 7592
+ 7513 96
= 7594 8
+ 55 7513
+ 7596 639
= 7597 217
imp 7595 7598
imp 625 7599
all 7600
all 7601
all 7602
spec 655 7306 668
spec 7603 6071 7604
spec 7593 54 7605
spec 7585 7306 7606
spec 7578 20 7607
mp 606 7608 674
+ 6251 5846
= 7610 6251
+ 1350 898
= 7612 1350
+ 7431 6193
= 7614 7431
imp 7613 7615
imp 606 7616
+ 1363 910
= 7618 8
+ 7437 1092
= 7620 529
imp 7619 7621
imp 606 7622
all 7623
+ 1380 924
= 7625 8
+ 7443 1099
= 7627 217
imp 7626 7628
imp 625 7629
all 7630
all 7631
+ 55 1398
+ 7633 639
= 7634 217
imp 6415 7635
imp 625 7636
all 7637
all 7638
all 7639
spec 655 6251 668
spec 7640 5846 7641
spec 7632 54 7642
spec 7624 6251 7643
spec 7617 96 7644
mp 606 7645 674
+ 1617 1120
= 7647 1617
imp 606 7648
imp 606 7649
= 7647 529
imp 1929 7651
imp 606 7652
all 7653
= 7647 217
imp 1929 7655
imp 625 7656
all 7657
all 7658
spec 4184 1 4185
spec 7659 54 7660
spec 7654 54 7661
spec 7650 111 7662
mp 606 7663 674
mp 606 7664 674
mp 7611 7646 7665
mp 7572 7609 7666
mp 7533 7570 7667
mp 7488 7531 7668
= 5769 7485
+ 471 7315
= 5760 7671
+ 7671 0
= 5761 7673
imp 88 7674
imp 7672 7675
= 5785 8
= 5786 11
imp 187 7678
imp 7677 7679
all 7680
= 5808 8
+ 5808 20
= 7683 11
imp 187 7684
imp 7682 7685
all 7686
all 7687
spec 194 5769 262
spec 7688 0 7689
spec 7681 7485 7690
spec 7676 6688 7691
= 5760 0
+ 199 7306
+ 450 7694
+ 51 7695
+ 7696 6856
+ 7695 6855
= 7698 7308
+ 472 7313
+ 451 7700
+ 7701 1694
= 7702 7315
+ 51 7701
+ 7704 6862
= 7705 7491
imp 7703 7706
imp 908 7707
+ 473 7323
+ 452 7709
+ 7710 1704
= 7711 8
+ 51 7710
+ 7713 1769
= 7714 934
imp 7712 7715
imp 908 7716
all 7717
+ 474 7334
+ 453 7719
+ 7720 1718
= 7721 8
+ 51 7720
+ 7723 1777
= 7724 217
imp 7722 7725
imp 939 7726
all 7727
all 7728
+ 492 7513
+ 454 7730
+ 7731 96
= 7732 8
+ 51 7731
+ 7734 639
= 7735 217
imp 7733 7736
imp 939 7737
all 7738
all 7739
all 7740
spec 974 7695 975
spec 7741 6855 7742
spec 7729 1 7743
spec 7718 7308 7744
spec 7708 0 7745
mp 908 7746 981
+ 7694 6854
= 7748 7307
+ 7700 1693
= 7750 7314
+ 55 7700
+ 7752 6891
= 7753 7363
imp 7751 7754
imp 606 7755
+ 7709 1703
= 7757 8
+ 55 7709
+ 7759 1814
= 7760 529
imp 7758 7761
imp 606 7762
all 7763
+ 7719 1717
= 7765 8
+ 55 7719
+ 7767 1822
= 7768 217
imp 7766 7769
imp 625 7770
all 7771
all 7772
+ 7730 96
= 7774 8
+ 55 7730
+ 7776 639
= 7777 217
imp 7775 7778
imp 625 7779
all 7780
all 7781
all 7782
spec 655 7694 668
spec 7783 6854 7784
spec 7773 54 7785
spec 7764 7307 7786
spec 7756 8 7787
mp 606 7788 674
+ 51 7313
+ 7790 6916
= 7791 7402
imp 7574 7792
imp 485 7793
+ 51 7323
+ 7795 1859
= 7796 529
imp 7580 7797
imp 485 7798
all 7799
+ 51 7334
+ 7801 1867
= 7802 217
imp 7587 7803
imp 534 7804
all 7805
all 7806
+ 51 7513
+ 7808 566
= 7809 217
imp 7595 7810
imp 534 7811
all 7812
all 7813
all 7814
spec 582 7306 595
spec 7815 6071 7816
spec 7807 54 7817
spec 7800 7306 7818
spec 7794 20 7819
mp 485 7820 601
mp 7572 7821 7666
mp 7749 7789 7822
mp 7699 7747 7823
= 5768 7696
+ 471 7701
= 5759 7826
+ 7826 0
= 5760 7828
imp 274 7829
imp 7827 7830
= 5784 8
= 5785 11
imp 286 7833
imp 7832 7834
all 7835
= 5807 8
+ 5807 20
= 7838 11
imp 187 7839
imp 7837 7840
all 7841
all 7842
spec 194 5768 262
spec 7843 20 7844
spec 7836 7696 7845
spec 7831 6856 7846
= 5759 0
+ 452 6256
+ 199 7849
+ 450 7850
+ 51 7851
+ 7852 6459
+ 7851 6458
= 7854 7695
+ 451 1689
+ 7856 2492
= 7857 7701
+ 51 7856
+ 7859 6464
= 7860 7704
imp 7858 7861
imp 908 7862
+ 452 1700
+ 7864 2501
= 7865 8
+ 51 7864
+ 7867 2546
= 7868 934
imp 7866 7869
imp 908 7870
all 7871
+ 453 1714
+ 7873 2513
= 7874 8
+ 51 7873
+ 7876 2553
= 7877 217
imp 7875 7878
imp 939 7879
all 7880
all 7881
+ 454 1729
+ 7883 96
= 7884 8
+ 51 7883
+ 7886 639
= 7887 217
imp 7885 7888
imp 939 7889
all 7890
all 7891
all 7892
spec 974 7851 975
spec 7893 6458 7894
spec 7882 1 7895
spec 7872 7695 7896
spec 7863 0 7897
mp 908 7898 981
+ 7850 6457
= 7900 7694
+ 1689 2491
= 7902 7700
+ 55 1689
+ 7904 6497
= 7905 7752
imp 7903 7906
imp 606 7907
+ 1700 2500
= 7909 8
+ 55 1700
+ 7911 2577
= 7912 529
imp 7910 7913
imp 606 7914
all 7915
+ 1714 2512
= 7917 8
+ 55 1714
+ 7919 2584
= 7920 217
imp 7918 7921
imp 625 7922
all 7923
all 7924
+ 1729 96
= 7926 8
+ 55 1729
+ 7928 639
= 7929 217
imp 7927 7930
imp 625 7931
all 7932
all 7933
all 7934
spec 655 7850 668
spec 7935 6457 7936
spec 7925 54 7937
spec 7916 7694 7938
spec 7908 8 7939
mp 606 7940 674
+ 7849 6456
= 7942 7306
+ 1345 2490
= 7944 7313
+ 51 1345
+ 7946 6530
= 7947 7790
imp 7945 7948
imp 908 7949
+ 1359 2499
= 7951 8
+ 1858 2608
= 7953 934
imp 7952 7954
imp 908 7955
all 7956
+ 1376 2511
= 7958 8
+ 1866 2615
= 7960 217
imp 7959 7961
imp 939 7962
all 7963
all 7964
+ 1394 96
= 7966 8
+ 1875 639
= 7968 217
imp 7967 7969
imp 939 7970
all 7971
all 7972
all 7973
spec 974 7849 975
spec 7974 6456 7975
spec 7965 1 7976
spec 7957 7306 7977
spec 7950 20 7978
mp 908 7979 981
+ 55 475
+ 7981 6562
= 7982 7431
imp 2636 7983
imp 606 7984
+ 1574 2639
= 7986 529
imp 6567 7987
imp 606 7988
all 7989
+ 1582 2646
= 7991 217
imp 2645 7992
imp 625 7993
all 7994
all 7995
+ 1591 639
= 7997 217
imp 6578 7998
imp 625 7999
all 8000
all 8001
all 8002
spec 655 6256 668
spec 8003 6455 8004
spec 7996 54 8005
spec 7990 6251 8006
spec 7985 96 8007
mp 606 8008 674
mp 6561 8009 6594
mp 7943 7980 8010
mp 7901 7941 8011
mp 7855 7899 8012
= 5729 7852
+ 471 7856
= 4581 8015
+ 8015 0
= 5759 8017
imp 1967 8018
imp 8016 8019
= 265 8
= 5784 11
imp 2226 8022
imp 8021 8023
all 8024
= 267 8
+ 267 20
= 8027 11
imp 187 8028
imp 8026 8029
all 8030
all 8031
spec 194 5729 262
spec 8032 111 8033
spec 8025 7852 8034
spec 8020 6459 8035
+ 471 7850
+ 51 8037
+ 8038 6074
+ 8037 6073
= 8040 7851
+ 1690 1174
= 8042 7856
+ 51 1690
+ 8044 6082
= 8045 7859
imp 8043 8046
imp 908 8047
+ 1701 1182
= 8049 8
+ 1768 1242
= 8051 934
imp 8050 8052
imp 908 8053
all 8054
+ 1715 1194
= 8056 8
+ 1776 1250
= 8058 217
imp 8057 8059
imp 939 8060
all 8061
all 8062
+ 1730 96
= 8064 8
+ 1785 639
= 8066 217
imp 8065 8067
imp 939 8068
all 8069
all 8070
all 8071
spec 974 8037 975
spec 8072 6073 8073
spec 8063 1 8074
spec 8055 7851 8075
spec 8048 0 8076
mp 908 8077 981
+ 7850 6072
= 8079 7850
+ 1689 900
= 8081 1689
+ 51 1689
+ 8083 6128
= 8084 7904
imp 8082 8085
imp 485 8086
+ 1700 912
= 8088 8
+ 1813 1283
= 8090 529
imp 8089 8091
imp 485 8092
all 8093
+ 1714 926
= 8095 8
+ 1821 1289
= 8097 217
imp 8096 8098
imp 534 8099
all 8100
all 8101
+ 1830 566
= 8103 217
imp 7927 8104
imp 534 8105
all 8106
all 8107
all 8108
spec 582 7850 595
spec 8109 6072 8110
spec 8102 54 8111
spec 8094 7850 8112
spec 8087 8 8113
mp 485 8114 601
+ 7849 6071
= 8116 7849
+ 7946 6168
= 8118 7946
imp 1855 8119
imp 908 8120
= 1856 8
+ 1858 1061
= 8123 934
imp 8122 8124
imp 908 8125
all 8126
+ 1866 1068
= 8128 217
imp 1865 8129
imp 939 8130
all 8131
all 8132
spec 7974 6071 7975
spec 8133 1 8134
spec 8127 7849 8135
spec 8121 20 8136
mp 908 8137 981
+ 7981 6193
= 8139 7981
imp 1898 8140
imp 606 8141
= 1901 529
imp 6813 8143
imp 606 8144
all 8145
= 1907 217
imp 1906 8147
imp 625 8148
all 8149
all 8150
spec 8003 5846 8004
spec 8151 54 8152
spec 8146 6256 8153
spec 8142 96 8154
mp 606 8155 674
mp 6808 8156 6830
mp 8117 8138 8157
mp 8080 8115 8158
mp 8041 8078 8159
= 258 8038
= 244 1691
+ 1691 0
= 4581 8163
imp 187 8164
imp 8162 8165
= 265 11
imp 274 8167
imp 6843 8168
all 8169
+ 228 20
= 8171 11
imp 187 8172
imp 1966 8173
all 8174
all 8175
spec 194 258 262
spec 8176 8 8177
spec 8170 8038 8178
spec 8166 6074 8179
= 1984 0
+ 6454 5850
+ 6453 5849
= 8183 8037
+ 6463 5860
= 8185 8044
imp 2055 8186
imp 908 8187
= 2056 8
= 2059 934
imp 8189 8190
imp 908 8191
all 8192
= 2066 217
imp 2064 8194
imp 939 8195
all 8196
all 8197
spec 6487 5849 6488
spec 8198 1 8199
spec 8193 8037 8200
spec 8188 0 8201
mp 908 8202 981
+ 6452 5848
= 8204 7850
+ 6496 5913
= 8206 8083
imp 2097 8207
imp 908 8208
= 2098 8
= 2101 934
imp 8210 8211
imp 908 8212
all 8213
= 2108 217
imp 2106 8215
imp 939 8216
all 8217
all 8218
spec 6520 5848 6521
spec 8219 1 8220
spec 8214 7850 8221
spec 8209 8 8222
mp 908 8223 981
+ 6257 5847
= 8225 7849
+ 6529 5957
= 8227 7946
imp 2139 8228
imp 908 8229
= 2140 8
= 2143 934
imp 8231 8232
imp 908 8233
all 8234
= 2150 217
imp 2148 8236
imp 939 8237
all 8238
all 8239
spec 6553 5847 6554
spec 8240 1 8241
spec 8235 7849 8242
spec 8230 20 8243
mp 908 8244 981
+ 6397 5999
= 8246 7981
imp 1898 8247
imp 485 8248
= 2181 529
imp 6813 8250
imp 485 8251
all 8252
= 2186 217
imp 1906 8254
imp 534 8255
all 8256
all 8257
spec 7456 5846 7457
spec 8258 54 8259
spec 8253 6256 8260
spec 8249 96 8261
mp 485 8262 601
mp 6808 8263 6830
mp 8226 8245 8264
mp 8205 8224 8265
mp 8184 8203 8266
= 1984 6601
imp 286 8268
imp 2242 8269
= 656 11
imp 1967 8271
imp 2225 8272
all 8273
spec 2237 96 2238
spec 8274 6454 8275
spec 8270 5850 8276
mp 6600 8277 6620
mp 6042 8278 7146
subst 8181 8182 8038 8267 8279
spec 197 96 262
subst 5161 1632 8038 8280 8281
mp 8161 8180 8282
mp 6226 8283 7090
subst 6444 8039 7852 8160 8284
mp 8014 8036 8285
mp 6599 8286 6681
subst 7848 7853 7696 8013 8287
mp 7825 7847 8288
mp 6948 8289 7014
subst 7693 7697 7485 7824 8290
mp 7670 7692 8291
mp 6835 8292 7058
subst 7471 7486 7309 7669 8293
mp 7470 7484 8294
subst 7305 7310 5839 7469 8295
spec 197 5770 262
subst 7302 7303 5839 8296 8297
mp 7279 7301 8298
= 1 6687
spec 4679 6687 4680
= 1 6072
spec 4684 6072 4685
= 1 6071
spec 4689 6071 4690
= 1 5846
spec 4694 5846 4695
spec 4699 1 4700
mp 4702 8308 4708
mp 8306 8307 8309
mp 8304 8305 8310
mp 8302 8303 8311
mp 8300 8301 8312
mp 7278 8299 8313
subst 5834 7153 5839 7277 8314
subst 5834 5839 5825 7151 8315
mp 5831 5832 8316
intro 8317
mp 5783 5829 8318
+ 5773 0
= 8320 5760
imp 8321 83
all 8322
imp 8323 83
+ 5790 0
= 8325 5785
imp 8326 83
all 8327
imp 8328 83
+ 5785 8
= 5796 8330
imp 8331 83
all 8332
imp 8333 83
imp 5457 8334
imp 8329 8335
+ 6056 0
= 8337 5808
imp 8338 83
all 8339
imp 8340 83
+ 6058 0
+ 5808 8
= 8342 8343
imp 8344 83
all 8345
imp 8346 83
imp 92 8347
imp 8341 8348
all 8349
+ 270 267
+ 8351 207
+ 8352 0
= 8353 96
imp 8354 83
all 8355
imp 8356 83
+ 8352 20
+ 8358 0
= 8359 119
imp 8360 83
all 8361
imp 8362 83
imp 92 8363
imp 8357 8364
all 8365
all 8366
spec 128 5824 262
spec 8367 5769 8368
spec 8350 96 8369
spec 8336 0 8370
+ 5772 0
= 8372 5759
imp 8373 83
all 8374
imp 8375 83
+ 5789 0
= 8377 5784
imp 8378 83
all 8379
imp 8380 83
+ 5784 8
= 8325 8382
imp 8383 83
all 8384
imp 8385 83
imp 105 8386
imp 8381 8387
+ 6055 0
= 8389 5807
imp 8390 83
all 8391
imp 8392 83
+ 6240 0
+ 5807 8
= 8394 8395
imp 8396 83
all 8397
imp 8398 83
imp 92 8399
imp 8393 8400
all 8401
+ 8351 0
= 8403 96
imp 8404 83
all 8405
imp 8406 83
+ 8351 20
+ 8408 0
= 8409 119
imp 8410 83
all 8411
imp 8412 83
imp 92 8413
imp 8407 8414
all 8415
all 8416
spec 128 5823 262
spec 8417 5768 8418
spec 8402 8 8419
spec 8388 20 8420
+ 5729 0
= 8422 207
imp 8423 83
all 8424
imp 8425 83
= 5498 4581
imp 8427 83
all 8428
imp 8429 83
= 229 265
imp 8431 83
all 8432
imp 8433 83
+ 4581 0
= 8435 8
imp 8436 83
all 8437
imp 8438 83
+ 265 8
= 8377 8440
imp 8441 83
all 8442
imp 8443 83
imp 8439 8444
imp 8434 8445
= 4897 267
imp 8447 83
all 8448
imp 8449 83
+ 1973 0
+ 267 8
= 8451 8452
imp 8453 83
all 8454
imp 8455 83
imp 92 8456
imp 8450 8457
all 8458
+ 270 0
= 8460 96
imp 8461 83
all 8462
imp 8463 83
+ 270 20
+ 8465 0
= 8466 119
imp 8467 83
all 8468
imp 8469 83
imp 92 8470
imp 8464 8471
all 8472
all 8473
spec 128 244 262
spec 8474 5729 8475
spec 8459 131 8476
spec 8446 111 8477
= 244 5729
spec 5637 5729 5638
= 0 4581
refl 5729
law 8482
subst 8481 5729 244 262 8483
mp 8479 8480 8484
mp 8430 8478 8485
imp 6439 8439
spec 94 131 262
spec 8487 111 8488
mp 5743 8489 262
mp 8426 8486 8490
mp 8376 8421 8491
mp 5719 8492 262
mp 8324 8371 8493
mp 347 8494 262
mp 5779 8319 8495
mp 5767 5771 8496
intro 8497
mp 5750 5758 8498
intro 8499
intro 8500
intro 8501
gen 8502
gen 8503
gen 8504
gen 8505
gen 8506
spec 5749 246 8507
spec 5741 206 8508
spec 5728 207 8509
spec 5712 111 8510
spec 5697 96 8511
mp 5684 8512 262
mp 266 8513 262
mp 240 8514 262
mp 250 262 8515
mp 251 5683 8516
intro 8517
mp 240 262 262
mp 242 8518 8519
intro 8520
imp 4901 83
= 11 246
imp 8523 83
all 8524
imp 8525 83
imp 8522 8526
spec 184 207 262
spec 8527 111 8528
mp 261 8529 262
mp 240 8521 8530
mp 187 262 8531
intro 8532
= 96 206
imp 323 274
imp 8534 8535
imp 271 8536
imp 269 8537
= 111 246
= 8 241
imp 8540 286
imp 8539 8541
imp 283 8542
imp 281 8543
all 8544
= 20 268
= 8 228
imp 8547 187
imp 8546 8548
imp 296 8549
imp 294 8550
all 8551
all 8552
= 20 280
imp 259 187
imp 8554 8555
imp 309 8556
imp 307 8557
all 8558
all 8559
all 8560
imp 273 8555
imp 322 8562
imp 320 8563
all 8564
all 8565
all 8566
all 8567
imp 332 8562
imp 331 8569
all 8570
all 8571
all 8572
all 8573
all 8574
+ 364 207
+ 8576 244
+ 8577 96
s 8578
+ 8579 0
= 8580 8578
imp 8581 83
all 8582
imp 8583 83
+ 374 111
+ 8585 258
+ 8586 20
spec 143 8587 262
= 384 8578
imp 8589 83
all 8590
imp 8591 83
= 8580 383
imp 8593 83
all 8594
imp 8595 83
+ 394 206
+ 8597 241
+ 8598 111
s 8599
+ 8600 0
= 8601 404
imp 8602 83
all 8603
imp 8604 83
= 8601 8
imp 8606 83
all 8607
imp 8608 83
imp 413 8609
imp 8605 8610
+ 420 246
+ 8612 228
+ 8613 207
s 8614
+ 8615 0
= 8616 20
imp 8617 83
all 8618
imp 8619 83
= 8616 8
imp 8621 83
all 8622
imp 8623 83
imp 92 8624
imp 8620 8625
all 8626
s 8587
spec 109 8628 262
spec 8627 440 8629
spec 8611 8587 8630
+ 8628 1
= 8632 440
spec 8594 1 262
+ 8579 1
= 8635 0
= 8628 462
= 8579 3398
= 8635 3401
imp 3400 8639
imp 8638 8640
= 8600 8
+ 8600 1
= 8643 11
imp 3400 8644
imp 8642 8645
all 8646
= 8615 8
+ 8615 20
= 8649 11
imp 187 8650
imp 8648 8651
all 8652
all 8653
spec 194 8628 262
spec 8654 1 8655
spec 8647 462 8656
spec 8641 3133 8657
= 8579 0
+ 54 8587
+ 54 8578
= 8661 0
= 8587 3426
= 8578 0
= 8661 2221
imp 8664 8665
imp 2220 8666
= 8599 0
+ 54 8599
= 8669 11
imp 8668 8670
imp 2225 8671
all 8672
spec 2237 8587 2238
spec 8673 1986 8674
spec 8667 3426 8675
mp 2218 8676 2307
= 8586 3644
= 8577 3727
= 8578 3729
imp 274 8680
imp 8679 8681
= 8598 8
= 8599 11
imp 286 8684
imp 8683 8685
all 8686
= 8613 8
+ 8613 20
= 8689 11
imp 187 8690
imp 8688 8691
all 8692
all 8693
spec 194 8586 262
spec 8694 20 8695
spec 8687 3644 8696
spec 8682 1176 8697
= 8577 0
+ 199 7700
+ 450 8700
+ 55 8701
+ 51 6837
+ 8702 8703
+ 8701 6837
= 8705 3643
+ 472 7709
+ 451 8707
+ 199 6275
+ 8708 8709
= 8710 3648
+ 55 8708
+ 51 8709
+ 8712 8713
= 8714 3651
imp 8711 8715
imp 606 8716
+ 473 7719
+ 452 8718
+ 472 6285
+ 8719 8720
= 8721 8
+ 55 8719
+ 51 8720
+ 8723 8724
= 8725 529
imp 8722 8726
imp 606 8727
all 8728
+ 474 7730
+ 453 8730
+ 473 6718
+ 8731 8732
= 8733 8
+ 55 8731
+ 51 8732
+ 8735 8736
= 8737 217
imp 8734 8738
imp 625 8739
all 8740
all 8741
+ 535 3985
+ 518 8743
+ 492 8744
+ 454 8745
+ 8746 96
= 8747 8
+ 55 8746
+ 8749 639
= 8750 217
imp 8748 8751
imp 625 8752
all 8753
all 8754
all 8755
spec 655 8701 668
spec 8756 6837 8757
spec 8742 54 8758
spec 8729 3643 8759
spec 8717 0 8760
mp 606 8761 674
+ 8700 6265
= 8763 1171
+ 8707 6275
= 8765 1180
+ 55 8707
+ 8767 6702
= 8768 3692
imp 8766 8769
imp 606 8770
+ 8718 6285
= 8772 8
+ 55 8718
+ 8774 6710
= 8775 529
imp 8773 8776
imp 606 8777
all 8778
+ 8730 6718
= 8780 8
+ 55 8730
+ 8782 6721
= 8783 217
imp 8781 8784
imp 625 8785
all 8786
all 8787
+ 8745 96
= 8789 8
+ 55 8745
+ 8791 639
= 8792 217
imp 8790 8793
imp 625 8794
all 8795
all 8796
all 8797
spec 655 8700 668
spec 8798 6265 8799
spec 8788 54 8800
spec 8779 1171 8801
spec 8771 8 8802
mp 606 8803 674
+ 7700 6264
= 8805 467
+ 7709 6274
= 8807 489
+ 51 7709
+ 8809 6322
= 8810 1282
imp 8808 8811
imp 908 8812
+ 7719 6284
= 8814 8
+ 51 7719
+ 8816 6330
= 8817 934
imp 8815 8818
imp 908 8819
all 8820
+ 7730 6717
= 8822 8
+ 51 7730
+ 8824 6761
= 8825 217
imp 8823 8826
imp 939 8827
all 8828
all 8829
+ 8744 96
= 8831 8
+ 51 8744
+ 8833 639
= 8834 217
imp 8832 8835
imp 939 8836
all 8837
all 8838
all 8839
spec 974 7700 975
spec 8840 6264 8841
spec 8830 1 8842
spec 8821 467 8843
spec 8813 20 8844
mp 908 8845 981
+ 7313 476
= 8847 466
+ 7323 494
= 8849 488
+ 7795 6364
= 8851 726
imp 8850 8852
imp 485 8853
+ 7334 520
= 8855 8
+ 7801 6372
= 8857 529
imp 8856 8858
imp 485 8859
all 8860
+ 7513 543
= 8862 8
+ 7808 6793
= 8864 217
imp 8863 8865
imp 534 8866
all 8867
all 8868
+ 8743 96
= 8870 8
+ 51 8743
+ 8872 566
= 8873 217
imp 8871 8874
imp 534 8875
all 8876
all 8877
all 8878
spec 582 7313 595
spec 8879 476 8880
spec 8869 54 8881
spec 8861 466 8882
spec 8854 96 8883
mp 485 8884 601
+ 7437 773
= 8886 772
imp 4129 8887
imp 606 8888
+ 7443 782
= 8890 529
imp 4135 8891
imp 606 8892
all 8893
+ 7633 791
= 8895 217
imp 4142 8896
imp 625 8897
all 8898
all 8899
+ 55 3985
+ 8901 639
= 8902 217
imp 4150 8903
imp 625 8904
all 8905
all 8906
all 8907
spec 655 1350 668
spec 8908 475 8909
spec 8900 54 8910
spec 8894 465 8911
spec 8889 111 8912
mp 606 8913 674
mp 4127 8914 4191
mp 8848 8885 8915
mp 8806 8846 8916
mp 8764 8804 8917
mp 8706 8762 8918
= 258 8703
= 8585 8702
+ 450 8708
= 8576 8922
+ 8922 0
= 8577 8924
imp 5161 8925
imp 8923 8926
= 8597 8
= 8598 11
imp 1983 8929
imp 8928 8930
all 8931
= 8612 8
+ 8612 20
= 8934 11
imp 187 8935
imp 8933 8936
all 8937
all 8938
spec 194 8585 262
spec 8939 258 8940
spec 8932 8702 8941
spec 8927 8703 8942
= 8576 0
+ 3954 1991
+ 3953 1990
= 8946 8701
+ 3958 1998
= 8948 8708
+ 3961 2002
= 8950 8712
imp 8949 8951
imp 606 8952
+ 3966 2010
= 8954 8
+ 3969 2014
= 8956 529
imp 8955 8957
imp 606 8958
all 8959
+ 3975 2023
= 8961 8
+ 3978 2027
= 8963 217
imp 8962 8964
imp 625 8965
all 8966
all 8967
spec 3999 1990 4000
spec 8968 54 8969
spec 8960 8701 8970
spec 8953 0 8971
mp 606 8972 674
+ 1353 1989
= 8974 8700
+ 1366 1997
= 8976 8707
+ 4010 2058
= 8978 8767
imp 8977 8979
imp 606 8980
+ 1383 2009
= 8982 8
+ 4017 2065
= 8984 529
imp 8983 8985
imp 606 8986
all 8987
+ 1401 2022
= 8989 8
+ 4025 2073
= 8991 217
imp 8990 8992
imp 625 8993
all 8994
all 8995
spec 4041 1989 4042
spec 8996 54 8997
spec 8988 8700 8998
spec 8981 8 8999
mp 606 9000 674
+ 1352 1988
= 9002 7700
+ 1365 1996
= 9004 7709
+ 1485 2100
= 9006 8809
imp 9005 9007
imp 908 9008
+ 1382 2008
= 9010 8
+ 1493 2107
= 9012 934
imp 9011 9013
imp 908 9014
all 9015
+ 1400 2021
= 9017 8
+ 1502 2115
= 9019 217
imp 9018 9020
imp 939 9021
all 9022
all 9023
spec 4080 1988 4081
spec 9024 1 9025
spec 9016 7700 9026
spec 9009 20 9027
mp 908 9028 981
+ 1351 1987
= 9030 7313
+ 1364 1995
= 9032 7323
+ 1530 2142
= 9034 7795
imp 9033 9035
imp 908 9036
+ 1381 2007
= 9038 8
+ 1538 2149
= 9040 934
imp 9039 9041
imp 908 9042
all 9043
+ 1399 2020
= 9045 8
+ 1547 2157
= 9047 217
imp 9046 9048
imp 939 9049
all 9050
all 9051
spec 4119 1987 4120
spec 9052 1 9053
spec 9044 7313 9054
spec 9037 96 9055
mp 908 9056 981
= 7618 1363
+ 1575 2180
= 9059 7437
imp 9058 9060
imp 485 9061
+ 1583 2185
= 9063 529
imp 7626 9064
imp 485 9065
all 9066
+ 1398 941
= 9068 8
+ 1592 2191
= 9070 217
imp 9069 9071
imp 534 9072
all 9073
all 9074
spec 4158 898 4159
spec 9075 54 9076
spec 9067 1350 9077
spec 9062 111 9078
mp 485 9079 601
spec 7650 207 7662
mp 606 9081 674
mp 606 9082 674
mp 7613 9080 9083
mp 9031 9057 9084
mp 9003 9029 9085
mp 8975 9001 9086
mp 8947 8973 9087
= 8576 4200
imp 1967 9089
imp 4199 9090
= 8597 11
imp 2226 9092
imp 4204 9093
all 9094
spec 4215 111 4216
spec 9095 3954 9096
spec 9091 1991 9097
mp 4197 9098 4662
mp 2217 9099 2400
subst 8944 8945 8702 9088 9100
mp 8921 8943 9101
+ 1986 1696
+ 479 1695
= 9104 6837
+ 497 1705
= 9106 8709
+ 2001 1709
= 9108 8713
imp 9107 9109
imp 908 9110
+ 523 1719
= 9112 8
+ 2013 1723
= 9114 934
imp 9113 9115
imp 908 9116
all 9117
+ 546 1734
= 9119 8
+ 2026 1738
= 9121 217
imp 9120 9122
imp 939 9123
all 9124
all 9125
spec 2047 1695 2048
spec 9126 1 9127
spec 9118 6837 9128
spec 9111 0 9129
mp 908 9130 981
= 6867 6275
= 6869 6702
imp 9132 9133
imp 908 9134
= 6876 934
imp 6875 9136
imp 908 9137
all 9138
+ 545 1733
= 9140 8
+ 629 1786
= 9142 217
imp 9141 9143
imp 939 9144
all 9145
all 9146
spec 2089 1694 2090
spec 9147 1 9148
spec 9139 6265 9149
spec 9135 8 9150
mp 908 9151 981
= 6896 6274
= 6898 6322
imp 9153 9154
imp 908 9155
= 6905 934
imp 6904 9157
imp 908 9158
all 9159
+ 544 1732
= 9161 8
+ 699 1831
= 9163 217
imp 9162 9164
imp 939 9165
all 9166
all 9167
spec 2131 1693 2132
spec 9168 1 9169
spec 9160 6264 9170
spec 9156 20 9171
mp 908 9172 981
= 6921 6364
imp 3033 9174
imp 485 9175
= 6926 529
imp 3039 9177
imp 485 9178
all 9179
+ 745 1876
= 9181 217
imp 3046 9182
imp 534 9183
all 9184
all 9185
spec 3560 899 3561
spec 9186 54 9187
spec 9180 476 9188
spec 9176 96 9189
mp 485 9190 601
mp 3031 9191 3078
mp 6890 9173 9192
mp 6861 9152 9193
mp 9105 9131 9194
= 1984 2221
imp 286 9196
imp 2220 9197
spec 8274 1986 8275
spec 9198 1696 9199
mp 2218 9200 2307
mp 1958 9201 2484
subst 8181 9103 8703 9195 9202
subst 5161 1632 8703 9203 8281
mp 8920 9102 9204
subst 8699 8704 3644 8919 9205
mp 8678 8698 9206
mp 1320 9207 2867
subst 8664 3645 3426 3725 9208
mp 8663 8677 9209
subst 8662 3427 462 3627 9210
spec 197 8587 262
subst 8659 8660 462 9211 9212
mp 8637 8658 9213
mp 3396 9214 4714
subst 8636 3134 462 3395 9215
subst 8636 462 440 3132 9216
mp 8633 8634 9217
intro 9218
mp 8596 8631 9219
= 4721 8577
imp 9221 83
all 9222
imp 9223 83
= 4726 8598
imp 9225 83
all 9226
imp 9227 83
+ 8598 8
= 409 9229
imp 9230 83
all 9231
imp 9232 83
imp 166 9233
imp 9228 9234
= 4738 8613
imp 9236 83
all 9237
imp 9238 83
+ 8613 8
= 4743 9240
imp 9241 83
all 9242
imp 9243 83
imp 92 9244
imp 9239 9245
all 9246
spec 4770 8586 4771
spec 9247 147 9248
spec 9235 20 9249
= 28 244
imp 9251 83
all 9252
imp 9253 83
= 4779 8576
imp 9255 83
all 9256
imp 9257 83
= 4784 8597
imp 9259 83
all 9260
imp 9261 83
+ 8597 8
= 4726 9263
imp 9264 83
all 9265
imp 9266 83
imp 105 9267
imp 9262 9268
= 4796 8612
imp 9270 83
all 9271
imp 9272 83
+ 8612 8
= 4801 9274
imp 9275 83
all 9276
imp 9277 83
imp 92 9278
imp 9273 9279
all 9280
spec 4824 8585 4825
spec 9281 8 9282
spec 9269 258 9283
= 97 207
imp 9285 83
all 9286
imp 9287 83
spec 4849 111 4881
mp 4837 9289 4960
spec 4962 111 4963
mp 273 9291 262
mp 9288 9290 9292
mp 9258 9284 9293
spec 4968 258 4969
mp 259 9295 262
mp 9254 9294 9296
mp 9224 9250 9297
mp 359 9298 262
mp 8592 9220 9299
mp 8584 8588 9300
intro 9301
mp 360 362 9302
mp 105 355 9303
+ 8577 258
+ 9305 0
= 9306 4994
imp 9307 83
all 9308
imp 9309 83
= 4996 9305
imp 9311 83
all 9312
imp 9313 83
+ 8598 244
= 5015 9315
imp 9316 83
all 9317
imp 9318 83
+ 9315 0
= 9320 8
imp 9321 83
all 9322
imp 9323 83
imp 9324 5029
imp 9319 9325
+ 8586 130
spec 5045 9327 5048
spec 9326 5001 9328
= 5051 9327
spec 9312 1 262
= 0 9305
= 9305 0
= 9305 3729
imp 5157 9334
imp 8679 9335
= 9315 11
imp 5161 9337
imp 8683 9338
all 9339
spec 8694 130 8695
spec 9340 3644 9341
spec 9336 5060 9342
mp 8678 9343 9206
mp 5156 9344 5265
subst 9333 5061 462 5155 9345
refl 9327
law 9347
subst 9332 9327 462 9346 9348
subst 5055 462 9327 9349 5382
mp 9330 9331 9350
intro 9351
mp 9314 9329 9352
+ 8577 0
= 9354 382
imp 9355 83
all 9356
imp 9357 83
+ 8598 0
= 9359 403
imp 9360 83
all 9361
imp 9362 83
= 9320 5397
imp 9364 83
all 9365
imp 9366 83
imp 4989 9367
imp 9363 9368
+ 8613 0
= 9370 883
imp 9371 83
all 9372
imp 9373 83
+ 8689 0
= 9375 5410
imp 9376 83
all 9377
imp 9378 83
imp 92 9379
imp 9374 9380
all 9381
+ 5418 268
+ 9383 263
+ 9384 0
= 9385 96
imp 9386 83
all 9387
imp 9388 83
+ 9384 20
+ 9390 0
= 9391 119
imp 9392 83
all 9393
imp 9394 83
imp 92 9395
imp 9389 9396
all 9397
all 9398
spec 128 8586 262
spec 9399 439 9400
spec 9382 130 9401
spec 9369 0 9402
= 245 20
imp 9404 83
all 9405
imp 9406 83
+ 8576 0
= 9408 381
imp 9409 83
all 9410
imp 9411 83
+ 8597 0
= 9413 402
imp 9414 83
all 9415
imp 9416 83
= 5498 8
imp 9418 83
all 9419
imp 9420 83
= 9359 5458
imp 9422 83
all 9423
imp 9424 83
imp 9421 9425
imp 9417 9426
+ 8612 0
= 9428 882
imp 9429 83
all 9430
imp 9431 83
+ 8934 0
= 9433 5471
imp 9434 83
all 9435
imp 9436 83
imp 92 9437
imp 9432 9438
all 9439
+ 9383 0
= 9441 96
imp 9442 83
all 9443
imp 9444 83
+ 9383 20
+ 9446 0
= 9447 119
imp 9448 83
all 9449
imp 9450 83
imp 92 9451
imp 9445 9452
all 9453
all 9454
spec 128 8585 262
spec 9455 438 9456
spec 9440 258 9457
spec 9427 8 9458
= 236 96
imp 9460 83
all 9461
imp 9462 83
= 5562 8
imp 9464 83
all 9465
imp 9466 83
= 9413 5517
imp 9468 83
all 9469
imp 9470 83
imp 9467 9471
imp 5512 9472
spec 5537 111 5554
spec 9473 20 9474
mp 5507 9475 5634
= 111 20
imp 1967 9467
spec 94 111 262
spec 9478 20 9479
subst 5640 20 111 262 5642
mp 9477 9480 9481
mp 9463 9476 9482
mp 9412 9459 9483
imp 5161 9421
spec 94 258 262
spec 9485 8 9486
subst 5650 8 258 262 5652
mp 4575 9487 9488
mp 9407 9484 9489
mp 9358 9403 9490
mp 4984 9491 262
mp 9310 9353 9492
mp 5000 5002 9493
intro 9494
mp 4985 4993 9495
mp 343 9304 9496
intro 9497
intro 9498
intro 9499
intro 9500
gen 9501
gen 9502
gen 9503
gen 9504
gen 9505
gen 9506
spec 8575 246 9507
spec 8568 207 9508
spec 8561 96 9509
spec 8553 20 9510
spec 8545 8 9511
spec 8538 0 9512
mp 266 9513 262
mp 264 9514 262
mp 234 9515 262
mp 259 9516 262
intro 9517
= 4897 206
imp 9519 83
all 9520
imp 9521 83
= 5583 8
imp 9523 83
all 9524
imp 9525 83
imp 9522 9526
imp 5686 9527
imp 5685 9528
= 8460 20
imp 9530 83
all 9531
imp 9532 83
= 5597 8
imp 9534 83
all 9535
imp 9536 83
imp 9533 9537
imp 5700 9538
imp 5699 9539
all 9540
= 4980 20
imp 9542 83
all 9543
imp 9544 83
+ 293 0
= 9546 8
imp 9547 83
all 9548
imp 9549 83
imp 9545 9550
imp 5715 9551
imp 5714 9552
all 9553
all 9554
imp 9545 347
imp 5731 9556
imp 5730 9557
all 9558
all 9559
all 9560
imp 5743 9556
imp 5742 9562
all 9563
all 9564
all 9565
all 9566
imp 5735 83
spec 183 96 361
s 5774
+ 9570 0
= 9571 5774
imp 9572 83
all 9573
imp 9574 83
spec 143 5825 262
+ 5759 258
+ 9577 9
+ 9578 0
= 9579 5774
imp 9580 83
all 9581
imp 9582 83
= 9571 9578
imp 9584 83
all 9585
imp 9586 83
s 5791
+ 9588 0
+ 5784 244
+ 9590 130
= 9589 9591
imp 9592 83
all 9593
imp 9594 83
+ 9591 0
= 9596 8
imp 9597 83
all 9598
imp 9599 83
= 9589 8
imp 9601 83
all 9602
imp 9603 83
imp 9600 9604
imp 9595 9605
+ 6056 206
s 9607
+ 9608 0
= 9609 20
imp 9610 83
all 9611
imp 9612 83
= 9609 8
imp 9614 83
all 9615
imp 9616 83
imp 92 9617
imp 9613 9618
all 9619
+ 5768 130
+ 9621 147
s 5825
spec 109 9623 262
spec 9620 9622 9624
spec 9606 5825 9625
+ 9623 1
= 9627 9622
spec 9585 1 262
+ 9570 1
= 9630 0
+ 453 456
+ 452 9632
+ 451 9633
+ 450 9634
+ 55 9635
= 0 9578
= 9578 0
+ 51 5838
+ 55 6453
+ 9639 9640
+ 5838 6453
= 9642 9635
+ 51 468
+ 55 478
+ 9644 9645
+ 55 460
= 9646 9647
imp 604 9648
imp 485 9649
= 607 8
+ 987 4278
= 9652 529
imp 9651 9653
imp 485 9654
all 9655
+ 995 4285
= 9657 217
imp 617 9658
imp 534 9659
all 9660
all 9661
+ 1004 566
= 9663 217
imp 7172 9664
imp 534 9665
all 9666
all 9667
all 9668
spec 582 5838 595
spec 9669 6453 9670
spec 9662 54 9671
spec 9656 9635 9672
spec 9650 0 9673
mp 485 9674 601
+ 5837 6452
= 9676 9634
+ 5915 6496
+ 55 459
= 9678 9679
imp 677 9680
imp 606 9681
= 678 8
= 682 529
imp 9683 9684
imp 606 9685
all 9686
= 691 217
imp 688 9688
imp 625 9689
all 9690
all 9691
spec 7210 6452 7211
spec 9692 54 9693
spec 9687 9634 9694
spec 9682 8 9695
mp 606 9696 674
+ 5836 6257
= 9698 9633
+ 5959 6529
+ 55 458
= 9700 9701
imp 723 9702
imp 606 9703
= 724 8
= 728 529
imp 9705 9706
imp 606 9707
all 9708
= 737 217
imp 734 9710
imp 625 9711
all 9712
all 9713
spec 7241 6257 7242
spec 9714 54 9715
spec 9709 9633 9716
spec 9704 20 9717
mp 606 9718 674
+ 5835 6256
= 9720 9632
+ 6001 6397
+ 55 457
= 9722 9723
imp 769 9724
imp 606 9725
= 770 8
= 774 529
imp 9727 9728
imp 606 9729
all 9730
= 783 217
imp 780 9732
imp 625 9733
all 9734
all 9735
spec 7267 6256 7268
spec 9736 54 9737
spec 9731 9632 9738
spec 9726 96 9739
mp 606 9740 674
spec 822 111 845
mp 606 9742 674
mp 815 9743 858
mp 9721 9741 9744
mp 9699 9719 9745
mp 9677 9697 9746
mp 9643 9675 9747
= 147 9640
= 9621 9639
= 9577 896
+ 896 0
= 9578 9752
imp 869 9753
imp 9751 9754
= 9590 8
= 9591 11
imp 875 9757
imp 9756 9758
all 9759
+ 5807 241
= 9761 8
+ 9761 20
= 9763 11
imp 187 9764
imp 9762 9765
all 9766
all 9767
spec 194 9621 262
spec 9768 147 9769
spec 9760 9639 9770
spec 9755 9640 9771
= 9577 0
+ 7696 6686
+ 7695 6259
= 9775 5838
+ 7701 6265
= 9777 468
+ 7704 6694
= 9779 9644
imp 9778 9780
imp 908 9781
+ 7710 6275
= 9783 8
+ 7713 6702
= 9785 934
imp 9784 9786
imp 908 9787
all 9788
+ 7720 6285
= 9790 8
+ 7723 6710
= 9792 217
imp 9791 9793
imp 939 9794
all 9795
all 9796
spec 7741 6259 7742
spec 9797 1 9798
spec 9789 5838 9799
spec 9782 0 9800
mp 908 9801 981
+ 7694 6258
= 9803 5837
+ 7752 6315
= 9805 5915
imp 8806 9806
imp 606 9807
= 8807 8
+ 7759 6322
= 9810 529
imp 9809 9811
imp 606 9812
all 9813
+ 7767 6330
= 9815 217
imp 8815 9816
imp 625 9817
all 9818
all 9819
spec 7783 6258 7784
spec 9820 54 9821
spec 9814 5837 9822
spec 9808 8 9823
mp 606 9824 674
+ 7306 6257
= 9826 5836
+ 7790 6357
= 9828 5959
imp 8848 9829
imp 485 9830
= 8849 8
= 8851 529
imp 9832 9833
imp 485 9834
all 9835
= 8857 217
imp 8856 9837
imp 534 9838
all 9839
all 9840
spec 7815 6257 7816
spec 9841 54 9842
spec 9836 5836 9843
spec 9831 20 9844
mp 485 9845 601
+ 7431 6397
= 9847 6001
imp 4127 9848
imp 606 9849
= 8886 529
imp 6402 9851
imp 606 9852
all 9853
= 8890 217
imp 4135 9855
imp 625 9856
all 9857
all 9858
spec 7640 6256 7641
spec 9859 54 9860
spec 9854 5835 9861
spec 9850 96 9862
mp 606 9863 674
mp 6395 9864 6431
mp 9827 9846 9865
mp 9804 9825 9866
mp 9776 9802 9867
= 9577 7828
imp 5157 9869
imp 7827 9870
= 9590 11
imp 5161 9872
imp 7832 9873
all 9874
spec 7843 130 7844
spec 9875 7696 9876
spec 9871 6686 9877
mp 7825 9878 8288
mp 6836 9879 7017
subst 9773 9774 9639 9868 9880
mp 9750 9772 9881
+ 6454 6688
+ 6453 6687
= 9884 6453
+ 6463 6695
= 9886 9645
imp 2972 9887
imp 485 9888
= 2973 8
= 4621 529
imp 9890 9891
imp 485 9892
all 9893
= 4625 217
imp 2981 9895
imp 534 9896
all 9897
all 9898
spec 7352 6687 7353
spec 9899 54 9900
spec 9894 6453 9901
spec 9889 0 9902
mp 485 9903 601
+ 6452 6072
= 9905 6452
+ 6496 6739
= 9907 6496
imp 3003 9908
imp 908 9909
= 3004 8
= 3006 934
imp 9911 9912
imp 908 9913
all 9914
= 3012 217
imp 3011 9916
imp 939 9917
all 9918
all 9919
spec 6520 6072 6521
spec 9920 1 9921
spec 9915 6452 9922
spec 9910 8 9923
mp 908 9924 981
+ 6529 6168
= 9926 6529
imp 3031 9927
imp 908 9928
= 3034 934
imp 6781 9930
imp 908 9931
all 9932
= 3040 217
imp 3039 9934
imp 939 9935
all 9936
all 9937
spec 6553 6071 6554
spec 9938 1 9939
spec 9933 6257 9940
spec 9929 20 9941
mp 908 9942 981
mp 6776 9943 6831
mp 9906 9925 9944
mp 9885 9904 9945
= 2924 6601
imp 88 9947
imp 2242 9948
spec 2236 6454 3087
spec 9949 6688 9950
mp 6600 9951 6620
mp 6835 9952 7058
subst 2925 9883 9640 9946 9953
subst 869 196 9640 9954 3126
mp 9749 9882 9955
subst 9638 9641 9636 9748 9956
refl 9622
law 9958
subst 9637 9622 9636 9957 9959
+ 9636 7152
+ 9635 6687
= 9962 9635
+ 9647 7156
= 9964 9647
imp 3195 9965
imp 606 9966
= 3196 8
= 3198 529
imp 9968 9969
imp 606 9970
all 9971
= 3205 217
imp 3203 9973
imp 625 9974
all 9975
all 9976
+ 3161 96
= 9978 8
+ 3212 639
= 9980 217
imp 9979 9981
imp 625 9982
all 9983
all 9984
all 9985
spec 655 9635 668
spec 9986 6687 9987
spec 9977 54 9988
spec 9972 9635 9989
spec 9967 0 9990
mp 606 9991 674
+ 9634 6072
= 9993 9634
+ 9679 6739
= 9995 9679
imp 3236 9996
imp 606 9997
= 3237 8
= 3239 529
imp 9999 10000
imp 606 10001
all 10002
= 3246 217
imp 3244 10004
imp 625 10005
all 10006
all 10007
+ 3160 96
= 10009 8
+ 3253 639
= 10011 217
imp 10010 10012
imp 625 10013
all 10014
all 10015
all 10016
spec 655 9634 668
spec 10017 6072 10018
spec 10008 54 10019
spec 10003 9634 10020
spec 9998 8 10021
mp 606 10022 674
+ 9633 6071
= 10024 9633
+ 9701 6168
= 10026 9701
imp 3277 10027
imp 606 10028
= 3278 8
= 3280 529
imp 10030 10031
imp 606 10032
all 10033
= 3287 217
imp 3285 10035
imp 625 10036
all 10037
all 10038
+ 3159 96
= 10040 8
+ 3294 639
= 10042 217
imp 10041 10043
imp 625 10044
all 10045
all 10046
all 10047
spec 655 9633 668
spec 10048 6071 10049
spec 10039 54 10050
spec 10034 9633 10051
spec 10029 20 10052
mp 606 10053 674
+ 9632 5846
= 10055 9632
+ 9723 6193
= 10057 9723
imp 3318 10058
imp 606 10059
= 3319 8
= 3321 529
imp 10061 10062
imp 606 10063
all 10064
= 3328 217
imp 3326 10066
imp 625 10067
all 10068
all 10069
+ 3158 96
= 10071 8
+ 3335 639
= 10073 217
imp 10072 10074
imp 625 10075
all 10076
all 10077
all 10078
spec 655 9632 668
spec 10079 5846 10080
spec 10070 54 10081
spec 10065 9632 10082
spec 10060 96 10083
mp 606 10084 674
spec 3363 111 3386
mp 606 10086 674
mp 3359 10087 3389
mp 10056 10085 10088
mp 10025 10054 10089
mp 9994 10023 10090
mp 9963 9992 10091
= 9623 9636
= 9570 461
+ 461 0
= 9630 10095
imp 3400 10096
imp 10094 10097
= 9588 8
+ 9588 1
= 10100 11
imp 3400 10101
imp 10099 10102
all 10103
= 9608 8
+ 9608 20
= 10106 11
imp 187 10107
imp 10105 10108
all 10109
all 10110
spec 194 9623 262
spec 10111 1 10112
spec 10104 9636 10113
spec 10098 7152 10114
= 9570 0
+ 54 5825
+ 54 5774
= 10118 0
+ 6454 5839
+ 6453 5838
= 10121 9635
+ 6463 5862
= 10123 9647
imp 3460 10124
imp 485 10125
= 3461 8
= 3463 529
imp 10127 10128
imp 485 10129
all 10130
= 3469 217
imp 3468 10132
imp 534 10133
all 10134
all 10135
spec 7352 5838 7353
spec 10136 54 10137
spec 10131 9635 10138
spec 10126 0 10139
mp 485 10140 601
+ 6452 5837
= 10142 9634
+ 6496 5915
= 10144 9679
imp 3496 10145
imp 485 10146
= 3497 8
= 3499 529
imp 10148 10149
imp 485 10150
all 10151
= 3505 217
imp 3504 10153
imp 534 10154
all 10155
all 10156
spec 7391 5837 7392
spec 10157 54 10158
spec 10152 9634 10159
spec 10147 8 10160
mp 485 10161 601
+ 6257 5836
= 10163 9633
+ 6529 5959
= 10165 9701
imp 3532 10166
imp 485 10167
= 3533 8
= 3535 529
imp 10169 10170
imp 485 10171
all 10172
= 3541 217
imp 3540 10174
imp 534 10175
all 10176
all 10177
spec 6938 5836 6939
spec 10178 54 10179
spec 10173 9633 10180
spec 10168 20 10181
mp 485 10182 601
+ 6256 5835
= 10184 9632
+ 6397 6001
= 10186 9723
imp 3568 10187
imp 485 10188
= 3569 8
= 3571 529
imp 10190 10191
imp 485 10192
all 10193
= 3577 217
imp 3576 10195
imp 534 10196
all 10197
all 10198
spec 7456 5835 7457
spec 10199 54 10200
spec 10194 9632 10201
spec 10189 96 10202
mp 485 10203 601
spec 3600 111 3613
mp 485 10205 601
mp 3596 10206 3621
mp 10185 10204 10207
mp 10164 10183 10208
mp 10143 10162 10209
mp 10122 10141 10210
= 5825 5839
= 10118 6601
imp 5841 10213
imp 2242 10214
= 5791 0
+ 54 5791
= 10217 11
imp 10216 10218
imp 2225 10219
all 10220
spec 2237 5825 2238
spec 10221 6454 10222
spec 10215 5839 10223
mp 6600 10224 6620
mp 10212 10225 7148
subst 10119 10120 9636 10211 10226
spec 197 5825 262
subst 10116 10117 9636 10227 10228
mp 10093 10115 10229
mp 7278 10230 8313
subst 9631 9961 9636 10092 10231
subst 9631 9636 9622 9960 10232
mp 9628 9629 10233
intro 10234
mp 9587 9626 10235
+ 9577 0
= 10237 5773
imp 10238 83
all 10239
imp 10240 83
+ 9590 0
= 10242 5790
imp 10243 83
all 10244
imp 10245 83
+ 5790 8
= 9596 10247
imp 10248 83
all 10249
imp 10250 83
imp 166 10251
imp 10246 10252
+ 9761 0
= 10254 6056
imp 10255 83
all 10256
imp 10257 83
+ 9763 0
+ 6056 8
= 10259 10260
imp 10261 83
all 10262
imp 10263 83
imp 92 10264
imp 10258 10265
all 10266
+ 279 268
+ 10268 228
+ 10269 0
= 10270 96
imp 10271 83
all 10272
imp 10273 83
+ 10269 20
+ 10275 0
= 10276 119
imp 10277 83
all 10278
imp 10279 83
imp 92 10280
imp 10274 10281
all 10282
all 10283
spec 128 9621 262
spec 10284 5824 10285
spec 10267 147 10286
spec 10253 96 10287
+ 5759 0
= 10289 5772
imp 10290 83
all 10291
imp 10292 83
+ 5784 0
= 10294 5789
imp 10295 83
all 10296
imp 10297 83
+ 5789 8
= 10242 10299
imp 10300 83
all 10301
imp 10302 83
imp 4989 10303
imp 10298 10304
+ 5807 0
= 10306 6055
imp 10307 83
all 10308
imp 10309 83
+ 7838 0
+ 6055 8
= 10311 10312
imp 10313 83
all 10314
imp 10315 83
imp 92 10316
imp 10310 10317
all 10318
+ 10268 0
= 10320 96
imp 10321 83
all 10322
imp 10323 83
+ 10268 20
+ 10325 0
= 10326 119
imp 10327 83
all 10328
imp 10329 83
imp 92 10330
imp 10324 10331
all 10332
all 10333
spec 128 5768 262
spec 10334 5823 10335
spec 10319 130 10336
spec 10305 8 10337
= 236 5729
imp 10339 83
all 10340
imp 10341 83
= 8435 241
imp 10343 83
all 10344
imp 10345 83
+ 265 0
= 10347 228
imp 10348 83
all 10349
imp 10350 83
+ 228 8
= 10294 10352
imp 10353 83
all 10354
imp 10355 83
imp 9467 10356
imp 10351 10357
+ 267 0
= 10359 263
imp 10360 83
all 10361
imp 10362 83
+ 8027 0
+ 263 8
= 10364 10365
imp 10366 83
all 10367
imp 10368 83
imp 92 10369
imp 10363 10370
all 10371
+ 279 0
= 10373 96
imp 10374 83
all 10375
imp 10376 83
+ 279 20
+ 10378 0
= 10379 119
imp 10380 83
all 10381
imp 10382 83
imp 92 10383
imp 10377 10384
all 10385
all 10386
spec 128 5729 262
spec 10387 244 10388
spec 10372 111 10389
spec 10358 131 10390
= 10347 8
imp 10392 83
all 10393
imp 10394 83
imp 6444 10395
spec 94 5729 262
spec 10396 244 10397
mp 5742 10398 262
mp 10346 10391 10399
= 111 131
spec 9478 131 9479
= 0 5729
refl 131
law 10404
subst 10403 131 111 262 10405
mp 10401 10402 10406
mp 10342 10400 10407
mp 10293 10338 10408
mp 9545 10409 262
mp 10241 10288 10410
mp 5735 10411 262
mp 9583 10236 10412
mp 9575 9576 10413
intro 10414
mp 9568 9569 10415
intro 10416
intro 10417
intro 10418
gen 10419
gen 10420
gen 10421
gen 10422
gen 10423
spec 9567 246 10424
spec 9561 206 10425
spec 9555 207 10426
spec 9541 111 10427
spec 9529 96 10428
mp 5684 10429 262
mp 266 10430 262
mp 233 10431 262
mp 257 262 10432
mp 259 9518 10433
intro 10434
mp 233 262 262
mp 234 10435 10436
mp 187 262 10437
intro 10438
mp 261 8533 10439
intro 10440
dne 10441
intro 10442
imp 260 83
imp 252 10444
mp 260 262 262
intro 10446
intro 10447
mp 10445 262 10448
intro 10449
dne 10450
mp 260 10443 10451
intro 10452
mp 252 262 262
intro 10454
intro 10455
mp 10445 262 10456
intro 10457
dne 10458
mp 252 10453 10459
intro 10460
imp 243 83
imp 235 10462
mp 243 262 262
intro 10464
intro 10465
mp 10463 262 10466
intro 10467
dne 10468
mp 243 10461 10469
intro 10470
mp 235 262 262
intro 10472
intro 10473
mp 10463 262 10474
intro 10475
dne 10476
mp 235 10471 10477
intro 10478
intro 10479
intro 10480
intro 10481
intro 10482
gen 10483
gen 10484
gen 10485
gen 10486
gen 10487
gen 10488
gen 10489
gen 10490
intro 10491
* 246 8
+ 10493 207
* 206 8
+ 10495 111
+ 10494 10496
= 10497 0
* 208 0
+ 10499 210
+ 246 206
* 10501 8
+ 207 111
+ 10502 10503
= 10504 0
+ 70 210
* 96 8
+ 10507 10503
+ 10507 0
= 10508 10509
refl 10506
law 10511
subst 10510 210 8 262 10512
+ 64 10503
= 10504 10514
refl 10500
law 10516
subst 10515 208 20 262 10517
subst 10505 10506 217 10513 10518
* 0 207
* 0 206
+ 96 111
+ 10521 10522
+ 10520 10523
= 0 10504
+ 10520 10521
+ 10526 10522
* 8 206
* 8 246
+ 10528 10529
+ 10530 0
+ 10529 0
+ 10528 10532
= 10531 10533
* 20 246
+ 10535 8
+ 10536 0
+ 10535 11
= 10537 10538
all 10539
spec 26 10520 262
spec 10540 10521 10541
spec 10534 10522 10542
+ 10526 210
+ 10530 10503
= 10545 10531
+ 0 207
= 236 10547
spec 18 111 262
spec 10548 96 10549
refl 10544
law 10551
subst 10546 210 10522 10550 10552
+ 0 10503
= 10504 10554
= 10502 0
+ 207 206
* 10557 0
+ 206 246
* 10559 8
= 10560 0
+ 214 212
+ 10495 10493
= 10563 0
+ 10520 212
+ 10528 10493
+ 10528 0
= 10566 10567
* 246 0
* 0 246
= 10569 10570
spec 66 206 262
spec 10571 0 10572
refl 10565
law 10574
subst 10568 212 10521 10573 10575
+ 0 10493
= 10563 10577
= 212 10521
spec 66 207 262
spec 10579 0 10580
refl 10562
law 10582
subst 10578 214 10520 10581 10583
subst 10564 10565 10526 10576 10584
* 10559 0
+ 212 10569
= 10586 10587
* 4902 0
+ 10569 59
= 10589 10590
all 10591
spec 80 207 262
spec 10592 206 10593
spec 10588 0 10594
subst 10561 10562 10526 10585 10595
= 10502 64
+ 0 246
= 253 10598
spec 18 206 262
spec 10599 207 10600
refl 10499
law 10602
subst 10597 208 10557 10601 10603
subst 10556 10558 10526 10596 10604
subst 10555 10499 10526 10605 10517
subst 10505 10544 10527 10553 10606
subst 10505 10527 10524 10543 10607
subst 10525 10500 10524 10608 10517
+ 10521 111
+ 10520 96
+ 10610 10611
+ 10529 207
+ 10528 111
+ 10613 10614
= 10615 0
+ 10520 10522
+ 10521 10617
+ 10529 10567
= 10619 10533
* 20 268
+ 10621 11
+ 10621 0
+ 8 10623
= 10622 10624
all 10625
spec 37 10521 262
spec 10626 10520 10627
spec 10620 10522 10628
+ 111 10611
+ 10521 10630
+ 207 10614
+ 10529 10632
= 10633 10532
= 10632 0
+ 10520 210
+ 10528 10503
= 10637 10567
refl 10636
law 10639
subst 10638 210 10522 10550 10640
+ 207 10567
+ 10528 236
= 10642 10643
+ 206 11
+ 8 5562
= 10645 10646
all 10647
spec 37 111 262
spec 10648 10520 10649
spec 10644 96 10650
subst 10635 10636 10617 10641 10651
refl 10631
law 10653
subst 10634 10630 10617 10652 10654
+ 10613 0
+ 10529 236
= 10656 10657
+ 10621 8
+ 10659 0
= 10660 10622
all 10661
spec 26 10521 262
spec 10662 111 10663
spec 10658 10611 10664
subst 10616 10631 10618 10655 10665
subst 10616 10618 10524 10629 10666
+ 10610 215
+ 10613 10496
= 10669 10656
+ 0 111
= 10496 10671
refl 215
law 10673
subst 10672 214 10520 10581 10674
refl 10668
law 10676
subst 10670 215 10611 10675 10677
+ 0 10496
= 10497 10679
= 10494 10547
refl 213
law 10682
subst 10681 212 10521 10573 10683
refl 216
law 10685
subst 10680 213 10610 10684 10686
subst 10498 10668 10612 10678 10687
subst 10498 10612 10524 10667 10688
subst 10498 10524 10500 10609 10689
subst 10498 10500 217 10519 10690
intro 10691
intro 10692
gen 10693
gen 10694
gen 10695
gen 10696
gen 10697
gen 10698
gen 10699
mp 227 10492 10700
intro 10701
+ 472 8
= 0 10703
= 10703 0
spec 6 0 262
= 10703 16
refl 200
law 10708
subst 10707 199 1 2372 10709
subst 10705 5 0 10706 10710
subst 10704 200 0 10711 10709
subst 187 0 200 10712 262
intro 10713
gen 10714
gen 10715
gen 10716
mp 205 10702 10717
intro 10718
spec 18 0 262
spec 17 54 10720
+ 8 54
= 0 10722
= 10722 0
s 2
s 2880
= 10726 147
refl 10725
law 10728
subst 10727 2 0 3095 10729
addS 0 1
law 10731
subst 10724 10725 147 10730 10732
refl 3617
law 10734
subst 10723 3617 147 10733 10735
subst 869 3617 196 10721 10736
gen 10737
mp 198 10719 10738
intro 10739
= 210 0
+ 8 20
+ 20 96
= 10743 28
refl 10742
law 10745
subst 10744 20 0 262 10746
+ 0 96
= 210 10748
refl 188
law 10750
subst 10749 96 8 262 10751
subst 10741 10742 11 10747 10752
intro 10753
intro 10754
gen 10755
gen 10756
gen 10757
gen 10758
mp 195 10740 10759
intro 10760
imp 158 83
spec 180 0 262
spec 179 8 10763
mp 10762 10764 262
mp 166 262 10765
intro 10766
dne 10767
intro 10768
gen 10769
gen 10770
mp 185 10761 10771
intro 10772
= 0 8
imp 10774 83
spec 169 0 262
spec 168 8 10776
imp 105 83
imp 10778 343
spec 160 8 262
spec 10779 0 10780
mp 154 10781 262
mp 158 10777 10782
spec 4968 0 4969
refl 0
law 10785
subst 10774 0 8 262 10786
mp 88 10784 10787
mp 92 262 10788
intro 10789
mp 10775 10783 10790
intro 10791
gen 10792
gen 10793
mp 181 10773 10794
intro 10795
= 131 20
imp 10797 83
all 10798
imp 10799 83
spec 143 8 262
imp 92 4984
imp 9545 10802
imp 92 4989
imp 9407 10804
all 10805
spec 109 9 262
spec 10806 0 10807
spec 10803 8 10808
imp 187 83
imp 10810 4984
imp 105 10811
spec 169 8 262
spec 10812 0 10813
mp 92 10814 262
mp 162 10815 262
mp 166 10809 10816
mp 158 10817 262
mp 10800 10801 10818
intro 10819
dne 10820
intro 10821
intro 10822
gen 10823
gen 10824
mp 174 10796 10825
intro 10826
spec 152 0 262
mp 146 10828 262
= 245 96
imp 10830 83
all 10831
imp 10832 83
spec 10831 0 262
+ 244 8
= 10835 0
= 0 117
refl 119
law 10838
subst 10837 119 20 262 10839
subst 5640 20 119 10840 5642
= 10835 112
subst 5650 8 147 262 5652
+ 54 10748
+ 96 147
+ 111 9
= 0 10846
= 10846 0
+ 96 196
+ 111 2924
= 10850 0
+ 54 97
+ 111 8
+ 54 10853
= 10854 196
= 112 10671
spec 18 96 262
spec 10856 0 10857
refl 10852
law 10859
subst 10855 97 10748 10858 10860
+ 111 196
+ 54 112
= 10862 10863
+ 207 11
+ 8 236
= 10865 10866
all 10867
spec 37 96 262
spec 10868 54 10869
spec 10864 0 10870
subst 10851 10852 10844 10861 10871
= 10846 112
refl 10845
law 10874
subst 10873 147 196 10737 10875
subst 10848 10849 10844 10872 10876
subst 10847 10845 10844 10877 10875
+ 1632 0
+ 1984 8
= 10880 0
+ 1984 0
= 10882 10863
+ 2924 0
+ 54 11
= 10884 10885
all 10886
spec 26 54 262
spec 10887 96 10888
spec 10883 0 10889
subst 10881 10852 10844 10861 10890
= 10835 16
+ 96 54
spec 10856 54 10857
+ 111 54
= 0 10895
= 10895 0
s 2423
s 2330
= 10899 147
refl 10898
law 10901
subst 10900 2423 96 2425 10902
addS 96 1
law 10904
subst 10897 10898 258 10903 10905
refl 10893
law 10907
subst 10896 10893 258 10906 10908
subst 5161 10893 1632 10894 10909
refl 4980
law 10911
subst 10892 258 1632 10910 10912
subst 10836 10879 10844 10891 10913
subst 10836 10844 10845 10878 10914
subst 10842 147 8 10843 10915
subst 10836 119 20 10841 10916
mp 9542 10834 10917
intro 10918
mp 10833 262 10919
intro 10920
gen 10921
mp 150 10829 10922
intro 10923
dne 10924
mp 9545 262 10925
intro 10926
= 96 97
subst 10774 0 1 262 10786
= 0 2423
refl 2817
law 10931
subst 10930 2817 20 2819 10932
subst 10928 1 0 10929 10933
subst 274 28 8 262 10934
mp 40 262 10935
intro 10936
dne 10937
mp 9545 262 10938
intro 10939
mp 146 10927 10940
intro 10941
dne 10942
mp 9545 262 10943
intro 10944
gen 10945
mp 91 262 10946
intro 10947
dne 10948
intro 10949
intro 10950
gen 10951
gen 10952
mp 170 10827 10953
intro 10954
= 11 130
imp 10956 83
all 10957
imp 10958 83
imp 182 10959
all 10960
imp 160 10961
all 10962
imp 86 83
= 11 1
imp 10965 83
all 10966
imp 10967 83
imp 10964 10968
all 10969
ind 160
spec 86 0 262
mp 86 262 10972
intro 10973
dne 10974
intro 10975
gen 10976
mp 10970 10971 10977
= 28 258
imp 10979 83
all 10980
imp 10981 83
= 11 244
imp 10983 83
all 10984
imp 10985 83
spec 137 0 262
spec 136 20 10987
imp 5750 351
spec 10989 0 262
= 245 9
imp 10991 83
all 10992
imp 10993 83
imp 347 10994
spec 137 20 262
spec 10995 0 10996
mp 105 10997 262
subst 4989 147 8 10843 10998
mp 9545 262 10999
intro 11000
mp 10778 10990 11001
mp 343 10988 11002
subst 10986 147 8 10843 11003
mp 10982 262 11004
intro 11005
gen 11006
mp 150 10829 11007
intro 11008
dne 11009
mp 10959 262 11010
intro 11011
= 11 258
imp 11013 83
all 11014
imp 11015 83
spec 86 9 262
subst 11016 1 0 10929 11017
mp 10959 262 11018
intro 11019
mp 146 11012 11020
intro 11021
dne 11022
intro 11023
gen 11024
intro 11025
gen 11026
mp 10963 10978 11027
mp 161 10955 11028
intro 11029
= 147 1
imp 11031 83
= 9 147
imp 11033 83
all 11034
imp 11035 83
imp 11032 11036
imp 152 11037
all 11038
imp 4702 83
= 1 147
imp 11041 83
all 11042
imp 11043 83
imp 11040 11044
ind 152
mp 4702 262 4708
intro 11047
dne 11048
intro 11049
mp 11045 11046 11050
= 147 147
spec 11034 0 262
refl 147
law 11054
mp 11052 11053 11055
intro 11056
intro 11057
intro 11058
gen 11059
mp 11039 11051 11060
mp 153 11030 11061
intro 11062
nz 0
law 11064
+ 8 147
= 11066 2880
+ 0 9
= 11068 2
= 9 1
imp 11069 11070
+ 0 130
= 11072 16
= 130 8
imp 11073 11074
all 11075
spec 49 147 262
spec 11076 1 11077
spec 11071 8 11078
+ 20 9
= 11080 0
= 0 2817
refl 2880
law 11083
subst 11082 2880 8 2882 11084
subst 4469 8 2880 11085 262
+ 54 16
+ 2232 8
= 11088 0
+ 54 21
= 11090 196
= 28 45
spec 18 8 262
spec 11092 0 11093
refl 10885
law 11095
subst 11091 11 16 11094 11096
+ 2232 0
+ 54 28
= 11098 11099
spec 10887 8 10888
spec 11100 0 11101
subst 11089 10885 11087 11097 11102
= 363 16
spec 11092 54 11093
+ 20 54
= 0 11106
= 11106 0
s 2817
= 11109 147
refl 10726
law 11111
subst 11110 2880 8 2882 11112
addS 8 1
law 11114
subst 11108 10726 9 11113 11115
refl 10722
law 11117
subst 11107 10722 9 11116 11118
subst 875 10722 2924 11105 11119
subst 11104 9 2924 11120 4957
subst 4469 10884 11087 11103 11121
subst 4955 10 11087 11122 4957
+ 8 196
+ 20 2924
= 11125 0
+ 20 196
= 11127 11099
+ 96 11
+ 8 97
= 11129 11130
all 11131
spec 37 8 262
spec 11132 54 11133
spec 11128 0 11134
subst 11126 10885 11087 11097 11135
= 11080 28
refl 11066
law 11138
subst 11137 147 196 10737 11139
subst 11081 11124 11087 11136 11140
subst 11081 11087 10 11123 11141
subst 11081 10 2880 11086 11142
mp 11067 11079 11143
mp 11031 11065 11144
mp 83 262 11145
intro 11146
gen 11147
mp 141 262 11148
intro 11149
dne 11150
intro 11151
gen 11152
mp 144 11063 11153
intro 11154
= 4980 130
imp 11156 83
all 11157
imp 11158 83
spec 11157 0 262
= 5729 147
= 0 119
refl 28
law 11163
subst 11162 28 8 262 11164
subst 5650 8 28 11165 5652
+ 54 45
s 28
s 119
= 0 11169
= 11169 0
+ 45 54
+ 8 96
+ 11173 54
= 11174 0
+ 0 2232
= 11124 10885
spec 37 0 262
spec 36 54 11178
spec 11177 20 11179
+ 0 11106
+ 8 10893
= 11182 11
= 97 10748
spec 18 20 262
spec 11184 54 11185
refl 11181
law 11187
subst 11183 11106 2232 11186 11188
+ 11173 0
= 11190 11130
spec 26 0 262
spec 25 20 11192
spec 11191 54 11193
subst 11175 11181 11176 11189 11194
subst 11175 11176 11167 11180 11195
s 45
= 0 11174
+ 45 1
s 11199
+ 11173 1
s 11201
= 11202 147
add0 45
law 11204
refl 11200
law 11206
subst 11203 11199 45 11205 11207
addS 45 1
law 11209
subst 11175 11200 11197 11208 11210
refl 11172
law 11212
subst 11198 11172 11197 11211 11213
= 11169 147
spec 11184 0 11185
refl 11168
law 11217
subst 11215 28 45 11216 11218
subst 11171 11197 11172 11214 11219
subst 11171 11172 11167 11196 11220
subst 11170 11168 11167 11221 11218
+ 1632 8
= 11223 0
+ 54 119
= 11225 196
refl 11099
law 11227
subst 11226 28 45 11216 11228
= 10879 10852
spec 10887 20 10888
spec 11230 0 11231
subst 11224 11099 11167 11229 11232
= 5729 16
= 0 10893
= 10893 0
= 10898 147
refl 11109
law 11238
subst 11237 2817 20 2819 11239
addS 20 1
law 11241
subst 11236 11109 130 11240 11242
refl 11106
law 11244
subst 11235 11106 130 11243 11245
subst 5157 11106 2232 11186 11246
subst 11234 130 2232 11247 10405
subst 6439 11098 11167 11233 11248
subst 6439 11167 11168 11222 11249
subst 11161 28 8 11166 11250
mp 132 11160 11251
intro 11252
mp 11159 262 11253
intro 11254
gen 11255
mp 91 262 11256
intro 11257
dne 11258
intro 11259
gen 11260
gen 11261
mp 138 11155 11262
intro 11263
+ 207 96
+ 11265 0
= 11266 117
imp 11267 83
all 11268
imp 11269 83
+ 206 111
+ 11271 0
= 11272 11265
imp 11273 83
all 11274
imp 11275 83
+ 11265 11
= 11277 117
spec 11274 11 262
+ 11271 21
= 11280 10748
+ 207 8
= 0 207
+ 206 20
= 0 11284
refl 11282
law 11286
subst 11285 11282 111 262 11287
refl 111
law 11289
subst 11283 111 11282 11288 11290
+ 11284 0
= 11280 11292
= 0 10853
refl 97
law 11295
subst 11294 97 20 262 11296
subst 5640 20 97 11297 5642
= 11280 0
+ 96 207
+ 8 11300
+ 0 11301
+ 11282 97
+ 11284 10853
= 0 11304
= 11304 0
+ 8 207
+ 11307 10748
+ 20 206
+ 8 111
+ 11309 11310
= 11311 0
+ 0 11300
+ 8 11313
spec 11132 0 11133
spec 35 11300 11315
+ 207 10748
+ 8 11317
+ 206 11310
+ 20 11319
= 11320 28
= 11319 0
+ 0 11265
+ 8 11271
= 11324 11
+ 0 206
= 5562 11326
spec 18 207 262
spec 11327 96 11328
refl 11323
law 11330
subst 11325 11265 11300 11329 11331
+ 246 11
+ 8 253
= 11333 11334
all 11335
spec 37 207 262
spec 11336 0 11337
spec 10647 96 11338
subst 11322 11323 11313 11332 11339
refl 11318
law 11341
subst 11321 11317 11313 11340 11342
+ 11309 0
+ 20 5562
= 11344 11345
+ 119 0
= 11347 11129
all 11348
spec 26 8 262
spec 11349 207 11350
spec 11346 10748 11351
subst 11312 11318 11314 11343 11352
subst 11312 11314 11302 11316 11353
+ 11307 97
+ 11309 10853
= 11356 11344
refl 11355
law 11358
subst 11357 97 10748 10858 11359
+ 0 10853
= 11304 11361
spec 11327 8 11328
refl 11303
law 11364
subst 11362 11282 11307 11363 11365
subst 11306 11355 11308 11360 11366
subst 11306 11308 11302 11354 11367
subst 11305 11303 11302 11368 11365
+ 11300 16
+ 111 206
+ 11371 10742
= 11372 0
+ 0 11307
+ 96 11374
+ 8 11309
+ 111 11376
= 11377 0
+ 96 11307
+ 0 11379
+ 111 11309
+ 8 11381
= 11382 11
+ 111 28
+ 20 112
= 11384 11385
spec 10868 8 10869
spec 11386 207 11387
refl 11380
law 11389
subst 11383 11379 11301 11388 11390
+ 111 11
+ 8 112
= 11392 11393
spec 10868 0 10869
spec 11394 11307 11395
subst 11378 11380 11302 11391 11396
+ 207 16
+ 96 11398
+ 206 10742
+ 111 11400
= 11401 112
= 11400 0
+ 0 11282
+ 8 11284
= 11405 11
refl 11404
law 11407
subst 11406 11282 11307 11363 11408
spec 10647 8 11338
subst 11403 11404 11374 11409 11410
refl 11399
law 11412
subst 11402 11398 11374 11411 11413
+ 11371 0
+ 111 5562
= 11415 11416
+ 11282 0
= 11418 10865
all 11419
spec 26 96 262
spec 11420 207 11421
spec 11417 16 11422
subst 11373 11399 11375 11414 11423
subst 11373 11375 11302 11397 11424
+ 11300 11
+ 11371 21
= 11427 11415
refl 11426
law 11429
subst 11428 11 16 11094 11430
+ 0 21
= 11280 11432
refl 11277
law 11434
subst 11433 11265 11300 11329 11435
subst 11299 11426 11370 11431 11436
subst 11299 11370 11302 11425 11437
subst 11299 11302 11303 11369 11438
subst 11293 97 20 11298 11439
subst 11281 11282 111 11291 11440
mp 11278 11279 11441
intro 11442
mp 11276 262 11443
intro 11444
gen 11445
mp 100 262 11446
intro 11447
dne 11448
mp 11270 262 11449
intro 11450
gen 11451
mp 115 262 11452
intro 11453
dne 11454
intro 11455
intro 11456
gen 11457
gen 11458
gen 11459
gen 11460
mp 129 11264 11461
intro 11462
= 11392 20
spec 9461 11 262
+ 207 21
= 11466 0
= 11466 16
= 0 111
+ 207 20
= 0 11470
refl 10853
law 11472
subst 11471 10853 96 262 11473
refl 96
law 11475
subst 11469 96 10853 11474 11476
+ 0 11310
+ 10853 0
+ 11470 8
= 0 11480
= 11480 0
+ 11310 0
+ 20 207
+ 11484 8
= 11485 0
+ 8 10671
spec 35 111 11315
+ 20 11282
= 11489 28
spec 10548 0 10549
refl 11393
law 11492
subst 11490 112 10671 11491 11493
+ 11484 0
+ 20 236
= 11495 11496
spec 11349 111 11350
spec 11497 0 11498
subst 11486 11393 11487 11494 11499
subst 11486 11487 11478 11488 11500
= 11480 16
spec 10548 8 10549
refl 11479
law 11504
subst 11502 10853 11310 11503 11505
subst 11482 11483 11478 11501 11506
subst 11481 11479 11478 11507 11505
+ 111 16
+ 207 10742
= 11510 0
+ 8 11470
= 11512 11
refl 11361
law 11514
subst 11513 10853 11310 11503 11515
spec 10648 0 10649
spec 10867 8 11517
subst 11511 11361 11478 11516 11518
= 11466 236
refl 11392
law 11521
subst 11520 11 16 11094 11522
subst 11467 11509 11478 11519 11523
subst 11467 11478 11479 11508 11524
subst 11468 10853 96 11477 11525
subst 11467 97 20 11298 11526
mp 11464 11465 11527
intro 11528
mp 9463 262 11529
intro 11530
gen 11531
mp 100 262 11532
intro 11533
dne 11534
mp 5443 262 11535
intro 11536
gen 11537
mp 100 262 11538
intro 11539
dne 11540
intro 11541
intro 11542
gen 11543
gen 11544
gen 11545
mp 110 11463 11546
intro 11547
= 2880 0
spec 90 1 262
= 2817 0
subst 11551 8 0 262 2882
mp 11549 11550 11552
intro 11553
intro 11554
gen 11555
gen 11556
mp 95 11548 11557
intro 11558
spec 84 0 262
mp 6 11560 10706
intro 11561
gen 11562
mp 87 11559 11563
intro 11564
* 188 8
= 11566 0
* 0 21
* 8 188
= 11569 0
* 0 20
+ 11571 64
* 8 96
* 8 20
+ 11573 11574
= 11575 0
+ 70 64
+ 10507 11574
= 11578 10509
spec 66 0 262
spec 65 8 11580
refl 11577
law 11582
subst 11579 64 59 11581 11583
+ 0 11574
= 11575 11585
spec 65 20 11580
refl 11572
law 11588
subst 11586 11571 70 11587 11589
subst 11576 11577 77 11584 11590
* 8 97
+ 11573 59
= 11592 11593
spec 74 0 262
spec 73 20 11595
spec 11594 8 11596
subst 11570 11572 77 11591 11597
* 188 0
* 0 188
= 11599 11600
spec 66 21 262
spec 11601 0 11602
subst 11567 11568 77 11598 11603
gen 11604
gen 11605
gen 11606
mp 81 11565 11607
intro 11608
* 20 11066
* 20 147
+ 69 11611
= 11610 11612
imp 72 11613
all 11614
* 8 2
* 8 1
+ 59 11617
= 11616 11618
ind 72
* 20 2880
= 11621 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 11625 11626
* 20 1
= 0 11628
mul0 8
law 11630
refl 11617
law 11632
subst 11629 11617 1 11631 11633
refl 11624
law 11635
subst 11627 1 11617 11634 11636
= 0 11625
add0 59
law 11639
subst 11638 11624 59 11640 11636
subst 11623 11624 11618 11637 11641
= 11621 70
refl 11616
law 11644
subst 11643 2 0 3095 11645
subst 11622 59 11618 11642 11646
mp 11619 11620 11647
* 96 11080
= 11649 0
* 20 12
s 21
* 96 11652
= 11653 0
+ 68 20
* 96 21
+ 11656 96
= 11657 0
+ 71 20
* 96 20
+ 11660 10507
+ 11661 96
= 11662 0
+ 70 20
+ 69 11664
+ 10507 96
+ 11660 11666
+ 11660 0
= 11667 11668
* 96 9
= 0 11670
mulS 20 0
law 11672
refl 11611
law 11674
subst 11671 11611 11664 11673 11675
refl 11665
law 11677
subst 11669 11664 11611 11676 11678
+ 11661 0
+ 11660 10509
= 11680 11681
* 111 96
+ 11683 8
+ 11684 0
+ 11683 11
= 11685 11686
all 11687
spec 26 69 262
spec 11688 70 11689
spec 11682 20 11690
subst 11663 11665 11612 11679 11691
= 11657 10748
refl 11655
law 11694
subst 11693 68 71 262 11695
subst 11658 11659 11612 11692 11696
mulS 20 11
law 11698
subst 11654 11655 11612 11697 11699
* 96 0
= 11649 11701
addS 8 0
law 11703
refl 11610
law 11705
subst 11702 11066 12 11704 11706
subst 11650 11651 11612 11700 11707
intro 11708
gen 11709
mp 11615 11648 11710
gen 11711
gen 11712
mp 75 11609 11713
intro 11714
* 8 147
* 147 8
= 11716 11717
imp 65 11718
all 11719
* 0 1
= 11721 51
ind 65
= 11617 0
= 0 471
refl 51
law 11726
subst 11725 51 1 2394 11727
mul0 0
law 11729
subst 11724 1 51 11728 11730
mp 11722 11723 11731
* 20 9
= 11733 0
+ 59 8
+ 69 20
= 11736 0
+ 64 8
* 9 20
= 0 11739
spec 62 0 262
spec 61 8 11741
refl 11717
law 11743
subst 11740 11717 11738 11742 11744
= 11736 45
refl 11735
law 11747
subst 11746 59 64 262 11748
subst 11737 11738 11717 11745 11749
mulS 8 0
law 11751
subst 11734 11735 11717 11750 11752
intro 11753
gen 11754
mp 11720 11732 11755
gen 11756
mp 67 11715 11757
intro 11758
* 9 147
+ 11716 147
= 11760 11761
imp 61 11762
all 11763
* 147 1
+ 11721 1
= 11765 11766
ind 61
* 9 1
= 11769 0
+ 11617 1
= 0 11771
add0 11721
law 11773
refl 11766
law 11775
subst 11772 11766 11721 11774 11776
= 0 11617
refl 11721
law 11779
subst 11778 11721 1 11730 11780
subst 3400 11721 11766 11777 11781
mul0 147
law 11783
subst 11770 1 11766 11782 11784
mp 11767 11768 11785
* 130 9
= 11787 0
+ 58 9
* 130 8
+ 11790 130
= 11791 0
+ 60 9
+ 69 8
+ 11794 130
= 11795 0
+ 60 8
s 11797
+ 11794 20
s 11799
= 11800 0
+ 11735 0
s 11802
+ 11736 8
s 11804
= 11805 0
+ 11735 147
+ 11736 9
= 11808 11068
= 0 11733
refl 11716
law 11811
subst 11810 11716 11735 11752 11812
refl 11807
law 11814
subst 11809 11735 11716 11813 11815
= 0 11808
addS 11735 0
law 11818
subst 11817 11807 11803 11819 11815
subst 11806 11807 11761 11816 11820
= 11800 147
+ 11794 0
+ 11626 8
= 11823 11824
+ 11660 8
+ 11826 0
+ 11668 8
= 11827 11828
all 11829
spec 32 59 262
spec 11830 0 11831
spec 11825 8 11832
refl 11798
law 11834
subst 11822 11797 11802 11833 11835
subst 11801 11803 11761 11821 11836
addS 60 8
law 11838
subst 11796 11798 11761 11837 11839
= 11791 11072
refl 11789
law 11842
subst 11841 58 60 262 11843
subst 11792 11793 11761 11840 11844
mulS 9 0
law 11846
subst 11788 11789 11761 11845 11847
intro 11848
gen 11849
mp 11764 11786 11850
gen 11851
mp 63 11759 11852
intro 11853
* 54 147
= 11855 147
imp 56 11856
all 11857
* 54 1
= 11859 1
ind 56
mul0 54
law 11862
mp 11860 11861 11863
* 54 9
= 11865 0
+ 450 54
= 11867 0
s 2674
+ 450 1
s 11870
= 11871 0
s 55
s 450
= 11874 147
refl 11873
law 11876
subst 11875 55 0 262 11877
= 11871 147
add0 55
law 11880
refl 11869
law 11882
subst 11879 2674 55 11881 11883
subst 11872 11873 147 11878 11884
addS 55 1
law 11886
subst 11868 11869 147 11885 11887
mulS 54 0
law 11889
subst 11866 1617 147 11888 11890
intro 11891
gen 11892
mp 11858 11864 11893
mp 57 11854 11894
intro 11895
* 1 147
= 11897 1
imp 52 11898
all 11899
* 1 1
= 11901 1
ind 52
mul0 1
law 11904
mp 11902 11903 11905
* 1 9
= 11907 0
+ 471 1
= 11909 0
add0 51
law 11911
subst 11910 51 1 262 11912
mulS 1 0
law 11914
subst 11908 1120 1 11913 11915
intro 11916
gen 11917
mp 11900 11906 11918
mp 53 11896 11919
intro 11920
= 97 28
= 96 20
imp 11922 11923
= 112 11
= 111 8
imp 11925 11926
all 11927
spec 43 20 262
spec 11928 8 11929
spec 11924 0 11930
= 119 0
= 11173 0
spec 17 8 10720
subst 11933 16 11 11934 262
subst 11932 45 11 11935 11216
mp 39 11931 11936
intro 11937
gen 11938
gen 11939
gen 11940
mp 50 11921 11941
intro 11942
+ 20 147
= 11944 11066
imp 11945 40
imp 41 11946
all 11947
= 2880 2
imp 11949 88
ind 41
subst 11551 2 0 3095 262
subst 187 2880 0 11952 11085
intro 11953
mp 11950 11951 11954
= 11168 12
inj 28 11
law 11957
+ 96 9
= 11959 0
subst 11960 11066 12 11704 262
= 0 11959
addS 20 0
law 11963
refl 11944
law 11965
subst 11962 11944 11168 11964 11966
subst 11171 11944 12 11961 11967
mp 11956 11958 11968
mp 39 262 11969
intro 11970
intro 11971
gen 11972
mp 11948 11955 11973
gen 11974
gen 11975
mp 44 11943 11976
intro 11977
+ 96 21
= 11979 0
+ 188 8
= 11981 0
+ 10742 0
+ 10743 0
+ 20 97
= 11984 11985
spec 11349 20 11350
spec 11986 0 11987
= 11981 16
spec 11184 8 11185
refl 22
law 11991
subst 11989 21 10742 11990 11992
subst 11982 11983 34 11988 11993
= 0 11981
+ 188 0
+ 96 28
= 11996 11997
= 11479 11392
all 11999
spec 26 20 262
spec 12000 8 12001
spec 11998 0 12002
subst 11995 22 23 12003 11992
subst 11980 22 34 11994 12004
gen 12005
gen 12006
gen 12007
mp 38 11978 12008
intro 12009
+ 20 16
+ 119 20
= 0 12012
spec 12000 0 12001
spec 11348 8 12014
refl 29
law 12016
subst 12013 29 12011 12015 12017
= 11979 97
refl 23
law 12020
subst 12019 11 16 11094 12021
subst 11980 12011 29 12018 12022
subst 11982 23 29 12023 12003
gen 12024
gen 12025
gen 12026
mp 33 12010 12027
intro 12028
+ 21 147
+ 20 11066
= 12030 12031
imp 24 12032
all 12033
+ 11 1
+ 8 2
= 12035 12036
ind 24
+ 21 1
= 12039 0
= 21 28
= 0 2880
refl 2
law 12043
subst 12042 2 0 3095 12044
refl 11
law 12046
subst 12041 0 2 12045 12047
add0 11
law 12049
subst 12040 11 12036 12048 12050
mp 12037 12038 12051
+ 188 9
= 12053 0
s 22
s 11981
= 12056 0
s 23
s 11979
= 12059 0
+ 20 12
+ 96 11652
= 12062 97
= 0 11080
subst 12064 11066 12 11704 11139
refl 12061
law 12066
subst 12063 12 11066 12065 12067
= 0 12062
addS 20 11
law 12070
subst 12069 12061 12058 12071 12067
subst 12060 12061 12031 12068 12072
= 12056 147
refl 12055
law 12075
subst 12074 22 23 262 12076
subst 12057 12058 12031 12073 12077
addS 21 0
law 12079
subst 12054 12055 12031 12078 12080
intro 12081
gen 12082
mp 12034 12052 12083
gen 12084
gen 12085
mp 27 12029 12086
intro 12087
+ 147 8
= 11066 12089
imp 17 12090
all 12091
= 2 5
ind 17
= 0 2874
refl 5
law 12096
subst 12095 5 0 10706 12097
subst 11549 0 5 12098 3095
mp 12093 12094 12099
= 11652 0
s 16
+ 9 20
= 0 12103
spec 14 0 262
spec 13 8 12105
refl 12089
law 12107
subst 12104 12089 12102 12106 12108
= 11652 147
refl 12
law 12111
subst 12110 11 16 262 12112
subst 12101 12102 12089 12109 12113
subst 11081 12 12089 12114 11704
intro 12115
gen 12116
mp 12092 12100 12117
gen 12118
mp 19 12088 12119
intro 12120
+ 9 147
s 11066
= 12122 12123
imp 13 12124
all 12125
+ 147 1
= 12127 10725
ind 13
+ 9 1
= 12130 0
subst 11033 0 2 12045 11055
add0 147
law 12133
subst 12131 147 10725 12132 12134
mp 12128 12129 12135
+ 130 9
= 12137 0
s 10
s 363
= 12140 0
s 12
s 11652
= 12143 147
refl 12142
law 12145
subst 12144 12 11066 12065 12146
= 12140 147
refl 12139
law 12149
subst 12148 10 12 262 12150
subst 12141 12142 12123 12147 12151
addS 9 0
law 12153
subst 12138 12139 12123 12152 12154
intro 12155
gen 12156
mp 12126 12136 12157
gen 12158
mp 15 12121 12159
intro 12160
+ 1 147
= 12162 147
imp 6 12163
all 12164
ind 6
mp 908 12166 2338
+ 1 9
= 12168 0
s 5
s 2874
= 12171 147
refl 12170
law 12173
subst 12172 5 0 262 12174
addS 1 0
law 12176
subst 12169 12170 147 12175 12177
intro 12178
gen 12179
mp 12165 12167 12180
mp 7 12161 12181
intro 12182
gen 3095
mp 4 12183 12184"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → ((((Nat.succ n2) + n4) = n0) → ((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n3) → False)) → False) → (n5 = n2)) → ((((∀ n8 : Nat, (((n3 + n8) = n2) → False)) → False) → (n5 = (Nat.succ n2))) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n1) → False)) → False) → (n6 = n4)) → ((((∀ n8 : Nat, (((n1 + n8) = n4) → False)) → False) → (n6 = (Nat.succ n4))) → False)) → False) → ((((Nat.succ n6) + n7) = (Nat.succ n0)) → (n5 = n7)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → ((((Nat.succ n2) + n4) = n0) → ((((∃ n8 : Nat, (((Nat.succ n2) + n8) = n3)) → (n5 = n2)) ∧ ((∃ n8 : Nat, ((n3 + n8) = n2)) → (n5 = (Nat.succ n2)))) → ((((∃ n8 : Nat, (((Nat.succ n4) + n8) = n1)) → (n6 = n4)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n4)) → (n6 = (Nat.succ n4)))) → ((((Nat.succ n6) + n7) = (Nat.succ n0)) → (n5 = n7)))))))))))))) :=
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
