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
s 2
v n0
+ 12 13
= 14 4
bot
imp 15 16
all 17
imp 18 16
v n2
= 20 9
imp 19 21
+ 4 13
= 23 2
imp 24 16
all 25
imp 26 16
s 9
= 20 28
imp 27 29
imp 30 16
imp 22 31
imp 32 16
+ 1 13
= 34 7
imp 35 16
all 36
imp 37 16
v n1
= 39 7
imp 38 40
+ 7 13
= 42 0
imp 43 16
all 44
imp 45 16
= 39 8
imp 46 47
imp 48 16
imp 41 49
imp 50 16
s 39
+ 52 13
= 53 5
= 20 13
imp 54 55
imp 51 56
imp 33 57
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
s 111
+ 228 0
v n7
= 229 230
imp 231 83
all 232
imp 233 83
= 20 96
imp 234 235
+ 230 0
= 237 111
imp 238 83
all 239
imp 240 83
s 96
= 20 242
imp 241 243
s 206
+ 245 0
= 246 207
imp 247 83
all 248
imp 249 83
= 8 207
imp 250 251
+ 207 0
= 253 206
imp 254 83
all 255
imp 256 83
s 207
= 8 258
imp 257 259
imp 234 83
hyp
s 230
= 10 263
+ 258 96
= 265 230
+ 245 111
v n8
= 267 268
s 268
= 131 270
= 96 228
= 20 206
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
= 111 258
= 8 230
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
= 20 245
= 8 268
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
= 8 280
imp 310 187
imp 243 311
imp 309 312
imp 307 313
all 314
all 315
all 316
+ 228 96
v n12
= 318 319
s 319
= 10 321
= 8 111
imp 323 187
imp 243 324
imp 322 325
imp 320 326
all 327
all 328
all 329
all 330
= 318 207
= 10 258
imp 333 325
imp 332 334
all 335
all 336
all 337
all 338
all 339
= 11 96
imp 341 83
all 342
imp 343 83
= 112 8
imp 345 83
all 346
imp 347 83
= 11 111
imp 349 83
all 350
imp 351 83
imp 352 274
imp 348 353
spec 173 20 262
spec 354 0 355
= 10 96
imp 357 83
all 358
imp 359 83
imp 360 83
spec 184 0 262
spec 183 20 362
+ 130 8
+ 206 364
+ 365 228
+ 366 207
+ 367 96
s 368
+ 369 0
= 370 368
imp 371 83
all 372
imp 373 83
+ 207 10
+ 375 242
+ 376 111
+ 377 20
spec 143 378 262
+ 258 111
+ 380 245
+ 381 96
+ 382 20
+ 383 9
+ 384 0
= 385 368
imp 386 83
all 387
imp 388 83
= 370 384
imp 390 83
all 391
imp 392 83
+ 242 20
+ 230 394
+ 395 258
+ 396 206
+ 397 111
s 398
+ 399 0
+ 245 207
+ 401 263
+ 402 111
+ 403 96
+ 404 130
= 400 405
imp 406 83
all 407
imp 408 83
+ 405 0
= 410 8
imp 411 83
all 412
imp 413 83
= 400 8
imp 415 83
all 416
imp 417 83
imp 414 418
imp 409 419
+ 268 318
+ 421 245
+ 422 230
+ 423 207
s 424
+ 425 0
= 426 20
imp 427 83
all 428
imp 429 83
= 426 8
imp 431 83
all 432
imp 433 83
imp 92 434
imp 430 435
all 436
+ 318 258
+ 438 20
+ 439 8
+ 440 147
s 378
spec 109 442 262
spec 437 441 443
spec 420 378 444
+ 442 1
= 446 441
spec 391 1 262
+ 369 1
= 449 0
* 54 8
* 54 20
* 54 96
* 54 111
* 54 207
s 54
s 456
+ 455 457
+ 454 458
+ 453 459
+ 452 460
+ 451 461
+ 55 462
= 0 384
= 384 0
+ 455 456
+ 454 466
+ 453 467
+ 452 468
+ 451 469
+ 51 470
* 1 8
* 1 96
* 1 111
* 1 207
+ 475 54
+ 474 476
+ 473 477
+ 199 478
+ 472 479
+ 55 480
+ 471 481
+ 470 480
= 483 462
+ 1 54
= 485 54
* 54 206
+ 487 456
+ 455 488
+ 454 489
+ 453 490
+ 452 491
* 1 206
+ 493 54
+ 475 494
+ 474 495
+ 473 496
+ 199 497
+ 492 498
+ 487 457
+ 455 500
+ 454 501
+ 453 502
+ 452 503
= 499 504
+ 51 492
+ 55 498
+ 506 507
+ 55 504
= 508 509
imp 505 510
imp 486 511
* 54 230
+ 513 456
+ 487 514
+ 455 515
+ 454 516
+ 453 517
* 1 230
+ 519 54
+ 493 520
+ 475 521
+ 474 522
+ 473 523
+ 518 524
= 525 8
+ 51 518
+ 55 524
+ 527 528
+ 55 8
= 529 530
imp 526 531
imp 486 532
all 533
= 485 20
* 54 268
+ 536 456
+ 513 537
+ 487 538
+ 455 539
+ 454 540
* 1 268
+ 542 54
+ 519 543
+ 493 544
+ 475 545
+ 474 546
+ 541 547
= 548 8
+ 51 541
+ 55 547
+ 550 551
= 552 217
imp 549 553
imp 535 554
all 555
all 556
* 54 280
+ 558 456
+ 536 559
+ 513 560
+ 487 561
+ 455 562
+ 563 96
= 564 8
+ 51 563
+ 55 96
+ 566 567
= 568 217
imp 565 569
imp 535 570
all 571
all 572
all 573
+ 51 111
+ 575 567
= 576 217
imp 211 577
imp 535 578
all 579
all 580
all 581
all 582
+ 1 207
= 584 20
+ 575 215
= 586 217
imp 211 587
imp 585 588
all 589
all 590
all 591
all 592
all 593
spec 226 1 262
spec 594 54 595
spec 583 470 596
spec 574 480 597
spec 557 54 598
spec 534 462 599
spec 512 0 600
spec 6 54 262
mp 486 601 602
+ 469 479
= 604 461
+ 54 1
= 606 54
+ 491 497
= 608 503
+ 55 491
+ 51 497
+ 610 611
+ 55 503
= 612 613
imp 609 614
imp 607 615
+ 517 523
= 617 8
+ 55 517
+ 51 523
+ 619 620
= 621 530
imp 618 622
imp 607 623
all 624
= 606 20
+ 540 546
= 627 8
+ 55 540
+ 51 546
+ 629 630
= 631 217
imp 628 632
imp 626 633
all 634
all 635
+ 562 96
= 637 8
+ 55 562
+ 51 96
+ 639 640
= 641 217
imp 638 642
imp 626 643
all 644
all 645
all 646
+ 55 111
+ 648 640
= 649 217
imp 211 650
imp 626 651
all 652
all 653
all 654
all 655
+ 54 207
= 657 20
+ 648 215
= 659 217
imp 211 660
imp 658 661
all 662
all 663
all 664
all 665
all 666
spec 226 54 262
spec 667 1 668
spec 656 469 669
spec 647 479 670
spec 636 54 671
spec 625 461 672
spec 616 8 673
spec 3 54 262
mp 607 674 675
+ 468 478
= 677 460
+ 490 496
= 679 502
+ 55 490
+ 51 496
+ 681 682
+ 55 502
= 683 684
imp 680 685
imp 607 686
+ 516 522
= 688 8
+ 55 516
+ 51 522
+ 690 691
= 692 530
imp 689 693
imp 607 694
all 695
+ 539 545
= 697 8
+ 55 539
+ 51 545
+ 699 700
= 701 217
imp 698 702
imp 626 703
all 704
all 705
+ 561 96
= 707 8
+ 55 561
+ 709 640
= 710 217
imp 708 711
imp 626 712
all 713
all 714
all 715
spec 656 468 669
spec 716 478 717
spec 706 54 718
spec 696 460 719
spec 687 20 720
mp 607 721 675
+ 467 477
= 723 459
+ 489 495
= 725 501
+ 55 489
+ 51 495
+ 727 728
+ 55 501
= 729 730
imp 726 731
imp 607 732
+ 515 521
= 734 8
+ 55 515
+ 51 521
+ 736 737
= 738 530
imp 735 739
imp 607 740
all 741
+ 538 544
= 743 8
+ 55 538
+ 51 544
+ 745 746
= 747 217
imp 744 748
imp 626 749
all 750
all 751
+ 560 96
= 753 8
+ 55 560
+ 755 640
= 756 217
imp 754 757
imp 626 758
all 759
all 760
all 761
spec 656 467 669
spec 762 477 763
spec 752 54 764
spec 742 459 765
spec 733 96 766
mp 607 767 675
+ 466 476
= 769 458
+ 488 494
= 771 500
+ 55 488
+ 51 494
+ 773 774
+ 55 500
= 775 776
imp 772 777
imp 607 778
+ 514 520
= 780 8
+ 55 514
+ 51 520
+ 782 783
= 784 530
imp 781 785
imp 607 786
all 787
+ 537 543
= 789 8
+ 55 537
+ 51 543
+ 791 792
= 793 217
imp 790 794
imp 626 795
all 796
all 797
+ 559 96
= 799 8
+ 55 559
+ 801 640
= 802 217
imp 800 803
imp 626 804
all 805
all 806
all 807
spec 656 466 669
spec 808 476 809
spec 798 54 810
spec 788 458 811
spec 779 111 812
mp 607 813 675
+ 456 54
= 815 457
+ 55 456
+ 51 54
+ 817 818
+ 55 457
= 819 820
imp 816 821
imp 607 822
= 815 8
= 819 530
imp 824 825
imp 607 826
all 827
= 819 217
imp 824 829
imp 626 830
all 831
all 832
+ 456 96
= 834 8
+ 817 640
= 836 217
imp 835 837
imp 626 838
all 839
all 840
all 841
spec 656 456 669
spec 842 54 843
spec 833 54 844
spec 828 457 845
spec 823 207 846
mp 607 847 675
= 815 0
+ 456 1
s 850
= 851 147
spec 3 456 262
refl 851
law 854
subst 852 850 456 853 855
addS 456 1
law 857
subst 849 851 457 856 858
mp 816 848 859
mp 770 814 860
mp 724 768 861
mp 678 722 862
mp 605 676 863
mp 484 603 864
= 147 481
= 440 471
+ 472 492
= 383 868
= 9 0
+ 868 0
= 384 871
imp 870 872
imp 869 873
= 404 8
= 130 0
= 405 11
imp 876 877
imp 875 878
all 879
+ 263 206
+ 881 270
+ 882 207
+ 883 111
= 884 8
+ 884 20
= 886 11
imp 187 887
imp 885 888
all 889
all 890
spec 194 440 262
spec 891 147 892
spec 880 471 893
spec 874 481 894
= 383 0
+ 472 469
+ 51 897
+ 475 1
+ 474 899
+ 473 900
+ 199 901
+ 451 902
+ 51 903
+ 898 904
+ 897 903
= 906 470
+ 1 1
= 908 1
+ 199 491
+ 493 1
+ 475 911
+ 474 912
+ 473 913
+ 452 914
+ 910 915
= 916 492
+ 51 910
+ 51 915
+ 918 919
= 920 506
imp 917 921
imp 909 922
+ 473 517
+ 519 1
+ 493 925
+ 475 926
+ 474 927
+ 453 928
+ 924 929
= 930 8
+ 51 924
+ 51 929
+ 932 933
+ 51 8
= 934 935
imp 931 936
imp 909 937
all 938
= 908 20
+ 474 540
+ 542 1
+ 519 942
+ 493 943
+ 475 944
+ 454 945
+ 941 946
= 947 8
+ 51 941
+ 51 946
+ 949 950
= 951 217
imp 948 952
imp 940 953
all 954
all 955
+ 475 562
+ 957 96
= 958 8
+ 51 957
+ 960 640
= 961 217
imp 959 962
imp 940 963
all 964
all 965
all 966
+ 575 640
= 968 217
imp 211 969
imp 940 970
all 971
all 972
all 973
all 974
spec 594 1 595
spec 975 897 976
spec 967 903 977
spec 956 1 978
spec 939 470 979
spec 923 0 980
spec 3 1 262
mp 909 981 982
+ 469 902
= 984 469
+ 491 914
= 986 491
+ 51 491
+ 55 914
+ 988 989
= 990 610
imp 987 991
imp 486 992
+ 517 928
= 994 8
+ 51 517
+ 55 928
+ 996 997
= 998 530
imp 995 999
imp 486 1000
all 1001
+ 540 945
= 1003 8
+ 51 540
+ 55 945
+ 1005 1006
= 1007 217
imp 1004 1008
imp 535 1009
all 1010
all 1011
+ 51 562
+ 1013 567
= 1014 217
imp 638 1015
imp 535 1016
all 1017
all 1018
all 1019
spec 583 469 596
spec 1020 902 1021
spec 1012 54 1022
spec 1002 469 1023
spec 993 8 1024
mp 486 1025 602
+ 468 901
= 1027 468
+ 490 913
= 1029 490
+ 51 913
+ 681 1031
= 1032 681
imp 1030 1033
imp 607 1034
+ 516 927
= 1036 8
+ 51 927
+ 690 1038
= 1039 530
imp 1037 1040
imp 607 1041
all 1042
+ 539 944
= 1044 8
+ 51 944
+ 699 1046
= 1047 217
imp 1045 1048
imp 626 1049
all 1050
all 1051
spec 716 901 717
spec 1052 54 1053
spec 1043 468 1054
spec 1035 20 1055
mp 607 1056 675
+ 467 900
= 1058 467
+ 489 912
= 1060 489
+ 51 912
+ 727 1062
= 1063 727
imp 1061 1064
imp 607 1065
+ 515 926
= 1067 8
+ 51 926
+ 736 1069
= 1070 530
imp 1068 1071
imp 607 1072
all 1073
+ 538 943
= 1075 8
+ 51 943
+ 745 1077
= 1078 217
imp 1076 1079
imp 626 1080
all 1081
all 1082
spec 762 900 763
spec 1083 54 1084
spec 1074 467 1085
spec 1066 96 1086
mp 607 1087 675
+ 466 899
= 1089 466
+ 488 911
= 1091 488
+ 51 911
+ 773 1093
= 1094 773
imp 1092 1095
imp 607 1096
+ 514 925
= 1098 8
+ 51 925
+ 782 1100
= 1101 530
imp 1099 1102
imp 607 1103
all 1104
+ 537 942
= 1106 8
+ 51 942
+ 791 1108
= 1109 217
imp 1107 1110
imp 626 1111
all 1112
all 1113
spec 808 899 809
spec 1114 54 1115
spec 1105 466 1116
spec 1097 111 1117
mp 607 1118 675
= 850 456
+ 51 1
+ 817 1121
= 1122 817
imp 1120 1123
imp 607 1124
= 850 8
= 1122 530
imp 1126 1127
imp 607 1128
all 1129
= 1122 217
imp 1126 1131
imp 626 1132
all 1133
all 1134
spec 842 1 843
spec 1135 54 1136
spec 1130 456 1137
spec 1125 207 1138
mp 607 1139 675
mp 1120 1140 853
mp 1090 1119 1141
mp 1059 1088 1142
mp 1028 1057 1143
mp 985 1026 1144
mp 907 983 1145
= 8 904
= 439 898
+ 472 910
= 382 1149
+ 1149 0
= 383 1151
imp 187 1152
imp 1150 1153
= 403 8
= 404 11
imp 274 1156
imp 1155 1157
all 1158
= 883 8
+ 883 20
= 1161 11
imp 187 1162
imp 1160 1163
all 1164
all 1165
spec 194 439 262
spec 1166 8 1167
spec 1159 898 1168
spec 1154 904 1169
= 382 0
+ 199 468
+ 472 1172
+ 51 1173
+ 452 901
+ 472 1175
+ 51 1176
+ 1174 1177
+ 1173 1176
= 1179 897
+ 473 490
+ 199 1181
+ 453 913
+ 199 1183
+ 1182 1184
= 1185 910
+ 51 1182
+ 51 1184
+ 1187 1188
= 1189 918
imp 1186 1190
imp 909 1191
+ 474 516
+ 473 1193
+ 454 927
+ 473 1195
+ 1194 1196
= 1197 8
+ 51 1194
+ 51 1196
+ 1199 1200
= 1201 935
imp 1198 1202
imp 909 1203
all 1204
+ 475 539
+ 474 1206
+ 455 944
+ 474 1208
+ 1207 1209
= 1210 8
+ 51 1207
+ 51 1209
+ 1212 1213
= 1214 217
imp 1211 1215
imp 940 1216
all 1217
all 1218
+ 493 561
+ 475 1220
+ 1221 96
= 1222 8
+ 51 1221
+ 1224 640
= 1225 217
imp 1223 1226
imp 940 1227
all 1228
all 1229
all 1230
spec 975 1173 976
spec 1231 1176 1232
spec 1219 1 1233
spec 1205 897 1234
spec 1192 0 1235
mp 909 1236 982
+ 1172 1175
= 1238 469
+ 1181 1183
= 1240 491
+ 51 1181
+ 51 1183
+ 1242 1243
= 1244 988
imp 1241 1245
imp 909 1246
+ 1193 1195
= 1248 8
+ 51 1193
+ 51 1195
+ 1250 1251
= 1252 935
imp 1249 1253
imp 909 1254
all 1255
+ 1206 1208
= 1257 8
+ 51 1206
+ 51 1208
+ 1259 1260
= 1261 217
imp 1258 1262
imp 940 1263
all 1264
all 1265
+ 1220 96
= 1267 8
+ 51 1220
+ 1269 640
= 1270 217
imp 1268 1271
imp 940 1272
all 1273
all 1274
all 1275
spec 975 1172 976
spec 1276 1175 1277
spec 1266 1 1278
spec 1256 469 1279
spec 1247 8 1280
mp 909 1281 982
+ 51 490
+ 55 913
+ 1283 1284
= 1285 681
imp 1030 1286
imp 486 1287
+ 51 516
+ 55 927
+ 1289 1290
= 1291 530
imp 1037 1292
imp 486 1293
all 1294
+ 51 539
+ 55 944
+ 1296 1297
= 1298 217
imp 1045 1299
imp 535 1300
all 1301
all 1302
+ 51 561
+ 1304 567
= 1305 217
imp 708 1306
imp 535 1307
all 1308
all 1309
all 1310
spec 583 468 596
spec 1311 901 1312
spec 1303 54 1313
spec 1295 468 1314
spec 1288 20 1315
mp 486 1316 602
mp 1028 1317 1143
mp 1239 1282 1318
mp 1180 1237 1319
= 20 1177
= 438 1174
+ 472 1182
= 381 1323
+ 1323 0
= 382 1325
imp 274 1326
imp 1324 1327
= 402 8
= 403 11
imp 286 1330
imp 1329 1331
all 1332
= 882 8
+ 882 20
= 1335 11
imp 187 1336
imp 1334 1337
all 1338
all 1339
spec 194 438 262
spec 1340 20 1341
spec 1333 1174 1342
spec 1328 1177 1343
= 381 0
+ 454 476
+ 453 1346
+ 199 1347
+ 472 1348
+ 51 1349
+ 455 54
+ 474 1351
+ 473 1352
+ 199 1353
+ 472 1354
+ 51 1355
+ 1350 1356
+ 1349 1355
= 1358 1173
+ 455 494
+ 454 1360
+ 473 1361
+ 199 1362
+ 487 54
+ 475 1364
+ 474 1365
+ 473 1366
+ 199 1367
+ 1363 1368
= 1369 1182
+ 51 1363
+ 51 1368
+ 1371 1372
= 1373 1187
imp 1370 1374
imp 909 1375
+ 487 520
+ 455 1377
+ 474 1378
+ 473 1379
+ 513 54
+ 493 1381
+ 475 1382
+ 474 1383
+ 473 1384
+ 1380 1385
= 1386 8
+ 51 1380
+ 51 1385
+ 1388 1389
= 1390 935
imp 1387 1391
imp 909 1392
all 1393
+ 513 543
+ 487 1395
+ 475 1396
+ 474 1397
+ 536 54
+ 519 1399
+ 493 1400
+ 475 1401
+ 474 1402
+ 1398 1403
= 1404 8
+ 51 1398
+ 51 1403
+ 1406 1407
= 1408 217
imp 1405 1409
imp 940 1410
all 1411
all 1412
* 1 280
+ 1414 54
+ 536 1415
+ 513 1416
+ 493 1417
+ 475 1418
+ 1419 96
= 1420 8
+ 51 1419
+ 1422 640
= 1423 217
imp 1421 1424
imp 940 1425
all 1426
all 1427
all 1428
spec 975 1349 976
spec 1429 1355 1430
spec 1413 1 1431
spec 1394 1173 1432
spec 1376 0 1433
mp 909 1434 982
+ 1348 1354
= 1436 1172
+ 1362 1367
= 1438 1181
+ 51 1362
+ 51 1367
+ 1440 1441
= 1442 1242
imp 1439 1443
imp 909 1444
+ 1379 1384
= 1446 8
+ 51 1379
+ 51 1384
+ 1448 1449
= 1450 935
imp 1447 1451
imp 909 1452
all 1453
+ 1397 1402
= 1455 8
+ 51 1397
+ 51 1402
+ 1457 1458
= 1459 217
imp 1456 1460
imp 940 1461
all 1462
all 1463
+ 1418 96
= 1465 8
+ 51 1418
+ 1467 640
= 1468 217
imp 1466 1469
imp 940 1470
all 1471
all 1472
all 1473
spec 975 1348 976
spec 1474 1354 1475
spec 1464 1 1476
spec 1454 1172 1477
spec 1445 8 1478
mp 909 1479 982
+ 1347 1353
= 1481 468
+ 1361 1366
= 1483 490
+ 51 1361
+ 51 1366
+ 1485 1486
= 1487 1283
imp 1484 1488
imp 909 1489
+ 1378 1383
= 1491 8
+ 51 1378
+ 51 1383
+ 1493 1494
= 1495 935
imp 1492 1496
imp 909 1497
all 1498
+ 1396 1401
= 1500 8
+ 51 1396
+ 51 1401
+ 1502 1503
= 1504 217
imp 1501 1505
imp 940 1506
all 1507
all 1508
+ 1417 96
= 1510 8
+ 51 1417
+ 1512 640
= 1513 217
imp 1511 1514
imp 940 1515
all 1516
all 1517
all 1518
spec 975 1347 976
spec 1519 1353 1520
spec 1509 1 1521
spec 1499 468 1522
spec 1490 20 1523
mp 909 1524 982
+ 1346 1352
= 1526 467
+ 1360 1365
= 1528 489
+ 55 1360
+ 51 1365
+ 1530 1531
= 1532 727
imp 1529 1533
imp 607 1534
+ 1377 1382
= 1536 8
+ 55 1377
+ 51 1382
+ 1538 1539
= 1540 530
imp 1537 1541
imp 607 1542
all 1543
+ 1395 1400
= 1545 8
+ 55 1395
+ 51 1400
+ 1547 1548
= 1549 217
imp 1546 1550
imp 626 1551
all 1552
all 1553
+ 1416 96
= 1555 8
+ 55 1416
+ 1557 640
= 1558 217
imp 1556 1559
imp 626 1560
all 1561
all 1562
all 1563
spec 656 1346 669
spec 1564 1352 1565
spec 1554 54 1566
spec 1544 467 1567
spec 1535 96 1568
mp 607 1569 675
+ 476 1351
= 1571 466
+ 494 1364
= 1573 488
+ 55 494
+ 51 1364
+ 1575 1576
= 1577 773
imp 1574 1578
imp 607 1579
+ 520 1381
= 1581 8
+ 55 520
+ 51 1381
+ 1583 1584
= 1585 530
imp 1582 1586
imp 607 1587
all 1588
+ 543 1399
= 1590 8
+ 55 543
+ 51 1399
+ 1592 1593
= 1594 217
imp 1591 1595
imp 626 1596
all 1597
all 1598
+ 1415 96
= 1600 8
+ 55 1415
+ 1602 640
= 1603 217
imp 1601 1604
imp 626 1605
all 1606
all 1607
all 1608
spec 656 476 669
spec 1609 1351 1610
spec 1599 54 1611
spec 1589 466 1612
spec 1580 111 1613
mp 607 1614 675
+ 54 54
= 1616 456
+ 55 54
+ 818 1618
= 1619 817
imp 1617 1620
imp 486 1621
= 1616 8
= 1619 530
imp 1623 1624
imp 486 1625
all 1626
= 1619 217
imp 1623 1628
imp 535 1629
all 1630
all 1631
+ 54 96
= 1633 8
+ 818 567
= 1635 217
imp 1634 1636
imp 535 1637
all 1638
all 1639
all 1640
spec 583 54 596
spec 1641 54 1642
spec 1632 54 1643
spec 1627 456 1644
spec 1622 207 1645
mp 486 1646 602
= 1616 0
s 606
= 1649 147
refl 1649
law 1651
subst 1650 606 54 675 1652
addS 54 1
law 1654
subst 1648 1649 456 1653 1655
mp 1617 1647 1656
mp 1572 1615 1657
mp 1527 1570 1658
mp 1482 1525 1659
mp 1437 1480 1660
mp 1359 1435 1661
= 258 1356
= 318 1350
+ 472 1363
= 380 1665
= 245 0
+ 1665 0
= 381 1668
imp 1667 1669
imp 1666 1670
= 401 8
= 263 0
= 402 11
imp 1673 1674
imp 1672 1675
all 1676
= 881 8
+ 881 20
= 1679 11
imp 187 1680
imp 1678 1681
all 1682
all 1683
spec 194 318 262
spec 1684 258 1685
spec 1677 1350 1686
spec 1671 1356 1687
= 380 0
+ 473 1346
+ 199 1690
+ 472 1691
+ 51 1692
+ 453 900
+ 199 1694
+ 472 1695
+ 51 1696
+ 1693 1697
+ 1692 1696
= 1699 1349
+ 474 1360
+ 473 1701
+ 199 1702
+ 454 912
+ 473 1704
+ 199 1705
+ 1703 1706
= 1707 1363
+ 51 1703
+ 51 1706
+ 1709 1710
= 1711 1371
imp 1708 1712
imp 909 1713
+ 475 1377
+ 474 1715
+ 473 1716
+ 455 926
+ 474 1718
+ 473 1719
+ 1717 1720
= 1721 8
+ 51 1717
+ 51 1720
+ 1723 1724
= 1725 935
imp 1722 1726
imp 909 1727
all 1728
+ 493 1395
+ 475 1730
+ 474 1731
+ 487 943
+ 475 1733
+ 474 1734
+ 1732 1735
= 1736 8
+ 51 1732
+ 51 1735
+ 1738 1739
= 1740 217
imp 1737 1741
imp 940 1742
all 1743
all 1744
+ 519 1416
+ 493 1746
+ 475 1747
+ 1748 96
= 1749 8
+ 51 1748
+ 1751 640
= 1752 217
imp 1750 1753
imp 940 1754
all 1755
all 1756
all 1757
spec 975 1692 976
spec 1758 1696 1759
spec 1745 1 1760
spec 1729 1349 1761
spec 1714 0 1762
mp 909 1763 982
+ 1691 1695
= 1765 1348
+ 1702 1705
= 1767 1362
+ 51 1702
+ 51 1705
+ 1769 1770
= 1771 1440
imp 1768 1772
imp 909 1773
+ 1716 1719
= 1775 8
+ 51 1716
+ 51 1719
+ 1777 1778
= 1779 935
imp 1776 1780
imp 909 1781
all 1782
+ 1731 1734
= 1784 8
+ 51 1731
+ 51 1734
+ 1786 1787
= 1788 217
imp 1785 1789
imp 940 1790
all 1791
all 1792
+ 1747 96
= 1794 8
+ 51 1747
+ 1796 640
= 1797 217
imp 1795 1798
imp 940 1799
all 1800
all 1801
all 1802
spec 975 1691 976
spec 1803 1695 1804
spec 1793 1 1805
spec 1783 1348 1806
spec 1774 8 1807
mp 909 1808 982
+ 1690 1694
= 1810 1347
+ 1701 1704
= 1812 1361
+ 51 1701
+ 51 1704
+ 1814 1815
= 1816 1485
imp 1813 1817
imp 909 1818
+ 1715 1718
= 1820 8
+ 51 1715
+ 51 1718
+ 1822 1823
= 1824 935
imp 1821 1825
imp 909 1826
all 1827
+ 1730 1733
= 1829 8
+ 51 1730
+ 51 1733
+ 1831 1832
= 1833 217
imp 1830 1834
imp 940 1835
all 1836
all 1837
+ 1746 96
= 1839 8
+ 51 1746
+ 1841 640
= 1842 217
imp 1840 1843
imp 940 1844
all 1845
all 1846
all 1847
spec 975 1690 976
spec 1848 1694 1849
spec 1838 1 1850
spec 1828 1347 1851
spec 1819 20 1852
mp 909 1853 982
+ 1346 900
= 1855 1346
+ 1360 912
= 1857 1360
+ 51 1360
+ 55 912
+ 1859 1860
= 1861 1530
imp 1858 1862
imp 486 1863
+ 1377 926
= 1865 8
+ 51 1377
+ 55 926
+ 1867 1868
= 1869 530
imp 1866 1870
imp 486 1871
all 1872
+ 1395 943
= 1874 8
+ 51 1395
+ 55 943
+ 1876 1877
= 1878 217
imp 1875 1879
imp 535 1880
all 1881
all 1882
+ 51 1416
+ 1884 567
= 1885 217
imp 1556 1886
imp 535 1887
all 1888
all 1889
all 1890
spec 583 1346 596
spec 1891 900 1892
spec 1883 54 1893
spec 1873 1346 1894
spec 1864 96 1895
mp 486 1896 602
+ 476 899
= 1898 476
+ 494 911
= 1900 494
+ 1575 1093
= 1902 1575
imp 1901 1903
imp 607 1904
+ 520 925
= 1906 8
+ 1583 1100
= 1908 530
imp 1907 1909
imp 607 1910
all 1911
+ 543 942
= 1913 8
+ 1592 1108
= 1915 217
imp 1914 1916
imp 626 1917
all 1918
all 1919
spec 1609 899 1610
spec 1920 54 1921
spec 1912 476 1922
spec 1905 111 1923
mp 607 1924 675
+ 818 1121
= 1926 818
imp 607 1927
imp 909 1928
= 606 8
= 1926 935
imp 1930 1931
imp 909 1932
all 1933
= 1926 217
imp 1930 1935
imp 940 1936
all 1937
all 1938
+ 818 640
= 1940 217
imp 1634 1941
imp 940 1942
all 1943
all 1944
all 1945
spec 975 54 976
spec 1946 1 1947
spec 1939 1 1948
spec 1934 54 1949
spec 1929 207 1950
mp 909 1951 982
mp 607 1952 675
mp 1899 1925 1953
mp 1856 1897 1954
mp 1811 1854 1955
mp 1766 1809 1956
mp 1700 1764 1957
= 96 1697
= 228 1693
+ 472 1703
= 258 1961
+ 1961 0
= 380 1963
imp 286 1964
imp 1962 1965
= 245 8
= 207 0
= 401 11
imp 1968 1969
imp 1967 1970
all 1971
= 263 8
+ 263 20
= 1974 11
imp 187 1975
imp 1973 1976
all 1977
all 1978
spec 194 228 262
spec 1979 96 1980
spec 1972 1693 1981
spec 1966 1697 1982
= 258 0
+ 54 111
= 657 0
+ 51 480
+ 454 899
+ 473 1988
+ 199 1989
+ 472 1990
+ 51 1991
+ 1987 1992
+ 480 1991
= 1994 1692
+ 455 911
+ 474 1996
+ 473 1997
+ 199 1998
+ 498 1999
= 2000 1703
+ 51 498
+ 51 1999
+ 2002 2003
= 2004 1709
imp 2001 2005
imp 909 2006
+ 487 925
+ 475 2008
+ 474 2009
+ 473 2010
+ 524 2011
= 2012 8
+ 51 524
+ 51 2011
+ 2014 2015
= 2016 935
imp 2013 2017
imp 909 2018
all 2019
+ 513 942
+ 493 2021
+ 475 2022
+ 474 2023
+ 547 2024
= 2025 8
+ 51 547
+ 51 2024
+ 2027 2028
= 2029 217
imp 2026 2030
imp 940 2031
all 2032
all 2033
+ 542 1415
+ 519 2035
+ 493 2036
+ 475 2037
+ 2038 96
= 2039 8
+ 51 2038
+ 2041 640
= 2042 217
imp 2040 2043
imp 940 2044
all 2045
all 2046
all 2047
spec 975 480 976
spec 2048 1991 2049
spec 2034 1 2050
spec 2020 1692 2051
spec 2007 0 2052
mp 909 2053 982
+ 479 1990
= 2055 1691
+ 497 1998
= 2057 1702
+ 51 1998
+ 611 2059
= 2060 1769
imp 2058 2061
imp 909 2062
+ 523 2010
= 2064 8
+ 51 2010
+ 620 2066
= 2067 935
imp 2065 2068
imp 909 2069
all 2070
+ 546 2023
= 2072 8
+ 51 2023
+ 630 2074
= 2075 217
imp 2073 2076
imp 940 2077
all 2078
all 2079
+ 2037 96
= 2081 8
+ 51 2037
+ 2083 640
= 2084 217
imp 2082 2085
imp 940 2086
all 2087
all 2088
all 2089
spec 975 479 976
spec 2090 1990 2091
spec 2080 1 2092
spec 2071 1691 2093
spec 2063 8 2094
mp 909 2095 982
+ 478 1989
= 2097 1690
+ 496 1997
= 2099 1701
+ 51 1997
+ 682 2101
= 2102 1814
imp 2100 2103
imp 909 2104
+ 522 2009
= 2106 8
+ 51 2009
+ 691 2108
= 2109 935
imp 2107 2110
imp 909 2111
all 2112
+ 545 2022
= 2114 8
+ 51 2022
+ 700 2116
= 2117 217
imp 2115 2118
imp 940 2119
all 2120
all 2121
+ 2036 96
= 2123 8
+ 51 2036
+ 2125 640
= 2126 217
imp 2124 2127
imp 940 2128
all 2129
all 2130
all 2131
spec 975 478 976
spec 2132 1989 2133
spec 2122 1 2134
spec 2113 1690 2135
spec 2105 20 2136
mp 909 2137 982
+ 477 1988
= 2139 1346
+ 495 1996
= 2141 1360
+ 51 1996
+ 728 2143
= 2144 1859
imp 2142 2145
imp 909 2146
+ 521 2008
= 2148 8
+ 51 2008
+ 737 2150
= 2151 935
imp 2149 2152
imp 909 2153
all 2154
+ 544 2021
= 2156 8
+ 51 2021
+ 746 2158
= 2159 217
imp 2157 2160
imp 940 2161
all 2162
all 2163
+ 2035 96
= 2165 8
+ 51 2035
+ 2167 640
= 2168 217
imp 2166 2169
imp 940 2170
all 2171
all 2172
all 2173
spec 975 477 976
spec 2174 1988 2175
spec 2164 1 2176
spec 2155 1346 2177
spec 2147 96 2178
mp 909 2179 982
+ 55 911
+ 774 2181
= 2182 1575
imp 1901 2183
imp 486 2184
+ 55 925
+ 783 2186
= 2187 530
imp 1907 2188
imp 486 2189
all 2190
+ 55 942
+ 792 2192
= 2193 217
imp 1914 2194
imp 535 2195
all 2196
all 2197
+ 51 1415
+ 2199 567
= 2200 217
imp 1601 2201
imp 535 2202
all 2203
all 2204
all 2205
spec 583 476 596
spec 2206 899 2207
spec 2198 54 2208
spec 2191 476 2209
spec 2185 111 2210
mp 486 2211 602
mp 1899 2212 1953
mp 2140 2180 2213
mp 2098 2138 2214
mp 2056 2096 2215
mp 1995 2054 2216
= 111 1992
= 54 1987
+ 472 498
= 54 2220
+ 2220 0
= 657 2222
imp 1968 2223
imp 2221 2224
= 54 8
= 206 0
+ 54 206
= 2228 11
imp 2227 2229
imp 2226 2230
all 2231
+ 54 20
= 2233 11
imp 187 2234
imp 2226 2235
all 2236
all 2237
spec 194 54 262
spec 2238 111 2239
spec 2232 1987 2240
spec 2225 1992 2241
= 54 480
= 54 0
+ 472 0
= 54 2245
imp 2244 2246
spec 204 0 262
spec 203 54 2248
spec 2247 480 2249
= 54 479
= 54 200
imp 2244 2252
+ 473 0
= 8 2254
imp 88 2255
all 2256
spec 204 8 262
spec 2257 54 2258
spec 2253 479 2259
= 54 478
= 54 2254
imp 2244 2262
+ 474 0
= 8 2264
imp 88 2265
all 2266
spec 204 20 262
spec 2267 54 2268
spec 2263 478 2269
= 54 477
= 54 2264
imp 2244 2272
+ 475 0
= 8 2274
imp 88 2275
all 2276
spec 204 96 262
spec 2277 54 2278
spec 2273 477 2279
= 54 476
= 54 2274
imp 2244 2282
+ 493 0
= 8 2284
imp 88 2285
all 2286
spec 204 111 262
spec 2287 54 2288
spec 2283 476 2289
= 54 54
= 54 2284
imp 2244 2292
+ 519 0
= 8 2294
imp 88 2295
all 2296
spec 204 207 262
spec 2297 54 2298
spec 2293 54 2299
refl 54
law 2301
mp 2291 2300 2302
mp 2281 2290 2303
mp 2271 2280 2304
mp 2261 2270 2305
mp 2251 2260 2306
mp 2243 2250 2307
mp 2219 2242 2308
+ 472 1999
= 0 2310
= 2310 0
+ 1 111
spec 6 111 262
+ 1 1991
+ 1 1999
= 2316 5
= 1999 0
+ 1 1990
+ 1 1998
= 2320 5
= 1998 0
+ 1 1989
+ 1 1997
= 2324 5
= 1997 0
+ 1 1988
+ 1 1996
= 2328 5
= 1996 0
+ 111 1
add0 111
law 2332
+ 111 899
+ 207 911
= 2335 253
= 911 0
add0 1
law 2338
= 911 2
spec 52 207 262
refl 899
law 2342
subst 2340 475 1 2341 2343
subst 2337 908 1 2339 2344
refl 2334
law 2346
subst 2336 899 1 2345 2347
+ 0 911
= 1996 2349
spec 56 111 262
refl 1988
law 2352
subst 2350 454 111 2351 2353
subst 2330 2334 2331 2348 2354
subst 2330 2331 111 2333 2355
refl 2327
law 2357
subst 2329 1988 111 2356 2358
+ 0 1996
= 1997 2360
spec 52 96 262
refl 1989
law 2363
subst 2361 473 1 2362 2364
subst 2326 2327 2313 2359 2365
subst 2326 2313 111 2314 2366
refl 2323
law 2368
subst 2325 1989 111 2367 2369
+ 0 1997
= 1998 2371
spec 52 20 262
refl 1990
law 2374
subst 2372 199 1 2373 2375
subst 2322 2323 2313 2370 2376
subst 2322 2313 111 2314 2377
refl 2319
law 2379
subst 2321 1990 111 2378 2380
+ 0 1998
= 1999 2382
spec 52 8 262
refl 1991
law 2385
subst 2383 472 1 2384 2386
subst 2318 2319 2313 2381 2387
subst 2318 2313 111 2314 2388
refl 2315
law 2390
subst 2317 1991 111 2389 2391
+ 0 1999
= 2310 2393
spec 52 0 262
refl 1992
law 2396
subst 2394 51 1 2395 2397
subst 2312 2315 2313 2392 2398
subst 2312 2313 111 2314 2399
subst 2311 1992 111 2400 2397
mp 2218 2309 2401
subst 1986 1993 1693 2217 2402
spec 197 111 262
subst 1984 1985 1693 2403 2404
mp 1960 1983 2405
+ 472 1706
= 0 2407
= 2407 0
+ 1 96
spec 6 96 262
+ 1 1696
+ 1 1706
= 2413 5
= 1706 0
+ 1 1695
+ 1 1705
= 2417 5
= 1705 0
+ 1 1694
+ 1 1704
= 2421 5
= 1704 0
+ 96 1
add0 96
law 2425
+ 96 900
+ 111 912
= 2428 112
= 912 0
+ 1 899
+ 1 911
= 2432 5
refl 2431
law 2434
subst 2433 899 1 2345 2435
= 912 2349
spec 52 111 262
refl 900
law 2439
subst 2437 474 1 2438 2440
subst 2430 2431 908 2436 2441
subst 2430 908 1 2339 2442
refl 2427
law 2444
subst 2429 900 1 2443 2445
+ 0 912
= 1704 2447
spec 56 96 262
refl 1694
law 2450
subst 2448 453 96 2449 2451
subst 2423 2427 2424 2446 2452
subst 2423 2424 96 2426 2453
refl 2420
law 2455
subst 2422 1694 96 2454 2456
+ 0 1704
= 1705 2458
refl 1695
law 2460
subst 2459 199 1 2373 2461
subst 2419 2420 2410 2457 2462
subst 2419 2410 96 2411 2463
refl 2416
law 2465
subst 2418 1695 96 2464 2466
+ 0 1705
= 1706 2468
refl 1696
law 2470
subst 2469 472 1 2384 2471
subst 2415 2416 2410 2467 2472
subst 2415 2410 96 2411 2473
refl 2412
law 2475
subst 2414 1696 96 2474 2476
+ 0 1706
= 2407 2478
refl 1697
law 2480
subst 2479 51 1 2395 2481
subst 2409 2412 2410 2477 2482
subst 2409 2410 96 2411 2483
subst 2408 1697 96 2484 2481
mp 1959 2406 2485
subst 1689 1698 1350 1958 2486
mp 1664 1688 2487
= 2228 0
+ 455 1
+ 474 2490
+ 473 2491
+ 199 2492
+ 472 2493
+ 51 2494
+ 1987 2495
+ 480 2494
= 2497 1355
+ 487 1
+ 475 2499
+ 474 2500
+ 473 2501
+ 199 2502
+ 498 2503
= 2504 1368
+ 51 2503
+ 2002 2506
= 2507 1372
imp 2505 2508
imp 909 2509
+ 513 1
+ 493 2511
+ 475 2512
+ 474 2513
+ 473 2514
+ 524 2515
= 2516 8
+ 51 2515
+ 2014 2518
= 2519 935
imp 2517 2520
imp 909 2521
all 2522
+ 536 1
+ 519 2524
+ 493 2525
+ 475 2526
+ 474 2527
+ 547 2528
= 2529 8
+ 51 2528
+ 2027 2531
= 2532 217
imp 2530 2533
imp 940 2534
all 2535
all 2536
spec 2048 2494 2049
spec 2537 1 2538
spec 2523 1355 2539
spec 2510 0 2540
mp 909 2541 982
+ 479 2493
= 2543 1354
+ 497 2502
= 2545 1367
+ 51 2502
+ 611 2547
= 2548 1441
imp 2546 2549
imp 909 2550
+ 523 2514
= 2552 8
+ 51 2514
+ 620 2554
= 2555 935
imp 2553 2556
imp 909 2557
all 2558
+ 546 2527
= 2560 8
+ 51 2527
+ 630 2562
= 2563 217
imp 2561 2564
imp 940 2565
all 2566
all 2567
spec 2090 2493 2091
spec 2568 1 2569
spec 2559 1354 2570
spec 2551 8 2571
mp 909 2572 982
+ 478 2492
= 2574 1353
+ 496 2501
= 2576 1366
+ 51 2501
+ 682 2578
= 2579 1486
imp 2577 2580
imp 909 2581
+ 522 2513
= 2583 8
+ 51 2513
+ 691 2585
= 2586 935
imp 2584 2587
imp 909 2588
all 2589
+ 545 2526
= 2591 8
+ 51 2526
+ 700 2593
= 2594 217
imp 2592 2595
imp 940 2596
all 2597
all 2598
spec 2132 2492 2133
spec 2599 1 2600
spec 2590 1353 2601
spec 2582 20 2602
mp 909 2603 982
+ 477 2491
= 2605 1352
+ 495 2500
= 2607 1365
+ 51 2500
+ 728 2609
= 2610 1531
imp 2608 2611
imp 909 2612
+ 521 2512
= 2614 8
+ 51 2512
+ 737 2616
= 2617 935
imp 2615 2618
imp 909 2619
all 2620
+ 544 2525
= 2622 8
+ 51 2525
+ 746 2624
= 2625 217
imp 2623 2626
imp 940 2627
all 2628
all 2629
spec 2174 2491 2175
spec 2630 1 2631
spec 2621 1352 2632
spec 2613 96 2633
mp 909 2634 982
+ 476 2490
= 2636 1351
+ 494 2499
= 2638 1364
+ 51 2499
+ 774 2640
= 2641 1576
imp 2639 2642
imp 909 2643
+ 520 2511
= 2645 8
+ 51 2511
+ 783 2647
= 2648 935
imp 2646 2649
imp 909 2650
all 2651
+ 543 2524
= 2653 8
+ 51 2524
+ 792 2655
= 2656 217
imp 2654 2657
imp 940 2658
all 2659
all 2660
+ 2199 640
= 2662 217
imp 1601 2663
imp 940 2664
all 2665
all 2666
all 2667
spec 975 476 976
spec 2668 2490 2669
spec 2661 1 2670
spec 2652 1351 2671
spec 2644 111 2672
mp 909 2673 982
+ 55 1
+ 818 2675
= 2676 1618
imp 607 2677
imp 486 2678
= 2676 530
imp 1930 2680
imp 486 2681
all 2682
= 2676 217
imp 1930 2684
imp 535 2685
all 2686
all 2687
spec 1641 1 1642
spec 2688 54 2689
spec 2683 54 2690
spec 2679 207 2691
mp 486 2692 602
mp 607 2693 675
mp 2637 2674 2694
mp 2606 2635 2695
mp 2575 2604 2696
mp 2544 2573 2697
mp 2498 2542 2698
= 207 2495
= 2228 2222
imp 2227 2701
imp 2221 2702
= 230 0
+ 54 230
= 2705 11
imp 2704 2706
imp 2226 2707
all 2708
spec 2238 207 2239
spec 2709 1987 2710
spec 2703 2495 2711
mp 2219 2712 2308
+ 472 2503
= 0 2714
= 2714 0
spec 6 207 262
+ 1 2494
+ 1 2503
= 2719 5
= 2503 0
+ 1 2493
+ 1 2502
= 2723 5
= 2502 0
+ 1 2492
+ 1 2501
= 2727 5
= 2501 0
+ 1 2491
+ 1 2500
= 2731 5
= 2500 0
+ 1 2490
+ 1 2499
= 2735 5
= 2499 0
+ 207 1
add0 207
law 2739
= 2499 2
spec 56 207 262
refl 2490
law 2743
subst 2741 455 207 2742 2744
subst 2737 2738 207 2740 2745
refl 2734
law 2747
subst 2736 2490 207 2746 2748
+ 0 2499
= 2500 2750
refl 2491
law 2752
subst 2751 474 1 2438 2753
subst 2733 2734 584 2749 2754
subst 2733 584 207 2717 2755
refl 2730
law 2757
subst 2732 2491 207 2756 2758
+ 0 2500
= 2501 2760
refl 2492
law 2762
subst 2761 473 1 2362 2763
subst 2729 2730 584 2759 2764
subst 2729 584 207 2717 2765
refl 2726
law 2767
subst 2728 2492 207 2766 2768
+ 0 2501
= 2502 2770
refl 2493
law 2772
subst 2771 199 1 2373 2773
subst 2725 2726 584 2769 2774
subst 2725 584 207 2717 2775
refl 2722
law 2777
subst 2724 2493 207 2776 2778
+ 0 2502
= 2503 2780
refl 2494
law 2782
subst 2781 472 1 2384 2783
subst 2721 2722 584 2779 2784
subst 2721 584 207 2717 2785
refl 2718
law 2787
subst 2720 2494 207 2786 2788
+ 0 2503
= 2714 2790
refl 2495
law 2792
subst 2791 51 1 2395 2793
subst 2716 2718 584 2789 2794
subst 2716 584 207 2717 2795
subst 2715 2495 207 2796 2793
mp 2700 2713 2797
subst 2489 2496 1356 2699 2798
spec 197 207 262
subst 1667 657 1356 2799 2800
mp 1663 2488 2801
subst 1345 1357 1174 1662 2802
mp 1322 1344 2803
+ 472 1184
= 0 2805
= 2805 0
+ 1 20
spec 6 20 262
+ 1 1176
+ 1 1184
= 2811 5
= 1184 0
+ 1 1175
+ 1 1183
= 2815 5
= 1183 0
+ 20 1
add0 20
law 2819
+ 20 901
+ 96 913
= 2822 97
= 913 0
+ 1 900
+ 1 912
= 2826 5
refl 2825
law 2828
subst 2827 900 1 2443 2829
= 913 2447
refl 901
law 2832
subst 2831 473 1 2362 2833
subst 2824 2825 908 2830 2834
subst 2824 908 1 2339 2835
refl 2821
law 2837
subst 2823 901 1 2836 2838
+ 0 913
= 1183 2840
spec 56 20 262
refl 1175
law 2843
subst 2841 452 20 2842 2844
subst 2817 2821 2818 2839 2845
subst 2817 2818 20 2820 2846
refl 2814
law 2848
subst 2816 1175 20 2847 2849
+ 0 1183
= 1184 2851
refl 1176
law 2853
subst 2852 472 1 2384 2854
subst 2813 2814 2808 2850 2855
subst 2813 2808 20 2809 2856
refl 2810
law 2858
subst 2812 1176 20 2857 2859
+ 0 1184
= 2805 2861
refl 1177
law 2863
subst 2862 51 1 2395 2864
subst 2807 2810 2808 2860 2865
subst 2807 2808 20 2809 2866
subst 2806 1177 20 2867 2864
mp 1321 2804 2868
subst 1171 1178 898 1320 2869
mp 1148 1170 2870
+ 472 915
= 0 2872
= 2872 0
+ 1 8
spec 6 8 262
+ 1 903
+ 1 915
= 2878 5
= 915 0
+ 8 1
add0 8
law 2882
+ 8 902
+ 20 914
= 2885 28
= 914 0
+ 1 901
+ 1 913
= 2889 5
refl 2888
law 2891
subst 2890 901 1 2836 2892
= 914 2840
refl 902
law 2895
subst 2894 199 1 2373 2896
subst 2887 2888 908 2893 2897
subst 2887 908 1 2339 2898
refl 2884
law 2900
subst 2886 902 1 2899 2901
+ 0 914
= 915 2903
spec 56 8 262
refl 903
law 2906
subst 2904 451 8 2905 2907
subst 2880 2884 2881 2902 2908
subst 2880 2881 8 2883 2909
refl 2877
law 2911
subst 2879 903 8 2910 2912
+ 0 915
= 2872 2914
refl 904
law 2916
subst 2915 51 1 2395 2917
subst 2874 2877 2875 2913 2918
subst 2874 2875 8 2876 2919
subst 2873 904 8 2920 2917
mp 1147 2871 2921
subst 896 905 471 1146 2922
mp 867 895 2923
+ 54 8
= 2925 0
+ 472 902
+ 55 2927
+ 1987 2928
+ 480 2927
= 2930 480
+ 199 914
+ 498 2932
= 2933 498
+ 55 2932
+ 2002 2935
= 2936 507
imp 2934 2937
imp 486 2938
+ 473 928
+ 524 2940
= 2941 8
+ 55 2940
+ 2014 2943
= 2944 530
imp 2942 2945
imp 486 2946
all 2947
+ 474 945
+ 547 2949
= 2950 8
+ 55 2949
+ 2027 2952
= 2953 217
imp 2951 2954
imp 535 2955
all 2956
all 2957
+ 2041 567
= 2959 217
imp 2040 2960
imp 535 2961
all 2962
all 2963
all 2964
spec 583 480 596
spec 2965 2927 2966
spec 2958 54 2967
spec 2948 480 2968
spec 2939 0 2969
mp 486 2970 602
+ 479 902
= 2972 479
+ 497 914
= 2974 497
+ 51 914
+ 611 2976
= 2977 611
imp 2975 2978
imp 909 2979
+ 523 928
= 2981 8
+ 51 928
+ 620 2983
= 2984 935
imp 2982 2985
imp 909 2986
all 2987
+ 546 945
= 2989 8
+ 51 945
+ 630 2991
= 2992 217
imp 2990 2993
imp 940 2994
all 2995
all 2996
spec 2090 902 2091
spec 2997 1 2998
spec 2988 479 2999
spec 2980 8 3000
mp 909 3001 982
+ 478 901
= 3003 478
+ 496 913
= 3005 496
+ 682 1031
= 3007 682
imp 3006 3008
imp 909 3009
+ 522 927
= 3011 8
+ 691 1038
= 3013 935
imp 3012 3014
imp 909 3015
all 3016
+ 545 944
= 3018 8
+ 700 1046
= 3020 217
imp 3019 3021
imp 940 3022
all 3023
all 3024
spec 2132 901 2133
spec 3025 1 3026
spec 3017 478 3027
spec 3010 20 3028
mp 909 3029 982
+ 477 900
= 3031 477
+ 495 912
= 3033 495
+ 728 1062
= 3035 728
imp 3034 3036
imp 909 3037
+ 521 926
= 3039 8
+ 737 1069
= 3041 935
imp 3040 3042
imp 909 3043
all 3044
+ 544 943
= 3046 8
+ 746 1077
= 3048 217
imp 3047 3049
imp 940 3050
all 3051
all 3052
spec 2174 900 2175
spec 3053 1 3054
spec 3045 477 3055
spec 3038 96 3056
mp 909 3057 982
+ 774 1093
= 3059 774
imp 1901 3060
imp 909 3061
+ 783 1100
= 3063 935
imp 1907 3064
imp 909 3065
all 3066
+ 792 1108
= 3068 217
imp 1914 3069
imp 940 3070
all 3071
all 3072
spec 2668 899 2669
spec 3073 1 3074
spec 3067 476 3075
spec 3062 111 3076
mp 909 3077 982
mp 1899 3078 1953
mp 3032 3058 3079
mp 3004 3030 3080
mp 2973 3002 3081
mp 2931 2971 3082
= 0 2928
= 2925 2222
imp 88 3085
imp 2221 3086
spec 2238 0 2239
spec 2237 1987 3088
spec 3087 2928 3089
mp 2219 3090 2308
+ 451 2932
= 0 3092
= 3092 0
add0 0
law 3095
+ 0 2927
+ 8 2932
= 3098 11
= 2932 0
+ 1 902
+ 1 914
= 3102 5
refl 3101
law 3104
subst 3103 902 1 2899 3105
= 2932 2903
refl 2927
law 3108
subst 3107 472 1 2384 3109
subst 3100 3101 908 3106 3110
subst 3100 908 1 2339 3111
refl 3097
law 3113
subst 3099 2927 1 3112 3114
+ 0 2932
= 3092 3116
spec 56 0 262
refl 2928
law 3119
subst 3117 55 0 3118 3120
subst 3094 3097 2 3115 3121
subst 3094 2 0 3096 3122
subst 3093 2928 0 3123 3120
mp 3084 3091 3124
subst 2926 2929 481 3083 3125
spec 197 0 262
subst 870 196 481 3126 3127
mp 866 2924 3128
subst 465 482 463 865 3129
refl 441
law 3131
subst 464 441 463 3130 3132
+ 51 2927
+ 463 3134
+ 462 2927
= 3136 462
+ 504 2932
= 3138 504
+ 51 2932
+ 509 3140
= 3141 509
imp 3139 3142
imp 607 3143
+ 513 457
+ 487 3145
+ 455 3146
+ 454 3147
+ 453 3148
+ 3149 2940
= 3150 8
+ 55 3149
+ 51 2940
+ 3152 3153
= 3154 530
imp 3151 3155
imp 607 3156
all 3157
+ 536 457
+ 513 3159
+ 487 3160
+ 455 3161
+ 454 3162
+ 3163 2949
= 3164 8
+ 55 3163
+ 51 2949
+ 3166 3167
= 3168 217
imp 3165 3169
imp 626 3170
all 3171
all 3172
+ 558 457
+ 536 3174
+ 513 3175
+ 487 3176
+ 455 3177
+ 3178 96
= 3179 8
+ 55 3178
+ 3181 640
= 3182 217
imp 3180 3183
imp 626 3184
all 3185
all 3186
all 3187
spec 656 462 669
spec 3188 2927 3189
spec 3173 54 3190
spec 3158 462 3191
spec 3144 0 3192
mp 607 3193 675
+ 461 902
= 3195 461
+ 503 914
= 3197 503
+ 613 2976
= 3199 613
imp 3198 3200
imp 607 3201
+ 3148 928
= 3203 8
+ 55 3148
+ 3205 2983
= 3206 530
imp 3204 3207
imp 607 3208
all 3209
+ 3162 945
= 3211 8
+ 55 3162
+ 3213 2991
= 3214 217
imp 3212 3215
imp 626 3216
all 3217
all 3218
+ 3177 96
= 3220 8
+ 55 3177
+ 3222 640
= 3223 217
imp 3221 3224
imp 626 3225
all 3226
all 3227
all 3228
spec 656 461 669
spec 3229 902 3230
spec 3219 54 3231
spec 3210 461 3232
spec 3202 8 3233
mp 607 3234 675
+ 460 901
= 3236 460
+ 502 913
= 3238 502
+ 684 1031
= 3240 684
imp 3239 3241
imp 607 3242
+ 3147 927
= 3244 8
+ 55 3147
+ 3246 1038
= 3247 530
imp 3245 3248
imp 607 3249
all 3250
+ 3161 944
= 3252 8
+ 55 3161
+ 3254 1046
= 3255 217
imp 3253 3256
imp 626 3257
all 3258
all 3259
+ 3176 96
= 3261 8
+ 55 3176
+ 3263 640
= 3264 217
imp 3262 3265
imp 626 3266
all 3267
all 3268
all 3269
spec 656 460 669
spec 3270 901 3271
spec 3260 54 3272
spec 3251 460 3273
spec 3243 20 3274
mp 607 3275 675
+ 459 900
= 3277 459
+ 501 912
= 3279 501
+ 730 1062
= 3281 730
imp 3280 3282
imp 607 3283
+ 3146 926
= 3285 8
+ 55 3146
+ 3287 1069
= 3288 530
imp 3286 3289
imp 607 3290
all 3291
+ 3160 943
= 3293 8
+ 55 3160
+ 3295 1077
= 3296 217
imp 3294 3297
imp 626 3298
all 3299
all 3300
+ 3175 96
= 3302 8
+ 55 3175
+ 3304 640
= 3305 217
imp 3303 3306
imp 626 3307
all 3308
all 3309
all 3310
spec 656 459 669
spec 3311 900 3312
spec 3301 54 3313
spec 3292 459 3314
spec 3284 96 3315
mp 607 3316 675
+ 458 899
= 3318 458
+ 500 911
= 3320 500
+ 776 1093
= 3322 776
imp 3321 3323
imp 607 3324
+ 3145 925
= 3326 8
+ 55 3145
+ 3328 1100
= 3329 530
imp 3327 3330
imp 607 3331
all 3332
+ 3159 942
= 3334 8
+ 55 3159
+ 3336 1108
= 3337 217
imp 3335 3338
imp 626 3339
all 3340
all 3341
+ 3174 96
= 3343 8
+ 55 3174
+ 3345 640
= 3346 217
imp 3344 3347
imp 626 3348
all 3349
all 3350
all 3351
spec 656 458 669
spec 3352 899 3353
spec 3342 54 3354
spec 3333 458 3355
spec 3325 111 3356
mp 607 3357 675
+ 457 1
= 3359 457
+ 820 1121
= 3361 820
imp 3360 3362
imp 607 3363
= 3359 8
= 3361 530
imp 3365 3366
imp 607 3367
all 3368
= 3361 217
imp 3365 3370
imp 626 3371
all 3372
all 3373
+ 457 96
= 3375 8
+ 820 640
= 3377 217
imp 3376 3378
imp 626 3379
all 3380
all 3381
all 3382
spec 656 457 669
spec 3383 1 3384
spec 3374 54 3385
spec 3369 457 3386
spec 3364 207 3387
mp 607 3388 675
spec 3 457 262
mp 3360 3389 3390
mp 3319 3358 3391
mp 3278 3317 3392
mp 3237 3276 3393
mp 3196 3235 3394
mp 3137 3194 3395
= 1 3134
= 442 463
+ 451 504
= 369 3399
= 1 0
+ 3399 0
= 449 3402
imp 3401 3403
imp 3400 3404
= 399 8
+ 399 1
= 3407 11
imp 3401 3408
imp 3406 3409
all 3410
= 425 8
+ 425 20
= 3413 11
imp 187 3414
imp 3412 3415
all 3416
all 3417
spec 194 442 262
spec 3418 1 3419
spec 3411 463 3420
spec 3405 3134 3421
= 369 0
+ 54 378
+ 54 368
= 3425 0
+ 55 470
+ 1987 3427
+ 480 470
= 3429 462
+ 498 492
= 3431 504
+ 55 492
+ 2002 3433
= 3434 509
imp 3432 3435
imp 486 3436
+ 524 518
= 3438 8
+ 55 518
+ 2014 3440
= 3441 530
imp 3439 3442
imp 486 3443
all 3444
+ 547 541
= 3446 8
+ 55 541
+ 2027 3448
= 3449 217
imp 3447 3450
imp 535 3451
all 3452
all 3453
spec 2965 470 2966
spec 3454 54 3455
spec 3445 462 3456
spec 3437 0 3457
mp 486 3458 602
+ 479 469
= 3460 461
+ 497 491
= 3462 503
+ 611 610
= 3464 613
imp 3463 3465
imp 486 3466
+ 523 517
= 3468 8
+ 620 619
= 3470 530
imp 3469 3471
imp 486 3472
all 3473
+ 546 540
= 3475 8
+ 630 629
= 3477 217
imp 3476 3478
imp 535 3479
all 3480
all 3481
+ 2083 567
= 3483 217
imp 2082 3484
imp 535 3485
all 3486
all 3487
all 3488
spec 583 479 596
spec 3489 469 3490
spec 3482 54 3491
spec 3474 461 3492
spec 3467 8 3493
mp 486 3494 602
+ 478 468
= 3496 460
+ 496 490
= 3498 502
+ 682 681
= 3500 684
imp 3499 3501
imp 486 3502
+ 522 516
= 3504 8
+ 691 690
= 3506 530
imp 3505 3507
imp 486 3508
all 3509
+ 545 539
= 3511 8
+ 700 699
= 3513 217
imp 3512 3514
imp 535 3515
all 3516
all 3517
+ 2125 567
= 3519 217
imp 2124 3520
imp 535 3521
all 3522
all 3523
all 3524
spec 583 478 596
spec 3525 468 3526
spec 3518 54 3527
spec 3510 460 3528
spec 3503 20 3529
mp 486 3530 602
+ 477 467
= 3532 459
+ 495 489
= 3534 501
+ 728 727
= 3536 730
imp 3535 3537
imp 486 3538
+ 521 515
= 3540 8
+ 737 736
= 3542 530
imp 3541 3543
imp 486 3544
all 3545
+ 544 538
= 3547 8
+ 746 745
= 3549 217
imp 3548 3550
imp 535 3551
all 3552
all 3553
+ 2167 567
= 3555 217
imp 2166 3556
imp 535 3557
all 3558
all 3559
all 3560
spec 583 477 596
spec 3561 467 3562
spec 3554 54 3563
spec 3546 459 3564
spec 3539 96 3565
mp 486 3566 602
+ 476 466
= 3568 458
+ 494 488
= 3570 500
+ 774 773
= 3572 776
imp 3571 3573
imp 486 3574
+ 520 514
= 3576 8
+ 783 782
= 3578 530
imp 3577 3579
imp 486 3580
all 3581
+ 543 537
= 3583 8
+ 792 791
= 3585 217
imp 3584 3586
imp 535 3587
all 3588
all 3589
spec 2206 466 2207
spec 3590 54 3591
spec 3582 458 3592
spec 3575 111 3593
mp 486 3594 602
+ 54 456
= 3596 457
+ 818 817
= 3598 820
imp 3597 3599
imp 486 3600
= 3596 8
= 3598 530
imp 3602 3603
imp 486 3604
all 3605
= 3598 217
imp 3602 3607
imp 535 3608
all 3609
all 3610
spec 1641 456 1642
spec 3611 54 3612
spec 3606 457 3613
spec 3601 207 3614
mp 486 3615 602
= 3596 0
+ 0 54
= 196 3618
spec 18 54 262
spec 3619 456 3620
subst 3617 815 457 859 3621
mp 3597 3616 3622
mp 3569 3595 3623
mp 3533 3567 3624
mp 3497 3531 3625
mp 3461 3495 3626
mp 3430 3459 3627
= 378 3427
= 368 0
= 3425 2222
imp 3630 3631
imp 2221 3632
= 398 0
+ 54 398
= 3635 11
imp 3634 3636
imp 2226 3637
all 3638
spec 2238 378 2239
spec 3639 1987 3640
spec 3633 3427 3641
mp 2219 3642 2308
+ 451 1172
+ 55 3644
+ 3645 1177
+ 3644 1176
= 3647 470
+ 452 1181
+ 3649 1184
= 3650 492
+ 55 3649
+ 3652 1188
= 3653 3433
imp 3651 3654
imp 607 3655
+ 453 1193
+ 3657 1196
= 3658 8
+ 55 3657
+ 3660 1200
= 3661 530
imp 3659 3662
imp 607 3663
all 3664
+ 454 1206
+ 3666 1209
= 3667 8
+ 55 3666
+ 3669 1213
= 3670 217
imp 3668 3671
imp 626 3672
all 3673
all 3674
+ 455 1220
+ 3676 96
= 3677 8
+ 55 3676
+ 3679 640
= 3680 217
imp 3678 3681
imp 626 3682
all 3683
all 3684
all 3685
spec 656 3644 669
spec 3686 1176 3687
spec 3675 54 3688
spec 3665 470 3689
spec 3656 0 3690
mp 607 3691 675
+ 55 1181
+ 3693 1243
= 3694 610
imp 1241 3695
imp 607 3696
+ 55 1193
+ 3698 1251
= 3699 530
imp 1249 3700
imp 607 3701
all 3702
+ 55 1206
+ 3704 1260
= 3705 217
imp 1258 3706
imp 626 3707
all 3708
all 3709
+ 55 1220
+ 3711 640
= 3712 217
imp 1268 3713
imp 626 3714
all 3715
all 3716
all 3717
spec 656 1172 669
spec 3718 1175 3719
spec 3710 54 3720
spec 3703 469 3721
spec 3697 8 3722
mp 607 3723 675
mp 1239 3724 1318
mp 3648 3692 3725
= 377 3645
+ 451 3649
= 367 3728
+ 3728 0
= 368 3730
imp 274 3731
imp 3729 3732
= 397 8
= 398 11
imp 286 3735
imp 3734 3736
all 3737
= 423 8
+ 423 20
= 3740 11
imp 187 3741
imp 3739 3742
all 3743
all 3744
spec 194 377 262
spec 3745 20 3746
spec 3738 3645 3747
spec 3733 1177 3748
= 367 0
+ 474 466
+ 453 3751
+ 199 3752
+ 451 3753
+ 55 3754
+ 3755 1992
+ 3754 1991
= 3757 3644
+ 475 488
+ 454 3759
+ 473 3760
+ 452 3761
+ 3762 1999
= 3763 3649
+ 55 3762
+ 3765 2003
= 3766 3652
imp 3764 3767
imp 607 3768
+ 493 514
+ 455 3770
+ 474 3771
+ 453 3772
+ 3773 2011
= 3774 8
+ 55 3773
+ 3776 2015
= 3777 530
imp 3775 3778
imp 607 3779
all 3780
+ 519 537
+ 487 3782
+ 475 3783
+ 454 3784
+ 3785 2024
= 3786 8
+ 55 3785
+ 3788 2028
= 3789 217
imp 3787 3790
imp 626 3791
all 3792
all 3793
+ 542 559
+ 513 3795
+ 493 3796
+ 455 3797
+ 3798 96
= 3799 8
+ 55 3798
+ 3801 640
= 3802 217
imp 3800 3803
imp 626 3804
all 3805
all 3806
all 3807
spec 656 3754 669
spec 3808 1991 3809
spec 3794 54 3810
spec 3781 3644 3811
spec 3769 0 3812
mp 607 3813 675
+ 3753 1990
= 3815 1172
+ 3761 1998
= 3817 1181
+ 55 3761
+ 3819 2059
= 3820 3693
imp 3818 3821
imp 607 3822
+ 3772 2010
= 3824 8
+ 55 3772
+ 3826 2066
= 3827 530
imp 3825 3828
imp 607 3829
all 3830
+ 3784 2023
= 3832 8
+ 55 3784
+ 3834 2074
= 3835 217
imp 3833 3836
imp 626 3837
all 3838
all 3839
+ 3797 96
= 3841 8
+ 55 3797
+ 3843 640
= 3844 217
imp 3842 3845
imp 626 3846
all 3847
all 3848
all 3849
spec 656 3753 669
spec 3850 1990 3851
spec 3840 54 3852
spec 3831 1172 3853
spec 3823 8 3854
mp 607 3855 675
+ 3752 1989
= 3857 468
+ 3760 1997
= 3859 490
+ 51 3760
+ 3861 2101
= 3862 1283
imp 3860 3863
imp 909 3864
+ 3771 2009
= 3866 8
+ 51 3771
+ 3868 2108
= 3869 935
imp 3867 3870
imp 909 3871
all 3872
+ 3783 2022
= 3874 8
+ 51 3783
+ 3876 2116
= 3877 217
imp 3875 3878
imp 940 3879
all 3880
all 3881
+ 3796 96
= 3883 8
+ 51 3796
+ 3885 640
= 3886 217
imp 3884 3887
imp 940 3888
all 3889
all 3890
all 3891
spec 975 3752 976
spec 3892 1989 3893
spec 3882 1 3894
spec 3873 468 3895
spec 3865 20 3896
mp 909 3897 982
+ 3751 1988
= 3899 467
+ 3759 1996
= 3901 489
+ 55 3759
+ 3903 2143
= 3904 727
imp 3902 3905
imp 607 3906
+ 3770 2008
= 3908 8
+ 55 3770
+ 3910 2150
= 3911 530
imp 3909 3912
imp 607 3913
all 3914
+ 3782 2021
= 3916 8
+ 55 3782
+ 3918 2158
= 3919 217
imp 3917 3920
imp 626 3921
all 3922
all 3923
+ 3795 96
= 3925 8
+ 55 3795
+ 3927 640
= 3928 217
imp 3926 3929
imp 626 3930
all 3931
all 3932
all 3933
spec 656 3751 669
spec 3934 1988 3935
spec 3924 54 3936
spec 3915 467 3937
spec 3907 96 3938
mp 607 3939 675
+ 51 488
+ 3941 2181
= 3942 773
imp 1092 3943
imp 486 3944
+ 51 514
+ 3946 2186
= 3947 530
imp 1099 3948
imp 486 3949
all 3950
+ 51 537
+ 3952 2192
= 3953 217
imp 1107 3954
imp 535 3955
all 3956
all 3957
+ 51 559
+ 3959 567
= 3960 217
imp 800 3961
imp 535 3962
all 3963
all 3964
all 3965
spec 583 466 596
spec 3966 899 3967
spec 3958 54 3968
spec 3951 466 3969
spec 3945 111 3970
mp 486 3971 602
mp 1090 3972 1141
mp 3900 3940 3973
mp 3858 3898 3974
mp 3816 3856 3975
mp 3758 3814 3976
= 376 3755
+ 451 3762
= 366 3979
+ 3979 0
= 367 3981
imp 1968 3982
imp 3980 3983
= 396 8
= 397 11
imp 2227 3986
imp 3985 3987
all 3988
= 422 8
+ 422 20
= 3991 11
imp 187 3992
imp 3990 3993
all 3994
all 3995
spec 194 376 262
spec 3996 111 3997
spec 3989 3755 3998
spec 3984 1992 3999
= 366 0
+ 451 1354
+ 55 4002
+ 453 477
+ 199 4004
+ 472 4005
+ 51 4006
+ 4003 4007
+ 4002 4006
= 4009 3754
+ 452 1367
+ 454 495
+ 473 4012
+ 199 4013
+ 4011 4014
= 4015 3762
+ 55 4011
+ 51 4014
+ 4017 4018
= 4019 3765
imp 4016 4020
imp 607 4021
+ 453 1384
+ 455 521
+ 474 4024
+ 473 4025
+ 4023 4026
= 4027 8
+ 55 4023
+ 51 4026
+ 4029 4030
= 4031 530
imp 4028 4032
imp 607 4033
all 4034
+ 454 1402
+ 487 544
+ 475 4037
+ 474 4038
+ 4036 4039
= 4040 8
+ 55 4036
+ 51 4039
+ 4042 4043
= 4044 217
imp 4041 4045
imp 626 4046
all 4047
all 4048
+ 558 54
+ 542 4050
+ 519 4051
+ 493 4052
+ 455 4053
+ 4054 96
= 4055 8
+ 55 4054
+ 4057 640
= 4058 217
imp 4056 4059
imp 626 4060
all 4061
all 4062
all 4063
spec 656 4002 669
spec 4064 4006 4065
spec 4049 54 4066
spec 4035 3754 4067
spec 4022 0 4068
mp 607 4069 675
+ 1354 4005
= 4071 3753
+ 1367 4013
= 4073 3761
+ 55 1367
+ 51 4013
+ 4075 4076
= 4077 3819
imp 4074 4078
imp 607 4079
+ 1384 4025
= 4081 8
+ 55 1384
+ 51 4025
+ 4083 4084
= 4085 530
imp 4082 4086
imp 607 4087
all 4088
+ 1402 4038
= 4090 8
+ 55 1402
+ 51 4038
+ 4092 4093
= 4094 217
imp 4091 4095
imp 626 4096
all 4097
all 4098
+ 4053 96
= 4100 8
+ 55 4053
+ 4102 640
= 4103 217
imp 4101 4104
imp 626 4105
all 4106
all 4107
all 4108
spec 656 1354 669
spec 4109 4005 4110
spec 4099 54 4111
spec 4089 3753 4112
spec 4080 8 4113
mp 607 4114 675
+ 1353 4004
= 4116 3752
+ 1366 4012
= 4118 3760
+ 51 4012
+ 1486 4120
= 4121 3861
imp 4119 4122
imp 909 4123
+ 1383 4024
= 4125 8
+ 51 4024
+ 1494 4127
= 4128 935
imp 4126 4129
imp 909 4130
all 4131
+ 1401 4037
= 4133 8
+ 51 4037
+ 1503 4135
= 4136 217
imp 4134 4137
imp 940 4138
all 4139
all 4140
+ 4052 96
= 4142 8
+ 51 4052
+ 4144 640
= 4145 217
imp 4143 4146
imp 940 4147
all 4148
all 4149
all 4150
spec 975 1353 976
spec 4151 4004 4152
spec 4141 1 4153
spec 4132 3752 4154
spec 4124 20 4155
mp 909 4156 982
+ 1352 477
= 4158 3751
+ 1365 495
= 4160 3759
+ 55 495
+ 1531 4162
= 4163 3903
imp 4161 4164
imp 486 4165
+ 1382 521
= 4167 8
+ 55 521
+ 1539 4169
= 4170 530
imp 4168 4171
imp 486 4172
all 4173
+ 1400 544
= 4175 8
+ 55 544
+ 1548 4177
= 4178 217
imp 4176 4179
imp 535 4180
all 4181
all 4182
+ 4051 96
= 4184 8
+ 51 4051
+ 4186 567
= 4187 217
imp 4185 4188
imp 535 4189
all 4190
all 4191
all 4192
spec 583 1352 596
spec 4193 477 4194
spec 4183 54 4195
spec 4174 3751 4196
spec 4166 96 4197
mp 486 4198 602
+ 1351 476
= 4200 466
+ 1364 494
= 4202 488
+ 1576 774
= 4204 3941
imp 4203 4205
imp 909 4206
+ 1381 520
= 4208 8
+ 1584 783
= 4210 935
imp 4209 4211
imp 909 4212
all 4213
+ 1399 543
= 4215 8
+ 1593 792
= 4217 217
imp 4216 4218
imp 940 4219
all 4220
all 4221
+ 4050 96
= 4223 8
+ 51 4050
+ 4225 640
= 4226 217
imp 4224 4227
imp 940 4228
all 4229
all 4230
all 4231
spec 975 1351 976
spec 4232 476 4233
spec 4222 1 4234
spec 4214 466 4235
spec 4207 111 4236
mp 909 4237 982
+ 1618 818
= 4239 817
imp 1617 4240
imp 607 4241
= 4239 530
imp 1623 4243
imp 607 4244
all 4245
= 4239 217
imp 1623 4247
imp 626 4248
all 4249
all 4250
+ 1618 640
= 4252 217
imp 1634 4253
imp 626 4254
all 4255
all 4256
all 4257
spec 656 54 669
spec 4258 54 4259
spec 4251 54 4260
spec 4246 456 4261
spec 4242 207 4262
mp 607 4263 675
mp 1617 4264 1656
mp 4201 4238 4265
mp 4159 4199 4266
mp 4117 4157 4267
mp 4072 4115 4268
mp 4010 4070 4269
= 242 4007
= 375 4003
+ 451 4011
= 365 4273
= 228 0
+ 4273 0
= 366 4276
imp 4275 4277
imp 4274 4278
= 395 8
= 396 11
imp 1984 4281
imp 4280 4282
all 4283
= 421 8
+ 421 20
= 4286 11
imp 187 4287
imp 4285 4288
all 4289
all 4290
spec 194 375 262
spec 4291 242 4292
spec 4284 4003 4293
spec 4279 4007 4294
= 365 0
+ 451 479
+ 55 4297
+ 2495 4298
+ 2494 4297
= 4300 4002
+ 452 497
+ 2503 4302
= 4303 4011
+ 55 4302
+ 2506 4305
= 4306 4017
imp 4304 4307
imp 486 4308
+ 453 523
+ 2515 4310
= 4311 8
+ 55 4310
+ 2518 4313
= 4314 530
imp 4312 4315
imp 486 4316
all 4317
+ 454 546
+ 2528 4319
= 4320 8
+ 55 4319
+ 2531 4322
= 4323 217
imp 4321 4324
imp 535 4325
all 4326
all 4327
+ 558 1
+ 542 4329
+ 519 4330
+ 493 4331
+ 475 4332
+ 4333 96
= 4334 8
+ 51 4333
+ 4336 567
= 4337 217
imp 4335 4338
imp 535 4339
all 4340
all 4341
all 4342
spec 583 2494 596
spec 4343 4297 4344
spec 4328 54 4345
spec 4318 4002 4346
spec 4309 0 4347
mp 486 4348 602
+ 2493 479
= 4350 1354
+ 2502 497
= 4352 1367
+ 55 497
+ 2547 4354
= 4355 4075
imp 4353 4356
imp 486 4357
+ 2514 523
= 4359 8
+ 55 523
+ 2554 4361
= 4362 530
imp 4360 4363
imp 486 4364
all 4365
+ 2527 546
= 4367 8
+ 55 546
+ 2562 4369
= 4370 217
imp 4368 4371
imp 535 4372
all 4373
all 4374
+ 4332 96
= 4376 8
+ 51 4332
+ 4378 567
= 4379 217
imp 4377 4380
imp 535 4381
all 4382
all 4383
all 4384
spec 583 2493 596
spec 4385 479 4386
spec 4375 54 4387
spec 4366 1354 4388
spec 4358 8 4389
mp 486 4390 602
+ 2492 478
= 4392 1353
+ 2501 496
= 4394 1366
+ 2578 682
= 4396 1486
imp 4395 4397
imp 909 4398
+ 2513 522
= 4400 8
+ 2585 691
= 4402 935
imp 4401 4403
imp 909 4404
all 4405
+ 2526 545
= 4407 8
+ 2593 700
= 4409 217
imp 4408 4410
imp 940 4411
all 4412
all 4413
+ 4331 96
= 4415 8
+ 51 4331
+ 4417 640
= 4418 217
imp 4416 4419
imp 940 4420
all 4421
all 4422
all 4423
spec 975 2492 976
spec 4424 478 4425
spec 4414 1 4426
spec 4406 1353 4427
spec 4399 20 4428
mp 909 4429 982
+ 2491 477
= 4431 1352
+ 2500 495
= 4433 1365
+ 2609 728
= 4435 1531
imp 4434 4436
imp 909 4437
+ 2512 521
= 4439 8
+ 2616 737
= 4441 935
imp 4440 4442
imp 909 4443
all 4444
+ 2525 544
= 4446 8
+ 2624 746
= 4448 217
imp 4447 4449
imp 940 4450
all 4451
all 4452
+ 4330 96
= 4454 8
+ 51 4330
+ 4456 640
= 4457 217
imp 4455 4458
imp 940 4459
all 4460
all 4461
all 4462
spec 975 2491 976
spec 4463 477 4464
spec 4453 1 4465
spec 4445 1352 4466
spec 4438 96 4467
mp 909 4468 982
+ 2490 476
= 4470 1351
+ 2499 494
= 4472 1364
+ 2640 774
= 4474 1576
imp 4473 4475
imp 909 4476
+ 2511 520
= 4478 8
+ 2647 783
= 4480 935
imp 4479 4481
imp 909 4482
all 4483
+ 2524 543
= 4485 8
+ 2655 792
= 4487 217
imp 4486 4488
imp 940 4489
all 4490
all 4491
+ 4329 96
= 4493 8
+ 51 4329
+ 4495 640
= 4496 217
imp 4494 4497
imp 940 4498
all 4499
all 4500
all 4501
spec 975 2490 976
spec 4502 476 4503
spec 4492 1 4504
spec 4484 1351 4505
spec 4477 111 4506
mp 909 4507 982
+ 2675 818
= 4509 1618
imp 486 4510
imp 607 4511
= 485 8
= 4509 530
imp 4513 4514
imp 607 4515
all 4516
= 4509 217
imp 4513 4518
imp 626 4519
all 4520
all 4521
= 2410 8
+ 2675 640
= 4524 217
imp 4523 4525
imp 626 4526
all 4527
all 4528
all 4529
spec 656 1 669
spec 4530 54 4531
spec 4522 54 4532
spec 4517 54 4533
spec 4512 207 4534
mp 607 4535 675
mp 486 4536 602
mp 4471 4508 4537
mp 4432 4469 4538
mp 4393 4430 4539
mp 4351 4391 4540
mp 4301 4349 4541
= 10 4298
= 206 2714
= 364 0
+ 2714 0
= 365 4546
imp 4545 4547
imp 4544 4548
= 230 8
= 394 0
= 395 11
imp 4551 4552
imp 4550 4553
all 4554
= 268 8
+ 268 20
= 4557 11
imp 187 4558
imp 4556 4559
all 4560
all 4561
spec 194 207 262
spec 4562 10 4563
spec 4555 2495 4564
spec 4549 4298 4565
mp 2700 4566 2797
+ 51 4297
+ 4568 2928
+ 4297 2927
= 4570 4297
+ 4302 2932
= 4572 4302
+ 51 4302
+ 4574 2935
= 4575 4305
imp 4573 4576
imp 486 4577
+ 4310 2940
= 4579 8
+ 51 4310
+ 4581 2943
= 4582 530
imp 4580 4583
imp 486 4584
all 4585
+ 4319 2949
= 4587 8
+ 51 4319
+ 4589 2952
= 4590 217
imp 4588 4591
imp 535 4592
all 4593
all 4594
+ 455 2037
+ 4596 96
= 4597 8
+ 51 4596
+ 4599 567
= 4600 217
imp 4598 4601
imp 535 4602
all 4603
all 4604
all 4605
spec 583 4297 596
spec 4606 2927 4607
spec 4595 54 4608
spec 4586 4297 4609
spec 4578 0 4610
mp 486 4611 602
+ 4354 2976
= 4613 4354
imp 2975 4614
imp 607 4615
+ 4361 2983
= 4617 530
imp 2982 4618
imp 607 4619
all 4620
+ 4369 2991
= 4622 217
imp 2990 4623
imp 626 4624
all 4625
all 4626
+ 55 2037
+ 4628 640
= 4629 217
imp 2082 4630
imp 626 4631
all 4632
all 4633
all 4634
spec 656 479 669
spec 4635 902 4636
spec 4627 54 4637
spec 4621 479 4638
spec 4616 8 4639
mp 607 4640 675
mp 2973 4641 3081
mp 4571 4612 4642
= 9 4568
+ 472 4302
= 130 4645
+ 4645 0
= 364 4647
imp 88 4648
imp 4646 4649
= 242 8
= 394 11
imp 187 4652
imp 4651 4653
all 4654
= 228 8
+ 228 20
= 4657 11
imp 187 4658
imp 4656 4659
all 4660
all 4661
spec 194 9 262
spec 4662 0 4663
spec 4655 4568 4664
spec 4650 2928 4665
= 2233 0
+ 1987 904
+ 480 903
= 4669 4297
+ 498 915
= 4671 4302
+ 2002 919
= 4673 4574
imp 4672 4674
imp 909 4675
+ 524 929
= 4677 8
+ 2014 933
= 4679 935
imp 4678 4680
imp 909 4681
all 4682
+ 547 946
= 4684 8
+ 2027 950
= 4686 217
imp 4685 4687
imp 940 4688
all 4689
all 4690
spec 2048 903 2049
spec 4691 1 4692
spec 4683 4297 4693
spec 4676 0 4694
mp 909 4695 982
+ 611 989
= 4697 4354
imp 2975 4698
imp 486 4699
+ 620 997
= 4701 530
imp 2982 4702
imp 486 4703
all 4704
+ 630 1006
= 4706 217
imp 2990 4707
imp 535 4708
all 4709
all 4710
spec 3489 902 3490
spec 4711 54 4712
spec 4705 479 4713
spec 4700 8 4714
mp 486 4715 602
mp 2973 4716 3081
mp 4670 4696 4717
= 2233 2222
imp 187 4719
imp 2221 4720
= 1633 11
imp 274 4722
imp 2226 4723
all 4724
spec 2238 8 2239
spec 4725 1987 4726
spec 4721 904 4727
mp 2219 4728 2308
mp 1147 4729 2921
subst 4667 4668 4568 4718 4730
spec 197 8 262
subst 876 2925 4568 4731 4732
mp 4644 4666 4733
mp 3084 4734 3124
subst 4545 4569 4298 4643 4735
mp 4543 4567 4736
subst 4296 4299 4003 4542 4737
mp 4272 4295 4738
= 1985 0
+ 1987 1697
+ 480 1696
= 4742 4006
+ 498 1706
= 4744 4014
+ 2002 1710
= 4746 4018
imp 4745 4747
imp 909 4748
+ 524 1720
= 4750 8
+ 2014 1724
= 4752 935
imp 4751 4753
imp 909 4754
all 4755
+ 547 1735
= 4757 8
+ 2027 1739
= 4759 217
imp 4758 4760
imp 940 4761
all 4762
all 4763
spec 2048 1696 2049
spec 4764 1 4765
spec 4756 4006 4766
spec 4749 0 4767
mp 909 4768 982
+ 479 1695
= 4770 4005
+ 497 1705
= 4772 4013
+ 611 1770
= 4774 4076
imp 4773 4775
imp 909 4776
+ 523 1719
= 4778 8
+ 620 1778
= 4780 935
imp 4779 4781
imp 909 4782
all 4783
+ 546 1734
= 4785 8
+ 630 1787
= 4787 217
imp 4786 4788
imp 940 4789
all 4790
all 4791
spec 2090 1695 2091
spec 4792 1 4793
spec 4784 4005 4794
spec 4777 8 4795
mp 909 4796 982
+ 478 1694
= 4798 4004
+ 496 1704
= 4800 4012
+ 682 1815
= 4802 4120
imp 4801 4803
imp 909 4804
+ 522 1718
= 4806 8
+ 691 1823
= 4808 935
imp 4807 4809
imp 909 4810
all 4811
+ 545 1733
= 4813 8
+ 700 1832
= 4815 217
imp 4814 4816
imp 940 4817
all 4818
all 4819
spec 2132 1694 2133
spec 4820 1 4821
spec 4812 4004 4822
spec 4805 20 4823
mp 909 4824 982
+ 728 1860
= 4826 4162
imp 3034 4827
imp 486 4828
+ 737 1868
= 4830 530
imp 3040 4831
imp 486 4832
all 4833
+ 746 1877
= 4835 217
imp 3047 4836
imp 535 4837
all 4838
all 4839
spec 3561 900 3562
spec 4840 54 4841
spec 4834 477 4842
spec 4829 96 4843
mp 486 4844 602
mp 3032 4845 3079
mp 4799 4825 4846
mp 4771 4797 4847
mp 4743 4769 4848
= 1985 2222
imp 286 4850
imp 2221 4851
= 657 11
imp 1968 4853
imp 2226 4854
all 4855
spec 2238 96 2239
spec 4856 1987 4857
spec 4852 1697 4858
mp 2219 4859 2308
mp 1959 4860 2485
subst 4740 4741 4007 4849 4861
spec 197 96 262
subst 4275 1633 4007 4862 4863
mp 4271 4739 4864
subst 4001 4008 3755 4270 4865
mp 3978 4000 4866
mp 2218 4867 2401
subst 3750 3756 3645 3977 4868
mp 3727 3749 4869
mp 1321 4870 2868
subst 3630 3646 3427 3726 4871
mp 3629 3643 4872
subst 3426 3428 463 3628 4873
spec 197 378 262
subst 3423 3424 463 4874 4875
mp 3398 3422 4876
= 1 2927
= 1 2245
imp 3401 4879
spec 203 1 2248
spec 4880 2927 4881
= 1 902
= 1 200
imp 3401 4884
spec 2257 1 2258
spec 4885 902 4886
= 1 901
= 1 2254
imp 3401 4889
spec 2267 1 2268
spec 4890 901 4891
= 1 900
= 1 2264
imp 3401 4894
spec 2277 1 2278
spec 4895 900 4896
= 1 899
= 1 2274
imp 3401 4899
spec 2287 1 2288
spec 4900 899 4901
= 1 1
= 1 2284
imp 3401 4904
spec 2297 1 2298
spec 4905 1 4906
refl 1
law 4908
mp 4903 4907 4909
mp 4898 4902 4910
mp 4893 4897 4911
mp 4888 4892 4912
mp 4883 4887 4913
mp 4878 4882 4914
mp 3397 4877 4915
subst 450 3135 463 3396 4916
subst 450 463 441 3133 4917
mp 447 448 4918
intro 4919
mp 393 445 4920
+ 383 0
= 4922 367
imp 4923 83
all 4924
imp 4925 83
+ 404 0
= 4927 397
imp 4928 83
all 4929
imp 4930 83
+ 397 8
= 410 4932
imp 4933 83
all 4934
imp 4935 83
imp 166 4936
imp 4931 4937
+ 884 0
= 4939 423
imp 4940 83
all 4941
imp 4942 83
+ 886 0
+ 423 8
= 4944 4945
imp 4946 83
all 4947
imp 4948 83
imp 92 4949
imp 4943 4950
all 4951
+ 270 230
+ 4953 282
+ 4954 206
+ 4955 207
+ 4956 0
= 4957 96
imp 4958 83
all 4959
imp 4960 83
+ 4956 20
+ 4962 0
= 4963 119
imp 4964 83
all 4965
imp 4966 83
imp 92 4967
imp 4961 4968
all 4969
all 4970
spec 128 440 262
spec 4971 377 4972
spec 4952 147 4973
spec 4938 20 4974
= 28 207
imp 4976 83
all 4977
imp 4978 83
+ 382 0
= 4980 366
imp 4981 83
all 4982
imp 4983 83
+ 403 0
= 4985 396
imp 4986 83
all 4987
imp 4988 83
+ 396 8
= 4927 4990
imp 4991 83
all 4992
imp 4993 83
imp 105 4994
imp 4989 4995
+ 883 0
= 4997 422
imp 4998 83
all 4999
imp 5000 83
+ 1161 0
+ 422 8
= 5002 5003
imp 5004 83
all 5005
imp 5006 83
imp 92 5007
imp 5001 5008
all 5009
+ 4955 0
= 5011 96
imp 5012 83
all 5013
imp 5014 83
+ 4955 20
+ 5016 0
= 5017 119
imp 5018 83
all 5019
imp 5020 83
imp 92 5021
imp 5015 5022
all 5023
all 5024
spec 128 439 262
spec 5025 376 5026
spec 5010 8 5027
spec 4996 111 5028
= 97 228
imp 5030 83
all 5031
imp 5032 83
+ 381 0
= 5034 365
imp 5035 83
all 5036
imp 5037 83
+ 402 0
= 5039 395
imp 5040 83
all 5041
imp 5042 83
+ 395 8
= 4985 5044
imp 5045 83
all 5046
imp 5047 83
imp 348 5048
imp 5043 5049
+ 882 0
= 5051 421
imp 5052 83
all 5053
imp 5054 83
+ 1335 0
+ 421 8
= 5056 5057
imp 5058 83
all 5059
imp 5060 83
imp 92 5061
imp 5055 5062
all 5063
+ 4954 0
= 5065 96
imp 5066 83
all 5067
imp 5068 83
+ 4954 20
+ 5070 0
= 5071 119
imp 5072 83
all 5073
imp 5074 83
imp 92 5075
imp 5069 5076
all 5077
all 5078
spec 128 438 262
spec 5079 375 5080
spec 5064 20 5081
spec 5050 242 5082
= 246 364
imp 5084 83
all 5085
imp 5086 83
+ 380 0
= 5088 206
imp 5089 83
all 5090
imp 5091 83
+ 401 0
= 5093 230
imp 5094 83
all 5095
imp 5096 83
+ 263 0
= 5098 8
imp 5099 83
all 5100
imp 5101 83
+ 230 8
= 5039 5103
imp 5104 83
all 5105
imp 5106 83
imp 5102 5107
imp 5097 5108
+ 881 0
= 5110 268
imp 5111 83
all 5112
imp 5113 83
+ 1679 0
+ 268 8
= 5115 5116
imp 5117 83
all 5118
imp 5119 83
imp 92 5120
imp 5114 5121
all 5122
+ 4953 0
= 5124 96
imp 5125 83
all 5126
imp 5127 83
+ 4953 20
+ 5129 0
= 5130 119
imp 5131 83
all 5132
imp 5133 83
imp 92 5134
imp 5128 5135
all 5136
all 5137
spec 128 318 262
spec 5138 207 5139
spec 5123 258 5140
spec 5109 10 5141
= 5093 8
imp 5143 83
all 5144
imp 5145 83
imp 1689 5146
spec 94 318 262
spec 5147 207 5148
mp 332 5149 262
mp 5092 5142 5150
= 258 10
imp 1667 5102
spec 94 258 262
spec 5153 10 5154
= 0 364
refl 10
law 5157
subst 5156 10 258 262 5158
mp 5152 5155 5159
mp 5087 5151 5160
mp 5038 5083 5161
imp 274 348
spec 94 20 262
spec 5163 242 5164
mp 243 5165 262
mp 5033 5162 5166
mp 4984 5029 5167
imp 187 105
spec 94 8 262
spec 5169 111 5170
mp 323 5171 262
mp 4979 5168 5172
mp 4926 4975 5173
mp 360 5174 262
mp 389 4921 5175
mp 374 379 5176
intro 5177
mp 361 363 5178
mp 105 356 5179
+ 242 0
= 5181 8
imp 5182 83
all 5183
imp 5184 83
imp 5185 83
= 229 8
imp 5187 83
all 5188
imp 5189 83
imp 5190 83
imp 5191 352
spec 184 20 262
spec 5192 0 5193
+ 383 8
s 5195
+ 5196 0
= 5197 5195
imp 5198 83
all 5199
imp 5200 83
+ 440 0
spec 143 5202 262
+ 367 242
+ 5204 0
= 5205 5195
imp 5206 83
all 5207
imp 5208 83
= 5197 5204
imp 5210 83
all 5211
imp 5212 83
+ 404 20
s 5214
+ 5215 0
+ 397 228
= 5216 5217
imp 5218 83
all 5219
imp 5220 83
+ 5217 0
= 5222 8
imp 5223 83
all 5224
imp 5225 83
= 5216 8
imp 5227 83
all 5228
imp 5229 83
imp 5226 5230
imp 5221 5231
+ 884 96
s 5233
+ 5234 0
= 5235 20
imp 5236 83
all 5237
imp 5238 83
= 5235 8
imp 5240 83
all 5241
imp 5242 83
imp 92 5243
imp 5239 5244
all 5245
+ 377 130
s 5202
spec 109 5248 262
spec 5246 5247 5249
spec 5232 5202 5250
+ 5248 1
= 5252 5247
spec 5211 1 262
+ 5196 1
= 5255 0
= 0 5204
= 5204 0
+ 452 478
+ 472 5259
+ 51 5260
+ 3645 5261
+ 3644 5260
= 5263 462
+ 453 496
+ 199 5265
+ 3649 5266
= 5267 504
+ 51 5266
+ 3652 5269
= 5270 509
imp 5268 5271
imp 607 5272
+ 454 522
+ 473 5274
+ 3657 5275
= 5276 8
+ 51 5275
+ 3660 5278
= 5279 530
imp 5277 5280
imp 607 5281
all 5282
+ 455 545
+ 474 5284
+ 3666 5285
= 5286 8
+ 51 5285
+ 3669 5288
= 5289 217
imp 5287 5290
imp 626 5291
all 5292
all 5293
spec 3686 5260 3687
spec 5294 54 5295
spec 5283 462 5296
spec 5273 0 5297
mp 607 5298 675
+ 1172 5259
= 5300 461
+ 1181 5265
= 5302 503
+ 51 5265
+ 3693 5304
= 5305 613
imp 5303 5306
imp 607 5307
+ 1193 5274
= 5309 8
+ 51 5274
+ 3698 5311
= 5312 530
imp 5310 5313
imp 607 5314
all 5315
+ 1206 5284
= 5317 8
+ 51 5284
+ 3704 5319
= 5320 217
imp 5318 5321
imp 626 5322
all 5323
all 5324
spec 3718 5259 3719
spec 5325 54 5326
spec 5316 461 5327
spec 5308 8 5328
mp 607 5329 675
+ 55 496
+ 1283 5331
= 5332 684
imp 680 5333
imp 486 5334
+ 55 522
+ 1289 5336
= 5337 530
imp 689 5338
imp 486 5339
all 5340
+ 55 545
+ 1296 5342
= 5343 217
imp 698 5344
imp 535 5345
all 5346
all 5347
spec 1311 478 1312
spec 5348 54 5349
spec 5341 460 5350
spec 5335 20 5351
mp 486 5352 602
mp 678 5353 862
mp 5301 5330 5354
mp 5264 5299 5355
= 130 5261
= 242 0
= 5204 3730
imp 5358 5359
imp 3729 5360
= 5217 11
imp 4275 5362
imp 3734 5363
all 5364
spec 3745 130 3746
spec 5365 3645 5366
spec 5361 5261 5367
mp 3727 5368 4869
= 1633 0
+ 1987 1177
+ 480 1176
= 5372 5260
+ 498 1184
= 5374 5266
+ 2002 1188
= 5376 5269
imp 5375 5377
imp 909 5378
+ 524 1196
= 5380 8
+ 2014 1200
= 5382 935
imp 5381 5383
imp 909 5384
all 5385
+ 547 1209
= 5387 8
+ 2027 1213
= 5389 217
imp 5388 5390
imp 940 5391
all 5392
all 5393
spec 2048 1176 2049
spec 5394 1 5395
spec 5386 5260 5396
spec 5379 0 5397
mp 909 5398 982
+ 479 1175
= 5400 5259
+ 497 1183
= 5402 5265
+ 611 1243
= 5404 5304
imp 5403 5405
imp 909 5406
+ 523 1195
= 5408 8
+ 620 1251
= 5410 935
imp 5409 5411
imp 909 5412
all 5413
+ 546 1208
= 5415 8
+ 630 1260
= 5417 217
imp 5416 5418
imp 940 5419
all 5420
all 5421
spec 2090 1175 2091
spec 5422 1 5423
spec 5414 5259 5424
spec 5407 8 5425
mp 909 5426 982
+ 682 1284
= 5428 5331
imp 3006 5429
imp 486 5430
+ 691 1290
= 5432 530
imp 3012 5433
imp 486 5434
all 5435
+ 700 1297
= 5437 217
imp 3019 5438
imp 535 5439
all 5440
all 5441
spec 3525 901 3526
spec 5442 54 5443
spec 5436 478 5444
spec 5431 20 5445
mp 486 5446 602
mp 3004 5447 3080
mp 5401 5427 5448
mp 5373 5399 5449
= 1633 2222
imp 274 5451
imp 2221 5452
= 1985 11
imp 286 5454
imp 2226 5455
all 5456
spec 2238 20 2239
spec 5457 1987 5458
spec 5453 1177 5459
mp 2219 5460 2308
mp 1321 5461 2868
subst 5370 5371 5261 5450 5462
spec 197 20 262
subst 5358 2233 5261 5463 5464
mp 5357 5369 5465
subst 5258 5262 463 5356 5466
refl 5247
law 5468
subst 5257 5247 463 5467 5469
= 5248 463
= 5196 3399
= 5255 3402
imp 3401 5473
imp 5472 5474
= 5215 8
+ 5215 1
= 5477 11
imp 3401 5478
imp 5476 5479
all 5480
= 5234 8
+ 5234 20
= 5483 11
imp 187 5484
imp 5482 5485
all 5486
all 5487
spec 194 5248 262
spec 5488 1 5489
spec 5481 463 5490
spec 5475 3134 5491
= 5196 0
+ 54 5202
+ 54 5195
= 5495 0
= 5202 3427
= 5195 0
= 5495 2222
imp 5498 5499
imp 2221 5500
= 5214 0
+ 54 5214
= 5503 11
imp 5502 5504
imp 2226 5505
all 5506
spec 2238 5202 2239
spec 5507 1987 5508
spec 5501 3427 5509
mp 2219 5510 2308
+ 471 2928
+ 470 2927
= 5513 470
+ 492 2932
= 5515 492
+ 506 2935
= 5517 3433
imp 5516 5518
imp 486 5519
+ 518 2940
= 5521 8
+ 527 2943
= 5523 530
imp 5522 5524
imp 486 5525
all 5526
+ 541 2949
= 5528 8
+ 550 2952
= 5530 217
imp 5529 5531
imp 535 5532
all 5533
all 5534
spec 574 2927 597
spec 5535 54 5536
spec 5527 470 5537
spec 5520 0 5538
mp 486 5539 602
+ 610 2976
= 5541 610
imp 987 5542
imp 607 5543
+ 619 2983
= 5545 530
imp 995 5546
imp 607 5547
all 5548
+ 629 2991
= 5550 217
imp 1004 5551
imp 626 5552
all 5553
all 5554
spec 647 902 670
spec 5555 54 5556
spec 5549 469 5557
spec 5544 8 5558
mp 607 5559 675
mp 985 5560 1144
mp 5514 5540 5561
= 5195 871
imp 88 5563
imp 869 5564
= 5214 11
imp 187 5566
imp 875 5567
all 5568
spec 891 0 892
spec 5569 471 5570
spec 5565 2928 5571
mp 867 5572 2923
mp 3084 5573 3124
subst 5498 5512 3427 5562 5574
mp 5497 5511 5575
subst 5496 3428 463 3628 5576
spec 197 5202 262
subst 5493 5494 463 5577 5578
mp 5471 5492 5579
mp 3397 5580 4915
subst 5256 3135 463 3396 5581
subst 5256 463 5247 5470 5582
mp 5253 5254 5583
intro 5584
mp 5213 5251 5585
+ 367 0
= 5587 383
imp 5588 83
all 5589
imp 5590 83
+ 397 0
= 5592 404
imp 5593 83
all 5594
imp 5595 83
+ 404 8
= 5222 5597
imp 5598 83
all 5599
imp 5600 83
imp 5190 5601
imp 5596 5602
+ 423 0
= 5604 884
imp 5605 83
all 5606
imp 5607 83
+ 3740 0
+ 884 8
= 5609 5610
imp 5611 83
all 5612
imp 5613 83
imp 92 5614
imp 5608 5615
all 5616
+ 280 380
+ 5618 263
+ 5619 268
+ 5620 0
= 5621 96
imp 5622 83
all 5623
imp 5624 83
+ 5620 20
+ 5626 0
= 5627 119
imp 5628 83
all 5629
imp 5630 83
imp 92 5631
imp 5625 5632
all 5633
all 5634
spec 128 377 262
spec 5635 440 5636
spec 5617 130 5637
spec 5603 0 5638
= 253 20
imp 5640 83
all 5641
imp 5642 83
+ 366 0
= 5644 382
imp 5645 83
all 5646
imp 5647 83
+ 396 0
= 5649 403
imp 5650 83
all 5651
imp 5652 83
+ 206 0
= 5654 8
imp 5655 83
all 5656
imp 5657 83
+ 403 8
= 5592 5659
imp 5660 83
all 5661
imp 5662 83
imp 5658 5663
imp 5653 5664
+ 422 0
= 5666 883
imp 5667 83
all 5668
imp 5669 83
+ 3991 0
+ 883 8
= 5671 5672
imp 5673 83
all 5674
imp 5675 83
imp 92 5676
imp 5670 5677
all 5678
+ 5619 0
= 5680 96
imp 5681 83
all 5682
imp 5683 83
+ 5619 20
+ 5685 0
= 5686 119
imp 5687 83
all 5688
imp 5689 83
imp 92 5690
imp 5684 5691
all 5692
all 5693
spec 128 376 262
spec 5694 439 5695
spec 5679 111 5696
spec 5665 8 5697
= 229 96
imp 5699 83
all 5700
imp 5701 83
+ 365 0
= 5703 381
imp 5704 83
all 5705
imp 5706 83
+ 395 0
= 5708 402
imp 5709 83
all 5710
imp 5711 83
+ 258 0
= 5713 8
imp 5714 83
all 5715
imp 5716 83
+ 402 8
= 5649 5718
imp 5719 83
all 5720
imp 5721 83
imp 5717 5722
imp 5712 5723
+ 421 0
= 5725 882
imp 5726 83
all 5727
imp 5728 83
+ 4286 0
+ 882 8
= 5730 5731
imp 5732 83
all 5733
imp 5734 83
imp 92 5735
imp 5729 5736
all 5737
+ 5618 0
= 5739 96
imp 5740 83
all 5741
imp 5742 83
+ 5618 20
+ 5744 0
= 5745 119
imp 5746 83
all 5747
imp 5748 83
imp 92 5749
imp 5743 5750
all 5751
all 5752
spec 128 375 262
spec 5753 438 5754
spec 5738 242 5755
spec 5724 20 5756
+ 364 0
= 5758 245
imp 5759 83
all 5760
imp 5761 83
= 5654 380
imp 5763 83
all 5764
imp 5765 83
= 237 401
imp 5767 83
all 5768
imp 5769 83
+ 394 0
= 5771 8
imp 5772 83
all 5773
imp 5774 83
+ 401 8
= 5708 5776
imp 5777 83
all 5778
imp 5779 83
imp 5775 5780
imp 5770 5781
+ 268 0
= 5783 881
imp 5784 83
all 5785
imp 5786 83
+ 4557 0
+ 881 8
= 5788 5789
imp 5790 83
all 5791
imp 5792 83
imp 92 5793
imp 5787 5794
all 5795
+ 280 0
= 5797 96
imp 5798 83
all 5799
imp 5800 83
+ 280 20
+ 5802 0
= 5803 119
imp 5804 83
all 5805
imp 5806 83
imp 92 5807
imp 5801 5808
all 5809
all 5810
spec 128 207 262
spec 5811 318 5812
spec 5796 10 5813
spec 5782 258 5814
= 207 318
= 237 8
imp 5817 83
all 5818
imp 5819 83
imp 2227 5820
spec 94 207 262
spec 5821 318 5822
= 0 380
refl 318
law 5825
subst 5824 318 207 262 5826
mp 5816 5823 5827
mp 5766 5815 5828
imp 4545 5775
spec 94 10 262
spec 5830 258 5831
mp 333 5832 262
mp 5762 5829 5833
mp 5707 5757 5834
= 242 20
imp 4275 5717
spec 94 242 262
spec 5837 20 5838
= 0 96
refl 20
law 5841
subst 5840 20 242 262 5842
mp 5836 5839 5843
mp 5702 5835 5844
mp 5648 5698 5845
= 111 8
imp 1968 5658
spec 94 111 262
spec 5848 8 5849
= 0 20
refl 8
law 5852
subst 5851 8 111 262 5853
mp 5847 5850 5854
mp 5643 5846 5855
mp 5591 5639 5856
mp 5185 5857 262
mp 5209 5586 5858
mp 5201 5203 5859
intro 5860
mp 5186 5194 5861
mp 344 5180 5862
intro 5863
intro 5864
intro 5865
intro 5866
gen 5867
gen 5868
gen 5869
gen 5870
gen 5871
gen 5872
spec 340 230 5873
spec 331 207 5874
spec 317 96 5875
spec 304 20 5876
spec 291 8 5877
spec 278 0 5878
mp 266 5879 262
mp 264 5880 262
mp 243 5881 262
mp 251 5882 262
intro 5883
= 267 263
= 279 270
= 246 268
= 5783 8
imp 5888 83
all 5889
imp 5890 83
= 5098 206
imp 5892 83
all 5893
imp 5894 83
imp 5891 5895
imp 5887 5896
imp 5886 5897
+ 270 8
= 5899 282
= 5098 280
= 5797 8
imp 5902 83
all 5903
imp 5904 83
+ 270 0
= 5906 20
imp 5907 83
all 5908
imp 5909 83
imp 5905 5910
imp 5901 5911
imp 5900 5912
all 5913
+ 282 8
= 5915 295
= 131 293
+ 293 0
= 5918 8
imp 5919 83
all 5920
imp 5921 83
= 5181 20
imp 5923 83
all 5924
imp 5925 83
imp 5922 5926
imp 5917 5927
imp 5916 5928
all 5929
all 5930
+ 242 8
= 5932 308
= 131 306
imp 348 5926
imp 5934 5935
imp 5933 5936
all 5937
all 5938
all 5939
= 5932 228
= 131 111
imp 5942 5935
imp 5941 5943
all 5944
all 5945
all 5946
all 5947
= 28 96
imp 5949 83
all 5950
imp 5951 83
imp 5952 83
imp 105 83
imp 5954 360
spec 180 8 262
spec 5955 20 5956
+ 4657 207
+ 5958 8
+ 5959 96
s 5960
+ 5961 0
= 5962 5960
imp 5963 83
all 5964
imp 5965 83
+ 5932 111
+ 5967 0
+ 5968 20
spec 143 5969 262
+ 258 5932
+ 5971 111
+ 5972 20
+ 5973 0
= 5974 5960
imp 5975 83
all 5976
imp 5977 83
= 5962 5973
imp 5979 83
all 5980
imp 5981 83
+ 265 206
+ 5983 20
+ 5984 111
s 5985
+ 5986 0
+ 245 4657
+ 5988 207
+ 5989 96
= 5987 5990
imp 5991 83
all 5992
imp 5993 83
+ 5990 0
= 5995 8
imp 5996 83
all 5997
imp 5998 83
= 5987 8
imp 6000 83
all 6001
imp 6002 83
imp 5999 6003
imp 5994 6004
+ 267 230
+ 6006 96
+ 6007 207
s 6008
+ 6009 0
= 6010 20
imp 6011 83
all 6012
imp 6013 83
= 6010 8
imp 6015 83
all 6016
imp 6017 83
imp 92 6018
imp 6014 6019
all 6020
+ 228 131
+ 6022 96
+ 6023 8
s 5969
spec 109 6025 262
spec 6021 6024 6026
spec 6005 5969 6027
+ 6025 1
= 6029 6024
spec 5980 1 262
+ 5961 1
= 6032 0
+ 454 456
+ 453 6034
+ 452 6035
+ 451 6036
+ 55 6037
= 0 5973
= 5973 0
+ 472 6036
+ 55 6041
+ 474 1
+ 473 6043
+ 199 6044
+ 451 6045
+ 51 6046
+ 6042 6047
+ 6041 6046
= 6049 6037
+ 55 1172
+ 51 1175
+ 6051 6052
+ 55 469
= 6053 6054
imp 1239 6055
imp 607 6056
= 1240 8
= 3694 530
imp 6058 6059
imp 607 6060
all 6061
= 3699 217
imp 1249 6063
imp 626 6064
all 6065
all 6066
+ 1206 96
= 6068 8
+ 3704 640
= 6070 217
imp 6069 6071
imp 626 6072
all 6073
all 6074
all 6075
spec 656 6041 669
spec 6076 6046 6077
spec 6067 54 6078
spec 6062 6037 6079
spec 6057 0 6080
mp 607 6081 675
+ 6036 6045
= 6083 6036
+ 51 468
+ 55 901
+ 6085 6086
+ 55 468
= 6087 6088
imp 1028 6089
imp 486 6090
= 1029 8
= 1285 530
imp 6092 6093
imp 486 6094
all 6095
= 1291 217
imp 1037 6097
imp 535 6098
all 6099
all 6100
+ 539 96
= 6102 8
+ 1296 567
= 6104 217
imp 6103 6105
imp 535 6106
all 6107
all 6108
all 6109
spec 583 6036 596
spec 6110 6045 6111
spec 6101 54 6112
spec 6096 6036 6113
spec 6091 8 6114
mp 486 6115 602
+ 6035 6044
= 6117 6035
+ 55 467
+ 51 900
+ 6119 6120
= 6121 6119
imp 1059 6122
imp 607 6123
= 1060 8
= 1063 530
imp 6125 6126
imp 607 6127
all 6128
= 1070 217
imp 1068 6130
imp 626 6131
all 6132
all 6133
+ 538 96
= 6135 8
+ 745 640
= 6137 217
imp 6136 6138
imp 626 6139
all 6140
all 6141
all 6142
spec 656 6035 669
spec 6143 6044 6144
spec 6134 54 6145
spec 6129 6035 6146
spec 6124 20 6147
mp 607 6148 675
+ 6034 6043
= 6150 6034
+ 55 466
+ 51 899
+ 6152 6153
= 6154 6152
imp 1090 6155
imp 607 6156
= 1091 8
= 1094 530
imp 6158 6159
imp 607 6160
all 6161
= 1101 217
imp 1099 6163
imp 626 6164
all 6165
all 6166
+ 537 96
= 6168 8
+ 791 640
= 6170 217
imp 6169 6171
imp 626 6172
all 6173
all 6174
all 6175
spec 656 6034 669
spec 6176 6043 6177
spec 6167 54 6178
spec 6162 6034 6179
spec 6157 96 6180
mp 607 6181 675
spec 1125 111 1138
mp 607 6183 675
mp 1120 6184 853
mp 6151 6182 6185
mp 6118 6149 6186
mp 6084 6116 6187
mp 6050 6082 6188
= 8 6047
= 6023 6042
= 5972 3644
+ 3644 0
= 5973 6193
imp 187 6194
imp 6192 6195
= 5989 8
= 5990 11
imp 274 6198
imp 6197 6199
all 6200
+ 263 265
+ 6202 206
= 6203 8
+ 6203 20
= 6205 11
imp 187 6206
imp 6204 6207
all 6208
all 6209
spec 194 6023 262
spec 6210 8 6211
spec 6201 6042 6212
spec 6196 6047 6213
= 5972 0
+ 473 6034
+ 452 6216
+ 472 6217
+ 55 6218
+ 453 6043
+ 199 6220
+ 472 6221
+ 51 6222
+ 6219 6223
+ 6218 6222
= 6225 6041
+ 55 3753
+ 51 1990
+ 6227 6228
= 6229 6051
imp 3816 6230
imp 607 6231
= 3817 8
= 3820 530
imp 6233 6234
imp 607 6235
all 6236
= 3827 217
imp 3825 6238
imp 626 6239
all 6240
all 6241
+ 3784 96
= 6243 8
+ 3834 640
= 6245 217
imp 6244 6246
imp 626 6247
all 6248
all 6249
all 6250
spec 656 6218 669
spec 6251 6222 6252
spec 6242 54 6253
spec 6237 6041 6254
spec 6232 0 6255
mp 607 6256 675
+ 6217 6221
= 6258 6036
+ 51 3752
+ 51 1989
+ 6260 6261
= 6262 6085
imp 3858 6263
imp 909 6264
= 3859 8
= 3862 935
imp 6266 6267
imp 909 6268
all 6269
= 3869 217
imp 3867 6271
imp 940 6272
all 6273
all 6274
+ 3783 96
= 6276 8
+ 3876 640
= 6278 217
imp 6277 6279
imp 940 6280
all 6281
all 6282
all 6283
spec 975 6217 976
spec 6284 6221 6285
spec 6275 1 6286
spec 6270 6036 6287
spec 6265 8 6288
mp 909 6289 982
+ 6216 6220
= 6291 6035
+ 55 3751
+ 51 1988
+ 6293 6294
= 6295 6119
imp 3900 6296
imp 607 6297
= 3901 8
= 3904 530
imp 6299 6300
imp 607 6301
all 6302
= 3911 217
imp 3909 6304
imp 626 6305
all 6306
all 6307
+ 3782 96
= 6309 8
+ 3918 640
= 6311 217
imp 6310 6312
imp 626 6313
all 6314
all 6315
all 6316
spec 656 6216 669
spec 6317 6220 6318
spec 6308 54 6319
spec 6303 6035 6320
spec 6298 20 6321
mp 607 6322 675
+ 51 466
+ 55 899
+ 6324 6325
= 6326 6152
imp 1090 6327
imp 486 6328
= 3942 530
imp 6158 6330
imp 486 6331
all 6332
= 3947 217
imp 1099 6334
imp 535 6335
all 6336
all 6337
+ 3952 567
= 6339 217
imp 6169 6340
imp 535 6341
all 6342
all 6343
all 6344
spec 583 6034 596
spec 6345 6043 6346
spec 6338 54 6347
spec 6333 6034 6348
spec 6329 96 6349
mp 486 6350 602
mp 6151 6351 6185
mp 6292 6323 6352
mp 6259 6290 6353
mp 6226 6257 6354
= 96 6223
= 6022 6219
= 5971 3754
+ 3754 0
= 5972 6359
imp 286 6360
imp 6358 6361
= 5988 8
= 5989 11
imp 1968 6364
imp 6363 6365
all 6366
= 6202 8
+ 6202 20
= 6369 11
imp 187 6370
imp 6368 6371
all 6372
all 6373
spec 194 6022 262
spec 6374 96 6375
spec 6367 6219 6376
spec 6362 6223 6377
= 5971 0
+ 454 54
+ 473 6380
+ 199 6381
+ 472 6382
+ 51 6383
+ 474 54
+ 473 6385
+ 452 6386
+ 472 6387
+ 55 6388
+ 6384 6389
+ 6383 6388
= 6391 6218
+ 51 1354
+ 55 4005
+ 6393 6394
= 6395 6227
imp 4072 6396
imp 486 6397
= 4073 8
+ 55 4013
+ 1441 6400
= 6401 530
imp 6399 6402
imp 486 6403
all 6404
+ 55 4025
+ 1449 6406
= 6407 217
imp 4082 6408
imp 535 6409
all 6410
all 6411
+ 1402 96
= 6413 8
+ 1458 567
= 6415 217
imp 6414 6416
imp 535 6417
all 6418
all 6419
all 6420
spec 583 6383 596
spec 6421 6388 6422
spec 6412 54 6423
spec 6405 6218 6424
spec 6398 0 6425
mp 486 6426 602
+ 6382 6387
= 6428 6217
+ 51 1353
+ 51 4004
+ 6430 6431
= 6432 6260
imp 4117 6433
imp 909 6434
= 4118 8
= 4121 935
imp 6436 6437
imp 909 6438
all 6439
= 4128 217
imp 4126 6441
imp 940 6442
all 6443
all 6444
+ 1401 96
= 6446 8
+ 1503 640
= 6448 217
imp 6447 6449
imp 940 6450
all 6451
all 6452
all 6453
spec 975 6382 976
spec 6454 6387 6455
spec 6445 1 6456
spec 6440 6217 6457
spec 6435 8 6458
mp 909 6459 982
+ 6381 6386
= 6461 6216
+ 51 1352
+ 55 477
+ 6463 6464
= 6465 6293
imp 4159 6466
imp 486 6467
= 4160 8
= 4163 530
imp 6469 6470
imp 486 6471
all 6472
= 4170 217
imp 4168 6474
imp 535 6475
all 6476
all 6477
+ 1400 96
= 6479 8
+ 1548 567
= 6481 217
imp 6480 6482
imp 535 6483
all 6484
all 6485
all 6486
spec 583 6381 596
spec 6487 6386 6488
spec 6478 54 6489
spec 6473 6216 6490
spec 6468 20 6491
mp 486 6492 602
+ 6380 6385
= 6494 6034
+ 51 1351
+ 51 476
+ 6496 6497
= 6498 6324
imp 4201 6499
imp 909 6500
= 4202 8
= 4204 935
imp 6502 6503
imp 909 6504
all 6505
= 4210 217
imp 4209 6507
imp 940 6508
all 6509
all 6510
+ 1399 96
= 6512 8
+ 1593 640
= 6514 217
imp 6513 6515
imp 940 6516
all 6517
all 6518
all 6519
spec 975 6380 976
spec 6520 6385 6521
spec 6511 1 6522
spec 6506 6034 6523
spec 6501 96 6524
mp 909 6525 982
spec 4242 111 4262
mp 607 6527 675
mp 1617 6528 1656
mp 6495 6526 6529
mp 6462 6493 6530
mp 6429 6460 6531
mp 6392 6427 6532
= 131 6389
= 228 6384
= 258 1355
= 5932 0
+ 1355 0
= 5971 6538
imp 6537 6539
imp 6536 6540
= 4657 0
= 5988 11
imp 6542 6543
imp 1967 6544
all 6545
spec 1979 131 1980
spec 6546 6384 6547
spec 6541 6389 6548
+ 199 6386
+ 472 6550
+ 51 6551
+ 454 1
+ 473 6553
+ 199 6554
+ 472 6555
+ 51 6556
+ 6552 6557
+ 6551 6556
= 6559 6383
+ 51 479
+ 51 2493
+ 6561 6562
= 6563 6393
imp 2544 6564
imp 909 6565
= 2545 8
= 2548 935
imp 6567 6568
imp 909 6569
all 6570
= 2555 217
imp 2553 6572
imp 940 6573
all 6574
all 6575
+ 546 96
= 6577 8
+ 630 640
= 6579 217
imp 6578 6580
imp 940 6581
all 6582
all 6583
all 6584
spec 975 6551 976
spec 6585 6556 6586
spec 6576 1 6587
spec 6571 6383 6588
spec 6566 0 6589
mp 909 6590 982
+ 6550 6555
= 6592 6382
+ 51 478
+ 51 2492
+ 6594 6595
= 6596 6430
imp 2575 6597
imp 909 6598
= 2576 8
= 2579 935
imp 6600 6601
imp 909 6602
all 6603
= 2586 217
imp 2584 6605
imp 940 6606
all 6607
all 6608
+ 545 96
= 6610 8
+ 700 640
= 6612 217
imp 6611 6613
imp 940 6614
all 6615
all 6616
all 6617
spec 975 6550 976
spec 6618 6555 6619
spec 6609 1 6620
spec 6604 6382 6621
spec 6599 8 6622
mp 909 6623 982
+ 6386 6554
= 6625 6381
+ 51 477
+ 51 2491
+ 6627 6628
= 6629 6463
imp 2606 6630
imp 909 6631
= 2607 8
= 2610 935
imp 6633 6634
imp 909 6635
all 6636
= 2617 217
imp 2615 6638
imp 940 6639
all 6640
all 6641
+ 544 96
= 6643 8
+ 746 640
= 6645 217
imp 6644 6646
imp 940 6647
all 6648
all 6649
all 6650
spec 975 6386 976
spec 6651 6554 6652
spec 6642 1 6653
spec 6637 6381 6654
spec 6632 20 6655
mp 909 6656 982
+ 6385 6553
= 6658 6380
+ 51 2490
+ 6497 6660
= 6661 6496
imp 2637 6662
imp 909 6663
= 2638 8
= 2641 935
imp 6665 6666
imp 909 6667
all 6668
= 2648 217
imp 2646 6670
imp 940 6671
all 6672
all 6673
+ 543 96
= 6675 8
+ 792 640
= 6677 217
imp 6676 6678
imp 940 6679
all 6680
all 6681
all 6682
spec 975 6385 976
spec 6683 6553 6684
spec 6674 1 6685
spec 6669 6380 6686
spec 6664 96 6687
mp 909 6688 982
spec 2679 111 2691
mp 486 6690 602
mp 607 6691 675
mp 6659 6689 6692
mp 6626 6657 6693
mp 6593 6624 6694
mp 6560 6591 6695
= 111 6557
= 54 6552
+ 480 0
= 657 6699
imp 1968 6700
imp 2243 6701
spec 2232 6552 2240
spec 6702 6557 6703
= 54 6551
spec 2247 6551 2249
= 54 6550
spec 2253 6550 2259
= 54 6386
spec 2263 6386 2269
= 54 6385
spec 2273 6385 2279
spec 2283 54 2289
mp 2291 6713 2302
mp 6711 6712 6714
mp 6709 6710 6715
mp 6707 6708 6716
mp 6705 6706 6717
mp 6698 6704 6718
= 0 2494
= 2494 0
+ 1 6556
= 2722 5
= 2493 0
+ 1 6555
= 2726 5
= 2492 0
+ 1 6554
= 2730 5
= 2491 0
+ 1 6553
= 2734 5
= 2490 0
= 2490 2
refl 6553
law 6735
subst 6734 454 111 2351 6736
subst 6733 2331 111 2333 6737
refl 6731
law 6739
subst 6732 6553 111 6738 6740
+ 0 2490
= 2491 6742
refl 6554
law 6744
subst 6743 473 1 2362 6745
subst 6730 6731 2313 6741 6746
subst 6730 2313 111 2314 6747
refl 6728
law 6749
subst 6729 6554 111 6748 6750
+ 0 2491
= 2492 6752
refl 6555
law 6754
subst 6753 199 1 2373 6755
subst 6727 6728 2313 6751 6756
subst 6727 2313 111 2314 6757
refl 6725
law 6759
subst 6726 6555 111 6758 6760
+ 0 2492
= 2493 6762
refl 6556
law 6764
subst 6763 472 1 2384 6765
subst 6724 6725 2313 6761 6766
subst 6724 2313 111 2314 6767
refl 6722
law 6769
subst 6723 6556 111 6768 6770
+ 0 2493
= 2494 6772
refl 6557
law 6774
subst 6773 51 1 2395 6775
subst 6721 6722 2313 6771 6776
subst 6721 2313 111 2314 6777
subst 6720 6557 111 6778 6775
mp 6697 6719 6779
subst 1986 6558 6384 6696 6780
subst 1984 1985 6384 6781 2404
mp 6535 6549 6782
+ 51 6388
+ 472 6045
+ 55 6785
+ 6784 6786
+ 6388 6785
= 6788 6388
+ 4005 902
= 6790 4005
+ 51 4005
+ 55 902
+ 6792 6793
= 6794 6394
imp 6791 6795
imp 486 6796
+ 4013 914
= 6798 8
+ 4076 989
= 6800 530
imp 6799 6801
imp 486 6802
all 6803
+ 4025 928
= 6805 8
+ 4084 997
= 6807 217
imp 6806 6808
imp 535 6809
all 6810
all 6811
+ 4038 96
= 6813 8
+ 4093 567
= 6815 217
imp 6814 6816
imp 535 6817
all 6818
all 6819
all 6820
spec 583 6388 596
spec 6821 6785 6822
spec 6812 54 6823
spec 6804 6388 6824
spec 6797 0 6825
mp 486 6826 602
+ 6387 6045
= 6828 6387
+ 4004 901
= 6830 4004
+ 51 901
+ 6431 6832
= 6833 6431
imp 6831 6834
imp 909 6835
+ 4012 913
= 6837 8
+ 4120 1031
= 6839 935
imp 6838 6840
imp 909 6841
all 6842
+ 4024 927
= 6844 8
+ 4127 1038
= 6846 217
imp 6845 6847
imp 940 6848
all 6849
all 6850
+ 4037 96
= 6852 8
+ 4135 640
= 6854 217
imp 6853 6855
imp 940 6856
all 6857
all 6858
all 6859
spec 975 6387 976
spec 6860 6045 6861
spec 6851 1 6862
spec 6843 6387 6863
spec 6836 8 6864
mp 909 6865 982
+ 6386 6044
= 6867 6386
+ 6464 6120
= 6869 6464
imp 3032 6870
imp 607 6871
= 3033 8
+ 4162 1062
= 6874 530
imp 6873 6875
imp 607 6876
all 6877
+ 4169 1069
= 6879 217
imp 3040 6880
imp 626 6881
all 6882
all 6883
+ 4177 640
= 6885 217
imp 6644 6886
imp 626 6887
all 6888
all 6889
all 6890
spec 656 6386 669
spec 6891 6044 6892
spec 6884 54 6893
spec 6878 6386 6894
spec 6872 20 6895
mp 607 6896 675
+ 6385 6043
= 6898 6385
+ 6497 6153
= 6900 6497
imp 1899 6901
imp 909 6902
= 1900 8
= 3059 935
imp 6904 6905
imp 909 6906
all 6907
= 3063 217
imp 1907 6909
imp 940 6910
all 6911
all 6912
spec 6683 6043 6684
spec 6913 1 6914
spec 6908 6385 6915
spec 6903 96 6916
mp 909 6917 982
spec 1929 111 1950
mp 909 6919 982
mp 607 6920 675
mp 6899 6918 6921
mp 6868 6897 6922
mp 6829 6866 6923
mp 6789 6827 6924
= 0 6786
= 130 6784
= 242 4006
+ 4006 0
= 5932 6929
imp 88 6930
imp 6928 6931
= 258 8
+ 258 20
= 6934 11
imp 187 6935
imp 6933 6936
all 6937
all 6938
spec 194 130 262
spec 6939 0 6940
spec 4661 6784 6941
spec 6932 6786 6942
+ 452 6044
+ 472 6944
+ 51 6945
+ 6552 6946
+ 6551 6945
= 6948 6388
+ 51 1695
+ 6561 6950
= 6951 6792
imp 4771 6952
imp 909 6953
= 4772 8
= 4774 935
imp 6955 6956
imp 909 6957
all 6958
= 4780 217
imp 4779 6960
imp 940 6961
all 6962
all 6963
spec 6585 6945 6586
spec 6964 1 6965
spec 6959 6388 6966
spec 6954 0 6967
mp 909 6968 982
+ 6550 6944
= 6970 6387
+ 51 1694
+ 6594 6972
= 6973 6431
imp 4799 6974
imp 909 6975
= 4800 8
= 4802 935
imp 6977 6978
imp 909 6979
all 6980
= 4808 217
imp 4807 6982
imp 940 6983
all 6984
all 6985
spec 6618 6944 6619
spec 6986 1 6987
spec 6981 6387 6988
spec 6976 8 6989
mp 909 6990 982
+ 55 900
+ 6627 6992
= 6993 6464
imp 3032 6994
imp 486 6995
= 4826 530
imp 6873 6997
imp 486 6998
all 6999
= 4830 217
imp 3040 7001
imp 535 7002
all 7003
all 7004
+ 746 567
= 7006 217
imp 6644 7007
imp 535 7008
all 7009
all 7010
all 7011
spec 583 6386 596
spec 7012 6044 7013
spec 7005 54 7014
spec 7000 6386 7015
spec 6996 20 7016
mp 486 7017 602
mp 6868 7018 6922
mp 6971 6991 7019
mp 6949 6969 7020
= 20 6946
= 1633 6699
imp 274 7023
imp 2243 7024
spec 5457 6552 5458
spec 7025 6946 7026
mp 6698 7027 6718
= 0 1696
= 1696 0
+ 1 6945
= 2416 5
= 1695 0
+ 1 6944
= 2420 5
= 1694 0
+ 20 6044
= 2427 97
= 900 0
+ 1 6043
= 2431 5
= 899 0
= 899 2
refl 6043
law 7044
subst 7043 474 1 2438 7045
subst 7042 908 1 2339 7046
refl 7040
law 7048
subst 7041 6043 1 7047 7049
+ 0 899
= 900 7051
refl 6044
law 7053
subst 7052 473 1 2362 7054
subst 7039 7040 908 7050 7055
subst 7039 908 1 2339 7056
refl 7037
law 7058
subst 7038 6044 1 7057 7059
+ 0 900
= 1694 7061
refl 6944
law 7063
subst 7062 452 20 2842 7064
subst 7036 7037 2818 7060 7065
subst 7036 2818 20 2820 7066
refl 7034
law 7068
subst 7035 6944 20 7067 7069
+ 0 1694
= 1695 7071
refl 6945
law 7073
subst 7072 472 1 2384 7074
subst 7033 7034 2808 7070 7075
subst 7033 2808 20 2809 7076
refl 7031
law 7078
subst 7032 6945 20 7077 7079
+ 0 1695
= 1696 7081
refl 6946
law 7083
subst 7082 51 1 2395 7084
subst 7030 7031 2808 7080 7085
subst 7030 2808 20 2809 7086
subst 7029 6946 20 7087 7084
mp 7022 7028 7088
subst 5370 6947 6784 7021 7089
subst 5358 2233 6784 7090 5464
mp 6927 6943 7091
= 0 903
= 903 0
+ 0 6785
= 2884 11
= 902 0
+ 1 6045
= 2888 5
= 901 0
+ 1 6044
= 2825 5
refl 7101
law 7103
subst 7102 6044 1 7057 7104
= 901 7061
refl 6045
law 7107
subst 7106 199 1 2373 7108
subst 7100 7101 908 7105 7109
subst 7100 908 1 2339 7110
refl 7098
law 7112
subst 7099 6045 1 7111 7113
+ 0 901
= 902 7115
refl 6785
law 7117
subst 7116 472 1 2384 7118
subst 7097 7098 908 7114 7119
subst 7097 908 1 2339 7120
refl 7095
law 7122
subst 7096 6785 1 7121 7123
+ 0 902
= 903 7125
refl 6786
law 7127
subst 7126 55 0 3118 7128
subst 7094 7095 2 7124 7129
subst 7094 2 0 3096 7130
subst 7093 6786 0 7131 7128
mp 6926 7092 7132
subst 6537 6787 6389 6925 7133
mp 6534 6783 7134
subst 6379 6390 6219 6533 7135
mp 6357 6378 7136
= 0 1991
= 1991 0
+ 1 6222
= 2319 5
= 1990 0
+ 1 6221
= 2323 5
= 1989 0
+ 1 6220
= 2327 5
= 1988 0
+ 96 6043
= 2334 112
refl 7149
law 7151
subst 7150 6043 1 7047 7152
= 1988 7051
refl 6220
law 7155
subst 7154 453 96 2449 7156
subst 7148 7149 2424 7153 7157
subst 7148 2424 96 2426 7158
refl 7146
law 7160
subst 7147 6220 96 7159 7161
+ 0 1988
= 1989 7163
refl 6221
law 7165
subst 7164 199 1 2373 7166
subst 7145 7146 2410 7162 7167
subst 7145 2410 96 2411 7168
refl 7143
law 7170
subst 7144 6221 96 7169 7171
+ 0 1989
= 1990 7173
refl 6222
law 7175
subst 7174 472 1 2384 7176
subst 7142 7143 2410 7172 7177
subst 7142 2410 96 2411 7178
refl 7140
law 7180
subst 7141 6222 96 7179 7181
+ 0 1990
= 1991 7183
refl 6223
law 7185
subst 7184 51 1 2395 7186
subst 7139 7140 2410 7182 7187
subst 7139 2410 96 2411 7188
subst 7138 6223 96 7189 7186
mp 6356 7137 7190
subst 6215 6224 6042 6355 7191
mp 6191 6214 7192
= 0 1176
= 1176 0
+ 1 6046
= 2814 5
= 1175 0
+ 8 6045
= 2821 28
refl 7199
law 7201
subst 7200 6045 1 7111 7202
= 1175 7115
refl 6046
law 7205
subst 7204 451 8 2905 7206
subst 7198 7199 2881 7203 7207
subst 7198 2881 8 2883 7208
refl 7196
law 7210
subst 7197 6046 8 7209 7211
+ 0 1175
= 1176 7213
refl 6047
law 7215
subst 7214 51 1 2395 7216
subst 7195 7196 2875 7212 7217
subst 7195 2875 8 2876 7218
subst 7194 6047 8 7219 7216
mp 6190 7193 7220
subst 6040 6048 6038 6189 7221
refl 6024
law 7223
subst 6039 6024 6038 7222 7224
+ 51 6785
+ 6038 7226
+ 6037 6785
= 7228 6037
+ 51 902
+ 6054 7230
= 7231 6054
imp 985 7232
imp 607 7233
= 986 8
= 5541 530
imp 7235 7236
imp 607 7237
all 7238
= 5545 217
imp 995 7240
imp 626 7241
all 7242
all 7243
+ 540 96
= 7245 8
+ 629 640
= 7247 217
imp 7246 7248
imp 626 7249
all 7250
all 7251
all 7252
spec 656 6037 669
spec 7253 6785 7254
spec 7244 54 7255
spec 7239 6037 7256
spec 7234 0 7257
mp 607 7258 675
+ 6088 6832
= 7260 6088
imp 1028 7261
imp 607 7262
= 1032 530
imp 6092 7264
imp 607 7265
all 7266
= 1039 217
imp 1037 7268
imp 626 7269
all 7270
all 7271
+ 699 640
= 7273 217
imp 6103 7274
imp 626 7275
all 7276
all 7277
all 7278
spec 656 6036 669
spec 7279 6045 7280
spec 7272 54 7281
spec 7267 6036 7282
spec 7263 8 7283
mp 607 7284 675
mp 6084 7285 6187
mp 7229 7259 7286
= 1 7226
= 6025 6038
= 5961 470
+ 470 0
= 6032 7291
imp 3401 7292
imp 7290 7293
= 5986 8
+ 5986 1
= 7296 11
imp 3401 7297
imp 7295 7298
all 7299
= 6009 8
+ 6009 20
= 7302 11
imp 187 7303
imp 7301 7304
all 7305
all 7306
spec 194 6025 262
spec 7307 1 7308
spec 7300 6038 7309
spec 7294 7226 7310
= 5961 0
+ 54 5969
+ 54 5960
= 7314 0
+ 453 6380
+ 452 7316
+ 451 7317
+ 55 7318
+ 6552 7319
+ 6551 7318
= 7321 6037
+ 454 1351
+ 453 7323
+ 452 7324
+ 479 7325
= 7326 469
+ 55 7325
+ 6561 7328
= 7329 6054
imp 7327 7330
imp 486 7331
+ 455 1364
+ 454 7333
+ 453 7334
+ 497 7335
= 7336 8
+ 55 7335
+ 611 7338
= 7339 530
imp 7337 7340
imp 486 7341
all 7342
+ 487 1381
+ 455 7344
+ 454 7345
+ 523 7346
= 7347 8
+ 55 7346
+ 620 7349
= 7350 217
imp 7348 7351
imp 535 7352
all 7353
all 7354
+ 630 567
= 7356 217
imp 6578 7357
imp 535 7358
all 7359
all 7360
all 7361
spec 583 6551 596
spec 7362 7318 7363
spec 7355 54 7364
spec 7343 6037 7365
spec 7332 0 7366
mp 486 7367 602
+ 6550 7317
= 7369 6036
+ 478 7324
= 7371 468
+ 55 7324
+ 6594 7373
= 7374 6088
imp 7372 7375
imp 486 7376
+ 496 7334
= 7378 8
+ 55 7334
+ 682 7380
= 7381 530
imp 7379 7382
imp 486 7383
all 7384
+ 522 7345
= 7386 8
+ 55 7345
+ 691 7388
= 7389 217
imp 7387 7390
imp 535 7391
all 7392
all 7393
+ 700 567
= 7395 217
imp 6611 7396
imp 535 7397
all 7398
all 7399
all 7400
spec 583 6550 596
spec 7401 7317 7402
spec 7394 54 7403
spec 7385 6036 7404
spec 7377 8 7405
mp 486 7406 602
+ 6386 7316
= 7408 6035
+ 477 7323
= 7410 467
+ 55 7323
+ 6627 7412
= 7413 6119
imp 7411 7414
imp 486 7415
+ 495 7333
= 7417 8
+ 55 7333
+ 728 7419
= 7420 530
imp 7418 7421
imp 486 7422
all 7423
+ 521 7344
= 7425 8
+ 55 7344
+ 737 7427
= 7428 217
imp 7426 7429
imp 535 7430
all 7431
all 7432
spec 7012 7316 7013
spec 7433 54 7434
spec 7424 6035 7435
spec 7416 20 7436
mp 486 7437 602
+ 6385 6380
= 7439 6034
+ 55 1351
+ 6497 7441
= 7442 6152
imp 1572 7443
imp 486 7444
= 1573 8
+ 55 1364
+ 774 7447
= 7448 530
imp 7446 7449
imp 486 7450
all 7451
+ 55 1381
+ 783 7453
= 7454 217
imp 1582 7455
imp 535 7456
all 7457
all 7458
+ 792 567
= 7460 217
imp 6676 7461
imp 535 7462
all 7463
all 7464
all 7465
spec 583 6385 596
spec 7466 6380 7467
spec 7459 54 7468
spec 7452 6034 7469
spec 7445 96 7470
mp 486 7471 602
spec 1622 111 1645
mp 486 7473 602
mp 1617 7474 1656
mp 7440 7472 7475
mp 7409 7438 7476
mp 7370 7407 7477
mp 7322 7368 7478
= 5969 7319
= 5960 0
= 7314 6699
imp 7481 7482
imp 2243 7483
= 5985 0
+ 54 5985
= 7486 11
imp 7485 7487
imp 2226 7488
all 7489
spec 2238 5969 2239
spec 7490 6552 7491
spec 7484 7319 7492
mp 6698 7493 6718
+ 199 7316
+ 451 7495
+ 55 7496
+ 7497 6946
+ 7496 6945
= 7499 7318
+ 473 7323
+ 452 7501
+ 7502 1695
= 7503 7325
+ 55 7502
+ 7505 6950
= 7506 7328
imp 7504 7507
imp 607 7508
+ 474 7333
+ 453 7510
+ 7511 1705
= 7512 8
+ 55 7511
+ 7514 1770
= 7515 530
imp 7513 7516
imp 607 7517
all 7518
+ 475 7344
+ 454 7520
+ 7521 1719
= 7522 8
+ 55 7521
+ 7524 1778
= 7525 217
imp 7523 7526
imp 626 7527
all 7528
all 7529
+ 513 1399
+ 493 7531
+ 455 7532
+ 7533 96
= 7534 8
+ 55 7533
+ 7536 640
= 7537 217
imp 7535 7538
imp 626 7539
all 7540
all 7541
all 7542
spec 656 7496 669
spec 7543 6945 7544
spec 7530 54 7545
spec 7519 7318 7546
spec 7509 0 7547
mp 607 7548 675
+ 7495 6944
= 7550 7317
+ 7501 1694
= 7552 7324
+ 55 7501
+ 7554 6972
= 7555 7373
imp 7553 7556
imp 607 7557
+ 7510 1704
= 7559 8
+ 55 7510
+ 7561 1815
= 7562 530
imp 7560 7563
imp 607 7564
all 7565
+ 7520 1718
= 7567 8
+ 55 7520
+ 7569 1823
= 7570 217
imp 7568 7571
imp 626 7572
all 7573
all 7574
+ 7532 96
= 7576 8
+ 55 7532
+ 7578 640
= 7579 217
imp 7577 7580
imp 626 7581
all 7582
all 7583
all 7584
spec 656 7495 669
spec 7585 6944 7586
spec 7575 54 7587
spec 7566 7317 7588
spec 7558 8 7589
mp 607 7590 675
+ 7316 6044
= 7592 7316
+ 7323 900
= 7594 7323
+ 51 7323
+ 7596 6992
= 7597 7412
imp 7595 7598
imp 486 7599
+ 7333 912
= 7601 8
+ 51 7333
+ 7603 1860
= 7604 530
imp 7602 7605
imp 486 7606
all 7607
+ 7344 926
= 7609 8
+ 51 7344
+ 7611 1868
= 7612 217
imp 7610 7613
imp 535 7614
all 7615
all 7616
+ 7531 96
= 7618 8
+ 51 7531
+ 7620 567
= 7621 217
imp 7619 7622
imp 535 7623
all 7624
all 7625
all 7626
spec 583 7316 596
spec 7627 6044 7628
spec 7617 54 7629
spec 7608 7316 7630
spec 7600 20 7631
mp 486 7632 602
+ 6380 6043
= 7634 6380
+ 1351 899
= 7636 1351
+ 7441 6153
= 7638 7441
imp 7637 7639
imp 607 7640
+ 1364 911
= 7642 8
+ 7447 1093
= 7644 530
imp 7643 7645
imp 607 7646
all 7647
+ 1381 925
= 7649 8
+ 7453 1100
= 7651 217
imp 7650 7652
imp 626 7653
all 7654
all 7655
+ 55 1399
+ 7657 640
= 7658 217
imp 6513 7659
imp 626 7660
all 7661
all 7662
all 7663
spec 656 6380 669
spec 7664 6043 7665
spec 7656 54 7666
spec 7648 6380 7667
spec 7641 96 7668
mp 607 7669 675
+ 1618 1121
= 7671 1618
imp 607 7672
imp 607 7673
= 7671 530
imp 1930 7675
imp 607 7676
all 7677
= 7671 217
imp 1930 7679
imp 626 7680
all 7681
all 7682
spec 4258 1 4259
spec 7683 54 7684
spec 7678 54 7685
spec 7674 111 7686
mp 607 7687 675
mp 607 7688 675
mp 7635 7670 7689
mp 7593 7633 7690
mp 7551 7591 7691
mp 7500 7549 7692
= 5968 7497
+ 451 7502
= 5959 7695
+ 7695 0
= 5960 7697
imp 274 7698
imp 7696 7699
= 5984 8
= 5985 11
imp 286 7702
imp 7701 7703
all 7704
= 6007 8
+ 6007 20
= 7707 11
imp 187 7708
imp 7706 7709
all 7710
all 7711
spec 194 5968 262
spec 7712 20 7713
spec 7705 7497 7714
spec 7700 6946 7715
= 5959 0
+ 51 7496
+ 7718 6786
+ 7496 6785
= 7720 7496
+ 7502 902
= 7722 7502
+ 51 7502
+ 7724 6793
= 7725 7505
imp 7723 7726
imp 486 7727
+ 7511 914
= 7729 8
+ 51 7511
+ 7731 989
= 7732 530
imp 7730 7733
imp 486 7734
all 7735
+ 7521 928
= 7737 8
+ 51 7521
+ 7739 997
= 7740 217
imp 7738 7741
imp 535 7742
all 7743
all 7744
+ 51 7533
+ 7746 567
= 7747 217
imp 7535 7748
imp 535 7749
all 7750
all 7751
all 7752
spec 583 7496 596
spec 7753 6785 7754
spec 7745 54 7755
spec 7736 7496 7756
spec 7728 0 7757
mp 486 7758 602
+ 7495 6045
= 7760 7495
+ 7501 901
= 7762 7501
+ 7554 6832
= 7764 7554
imp 7763 7765
imp 607 7766
+ 7510 913
= 7768 8
+ 7561 1031
= 7770 530
imp 7769 7771
imp 607 7772
all 7773
+ 7520 927
= 7775 8
+ 7569 1038
= 7777 217
imp 7776 7778
imp 626 7779
all 7780
all 7781
spec 7585 6045 7586
spec 7782 54 7783
spec 7774 7495 7784
spec 7767 8 7785
mp 607 7786 675
+ 7596 6120
= 7788 7596
imp 7595 7789
imp 909 7790
+ 7603 1062
= 7792 935
imp 7602 7793
imp 909 7794
all 7795
+ 7611 1069
= 7797 217
imp 7610 7798
imp 940 7799
all 7800
all 7801
+ 7620 640
= 7803 217
imp 7619 7804
imp 940 7805
all 7806
all 7807
all 7808
spec 975 7316 976
spec 7809 6044 7810
spec 7802 1 7811
spec 7796 7316 7812
spec 7791 20 7813
mp 909 7814 982
mp 7593 7815 7690
mp 7761 7787 7816
mp 7721 7759 7817
= 5967 7718
+ 472 7502
= 5958 7820
+ 7820 0
= 5959 7822
imp 88 7823
imp 7821 7824
= 5983 8
= 5984 11
imp 187 7827
imp 7826 7828
all 7829
= 6006 8
+ 6006 20
= 7832 11
imp 187 7833
imp 7831 7834
all 7835
all 7836
spec 194 5967 262
spec 7837 0 7838
spec 7830 7718 7839
spec 7825 6786 7840
= 5958 0
+ 453 6385
+ 199 7843
+ 451 7844
+ 51 7845
+ 7846 6557
+ 7845 6556
= 7848 7496
+ 452 1690
+ 7850 2493
= 7851 7502
+ 51 7850
+ 7853 6562
= 7854 7724
imp 7852 7855
imp 909 7856
+ 453 1701
+ 7858 2502
= 7859 8
+ 51 7858
+ 7861 2547
= 7862 935
imp 7860 7863
imp 909 7864
all 7865
+ 454 1715
+ 7867 2514
= 7868 8
+ 51 7867
+ 7870 2554
= 7871 217
imp 7869 7872
imp 940 7873
all 7874
all 7875
+ 455 1730
+ 7877 96
= 7878 8
+ 51 7877
+ 7880 640
= 7881 217
imp 7879 7882
imp 940 7883
all 7884
all 7885
all 7886
spec 975 7845 976
spec 7887 6556 7888
spec 7876 1 7889
spec 7866 7496 7890
spec 7857 0 7891
mp 909 7892 982
+ 7844 6555
= 7894 7495
+ 1690 2492
= 7896 7501
+ 55 1690
+ 7898 6595
= 7899 7554
imp 7897 7900
imp 607 7901
+ 1701 2501
= 7903 8
+ 55 1701
+ 7905 2578
= 7906 530
imp 7904 7907
imp 607 7908
all 7909
+ 1715 2513
= 7911 8
+ 55 1715
+ 7913 2585
= 7914 217
imp 7912 7915
imp 626 7916
all 7917
all 7918
+ 1730 96
= 7920 8
+ 55 1730
+ 7922 640
= 7923 217
imp 7921 7924
imp 626 7925
all 7926
all 7927
all 7928
spec 656 7844 669
spec 7929 6555 7930
spec 7919 54 7931
spec 7910 7495 7932
spec 7902 8 7933
mp 607 7934 675
+ 7843 6554
= 7936 7316
+ 1346 2491
= 7938 7323
+ 51 1346
+ 7940 6628
= 7941 7596
imp 7939 7942
imp 909 7943
+ 1360 2500
= 7945 8
+ 1859 2609
= 7947 935
imp 7946 7948
imp 909 7949
all 7950
+ 1377 2512
= 7952 8
+ 1867 2616
= 7954 217
imp 7953 7955
imp 940 7956
all 7957
all 7958
+ 1395 96
= 7960 8
+ 1876 640
= 7962 217
imp 7961 7963
imp 940 7964
all 7965
all 7966
all 7967
spec 975 7843 976
spec 7968 6554 7969
spec 7959 1 7970
spec 7951 7316 7971
spec 7944 20 7972
mp 909 7973 982
+ 55 476
+ 7975 6660
= 7976 7441
imp 2637 7977
imp 607 7978
+ 1575 2640
= 7980 530
imp 6665 7981
imp 607 7982
all 7983
+ 1583 2647
= 7985 217
imp 2646 7986
imp 626 7987
all 7988
all 7989
+ 1592 640
= 7991 217
imp 6676 7992
imp 626 7993
all 7994
all 7995
all 7996
spec 656 6385 669
spec 7997 6553 7998
spec 7990 54 7999
spec 7984 6380 8000
spec 7979 96 8001
mp 607 8002 675
mp 6659 8003 6692
mp 7937 7974 8004
mp 7895 7935 8005
mp 7849 7893 8006
= 5932 7846
+ 472 7850
= 4657 8009
+ 8009 0
= 5958 8011
imp 1968 8012
imp 8010 8013
= 265 8
= 5983 11
imp 2227 8016
imp 8015 8017
all 8018
= 267 8
+ 267 20
= 8021 11
imp 187 8022
imp 8020 8023
all 8024
all 8025
spec 194 5932 262
spec 8026 111 8027
spec 8019 7846 8028
spec 8014 6557 8029
+ 472 7844
+ 51 8031
+ 8032 6047
+ 8031 6046
= 8034 7845
+ 1691 1175
= 8036 7850
+ 51 1691
+ 8038 6052
= 8039 7853
imp 8037 8040
imp 909 8041
+ 1702 1183
= 8043 8
+ 1769 1243
= 8045 935
imp 8044 8046
imp 909 8047
all 8048
+ 1716 1195
= 8050 8
+ 1777 1251
= 8052 217
imp 8051 8053
imp 940 8054
all 8055
all 8056
+ 1731 96
= 8058 8
+ 1786 640
= 8060 217
imp 8059 8061
imp 940 8062
all 8063
all 8064
all 8065
spec 975 8031 976
spec 8066 6046 8067
spec 8057 1 8068
spec 8049 7845 8069
spec 8042 0 8070
mp 909 8071 982
+ 7844 6045
= 8073 7844
+ 1690 901
= 8075 1690
+ 51 1690
+ 8077 6086
= 8078 7898
imp 8076 8079
imp 486 8080
+ 1701 913
= 8082 8
+ 1814 1284
= 8084 530
imp 8083 8085
imp 486 8086
all 8087
+ 1715 927
= 8089 8
+ 1822 1290
= 8091 217
imp 8090 8092
imp 535 8093
all 8094
all 8095
+ 1831 567
= 8097 217
imp 7921 8098
imp 535 8099
all 8100
all 8101
all 8102
spec 583 7844 596
spec 8103 6045 8104
spec 8096 54 8105
spec 8088 7844 8106
spec 8081 8 8107
mp 486 8108 602
+ 7843 6044
= 8110 7843
+ 7940 6120
= 8112 7940
imp 1856 8113
imp 909 8114
= 1857 8
+ 1859 1062
= 8117 935
imp 8116 8118
imp 909 8119
all 8120
+ 1867 1069
= 8122 217
imp 1866 8123
imp 940 8124
all 8125
all 8126
spec 7968 6044 7969
spec 8127 1 8128
spec 8121 7843 8129
spec 8115 20 8130
mp 909 8131 982
+ 7975 6153
= 8133 7975
imp 1899 8134
imp 607 8135
= 1902 530
imp 6904 8137
imp 607 8138
all 8139
= 1908 217
imp 1907 8141
imp 626 8142
all 8143
all 8144
spec 7997 6043 7998
spec 8145 54 8146
spec 8140 6385 8147
spec 8136 96 8148
mp 607 8149 675
mp 6899 8150 6921
mp 8111 8132 8151
mp 8074 8109 8152
mp 8035 8072 8153
= 242 8032
= 228 1692
+ 1692 0
= 4657 8157
imp 187 8158
imp 8156 8159
= 265 11
imp 274 8161
imp 6933 8162
all 8163
+ 245 20
= 8165 11
imp 187 8166
imp 1967 8167
all 8168
all 8169
spec 194 242 262
spec 8170 8 8171
spec 8164 8032 8172
spec 8160 6047 8173
+ 6552 6223
+ 6551 6222
= 8176 8031
+ 6561 6228
= 8178 8038
imp 2056 8179
imp 909 8180
= 2057 8
= 2060 935
imp 8182 8183
imp 909 8184
all 8185
= 2067 217
imp 2065 8187
imp 940 8188
all 8189
all 8190
spec 6585 6222 6586
spec 8191 1 8192
spec 8186 8031 8193
spec 8181 0 8194
mp 909 8195 982
+ 6550 6221
= 8197 7844
+ 6594 6261
= 8199 8077
imp 2098 8200
imp 909 8201
= 2099 8
= 2102 935
imp 8203 8204
imp 909 8205
all 8206
= 2109 217
imp 2107 8208
imp 940 8209
all 8210
all 8211
spec 6618 6221 6619
spec 8212 1 8213
spec 8207 7844 8214
spec 8202 8 8215
mp 909 8216 982
+ 6386 6220
= 8218 7843
+ 6627 6294
= 8220 7940
imp 2140 8221
imp 909 8222
= 2141 8
= 2144 935
imp 8224 8225
imp 909 8226
all 8227
= 2151 217
imp 2149 8229
imp 940 8230
all 8231
all 8232
spec 6651 6220 6652
spec 8233 1 8234
spec 8228 7843 8235
spec 8223 20 8236
mp 909 8237 982
+ 6497 6325
= 8239 7975
imp 1899 8240
imp 486 8241
= 2182 530
imp 6904 8243
imp 486 8244
all 8245
= 2187 217
imp 1907 8247
imp 535 8248
all 8249
all 8250
spec 7466 6043 7467
spec 8251 54 8252
spec 8246 6385 8253
spec 8242 96 8254
mp 486 8255 602
mp 6899 8256 6921
mp 8219 8238 8257
mp 8198 8217 8258
mp 8177 8196 8259
= 1985 6699
imp 286 8261
imp 2243 8262
spec 4856 6552 4857
spec 8263 6223 8264
mp 6698 8265 6718
mp 6356 8266 7190
subst 4740 8175 8032 8260 8267
subst 4275 1633 8032 8268 4863
mp 8155 8174 8269
mp 6190 8270 7220
subst 6542 8033 7846 8154 8271
mp 8008 8030 8272
mp 6697 8273 6779
subst 7842 7847 7718 8007 8274
mp 7819 7841 8275
mp 6926 8276 7132
subst 7717 7719 7497 7818 8277
mp 7694 7716 8278
mp 7022 8279 7088
subst 7481 7498 7319 7693 8280
mp 7480 7494 8281
subst 7315 7320 6038 7479 8282
spec 197 5969 262
subst 7312 7313 6038 8283 8284
mp 7289 7311 8285
= 1 6785
spec 4880 6785 4881
= 1 6045
spec 4885 6045 4886
= 1 6044
spec 4890 6044 4891
= 1 6043
spec 4895 6043 4896
spec 4900 1 4901
mp 4903 8295 4909
mp 8293 8294 8296
mp 8291 8292 8297
mp 8289 8290 8298
mp 8287 8288 8299
mp 7288 8286 8300
subst 6033 7227 6038 7287 8301
subst 6033 6038 6024 7225 8302
mp 6030 6031 8303
intro 8304
mp 5982 6028 8305
+ 5972 0
= 8307 5959
imp 8308 83
all 8309
imp 8310 83
+ 5989 0
= 8312 5984
imp 8313 83
all 8314
imp 8315 83
+ 5984 8
= 5995 8317
imp 8318 83
all 8319
imp 8320 83
imp 105 8321
imp 8316 8322
+ 6203 0
= 8324 6007
imp 8325 83
all 8326
imp 8327 83
+ 6205 0
+ 6007 8
= 8329 8330
imp 8331 83
all 8332
imp 8333 83
imp 92 8334
imp 8328 8335
all 8336
+ 270 267
+ 8338 230
+ 8339 0
= 8340 96
imp 8341 83
all 8342
imp 8343 83
+ 8339 20
+ 8345 0
= 8346 119
imp 8347 83
all 8348
imp 8349 83
imp 92 8350
imp 8344 8351
all 8352
all 8353
spec 128 6023 262
spec 8354 5968 8355
spec 8337 8 8356
spec 8323 20 8357
+ 5971 0
= 8359 5958
imp 8360 83
all 8361
imp 8362 83
+ 5988 0
= 8364 5983
imp 8365 83
all 8366
imp 8367 83
= 253 8
imp 8369 83
all 8370
imp 8371 83
+ 5983 8
= 8312 8373
imp 8374 83
all 8375
imp 8376 83
imp 8372 8377
imp 8368 8378
+ 6202 0
= 8380 6006
imp 8381 83
all 8382
imp 8383 83
+ 6369 0
+ 6006 8
= 8385 8386
imp 8387 83
all 8388
imp 8389 83
imp 92 8390
imp 8384 8391
all 8392
+ 8338 0
= 8394 96
imp 8395 83
all 8396
imp 8397 83
+ 8338 20
+ 8399 0
= 8400 119
imp 8401 83
all 8402
imp 8403 83
imp 92 8404
imp 8398 8405
all 8406
all 8407
spec 128 6022 262
spec 8408 5967 8409
spec 8393 96 8410
spec 8379 0 8411
+ 5932 0
= 8413 207
imp 8414 83
all 8415
imp 8416 83
= 5713 4657
imp 8418 83
all 8419
imp 8420 83
= 246 265
imp 8422 83
all 8423
imp 8424 83
+ 4657 0
= 8426 8
imp 8427 83
all 8428
imp 8429 83
+ 265 8
= 8364 8431
imp 8432 83
all 8433
imp 8434 83
imp 8430 8435
imp 8425 8436
= 5098 267
imp 8438 83
all 8439
imp 8440 83
+ 1974 0
+ 267 8
= 8442 8443
imp 8444 83
all 8445
imp 8446 83
imp 92 8447
imp 8441 8448
all 8449
= 5906 96
imp 8451 83
all 8452
imp 8453 83
+ 270 20
+ 8455 0
= 8456 119
imp 8457 83
all 8458
imp 8459 83
imp 92 8460
imp 8454 8461
all 8462
all 8463
spec 128 228 262
spec 8464 5932 8465
spec 8450 131 8466
spec 8437 111 8467
= 228 5932
= 246 8
imp 8470 83
all 8471
imp 8472 83
imp 1984 8473
spec 94 228 262
spec 8474 5932 8475
= 0 4657
refl 5932
law 8478
subst 8477 5932 228 262 8479
mp 8469 8476 8480
mp 8421 8468 8481
imp 6537 8430
spec 94 131 262
spec 8483 111 8484
mp 5942 8485 262
mp 8417 8482 8486
mp 8363 8412 8487
mp 348 8488 262
mp 8311 8358 8489
mp 5952 8490 262
mp 5978 8306 8491
mp 5966 5970 8492
intro 8493
mp 5953 5957 8494
intro 8495
intro 8496
intro 8497
gen 8498
gen 8499
gen 8500
gen 8501
gen 8502
spec 5948 230 8503
spec 5940 206 8504
spec 5931 207 8505
spec 5914 111 8506
spec 5898 96 8507
mp 5885 8508 262
mp 266 8509 262
mp 241 8510 262
mp 250 262 8511
mp 251 5884 8512
intro 8513
mp 241 262 262
mp 243 8514 8515
intro 8516
imp 5717 83
= 11 207
imp 8519 83
all 8520
imp 8521 83
imp 8518 8522
spec 184 96 262
spec 8523 206 8524
mp 261 8525 262
mp 241 8517 8526
mp 187 262 8527
intro 8528
= 96 111
imp 297 274
imp 8530 8531
imp 271 8532
imp 269 8533
= 111 207
= 8 263
imp 8536 286
imp 8535 8537
imp 283 8538
imp 281 8539
all 8540
= 8 270
imp 8542 187
imp 273 8543
imp 296 8544
imp 294 8545
all 8546
all 8547
= 8 282
imp 8549 187
imp 235 8550
imp 309 8551
imp 307 8552
all 8553
all 8554
all 8555
= 8 228
imp 8557 187
imp 235 8558
imp 322 8559
imp 320 8560
all 8561
all 8562
all 8563
all 8564
imp 333 8559
imp 332 8566
all 8567
all 8568
all 8569
all 8570
all 8571
+ 365 111
+ 8573 258
+ 8574 96
s 8575
+ 8576 0
= 8577 8575
imp 8578 83
all 8579
imp 8580 83
+ 375 96
+ 8582 228
+ 8583 20
spec 143 8584 262
= 385 8575
imp 8586 83
all 8587
imp 8588 83
= 8577 384
imp 8590 83
all 8591
imp 8592 83
+ 395 207
+ 8594 245
+ 8595 111
s 8596
+ 8597 0
= 8598 405
imp 8599 83
all 8600
imp 8601 83
= 8598 8
imp 8603 83
all 8604
imp 8605 83
imp 414 8606
imp 8602 8607
+ 421 206
+ 8609 263
+ 8610 207
s 8611
+ 8612 0
= 8613 20
imp 8614 83
all 8615
imp 8616 83
= 8613 8
imp 8618 83
all 8619
imp 8620 83
imp 92 8621
imp 8617 8622
all 8623
s 8584
spec 109 8625 262
spec 8624 441 8626
spec 8608 8584 8627
+ 8625 1
= 8629 441
spec 8591 1 262
+ 8576 1
= 8632 0
= 8625 463
= 8576 3399
= 8632 3402
imp 3401 8636
imp 8635 8637
= 8597 8
+ 8597 1
= 8640 11
imp 3401 8641
imp 8639 8642
all 8643
= 8612 8
+ 8612 20
= 8646 11
imp 187 8647
imp 8645 8648
all 8649
all 8650
spec 194 8625 262
spec 8651 1 8652
spec 8644 463 8653
spec 8638 3134 8654
= 8576 0
+ 54 8584
+ 54 8575
= 8658 0
= 8584 3427
= 8575 0
= 8658 2222
imp 8661 8662
imp 2221 8663
= 8596 0
+ 54 8596
= 8666 11
imp 8665 8667
imp 2226 8668
all 8669
spec 2238 8584 2239
spec 8670 1987 8671
spec 8664 3427 8672
mp 2219 8673 2308
= 8583 3645
= 8574 3728
= 8575 3730
imp 274 8677
imp 8676 8678
= 8595 8
= 8596 11
imp 286 8681
imp 8680 8682
all 8683
= 8610 8
+ 8610 20
= 8686 11
imp 187 8687
imp 8685 8688
all 8689
all 8690
spec 194 8583 262
spec 8691 20 8692
spec 8684 3645 8693
spec 8679 1177 8694
= 8574 0
+ 453 1352
+ 199 8697
+ 451 8698
+ 55 8699
+ 8700 1693
+ 8699 1692
= 8702 3644
+ 454 1365
+ 473 8704
+ 452 8705
+ 8706 1703
= 8707 3649
+ 55 8706
+ 8709 1709
= 8710 3652
imp 8708 8711
imp 607 8712
+ 455 1382
+ 474 8714
+ 453 8715
+ 8716 1717
= 8717 8
+ 55 8716
+ 8719 1723
= 8720 530
imp 8718 8721
imp 607 8722
all 8723
+ 487 1400
+ 475 8725
+ 454 8726
+ 8727 1732
= 8728 8
+ 55 8727
+ 8730 1738
= 8731 217
imp 8729 8732
imp 626 8733
all 8734
all 8735
+ 513 4051
+ 493 8737
+ 455 8738
+ 8739 96
= 8740 8
+ 55 8739
+ 8742 640
= 8743 217
imp 8741 8744
imp 626 8745
all 8746
all 8747
all 8748
spec 656 8699 669
spec 8749 1692 8750
spec 8736 54 8751
spec 8724 3644 8752
spec 8713 0 8753
mp 607 8754 675
+ 8698 1691
= 8756 1172
+ 8705 1702
= 8758 1181
+ 55 8705
+ 8760 1769
= 8761 3693
imp 8759 8762
imp 607 8763
+ 8715 1716
= 8765 8
+ 55 8715
+ 8767 1777
= 8768 530
imp 8766 8769
imp 607 8770
all 8771
+ 8726 1731
= 8773 8
+ 55 8726
+ 8775 1786
= 8776 217
imp 8774 8777
imp 626 8778
all 8779
all 8780
+ 8738 96
= 8782 8
+ 55 8738
+ 8784 640
= 8785 217
imp 8783 8786
imp 626 8787
all 8788
all 8789
all 8790
spec 656 8698 669
spec 8791 1691 8792
spec 8781 54 8793
spec 8772 1172 8794
spec 8764 8 8795
mp 607 8796 675
+ 8697 1690
= 8798 468
+ 8704 1701
= 8800 490
+ 51 8704
+ 8802 1814
= 8803 1283
imp 8801 8804
imp 909 8805
+ 8714 1715
= 8807 8
+ 51 8714
+ 8809 1822
= 8810 935
imp 8808 8811
imp 909 8812
all 8813
+ 8725 1730
= 8815 8
+ 51 8725
+ 8817 1831
= 8818 217
imp 8816 8819
imp 940 8820
all 8821
all 8822
+ 8737 96
= 8824 8
+ 51 8737
+ 8826 640
= 8827 217
imp 8825 8828
imp 940 8829
all 8830
all 8831
all 8832
spec 975 8697 976
spec 8833 1690 8834
spec 8823 1 8835
spec 8814 468 8836
spec 8806 20 8837
mp 909 8838 982
+ 1352 1346
= 8840 467
+ 1365 1360
= 8842 489
+ 55 1365
+ 8844 1859
= 8845 727
imp 8843 8846
imp 607 8847
+ 1382 1377
= 8849 8
+ 55 1382
+ 8851 1867
= 8852 530
imp 8850 8853
imp 607 8854
all 8855
+ 1400 1395
= 8857 8
+ 55 1400
+ 8859 1876
= 8860 217
imp 8858 8861
imp 626 8862
all 8863
all 8864
+ 55 4051
+ 8866 640
= 8867 217
imp 4185 8868
imp 626 8869
all 8870
all 8871
all 8872
spec 656 1352 669
spec 8873 1346 8874
spec 8865 54 8875
spec 8856 467 8876
spec 8848 96 8877
mp 607 8878 675
+ 1576 1575
= 8880 773
imp 4203 8881
imp 486 8882
+ 1584 1583
= 8884 530
imp 4209 8885
imp 486 8886
all 8887
+ 1593 1592
= 8889 217
imp 4216 8890
imp 535 8891
all 8892
all 8893
+ 4225 567
= 8895 217
imp 4224 8896
imp 535 8897
all 8898
all 8899
all 8900
spec 583 1351 596
spec 8901 476 8902
spec 8894 54 8903
spec 8888 466 8904
spec 8883 111 8905
mp 486 8906 602
mp 4201 8907 4265
mp 8841 8879 8908
mp 8799 8839 8909
mp 8757 8797 8910
mp 8703 8755 8911
= 8582 8700
+ 451 8706
= 8573 8914
+ 8914 0
= 8574 8916
imp 1984 8917
imp 8915 8918
= 8594 8
= 8595 11
imp 1667 8921
imp 8920 8922
all 8923
= 8609 8
+ 8609 20
= 8926 11
imp 187 8927
imp 8925 8928
all 8929
all 8930
spec 194 8582 262
spec 8931 228 8932
spec 8924 8700 8933
spec 8919 1693 8934
= 8573 0
+ 4003 1697
+ 4002 1696
= 8938 8699
+ 4011 1706
= 8940 8706
+ 4017 1710
= 8942 8709
imp 8941 8943
imp 607 8944
+ 4023 1720
= 8946 8
+ 4029 1724
= 8948 530
imp 8947 8949
imp 607 8950
all 8951
+ 4036 1735
= 8953 8
+ 4042 1739
= 8955 217
imp 8954 8956
imp 626 8957
all 8958
all 8959
spec 4064 1696 4065
spec 8960 54 8961
spec 8952 8699 8962
spec 8945 0 8963
mp 607 8964 675
+ 1354 1695
= 8966 8698
+ 1367 1705
= 8968 8705
+ 4075 1770
= 8970 8760
imp 8969 8971
imp 607 8972
+ 1384 1719
= 8974 8
+ 4083 1778
= 8976 530
imp 8975 8977
imp 607 8978
all 8979
+ 1402 1734
= 8981 8
+ 4092 1787
= 8983 217
imp 8982 8984
imp 626 8985
all 8986
all 8987
spec 4109 1695 4110
spec 8988 54 8989
spec 8980 8698 8990
spec 8973 8 8991
mp 607 8992 675
+ 1353 1694
= 8994 8697
+ 1366 1704
= 8996 8704
+ 1486 1815
= 8998 8802
imp 8997 8999
imp 909 9000
+ 1383 1718
= 9002 8
+ 1494 1823
= 9004 935
imp 9003 9005
imp 909 9006
all 9007
+ 1401 1733
= 9009 8
+ 1503 1832
= 9011 217
imp 9010 9012
imp 940 9013
all 9014
all 9015
spec 4151 1694 4152
spec 9016 1 9017
spec 9008 8697 9018
spec 9001 20 9019
mp 909 9020 982
+ 1352 900
= 9022 1352
+ 1365 912
= 9024 1365
+ 1531 1860
= 9026 8844
imp 9025 9027
imp 486 9028
+ 1382 926
= 9030 8
+ 1539 1868
= 9032 530
imp 9031 9033
imp 486 9034
all 9035
+ 1400 943
= 9037 8
+ 1548 1877
= 9039 217
imp 9038 9040
imp 535 9041
all 9042
all 9043
spec 4193 900 4194
spec 9044 54 9045
spec 9036 1352 9046
spec 9029 96 9047
mp 486 9048 602
= 7642 1364
+ 1576 1093
= 9051 1576
imp 9050 9052
imp 909 9053
+ 1584 1100
= 9055 935
imp 7650 9056
imp 909 9057
all 9058
+ 1399 942
= 9060 8
+ 1593 1108
= 9062 217
imp 9061 9063
imp 940 9064
all 9065
all 9066
spec 4232 899 4233
spec 9067 1 9068
spec 9059 1351 9069
spec 9054 111 9070
mp 909 9071 982
spec 7674 207 7686
mp 607 9073 675
mp 607 9074 675
mp 7637 9072 9075
mp 9023 9049 9076
mp 8995 9021 9077
mp 8967 8993 9078
mp 8939 8965 9079
= 8573 4276
imp 286 9081
imp 4274 9082
= 8594 11
imp 1968 9084
imp 4280 9085
all 9086
spec 4291 96 4292
spec 9087 4003 9088
spec 9083 1697 9089
mp 4272 9090 4738
mp 1959 9091 2485
subst 8936 8937 8700 9080 9092
mp 8913 8935 9093
mp 1960 9094 2405
subst 8696 8701 3645 8912 9095
mp 8675 8695 9096
mp 1321 9097 2868
subst 8661 3646 3427 3726 9098
mp 8660 8674 9099
subst 8659 3428 463 3628 9100
spec 197 8584 262
subst 8656 8657 463 9101 9102
mp 8634 8655 9103
mp 3397 9104 4915
subst 8633 3135 463 3396 9105
subst 8633 463 441 3133 9106
mp 8630 8631 9107
intro 9108
mp 8593 8628 9109
= 4922 8574
imp 9111 83
all 9112
imp 9113 83
= 4927 8595
imp 9115 83
all 9116
imp 9117 83
+ 8595 8
= 410 9119
imp 9120 83
all 9121
imp 9122 83
imp 166 9123
imp 9118 9124
= 4939 8610
imp 9126 83
all 9127
imp 9128 83
+ 8610 8
= 4944 9130
imp 9131 83
all 9132
imp 9133 83
imp 92 9134
imp 9129 9135
all 9136
spec 4971 8583 4972
spec 9137 147 9138
spec 9125 20 9139
= 28 258
imp 9141 83
all 9142
imp 9143 83
= 4980 8573
imp 9145 83
all 9146
imp 9147 83
= 4985 8594
imp 9149 83
all 9150
imp 9151 83
+ 8594 8
= 4927 9153
imp 9154 83
all 9155
imp 9156 83
imp 105 9157
imp 9152 9158
= 4997 8609
imp 9160 83
all 9161
imp 9162 83
+ 8609 8
= 5002 9164
imp 9165 83
all 9166
imp 9167 83
imp 92 9168
imp 9163 9169
all 9170
spec 5025 8582 5026
spec 9171 8 9172
spec 9159 228 9173
= 97 111
imp 9175 83
all 9176
imp 9177 83
spec 5050 96 5082
mp 5038 9179 5161
spec 5163 96 5164
mp 235 9181 262
mp 9178 9180 9182
mp 9148 9174 9183
spec 5169 228 5170
mp 8557 9185 262
mp 9144 9184 9186
mp 9114 9140 9187
mp 360 9188 262
mp 8589 9110 9189
mp 8581 8585 9190
intro 9191
mp 361 363 9192
mp 105 356 9193
+ 8574 242
+ 9195 0
= 9196 5195
imp 9197 83
all 9198
imp 9199 83
= 5197 9195
imp 9201 83
all 9202
imp 9203 83
+ 8595 228
= 5216 9205
imp 9206 83
all 9207
imp 9208 83
+ 9205 0
= 9210 8
imp 9211 83
all 9212
imp 9213 83
imp 9214 5230
imp 9209 9215
+ 8583 130
spec 5246 9217 5249
spec 9216 5202 9218
= 5252 9217
spec 9202 1 262
= 0 9195
= 9195 0
= 9195 3730
imp 5358 9224
imp 8676 9225
= 9205 11
imp 4275 9227
imp 8680 9228
all 9229
spec 8691 130 8692
spec 9230 3645 9231
spec 9226 5261 9232
mp 8675 9233 9096
mp 5357 9234 5465
subst 9223 5262 463 5356 9235
refl 9217
law 9237
subst 9222 9217 463 9236 9238
subst 5256 463 9217 9239 5582
mp 9220 9221 9240
intro 9241
mp 9204 9219 9242
+ 8574 0
= 9244 383
imp 9245 83
all 9246
imp 9247 83
+ 8595 0
= 9249 404
imp 9250 83
all 9251
imp 9252 83
= 9210 5597
imp 9254 83
all 9255
imp 9256 83
imp 5190 9257
imp 9253 9258
+ 8610 0
= 9260 884
imp 9261 83
all 9262
imp 9263 83
+ 8686 0
= 9265 5610
imp 9266 83
all 9267
imp 9268 83
imp 92 9269
imp 9264 9270
all 9271
+ 5618 230
+ 9273 270
+ 9274 0
= 9275 96
imp 9276 83
all 9277
imp 9278 83
+ 9274 20
+ 9280 0
= 9281 119
imp 9282 83
all 9283
imp 9284 83
imp 92 9285
imp 9279 9286
all 9287
all 9288
spec 128 8583 262
spec 9289 440 9290
spec 9272 130 9291
spec 9259 0 9292
= 5713 20
imp 9294 83
all 9295
imp 9296 83
+ 8573 0
= 9298 382
imp 9299 83
all 9300
imp 9301 83
+ 8594 0
= 9303 403
imp 9304 83
all 9305
imp 9306 83
= 9249 5659
imp 9308 83
all 9309
imp 9310 83
imp 8473 9311
imp 9307 9312
+ 8609 0
= 9314 883
imp 9315 83
all 9316
imp 9317 83
+ 8926 0
= 9319 5672
imp 9320 83
all 9321
imp 9322 83
imp 92 9323
imp 9318 9324
all 9325
+ 9273 0
= 9327 96
imp 9328 83
all 9329
imp 9330 83
+ 9273 20
+ 9332 0
= 9333 119
imp 9334 83
all 9335
imp 9336 83
imp 92 9337
imp 9331 9338
all 9339
all 9340
spec 128 8582 262
spec 9341 439 9342
spec 9326 228 9343
spec 9313 8 9344
= 9303 5718
imp 9346 83
all 9347
imp 9348 83
imp 8372 9349
imp 5712 9350
spec 5738 96 5755
spec 9351 20 9352
mp 5707 9353 5834
= 96 20
imp 286 8372
spec 94 96 262
spec 9356 20 9357
subst 5840 20 96 262 5842
mp 9355 9358 9359
mp 116 9354 9360
mp 9302 9345 9361
spec 8474 8 8475
subst 5851 8 228 262 5853
mp 4656 9363 9364
mp 9297 9362 9365
mp 9248 9293 9366
mp 5185 9367 262
mp 9200 9243 9368
mp 5201 5203 9369
intro 9370
mp 5186 5194 9371
mp 344 9194 9372
intro 9373
intro 9374
intro 9375
intro 9376
gen 9377
gen 9378
gen 9379
gen 9380
gen 9381
gen 9382
spec 8572 230 9383
spec 8565 207 9384
spec 8556 96 9385
spec 8548 20 9386
spec 8541 8 9387
spec 8534 0 9388
mp 266 9389 262
mp 264 9390 262
mp 235 9391 262
mp 259 9392 262
intro 9393
= 10 268
imp 9395 83
all 9396
imp 9397 83
= 5654 230
imp 9399 83
all 9400
imp 9401 83
imp 9398 9402
imp 5887 9403
imp 5886 9404
= 10 280
imp 9406 83
all 9407
imp 9408 83
= 28 268
imp 9410 83
all 9411
imp 9412 83
imp 9409 9413
imp 5901 9414
imp 5900 9415
all 9416
= 10 293
imp 9418 83
all 9419
imp 9420 83
imp 9421 5952
imp 5917 9422
imp 5916 9423
all 9424
all 9425
= 10 111
imp 9427 83
all 9428
imp 9429 83
imp 9430 5952
imp 5934 9431
imp 5933 9432
all 9433
all 9434
all 9435
imp 5942 9431
imp 5941 9437
all 9438
all 9439
all 9440
all 9441
imp 5926 83
spec 5192 8 5193
s 5973
+ 9445 0
= 9446 5973
imp 9447 83
all 9448
imp 9449 83
spec 143 6024 262
+ 5958 9
+ 9452 242
+ 9453 0
= 9454 5973
imp 9455 83
all 9456
imp 9457 83
= 9446 9453
imp 9459 83
all 9460
imp 9461 83
s 5990
+ 9463 0
+ 5983 130
+ 9465 228
= 9464 9466
imp 9467 83
all 9468
imp 9469 83
+ 9466 0
= 9471 8
imp 9472 83
all 9473
imp 9474 83
= 9464 8
imp 9476 83
all 9477
imp 9478 83
imp 9475 9479
imp 9470 9480
+ 6203 111
s 9482
+ 9483 0
= 9484 20
imp 9485 83
all 9486
imp 9487 83
= 9484 8
imp 9489 83
all 9490
imp 9491 83
imp 92 9492
imp 9488 9493
all 9494
+ 5967 147
+ 9496 130
s 6024
spec 109 9498 262
spec 9495 9497 9499
spec 9481 6024 9500
+ 9498 1
= 9502 9497
spec 9460 1 262
+ 9445 1
= 9505 0
+ 454 457
+ 453 9507
+ 452 9508
+ 451 9509
+ 55 9510
= 0 9453
= 9453 0
+ 199 6035
+ 451 9514
+ 55 9515
+ 9516 6784
+ 9515 6388
= 9518 9510
+ 473 467
+ 452 9520
+ 9521 4005
= 9522 461
+ 55 9521
+ 9524 6792
+ 55 461
= 9525 9526
imp 9523 9527
imp 607 9528
+ 474 489
+ 453 9530
+ 9531 4013
= 9532 8
+ 55 9531
+ 9534 4076
= 9535 530
imp 9533 9536
imp 607 9537
all 9538
+ 475 515
+ 454 9540
+ 9541 4025
= 9542 8
+ 55 9541
+ 9544 4084
= 9545 217
imp 9543 9546
imp 626 9547
all 9548
all 9549
+ 493 538
+ 455 9551
+ 9552 96
= 9553 8
+ 55 9552
+ 9555 640
= 9556 217
imp 9554 9557
imp 626 9558
all 9559
all 9560
all 9561
spec 656 9515 669
spec 9562 6388 9563
spec 9550 54 9564
spec 9539 9510 9565
spec 9529 0 9566
mp 607 9567 675
+ 9514 6387
= 9569 9509
+ 9520 4004
= 9571 460
+ 55 9520
+ 9573 6431
+ 55 460
= 9574 9575
imp 9572 9576
imp 607 9577
+ 9530 4012
= 9579 8
+ 55 9530
+ 9581 4120
= 9582 530
imp 9580 9583
imp 607 9584
all 9585
+ 9540 4024
= 9587 8
+ 55 9540
+ 9589 4127
= 9590 217
imp 9588 9591
imp 626 9592
all 9593
all 9594
+ 9551 96
= 9596 8
+ 55 9551
+ 9598 640
= 9599 217
imp 9597 9600
imp 626 9601
all 9602
all 9603
all 9604
spec 656 9514 669
spec 9605 6387 9606
spec 9595 54 9607
spec 9586 9509 9608
spec 9578 8 9609
mp 607 9610 675
+ 6035 6386
= 9612 9508
+ 51 467
+ 9614 6464
+ 55 459
= 9615 9616
imp 724 9617
imp 486 9618
= 725 8
+ 51 489
+ 9621 4162
= 9622 530
imp 9620 9623
imp 486 9624
all 9625
+ 51 515
+ 9627 4169
= 9628 217
imp 735 9629
imp 535 9630
all 9631
all 9632
+ 51 538
+ 9634 567
= 9635 217
imp 6136 9636
imp 535 9637
all 9638
all 9639
all 9640
spec 583 6035 596
spec 9641 6386 9642
spec 9633 54 9643
spec 9626 9508 9644
spec 9619 20 9645
mp 486 9646 602
+ 6034 6385
= 9648 9507
+ 6152 6497
+ 55 458
= 9650 9651
imp 770 9652
imp 607 9653
= 771 8
= 775 530
imp 9655 9656
imp 607 9657
all 9658
= 784 217
imp 781 9660
imp 626 9661
all 9662
all 9663
spec 6176 6385 6177
spec 9664 54 9665
spec 9659 9507 9666
spec 9654 96 9667
mp 607 9668 675
spec 823 111 846
mp 607 9670 675
mp 816 9671 859
mp 9649 9669 9672
mp 9613 9647 9673
mp 9570 9611 9674
mp 9519 9568 9675
= 9496 9516
+ 451 9521
= 9452 9678
+ 9678 0
= 9453 9680
imp 5358 9681
imp 9679 9682
= 9465 8
= 9466 11
imp 4275 9685
imp 9684 9686
all 9687
+ 6006 242
= 9689 8
+ 9689 20
= 9691 11
imp 187 9692
imp 9690 9693
all 9694
all 9695
spec 194 9496 262
spec 9696 130 9697
spec 9688 9516 9698
spec 9683 6784 9699
= 9452 0
+ 55 6551
+ 7718 9702
+ 7496 6551
= 9704 9515
+ 7502 479
= 9706 9521
+ 55 479
+ 7724 9708
= 9709 9524
imp 9707 9710
imp 486 9711
+ 7511 497
= 9713 8
+ 7731 4354
= 9715 530
imp 9714 9716
imp 486 9717
all 9718
+ 7521 523
= 9720 8
+ 7739 4361
= 9722 217
imp 9721 9723
imp 535 9724
all 9725
all 9726
spec 7753 6551 7754
spec 9727 54 9728
spec 9719 9515 9729
spec 9712 0 9730
mp 486 9731 602
+ 7495 6550
= 9733 9514
+ 7501 478
= 9735 9520
+ 7554 6594
= 9737 9573
imp 9736 9738
imp 607 9739
+ 7510 496
= 9741 8
+ 7561 682
= 9743 530
imp 9742 9744
imp 607 9745
all 9746
+ 7520 522
= 9748 8
+ 7569 691
= 9750 217
imp 9749 9751
imp 626 9752
all 9753
all 9754
spec 7585 6550 7586
spec 9755 54 9756
spec 9747 9514 9757
spec 9740 8 9758
mp 607 9759 675
+ 7316 6386
= 9761 6035
+ 7323 477
= 9763 467
+ 7596 6627
= 9765 9614
imp 9764 9766
imp 909 9767
+ 7333 495
= 9769 8
+ 7603 728
= 9771 935
imp 9770 9772
imp 909 9773
all 9774
+ 7344 521
= 9776 8
+ 7611 737
= 9778 217
imp 9777 9779
imp 940 9780
all 9781
all 9782
spec 7809 6386 7810
spec 9783 1 9784
spec 9775 6035 9785
spec 9768 20 9786
mp 909 9787 982
+ 7441 6497
= 9789 6152
imp 4201 9790
imp 607 9791
+ 7447 774
= 9793 530
imp 6502 9794
imp 607 9795
all 9796
+ 7453 783
= 9798 217
imp 4209 9799
imp 626 9800
all 9801
all 9802
spec 7664 6385 7665
spec 9803 54 9804
spec 9797 6034 9805
spec 9792 96 9806
mp 607 9807 675
mp 6495 9808 6529
mp 9762 9788 9809
mp 9734 9760 9810
mp 9705 9732 9811
= 147 9702
= 9452 7822
imp 870 9814
imp 7821 9815
= 9465 11
imp 876 9817
imp 7826 9818
all 9819
spec 7837 147 7838
spec 9820 7718 9821
spec 9816 9702 9822
mp 7819 9823 8275
+ 6552 6786
+ 6551 6785
= 9826 6551
+ 6561 6793
= 9828 9708
imp 2973 9829
imp 486 9830
= 2974 8
= 4697 530
imp 9832 9833
imp 486 9834
all 9835
= 4701 217
imp 2982 9837
imp 535 9838
all 9839
all 9840
spec 7362 6785 7363
spec 9841 54 9842
spec 9836 6551 9843
spec 9831 0 9844
mp 486 9845 602
+ 6550 6045
= 9847 6550
+ 6594 6832
= 9849 6594
imp 3004 9850
imp 909 9851
= 3005 8
= 3007 935
imp 9853 9854
imp 909 9855
all 9856
= 3013 217
imp 3012 9858
imp 940 9859
all 9860
all 9861
spec 6618 6045 6619
spec 9862 1 9863
spec 9857 6550 9864
spec 9852 8 9865
mp 909 9866 982
+ 6627 6120
= 9868 6627
imp 3032 9869
imp 909 9870
= 3035 935
imp 6873 9872
imp 909 9873
all 9874
= 3041 217
imp 3040 9876
imp 940 9877
all 9878
all 9879
spec 6651 6044 6652
spec 9880 1 9881
spec 9875 6386 9882
spec 9871 20 9883
mp 909 9884 982
mp 6868 9885 6922
mp 9848 9867 9886
mp 9827 9846 9887
= 2925 6699
imp 88 9889
imp 2243 9890
spec 2237 6552 3088
spec 9891 6786 9892
mp 6698 9893 6718
mp 6926 9894 7132
subst 2926 9825 9702 9888 9895
subst 870 196 9702 9896 3127
mp 9813 9824 9897
subst 9701 9703 9516 9812 9898
mp 9677 9700 9899
mp 6927 9900 7091
subst 9513 9517 9511 9676 9901
refl 9497
law 9903
subst 9512 9497 9511 9902 9904
+ 9511 7226
+ 9510 6785
= 9907 9510
+ 9526 7230
= 9909 9526
imp 3196 9910
imp 607 9911
= 3197 8
= 3199 530
imp 9913 9914
imp 607 9915
all 9916
= 3206 217
imp 3204 9918
imp 626 9919
all 9920
all 9921
+ 3162 96
= 9923 8
+ 3213 640
= 9925 217
imp 9924 9926
imp 626 9927
all 9928
all 9929
all 9930
spec 656 9510 669
spec 9931 6785 9932
spec 9922 54 9933
spec 9917 9510 9934
spec 9912 0 9935
mp 607 9936 675
+ 9509 6045
= 9938 9509
+ 9575 6832
= 9940 9575
imp 3237 9941
imp 607 9942
= 3238 8
= 3240 530
imp 9944 9945
imp 607 9946
all 9947
= 3247 217
imp 3245 9949
imp 626 9950
all 9951
all 9952
+ 3161 96
= 9954 8
+ 3254 640
= 9956 217
imp 9955 9957
imp 626 9958
all 9959
all 9960
all 9961
spec 656 9509 669
spec 9962 6045 9963
spec 9953 54 9964
spec 9948 9509 9965
spec 9943 8 9966
mp 607 9967 675
+ 9508 6044
= 9969 9508
+ 9616 6120
= 9971 9616
imp 3278 9972
imp 607 9973
= 3279 8
= 3281 530
imp 9975 9976
imp 607 9977
all 9978
= 3288 217
imp 3286 9980
imp 626 9981
all 9982
all 9983
+ 3160 96
= 9985 8
+ 3295 640
= 9987 217
imp 9986 9988
imp 626 9989
all 9990
all 9991
all 9992
spec 656 9508 669
spec 9993 6044 9994
spec 9984 54 9995
spec 9979 9508 9996
spec 9974 20 9997
mp 607 9998 675
+ 9507 6043
= 10000 9507
+ 9651 6153
= 10002 9651
imp 3319 10003
imp 607 10004
= 3320 8
= 3322 530
imp 10006 10007
imp 607 10008
all 10009
= 3329 217
imp 3327 10011
imp 626 10012
all 10013
all 10014
+ 3159 96
= 10016 8
+ 3336 640
= 10018 217
imp 10017 10019
imp 626 10020
all 10021
all 10022
all 10023
spec 656 9507 669
spec 10024 6043 10025
spec 10015 54 10026
spec 10010 9507 10027
spec 10005 96 10028
mp 607 10029 675
spec 3364 111 3387
mp 607 10031 675
mp 3360 10032 3390
mp 10001 10030 10033
mp 9970 9999 10034
mp 9939 9968 10035
mp 9908 9937 10036
= 9498 9511
= 9445 462
+ 462 0
= 9505 10040
imp 3401 10041
imp 10039 10042
= 9463 8
+ 9463 1
= 10045 11
imp 3401 10046
imp 10044 10047
all 10048
= 9483 8
+ 9483 20
= 10051 11
imp 187 10052
imp 10050 10053
all 10054
all 10055
spec 194 9498 262
spec 10056 1 10057
spec 10049 9511 10058
spec 10043 7226 10059
= 9445 0
+ 54 6024
+ 54 5973
= 10063 0
+ 6552 6038
+ 6551 6037
= 10066 9510
+ 6561 6054
= 10068 9526
imp 3461 10069
imp 486 10070
= 3462 8
= 3464 530
imp 10072 10073
imp 486 10074
all 10075
= 3470 217
imp 3469 10077
imp 535 10078
all 10079
all 10080
spec 7362 6037 7363
spec 10081 54 10082
spec 10076 9510 10083
spec 10071 0 10084
mp 486 10085 602
+ 6550 6036
= 10087 9509
+ 6594 6088
= 10089 9575
imp 3497 10090
imp 486 10091
= 3498 8
= 3500 530
imp 10093 10094
imp 486 10095
all 10096
= 3506 217
imp 3505 10098
imp 535 10099
all 10100
all 10101
spec 7401 6036 7402
spec 10102 54 10103
spec 10097 9509 10104
spec 10092 8 10105
mp 486 10106 602
+ 6386 6035
= 10108 9508
+ 6627 6119
= 10110 9616
imp 3533 10111
imp 486 10112
= 3534 8
= 3536 530
imp 10114 10115
imp 486 10116
all 10117
= 3542 217
imp 3541 10119
imp 535 10120
all 10121
all 10122
spec 7012 6035 7013
spec 10123 54 10124
spec 10118 9508 10125
spec 10113 20 10126
mp 486 10127 602
+ 6385 6034
= 10129 9507
+ 6497 6152
= 10131 9651
imp 3569 10132
imp 486 10133
= 3570 8
= 3572 530
imp 10135 10136
imp 486 10137
all 10138
= 3578 217
imp 3577 10140
imp 535 10141
all 10142
all 10143
spec 7466 6034 7467
spec 10144 54 10145
spec 10139 9507 10146
spec 10134 96 10147
mp 486 10148 602
spec 3601 111 3614
mp 486 10150 602
mp 3597 10151 3622
mp 10130 10149 10152
mp 10109 10128 10153
mp 10088 10107 10154
mp 10067 10086 10155
= 6024 6038
= 10063 6699
imp 6040 10158
imp 2243 10159
= 5990 0
+ 54 5990
= 10162 11
imp 10161 10163
imp 2226 10164
all 10165
spec 2238 6024 2239
spec 10166 6552 10167
spec 10160 6038 10168
mp 6698 10169 6718
mp 10157 10170 7222
subst 10064 10065 9511 10156 10171
spec 197 6024 262
subst 10061 10062 9511 10172 10173
mp 10038 10060 10174
mp 7288 10175 8300
subst 9506 9906 9511 10037 10176
subst 9506 9511 9497 9905 10177
mp 9503 9504 10178
intro 10179
mp 9462 9501 10180
+ 9452 0
= 10182 5972
imp 10183 83
all 10184
imp 10185 83
+ 9465 0
= 10187 5989
imp 10188 83
all 10189
imp 10190 83
+ 5989 8
= 9471 10192
imp 10193 83
all 10194
imp 10195 83
imp 5190 10196
imp 10191 10197
+ 9689 0
= 10199 6203
imp 10200 83
all 10201
imp 10202 83
+ 9691 0
+ 6203 8
= 10204 10205
imp 10206 83
all 10207
imp 10208 83
imp 92 10209
imp 10203 10210
all 10211
+ 279 268
+ 10213 228
+ 10214 0
= 10215 96
imp 10216 83
all 10217
imp 10218 83
+ 10214 20
+ 10220 0
= 10221 119
imp 10222 83
all 10223
imp 10224 83
imp 92 10225
imp 10219 10226
all 10227
all 10228
spec 128 9496 262
spec 10229 6023 10230
spec 10212 130 10231
spec 10198 8 10232
+ 5958 0
= 10234 5971
imp 10235 83
all 10236
imp 10237 83
+ 5983 0
= 10239 5988
imp 10240 83
all 10241
imp 10242 83
+ 5988 8
= 10187 10244
imp 10245 83
all 10246
imp 10247 83
imp 166 10248
imp 10243 10249
+ 6006 0
= 10251 6202
imp 10252 83
all 10253
imp 10254 83
+ 7832 0
+ 6202 8
= 10256 10257
imp 10258 83
all 10259
imp 10260 83
imp 92 10261
imp 10255 10262
all 10263
+ 10213 0
= 10265 96
imp 10266 83
all 10267
imp 10268 83
+ 10213 20
+ 10270 0
= 10271 119
imp 10272 83
all 10273
imp 10274 83
imp 92 10275
imp 10269 10276
all 10277
all 10278
spec 128 5967 262
spec 10279 6022 10280
spec 10264 147 10281
spec 10250 96 10282
= 253 5932
imp 10284 83
all 10285
imp 10286 83
= 8426 258
imp 10288 83
all 10289
imp 10290 83
+ 265 0
= 10292 245
imp 10293 83
all 10294
imp 10295 83
+ 245 8
= 10239 10297
imp 10298 83
all 10299
imp 10300 83
imp 5658 10301
imp 10296 10302
+ 267 0
= 10304 263
imp 10305 83
all 10306
imp 10307 83
+ 8021 0
+ 263 8
= 10309 10310
imp 10311 83
all 10312
imp 10313 83
imp 92 10314
imp 10308 10315
all 10316
+ 279 0
= 10318 96
imp 10319 83
all 10320
imp 10321 83
+ 279 20
+ 10323 0
= 10324 119
imp 10325 83
all 10326
imp 10327 83
imp 92 10328
imp 10322 10329
all 10330
all 10331
spec 128 5932 262
spec 10332 228 10333
spec 10317 111 10334
spec 10303 131 10335
= 10292 8
imp 10337 83
all 10338
imp 10339 83
imp 6542 10340
spec 94 5932 262
spec 10341 228 10342
mp 5941 10343 262
mp 10291 10336 10344
= 111 131
spec 5848 131 5849
= 0 5932
refl 131
law 10349
subst 10348 131 111 262 10350
mp 10346 10347 10351
mp 10287 10345 10352
mp 10238 10283 10353
mp 9430 10354 262
mp 10186 10233 10355
mp 5926 10356 262
mp 9458 10181 10357
mp 9450 9451 10358
intro 10359
mp 9443 9444 10360
intro 10361
intro 10362
intro 10363
gen 10364
gen 10365
gen 10366
gen 10367
gen 10368
spec 9442 230 10369
spec 9436 206 10370
spec 9426 207 10371
spec 9417 111 10372
spec 9405 96 10373
mp 5885 10374 262
mp 266 10375 262
mp 234 10376 262
mp 257 262 10377
mp 259 9394 10378
intro 10379
mp 234 262 262
mp 235 10380 10381
mp 187 262 10382
intro 10383
mp 261 8529 10384
intro 10385
dne 10386
intro 10387
imp 260 83
imp 252 10389
mp 260 262 262
intro 10391
intro 10392
mp 10390 262 10393
intro 10394
dne 10395
mp 260 10388 10396
intro 10397
mp 252 262 262
intro 10399
intro 10400
mp 10390 262 10401
intro 10402
dne 10403
mp 252 10398 10404
intro 10405
imp 244 83
imp 236 10407
mp 244 262 262
intro 10409
intro 10410
mp 10408 262 10411
intro 10412
dne 10413
mp 244 10406 10414
intro 10415
mp 236 262 262
intro 10417
intro 10418
mp 10408 262 10419
intro 10420
dne 10421
mp 236 10416 10422
intro 10423
intro 10424
intro 10425
intro 10426
intro 10427
gen 10428
gen 10429
gen 10430
gen 10431
gen 10432
gen 10433
gen 10434
gen 10435
intro 10436
* 230 8
+ 10438 207
* 206 8
+ 10440 111
+ 10439 10441
= 10442 0
* 208 0
+ 10444 210
+ 230 206
* 10446 8
+ 207 111
+ 10447 10448
= 10449 0
+ 70 210
* 96 8
+ 10452 10448
+ 10452 0
= 10453 10454
refl 10451
law 10456
subst 10455 210 8 262 10457
+ 64 10448
= 10449 10459
refl 10445
law 10461
subst 10460 208 20 262 10462
subst 10450 10451 217 10458 10463
* 0 207
* 0 206
+ 96 111
+ 10466 10467
+ 10465 10468
= 0 10449
+ 10465 10466
+ 10471 10467
* 8 206
* 8 230
+ 10473 10474
+ 10475 0
+ 10474 0
+ 10473 10477
= 10476 10478
* 20 230
+ 10480 8
+ 10481 0
+ 10480 11
= 10482 10483
all 10484
spec 26 10465 262
spec 10485 10466 10486
spec 10479 10467 10487
+ 10471 210
+ 10475 10448
= 10490 10476
+ 0 207
= 253 10492
spec 18 111 262
spec 10493 96 10494
refl 10489
law 10496
subst 10491 210 10467 10495 10497
+ 0 10448
= 10449 10499
= 10447 0
+ 207 206
* 10502 0
+ 206 230
* 10504 8
= 10505 0
+ 214 212
+ 10440 10438
= 10508 0
+ 10465 212
+ 10473 10438
+ 10473 0
= 10511 10512
* 230 0
* 0 230
= 10514 10515
spec 66 206 262
spec 10516 0 10517
refl 10510
law 10519
subst 10513 212 10466 10518 10520
+ 0 10438
= 10508 10522
= 212 10466
spec 66 207 262
spec 10524 0 10525
refl 10507
law 10527
subst 10523 214 10465 10526 10528
subst 10509 10510 10471 10521 10529
* 10504 0
+ 212 10514
= 10531 10532
* 5103 0
+ 10514 59
= 10534 10535
all 10536
spec 80 207 262
spec 10537 206 10538
spec 10533 0 10539
subst 10506 10507 10471 10530 10540
= 10447 64
+ 0 230
= 237 10543
spec 18 206 262
spec 10544 207 10545
refl 10444
law 10547
subst 10542 208 10502 10546 10548
subst 10501 10503 10471 10541 10549
subst 10500 10444 10471 10550 10462
subst 10450 10489 10472 10498 10551
subst 10450 10472 10469 10488 10552
subst 10470 10445 10469 10553 10462
+ 10466 111
+ 10465 96
+ 10555 10556
+ 10474 207
+ 10473 111
+ 10558 10559
= 10560 0
+ 10465 10467
+ 10466 10562
+ 10474 10512
= 10564 10478
* 20 268
+ 10566 11
+ 10566 0
+ 8 10568
= 10567 10569
all 10570
spec 37 10466 262
spec 10571 10465 10572
spec 10565 10467 10573
+ 111 10556
+ 10466 10575
+ 207 10559
+ 10474 10577
= 10578 10477
= 10577 0
+ 10465 210
+ 10473 10448
= 10582 10512
refl 10581
law 10584
subst 10583 210 10467 10495 10585
+ 207 10512
+ 10473 253
= 10587 10588
+ 206 11
+ 8 5654
= 10590 10591
all 10592
spec 37 111 262
spec 10593 10465 10594
spec 10589 96 10595
subst 10580 10581 10562 10586 10596
refl 10576
law 10598
subst 10579 10575 10562 10597 10599
+ 10558 0
+ 10474 253
= 10601 10602
+ 10566 8
+ 10604 0
= 10605 10567
all 10606
spec 26 10466 262
spec 10607 111 10608
spec 10603 10556 10609
subst 10561 10576 10563 10600 10610
subst 10561 10563 10469 10574 10611
+ 10555 215
+ 10558 10441
= 10614 10601
+ 0 111
= 10441 10616
refl 215
law 10618
subst 10617 214 10465 10526 10619
refl 10613
law 10621
subst 10615 215 10556 10620 10622
+ 0 10441
= 10442 10624
= 10439 10492
refl 213
law 10627
subst 10626 212 10466 10518 10628
refl 216
law 10630
subst 10625 213 10555 10629 10631
subst 10443 10613 10557 10623 10632
subst 10443 10557 10469 10612 10633
subst 10443 10469 10445 10554 10634
subst 10443 10445 217 10464 10635
intro 10636
intro 10637
gen 10638
gen 10639
gen 10640
gen 10641
gen 10642
gen 10643
gen 10644
mp 227 10437 10645
intro 10646
+ 473 8
= 0 10648
= 10648 0
spec 6 0 262
= 10648 16
refl 200
law 10653
subst 10652 199 1 2373 10654
subst 10650 5 0 10651 10655
subst 10649 200 0 10656 10654
subst 187 0 200 10657 262
intro 10658
gen 10659
gen 10660
gen 10661
mp 205 10647 10662
intro 10663
spec 18 0 262
spec 17 54 10665
+ 8 54
= 0 10667
= 10667 0
s 2
s 2881
= 10671 147
refl 10670
law 10673
subst 10672 2 0 3096 10674
addS 0 1
law 10676
subst 10669 10670 147 10675 10677
refl 3618
law 10679
subst 10668 3618 147 10678 10680
subst 870 3618 196 10666 10681
gen 10682
mp 198 10664 10683
intro 10684
= 210 0
+ 8 20
+ 20 96
= 10688 28
refl 10687
law 10690
subst 10689 20 0 262 10691
+ 0 96
= 210 10693
refl 188
law 10695
subst 10694 96 8 262 10696
subst 10686 10687 11 10692 10697
intro 10698
intro 10699
gen 10700
gen 10701
gen 10702
gen 10703
mp 195 10685 10704
intro 10705
imp 158 83
spec 180 0 262
spec 179 8 10708
mp 10707 10709 262
mp 166 262 10710
intro 10711
dne 10712
intro 10713
gen 10714
gen 10715
mp 185 10706 10716
intro 10717
= 0 8
imp 10719 83
spec 169 0 262
spec 168 8 10721
imp 5954 344
spec 160 8 262
spec 10723 0 10724
mp 154 10725 262
mp 158 10722 10726
spec 5169 0 5170
refl 0
law 10729
subst 10719 0 8 262 10730
mp 88 10728 10731
mp 92 262 10732
intro 10733
mp 10720 10727 10734
intro 10735
gen 10736
gen 10737
mp 181 10718 10738
intro 10739
= 131 20
imp 10741 83
all 10742
imp 10743 83
spec 143 8 262
imp 92 5185
imp 5926 10746
= 229 20
imp 10748 83
all 10749
imp 10750 83
imp 92 5190
imp 10751 10752
all 10753
spec 109 9 262
spec 10754 0 10755
spec 10747 8 10756
imp 187 83
imp 10758 5185
imp 105 10759
spec 169 8 262
spec 10760 0 10761
mp 92 10762 262
mp 162 10763 262
mp 166 10757 10764
mp 158 10765 262
mp 10744 10745 10766
intro 10767
dne 10768
intro 10769
intro 10770
gen 10771
gen 10772
mp 174 10740 10773
intro 10774
spec 152 0 262
mp 146 10776 262
spec 5700 0 262
+ 228 8
= 10779 0
= 0 117
refl 119
law 10782
subst 10781 119 20 262 10783
subst 5840 20 119 10784 5842
= 10779 112
subst 5851 8 147 262 5853
+ 54 10693
+ 96 147
+ 111 9
= 0 10790
= 10790 0
+ 96 196
+ 111 2925
= 10794 0
+ 54 97
+ 111 8
+ 54 10797
= 10798 196
= 112 10616
spec 18 96 262
spec 10800 0 10801
refl 10796
law 10803
subst 10799 97 10693 10802 10804
+ 111 196
+ 54 112
= 10806 10807
+ 207 11
+ 8 253
= 10809 10810
all 10811
spec 37 96 262
spec 10812 54 10813
spec 10808 0 10814
subst 10795 10796 10788 10805 10815
= 10790 112
refl 10789
law 10818
subst 10817 147 196 10682 10819
subst 10792 10793 10788 10816 10820
subst 10791 10789 10788 10821 10819
+ 1633 0
+ 1985 8
= 10824 0
+ 1985 0
= 10826 10807
+ 2925 0
+ 54 11
= 10828 10829
all 10830
spec 26 54 262
spec 10831 96 10832
spec 10827 0 10833
subst 10825 10796 10788 10805 10834
= 10779 16
+ 96 54
spec 10800 54 10801
+ 111 54
= 0 10839
= 10839 0
s 2424
s 2331
= 10843 147
refl 10842
law 10845
subst 10844 2424 96 2426 10846
addS 96 1
law 10848
subst 10841 10842 242 10847 10849
refl 10837
law 10851
subst 10840 10837 242 10850 10852
subst 4275 10837 1633 10838 10853
refl 5181
law 10855
subst 10836 242 1633 10854 10856
subst 10780 10823 10788 10835 10857
subst 10780 10788 10789 10822 10858
subst 10786 147 8 10787 10859
subst 10780 119 20 10785 10860
mp 5923 10778 10861
intro 10862
mp 5702 262 10863
intro 10864
gen 10865
mp 150 10777 10866
intro 10867
dne 10868
mp 5926 262 10869
intro 10870
= 96 97
subst 10719 0 1 262 10730
= 0 2424
refl 2818
law 10875
subst 10874 2818 20 2820 10876
subst 10872 1 0 10873 10877
subst 274 28 8 262 10878
mp 40 262 10879
intro 10880
dne 10881
mp 5926 262 10882
intro 10883
mp 146 10871 10884
intro 10885
dne 10886
mp 5926 262 10887
intro 10888
gen 10889
mp 91 262 10890
intro 10891
dne 10892
intro 10893
intro 10894
gen 10895
gen 10896
mp 170 10775 10897
intro 10898
= 11 130
imp 10900 83
all 10901
imp 10902 83
imp 182 10903
all 10904
imp 160 10905
all 10906
imp 86 83
= 11 1
imp 10909 83
all 10910
imp 10911 83
imp 10908 10912
all 10913
ind 160
spec 86 0 262
mp 86 262 10916
intro 10917
dne 10918
intro 10919
gen 10920
mp 10914 10915 10921
= 28 242
imp 10923 83
all 10924
imp 10925 83
= 11 228
imp 10927 83
all 10928
imp 10929 83
spec 137 0 262
spec 136 20 10931
imp 348 83
imp 10933 352
spec 10934 0 262
= 229 9
imp 10936 83
all 10937
imp 10938 83
imp 348 10939
spec 137 20 262
spec 10940 0 10941
mp 105 10942 262
subst 5190 147 8 10787 10943
mp 5926 262 10944
intro 10945
mp 5954 10935 10946
mp 344 10932 10947
subst 10930 147 8 10787 10948
mp 10926 262 10949
intro 10950
gen 10951
mp 150 10777 10952
intro 10953
dne 10954
mp 10903 262 10955
intro 10956
= 11 242
imp 10958 83
all 10959
imp 10960 83
spec 86 9 262
subst 10961 1 0 10873 10962
mp 10903 262 10963
intro 10964
mp 146 10957 10965
intro 10966
dne 10967
intro 10968
gen 10969
intro 10970
gen 10971
mp 10907 10922 10972
mp 161 10899 10973
intro 10974
= 147 1
imp 10976 83
= 9 147
imp 10978 83
all 10979
imp 10980 83
imp 10977 10981
imp 152 10982
all 10983
imp 4903 83
= 1 147
imp 10986 83
all 10987
imp 10988 83
imp 10985 10989
ind 152
mp 4903 262 4909
intro 10992
dne 10993
intro 10994
mp 10990 10991 10995
= 147 147
spec 10979 0 262
refl 147
law 10999
mp 10997 10998 11000
intro 11001
intro 11002
intro 11003
gen 11004
mp 10984 10996 11005
mp 153 10975 11006
intro 11007
nz 0
law 11009
+ 8 147
= 11011 2881
+ 0 9
= 11013 2
= 9 1
imp 11014 11015
+ 0 130
= 11017 16
= 130 8
imp 11018 11019
all 11020
spec 49 147 262
spec 11021 1 11022
spec 11016 8 11023
+ 20 9
= 11025 0
= 0 2818
refl 2881
law 11028
subst 11027 2881 8 2883 11029
subst 4545 8 2881 11030 262
+ 54 16
+ 2233 8
= 11033 0
+ 54 21
= 11035 196
= 28 45
spec 18 8 262
spec 11037 0 11038
refl 10829
law 11040
subst 11036 11 16 11039 11041
+ 2233 0
+ 54 28
= 11043 11044
spec 10831 8 10832
spec 11045 0 11046
subst 11034 10829 11032 11042 11047
= 364 16
spec 11037 54 11038
+ 20 54
= 0 11051
= 11051 0
s 2818
= 11054 147
refl 10671
law 11056
subst 11055 2881 8 2883 11057
addS 8 1
law 11059
subst 11053 10671 9 11058 11060
refl 10667
law 11062
subst 11052 10667 9 11061 11063
subst 876 10667 2925 11050 11064
subst 11049 9 2925 11065 5158
subst 4545 10828 11032 11048 11066
subst 5156 10 11032 11067 5158
+ 8 196
+ 20 2925
= 11070 0
+ 20 196
= 11072 11044
+ 96 11
+ 8 97
= 11074 11075
all 11076
spec 37 8 262
spec 11077 54 11078
spec 11073 0 11079
subst 11071 10829 11032 11042 11080
= 11025 28
refl 11011
law 11083
subst 11082 147 196 10682 11084
subst 11026 11069 11032 11081 11085
subst 11026 11032 10 11068 11086
subst 11026 10 2881 11031 11087
mp 11012 11024 11088
mp 10976 11010 11089
mp 83 262 11090
intro 11091
gen 11092
mp 141 262 11093
intro 11094
dne 11095
intro 11096
gen 11097
mp 144 11008 11098
intro 11099
= 5181 130
imp 11101 83
all 11102
imp 11103 83
spec 11102 0 262
= 5932 147
= 0 119
refl 28
law 11108
subst 11107 28 8 262 11109
subst 5851 8 28 11110 5853
+ 54 45
s 28
s 119
= 0 11114
= 11114 0
+ 45 54
+ 8 96
+ 11118 54
= 11119 0
+ 0 2233
= 11069 10829
spec 37 0 262
spec 36 54 11123
spec 11122 20 11124
+ 0 11051
+ 8 10837
= 11127 11
= 97 10693
spec 18 20 262
spec 11129 54 11130
refl 11126
law 11132
subst 11128 11051 2233 11131 11133
+ 11118 0
= 11135 11075
spec 26 0 262
spec 25 20 11137
spec 11136 54 11138
subst 11120 11126 11121 11134 11139
subst 11120 11121 11112 11125 11140
s 45
= 0 11119
+ 45 1
s 11144
+ 11118 1
s 11146
= 11147 147
add0 45
law 11149
refl 11145
law 11151
subst 11148 11144 45 11150 11152
addS 45 1
law 11154
subst 11120 11145 11142 11153 11155
refl 11117
law 11157
subst 11143 11117 11142 11156 11158
= 11114 147
spec 11129 0 11130
refl 11113
law 11162
subst 11160 28 45 11161 11163
subst 11116 11142 11117 11159 11164
subst 11116 11117 11112 11141 11165
subst 11115 11113 11112 11166 11163
+ 1633 8
= 11168 0
+ 54 119
= 11170 196
refl 11044
law 11172
subst 11171 28 45 11161 11173
= 10823 10796
spec 10831 20 10832
spec 11175 0 11176
subst 11169 11044 11112 11174 11177
= 5932 16
= 0 10837
= 10837 0
= 10842 147
refl 11054
law 11183
subst 11182 2818 20 2820 11184
addS 20 1
law 11186
subst 11181 11054 130 11185 11187
refl 11051
law 11189
subst 11180 11051 130 11188 11190
subst 5358 11051 2233 11131 11191
subst 11179 130 2233 11192 10350
subst 6537 11043 11112 11178 11193
subst 6537 11112 11113 11167 11194
subst 11106 28 8 11111 11195
mp 132 11105 11196
intro 11197
mp 11104 262 11198
intro 11199
gen 11200
mp 91 262 11201
intro 11202
dne 11203
intro 11204
gen 11205
gen 11206
mp 138 11100 11207
intro 11208
+ 207 96
+ 11210 0
= 11211 117
imp 11212 83
all 11213
imp 11214 83
+ 206 111
+ 11216 0
= 11217 11210
imp 11218 83
all 11219
imp 11220 83
+ 11210 11
= 11222 117
spec 11219 11 262
+ 11216 21
= 11225 10693
+ 207 8
= 0 207
+ 206 20
= 0 11229
refl 11227
law 11231
subst 11230 11227 111 262 11232
refl 111
law 11234
subst 11228 111 11227 11233 11235
+ 11229 0
= 11225 11237
= 0 10797
refl 97
law 11240
subst 11239 97 20 262 11241
subst 5840 20 97 11242 5842
= 11225 0
+ 96 207
+ 8 11245
+ 0 11246
+ 11227 97
+ 11229 10797
= 0 11249
= 11249 0
+ 8 207
+ 11252 10693
+ 20 206
+ 8 111
+ 11254 11255
= 11256 0
+ 0 11245
+ 8 11258
spec 11077 0 11078
spec 35 11245 11260
+ 207 10693
+ 8 11262
+ 206 11255
+ 20 11264
= 11265 28
= 11264 0
+ 0 11210
+ 8 11216
= 11269 11
+ 0 206
= 5654 11271
spec 18 207 262
spec 11272 96 11273
refl 11268
law 11275
subst 11270 11210 11245 11274 11276
+ 230 11
+ 8 237
= 11278 11279
all 11280
spec 37 207 262
spec 11281 0 11282
spec 10592 96 11283
subst 11267 11268 11258 11277 11284
refl 11263
law 11286
subst 11266 11262 11258 11285 11287
+ 11254 0
+ 20 5654
= 11289 11290
+ 119 0
= 11292 11074
all 11293
spec 26 8 262
spec 11294 207 11295
spec 11291 10693 11296
subst 11257 11263 11259 11288 11297
subst 11257 11259 11247 11261 11298
+ 11252 97
+ 11254 10797
= 11301 11289
refl 11300
law 11303
subst 11302 97 10693 10802 11304
+ 0 10797
= 11249 11306
spec 11272 8 11273
refl 11248
law 11309
subst 11307 11227 11252 11308 11310
subst 11251 11300 11253 11305 11311
subst 11251 11253 11247 11299 11312
subst 11250 11248 11247 11313 11310
+ 11245 16
+ 111 206
+ 11316 10687
= 11317 0
+ 0 11252
+ 96 11319
+ 8 11254
+ 111 11321
= 11322 0
+ 96 11252
+ 0 11324
+ 111 11254
+ 8 11326
= 11327 11
+ 111 28
+ 20 112
= 11329 11330
spec 10812 8 10813
spec 11331 207 11332
refl 11325
law 11334
subst 11328 11324 11246 11333 11335
+ 111 11
+ 8 112
= 11337 11338
spec 10812 0 10813
spec 11339 11252 11340
subst 11323 11325 11247 11336 11341
+ 207 16
+ 96 11343
+ 206 10687
+ 111 11345
= 11346 112
= 11345 0
+ 0 11227
+ 8 11229
= 11350 11
refl 11349
law 11352
subst 11351 11227 11252 11308 11353
spec 10592 8 11283
subst 11348 11349 11319 11354 11355
refl 11344
law 11357
subst 11347 11343 11319 11356 11358
+ 11316 0
+ 111 5654
= 11360 11361
+ 11227 0
= 11363 10809
all 11364
spec 26 96 262
spec 11365 207 11366
spec 11362 16 11367
subst 11318 11344 11320 11359 11368
subst 11318 11320 11247 11342 11369
+ 11245 11
+ 11316 21
= 11372 11360
refl 11371
law 11374
subst 11373 11 16 11039 11375
+ 0 21
= 11225 11377
refl 11222
law 11379
subst 11378 11210 11245 11274 11380
subst 11244 11371 11315 11376 11381
subst 11244 11315 11247 11370 11382
subst 11244 11247 11248 11314 11383
subst 11238 97 20 11243 11384
subst 11226 11227 111 11236 11385
mp 11223 11224 11386
intro 11387
mp 11221 262 11388
intro 11389
gen 11390
mp 100 262 11391
intro 11392
dne 11393
mp 11215 262 11394
intro 11395
gen 11396
mp 115 262 11397
intro 11398
dne 11399
intro 11400
intro 11401
gen 11402
gen 11403
gen 11404
gen 11405
mp 129 11209 11406
intro 11407
= 112 20
imp 11409 83
all 11410
imp 11411 83
= 253 96
imp 11413 83
all 11414
imp 11415 83
= 11337 20
spec 11414 11 262
+ 207 21
= 11419 0
= 11419 16
= 0 111
+ 207 20
= 0 11423
refl 10797
law 11425
subst 11424 10797 96 262 11426
refl 96
law 11428
subst 11422 96 10797 11427 11429
+ 0 11255
+ 10797 0
+ 11423 8
= 0 11433
= 11433 0
+ 11255 0
+ 20 207
+ 11437 8
= 11438 0
+ 8 10616
spec 35 111 11260
+ 20 11227
= 11442 28
spec 10493 0 10494
refl 11338
law 11445
subst 11443 112 10616 11444 11446
+ 11437 0
+ 20 253
= 11448 11449
spec 11294 111 11295
spec 11450 0 11451
subst 11439 11338 11440 11447 11452
subst 11439 11440 11431 11441 11453
= 11433 16
spec 10493 8 10494
refl 11432
law 11457
subst 11455 10797 11255 11456 11458
subst 11435 11436 11431 11454 11459
subst 11434 11432 11431 11460 11458
+ 111 16
+ 207 10687
= 11463 0
+ 8 11423
= 11465 11
refl 11306
law 11467
subst 11466 10797 11255 11456 11468
spec 10593 0 10594
spec 10811 8 11470
subst 11464 11306 11431 11469 11471
= 11419 253
refl 11337
law 11474
subst 11473 11 16 11039 11475
subst 11420 11462 11431 11472 11476
subst 11420 11431 11432 11461 11477
subst 11421 10797 96 11430 11478
subst 11420 97 20 11243 11479
mp 11417 11418 11480
intro 11481
mp 11416 262 11482
intro 11483
gen 11484
mp 100 262 11485
intro 11486
dne 11487
mp 11412 262 11488
intro 11489
gen 11490
mp 100 262 11491
intro 11492
dne 11493
intro 11494
intro 11495
gen 11496
gen 11497
gen 11498
mp 110 11408 11499
intro 11500
= 2881 0
spec 90 1 262
= 2818 0
subst 11504 8 0 262 2883
mp 11502 11503 11505
intro 11506
intro 11507
gen 11508
gen 11509
mp 95 11501 11510
intro 11511
spec 84 0 262
mp 6 11513 10651
intro 11514
gen 11515
mp 87 11512 11516
intro 11517
* 188 8
= 11519 0
* 0 21
* 8 188
= 11522 0
* 0 20
+ 11524 64
* 8 96
* 8 20
+ 11526 11527
= 11528 0
+ 70 64
+ 10452 11527
= 11531 10454
spec 66 0 262
spec 65 8 11533
refl 11530
law 11535
subst 11532 64 59 11534 11536
+ 0 11527
= 11528 11538
spec 65 20 11533
refl 11525
law 11541
subst 11539 11524 70 11540 11542
subst 11529 11530 77 11537 11543
* 8 97
+ 11526 59
= 11545 11546
spec 74 0 262
spec 73 20 11548
spec 11547 8 11549
subst 11523 11525 77 11544 11550
* 188 0
* 0 188
= 11552 11553
spec 66 21 262
spec 11554 0 11555
subst 11520 11521 77 11551 11556
gen 11557
gen 11558
gen 11559
mp 81 11518 11560
intro 11561
* 20 11011
* 20 147
+ 69 11564
= 11563 11565
imp 72 11566
all 11567
* 8 2
* 8 1
+ 59 11570
= 11569 11571
ind 72
* 20 2881
= 11574 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 11578 11579
* 20 1
= 0 11581
mul0 8
law 11583
refl 11570
law 11585
subst 11582 11570 1 11584 11586
refl 11577
law 11588
subst 11580 1 11570 11587 11589
= 0 11578
add0 59
law 11592
subst 11591 11577 59 11593 11589
subst 11576 11577 11571 11590 11594
= 11574 70
refl 11569
law 11597
subst 11596 2 0 3096 11598
subst 11575 59 11571 11595 11599
mp 11572 11573 11600
* 96 11025
= 11602 0
* 20 12
s 21
* 96 11605
= 11606 0
+ 68 20
* 96 21
+ 11609 96
= 11610 0
+ 71 20
* 96 20
+ 11613 10452
+ 11614 96
= 11615 0
+ 70 20
+ 69 11617
+ 10452 96
+ 11613 11619
+ 11613 0
= 11620 11621
* 96 9
= 0 11623
mulS 20 0
law 11625
refl 11564
law 11627
subst 11624 11564 11617 11626 11628
refl 11618
law 11630
subst 11622 11617 11564 11629 11631
+ 11614 0
+ 11613 10454
= 11633 11634
* 111 96
+ 11636 8
+ 11637 0
+ 11636 11
= 11638 11639
all 11640
spec 26 69 262
spec 11641 70 11642
spec 11635 20 11643
subst 11616 11618 11565 11632 11644
= 11610 10693
refl 11608
law 11647
subst 11646 68 71 262 11648
subst 11611 11612 11565 11645 11649
mulS 20 11
law 11651
subst 11607 11608 11565 11650 11652
* 96 0
= 11602 11654
addS 8 0
law 11656
refl 11563
law 11658
subst 11655 11011 12 11657 11659
subst 11603 11604 11565 11653 11660
intro 11661
gen 11662
mp 11568 11601 11663
gen 11664
gen 11665
mp 75 11562 11666
intro 11667
* 8 147
* 147 8
= 11669 11670
imp 65 11671
all 11672
* 0 1
= 11674 51
ind 65
= 11570 0
= 0 472
refl 51
law 11679
subst 11678 51 1 2395 11680
mul0 0
law 11682
subst 11677 1 51 11681 11683
mp 11675 11676 11684
* 20 9
= 11686 0
+ 59 8
+ 69 20
= 11689 0
+ 64 8
* 9 20
= 0 11692
spec 62 0 262
spec 61 8 11694
refl 11670
law 11696
subst 11693 11670 11691 11695 11697
= 11689 45
refl 11688
law 11700
subst 11699 59 64 262 11701
subst 11690 11691 11670 11698 11702
mulS 8 0
law 11704
subst 11687 11688 11670 11703 11705
intro 11706
gen 11707
mp 11673 11685 11708
gen 11709
mp 67 11668 11710
intro 11711
* 9 147
+ 11669 147
= 11713 11714
imp 61 11715
all 11716
* 147 1
+ 11674 1
= 11718 11719
ind 61
* 9 1
= 11722 0
+ 11570 1
= 0 11724
add0 11674
law 11726
refl 11719
law 11728
subst 11725 11719 11674 11727 11729
= 0 11570
refl 11674
law 11732
subst 11731 11674 1 11683 11733
subst 3401 11674 11719 11730 11734
mul0 147
law 11736
subst 11723 1 11719 11735 11737
mp 11720 11721 11738
* 130 9
= 11740 0
+ 58 9
* 130 8
+ 11743 130
= 11744 0
+ 60 9
+ 69 8
+ 11747 130
= 11748 0
+ 60 8
s 11750
+ 11747 20
s 11752
= 11753 0
+ 11688 0
s 11755
+ 11689 8
s 11757
= 11758 0
+ 11688 147
+ 11689 9
= 11761 11013
= 0 11686
refl 11669
law 11764
subst 11763 11669 11688 11705 11765
refl 11760
law 11767
subst 11762 11688 11669 11766 11768
= 0 11761
addS 11688 0
law 11771
subst 11770 11760 11756 11772 11768
subst 11759 11760 11714 11769 11773
= 11753 147
+ 11747 0
+ 11579 8
= 11776 11777
+ 11613 8
+ 11779 0
+ 11621 8
= 11780 11781
all 11782
spec 32 59 262
spec 11783 0 11784
spec 11778 8 11785
refl 11751
law 11787
subst 11775 11750 11755 11786 11788
subst 11754 11756 11714 11774 11789
addS 60 8
law 11791
subst 11749 11751 11714 11790 11792
= 11744 11017
refl 11742
law 11795
subst 11794 58 60 262 11796
subst 11745 11746 11714 11793 11797
mulS 9 0
law 11799
subst 11741 11742 11714 11798 11800
intro 11801
gen 11802
mp 11717 11739 11803
gen 11804
mp 63 11712 11805
intro 11806
* 54 147
= 11808 147
imp 56 11809
all 11810
* 54 1
= 11812 1
ind 56
mul0 54
law 11815
mp 11813 11814 11816
* 54 9
= 11818 0
+ 451 54
= 11820 0
s 2675
+ 451 1
s 11823
= 11824 0
s 55
s 451
= 11827 147
refl 11826
law 11829
subst 11828 55 0 262 11830
= 11824 147
add0 55
law 11833
refl 11822
law 11835
subst 11832 2675 55 11834 11836
subst 11825 11826 147 11831 11837
addS 55 1
law 11839
subst 11821 11822 147 11838 11840
mulS 54 0
law 11842
subst 11819 1618 147 11841 11843
intro 11844
gen 11845
mp 11811 11817 11846
mp 57 11807 11847
intro 11848
* 1 147
= 11850 1
imp 52 11851
all 11852
* 1 1
= 11854 1
ind 52
mul0 1
law 11857
mp 11855 11856 11858
* 1 9
= 11860 0
+ 472 1
= 11862 0
add0 51
law 11864
subst 11863 51 1 262 11865
mulS 1 0
law 11867
subst 11861 1121 1 11866 11868
intro 11869
gen 11870
mp 11853 11859 11871
mp 53 11849 11872
intro 11873
= 97 28
imp 11875 9355
= 112 11
imp 11877 5847
all 11878
spec 43 20 262
spec 11879 8 11880
spec 11876 0 11881
= 119 0
= 11118 0
spec 17 8 10665
subst 11884 16 11 11885 262
subst 11883 45 11 11886 11161
mp 39 11882 11887
intro 11888
gen 11889
gen 11890
gen 11891
mp 50 11874 11892
intro 11893
+ 20 147
= 11895 11011
imp 11896 40
imp 41 11897
all 11898
= 2881 2
imp 11900 88
ind 41
subst 11504 2 0 3096 262
subst 187 2881 0 11903 11030
intro 11904
mp 11901 11902 11905
= 11113 12
inj 28 11
law 11908
+ 96 9
= 11910 0
subst 11911 11011 12 11657 262
= 0 11910
addS 20 0
law 11914
refl 11895
law 11916
subst 11913 11895 11113 11915 11917
subst 11116 11895 12 11912 11918
mp 11907 11909 11919
mp 39 262 11920
intro 11921
intro 11922
gen 11923
mp 11899 11906 11924
gen 11925
gen 11926
mp 44 11894 11927
intro 11928
+ 96 21
= 11930 0
+ 188 8
= 11932 0
+ 10687 0
+ 10688 0
+ 20 97
= 11935 11936
spec 11294 20 11295
spec 11937 0 11938
= 11932 16
spec 11129 8 11130
refl 22
law 11942
subst 11940 21 10687 11941 11943
subst 11933 11934 34 11939 11944
= 0 11932
+ 188 0
+ 96 28
= 11947 11948
= 11432 11337
all 11950
spec 26 20 262
spec 11951 8 11952
spec 11949 0 11953
subst 11946 22 23 11954 11943
subst 11931 22 34 11945 11955
gen 11956
gen 11957
gen 11958
mp 38 11929 11959
intro 11960
+ 20 16
+ 119 20
= 0 11963
spec 11951 0 11952
spec 11293 8 11965
refl 29
law 11967
subst 11964 29 11962 11966 11968
= 11930 97
refl 23
law 11971
subst 11970 11 16 11039 11972
subst 11931 11962 29 11969 11973
subst 11933 23 29 11974 11954
gen 11975
gen 11976
gen 11977
mp 33 11961 11978
intro 11979
+ 21 147
+ 20 11011
= 11981 11982
imp 24 11983
all 11984
+ 11 1
+ 8 2
= 11986 11987
ind 24
+ 21 1
= 11990 0
= 21 28
= 0 2881
refl 2
law 11994
subst 11993 2 0 3096 11995
refl 11
law 11997
subst 11992 0 2 11996 11998
add0 11
law 12000
subst 11991 11 11987 11999 12001
mp 11988 11989 12002
+ 188 9
= 12004 0
s 22
s 11932
= 12007 0
s 23
s 11930
= 12010 0
+ 20 12
+ 96 11605
= 12013 97
= 0 11025
subst 12015 11011 12 11657 11084
refl 12012
law 12017
subst 12014 12 11011 12016 12018
= 0 12013
addS 20 11
law 12021
subst 12020 12012 12009 12022 12018
subst 12011 12012 11982 12019 12023
= 12007 147
refl 12006
law 12026
subst 12025 22 23 262 12027
subst 12008 12009 11982 12024 12028
addS 21 0
law 12030
subst 12005 12006 11982 12029 12031
intro 12032
gen 12033
mp 11985 12003 12034
gen 12035
gen 12036
mp 27 11980 12037
intro 12038
+ 147 8
= 11011 12040
imp 17 12041
all 12042
= 2 5
ind 17
= 0 2875
refl 5
law 12047
subst 12046 5 0 10651 12048
subst 11502 0 5 12049 3096
mp 12044 12045 12050
= 11605 0
s 16
+ 9 20
= 0 12054
spec 14 0 262
spec 13 8 12056
refl 12040
law 12058
subst 12055 12040 12053 12057 12059
= 11605 147
refl 12
law 12062
subst 12061 11 16 262 12063
subst 12052 12053 12040 12060 12064
subst 11026 12 12040 12065 11657
intro 12066
gen 12067
mp 12043 12051 12068
gen 12069
mp 19 12039 12070
intro 12071
+ 9 147
s 11011
= 12073 12074
imp 13 12075
all 12076
+ 147 1
= 12078 10670
ind 13
+ 9 1
= 12081 0
subst 10978 0 2 11996 11000
add0 147
law 12084
subst 12082 147 10670 12083 12085
mp 12079 12080 12086
+ 130 9
= 12088 0
s 10
s 364
= 12091 0
s 12
s 11605
= 12094 147
refl 12093
law 12096
subst 12095 12 11011 12016 12097
= 12091 147
refl 12090
law 12100
subst 12099 10 12 262 12101
subst 12092 12093 12074 12098 12102
addS 9 0
law 12104
subst 12089 12090 12074 12103 12105
intro 12106
gen 12107
mp 12077 12087 12108
gen 12109
mp 15 12072 12110
intro 12111
+ 1 147
= 12113 147
imp 6 12114
all 12115
ind 6
mp 909 12117 2339
+ 1 9
= 12119 0
s 5
s 2875
= 12122 147
refl 12121
law 12124
subst 12123 5 0 262 12125
addS 1 0
law 12127
subst 12120 12121 147 12126 12128
intro 12129
gen 12130
mp 12116 12118 12131
mp 7 12112 12132
intro 12133
gen 3096
mp 4 12134 12135"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → ((((Nat.succ n2) + n4) = n0) → ((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n1) → False)) → False) → (n5 = n4)) → ((((∀ n8 : Nat, (((n1 + n8) = n4) → False)) → False) → (n5 = (Nat.succ n4))) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n3) → False)) → False) → (n6 = n2)) → ((((∀ n8 : Nat, (((n3 + n8) = n2) → False)) → False) → (n6 = (Nat.succ n2))) → False)) → False) → ((((Nat.succ n6) + n7) = (Nat.succ n0)) → (n5 = n7)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → ((((Nat.succ n2) + n4) = n0) → ((((∃ n8 : Nat, (((Nat.succ n4) + n8) = n1)) → (n5 = n4)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n4)) → (n5 = (Nat.succ n4)))) → ((((∃ n8 : Nat, (((Nat.succ n2) + n8) = n3)) → (n6 = n2)) ∧ ((∃ n8 : Nat, ((n3 + n8) = n2)) → (n6 = (Nat.succ n2)))) → ((((Nat.succ n6) + n7) = (Nat.succ n0)) → (n5 = n7)))))))))))))) :=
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
