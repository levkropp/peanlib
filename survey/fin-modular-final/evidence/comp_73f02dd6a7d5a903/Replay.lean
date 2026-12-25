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
  peanis_table% "v n3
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
v n2
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
s 11
= 10 19
imp 18 20
imp 21 6
imp 13 22
imp 23 6
s 4
+ 25 2
= 26 11
imp 27 6
all 28
imp 29 6
z
s 31
+ 2 32
= 33 10
imp 30 34
+ 11 2
= 36 4
imp 37 6
all 38
imp 39 6
= 2 10
imp 40 41
imp 42 6
imp 35 43
imp 44 6
= 2 11
imp 45 46
imp 24 47
all 48
all 49
all 50
all 51"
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
s 96
+ 228 0
= 229 111
imp 230 83
all 231
imp 232 83
= 8 20
imp 233 234
= 8 130
imp 116 236
s 111
+ 238 0
= 239 20
imp 240 83
all 241
imp 242 83
+ 0 54
= 244 8
imp 243 245
= 28 111
imp 247 83
all 248
imp 249 83
= 0 8
imp 250 251
imp 233 83
= 0 20
hyp
= 20 228
= 244 20
= 0 96
imp 257 258
imp 256 259
= 8 238
= 0 111
imp 245 262
imp 261 263
all 264
imp 245 254
imp 236 266
all 267
all 268
= 11 96
imp 270 83
all 271
imp 272 83
spec 173 0 255
spec 172 20 274
= 229 8
imp 276 83
all 277
imp 278 83
imp 279 83
= 239 8
imp 281 83
all 282
imp 283 83
imp 284 83
= 11 111
imp 286 83
all 287
imp 288 83
imp 285 289
spec 184 20 255
spec 290 0 291
+ 228 20
+ 293 8
s 294
+ 295 0
= 296 294
imp 297 83
all 298
imp 299 83
+ 130 8
+ 301 0
spec 143 302 255
+ 8 54
+ 20 304
+ 305 228
+ 306 0
= 307 294
imp 308 83
all 309
imp 310 83
= 296 306
imp 312 83
all 313
imp 314 83
+ 238 96
+ 316 20
s 317
+ 318 0
+ 20 54
+ 96 320
+ 321 238
= 319 322
imp 323 83
all 324
imp 325 83
+ 322 0
= 327 8
imp 328 83
all 329
imp 330 83
= 319 8
imp 332 83
all 333
imp 334 83
imp 331 335
imp 326 336
s 207
+ 338 111
+ 339 96
s 340
+ 341 0
= 342 20
imp 343 83
all 344
imp 345 83
= 342 8
imp 347 83
all 348
imp 349 83
imp 92 350
imp 346 351
all 352
+ 8 244
+ 354 130
s 302
spec 109 356 255
spec 353 355 357
spec 337 302 358
+ 356 1
= 360 355
spec 313 1 255
+ 295 1
= 363 0
* 54 8
* 54 20
s 54
+ 366 367
+ 365 368
+ 55 369
= 0 306
= 306 0
+ 199 54
+ 365 373
+ 55 374
* 1 8
+ 366 54
+ 376 377
+ 51 378
+ 375 379
+ 374 378
= 381 369
+ 54 1
= 383 54
* 1 96
+ 385 54
+ 366 386
* 54 96
+ 388 54
+ 199 389
+ 387 390
+ 388 367
+ 366 392
= 391 393
+ 55 387
+ 51 390
+ 395 396
+ 55 393
= 397 398
imp 394 399
imp 384 400
* 1 111
+ 402 54
+ 388 403
* 54 111
+ 405 54
+ 385 406
+ 404 407
= 408 8
+ 55 404
+ 51 407
+ 410 411
+ 55 8
= 412 413
imp 409 414
imp 384 415
all 416
= 383 20
* 1 207
+ 419 54
+ 405 420
* 54 207
+ 422 54
+ 402 423
+ 421 424
= 425 8
+ 55 421
+ 51 424
+ 427 428
= 429 217
imp 426 430
imp 418 431
all 432
all 433
* 1 206
+ 435 54
+ 422 436
+ 437 96
= 438 8
+ 55 437
+ 51 96
+ 440 441
= 442 217
imp 439 443
imp 418 444
all 445
all 446
all 447
+ 55 111
+ 449 441
= 450 217
imp 211 451
imp 418 452
all 453
all 454
all 455
all 456
+ 54 207
= 458 20
+ 449 215
= 460 217
imp 211 461
imp 459 462
all 463
all 464
all 465
all 466
all 467
spec 226 54 255
spec 468 1 469
spec 457 374 470
spec 448 378 471
spec 434 54 472
spec 417 369 473
spec 401 0 474
spec 3 54 255
mp 384 475 476
+ 373 377
= 478 368
+ 386 389
= 480 392
+ 55 386
+ 51 389
+ 482 483
+ 55 392
= 484 485
imp 481 486
imp 384 487
+ 403 406
= 489 8
+ 55 403
+ 51 406
+ 491 492
= 493 413
imp 490 494
imp 384 495
all 496
+ 420 423
= 498 8
+ 55 420
+ 51 423
+ 500 501
= 502 217
imp 499 503
imp 418 504
all 505
all 506
+ 436 96
= 508 8
+ 55 436
+ 510 441
= 511 217
imp 509 512
imp 418 513
all 514
all 515
all 516
spec 457 373 470
spec 517 377 518
spec 507 54 519
spec 497 368 520
spec 488 8 521
mp 384 522 476
+ 54 54
= 524 367
+ 1 54
= 526 54
+ 51 54
+ 55 54
+ 528 529
+ 55 367
= 530 531
imp 525 532
imp 527 533
= 524 8
= 530 413
imp 535 536
imp 527 537
all 538
= 526 20
= 530 217
imp 535 541
imp 540 542
all 543
all 544
+ 54 96
= 546 8
+ 55 96
+ 528 548
= 549 217
imp 547 550
imp 540 551
all 552
all 553
all 554
+ 51 111
+ 556 548
= 557 217
imp 211 558
imp 540 559
all 560
all 561
all 562
all 563
+ 1 207
= 565 20
+ 556 215
= 567 217
imp 211 568
imp 566 569
all 570
all 571
all 572
all 573
all 574
spec 226 1 255
spec 575 54 576
spec 564 54 577
spec 555 54 578
spec 545 54 579
spec 539 367 580
spec 534 20 581
spec 6 54 255
mp 527 582 583
= 524 0
s 383
= 586 147
refl 586
law 588
subst 587 383 54 476 589
addS 54 1
law 591
subst 585 586 367 590 592
mp 525 584 593
mp 479 523 594
mp 382 477 595
= 130 379
= 354 375
+ 365 387
= 305 599
= 228 0
+ 599 0
= 306 602
imp 601 603
imp 600 604
= 321 8
= 238 0
= 322 11
imp 607 608
imp 606 609
all 610
+ 96 54
+ 111 612
= 613 8
+ 613 20
= 615 11
imp 187 616
imp 614 617
all 618
all 619
spec 194 354 255
spec 620 130 621
spec 611 375 622
spec 605 379 623
= 305 0
+ 199 1
+ 365 626
+ 51 627
+ 376 373
+ 55 629
+ 628 630
+ 627 629
= 632 374
+ 385 1
+ 366 634
+ 199 386
+ 635 636
= 637 387
+ 51 635
+ 55 636
+ 639 640
= 641 395
imp 638 642
imp 527 643
+ 402 1
+ 388 645
+ 385 403
+ 646 647
= 648 8
+ 51 646
+ 55 647
+ 650 651
= 652 413
imp 649 653
imp 527 654
all 655
+ 419 1
+ 405 657
+ 402 420
+ 658 659
= 660 8
+ 51 658
+ 55 659
+ 662 663
= 664 217
imp 661 665
imp 540 666
all 667
all 668
+ 435 1
+ 422 670
+ 671 96
= 672 8
+ 51 671
+ 674 548
= 675 217
imp 673 676
imp 540 677
all 678
all 679
all 680
spec 564 627 577
spec 681 629 682
spec 669 54 683
spec 656 374 684
spec 644 0 685
mp 527 686 583
+ 626 373
= 688 373
+ 634 386
= 690 386
+ 55 634
+ 51 386
+ 692 693
= 694 482
imp 691 695
imp 384 696
+ 645 403
= 698 8
+ 55 645
+ 51 403
+ 700 701
= 702 413
imp 699 703
imp 384 704
all 705
+ 657 420
= 707 8
+ 55 657
+ 51 420
+ 709 710
= 711 217
imp 708 712
imp 418 713
all 714
all 715
+ 670 96
= 717 8
+ 55 670
+ 719 441
= 720 217
imp 718 721
imp 418 722
all 723
all 724
all 725
spec 457 626 470
spec 726 373 727
spec 716 54 728
spec 706 373 729
spec 697 8 730
mp 384 731 476
+ 1 1
= 733 1
+ 51 1
+ 735 528
= 736 528
imp 527 737
imp 734 738
= 526 8
+ 51 8
= 736 741
imp 740 742
imp 734 743
all 744
= 733 20
= 736 217
imp 740 747
imp 746 748
all 749
all 750
+ 1 96
= 752 8
+ 735 441
= 754 217
imp 753 755
imp 746 756
all 757
all 758
all 759
+ 556 441
= 761 217
imp 211 762
imp 746 763
all 764
all 765
all 766
all 767
spec 575 1 576
spec 768 1 769
spec 760 54 770
spec 751 1 771
spec 745 54 772
spec 739 20 773
spec 3 1 255
mp 734 774 775
mp 527 776 583
mp 689 732 777
mp 633 687 778
= 244 630
= 8 628
+ 376 635
= 20 782
= 304 0
+ 782 0
= 305 785
imp 784 786
imp 783 787
= 320 0
= 321 11
imp 789 790
imp 186 791
all 792
= 111 8
= 117 11
imp 187 795
imp 794 796
all 797
all 798
spec 194 8 255
spec 799 244 800
spec 793 628 801
spec 788 630 802
= 0 782
= 782 0
+ 1 8
spec 6 8 255
+ 1 627
+ 1 635
= 809 5
= 635 0
+ 8 1
add0 8
law 813
+ 8 626
+ 20 634
= 816 28
= 634 0
add0 1
law 819
= 634 2
spec 52 20 255
refl 626
law 823
subst 821 199 1 822 824
subst 818 733 1 820 825
refl 815
law 827
subst 817 626 1 826 828
+ 0 634
= 635 830
spec 56 8 255
refl 627
law 833
subst 831 365 8 832 834
subst 811 815 812 829 835
subst 811 812 8 814 836
refl 808
law 838
subst 810 627 8 837 839
+ 0 635
= 782 841
spec 52 0 255
refl 628
law 844
subst 842 51 1 843 845
subst 805 808 806 840 846
subst 805 806 8 807 847
subst 804 628 8 848 845
mp 781 803 849
+ 376 626
+ 55 851
+ 51 629
+ 852 853
+ 851 629
= 855 629
+ 199 634
+ 857 636
= 858 636
+ 55 857
+ 51 636
+ 860 861
= 862 640
imp 859 863
imp 384 864
+ 385 645
+ 866 647
= 867 8
+ 55 866
+ 51 647
+ 869 870
= 871 413
imp 868 872
imp 384 873
all 874
+ 402 657
+ 876 659
= 877 8
+ 55 876
+ 51 659
+ 879 880
= 881 217
imp 878 882
imp 418 883
all 884
all 885
+ 419 670
+ 887 96
= 888 8
+ 55 887
+ 890 441
= 891 217
imp 889 892
imp 418 893
all 894
all 895
all 896
spec 457 851 470
spec 897 629 898
spec 886 54 899
spec 875 629 900
spec 865 0 901
mp 384 902 476
+ 51 634
+ 904 693
= 905 693
imp 691 906
imp 734 907
+ 51 645
+ 909 701
= 910 741
imp 699 911
imp 734 912
all 913
+ 51 657
+ 915 710
= 916 217
imp 708 917
imp 746 918
all 919
all 920
+ 51 670
+ 922 441
= 923 217
imp 718 924
imp 746 925
all 926
all 927
all 928
spec 768 626 769
spec 929 373 930
spec 921 1 931
spec 914 373 932
spec 908 8 933
mp 734 934 775
mp 689 935 777
mp 856 903 936
= 54 853
= 0 852
+ 365 857
= 8 940
= 54 0
+ 940 0
= 304 943
imp 942 944
imp 941 945
= 320 11
imp 942 947
imp 40 948
all 949
spec 194 0 255
spec 193 54 951
spec 950 852 952
spec 946 853 953
= 0 940
= 940 0
add0 0
law 957
+ 0 851
+ 8 857
= 960 11
= 857 0
+ 1 626
+ 1 634
= 964 5
refl 963
law 966
subst 965 626 1 826 967
= 857 830
spec 52 8 255
refl 851
law 971
subst 969 376 1 970 972
subst 962 963 733 968 973
subst 962 733 1 820 974
refl 959
law 976
subst 961 851 1 975 977
+ 0 857
= 940 979
spec 56 0 255
refl 852
law 982
subst 980 55 0 981 983
subst 956 959 2 978 984
subst 956 2 0 958 985
subst 955 852 0 986 983
mp 939 954 987
= 54 629
+ 376 0
= 54 990
imp 942 991
spec 204 0 255
spec 203 54 993
spec 992 629 994
= 54 373
= 54 200
imp 942 997
+ 385 0
= 8 999
imp 88 1000
all 1001
spec 204 8 255
spec 1002 54 1003
spec 998 373 1004
= 54 54
= 54 999
imp 942 1007
+ 402 0
= 8 1009
imp 88 1010
all 1011
spec 204 20 255
spec 1012 54 1013
spec 1008 54 1014
refl 54
law 1016
mp 1006 1015 1017
mp 996 1005 1018
mp 989 995 1019
mp 938 988 1020
subst 784 854 630 937 1021
mp 780 850 1022
subst 625 631 375 779 1023
mp 598 624 1024
+ 54 20
= 546 0
+ 366 1
+ 376 1028
+ 51 1029
+ 853 1030
+ 629 1029
= 1032 378
+ 388 1
+ 199 1034
+ 636 1035
= 1036 390
+ 51 1035
+ 861 1038
= 1039 396
imp 1037 1040
imp 734 1041
+ 405 1
+ 385 1043
+ 647 1044
= 1045 8
+ 51 1044
+ 870 1047
= 1048 741
imp 1046 1049
imp 734 1050
all 1051
+ 422 1
+ 402 1053
+ 659 1054
= 1055 8
+ 51 1054
+ 880 1057
= 1058 217
imp 1056 1059
imp 746 1060
all 1061
all 1062
+ 419 436
+ 1064 96
= 1065 8
+ 51 1064
+ 1067 441
= 1068 217
imp 1066 1069
imp 746 1070
all 1071
all 1072
all 1073
spec 768 629 769
spec 1074 1029 1075
spec 1063 1 1076
spec 1052 378 1077
spec 1042 0 1078
mp 734 1079 775
+ 373 1028
= 1081 377
+ 386 1034
= 1083 389
+ 51 1034
+ 693 1085
= 1086 483
imp 1084 1087
imp 734 1088
+ 403 1043
= 1090 8
+ 51 1043
+ 701 1092
= 1093 741
imp 1091 1094
imp 734 1095
all 1096
+ 420 1053
= 1098 8
+ 51 1053
+ 710 1100
= 1101 217
imp 1099 1102
imp 746 1103
all 1104
all 1105
+ 51 436
+ 1107 441
= 1108 217
imp 509 1109
imp 746 1110
all 1111
all 1112
all 1113
spec 768 373 769
spec 1114 1028 1115
spec 1106 1 1116
spec 1097 377 1117
spec 1089 8 1118
mp 734 1119 775
+ 55 1
+ 528 1121
= 1122 529
imp 384 1123
imp 527 1124
= 383 8
= 1122 413
imp 1126 1127
imp 527 1128
all 1129
= 1122 217
imp 1126 1131
imp 540 1132
all 1133
all 1134
spec 555 1 578
spec 1135 54 1136
spec 1130 54 1137
spec 1125 20 1138
mp 527 1139 583
mp 384 1140 476
mp 1082 1120 1141
mp 1033 1080 1142
= 20 1030
+ 376 636
= 54 1145
= 96 0
+ 1145 0
= 546 1148
imp 1147 1149
imp 1146 1150
= 54 8
= 111 0
+ 54 111
= 1154 11
imp 1153 1155
imp 1152 1156
all 1157
= 1026 11
imp 187 1159
imp 1152 1160
all 1161
all 1162
spec 194 54 255
spec 1163 20 1164
spec 1158 853 1165
spec 1151 1030 1166
mp 938 1167 1020
+ 376 1035
= 0 1169
= 1169 0
+ 1 20
spec 6 20 255
+ 1 1029
+ 1 1035
= 1175 5
= 1035 0
+ 1 1028
+ 1 1034
= 1179 5
= 1034 0
+ 20 1
add0 20
law 1183
= 1034 2
spec 56 20 255
refl 1028
law 1187
subst 1185 366 20 1186 1188
subst 1181 1182 20 1184 1189
refl 1178
law 1191
subst 1180 1028 20 1190 1192
+ 0 1034
= 1035 1194
refl 1029
law 1196
subst 1195 376 1 970 1197
subst 1177 1178 1172 1193 1198
subst 1177 1172 20 1173 1199
refl 1174
law 1201
subst 1176 1029 20 1200 1202
+ 0 1035
= 1169 1204
refl 1030
law 1206
subst 1205 51 1 843 1207
subst 1171 1174 1172 1203 1208
subst 1171 1172 20 1173 1209
subst 1170 1030 20 1210 1207
mp 1144 1168 1211
subst 1027 1031 379 1143 1212
spec 197 20 255
subst 601 1026 379 1213 1214
mp 597 1025 1215
subst 372 380 370 596 1216
refl 355
law 1218
subst 371 355 370 1217 1219
+ 51 851
+ 370 1221
+ 369 851
= 1223 369
+ 393 857
= 1225 393
+ 51 857
+ 398 1227
= 1228 398
imp 1226 1229
imp 384 1230
+ 405 367
+ 388 1232
+ 1233 866
= 1234 8
+ 55 1233
+ 51 866
+ 1236 1237
= 1238 413
imp 1235 1239
imp 384 1240
all 1241
+ 422 367
+ 405 1243
+ 1244 876
= 1245 8
+ 55 1244
+ 51 876
+ 1247 1248
= 1249 217
imp 1246 1250
imp 418 1251
all 1252
all 1253
* 54 206
+ 1255 367
+ 422 1256
+ 1257 96
= 1258 8
+ 55 1257
+ 1260 441
= 1261 217
imp 1259 1262
imp 418 1263
all 1264
all 1265
all 1266
spec 457 369 470
spec 1267 851 1268
spec 1254 54 1269
spec 1242 369 1270
spec 1231 0 1271
mp 384 1272 476
+ 368 626
= 1274 368
+ 392 634
= 1276 392
+ 485 904
= 1278 485
imp 1277 1279
imp 384 1280
+ 1232 645
= 1282 8
+ 55 1232
+ 1284 909
= 1285 413
imp 1283 1286
imp 384 1287
all 1288
+ 1243 657
= 1290 8
+ 55 1243
+ 1292 915
= 1293 217
imp 1291 1294
imp 418 1295
all 1296
all 1297
+ 1256 96
= 1299 8
+ 55 1256
+ 1301 441
= 1302 217
imp 1300 1303
imp 418 1304
all 1305
all 1306
all 1307
spec 457 368 470
spec 1308 626 1309
spec 1298 54 1310
spec 1289 368 1311
spec 1281 8 1312
mp 384 1313 476
+ 367 1
= 1315 367
+ 531 735
= 1317 531
imp 1316 1318
imp 384 1319
= 1315 8
= 1317 413
imp 1321 1322
imp 384 1323
all 1324
= 1317 217
imp 1321 1326
imp 418 1327
all 1328
all 1329
+ 367 96
= 1331 8
+ 531 441
= 1333 217
imp 1332 1334
imp 418 1335
all 1336
all 1337
all 1338
spec 457 367 470
spec 1339 1 1340
spec 1330 54 1341
spec 1325 367 1342
spec 1320 20 1343
mp 384 1344 476
spec 3 367 255
mp 1316 1345 1346
mp 1275 1314 1347
mp 1224 1273 1348
= 1 1221
= 356 370
+ 365 393
= 295 1352
= 1 0
+ 1352 0
= 363 1355
imp 1354 1356
imp 1353 1357
= 318 8
+ 318 1
= 1360 11
imp 1354 1361
imp 1359 1362
all 1363
= 341 8
+ 341 20
= 1366 11
imp 187 1367
imp 1365 1368
all 1369
all 1370
spec 194 356 255
spec 1371 1 1372
spec 1364 370 1373
spec 1358 1221 1374
= 295 0
+ 54 302
+ 54 294
= 1378 0
+ 365 377
+ 55 1380
+ 853 1381
+ 629 1380
= 1383 369
+ 366 389
+ 636 1385
= 1386 393
+ 55 1385
+ 861 1388
= 1389 398
imp 1387 1390
imp 527 1391
+ 388 406
+ 647 1393
= 1394 8
+ 55 1393
+ 870 1396
= 1397 413
imp 1395 1398
imp 527 1399
all 1400
+ 405 423
+ 659 1402
= 1403 8
+ 55 1402
+ 880 1405
= 1406 217
imp 1404 1407
imp 540 1408
all 1409
all 1410
+ 1067 548
= 1412 217
imp 1066 1413
imp 540 1414
all 1415
all 1416
all 1417
spec 564 629 577
spec 1418 1380 1419
spec 1411 54 1420
spec 1401 369 1421
spec 1392 0 1422
mp 527 1423 583
+ 55 389
+ 693 1425
= 1426 485
imp 481 1427
imp 527 1428
+ 55 406
+ 701 1430
= 1431 413
imp 490 1432
imp 527 1433
all 1434
+ 55 423
+ 710 1436
= 1437 217
imp 499 1438
imp 540 1439
all 1440
all 1441
+ 1107 548
= 1443 217
imp 509 1444
imp 540 1445
all 1446
all 1447
all 1448
spec 564 373 577
spec 1449 377 1450
spec 1442 54 1451
spec 1435 368 1452
spec 1429 8 1453
mp 527 1454 583
mp 479 1455 594
mp 1384 1424 1456
= 302 1381
= 294 0
= 1378 1148
imp 1459 1460
imp 1146 1461
= 317 0
+ 54 317
= 1464 11
imp 1463 1465
imp 1152 1466
all 1467
spec 1163 302 1164
spec 1468 853 1469
spec 1462 1381 1470
mp 938 1471 1020
+ 51 1380
+ 1473 852
+ 1380 851
= 1475 1380
+ 1385 857
= 1477 1385
+ 51 1385
+ 1479 860
= 1480 1388
imp 1478 1481
imp 527 1482
+ 1393 866
= 1484 8
+ 51 1393
+ 1486 869
= 1487 413
imp 1485 1488
imp 527 1489
all 1490
+ 1402 876
= 1492 8
+ 51 1402
+ 1494 879
= 1495 217
imp 1493 1496
imp 540 1497
all 1498
all 1499
+ 1255 54
+ 422 1501
+ 1502 96
= 1503 8
+ 51 1502
+ 1505 548
= 1506 217
imp 1504 1507
imp 540 1508
all 1509
all 1510
all 1511
spec 564 1380 577
spec 1512 851 1513
spec 1500 54 1514
spec 1491 1380 1515
spec 1483 0 1516
mp 527 1517 583
+ 377 626
= 1519 377
+ 389 634
= 1521 389
+ 1425 904
= 1523 1425
imp 1522 1524
imp 384 1525
+ 406 645
= 1527 8
+ 1430 909
= 1529 413
imp 1528 1530
imp 384 1531
all 1532
+ 423 657
= 1534 8
+ 1436 915
= 1536 217
imp 1535 1537
imp 418 1538
all 1539
all 1540
+ 1501 96
= 1542 8
+ 55 1501
+ 1544 441
= 1545 217
imp 1543 1546
imp 418 1547
all 1548
all 1549
all 1550
spec 457 377 470
spec 1551 626 1552
spec 1541 54 1553
spec 1533 377 1554
spec 1526 8 1555
mp 384 1556 476
+ 529 735
= 1558 529
imp 384 1559
imp 384 1560
= 1558 413
imp 1126 1562
imp 384 1563
all 1564
= 1558 217
imp 1126 1566
imp 418 1567
all 1568
all 1569
+ 529 441
= 1571 217
imp 547 1572
imp 418 1573
all 1574
all 1575
all 1576
spec 457 54 470
spec 1577 1 1578
spec 1570 54 1579
spec 1565 54 1580
spec 1561 20 1581
mp 384 1582 476
mp 384 1583 476
mp 1520 1557 1584
mp 1476 1518 1585
= 301 1473
+ 376 1385
= 293 1588
+ 1588 0
= 294 1590
imp 88 1591
imp 1589 1592
= 316 8
= 317 11
imp 187 1595
imp 1594 1596
all 1597
= 339 8
+ 339 20
= 1600 11
imp 187 1601
imp 1599 1602
all 1603
all 1604
spec 194 301 255
spec 1605 0 1606
spec 1598 1473 1607
spec 1593 852 1608
= 293 0
+ 379 628
+ 378 627
= 1612 1380
+ 390 635
= 1614 1385
+ 396 639
= 1616 1479
imp 1615 1617
imp 734 1618
+ 407 646
= 1620 8
+ 411 650
= 1622 741
imp 1621 1623
imp 734 1624
all 1625
+ 424 658
= 1627 8
+ 428 662
= 1629 217
imp 1628 1630
imp 746 1631
all 1632
all 1633
+ 419 1501
+ 1635 96
= 1636 8
+ 51 1635
+ 1638 441
= 1639 217
imp 1637 1640
imp 746 1641
all 1642
all 1643
all 1644
spec 768 378 769
spec 1645 627 1646
spec 1634 1 1647
spec 1626 1380 1648
spec 1619 0 1649
mp 734 1650 775
+ 483 692
= 1652 1425
imp 1522 1653
imp 527 1654
+ 492 700
= 1656 413
imp 1528 1657
imp 527 1658
all 1659
+ 501 709
= 1661 217
imp 1535 1662
imp 540 1663
all 1664
all 1665
+ 51 1501
+ 1667 548
= 1668 217
imp 1543 1669
imp 540 1670
all 1671
all 1672
all 1673
spec 564 377 577
spec 1674 626 1675
spec 1666 54 1676
spec 1660 377 1677
spec 1655 8 1678
mp 527 1679 583
mp 1520 1680 1584
mp 1613 1651 1681
+ 376 390
= 228 1683
+ 1683 0
= 293 1685
imp 187 1686
imp 1684 1687
= 238 8
= 316 11
imp 1147 1690
imp 1689 1691
all 1692
= 338 8
+ 338 20
= 1695 11
imp 187 1696
imp 1694 1697
all 1698
all 1699
spec 194 130 255
spec 1700 8 1701
spec 1693 379 1702
spec 1688 628 1703
mp 597 1704 1215
mp 781 1705 849
subst 1610 1611 1473 1682 1706
mp 1587 1609 1707
mp 939 1708 987
subst 1459 1474 1381 1586 1709
mp 1458 1472 1710
subst 1379 1382 370 1457 1711
spec 197 302 255
subst 1376 1377 370 1712 1713
mp 1351 1375 1714
= 1 851
= 1 990
imp 1354 1717
spec 203 1 993
spec 1718 851 1719
= 1 626
= 1 200
imp 1354 1722
spec 1002 1 1003
spec 1723 626 1724
= 1 1
= 1 999
imp 1354 1727
spec 1012 1 1013
spec 1728 1 1729
refl 1
law 1731
mp 1726 1730 1732
mp 1721 1725 1733
mp 1716 1720 1734
mp 1350 1715 1735
subst 364 1222 370 1349 1736
subst 364 370 355 1220 1737
mp 361 362 1738
intro 1739
mp 315 359 1740
+ 305 0
= 1742 293
imp 1743 83
all 1744
imp 1745 83
+ 321 0
= 1747 316
imp 1748 83
all 1749
imp 1750 83
+ 316 8
= 327 1752
imp 1753 83
all 1754
imp 1755 83
imp 284 1756
imp 1751 1757
+ 613 0
= 1759 339
imp 1760 83
all 1761
imp 1762 83
+ 615 0
+ 339 8
= 1764 1765
imp 1766 83
all 1767
imp 1768 83
imp 92 1769
imp 1763 1770
all 1771
+ 111 54
+ 207 1773
+ 1774 0
= 1775 96
imp 1776 83
all 1777
imp 1778 83
+ 1774 20
+ 1780 0
= 1781 119
imp 1782 83
all 1783
imp 1784 83
imp 92 1785
imp 1779 1786
all 1787
all 1788
spec 128 354 255
spec 1789 301 1790
spec 1772 130 1791
spec 1758 0 1792
+ 304 0
= 1794 20
imp 1795 83
all 1796
imp 1797 83
= 28 228
imp 1799 83
all 1800
imp 1801 83
= 97 238
imp 1803 83
all 1804
imp 1805 83
+ 320 0
= 1807 8
imp 1808 83
all 1809
imp 1810 83
+ 238 8
= 1747 1812
imp 1813 83
all 1814
imp 1815 83
imp 1811 1816
imp 1806 1817
= 112 338
imp 1819 83
all 1820
imp 1821 83
+ 338 8
= 118 1823
imp 1824 83
all 1825
imp 1826 83
imp 92 1827
imp 1822 1828
all 1829
+ 207 0
= 1831 96
imp 1832 83
all 1833
imp 1834 83
+ 207 20
+ 1836 0
= 1837 119
imp 1838 83
all 1839
imp 1840 83
imp 92 1841
imp 1835 1842
all 1843
all 1844
spec 128 8 255
spec 1845 130 1846
spec 1830 244 1847
spec 1818 8 1848
imp 187 105
spec 94 8 255
spec 1850 130 1851
mp 236 1852 255
mp 1802 1849 1853
imp 784 1811
spec 94 244 255
spec 1855 8 1856
mp 245 1857 255
mp 1798 1854 1858
mp 1746 1793 1859
mp 279 1860 255
mp 311 1741 1861
mp 300 303 1862
intro 1863
mp 280 292 1864
mp 273 275 1865
= 10 96
imp 1867 83
all 1868
imp 1869 83
imp 1870 83
spec 184 0 255
spec 183 20 1872
+ 305 96
s 1874
+ 1875 0
= 1876 1874
imp 1877 83
all 1878
imp 1879 83
+ 354 20
spec 143 1881 255
+ 293 9
+ 1883 0
= 1884 1874
imp 1885 83
all 1886
imp 1887 83
= 1876 1883
imp 1889 83
all 1890
imp 1891 83
+ 321 111
s 1893
+ 1894 0
+ 316 130
= 1895 1896
imp 1897 83
all 1898
imp 1899 83
+ 1896 0
= 1901 8
imp 1902 83
all 1903
imp 1904 83
= 1895 8
imp 1906 83
all 1907
imp 1908 83
imp 1905 1909
imp 1900 1910
+ 613 207
s 1912
+ 1913 0
= 1914 20
imp 1915 83
all 1916
imp 1917 83
= 1914 8
imp 1919 83
all 1920
imp 1921 83
imp 92 1922
imp 1918 1923
all 1924
+ 301 147
s 1881
spec 109 1927 255
spec 1925 1926 1928
spec 1911 1881 1929
+ 1927 1
= 1931 1926
spec 1890 1 255
+ 1875 1
= 1934 0
= 0 1883
= 1883 0
+ 1473 630
+ 1380 629
= 1939 369
+ 1385 636
= 1941 393
+ 1479 640
= 1943 398
imp 1942 1944
imp 527 1945
+ 1393 647
= 1947 8
+ 1486 651
= 1949 413
imp 1948 1950
imp 527 1951
all 1952
+ 1402 659
= 1954 8
+ 1494 663
= 1956 217
imp 1955 1957
imp 540 1958
all 1959
all 1960
spec 1512 629 1513
spec 1961 54 1962
spec 1953 369 1963
spec 1946 0 1964
mp 527 1965 583
+ 377 373
= 1967 368
+ 389 386
= 1969 392
+ 1425 693
= 1971 485
imp 1970 1972
imp 384 1973
+ 406 403
= 1975 8
+ 1430 701
= 1977 413
imp 1976 1978
imp 384 1979
all 1980
+ 423 420
= 1982 8
+ 1436 710
= 1984 217
imp 1983 1985
imp 418 1986
all 1987
all 1988
spec 1551 373 1552
spec 1989 54 1990
spec 1981 368 1991
spec 1974 8 1992
mp 384 1993 476
+ 529 528
= 1995 531
imp 525 1996
imp 384 1997
= 1995 413
imp 535 1999
imp 384 2000
all 2001
= 1995 217
imp 535 2003
imp 418 2004
all 2005
all 2006
spec 1577 54 1578
spec 2007 54 2008
spec 2002 367 2009
spec 1998 20 2010
mp 384 2011 476
mp 525 2012 593
mp 1968 1994 2013
mp 1940 1966 2014
= 147 630
= 9 0
= 1883 1590
imp 2017 2018
imp 1589 2019
= 130 0
= 1896 11
imp 2021 2022
imp 1594 2023
all 2024
spec 1605 147 1606
spec 2025 1473 2026
spec 2020 630 2027
mp 1587 2028 1707
+ 54 8
= 2030 0
+ 853 852
+ 629 851
= 2033 629
+ 636 857
= 2035 636
+ 861 860
= 2037 640
imp 2036 2038
imp 527 2039
+ 647 866
= 2041 8
+ 870 869
= 2043 413
imp 2042 2044
imp 527 2045
all 2046
+ 659 876
= 2048 8
+ 880 879
= 2050 217
imp 2049 2051
imp 540 2052
all 2053
all 2054
spec 1418 851 1419
spec 2055 54 2056
spec 2047 629 2057
spec 2040 0 2058
mp 527 2059 583
+ 373 626
= 2061 373
+ 386 634
= 2063 386
+ 693 904
= 2065 693
imp 2064 2066
imp 734 2067
+ 403 645
= 2069 8
+ 701 909
= 2071 741
imp 2070 2072
imp 734 2073
all 2074
+ 420 657
= 2076 8
+ 710 915
= 2078 217
imp 2077 2079
imp 746 2080
all 2081
all 2082
spec 1114 626 1115
spec 2083 1 2084
spec 2075 373 2085
spec 2068 8 2086
mp 734 2087 775
+ 528 735
= 2089 528
imp 384 2090
imp 734 2091
= 2089 741
imp 1126 2093
imp 734 2094
all 2095
= 2089 217
imp 1126 2097
imp 746 2098
all 2099
all 2100
+ 528 441
= 2102 217
imp 547 2103
imp 746 2104
all 2105
all 2106
all 2107
spec 768 54 769
spec 2108 1 2109
spec 2101 1 2110
spec 2096 54 2111
spec 2092 20 2112
mp 734 2113 775
mp 384 2114 476
mp 2062 2088 2115
mp 2034 2060 2116
= 2030 1148
imp 88 2118
imp 1146 2119
spec 1163 0 1164
spec 1162 853 2121
spec 2120 852 2122
mp 938 2123 1020
mp 939 2124 987
subst 2031 2032 630 2117 2125
spec 197 0 255
subst 2017 196 630 2126 2127
mp 2016 2029 2128
subst 1937 1938 370 2015 2129
refl 1926
law 2131
subst 1936 1926 370 2130 2132
= 1927 370
= 1875 1352
= 1934 1355
imp 1354 2136
imp 2135 2137
= 1894 8
+ 1894 1
= 2140 11
imp 1354 2141
imp 2139 2142
all 2143
= 1913 8
+ 1913 20
= 2146 11
imp 187 2147
imp 2145 2148
all 2149
all 2150
spec 194 1927 255
spec 2151 1 2152
spec 2144 370 2153
spec 2138 1221 2154
= 1875 0
+ 54 1881
+ 54 1874
= 2158 0
= 1881 1381
= 1874 0
= 2158 1148
imp 2161 2162
imp 1146 2163
= 1893 0
+ 54 1893
= 2166 11
imp 2165 2167
imp 1152 2168
all 2169
spec 1163 1881 1164
spec 2170 853 2171
spec 2164 1381 2172
mp 938 2173 1020
+ 375 1030
+ 374 1029
= 2176 1380
+ 387 1035
= 2178 1385
+ 395 1038
= 2180 1388
imp 2179 2181
imp 384 2182
+ 404 1044
= 2184 8
+ 410 1047
= 2186 413
imp 2185 2187
imp 384 2188
all 2189
+ 421 1054
= 2191 8
+ 427 1057
= 2193 217
imp 2192 2194
imp 418 2195
all 2196
all 2197
spec 448 1029 471
spec 2198 54 2199
spec 2190 1380 2200
spec 2183 0 2201
mp 384 2202 476
+ 482 1085
= 2204 1425
imp 1084 2205
imp 384 2206
+ 491 1092
= 2208 413
imp 1091 2209
imp 384 2210
all 2211
+ 500 1100
= 2213 217
imp 1099 2214
imp 418 2215
all 2216
all 2217
spec 517 1028 518
spec 2218 54 2219
spec 2212 377 2220
spec 2207 8 2221
mp 384 2222 476
mp 1082 2223 1141
mp 2177 2203 2224
= 1874 602
imp 1147 2226
imp 600 2227
= 1893 11
imp 1153 2229
imp 606 2230
all 2231
spec 620 20 621
spec 2232 375 2233
spec 2228 1030 2234
mp 598 2235 1024
mp 1144 2236 1211
subst 2161 2175 1381 2225 2237
mp 2160 2174 2238
subst 2159 1382 370 1457 2239
spec 197 1881 255
subst 2156 2157 370 2240 2241
mp 2134 2155 2242
mp 1350 2243 1735
subst 1935 1222 370 1349 2244
subst 1935 370 1926 2133 2245
mp 1932 1933 2246
intro 2247
mp 1892 1930 2248
+ 293 0
= 2250 305
imp 2251 83
all 2252
imp 2253 83
+ 316 0
= 2255 321
imp 2256 83
all 2257
imp 2258 83
+ 321 8
= 1901 2260
imp 2261 83
all 2262
imp 2263 83
imp 166 2264
imp 2259 2265
+ 339 0
= 2267 613
imp 2268 83
all 2269
imp 2270 83
+ 1600 0
+ 613 8
= 2272 2273
imp 2274 83
all 2275
imp 2276 83
imp 92 2277
imp 2271 2278
all 2279
s 206
+ 2281 207
+ 2282 0
= 2283 96
imp 2284 83
all 2285
imp 2286 83
+ 2282 20
+ 2288 0
= 2289 119
imp 2290 83
all 2291
imp 2292 83
imp 92 2293
imp 2287 2294
all 2295
all 2296
spec 128 301 255
spec 2297 354 2298
spec 2280 147 2299
spec 2266 20 2300
= 28 304
imp 2302 83
all 2303
imp 2304 83
= 229 20
imp 2306 83
all 2307
imp 2308 83
= 239 96
imp 2310 83
all 2311
imp 2312 83
= 2255 119
imp 2314 83
all 2315
imp 2316 83
imp 105 2317
imp 2313 2318
+ 338 0
= 2320 111
imp 2321 83
all 2322
imp 2323 83
+ 1695 0
+ 111 8
= 2325 2326
imp 2327 83
all 2328
imp 2329 83
imp 92 2330
imp 2324 2331
all 2332
+ 2281 0
= 2334 96
imp 2335 83
all 2336
imp 2337 83
+ 2281 20
+ 2339 0
= 2340 119
imp 2341 83
all 2342
imp 2343 83
imp 92 2344
imp 2338 2345
all 2346
all 2347
spec 128 130 255
spec 2348 8 2349
spec 2333 8 2350
spec 2319 244 2351
= 130 8
imp 601 284
spec 94 130 255
spec 2354 8 2355
refl 8
law 2357
subst 254 8 130 255 2358
mp 2353 2356 2359
mp 2309 2352 2360
= 8 244
spec 1850 244 1851
= 0 304
refl 244
law 2365
subst 2364 244 8 255 2366
mp 2362 2363 2367
mp 2305 2361 2368
mp 2254 2301 2369
mp 1870 2370 255
mp 1888 2249 2371
mp 1880 1882 2372
intro 2373
mp 1871 1873 2374
mp 105 1866 2375
intro 2376
intro 2377
gen 2378
gen 2379
gen 2380
spec 269 20 2381
spec 265 8 2382
spec 260 0 2383
mp 236 2384 255
mp 245 2385 255
intro 2386
= 1831 111
imp 2388 83
all 2389
imp 2390 83
= 0 228
= 2320 8
imp 2393 83
all 2394
imp 2395 83
imp 2392 2396
imp 2391 2397
+ 206 0
= 2399 20
imp 2400 83
all 2401
imp 2402 83
= 0 9
= 2334 8
imp 2405 83
all 2406
imp 2407 83
imp 2404 2408
imp 2403 2409
all 2410
imp 2404 279
imp 101 2412
all 2413
all 2414
imp 273 83
spec 180 0 255
spec 179 20 2417
+ 21 96
s 2419
+ 2420 0
= 2421 2419
imp 2422 83
all 2423
imp 2424 83
+ 11 20
spec 143 2426 255
+ 96 130
+ 2428 8
+ 2429 0
= 2430 2419
imp 2431 83
all 2432
imp 2433 83
= 2421 2429
imp 2435 83
all 2436
imp 2437 83
+ 188 111
s 2439
+ 2440 0
+ 111 228
+ 2442 20
= 2441 2443
imp 2444 83
all 2445
imp 2446 83
+ 2443 0
= 2448 8
imp 2449 83
all 2450
imp 2451 83
= 2441 8
imp 2453 83
all 2454
imp 2455 83
imp 2452 2456
imp 2447 2457
+ 210 207
s 2459
+ 2460 0
= 2461 20
imp 2462 83
all 2463
imp 2464 83
= 2461 8
imp 2466 83
all 2467
imp 2468 83
imp 92 2469
imp 2465 2470
all 2471
+ 20 9
+ 2473 0
s 2426
spec 109 2475 255
spec 2472 2474 2476
spec 2458 2426 2477
+ 2475 1
= 2479 2474
spec 2436 1 255
+ 2420 1
= 2482 0
= 0 2429
= 2429 0
= 2473 1473
= 2428 1588
= 2429 1590
imp 88 2488
imp 2487 2489
= 2442 8
= 2443 11
imp 187 2492
imp 2491 2493
all 2494
+ 207 238
= 2496 8
+ 2496 20
= 2498 11
imp 187 2499
imp 2497 2500
all 2501
all 2502
spec 194 2473 255
spec 2503 0 2504
spec 2495 1473 2505
spec 2490 852 2506
= 2428 0
+ 51 374
+ 1030 2509
+ 1029 374
= 2511 1380
+ 1035 387
= 2513 1385
+ 51 387
+ 1038 2515
= 2516 1479
imp 2514 2517
imp 734 2518
+ 1044 404
= 2520 8
+ 51 404
+ 1047 2522
= 2523 741
imp 2521 2524
imp 734 2525
all 2526
+ 1054 421
= 2528 8
+ 51 421
+ 1057 2530
= 2531 217
imp 2529 2532
imp 746 2533
all 2534
all 2535
+ 1255 1
+ 419 2537
+ 2538 96
= 2539 8
+ 51 2538
+ 2541 441
= 2542 217
imp 2540 2543
imp 746 2544
all 2545
all 2546
all 2547
spec 768 1029 769
spec 2548 374 2549
spec 2536 1 2550
spec 2527 1380 2551
spec 2519 0 2552
mp 734 2553 775
+ 1028 373
= 2555 377
+ 1034 386
= 2557 389
+ 1085 482
= 2559 1425
imp 2558 2560
imp 527 2561
+ 1043 403
= 2563 8
+ 1092 491
= 2565 413
imp 2564 2566
imp 527 2567
all 2568
+ 1053 420
= 2570 8
+ 1100 500
= 2572 217
imp 2571 2573
imp 540 2574
all 2575
all 2576
+ 2537 96
= 2578 8
+ 51 2537
+ 2580 548
= 2581 217
imp 2579 2582
imp 540 2583
all 2584
all 2585
all 2586
spec 564 1028 577
spec 2587 373 2588
spec 2577 54 2589
spec 2569 377 2590
spec 2562 8 2591
mp 527 2592 583
+ 1121 528
= 2594 529
imp 527 2595
imp 384 2596
= 2594 413
imp 740 2598
imp 384 2599
all 2600
= 2594 217
imp 740 2602
imp 418 2603
all 2604
all 2605
+ 1121 441
= 2607 217
imp 753 2608
imp 418 2609
all 2610
all 2611
all 2612
spec 457 1 470
spec 2613 54 2614
spec 2606 54 2615
spec 2601 54 2616
spec 2597 20 2617
mp 384 2618 476
mp 527 2619 583
mp 2556 2593 2620
mp 2512 2554 2621
= 9 2509
= 96 1169
+ 1169 0
= 2428 2625
imp 2021 2626
imp 2624 2627
= 2442 11
imp 601 2629
imp 794 2630
all 2631
= 207 8
= 1836 11
imp 187 2634
imp 2633 2635
all 2636
all 2637
spec 194 20 255
spec 2638 9 2639
spec 2632 1030 2640
spec 2628 2509 2641
mp 1144 2642 1211
= 1026 0
+ 853 628
+ 629 627
= 2646 374
+ 636 635
= 2648 387
+ 861 639
= 2650 2515
imp 2649 2651
imp 734 2652
+ 647 646
= 2654 8
+ 870 650
= 2656 741
imp 2655 2657
imp 734 2658
all 2659
+ 659 658
= 2661 8
+ 880 662
= 2663 217
imp 2662 2664
imp 746 2665
all 2666
all 2667
spec 1074 627 1075
spec 2668 1 2669
spec 2660 374 2670
spec 2653 0 2671
mp 734 2672 775
+ 693 692
= 2674 482
imp 2064 2675
imp 527 2676
+ 701 700
= 2678 413
imp 2070 2679
imp 527 2680
all 2681
+ 710 709
= 2683 217
imp 2077 2684
imp 540 2685
all 2686
all 2687
spec 1449 626 1450
spec 2688 54 2689
spec 2682 373 2690
spec 2677 8 2691
mp 527 2692 583
mp 2062 2693 2115
mp 2647 2673 2694
= 1026 1148
imp 187 2696
imp 1146 2697
= 546 11
imp 1147 2699
imp 1152 2700
all 2701
spec 1163 8 1164
spec 2702 853 2703
spec 2698 628 2704
mp 938 2705 1020
mp 781 2706 849
subst 2644 2645 2509 2695 2707
spec 197 8 255
subst 2021 2030 2509 2708 2709
mp 2623 2643 2710
subst 2508 2510 1473 2622 2711
mp 2486 2507 2712
mp 939 2713 987
subst 2485 1474 1381 1586 2714
refl 2474
law 2716
subst 2484 2474 1381 2715 2717
+ 1381 1221
+ 1388 1227
= 2720 1388
imp 1478 2721
imp 384 2722
+ 1396 1237
= 2724 413
imp 1485 2725
imp 384 2726
all 2727
+ 1405 1248
= 2729 217
imp 1493 2730
imp 418 2731
all 2732
all 2733
+ 55 1502
+ 2735 441
= 2736 217
imp 1504 2737
imp 418 2738
all 2739
all 2740
all 2741
spec 457 1380 470
spec 2742 851 2743
spec 2734 54 2744
spec 2728 1380 2745
spec 2723 0 2746
mp 384 2747 476
mp 1476 2748 1585
= 2475 1381
+ 365 1385
= 2420 2751
+ 2751 0
= 2482 2753
imp 1354 2754
imp 2752 2755
= 2440 8
+ 2440 1
= 2758 11
imp 1354 2759
imp 2757 2760
all 2761
= 2460 8
+ 2460 20
= 2764 11
imp 187 2765
imp 2763 2766
all 2767
all 2768
spec 194 2475 255
spec 2769 1 2770
spec 2762 1381 2771
spec 2756 1221 2772
= 2420 0
+ 54 2426
+ 54 2419
= 2776 0
+ 365 1028
+ 55 2778
+ 853 2779
+ 629 2778
= 2781 1380
+ 366 1034
+ 636 2783
= 2784 1385
+ 55 2783
+ 861 2786
= 2787 1388
imp 2785 2788
imp 527 2789
+ 388 1043
+ 647 2791
= 2792 8
+ 55 2791
+ 870 2794
= 2795 413
imp 2793 2796
imp 527 2797
all 2798
+ 405 1053
+ 659 2800
= 2801 8
+ 55 2800
+ 880 2803
= 2804 217
imp 2802 2805
imp 540 2806
all 2807
all 2808
spec 1418 2778 1419
spec 2809 54 2810
spec 2799 1380 2811
spec 2790 0 2812
mp 527 2813 583
+ 55 1034
+ 693 2815
= 2816 1425
imp 1084 2817
imp 527 2818
+ 55 1043
+ 701 2820
= 2821 413
imp 1091 2822
imp 527 2823
all 2824
+ 55 1053
+ 710 2826
= 2827 217
imp 1099 2828
imp 540 2829
all 2830
all 2831
spec 1449 1028 1450
spec 2832 54 2833
spec 2825 377 2834
spec 2819 8 2835
mp 527 2836 583
mp 1082 2837 1141
mp 2782 2814 2838
= 2426 2779
= 2419 0
= 2776 1148
imp 2841 2842
imp 1146 2843
= 2439 0
+ 54 2439
= 2846 11
imp 2845 2847
imp 1152 2848
all 2849
spec 1163 2426 1164
spec 2850 853 2851
spec 2844 2779 2852
mp 938 2853 1020
+ 55 627
+ 2855 1030
+ 627 1029
= 2857 2778
+ 635 1035
= 2859 2783
+ 55 635
+ 2861 1038
= 2862 2786
imp 2860 2863
imp 384 2864
+ 646 1044
= 2866 8
+ 55 646
+ 2868 1047
= 2869 413
imp 2867 2870
imp 384 2871
all 2872
+ 658 1054
= 2874 8
+ 55 658
+ 2876 1057
= 2877 217
imp 2875 2878
imp 418 2879
all 2880
all 2881
+ 55 671
+ 2883 441
= 2884 217
imp 673 2885
imp 418 2886
all 2887
all 2888
all 2889
spec 457 627 470
spec 2890 1029 2891
spec 2882 54 2892
spec 2873 2778 2893
spec 2865 0 2894
mp 384 2895 476
+ 626 1028
= 2897 1028
+ 634 1034
= 2899 1034
+ 692 1085
= 2901 2815
imp 2900 2902
imp 384 2903
+ 645 1043
= 2905 8
+ 700 1092
= 2907 413
imp 2906 2908
imp 384 2909
all 2910
+ 657 1053
= 2912 8
+ 709 1100
= 2914 217
imp 2913 2915
imp 418 2916
all 2917
all 2918
spec 726 1028 727
spec 2919 54 2920
spec 2911 1028 2921
spec 2904 8 2922
mp 384 2923 476
+ 735 1121
= 2925 1121
imp 734 2926
imp 527 2927
= 733 8
= 2925 413
imp 2929 2930
imp 527 2931
all 2932
= 2925 217
imp 2929 2934
imp 540 2935
all 2936
all 2937
+ 735 548
= 2939 217
imp 753 2940
imp 540 2941
all 2942
all 2943
all 2944
spec 564 1 577
spec 2945 1 2946
spec 2938 54 2947
spec 2933 1 2948
spec 2928 20 2949
mp 527 2950 583
mp 734 2951 775
mp 2898 2924 2952
mp 2858 2896 2953
= 11 2855
+ 365 635
= 21 2956
+ 2956 0
= 2419 2958
imp 1147 2959
imp 2957 2960
= 188 8
= 2439 11
imp 1153 2963
imp 2962 2964
all 2965
+ 210 20
= 2967 11
imp 187 2968
imp 211 2969
all 2970
all 2971
spec 194 11 255
spec 2972 20 2973
spec 2966 2855 2974
spec 2961 1030 2975
= 21 0
+ 628 852
+ 627 851
= 2979 627
+ 635 857
= 2981 635
+ 639 860
= 2983 2861
imp 2982 2984
imp 527 2985
+ 646 866
= 2987 8
+ 650 869
= 2989 413
imp 2988 2990
imp 527 2991
all 2992
+ 658 876
= 2994 8
+ 662 879
= 2996 217
imp 2995 2997
imp 540 2998
all 2999
all 3000
spec 681 851 682
spec 3001 54 3002
spec 2993 627 3003
spec 2986 0 3004
mp 527 3005 583
+ 626 626
= 3007 626
+ 634 634
= 3009 634
+ 692 904
= 3011 692
imp 3010 3012
imp 384 3013
+ 645 645
= 3015 8
+ 700 909
= 3017 413
imp 3016 3018
imp 384 3019
all 3020
+ 657 657
= 3022 8
+ 709 915
= 3024 217
imp 3023 3025
imp 418 3026
all 3027
all 3028
spec 726 626 727
spec 3029 54 3030
spec 3021 626 3031
spec 3014 8 3032
mp 384 3033 476
+ 735 735
= 3035 735
imp 734 3036
imp 734 3037
= 3035 741
imp 2929 3039
imp 734 3040
all 3041
= 3035 217
imp 2929 3043
imp 746 3044
all 3045
all 3046
spec 760 1 770
spec 3047 1 3048
spec 3042 1 3049
spec 3038 20 3050
mp 734 3051 775
mp 734 3052 775
mp 3008 3034 3053
mp 2980 3006 3054
= 21 785
imp 88 3056
imp 783 3057
spec 799 0 800
spec 192 628 3059
spec 3058 852 3060
mp 781 3061 849
mp 939 3062 987
subst 2977 2978 2855 3055 3063
mp 2955 2976 3064
mp 1144 3065 1211
subst 2841 2856 2779 2954 3066
mp 2840 2854 3067
subst 2777 2780 1381 2839 3068
spec 197 2426 255
subst 2774 2775 1381 3069 3070
mp 2750 2773 3071
mp 1350 3072 1735
subst 2483 2719 1381 2749 3073
subst 2483 1381 2474 2718 3074
mp 2480 2481 3075
intro 3076
mp 2438 2478 3077
+ 2428 0
= 3079 21
imp 3080 83
all 3081
imp 3082 83
+ 2442 0
= 3084 188
imp 3085 83
all 3086
imp 3087 83
+ 188 8
= 2448 3089
imp 3090 83
all 3091
imp 3092 83
imp 92 3093
imp 3088 3094
+ 2496 0
= 3096 210
imp 3097 83
all 3098
imp 3099 83
+ 2498 0
+ 210 8
= 3101 3102
imp 3103 83
all 3104
imp 3105 83
imp 92 3106
imp 3100 3107
all 3108
+ 206 338
+ 3110 0
= 3111 96
imp 3112 83
all 3113
imp 3114 83
+ 3110 20
+ 3116 0
= 3117 119
imp 3118 83
all 3119
imp 3120 83
imp 92 3121
imp 3115 3122
all 3123
all 3124
spec 128 2473 255
spec 3125 11 3126
spec 3109 0 3127
spec 3095 20 3128
= 3084 119
imp 3130 83
all 3131
imp 3132 83
imp 279 3133
imp 116 3134
= 1837 2326
imp 3136 83
all 3137
imp 3138 83
imp 92 3139
imp 2391 3140
all 3141
= 2399 96
imp 3143 83
all 3144
imp 3145 83
+ 206 20
+ 3147 0
= 3148 119
imp 3149 83
all 3150
imp 3151 83
imp 92 3152
imp 3146 3153
all 3154
all 3155
spec 128 20 255
spec 3156 8 3157
spec 3142 9 3158
spec 3135 0 3159
mp 101 3160 255
imp 2021 279
spec 94 9 255
spec 3162 0 3163
refl 0
law 3165
subst 251 0 9 255 3166
mp 2017 3164 3167
mp 166 3161 3168
mp 3083 3129 3169
mp 273 3170 255
mp 2434 3078 3171
mp 2425 2427 3172
intro 3173
mp 2416 2418 3174
intro 3175
intro 3176
gen 3177
gen 3178
gen 3179
spec 2415 96 3180
spec 2411 20 3181
spec 2398 8 3182
mp 116 3183 255
mp 236 3184 255
mp 243 255 3185
mp 245 2387 3186
intro 3187
mp 116 255 255
mp 236 3188 3189
intro 3190
spec 290 96 291
mp 253 3192 255
mp 116 3191 3193
mp 254 255 3194
intro 3195
= 20 96
imp 254 258
imp 3197 3198
= 8 111
imp 251 262
imp 3200 3201
all 3202
imp 251 254
imp 234 3204
all 3205
all 3206
s 3089
+ 3208 0
= 3209 3089
imp 3210 83
all 3211
imp 3212 83
spec 143 22 255
+ 21 228
+ 3215 0
= 3216 3089
imp 3217 83
all 3218
imp 3219 83
= 3209 3215
imp 3221 83
all 3222
imp 3223 83
s 2967
+ 3225 0
+ 188 238
= 3226 3227
imp 3228 83
all 3229
imp 3230 83
+ 3227 0
= 3232 8
imp 3233 83
all 3234
imp 3235 83
= 3226 8
imp 3237 83
all 3238
imp 3239 83
imp 3236 3240
imp 3231 3241
+ 207 111
+ 3243 96
s 3244
+ 3245 0
= 3246 20
imp 3247 83
all 3248
imp 3249 83
= 3246 8
imp 3251 83
all 3252
imp 3253 83
imp 92 3254
imp 3250 3255
all 3256
+ 11 130
s 22
spec 109 3259 255
spec 3257 3258 3260
spec 3242 22 3261
+ 3259 1
= 3263 3258
spec 3222 1 255
+ 3208 1
= 3266 0
= 0 3215
= 3215 0
+ 2855 379
+ 627 378
= 3271 1380
+ 635 390
= 3273 1385
+ 2861 396
= 3275 1388
imp 3274 3276
imp 384 3277
+ 646 407
= 3279 8
+ 2868 411
= 3281 413
imp 3280 3282
imp 384 3283
all 3284
+ 658 424
= 3286 8
+ 2876 428
= 3288 217
imp 3287 3289
imp 418 3290
all 3291
all 3292
spec 2890 378 2891
spec 3293 54 3294
spec 3285 1380 3295
spec 3278 0 3296
mp 384 3297 476
+ 626 377
= 3299 377
+ 634 389
= 3301 389
+ 692 483
= 3303 1425
imp 3302 3304
imp 384 3305
+ 645 406
= 3307 8
+ 700 492
= 3309 413
imp 3308 3310
imp 384 3311
all 3312
+ 657 423
= 3314 8
+ 709 501
= 3316 217
imp 3315 3317
imp 418 3318
all 3319
all 3320
spec 726 377 727
spec 3321 54 3322
spec 3313 377 3323
spec 3306 8 3324
mp 384 3325 476
+ 735 529
= 3327 529
imp 527 3328
imp 527 3329
= 3327 413
imp 740 3331
imp 527 3332
all 3333
= 3327 217
imp 740 3335
imp 540 3336
all 3337
all 3338
spec 2945 54 2946
spec 3339 54 3340
spec 3334 54 3341
spec 3330 20 3342
mp 527 3343 583
mp 527 3344 583
mp 3300 3326 3345
mp 3272 3298 3346
= 3215 2958
imp 601 3348
imp 2957 3349
= 3227 11
imp 607 3351
imp 2962 3352
all 3353
spec 2972 130 2973
spec 3354 2855 3355
spec 3350 379 3356
mp 2955 3357 3064
mp 597 3358 1215
subst 3269 3270 1381 3347 3359
refl 3258
law 3361
subst 3268 3258 1381 3360 3362
= 3259 1381
= 3208 2751
= 3266 2753
imp 1354 3366
imp 3365 3367
= 3225 8
+ 3225 1
= 3370 11
imp 1354 3371
imp 3369 3372
all 3373
= 3245 8
+ 3245 20
= 3376 11
imp 187 3377
imp 3375 3378
all 3379
all 3380
spec 194 3259 255
spec 3381 1 3382
spec 3374 1381 3383
spec 3368 1221 3384
= 3208 0
+ 54 22
+ 54 3089
= 3388 0
= 22 2779
= 3089 0
= 3388 1148
imp 3391 3392
imp 1146 3393
= 2967 0
+ 54 2967
= 3396 11
imp 3395 3397
imp 1152 3398
all 3399
spec 1163 22 1164
spec 3400 853 3401
spec 3394 2779 3402
mp 938 3403 1020
+ 51 2778
+ 3405 852
+ 2778 851
= 3407 2778
+ 2783 857
= 3409 2783
+ 51 2783
+ 3411 860
= 3412 2786
imp 3410 3413
imp 527 3414
+ 2791 866
= 3416 8
+ 51 2791
+ 3418 869
= 3419 413
imp 3417 3420
imp 527 3421
all 3422
+ 2800 876
= 3424 8
+ 51 2800
+ 3426 879
= 3427 217
imp 3425 3428
imp 540 3429
all 3430
all 3431
+ 422 2537
+ 3433 96
= 3434 8
+ 51 3433
+ 3436 548
= 3437 217
imp 3435 3438
imp 540 3439
all 3440
all 3441
all 3442
spec 564 2778 577
spec 3443 851 3444
spec 3432 54 3445
spec 3423 2778 3446
spec 3415 0 3447
mp 527 3448 583
+ 1028 626
= 3450 1028
+ 1034 634
= 3452 1034
+ 2815 904
= 3454 2815
imp 3453 3455
imp 384 3456
+ 1043 645
= 3458 8
+ 2820 909
= 3460 413
imp 3459 3461
imp 384 3462
all 3463
+ 1053 657
= 3465 8
+ 2826 915
= 3467 217
imp 3466 3468
imp 418 3469
all 3470
all 3471
+ 55 2537
+ 3473 441
= 3474 217
imp 2579 3475
imp 418 3476
all 3477
all 3478
all 3479
spec 457 1028 470
spec 3480 626 3481
spec 3472 54 3482
spec 3464 1028 3483
spec 3457 8 3484
mp 384 3485 476
+ 1121 735
= 3487 1121
imp 734 3488
imp 384 3489
= 3487 413
imp 2929 3491
imp 384 3492
all 3493
= 3487 217
imp 2929 3495
imp 418 3496
all 3497
all 3498
spec 2613 1 2614
spec 3499 54 3500
spec 3494 1 3501
spec 3490 20 3502
mp 384 3503 476
mp 734 3504 775
mp 3451 3486 3505
mp 3408 3449 3506
= 21 3405
+ 376 2783
= 188 3509
+ 3509 0
= 3089 3511
imp 88 3512
imp 3510 3513
= 3243 8
+ 3243 20
= 3516 11
imp 187 3517
imp 3515 3518
all 3519
all 3520
spec 194 21 255
spec 3521 0 3522
spec 2971 3405 3523
spec 3514 852 3524
= 188 0
+ 1030 628
+ 1029 627
= 3528 2778
+ 1035 635
= 3530 2783
+ 1038 639
= 3532 3411
imp 3531 3533
imp 734 3534
+ 1044 646
= 3536 8
+ 1047 650
= 3538 741
imp 3537 3539
imp 734 3540
all 3541
+ 1054 658
= 3543 8
+ 1057 662
= 3545 217
imp 3544 3546
imp 746 3547
all 3548
all 3549
spec 2548 627 2549
spec 3550 1 3551
spec 3542 2778 3552
spec 3535 0 3553
mp 734 3554 775
+ 1085 692
= 3556 2815
imp 3453 3557
imp 527 3558
+ 1092 700
= 3560 413
imp 3459 3561
imp 527 3562
all 3563
+ 1100 709
= 3565 217
imp 3466 3566
imp 540 3567
all 3568
all 3569
spec 2587 626 2588
spec 3570 54 3571
spec 3564 1028 3572
spec 3559 8 3573
mp 527 3574 583
mp 3451 3575 3505
mp 3529 3555 3576
= 188 2625
imp 187 3578
imp 2624 3579
= 210 11
imp 1147 3581
imp 794 3582
all 3583
spec 2638 8 2639
spec 3584 1030 3585
spec 3580 628 3586
mp 1144 3587 1211
mp 781 3588 849
subst 3526 3527 3405 3577 3589
mp 3508 3525 3590
mp 939 3591 987
subst 3391 3406 2779 3507 3592
mp 3390 3404 3593
subst 3389 2780 1381 2839 3594
spec 197 22 255
subst 3386 3387 1381 3595 3596
mp 3364 3385 3597
mp 1350 3598 1735
subst 3267 2719 1381 2749 3599
subst 3267 1381 3258 3363 3600
mp 3264 3265 3601
intro 3602
mp 3224 3262 3603
= 22 188
imp 3605 83
all 3606
imp 3607 83
+ 188 0
= 3609 210
imp 3610 83
all 3611
imp 3612 83
= 3232 3102
imp 3614 83
all 3615
imp 3616 83
imp 284 3617
imp 3613 3618
+ 210 0
= 3620 3243
imp 3621 83
all 3622
imp 3623 83
+ 2967 0
+ 3243 8
= 3625 3626
imp 3627 83
all 3628
imp 3629 83
imp 92 3630
imp 3624 3631
all 3632
+ 3243 0
= 3634 96
imp 3635 83
all 3636
imp 3637 83
+ 3516 0
= 3639 119
imp 3640 83
all 3641
imp 3642 83
imp 92 3643
imp 3638 3644
all 3645
all 3646
spec 128 11 255
spec 3647 21 3648
spec 3633 130 3649
spec 3619 0 3650
= 28 96
imp 3652 83
all 3653
imp 3654 83
= 97 111
imp 3656 83
all 3657
imp 3658 83
= 3609 2326
imp 3660 83
all 3661
imp 3662 83
imp 92 3663
imp 3659 3664
= 112 207
imp 3666 83
all 3667
imp 3668 83
+ 207 8
= 118 3670
imp 3671 83
all 3672
imp 3673 83
imp 92 3674
imp 3669 3675
all 3676
spec 1845 20 1846
spec 3677 0 3678
spec 3665 8 3679
spec 1850 20 1851
mp 234 3681 255
mp 3655 3680 3682
spec 94 0 255
spec 93 8 3684
mp 251 3685 255
mp 158 3683 3686
mp 3608 3651 3687
mp 279 3688 255
mp 3220 3604 3689
mp 3213 3214 3690
intro 3691
mp 280 292 3692
mp 273 275 3693
+ 188 9
+ 3695 0
= 3696 2419
imp 3697 83
all 3698
imp 3699 83
= 2421 3695
imp 3701 83
all 3702
imp 3703 83
+ 210 130
= 2441 3705
imp 3706 83
all 3707
imp 3708 83
+ 3705 0
= 3710 8
imp 3711 83
all 3712
imp 3713 83
imp 3714 2456
imp 3709 3715
+ 21 147
spec 2472 3717 2476
spec 3716 2426 3718
= 2479 3717
spec 3702 1 255
= 0 3695
= 3695 0
+ 3405 630
+ 2778 629
= 3725 1380
+ 2783 636
= 3727 1385
+ 3411 640
= 3729 1388
imp 3728 3730
imp 527 3731
+ 2791 647
= 3733 8
+ 3418 651
= 3735 413
imp 3734 3736
imp 527 3737
all 3738
+ 2800 659
= 3740 8
+ 3426 663
= 3742 217
imp 3741 3743
imp 540 3744
all 3745
all 3746
spec 3443 629 3444
spec 3747 54 3748
spec 3739 1380 3749
spec 3732 0 3750
mp 527 3751 583
+ 2815 693
= 3753 1425
imp 2558 3754
imp 384 3755
+ 2820 701
= 3757 413
imp 2564 3758
imp 384 3759
all 3760
+ 2826 710
= 3762 217
imp 2571 3763
imp 418 3764
all 3765
all 3766
spec 3480 373 3481
spec 3767 54 3768
spec 3761 377 3769
spec 3756 8 3770
mp 384 3771 476
mp 2556 3772 2620
mp 3726 3752 3773
= 3695 3511
imp 2017 3775
imp 3510 3776
= 3705 11
imp 2021 3778
imp 211 3779
all 3780
spec 3521 147 3522
spec 3781 3405 3782
spec 3777 630 3783
mp 3508 3784 3590
mp 2016 3785 2128
subst 3723 3724 1381 3774 3786
refl 3717
law 3788
subst 3722 3717 1381 3787 3789
subst 2483 1381 3717 3790 3074
mp 3720 3721 3791
intro 3792
mp 3704 3719 3793
= 3609 21
imp 3795 83
all 3796
imp 3797 83
= 3620 188
imp 3799 83
all 3800
imp 3801 83
= 3710 3089
imp 3803 83
all 3804
imp 3805 83
imp 166 3806
imp 3802 3807
= 3634 210
imp 3809 83
all 3810
imp 3811 83
= 3639 3102
imp 3813 83
all 3814
imp 3815 83
imp 92 3816
imp 3812 3817
all 3818
+ 208 0
= 3820 96
imp 3821 83
all 3822
imp 3823 83
+ 208 20
+ 3825 0
= 3826 119
imp 3827 83
all 3828
imp 3829 83
imp 92 3830
imp 3824 3831
all 3832
all 3833
spec 128 21 255
spec 3834 11 3835
spec 3819 147 3836
spec 3808 20 3837
= 3620 119
imp 3839 83
all 3840
imp 3841 83
imp 105 3842
imp 116 3843
spec 3142 8 3158
spec 3844 0 3845
= 112 8
imp 3847 83
all 3848
imp 3849 83
imp 1147 3850
spec 94 20 255
spec 3851 8 3852
subst 254 8 20 255 2358
mp 40 3853 3854
mp 101 3846 3855
spec 1850 0 1851
subst 251 0 8 255 3166
mp 88 3857 3858
mp 92 3856 3859
mp 3798 3838 3860
mp 1870 3861 255
mp 3700 3794 3862
mp 2425 2427 3863
intro 3864
mp 1871 1873 3865
mp 105 3694 3866
intro 3867
intro 3868
gen 3869
gen 3870
gen 3871
spec 3207 20 3872
spec 3203 8 3873
spec 3199 0 3874
mp 234 3875 255
mp 251 3876 255
intro 3877
= 239 207
imp 3879 83
all 3880
imp 3881 83
= 11 207
imp 3883 83
all 3884
imp 3885 83
imp 258 3886
imp 3882 3887
= 131 206
imp 3889 83
all 3890
imp 3891 83
= 11 206
imp 3893 83
all 3894
imp 3895 83
imp 251 3896
imp 3892 3897
all 3898
= 131 96
imp 3900 83
all 3901
imp 3902 83
imp 251 273
imp 3903 3904
all 3905
all 3906
+ 301 228
+ 3908 0
= 3909 3089
imp 3910 83
all 3911
imp 3912 83
= 3209 3908
imp 3914 83
all 3915
imp 3916 83
+ 293 238
= 3226 3918
imp 3919 83
all 3920
imp 3921 83
+ 3918 0
= 3923 8
imp 3924 83
all 3925
imp 3926 83
imp 3927 3240
imp 3922 3928
+ 10 130
spec 3257 3930 3260
spec 3929 22 3931
+ 3259 54
= 3933 3930
spec 3915 54 255
+ 3208 54
= 3936 0
= 0 3908
= 3908 0
= 10 375
= 301 599
= 3908 602
imp 601 3942
imp 3941 3943
= 293 8
= 3918 11
imp 607 3946
imp 3945 3947
all 3948
all 1598
spec 194 10 255
spec 3950 130 3951
spec 3949 375 3952
spec 3944 379 3953
= 301 0
+ 2509 852
+ 374 851
= 3957 374
+ 387 857
= 3959 387
+ 2515 860
= 3961 395
imp 3960 3962
imp 527 3963
+ 404 866
= 3965 8
+ 2522 869
= 3967 413
imp 3966 3968
imp 527 3969
all 3970
+ 421 876
= 3972 8
+ 2530 879
= 3974 217
imp 3973 3975
imp 540 3976
all 3977
all 3978
+ 51 437
+ 3980 548
= 3981 217
imp 439 3982
imp 540 3983
all 3984
all 3985
all 3986
spec 564 374 577
spec 3987 851 3988
spec 3979 54 3989
spec 3971 374 3990
spec 3964 0 3991
mp 527 3992 583
+ 482 904
= 3994 482
imp 2064 3995
imp 384 3996
+ 491 909
= 3998 413
imp 2070 3999
imp 384 4000
all 4001
+ 500 915
= 4003 217
imp 2077 4004
imp 418 4005
all 4006
all 4007
spec 517 626 518
spec 4008 54 4009
spec 4002 373 4010
spec 3997 8 4011
mp 384 4012 476
mp 2062 4013 2115
mp 3958 3993 4014
+ 376 387
= 130 4016
+ 4016 0
= 301 4018
imp 88 4019
imp 4017 4020
= 228 8
= 293 11
imp 187 4023
imp 4022 4024
all 4025
+ 238 20
= 4027 11
imp 187 4028
imp 1689 4029
all 4030
all 4031
spec 194 9 255
spec 4032 0 4033
spec 4026 2509 4034
spec 4021 852 4035
mp 2623 4036 2710
mp 939 4037 987
subst 3955 3956 375 4015 4038
mp 3940 3954 4039
mp 597 4040 1215
subst 3939 380 370 596 4041
refl 3930
law 4043
subst 3938 3930 370 4042 4044
+ 1381 853
+ 1388 861
= 4047 398
imp 1942 4048
imp 384 4049
+ 1396 870
= 4051 413
imp 1948 4052
imp 384 4053
all 4054
+ 1405 880
= 4056 217
imp 1955 4057
imp 418 4058
all 4059
all 4060
spec 2742 629 2743
spec 4061 54 4062
spec 4055 369 4063
spec 4050 0 4064
mp 384 4065 476
mp 1940 4066 2014
= 3936 2753
imp 942 4068
imp 3365 4069
+ 3225 54
= 4071 11
imp 942 4072
imp 3369 4073
all 4074
spec 3381 54 3382
spec 4075 1381 4076
spec 4070 853 4077
mp 3364 4078 3597
mp 938 4079 1020
subst 3937 4046 370 4067 4080
subst 3937 370 3930 4045 4081
mp 3934 3935 4082
intro 4083
mp 3917 3932 4084
= 302 188
imp 4086 83
all 4087
imp 4088 83
= 2250 210
imp 4090 83
all 4091
imp 4092 83
= 3923 3102
imp 4094 83
all 4095
imp 4096 83
imp 284 4097
imp 4093 4098
= 2255 3243
imp 4100 83
all 4101
imp 4102 83
+ 317 0
= 4104 3626
imp 4105 83
all 4106
imp 4107 83
imp 92 4108
imp 4103 4109
all 4110
= 2267 96
imp 4112 83
all 4113
imp 4114 83
= 2272 119
imp 4116 83
all 4117
imp 4118 83
imp 92 4119
imp 4115 4120
all 4121
all 4122
spec 128 10 255
spec 4123 21 4124
spec 4111 130 4125
spec 4099 0 4126
= 2250 2326
imp 4128 83
all 4129
imp 4130 83
imp 92 4131
imp 233 4132
+ 4027 0
= 4134 3670
imp 4135 83
all 4136
imp 4137 83
imp 92 4138
imp 3882 4139
all 4140
= 2320 96
imp 4142 83
all 4143
imp 4144 83
= 2325 119
imp 4146 83
all 4147
imp 4148 83
imp 92 4149
imp 4145 4150
all 4151
all 4152
spec 128 9 255
spec 4153 20 4154
spec 4141 0 4155
spec 4133 8 4156
mp 3903 4157 255
mp 158 4158 3686
mp 4089 4127 4159
mp 279 4160 255
mp 3913 4085 4161
mp 3213 3214 4162
intro 4163
mp 280 292 4164
intro 4165
intro 4166
gen 4167
gen 4168
gen 4169
spec 3907 96 4170
spec 3899 20 4171
spec 3888 8 4172
mp 233 4173 255
mp 234 4174 255
mp 250 255 4175
mp 251 3878 4176
intro 4177
mp 233 255 255
mp 234 4178 4179
mp 254 255 4180
intro 4181
mp 253 3196 4182
intro 4183
dne 4184
intro 4185
imp 252 83
imp 246 4187
mp 252 255 255
intro 4189
intro 4190
mp 4188 255 4191
intro 4192
dne 4193
mp 252 4186 4194
intro 4195
mp 246 255 255
intro 4197
intro 4198
mp 4188 255 4199
intro 4200
dne 4201
mp 246 4196 4202
intro 4203
imp 237 83
imp 235 4205
mp 237 255 255
intro 4207
intro 4208
mp 4206 255 4209
intro 4210
dne 4211
mp 237 4204 4212
intro 4213
mp 235 255 255
intro 4215
intro 4216
mp 4206 255 4217
intro 4218
dne 4219
mp 235 4214 4220
intro 4221
intro 4222
gen 4223
gen 4224
gen 4225
gen 4226
intro 4227
v n7
* 4229 8
+ 4230 207
* 206 8
+ 4232 111
+ 4231 4233
= 4234 0
* 208 0
+ 4236 210
+ 4229 206
* 4238 8
+ 4239 3243
= 4240 0
+ 70 210
* 96 8
+ 4243 3243
+ 4243 0
= 4244 4245
refl 4242
law 4247
subst 4246 210 8 255 4248
+ 64 3243
= 4240 4250
refl 4237
law 4252
subst 4251 208 20 255 4253
subst 4241 4242 217 4249 4254
* 0 207
* 0 206
+ 96 111
+ 4257 4258
+ 4256 4259
= 0 4240
+ 4256 4257
+ 4262 4258
* 8 206
* 8 4229
+ 4264 4265
+ 4266 0
+ 4265 0
+ 4264 4268
= 4267 4269
* 20 4229
+ 4271 8
+ 4272 0
+ 4271 11
= 4273 4274
all 4275
spec 26 4256 255
spec 4276 4257 4277
spec 4270 4258 4278
+ 4262 210
+ 4266 3243
= 4281 4267
+ 0 207
= 1831 4283
spec 18 111 255
spec 4284 96 4285
refl 4280
law 4287
subst 4282 210 4258 4286 4288
+ 0 3243
= 4240 4290
= 4239 0
+ 207 206
* 4293 0
+ 206 4229
* 4295 8
= 4296 0
+ 214 212
+ 4232 4230
= 4299 0
+ 4256 212
+ 4264 4230
+ 4264 0
= 4302 4303
* 4229 0
* 0 4229
= 4305 4306
spec 66 206 255
spec 4307 0 4308
refl 4301
law 4310
subst 4304 212 4257 4309 4311
+ 0 4230
= 4299 4313
= 212 4257
spec 66 207 255
spec 4315 0 4316
refl 4298
law 4318
subst 4314 214 4256 4317 4319
subst 4300 4301 4262 4312 4320
* 4295 0
+ 212 4305
= 4322 4323
+ 4229 8
* 4325 0
+ 4305 59
= 4326 4327
all 4328
spec 80 207 255
spec 4329 206 4330
spec 4324 0 4331
subst 4297 4298 4262 4321 4332
= 4239 64
+ 4229 0
+ 0 4229
= 4335 4336
spec 18 206 255
spec 4337 207 4338
refl 4236
law 4340
subst 4334 208 4293 4339 4341
subst 4292 4294 4262 4333 4342
subst 4291 4236 4262 4343 4253
subst 4241 4280 4263 4289 4344
subst 4241 4263 4260 4279 4345
subst 4261 4237 4260 4346 4253
+ 4257 111
+ 4256 96
+ 4348 4349
+ 4265 207
+ 4264 111
+ 4351 4352
= 4353 0
+ 4256 4258
+ 4257 4355
+ 4265 4303
= 4357 4269
v n8
* 20 4359
+ 4360 11
+ 4360 0
+ 8 4362
= 4361 4363
all 4364
spec 37 4257 255
spec 4365 4256 4366
spec 4358 4258 4367
+ 111 4349
+ 4257 4369
+ 207 4352
+ 4265 4371
= 4372 4268
= 4371 0
+ 4256 210
+ 4264 3243
= 4376 4303
refl 4375
law 4378
subst 4377 210 4258 4286 4379
+ 207 4303
+ 4264 1831
= 4381 4382
+ 206 11
+ 8 2399
= 4384 4385
all 4386
spec 37 111 255
spec 4387 4256 4388
spec 4383 96 4389
subst 4374 4375 4355 4380 4390
refl 4370
law 4392
subst 4373 4369 4355 4391 4393
+ 4351 0
+ 4265 1831
= 4395 4396
+ 4360 8
+ 4398 0
= 4399 4361
all 4400
spec 26 4257 255
spec 4401 111 4402
spec 4397 4349 4403
subst 4354 4370 4356 4394 4404
subst 4354 4356 4260 4368 4405
+ 4348 215
+ 4351 4233
= 4408 4395
+ 0 111
= 4233 4410
refl 215
law 4412
subst 4411 214 4256 4317 4413
refl 4407
law 4415
subst 4409 215 4349 4414 4416
+ 0 4233
= 4234 4418
= 4231 4283
refl 213
law 4421
subst 4420 212 4257 4309 4422
refl 216
law 4424
subst 4419 213 4348 4423 4425
subst 4235 4407 4350 4417 4426
subst 4235 4350 4260 4406 4427
subst 4235 4260 4237 4347 4428
subst 4235 4237 217 4255 4429
intro 4430
intro 4431
gen 4432
gen 4433
gen 4434
gen 4435
gen 4436
gen 4437
gen 4438
mp 227 4228 4439
intro 4440
+ 385 8
= 0 4442
= 4442 0
spec 6 0 255
= 4442 16
refl 200
law 4447
subst 4446 199 1 822 4448
subst 4444 5 0 4445 4449
subst 4443 200 0 4450 4448
subst 187 0 200 4451 255
intro 4452
gen 4453
gen 4454
gen 4455
mp 205 4441 4456
intro 4457
spec 18 0 255
spec 17 54 4459
s 2
s 812
= 4462 147
refl 4461
law 4464
subst 4463 2 0 958 4465
addS 0 1
law 4467
subst 784 4461 147 4466 4468
subst 2364 244 147 4469 2366
subst 2017 244 196 4460 4470
gen 4471
mp 198 4458 4472
intro 4473
= 210 0
+ 8 20
+ 20 96
= 4477 28
refl 4476
law 4479
subst 4478 20 0 255 4480
+ 0 96
= 210 4482
refl 188
law 4484
subst 4483 96 8 255 4485
subst 4475 4476 11 4481 4486
intro 4487
intro 4488
gen 4489
gen 4490
gen 4491
gen 4492
mp 195 4474 4493
intro 4494
imp 158 83
spec 179 8 2417
mp 4496 4497 255
mp 166 255 4498
intro 4499
dne 4500
intro 4501
gen 4502
gen 4503
mp 185 4495 4504
intro 4505
imp 251 83
spec 169 0 255
spec 168 8 4508
imp 105 83
imp 4510 273
spec 160 8 255
spec 4511 0 4512
mp 154 4513 255
mp 158 4509 4514
mp 92 255 3859
intro 4516
mp 4507 4515 4517
intro 4518
gen 4519
gen 4520
mp 181 4506 4521
intro 4522
= 131 20
imp 4524 83
all 4525
imp 4526 83
spec 143 8 255
imp 92 279
imp 2309 4529
imp 92 284
imp 243 4531
all 4532
spec 109 9 255
spec 4533 0 4534
spec 4530 8 4535
imp 187 83
imp 4537 279
imp 105 4538
spec 169 8 255
spec 4539 0 4540
mp 92 4541 255
mp 162 4542 255
mp 166 4536 4543
mp 158 4544 255
mp 4527 4528 4545
intro 4546
dne 4547
intro 4548
intro 4549
gen 4550
gen 4551
mp 174 4523 4552
intro 4553
spec 152 0 255
mp 146 4555 255
spec 2311 0 255
= 1812 0
= 0 117
refl 119
law 4560
subst 4559 119 20 255 4561
refl 20
law 4563
subst 258 20 119 4562 4564
= 1812 112
subst 254 8 147 255 2358
+ 54 4482
+ 96 147
+ 111 9
= 0 4570
= 4570 0
+ 96 196
+ 111 2030
= 4574 0
+ 54 97
+ 54 2326
= 4577 196
= 112 4410
spec 18 96 255
spec 4579 0 4580
refl 4576
law 4582
subst 4578 97 4482 4581 4583
+ 111 196
+ 54 112
= 4585 4586
+ 207 11
+ 8 1831
= 4588 4589
all 4590
spec 37 96 255
spec 4591 54 4592
spec 4587 0 4593
subst 4575 4576 4568 4584 4594
= 4570 112
refl 4569
law 4597
subst 4596 147 196 4471 4598
subst 4572 4573 4568 4595 4599
subst 4571 4569 4568 4600 4598
+ 546 0
+ 1154 8
= 4603 0
+ 1154 0
= 4605 4586
+ 2030 0
+ 54 11
= 4607 4608
all 4609
spec 26 54 255
spec 4610 96 4611
spec 4606 0 4612
subst 4604 4576 4568 4584 4613
= 1812 16
spec 4579 54 4580
= 0 1773
= 1773 0
+ 96 1
s 4619
+ 111 1
s 4621
= 4622 147
add0 96
law 4624
refl 4620
law 4626
subst 4623 4619 96 4625 4627
addS 96 1
law 4629
subst 4618 4620 228 4628 4630
refl 612
law 4632
subst 4617 612 228 4631 4633
subst 607 612 546 4616 4634
refl 229
law 4636
subst 4615 228 546 4635 4637
subst 4558 4602 4568 4614 4638
subst 4558 4568 4569 4601 4639
subst 4566 147 8 4567 4640
subst 4558 119 20 4565 4641
mp 2306 4557 4642
intro 4643
mp 2313 255 4644
intro 4645
gen 4646
mp 150 4556 4647
intro 4648
dne 4649
mp 2309 255 4650
intro 4651
= 96 97
subst 251 0 1 255 3166
= 0 4619
refl 1182
law 4656
subst 4655 1182 20 1184 4657
subst 4653 1 0 4654 4658
subst 1147 28 8 255 4659
mp 40 255 4660
intro 4661
dne 4662
mp 2309 255 4663
intro 4664
mp 146 4652 4665
intro 4666
dne 4667
mp 2309 255 4668
intro 4669
gen 4670
mp 91 255 4671
intro 4672
dne 4673
intro 4674
intro 4675
gen 4676
gen 4677
mp 170 4554 4678
intro 4679
= 11 130
imp 4681 83
all 4682
imp 4683 83
imp 182 4684
all 4685
imp 160 4686
all 4687
imp 86 83
= 11 1
imp 4690 83
all 4691
imp 4692 83
imp 4689 4693
all 4694
ind 160
spec 86 0 255
mp 86 255 4697
intro 4698
dne 4699
intro 4700
gen 4701
mp 4695 4696 4702
= 11 238
imp 4704 83
all 4705
imp 4706 83
spec 137 0 255
spec 136 20 4708
imp 3850 83
imp 4710 289
spec 4711 0 255
= 239 9
imp 4713 83
all 4714
imp 4715 83
imp 3850 4716
spec 137 20 255
spec 4717 0 4718
mp 105 4719 255
subst 284 147 8 4567 4720
mp 2309 255 4721
intro 4722
mp 4510 4712 4723
mp 273 4709 4724
subst 4707 147 8 4567 4725
mp 1802 255 4726
intro 4727
gen 4728
mp 150 4556 4729
intro 4730
dne 4731
mp 4684 255 4732
intro 4733
= 11 228
imp 4735 83
all 4736
imp 4737 83
spec 86 9 255
subst 4738 1 0 4654 4739
mp 4684 255 4740
intro 4741
mp 146 4734 4742
intro 4743
dne 4744
intro 4745
gen 4746
intro 4747
gen 4748
mp 4688 4703 4749
mp 161 4680 4750
intro 4751
= 147 1
imp 4753 83
= 9 147
imp 4755 83
all 4756
imp 4757 83
imp 4754 4758
imp 152 4759
all 4760
imp 1726 83
= 1 147
imp 4763 83
all 4764
imp 4765 83
imp 4762 4766
ind 152
mp 1726 255 1732
intro 4769
dne 4770
intro 4771
mp 4767 4768 4772
= 147 147
spec 4756 0 255
refl 147
law 4776
mp 4774 4775 4777
intro 4778
intro 4779
intro 4780
gen 4781
mp 4761 4773 4782
mp 153 4752 4783
intro 4784
nz 0
law 4786
+ 8 147
= 4788 812
+ 0 9
= 4790 2
= 9 1
imp 4791 4792
+ 0 130
= 4794 16
imp 4795 2353
all 4796
spec 49 147 255
spec 4797 1 4798
spec 4793 8 4799
= 2473 0
= 0 1182
refl 812
law 4803
subst 4802 812 8 814 4804
subst 3955 8 812 4805 255
+ 54 16
= 0 301
+ 1026 8
= 4809 0
+ 54 21
= 4811 196
= 28 45
spec 18 8 255
spec 4813 0 4814
refl 4608
law 4816
subst 4812 11 16 4815 4817
+ 1026 0
+ 54 28
= 4819 4820
spec 4610 8 4611
spec 4821 0 4822
subst 4810 4608 4807 4818 4823
= 301 16
spec 4813 54 4814
= 0 320
s 1182
= 4828 147
refl 4462
law 4830
subst 4829 812 8 814 4831
addS 8 1
law 4833
subst 789 4462 9 4832 4834
refl 304
law 4836
subst 4827 304 9 4835 4837
subst 2021 304 2030 4826 4838
refl 10
law 4840
subst 4825 9 2030 4839 4841
subst 3955 4607 4807 4824 4842
subst 4808 10 4807 4843 4841
+ 8 196
+ 20 2030
= 4846 0
+ 20 196
= 4848 4820
+ 96 11
+ 8 97
= 4850 4851
all 4852
spec 37 8 255
spec 4853 54 4854
spec 4849 0 4855
subst 4847 4608 4807 4818 4856
= 2473 28
refl 4788
law 4859
subst 4858 147 196 4471 4860
subst 4801 4845 4807 4857 4861
subst 4801 4807 10 4844 4862
subst 4801 10 812 4806 4863
mp 4789 4800 4864
mp 4753 4787 4865
mp 83 255 4866
intro 4867
gen 4868
mp 141 255 4869
intro 4870
dne 4871
intro 4872
gen 4873
mp 144 4785 4874
intro 4875
= 229 130
imp 4877 83
all 4878
imp 4879 83
spec 4878 0 255
+ 228 8
= 4882 147
= 0 119
refl 28
law 4885
subst 4884 28 8 255 4886
subst 254 8 28 4887 2358
= 4882 0
+ 54 45
s 28
s 119
= 0 4892
= 4892 0
+ 45 54
+ 8 96
+ 4896 54
= 4897 0
+ 0 1026
= 4845 4608
spec 37 0 255
spec 36 54 4901
spec 4900 20 4902
+ 0 320
+ 8 612
= 4905 11
= 97 4482
spec 18 20 255
spec 4907 54 4908
refl 4904
law 4910
subst 4906 320 1026 4909 4911
+ 4896 0
= 4913 4851
spec 26 0 255
spec 25 20 4915
spec 4914 54 4916
subst 4898 4904 4899 4912 4917
subst 4898 4899 4890 4903 4918
s 45
= 0 4897
+ 45 1
s 4922
+ 4896 1
s 4924
= 4925 147
add0 45
law 4927
refl 4923
law 4929
subst 4926 4922 45 4928 4930
addS 45 1
law 4932
subst 4898 4923 4920 4931 4933
refl 4895
law 4935
subst 4921 4895 4920 4934 4936
= 4892 147
spec 4907 0 4908
refl 4891
law 4940
subst 4938 28 45 4939 4941
subst 4894 4920 4895 4937 4942
subst 4894 4895 4890 4919 4943
subst 4893 4891 4890 4944 4941
+ 546 8
= 4946 0
+ 54 119
= 4948 196
refl 4820
law 4950
subst 4949 28 45 4939 4951
= 4602 4576
spec 4610 20 4611
spec 4953 0 4954
subst 4947 4820 4890 4952 4955
= 4882 16
= 0 612
= 612 0
= 4620 147
refl 4828
law 4961
subst 4960 1182 20 1184 4962
addS 20 1
law 4964
subst 4959 4828 130 4963 4965
refl 320
law 4967
subst 4958 320 130 4966 4968
subst 601 320 1026 4909 4969
refl 131
law 4971
subst 4957 130 1026 4970 4972
subst 4889 4819 4890 4956 4973
subst 4889 4890 4891 4945 4974
subst 4883 28 8 4888 4975
mp 132 4881 4976
intro 4977
mp 4880 255 4978
intro 4979
gen 4980
mp 91 255 4981
intro 4982
dne 4983
intro 4984
gen 4985
gen 4986
mp 138 4876 4987
intro 4988
+ 207 96
+ 4990 0
= 4991 117
imp 4992 83
all 4993
imp 4994 83
+ 206 111
+ 4996 0
= 4997 4990
imp 4998 83
all 4999
imp 5000 83
+ 4990 11
= 5002 117
spec 4999 11 255
+ 4996 21
= 5005 4482
= 0 207
= 0 3147
refl 3670
law 5009
subst 5008 3670 111 255 5010
refl 111
law 5012
subst 5007 111 3670 5011 5013
= 5005 3148
= 0 2326
refl 97
law 5017
subst 5016 97 20 255 5018
subst 258 20 97 5019 4564
= 5005 0
+ 96 207
+ 8 5022
+ 0 5023
+ 3670 97
+ 3147 2326
= 0 5026
= 5026 0
+ 8 207
+ 5029 4482
+ 20 206
+ 8 111
+ 5031 5032
= 5033 0
+ 0 5022
+ 8 5035
spec 4853 0 4854
spec 35 5022 5037
+ 207 4482
+ 8 5039
+ 206 5032
+ 20 5041
= 5042 28
= 5041 0
+ 0 4990
+ 8 4996
= 5046 11
+ 0 206
= 2399 5048
spec 18 207 255
spec 5049 96 5050
refl 5045
law 5052
subst 5047 4990 5022 5051 5053
+ 4229 11
+ 8 4335
= 5055 5056
all 5057
spec 37 207 255
spec 5058 0 5059
spec 4386 96 5060
subst 5044 5045 5035 5054 5061
refl 5040
law 5063
subst 5043 5039 5035 5062 5064
+ 5031 0
+ 20 2399
= 5066 5067
+ 119 0
= 5069 4850
all 5070
spec 26 8 255
spec 5071 207 5072
spec 5068 4482 5073
subst 5034 5040 5036 5065 5074
subst 5034 5036 5024 5038 5075
+ 5029 97
+ 5031 2326
= 5078 5066
refl 5077
law 5080
subst 5079 97 4482 4581 5081
+ 0 2326
= 5026 5083
spec 5049 8 5050
refl 5025
law 5086
subst 5084 3670 5029 5085 5087
subst 5028 5077 5030 5082 5088
subst 5028 5030 5024 5076 5089
subst 5027 5025 5024 5090 5087
+ 5022 16
+ 111 206
+ 5093 4476
= 5094 0
+ 0 5029
+ 96 5096
+ 8 5031
+ 111 5098
= 5099 0
+ 96 5029
+ 0 5101
+ 111 5031
+ 8 5103
= 5104 11
+ 111 28
+ 20 112
= 5106 5107
spec 4591 8 4592
spec 5108 207 5109
refl 5102
law 5111
subst 5105 5101 5023 5110 5112
+ 111 11
+ 8 112
= 5114 5115
spec 4591 0 4592
spec 5116 5029 5117
subst 5100 5102 5024 5113 5118
+ 207 16
+ 96 5120
+ 206 4476
+ 111 5122
= 5123 112
= 5122 0
+ 0 3670
+ 8 3147
= 5127 11
refl 5126
law 5129
subst 5128 3670 5029 5085 5130
spec 4386 8 5060
subst 5125 5126 5096 5131 5132
refl 5121
law 5134
subst 5124 5120 5096 5133 5135
+ 5093 0
+ 111 2399
= 5137 5138
+ 3670 0
= 5140 4588
all 5141
spec 26 96 255
spec 5142 207 5143
spec 5139 16 5144
subst 5095 5121 5097 5136 5145
subst 5095 5097 5024 5119 5146
+ 5022 11
+ 5093 21
= 5149 5137
refl 5148
law 5151
subst 5150 11 16 4815 5152
+ 0 21
= 5005 5154
refl 5002
law 5156
subst 5155 4990 5022 5051 5157
subst 5021 5148 5092 5153 5158
subst 5021 5092 5024 5147 5159
subst 5021 5024 5025 5091 5160
subst 5015 97 20 5020 5161
subst 5006 3670 111 5014 5162
mp 5003 5004 5163
intro 5164
mp 5001 255 5165
intro 5166
gen 5167
mp 100 255 5168
intro 5169
dne 5170
mp 4995 255 5171
intro 5172
gen 5173
mp 115 255 5174
intro 5175
dne 5176
intro 5177
intro 5178
gen 5179
gen 5180
gen 5181
gen 5182
mp 129 4989 5183
intro 5184
= 112 20
imp 5186 83
all 5187
imp 5188 83
= 5114 20
spec 1833 11 255
+ 207 21
= 5192 0
= 5192 16
= 0 1836
refl 2326
law 5196
subst 5195 2326 96 255 5197
refl 96
law 5199
subst 262 96 2326 5198 5200
+ 0 5032
+ 2326 0
+ 1836 8
= 0 5204
= 5204 0
+ 5032 0
+ 20 207
+ 5208 8
= 5209 0
+ 8 4410
spec 35 111 5037
+ 20 3670
= 5213 28
spec 4284 0 4285
refl 5115
law 5216
subst 5214 112 4410 5215 5217
+ 5208 0
+ 20 1831
= 5219 5220
spec 5071 111 5072
spec 5221 0 5222
subst 5210 5115 5211 5218 5223
subst 5210 5211 5202 5212 5224
= 5204 16
spec 4284 8 4285
refl 5203
law 5228
subst 5226 2326 5032 5227 5229
subst 5206 5207 5202 5225 5230
subst 5205 5203 5202 5231 5229
+ 111 16
+ 207 4476
= 5234 0
+ 8 1836
= 5236 11
refl 5083
law 5238
subst 5237 2326 5032 5227 5239
spec 4387 0 4388
spec 4590 8 5241
subst 5235 5083 5202 5240 5242
= 5192 1831
refl 5114
law 5245
subst 5244 11 16 4815 5246
subst 5193 5233 5202 5243 5247
subst 5193 5202 5203 5232 5248
subst 5194 2326 96 5201 5249
subst 5193 97 20 5020 5250
mp 5190 5191 5251
intro 5252
mp 1835 255 5253
intro 5254
gen 5255
mp 100 255 5256
intro 5257
dne 5258
mp 5189 255 5259
intro 5260
gen 5261
mp 100 255 5262
intro 5263
dne 5264
intro 5265
intro 5266
gen 5267
gen 5268
gen 5269
mp 110 5185 5270
intro 5271
= 812 0
spec 90 1 255
= 1182 0
subst 5275 8 0 255 814
mp 5273 5274 5276
intro 5277
intro 5278
gen 5279
gen 5280
mp 95 5272 5281
intro 5282
spec 84 0 255
mp 6 5284 4445
intro 5285
gen 5286
mp 87 5283 5287
intro 5288
* 188 8
= 5290 0
* 0 21
* 8 188
= 5293 0
* 0 20
+ 5295 64
* 8 96
* 8 20
+ 5297 5298
= 5299 0
+ 70 64
+ 4243 5298
= 5302 4245
spec 66 0 255
spec 65 8 5304
refl 5301
law 5306
subst 5303 64 59 5305 5307
+ 0 5298
= 5299 5309
spec 65 20 5304
refl 5296
law 5312
subst 5310 5295 70 5311 5313
subst 5300 5301 77 5308 5314
* 8 97
+ 5297 59
= 5316 5317
spec 74 0 255
spec 73 20 5319
spec 5318 8 5320
subst 5294 5296 77 5315 5321
* 188 0
* 0 188
= 5323 5324
spec 66 21 255
spec 5325 0 5326
subst 5291 5292 77 5322 5327
gen 5328
gen 5329
gen 5330
mp 81 5289 5331
intro 5332
* 20 4788
* 20 147
+ 69 5335
= 5334 5336
imp 72 5337
all 5338
* 8 2
* 8 1
+ 59 5341
= 5340 5342
ind 72
* 20 812
= 5345 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5349 5350
* 20 1
= 0 5352
mul0 8
law 5354
refl 5341
law 5356
subst 5353 5341 1 5355 5357
refl 5348
law 5359
subst 5351 1 5341 5358 5360
= 0 5349
add0 59
law 5363
subst 5362 5348 59 5364 5360
subst 5347 5348 5342 5361 5365
= 5345 70
refl 5340
law 5368
subst 5367 2 0 958 5369
subst 5346 59 5342 5366 5370
mp 5343 5344 5371
* 96 2473
= 5373 0
* 20 12
s 21
* 96 5376
= 5377 0
+ 68 20
* 96 21
+ 5380 96
= 5381 0
+ 71 20
* 96 20
+ 5384 4243
+ 5385 96
= 5386 0
+ 70 20
+ 69 5388
+ 4243 96
+ 5384 5390
+ 5384 0
= 5391 5392
* 96 9
= 0 5394
mulS 20 0
law 5396
refl 5335
law 5398
subst 5395 5335 5388 5397 5399
refl 5389
law 5401
subst 5393 5388 5335 5400 5402
+ 5385 0
+ 5384 4245
= 5404 5405
* 111 96
+ 5407 8
+ 5408 0
+ 5407 11
= 5409 5410
all 5411
spec 26 69 255
spec 5412 70 5413
spec 5406 20 5414
subst 5387 5389 5336 5403 5415
= 5381 4482
refl 5379
law 5418
subst 5417 68 71 255 5419
subst 5382 5383 5336 5416 5420
mulS 20 11
law 5422
subst 5378 5379 5336 5421 5423
* 96 0
= 5373 5425
addS 8 0
law 5427
refl 5334
law 5429
subst 5426 4788 12 5428 5430
subst 5374 5375 5336 5424 5431
intro 5432
gen 5433
mp 5339 5372 5434
gen 5435
gen 5436
mp 75 5333 5437
intro 5438
* 8 147
* 147 8
= 5440 5441
imp 65 5442
all 5443
* 0 1
= 5445 51
ind 65
= 5341 0
= 0 376
refl 51
law 5450
subst 5449 51 1 843 5451
mul0 0
law 5453
subst 5448 1 51 5452 5454
mp 5446 5447 5455
* 20 9
= 5457 0
+ 59 8
+ 69 20
= 5460 0
+ 64 8
* 9 20
= 0 5463
spec 62 0 255
spec 61 8 5465
refl 5441
law 5467
subst 5464 5441 5462 5466 5468
= 5460 45
refl 5459
law 5471
subst 5470 59 64 255 5472
subst 5461 5462 5441 5469 5473
mulS 8 0
law 5475
subst 5458 5459 5441 5474 5476
intro 5477
gen 5478
mp 5444 5456 5479
gen 5480
mp 67 5439 5481
intro 5482
* 9 147
+ 5440 147
= 5484 5485
imp 61 5486
all 5487
* 147 1
+ 5445 1
= 5489 5490
ind 61
* 9 1
= 5493 0
+ 5341 1
= 0 5495
add0 5445
law 5497
refl 5490
law 5499
subst 5496 5490 5445 5498 5500
= 0 5341
refl 5445
law 5503
subst 5502 5445 1 5454 5504
subst 1354 5445 5490 5501 5505
mul0 147
law 5507
subst 5494 1 5490 5506 5508
mp 5491 5492 5509
* 130 9
= 5511 0
+ 58 9
* 130 8
+ 5514 130
= 5515 0
+ 60 9
+ 69 8
+ 5518 130
= 5519 0
+ 60 8
s 5521
+ 5518 20
s 5523
= 5524 0
+ 5459 0
s 5526
+ 5460 8
s 5528
= 5529 0
+ 5459 147
+ 5460 9
= 5532 4790
= 0 5457
refl 5440
law 5535
subst 5534 5440 5459 5476 5536
refl 5531
law 5538
subst 5533 5459 5440 5537 5539
= 0 5532
addS 5459 0
law 5542
subst 5541 5531 5527 5543 5539
subst 5530 5531 5485 5540 5544
= 5524 147
+ 5518 0
+ 5350 8
= 5547 5548
+ 5384 8
+ 5550 0
+ 5392 8
= 5551 5552
all 5553
spec 32 59 255
spec 5554 0 5555
spec 5549 8 5556
refl 5522
law 5558
subst 5546 5521 5526 5557 5559
subst 5525 5527 5485 5545 5560
addS 60 8
law 5562
subst 5520 5522 5485 5561 5563
= 5515 4794
refl 5513
law 5566
subst 5565 58 60 255 5567
subst 5516 5517 5485 5564 5568
mulS 9 0
law 5570
subst 5512 5513 5485 5569 5571
intro 5572
gen 5573
mp 5488 5510 5574
gen 5575
mp 63 5483 5576
intro 5577
* 54 147
= 5579 147
imp 56 5580
all 5581
* 54 1
= 5583 1
ind 56
mul0 54
law 5586
mp 5584 5585 5587
* 54 9
= 5589 0
+ 365 54
= 5591 0
s 1121
+ 365 1
s 5594
= 5595 0
s 55
s 365
= 5598 147
refl 5597
law 5600
subst 5599 55 0 255 5601
= 5595 147
add0 55
law 5604
refl 5593
law 5606
subst 5603 1121 55 5605 5607
subst 5596 5597 147 5602 5608
addS 55 1
law 5610
subst 5592 5593 147 5609 5611
mulS 54 0
law 5613
subst 5590 529 147 5612 5614
intro 5615
gen 5616
mp 5582 5588 5617
mp 57 5578 5618
intro 5619
* 1 147
= 5621 1
imp 52 5622
all 5623
* 1 1
= 5625 1
ind 52
mul0 1
law 5628
mp 5626 5627 5629
* 1 9
= 5631 0
+ 376 1
= 5633 0
add0 51
law 5635
subst 5634 51 1 255 5636
mulS 1 0
law 5638
subst 5632 735 1 5637 5639
intro 5640
gen 5641
mp 5624 5630 5642
mp 53 5620 5643
intro 5644
= 97 28
= 96 20
imp 5646 5647
= 112 11
imp 5649 794
all 5650
spec 43 20 255
spec 5651 8 5652
spec 5648 0 5653
= 119 0
= 4896 0
spec 17 8 4459
subst 5656 16 11 5657 255
subst 5655 45 11 5658 4939
mp 39 5654 5659
intro 5660
gen 5661
gen 5662
gen 5663
mp 50 5645 5664
intro 5665
+ 20 147
= 5667 4788
imp 5668 40
imp 41 5669
all 5670
= 812 2
imp 5672 88
ind 41
subst 5275 2 0 958 255
subst 187 812 0 5675 4805
intro 5676
mp 5673 5674 5677
= 4891 12
inj 28 11
law 5680
+ 96 9
= 5682 0
subst 5683 4788 12 5428 255
= 0 5682
addS 20 0
law 5686
refl 5667
law 5688
subst 5685 5667 4891 5687 5689
subst 4894 5667 12 5684 5690
mp 5679 5681 5691
mp 39 255 5692
intro 5693
intro 5694
gen 5695
mp 5671 5678 5696
gen 5697
gen 5698
mp 44 5666 5699
intro 5700
+ 96 21
= 5702 0
+ 4476 0
+ 4477 0
+ 20 97
= 5705 5706
spec 5071 20 5072
spec 5707 0 5708
= 3089 16
spec 4907 8 4908
refl 22
law 5712
subst 5710 21 4476 5711 5713
subst 3391 5704 34 5709 5714
= 0 3089
+ 96 28
= 3609 5717
= 5203 5114
all 5719
spec 26 20 255
spec 5720 8 5721
spec 5718 0 5722
subst 5716 22 23 5723 5713
subst 5703 22 34 5715 5724
gen 5725
gen 5726
gen 5727
mp 38 5701 5728
intro 5729
+ 20 16
+ 119 20
= 0 5732
spec 5720 0 5721
spec 5070 8 5734
refl 29
law 5736
subst 5733 29 5731 5735 5737
= 5702 97
refl 23
law 5740
subst 5739 11 16 4815 5741
subst 5703 5731 29 5738 5742
subst 3391 23 29 5743 5723
gen 5744
gen 5745
gen 5746
mp 33 5730 5747
intro 5748
+ 20 4788
= 3717 5750
imp 24 5751
all 5752
+ 11 1
+ 8 2
= 5754 5755
ind 24
+ 21 1
= 5758 0
= 21 28
= 0 812
refl 2
law 5762
subst 5761 2 0 958 5763
refl 11
law 5765
subst 5760 0 2 5764 5766
add0 11
law 5768
subst 5759 11 5755 5767 5769
mp 5756 5757 5770
s 23
s 5702
= 5773 0
+ 20 12
+ 96 5376
= 5776 97
= 0 2473
subst 5778 4788 12 5428 4860
refl 5775
law 5780
subst 5777 12 4788 5779 5781
= 0 5776
addS 20 11
law 5784
subst 5783 5775 5772 5785 5781
subst 5774 5775 5750 5782 5786
= 3208 147
refl 3259
law 5789
subst 5788 22 23 255 5790
subst 3386 5772 5750 5787 5791
addS 21 0
law 5793
subst 3723 3259 5750 5792 5794
intro 5795
gen 5796
mp 5753 5771 5797
gen 5798
gen 5799
mp 27 5749 5800
intro 5801
+ 147 8
= 4788 5803
imp 17 5804
all 5805
= 2 5
ind 17
= 0 806
refl 5
law 5810
subst 5809 5 0 4445 5811
subst 5273 0 5 5812 958
mp 5807 5808 5813
= 5376 0
s 16
+ 9 20
= 0 5817
spec 14 0 255
spec 13 8 5819
refl 5803
law 5821
subst 5818 5803 5816 5820 5822
= 5376 147
refl 12
law 5825
subst 5824 11 16 255 5826
subst 5815 5816 5803 5823 5827
subst 4801 12 5803 5828 5428
intro 5829
gen 5830
mp 5806 5814 5831
gen 5832
mp 19 5802 5833
intro 5834
+ 9 147
s 4788
= 5836 5837
imp 13 5838
all 5839
+ 147 1
= 5841 4461
ind 13
+ 9 1
= 5844 0
subst 4755 0 2 5764 4777
add0 147
law 5847
subst 5845 147 4461 5846 5848
mp 5842 5843 5849
+ 130 9
= 5851 0
s 10
s 301
= 5854 0
s 12
s 5376
= 5857 147
refl 5856
law 5859
subst 5858 12 4788 5779 5860
= 5854 147
refl 5853
law 5863
subst 5862 10 12 255 5864
subst 5855 5856 5837 5861 5865
addS 9 0
law 5867
subst 5852 5853 5837 5866 5868
intro 5869
gen 5870
mp 5840 5850 5871
gen 5872
mp 15 5835 5873
intro 5874
+ 1 147
= 5876 147
imp 6 5877
all 5878
ind 6
mp 734 5880 820
+ 1 9
= 5882 0
s 5
s 806
= 5885 147
refl 5884
law 5887
subst 5886 5 0 255 5888
addS 1 0
law 5890
subst 5883 5884 147 5889 5891
intro 5892
gen 5893
mp 5879 5881 5894
mp 7 5875 5895
intro 5896
gen 958
mp 4 5897 5898"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → ((n3 + (Nat.succ 0)) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = n0) → False)) → False) → (n3 = n2)) → False)) → False) → (n3 = n1))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → ((n3 + (Nat.succ 0)) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n0)) → (n3 = n2))) → (n3 = n1))))))) :=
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
