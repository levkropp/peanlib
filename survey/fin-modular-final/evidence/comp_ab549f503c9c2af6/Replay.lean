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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
z
s 11
+ 10 12
= 13 0
imp 9 14
+ 4 2
= 16 0
imp 17 6
all 18
imp 19 6
= 10 0
imp 20 21
imp 22 6
imp 15 23
imp 24 6
v n1
v n3
= 26 27
imp 9 28
s 27
= 26 30
imp 20 31
imp 32 6
imp 29 33
imp 34 6
+ 30 2
= 36 10
imp 37 6
all 38
imp 39 6
+ 2 12
= 41 26
imp 40 42
+ 10 2
= 44 27
imp 45 6
all 46
imp 47 6
= 2 26
imp 48 49
imp 50 6
imp 43 51
imp 52 6
= 2 27
imp 53 54
imp 35 55
imp 25 56
all 57
all 58
all 59
all 60
all 61"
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
= 229 207
imp 230 83
all 231
imp 232 83
+ 20 54
= 234 111
imp 233 235
+ 207 0
= 237 111
imp 238 83
all 239
imp 240 83
= 20 111
imp 241 242
= 8 96
imp 233 244
s 96
= 8 246
imp 241 247
+ 246 0
= 249 20
imp 250 83
all 251
imp 252 83
+ 0 54
= 254 8
imp 253 255
= 28 96
imp 257 83
all 258
imp 259 83
= 0 8
imp 260 261
imp 233 83
= 0 96
hyp
= 20 228
= 254 20
= 0 111
imp 267 268
imp 266 269
s 207
= 8 271
= 0 207
imp 255 273
imp 272 274
all 275
= 8 130
= 0 20
imp 255 278
imp 277 279
all 280
all 281
= 11 96
imp 283 83
all 284
imp 285 83
spec 173 0 265
spec 172 20 287
= 249 8
imp 289 83
all 290
imp 291 83
imp 292 83
= 229 8
imp 294 83
all 295
imp 296 83
imp 297 83
= 11 111
imp 299 83
all 300
imp 301 83
imp 298 302
spec 184 20 265
spec 303 0 304
+ 246 20
+ 306 8
s 307
+ 308 0
= 309 307
imp 310 83
all 311
imp 312 83
+ 130 8
+ 314 0
spec 143 315 265
+ 8 54
+ 20 317
+ 318 246
+ 319 0
= 320 307
imp 321 83
all 322
imp 323 83
= 309 319
imp 325 83
all 326
imp 327 83
+ 228 96
+ 329 20
s 330
+ 331 0
+ 96 234
+ 333 228
= 332 334
imp 335 83
all 336
imp 337 83
+ 334 0
= 339 8
imp 340 83
all 341
imp 342 83
= 332 8
imp 344 83
all 345
imp 346 83
imp 343 347
imp 338 348
+ 271 111
+ 350 96
s 351
+ 352 0
= 353 20
imp 354 83
all 355
imp 356 83
= 353 8
imp 358 83
all 359
imp 360 83
imp 92 361
imp 357 362
all 363
+ 8 254
+ 365 130
s 315
spec 109 367 265
spec 364 366 368
spec 349 315 369
+ 367 1
= 371 366
spec 326 1 265
+ 308 1
= 374 0
* 54 8
* 54 20
s 54
+ 377 378
+ 376 379
+ 55 380
= 0 319
= 319 0
+ 199 54
+ 376 384
+ 55 385
* 1 8
+ 377 54
+ 387 388
+ 51 389
+ 386 390
+ 385 389
= 392 380
+ 54 1
= 394 54
* 1 96
+ 396 54
+ 377 397
* 54 96
+ 399 54
+ 199 400
+ 398 401
+ 399 378
+ 377 403
= 402 404
+ 55 398
+ 51 401
+ 406 407
+ 55 404
= 408 409
imp 405 410
imp 395 411
* 1 111
+ 413 54
+ 399 414
* 54 111
+ 416 54
+ 396 417
+ 415 418
= 419 8
+ 55 415
+ 51 418
+ 421 422
+ 55 8
= 423 424
imp 420 425
imp 395 426
all 427
= 394 20
* 1 207
+ 430 54
+ 416 431
* 54 207
+ 433 54
+ 413 434
+ 432 435
= 436 8
+ 55 432
+ 51 435
+ 438 439
= 440 217
imp 437 441
imp 429 442
all 443
all 444
* 1 206
+ 446 54
+ 433 447
+ 448 96
= 449 8
+ 55 448
+ 51 96
+ 451 452
= 453 217
imp 450 454
imp 429 455
all 456
all 457
all 458
+ 55 111
+ 460 452
= 461 217
imp 211 462
imp 429 463
all 464
all 465
all 466
all 467
+ 54 207
= 469 20
+ 460 215
= 471 217
imp 211 472
imp 470 473
all 474
all 475
all 476
all 477
all 478
spec 226 54 265
spec 479 1 480
spec 468 385 481
spec 459 389 482
spec 445 54 483
spec 428 380 484
spec 412 0 485
spec 3 54 265
mp 395 486 487
+ 384 388
= 489 379
+ 397 400
= 491 403
+ 55 397
+ 51 400
+ 493 494
+ 55 403
= 495 496
imp 492 497
imp 395 498
+ 414 417
= 500 8
+ 55 414
+ 51 417
+ 502 503
= 504 424
imp 501 505
imp 395 506
all 507
+ 431 434
= 509 8
+ 55 431
+ 51 434
+ 511 512
= 513 217
imp 510 514
imp 429 515
all 516
all 517
+ 447 96
= 519 8
+ 55 447
+ 521 452
= 522 217
imp 520 523
imp 429 524
all 525
all 526
all 527
spec 468 384 481
spec 528 388 529
spec 518 54 530
spec 508 379 531
spec 499 8 532
mp 395 533 487
+ 54 54
= 535 378
+ 1 54
= 537 54
+ 51 54
+ 55 54
+ 539 540
+ 55 378
= 541 542
imp 536 543
imp 538 544
= 535 8
= 541 424
imp 546 547
imp 538 548
all 549
= 537 20
= 541 217
imp 546 552
imp 551 553
all 554
all 555
+ 54 96
= 557 8
+ 55 96
+ 539 559
= 560 217
imp 558 561
imp 551 562
all 563
all 564
all 565
+ 51 111
+ 567 559
= 568 217
imp 211 569
imp 551 570
all 571
all 572
all 573
all 574
+ 1 207
= 576 20
+ 567 215
= 578 217
imp 211 579
imp 577 580
all 581
all 582
all 583
all 584
all 585
spec 226 1 265
spec 586 54 587
spec 575 54 588
spec 566 54 589
spec 556 54 590
spec 550 378 591
spec 545 20 592
spec 6 54 265
mp 538 593 594
= 535 0
s 394
= 597 147
refl 597
law 599
subst 598 394 54 487 600
addS 54 1
law 602
subst 596 597 378 601 603
mp 536 595 604
mp 490 534 605
mp 393 488 606
= 130 390
= 365 386
+ 376 398
= 318 610
= 246 0
+ 610 0
= 319 613
imp 612 614
imp 611 615
= 333 8
= 228 0
= 334 11
imp 618 619
imp 617 620
all 621
+ 96 54
+ 111 623
= 624 8
+ 624 20
= 626 11
imp 187 627
imp 625 628
all 629
all 630
spec 194 365 265
spec 631 130 632
spec 622 386 633
spec 616 390 634
= 318 0
+ 199 1
+ 376 637
+ 51 638
+ 387 384
+ 55 640
+ 639 641
+ 638 640
= 643 385
+ 396 1
+ 377 645
+ 199 397
+ 646 647
= 648 398
+ 51 646
+ 55 647
+ 650 651
= 652 406
imp 649 653
imp 538 654
+ 413 1
+ 399 656
+ 396 414
+ 657 658
= 659 8
+ 51 657
+ 55 658
+ 661 662
= 663 424
imp 660 664
imp 538 665
all 666
+ 430 1
+ 416 668
+ 413 431
+ 669 670
= 671 8
+ 51 669
+ 55 670
+ 673 674
= 675 217
imp 672 676
imp 551 677
all 678
all 679
+ 446 1
+ 433 681
+ 682 96
= 683 8
+ 51 682
+ 685 559
= 686 217
imp 684 687
imp 551 688
all 689
all 690
all 691
spec 575 638 588
spec 692 640 693
spec 680 54 694
spec 667 385 695
spec 655 0 696
mp 538 697 594
+ 637 384
= 699 384
+ 645 397
= 701 397
+ 55 645
+ 51 397
+ 703 704
= 705 493
imp 702 706
imp 395 707
+ 656 414
= 709 8
+ 55 656
+ 51 414
+ 711 712
= 713 424
imp 710 714
imp 395 715
all 716
+ 668 431
= 718 8
+ 55 668
+ 51 431
+ 720 721
= 722 217
imp 719 723
imp 429 724
all 725
all 726
+ 681 96
= 728 8
+ 55 681
+ 730 452
= 731 217
imp 729 732
imp 429 733
all 734
all 735
all 736
spec 468 637 481
spec 737 384 738
spec 727 54 739
spec 717 384 740
spec 708 8 741
mp 395 742 487
+ 1 1
= 744 1
+ 51 1
+ 746 539
= 747 539
imp 538 748
imp 745 749
= 537 8
+ 51 8
= 747 752
imp 751 753
imp 745 754
all 755
= 744 20
= 747 217
imp 751 758
imp 757 759
all 760
all 761
+ 1 96
= 763 8
+ 746 452
= 765 217
imp 764 766
imp 757 767
all 768
all 769
all 770
+ 567 452
= 772 217
imp 211 773
imp 757 774
all 775
all 776
all 777
all 778
spec 586 1 587
spec 779 1 780
spec 771 54 781
spec 762 1 782
spec 756 54 783
spec 750 20 784
spec 3 1 265
mp 745 785 786
mp 538 787 594
mp 700 743 788
mp 644 698 789
= 254 641
= 8 639
+ 387 646
= 20 793
= 317 0
+ 793 0
= 318 796
imp 795 797
imp 794 798
= 234 0
= 333 11
imp 800 801
imp 186 802
all 803
= 111 8
= 117 11
imp 187 806
imp 805 807
all 808
all 809
spec 194 8 265
spec 810 254 811
spec 804 639 812
spec 799 641 813
= 0 793
= 793 0
+ 1 8
spec 6 8 265
+ 1 638
+ 1 646
= 820 5
= 646 0
+ 8 1
add0 8
law 824
+ 8 637
+ 20 645
= 827 28
= 645 0
add0 1
law 830
= 645 2
spec 52 20 265
refl 637
law 834
subst 832 199 1 833 835
subst 829 744 1 831 836
refl 826
law 838
subst 828 637 1 837 839
+ 0 645
= 646 841
spec 56 8 265
refl 638
law 844
subst 842 376 8 843 845
subst 822 826 823 840 846
subst 822 823 8 825 847
refl 819
law 849
subst 821 638 8 848 850
+ 0 646
= 793 852
spec 52 0 265
refl 639
law 855
subst 853 51 1 854 856
subst 816 819 817 851 857
subst 816 817 8 818 858
subst 815 639 8 859 856
mp 792 814 860
+ 387 637
+ 55 862
+ 51 640
+ 863 864
+ 862 640
= 866 640
+ 199 645
+ 868 647
= 869 647
+ 55 868
+ 51 647
+ 871 872
= 873 651
imp 870 874
imp 395 875
+ 396 656
+ 877 658
= 878 8
+ 55 877
+ 51 658
+ 880 881
= 882 424
imp 879 883
imp 395 884
all 885
+ 413 668
+ 887 670
= 888 8
+ 55 887
+ 51 670
+ 890 891
= 892 217
imp 889 893
imp 429 894
all 895
all 896
+ 430 681
+ 898 96
= 899 8
+ 55 898
+ 901 452
= 902 217
imp 900 903
imp 429 904
all 905
all 906
all 907
spec 468 862 481
spec 908 640 909
spec 897 54 910
spec 886 640 911
spec 876 0 912
mp 395 913 487
+ 51 645
+ 915 704
= 916 704
imp 702 917
imp 745 918
+ 51 656
+ 920 712
= 921 752
imp 710 922
imp 745 923
all 924
+ 51 668
+ 926 721
= 927 217
imp 719 928
imp 757 929
all 930
all 931
+ 51 681
+ 933 452
= 934 217
imp 729 935
imp 757 936
all 937
all 938
all 939
spec 779 637 780
spec 940 384 941
spec 932 1 942
spec 925 384 943
spec 919 8 944
mp 745 945 786
mp 700 946 788
mp 867 914 947
= 54 864
= 0 863
+ 376 868
= 8 951
= 54 0
+ 951 0
= 317 954
imp 953 955
imp 952 956
= 234 11
imp 953 958
imp 40 959
all 960
spec 194 0 265
spec 193 54 962
spec 961 863 963
spec 957 864 964
= 0 951
= 951 0
add0 0
law 968
+ 0 862
+ 8 868
= 971 11
= 868 0
+ 1 637
+ 1 645
= 975 5
refl 974
law 977
subst 976 637 1 837 978
= 868 841
spec 52 8 265
refl 862
law 982
subst 980 387 1 981 983
subst 973 974 744 979 984
subst 973 744 1 831 985
refl 970
law 987
subst 972 862 1 986 988
+ 0 868
= 951 990
spec 56 0 265
refl 863
law 993
subst 991 55 0 992 994
subst 967 970 2 989 995
subst 967 2 0 969 996
subst 966 863 0 997 994
mp 950 965 998
= 54 640
+ 387 0
= 54 1001
imp 953 1002
spec 204 0 265
spec 203 54 1004
spec 1003 640 1005
= 54 384
= 54 200
imp 953 1008
+ 396 0
= 8 1010
imp 88 1011
all 1012
spec 204 8 265
spec 1013 54 1014
spec 1009 384 1015
= 54 54
= 54 1010
imp 953 1018
+ 413 0
= 8 1020
imp 88 1021
all 1022
spec 204 20 265
spec 1023 54 1024
spec 1019 54 1025
refl 54
law 1027
mp 1017 1026 1028
mp 1007 1016 1029
mp 1000 1006 1030
mp 949 999 1031
subst 795 865 641 948 1032
mp 791 861 1033
subst 636 642 386 790 1034
mp 609 635 1035
+ 54 20
= 557 0
+ 377 1
+ 387 1039
+ 51 1040
+ 864 1041
+ 640 1040
= 1043 389
+ 399 1
+ 199 1045
+ 647 1046
= 1047 401
+ 51 1046
+ 872 1049
= 1050 407
imp 1048 1051
imp 745 1052
+ 416 1
+ 396 1054
+ 658 1055
= 1056 8
+ 51 1055
+ 881 1058
= 1059 752
imp 1057 1060
imp 745 1061
all 1062
+ 433 1
+ 413 1064
+ 670 1065
= 1066 8
+ 51 1065
+ 891 1068
= 1069 217
imp 1067 1070
imp 757 1071
all 1072
all 1073
+ 430 447
+ 1075 96
= 1076 8
+ 51 1075
+ 1078 452
= 1079 217
imp 1077 1080
imp 757 1081
all 1082
all 1083
all 1084
spec 779 640 780
spec 1085 1040 1086
spec 1074 1 1087
spec 1063 389 1088
spec 1053 0 1089
mp 745 1090 786
+ 384 1039
= 1092 388
+ 397 1045
= 1094 400
+ 51 1045
+ 704 1096
= 1097 494
imp 1095 1098
imp 745 1099
+ 414 1054
= 1101 8
+ 51 1054
+ 712 1103
= 1104 752
imp 1102 1105
imp 745 1106
all 1107
+ 431 1064
= 1109 8
+ 51 1064
+ 721 1111
= 1112 217
imp 1110 1113
imp 757 1114
all 1115
all 1116
+ 51 447
+ 1118 452
= 1119 217
imp 520 1120
imp 757 1121
all 1122
all 1123
all 1124
spec 779 384 780
spec 1125 1039 1126
spec 1117 1 1127
spec 1108 388 1128
spec 1100 8 1129
mp 745 1130 786
+ 55 1
+ 539 1132
= 1133 540
imp 395 1134
imp 538 1135
= 394 8
= 1133 424
imp 1137 1138
imp 538 1139
all 1140
= 1133 217
imp 1137 1142
imp 551 1143
all 1144
all 1145
spec 566 1 589
spec 1146 54 1147
spec 1141 54 1148
spec 1136 20 1149
mp 538 1150 594
mp 395 1151 487
mp 1093 1131 1152
mp 1044 1091 1153
= 20 1041
+ 387 647
= 54 1156
= 96 0
+ 1156 0
= 557 1159
imp 1158 1160
imp 1157 1161
= 54 8
= 111 0
+ 54 111
= 1165 11
imp 1164 1166
imp 1163 1167
all 1168
= 1037 11
imp 187 1170
imp 1163 1171
all 1172
all 1173
spec 194 54 265
spec 1174 20 1175
spec 1169 864 1176
spec 1162 1041 1177
mp 949 1178 1031
+ 387 1046
= 0 1180
= 1180 0
+ 1 20
spec 6 20 265
+ 1 1040
+ 1 1046
= 1186 5
= 1046 0
+ 1 1039
+ 1 1045
= 1190 5
= 1045 0
+ 20 1
add0 20
law 1194
= 1045 2
spec 56 20 265
refl 1039
law 1198
subst 1196 377 20 1197 1199
subst 1192 1193 20 1195 1200
refl 1189
law 1202
subst 1191 1039 20 1201 1203
+ 0 1045
= 1046 1205
refl 1040
law 1207
subst 1206 387 1 981 1208
subst 1188 1189 1183 1204 1209
subst 1188 1183 20 1184 1210
refl 1185
law 1212
subst 1187 1040 20 1211 1213
+ 0 1046
= 1180 1215
refl 1041
law 1217
subst 1216 51 1 854 1218
subst 1182 1185 1183 1214 1219
subst 1182 1183 20 1184 1220
subst 1181 1041 20 1221 1218
mp 1155 1179 1222
subst 1038 1042 390 1154 1223
spec 197 20 265
subst 612 1037 390 1224 1225
mp 608 1036 1226
subst 383 391 381 607 1227
refl 366
law 1229
subst 382 366 381 1228 1230
+ 51 862
+ 381 1232
+ 380 862
= 1234 380
+ 404 868
= 1236 404
+ 51 868
+ 409 1238
= 1239 409
imp 1237 1240
imp 395 1241
+ 416 378
+ 399 1243
+ 1244 877
= 1245 8
+ 55 1244
+ 51 877
+ 1247 1248
= 1249 424
imp 1246 1250
imp 395 1251
all 1252
+ 433 378
+ 416 1254
+ 1255 887
= 1256 8
+ 55 1255
+ 51 887
+ 1258 1259
= 1260 217
imp 1257 1261
imp 429 1262
all 1263
all 1264
* 54 206
+ 1266 378
+ 433 1267
+ 1268 96
= 1269 8
+ 55 1268
+ 1271 452
= 1272 217
imp 1270 1273
imp 429 1274
all 1275
all 1276
all 1277
spec 468 380 481
spec 1278 862 1279
spec 1265 54 1280
spec 1253 380 1281
spec 1242 0 1282
mp 395 1283 487
+ 379 637
= 1285 379
+ 403 645
= 1287 403
+ 496 915
= 1289 496
imp 1288 1290
imp 395 1291
+ 1243 656
= 1293 8
+ 55 1243
+ 1295 920
= 1296 424
imp 1294 1297
imp 395 1298
all 1299
+ 1254 668
= 1301 8
+ 55 1254
+ 1303 926
= 1304 217
imp 1302 1305
imp 429 1306
all 1307
all 1308
+ 1267 96
= 1310 8
+ 55 1267
+ 1312 452
= 1313 217
imp 1311 1314
imp 429 1315
all 1316
all 1317
all 1318
spec 468 379 481
spec 1319 637 1320
spec 1309 54 1321
spec 1300 379 1322
spec 1292 8 1323
mp 395 1324 487
+ 378 1
= 1326 378
+ 542 746
= 1328 542
imp 1327 1329
imp 395 1330
= 1326 8
= 1328 424
imp 1332 1333
imp 395 1334
all 1335
= 1328 217
imp 1332 1337
imp 429 1338
all 1339
all 1340
+ 378 96
= 1342 8
+ 542 452
= 1344 217
imp 1343 1345
imp 429 1346
all 1347
all 1348
all 1349
spec 468 378 481
spec 1350 1 1351
spec 1341 54 1352
spec 1336 378 1353
spec 1331 20 1354
mp 395 1355 487
spec 3 378 265
mp 1327 1356 1357
mp 1286 1325 1358
mp 1235 1284 1359
= 1 1232
= 367 381
+ 376 404
= 308 1363
= 1 0
+ 1363 0
= 374 1366
imp 1365 1367
imp 1364 1368
= 331 8
+ 331 1
= 1371 11
imp 1365 1372
imp 1370 1373
all 1374
= 352 8
+ 352 20
= 1377 11
imp 187 1378
imp 1376 1379
all 1380
all 1381
spec 194 367 265
spec 1382 1 1383
spec 1375 381 1384
spec 1369 1232 1385
= 308 0
+ 54 315
+ 54 307
= 1389 0
+ 376 388
+ 55 1391
+ 864 1392
+ 640 1391
= 1394 380
+ 377 400
+ 647 1396
= 1397 404
+ 55 1396
+ 872 1399
= 1400 409
imp 1398 1401
imp 538 1402
+ 399 417
+ 658 1404
= 1405 8
+ 55 1404
+ 881 1407
= 1408 424
imp 1406 1409
imp 538 1410
all 1411
+ 416 434
+ 670 1413
= 1414 8
+ 55 1413
+ 891 1416
= 1417 217
imp 1415 1418
imp 551 1419
all 1420
all 1421
+ 1078 559
= 1423 217
imp 1077 1424
imp 551 1425
all 1426
all 1427
all 1428
spec 575 640 588
spec 1429 1391 1430
spec 1422 54 1431
spec 1412 380 1432
spec 1403 0 1433
mp 538 1434 594
+ 55 400
+ 704 1436
= 1437 496
imp 492 1438
imp 538 1439
+ 55 417
+ 712 1441
= 1442 424
imp 501 1443
imp 538 1444
all 1445
+ 55 434
+ 721 1447
= 1448 217
imp 510 1449
imp 551 1450
all 1451
all 1452
+ 1118 559
= 1454 217
imp 520 1455
imp 551 1456
all 1457
all 1458
all 1459
spec 575 384 588
spec 1460 388 1461
spec 1453 54 1462
spec 1446 379 1463
spec 1440 8 1464
mp 538 1465 594
mp 490 1466 605
mp 1395 1435 1467
= 315 1392
= 307 0
= 1389 1159
imp 1470 1471
imp 1157 1472
= 330 0
+ 54 330
= 1475 11
imp 1474 1476
imp 1163 1477
all 1478
spec 1174 315 1175
spec 1479 864 1480
spec 1473 1392 1481
mp 949 1482 1031
+ 51 1391
+ 1484 863
+ 1391 862
= 1486 1391
+ 1396 868
= 1488 1396
+ 51 1396
+ 1490 871
= 1491 1399
imp 1489 1492
imp 538 1493
+ 1404 877
= 1495 8
+ 51 1404
+ 1497 880
= 1498 424
imp 1496 1499
imp 538 1500
all 1501
+ 1413 887
= 1503 8
+ 51 1413
+ 1505 890
= 1506 217
imp 1504 1507
imp 551 1508
all 1509
all 1510
+ 1266 54
+ 433 1512
+ 1513 96
= 1514 8
+ 51 1513
+ 1516 559
= 1517 217
imp 1515 1518
imp 551 1519
all 1520
all 1521
all 1522
spec 575 1391 588
spec 1523 862 1524
spec 1511 54 1525
spec 1502 1391 1526
spec 1494 0 1527
mp 538 1528 594
+ 388 637
= 1530 388
+ 400 645
= 1532 400
+ 1436 915
= 1534 1436
imp 1533 1535
imp 395 1536
+ 417 656
= 1538 8
+ 1441 920
= 1540 424
imp 1539 1541
imp 395 1542
all 1543
+ 434 668
= 1545 8
+ 1447 926
= 1547 217
imp 1546 1548
imp 429 1549
all 1550
all 1551
+ 1512 96
= 1553 8
+ 55 1512
+ 1555 452
= 1556 217
imp 1554 1557
imp 429 1558
all 1559
all 1560
all 1561
spec 468 388 481
spec 1562 637 1563
spec 1552 54 1564
spec 1544 388 1565
spec 1537 8 1566
mp 395 1567 487
+ 540 746
= 1569 540
imp 395 1570
imp 395 1571
= 1569 424
imp 1137 1573
imp 395 1574
all 1575
= 1569 217
imp 1137 1577
imp 429 1578
all 1579
all 1580
+ 540 452
= 1582 217
imp 558 1583
imp 429 1584
all 1585
all 1586
all 1587
spec 468 54 481
spec 1588 1 1589
spec 1581 54 1590
spec 1576 54 1591
spec 1572 20 1592
mp 395 1593 487
mp 395 1594 487
mp 1531 1568 1595
mp 1487 1529 1596
= 314 1484
+ 387 1396
= 306 1599
+ 1599 0
= 307 1601
imp 88 1602
imp 1600 1603
= 329 8
= 330 11
imp 187 1606
imp 1605 1607
all 1608
= 350 8
+ 350 20
= 1611 11
imp 187 1612
imp 1610 1613
all 1614
all 1615
spec 194 314 265
spec 1616 0 1617
spec 1609 1484 1618
spec 1604 863 1619
= 306 0
+ 390 639
+ 389 638
= 1623 1391
+ 401 646
= 1625 1396
+ 407 650
= 1627 1490
imp 1626 1628
imp 745 1629
+ 418 657
= 1631 8
+ 422 661
= 1633 752
imp 1632 1634
imp 745 1635
all 1636
+ 435 669
= 1638 8
+ 439 673
= 1640 217
imp 1639 1641
imp 757 1642
all 1643
all 1644
+ 430 1512
+ 1646 96
= 1647 8
+ 51 1646
+ 1649 452
= 1650 217
imp 1648 1651
imp 757 1652
all 1653
all 1654
all 1655
spec 779 389 780
spec 1656 638 1657
spec 1645 1 1658
spec 1637 1391 1659
spec 1630 0 1660
mp 745 1661 786
+ 494 703
= 1663 1436
imp 1533 1664
imp 538 1665
+ 503 711
= 1667 424
imp 1539 1668
imp 538 1669
all 1670
+ 512 720
= 1672 217
imp 1546 1673
imp 551 1674
all 1675
all 1676
+ 51 1512
+ 1678 559
= 1679 217
imp 1554 1680
imp 551 1681
all 1682
all 1683
all 1684
spec 575 388 588
spec 1685 637 1686
spec 1677 54 1687
spec 1671 388 1688
spec 1666 8 1689
mp 538 1690 594
mp 1531 1691 1595
mp 1624 1662 1692
+ 387 401
= 246 1694
+ 1694 0
= 306 1696
imp 187 1697
imp 1695 1698
= 228 8
= 329 11
imp 1158 1701
imp 1700 1702
all 1703
= 271 8
+ 271 20
= 1706 11
imp 187 1707
imp 1705 1708
all 1709
all 1710
spec 194 130 265
spec 1711 8 1712
spec 1704 390 1713
spec 1699 639 1714
mp 608 1715 1226
mp 792 1716 860
subst 1621 1622 1484 1693 1717
mp 1598 1620 1718
mp 950 1719 998
subst 1470 1485 1392 1597 1720
mp 1469 1483 1721
subst 1390 1393 381 1468 1722
spec 197 315 265
subst 1387 1388 381 1723 1724
mp 1362 1386 1725
= 1 862
= 1 1001
imp 1365 1728
spec 203 1 1004
spec 1729 862 1730
= 1 637
= 1 200
imp 1365 1733
spec 1013 1 1014
spec 1734 637 1735
= 1 1
= 1 1010
imp 1365 1738
spec 1023 1 1024
spec 1739 1 1740
refl 1
law 1742
mp 1737 1741 1743
mp 1732 1736 1744
mp 1727 1731 1745
mp 1361 1726 1746
subst 375 1233 381 1360 1747
subst 375 381 366 1231 1748
mp 372 373 1749
intro 1750
mp 328 370 1751
+ 318 0
= 1753 306
imp 1754 83
all 1755
imp 1756 83
+ 333 0
= 1758 329
imp 1759 83
all 1760
imp 1761 83
+ 329 8
= 339 1763
imp 1764 83
all 1765
imp 1766 83
imp 297 1767
imp 1762 1768
+ 624 0
= 1770 350
imp 1771 83
all 1772
imp 1773 83
+ 626 0
+ 350 8
= 1775 1776
imp 1777 83
all 1778
imp 1779 83
imp 92 1780
imp 1774 1781
all 1782
+ 111 54
+ 207 1784
+ 1785 0
= 1786 96
imp 1787 83
all 1788
imp 1789 83
+ 1785 20
+ 1791 0
= 1792 119
imp 1793 83
all 1794
imp 1795 83
imp 92 1796
imp 1790 1797
all 1798
all 1799
spec 128 365 265
spec 1800 314 1801
spec 1783 130 1802
spec 1769 0 1803
+ 317 0
= 1805 20
imp 1806 83
all 1807
imp 1808 83
= 28 246
imp 1810 83
all 1811
imp 1812 83
= 97 228
imp 1814 83
all 1815
imp 1816 83
+ 234 0
= 1818 8
imp 1819 83
all 1820
imp 1821 83
+ 228 8
= 1758 1823
imp 1824 83
all 1825
imp 1826 83
imp 1822 1827
imp 1817 1828
= 112 271
imp 1830 83
all 1831
imp 1832 83
+ 271 8
= 118 1834
imp 1835 83
all 1836
imp 1837 83
imp 92 1838
imp 1833 1839
all 1840
= 237 96
imp 1842 83
all 1843
imp 1844 83
+ 207 20
+ 1846 0
= 1847 119
imp 1848 83
all 1849
imp 1850 83
imp 92 1851
imp 1845 1852
all 1853
all 1854
spec 128 8 265
spec 1855 130 1856
spec 1841 254 1857
spec 1829 8 1858
imp 187 105
spec 94 8 265
spec 1860 130 1861
mp 277 1862 265
mp 1813 1859 1863
imp 795 1822
spec 94 254 265
spec 1865 8 1866
mp 255 1867 265
mp 1809 1864 1868
mp 1757 1804 1869
mp 292 1870 265
mp 324 1752 1871
mp 313 316 1872
intro 1873
mp 293 305 1874
mp 286 288 1875
= 10 96
imp 1877 83
all 1878
imp 1879 83
imp 1880 83
spec 184 0 265
spec 183 20 1882
+ 318 96
s 1884
+ 1885 0
= 1886 1884
imp 1887 83
all 1888
imp 1889 83
+ 365 20
spec 143 1891 265
+ 306 9
+ 1893 0
= 1894 1884
imp 1895 83
all 1896
imp 1897 83
= 1886 1893
imp 1899 83
all 1900
imp 1901 83
+ 333 111
s 1903
+ 1904 0
+ 329 130
= 1905 1906
imp 1907 83
all 1908
imp 1909 83
+ 1906 0
= 1911 8
imp 1912 83
all 1913
imp 1914 83
= 1905 8
imp 1916 83
all 1917
imp 1918 83
imp 1915 1919
imp 1910 1920
+ 624 207
s 1922
+ 1923 0
= 1924 20
imp 1925 83
all 1926
imp 1927 83
= 1924 8
imp 1929 83
all 1930
imp 1931 83
imp 92 1932
imp 1928 1933
all 1934
+ 314 147
s 1891
spec 109 1937 265
spec 1935 1936 1938
spec 1921 1891 1939
+ 1937 1
= 1941 1936
spec 1900 1 265
+ 1885 1
= 1944 0
= 0 1893
= 1893 0
+ 1484 641
+ 1391 640
= 1949 380
+ 1396 647
= 1951 404
+ 1490 651
= 1953 409
imp 1952 1954
imp 538 1955
+ 1404 658
= 1957 8
+ 1497 662
= 1959 424
imp 1958 1960
imp 538 1961
all 1962
+ 1413 670
= 1964 8
+ 1505 674
= 1966 217
imp 1965 1967
imp 551 1968
all 1969
all 1970
spec 1523 640 1524
spec 1971 54 1972
spec 1963 380 1973
spec 1956 0 1974
mp 538 1975 594
+ 388 384
= 1977 379
+ 400 397
= 1979 403
+ 1436 704
= 1981 496
imp 1980 1982
imp 395 1983
+ 417 414
= 1985 8
+ 1441 712
= 1987 424
imp 1986 1988
imp 395 1989
all 1990
+ 434 431
= 1992 8
+ 1447 721
= 1994 217
imp 1993 1995
imp 429 1996
all 1997
all 1998
spec 1562 384 1563
spec 1999 54 2000
spec 1991 379 2001
spec 1984 8 2002
mp 395 2003 487
+ 540 539
= 2005 542
imp 536 2006
imp 395 2007
= 2005 424
imp 546 2009
imp 395 2010
all 2011
= 2005 217
imp 546 2013
imp 429 2014
all 2015
all 2016
spec 1588 54 1589
spec 2017 54 2018
spec 2012 378 2019
spec 2008 20 2020
mp 395 2021 487
mp 536 2022 604
mp 1978 2004 2023
mp 1950 1976 2024
= 147 641
= 9 0
= 1893 1601
imp 2027 2028
imp 1600 2029
= 130 0
= 1906 11
imp 2031 2032
imp 1605 2033
all 2034
spec 1616 147 1617
spec 2035 1484 2036
spec 2030 641 2037
mp 1598 2038 1718
+ 54 8
= 2040 0
+ 864 863
+ 640 862
= 2043 640
+ 647 868
= 2045 647
+ 872 871
= 2047 651
imp 2046 2048
imp 538 2049
+ 658 877
= 2051 8
+ 881 880
= 2053 424
imp 2052 2054
imp 538 2055
all 2056
+ 670 887
= 2058 8
+ 891 890
= 2060 217
imp 2059 2061
imp 551 2062
all 2063
all 2064
spec 1429 862 1430
spec 2065 54 2066
spec 2057 640 2067
spec 2050 0 2068
mp 538 2069 594
+ 384 637
= 2071 384
+ 397 645
= 2073 397
+ 704 915
= 2075 704
imp 2074 2076
imp 745 2077
+ 414 656
= 2079 8
+ 712 920
= 2081 752
imp 2080 2082
imp 745 2083
all 2084
+ 431 668
= 2086 8
+ 721 926
= 2088 217
imp 2087 2089
imp 757 2090
all 2091
all 2092
spec 1125 637 1126
spec 2093 1 2094
spec 2085 384 2095
spec 2078 8 2096
mp 745 2097 786
+ 539 746
= 2099 539
imp 395 2100
imp 745 2101
= 2099 752
imp 1137 2103
imp 745 2104
all 2105
= 2099 217
imp 1137 2107
imp 757 2108
all 2109
all 2110
+ 539 452
= 2112 217
imp 558 2113
imp 757 2114
all 2115
all 2116
all 2117
spec 779 54 780
spec 2118 1 2119
spec 2111 1 2120
spec 2106 54 2121
spec 2102 20 2122
mp 745 2123 786
mp 395 2124 487
mp 2072 2098 2125
mp 2044 2070 2126
= 2040 1159
imp 88 2128
imp 1157 2129
spec 1174 0 1175
spec 1173 864 2131
spec 2130 863 2132
mp 949 2133 1031
mp 950 2134 998
subst 2041 2042 641 2127 2135
spec 197 0 265
subst 2027 196 641 2136 2137
mp 2026 2039 2138
subst 1947 1948 381 2025 2139
refl 1936
law 2141
subst 1946 1936 381 2140 2142
= 1937 381
= 1885 1363
= 1944 1366
imp 1365 2146
imp 2145 2147
= 1904 8
+ 1904 1
= 2150 11
imp 1365 2151
imp 2149 2152
all 2153
= 1923 8
+ 1923 20
= 2156 11
imp 187 2157
imp 2155 2158
all 2159
all 2160
spec 194 1937 265
spec 2161 1 2162
spec 2154 381 2163
spec 2148 1232 2164
= 1885 0
+ 54 1891
+ 54 1884
= 2168 0
= 1891 1392
= 1884 0
= 2168 1159
imp 2171 2172
imp 1157 2173
= 1903 0
+ 54 1903
= 2176 11
imp 2175 2177
imp 1163 2178
all 2179
spec 1174 1891 1175
spec 2180 864 2181
spec 2174 1392 2182
mp 949 2183 1031
+ 386 1041
+ 385 1040
= 2186 1391
+ 398 1046
= 2188 1396
+ 406 1049
= 2190 1399
imp 2189 2191
imp 395 2192
+ 415 1055
= 2194 8
+ 421 1058
= 2196 424
imp 2195 2197
imp 395 2198
all 2199
+ 432 1065
= 2201 8
+ 438 1068
= 2203 217
imp 2202 2204
imp 429 2205
all 2206
all 2207
spec 459 1040 482
spec 2208 54 2209
spec 2200 1391 2210
spec 2193 0 2211
mp 395 2212 487
+ 493 1096
= 2214 1436
imp 1095 2215
imp 395 2216
+ 502 1103
= 2218 424
imp 1102 2219
imp 395 2220
all 2221
+ 511 1111
= 2223 217
imp 1110 2224
imp 429 2225
all 2226
all 2227
spec 528 1039 529
spec 2228 54 2229
spec 2222 388 2230
spec 2217 8 2231
mp 395 2232 487
mp 1093 2233 1152
mp 2187 2213 2234
= 1884 613
imp 1158 2236
imp 611 2237
= 1903 11
imp 1164 2239
imp 617 2240
all 2241
spec 631 20 632
spec 2242 386 2243
spec 2238 1041 2244
mp 609 2245 1035
mp 1155 2246 1222
subst 2171 2185 1392 2235 2247
mp 2170 2184 2248
subst 2169 1393 381 1468 2249
spec 197 1891 265
subst 2166 2167 381 2250 2251
mp 2144 2165 2252
mp 1361 2253 1746
subst 1945 1233 381 1360 2254
subst 1945 381 1936 2143 2255
mp 1942 1943 2256
intro 2257
mp 1902 1940 2258
+ 306 0
= 2260 318
imp 2261 83
all 2262
imp 2263 83
+ 329 0
= 2265 333
imp 2266 83
all 2267
imp 2268 83
+ 333 8
= 1911 2270
imp 2271 83
all 2272
imp 2273 83
imp 166 2274
imp 2269 2275
+ 350 0
= 2277 624
imp 2278 83
all 2279
imp 2280 83
+ 1611 0
+ 624 8
= 2282 2283
imp 2284 83
all 2285
imp 2286 83
imp 92 2287
imp 2281 2288
all 2289
s 206
+ 2291 207
+ 2292 0
= 2293 96
imp 2294 83
all 2295
imp 2296 83
+ 2292 20
+ 2298 0
= 2299 119
imp 2300 83
all 2301
imp 2302 83
imp 92 2303
imp 2297 2304
all 2305
all 2306
spec 128 314 265
spec 2307 365 2308
spec 2290 147 2309
spec 2276 20 2310
= 28 317
imp 2312 83
all 2313
imp 2314 83
= 229 96
imp 2316 83
all 2317
imp 2318 83
= 2265 119
imp 2320 83
all 2321
imp 2322 83
imp 105 2323
imp 2319 2324
+ 271 0
= 2326 111
imp 2327 83
all 2328
imp 2329 83
+ 1706 0
+ 111 8
= 2331 2332
imp 2333 83
all 2334
imp 2335 83
imp 92 2336
imp 2330 2337
all 2338
+ 2291 0
= 2340 96
imp 2341 83
all 2342
imp 2343 83
+ 2291 20
+ 2345 0
= 2346 119
imp 2347 83
all 2348
imp 2349 83
imp 92 2350
imp 2344 2351
all 2352
all 2353
spec 128 130 265
spec 2354 8 2355
spec 2339 8 2356
spec 2325 254 2357
= 130 8
imp 612 297
spec 94 130 265
spec 2360 8 2361
refl 8
law 2363
subst 278 8 130 265 2364
mp 2359 2362 2365
mp 253 2358 2366
= 8 254
spec 1860 254 1861
= 0 317
refl 254
law 2371
subst 2370 254 8 265 2372
mp 2368 2369 2373
mp 2315 2367 2374
mp 2264 2311 2375
mp 1880 2376 265
mp 1898 2259 2377
mp 1890 1892 2378
intro 2379
mp 1881 1883 2380
mp 105 1876 2381
intro 2382
intro 2383
gen 2384
gen 2385
gen 2386
spec 282 96 2387
spec 276 8 2388
spec 270 0 2389
mp 247 2390 265
mp 255 2391 265
intro 2392
+ 206 0
= 2394 207
imp 2395 83
all 2396
imp 2397 83
= 96 207
= 0 228
imp 2400 297
imp 2399 2401
imp 2398 2402
v n7
+ 2404 0
= 2405 206
imp 2406 83
all 2407
imp 2408 83
= 8 206
= 0 271
imp 2411 166
imp 2410 2412
imp 2409 2413
all 2414
v n8
+ 2416 0
= 2417 96
imp 2418 83
all 2419
imp 2420 83
= 8 2404
= 0 130
imp 2423 166
imp 2422 2424
imp 2421 2425
all 2426
all 2427
imp 244 2424
imp 116 2429
all 2430
all 2431
all 2432
imp 158 83
spec 180 0 265
spec 179 8 2435
+ 96 111
+ 2437 8
+ 2438 20
s 2439
+ 2440 0
= 2441 2439
imp 2442 83
all 2443
imp 2444 83
+ 20 96
+ 2446 0
+ 2447 8
spec 143 2448 265
+ 117 246
+ 2450 8
+ 2451 0
= 2452 2439
imp 2453 83
all 2454
imp 2455 83
= 2441 2451
imp 2457 83
all 2458
imp 2459 83
+ 111 207
+ 2461 20
+ 2462 96
s 2463
+ 2464 0
+ 207 96
+ 2466 228
+ 2467 20
= 2465 2468
imp 2469 83
all 2470
imp 2471 83
+ 2468 0
= 2473 8
imp 2474 83
all 2475
imp 2476 83
= 2465 8
imp 2478 83
all 2479
imp 2480 83
imp 2477 2481
imp 2472 2482
+ 207 206
+ 2484 96
+ 2485 111
s 2486
+ 2487 0
= 2488 20
imp 2489 83
all 2490
imp 2491 83
= 2488 8
imp 2493 83
all 2494
imp 2495 83
imp 92 2496
imp 2492 2497
all 2498
+ 119 130
+ 2500 0
s 2448
spec 109 2502 265
spec 2499 2501 2503
spec 2483 2448 2504
+ 2502 1
= 2506 2501
spec 2458 1 265
+ 2440 1
= 2509 0
+ 376 1396
+ 55 2511
= 0 2451
= 2451 0
+ 51 2511
+ 387 868
+ 55 2516
+ 2515 2517
+ 2511 2516
= 2519 2511
+ 377 1404
+ 199 877
+ 2521 2522
= 2523 2521
+ 51 2521
+ 55 2522
+ 2525 2526
+ 55 2521
= 2527 2528
imp 2524 2529
imp 538 2530
+ 399 1413
+ 396 887
+ 2532 2533
= 2534 8
+ 51 2532
+ 55 2533
+ 2536 2537
= 2538 424
imp 2535 2539
imp 538 2540
all 2541
+ 416 1513
+ 413 898
+ 2543 2544
= 2545 8
+ 51 2543
+ 55 2544
+ 2547 2548
= 2549 217
imp 2546 2550
imp 551 2551
all 2552
all 2553
* 54 2404
+ 2555 54
+ 1266 2556
+ 433 2557
+ 2558 96
= 2559 8
+ 51 2558
+ 2561 559
= 2562 217
imp 2560 2563
imp 551 2564
all 2565
all 2566
all 2567
spec 575 2511 588
spec 2568 2516 2569
spec 2554 54 2570
spec 2542 2511 2571
spec 2531 0 2572
mp 538 2573 594
= 1495 1404
+ 1407 1248
= 2576 1407
imp 2575 2577
imp 395 2578
+ 1416 1259
= 2580 424
imp 1504 2581
imp 395 2582
all 2583
+ 1513 898
= 2585 8
+ 55 1513
+ 51 898
+ 2587 2588
= 2589 217
imp 2586 2590
imp 429 2591
all 2592
all 2593
+ 2557 96
= 2595 8
+ 55 2557
+ 2597 452
= 2598 217
imp 2596 2599
imp 429 2600
all 2601
all 2602
all 2603
spec 468 1396 481
spec 2604 868 2605
spec 2594 54 2606
spec 2584 1396 2607
spec 2579 8 2608
mp 395 2609 487
= 1538 417
= 1540 1441
imp 2611 2612
imp 395 2613
= 1547 424
imp 1546 2615
imp 395 2616
all 2617
+ 1512 681
= 2619 8
+ 1555 933
= 2621 217
imp 2620 2622
imp 429 2623
all 2624
all 2625
+ 2556 96
= 2627 8
+ 55 2556
+ 2629 452
= 2630 217
imp 2628 2631
imp 429 2632
all 2633
all 2634
all 2635
spec 468 400 481
spec 2636 645 2637
spec 2626 54 2638
spec 2618 400 2639
spec 2614 20 2640
mp 395 2641 487
spec 1572 96 1592
mp 395 2643 487
mp 395 2644 487
mp 1533 2642 2645
mp 1489 2610 2646
mp 2520 2574 2647
= 0 2517
= 2500 2515
+ 387 2521
= 2450 2651
+ 2651 0
= 2451 2653
imp 88 2654
imp 2652 2655
= 2467 8
= 2468 11
imp 187 2658
imp 2657 2659
all 2660
+ 206 111
+ 2662 271
= 2663 8
+ 2663 20
= 2665 11
imp 187 2666
imp 2664 2667
all 2668
all 2669
spec 194 2500 265
spec 2670 0 2671
spec 2661 2515 2672
spec 2656 2517 2673
= 2450 0
+ 376 1046
+ 51 2676
+ 387 398
+ 51 2678
+ 2677 2679
+ 2676 2678
= 2681 2511
+ 377 1055
+ 199 415
+ 2683 2684
= 2685 2521
+ 51 2683
+ 51 2684
+ 2687 2688
= 2689 2525
imp 2686 2690
imp 745 2691
+ 399 1065
+ 396 432
+ 2693 2694
= 2695 8
+ 51 2693
+ 51 2694
+ 2697 2698
= 2699 752
imp 2696 2700
imp 745 2701
all 2702
+ 1266 1
+ 430 2704
+ 416 2705
+ 413 448
+ 2706 2707
= 2708 8
+ 51 2706
+ 51 2707
+ 2710 2711
= 2712 217
imp 2709 2713
imp 757 2714
all 2715
all 2716
+ 2555 1
+ 446 2718
+ 433 2719
+ 2720 96
= 2721 8
+ 51 2720
+ 2723 452
= 2724 217
imp 2722 2725
imp 757 2726
all 2727
all 2728
all 2729
spec 779 2676 780
spec 2730 2678 2731
spec 2717 1 2732
spec 2703 2511 2733
spec 2692 0 2734
mp 745 2735 786
+ 1046 398
= 2737 1396
+ 1055 415
= 2739 1404
+ 55 1055
+ 51 415
+ 2741 2742
= 2743 1407
imp 2740 2744
imp 395 2745
+ 1065 432
= 2747 8
+ 55 1065
+ 51 432
+ 2749 2750
= 2751 424
imp 2748 2752
imp 395 2753
all 2754
+ 2705 448
= 2756 8
+ 55 2705
+ 51 448
+ 2758 2759
= 2760 217
imp 2757 2761
imp 429 2762
all 2763
all 2764
+ 2719 96
= 2766 8
+ 55 2719
+ 2768 452
= 2769 217
imp 2767 2770
imp 429 2771
all 2772
all 2773
all 2774
spec 468 1046 481
spec 2775 398 2776
spec 2765 54 2777
spec 2755 1396 2778
spec 2746 8 2779
mp 395 2780 487
+ 1045 397
= 2782 400
+ 1054 414
= 2784 417
+ 1103 502
= 2786 1441
imp 2785 2787
imp 538 2788
+ 1064 431
= 2790 8
+ 1111 511
= 2792 424
imp 2791 2793
imp 538 2794
all 2795
+ 2704 447
= 2797 8
+ 51 2704
+ 2799 521
= 2800 217
imp 2798 2801
imp 551 2802
all 2803
all 2804
+ 2718 96
= 2806 8
+ 51 2718
+ 2808 559
= 2809 217
imp 2807 2810
imp 551 2811
all 2812
all 2813
all 2814
spec 575 1045 588
spec 2815 397 2816
spec 2805 54 2817
spec 2796 400 2818
spec 2789 20 2819
mp 538 2820 594
+ 1132 539
= 2822 540
imp 538 2823
imp 395 2824
= 2822 424
imp 751 2826
imp 395 2827
all 2828
= 2822 217
imp 751 2830
imp 429 2831
all 2832
all 2833
+ 1132 452
= 2835 217
imp 764 2836
imp 429 2837
all 2838
all 2839
all 2840
spec 468 1 481
spec 2841 54 2842
spec 2834 54 2843
spec 2829 54 2844
spec 2825 96 2845
mp 395 2846 487
mp 538 2847 594
mp 2783 2821 2848
mp 2738 2781 2849
mp 2682 2736 2850
= 130 2679
= 119 2677
+ 387 2683
= 117 2854
+ 2854 0
= 2450 2856
imp 612 2857
imp 2855 2858
= 2466 8
= 2467 11
imp 618 2861
imp 2860 2862
all 2863
= 2662 8
+ 2662 20
= 2866 11
imp 187 2867
imp 2865 2868
all 2869
all 2870
spec 194 119 265
spec 2871 130 2872
spec 2864 2677 2873
spec 2859 2679 2874
= 117 0
+ 51 1180
+ 51 951
+ 2877 2878
+ 1180 951
= 2880 2676
+ 199 1055
+ 377 877
+ 2882 2883
= 2884 2683
+ 51 2882
+ 51 2883
+ 2886 2887
= 2888 2687
imp 2885 2889
imp 745 2890
+ 396 1065
+ 399 887
+ 2892 2893
= 2894 8
+ 51 2892
+ 51 2893
+ 2896 2897
= 2898 752
imp 2895 2899
imp 745 2900
all 2901
+ 413 2705
+ 416 898
+ 2903 2904
= 2905 8
+ 51 2903
+ 51 2904
+ 2907 2908
= 2909 217
imp 2906 2910
imp 757 2911
all 2912
all 2913
+ 430 2719
+ 2915 96
= 2916 8
+ 51 2915
+ 2918 452
= 2919 217
imp 2917 2920
imp 757 2921
all 2922
all 2923
all 2924
spec 779 1180 780
spec 2925 951 2926
spec 2914 1 2927
spec 2902 2676 2928
spec 2891 0 2929
mp 745 2930 786
+ 1046 868
= 2932 1046
+ 1055 877
= 2934 1055
+ 1058 880
= 2936 2741
imp 2935 2937
imp 538 2938
+ 1065 887
= 2940 8
+ 1068 890
= 2942 424
imp 2941 2943
imp 538 2944
all 2945
+ 2705 898
= 2947 8
+ 51 2705
+ 2949 901
= 2950 217
imp 2948 2951
imp 551 2952
all 2953
all 2954
+ 51 2719
+ 2956 559
= 2957 217
imp 2767 2958
imp 551 2959
all 2960
all 2961
all 2962
spec 575 1046 588
spec 2963 868 2964
spec 2955 54 2965
spec 2946 1046 2966
spec 2939 8 2967
mp 538 2968 594
+ 1045 645
= 2970 1045
+ 1054 656
= 2972 1054
+ 1103 920
= 2974 1103
imp 2973 2975
imp 745 2976
+ 1064 668
= 2978 8
+ 1111 926
= 2980 752
imp 2979 2981
imp 745 2982
all 2983
+ 2704 681
= 2985 8
+ 2799 933
= 2987 217
imp 2986 2988
imp 757 2989
all 2990
all 2991
+ 2808 452
= 2993 217
imp 2807 2994
imp 757 2995
all 2996
all 2997
all 2998
spec 779 1045 780
spec 2999 645 3000
spec 2992 1 3001
spec 2984 1045 3002
spec 2977 20 3003
mp 745 3004 786
+ 1132 746
= 3006 1132
imp 745 3007
imp 395 3008
= 744 8
= 3006 424
imp 3010 3011
imp 395 3012
all 3013
= 3006 217
imp 3010 3015
imp 429 3016
all 3017
all 3018
spec 2841 1 2842
spec 3019 54 3020
spec 3014 1 3021
spec 3009 96 3022
mp 395 3023 487
mp 745 3024 786
mp 2971 3005 3025
mp 2933 2969 3026
mp 2881 2931 3027
= 8 2878
= 96 2877
+ 387 2882
= 111 3031
+ 3031 0
= 117 3033
imp 187 3034
imp 3032 3035
= 207 8
= 2466 11
imp 1158 3038
imp 3037 3039
all 3040
= 206 8
+ 206 20
= 3043 11
imp 187 3044
imp 3042 3045
all 3046
all 3047
spec 194 96 265
spec 3048 8 3049
spec 3041 2877 3050
spec 3036 2878 3051
= 0 3031
= 3031 0
spec 6 96 265
+ 1 1180
+ 1 2882
= 3057 5
= 2882 0
+ 1 1055
= 3060 5
= 1055 0
+ 1 1054
= 3063 5
= 1054 0
+ 96 1
add0 96
law 3067
= 1054 2
spec 56 96 265
refl 1045
law 3071
subst 3069 399 96 3070 3072
subst 3065 3066 96 3068 3073
refl 1190
law 3075
subst 3064 1045 96 3074 3076
+ 0 1054
= 1055 3078
refl 1046
law 3080
subst 3079 199 1 833 3081
subst 3062 1190 763 3077 3082
subst 3062 763 96 3055 3083
refl 1186
law 3085
subst 3061 1046 96 3084 3086
+ 0 1055
= 2882 3088
refl 1180
law 3090
subst 3089 387 1 981 3091
subst 3059 1186 763 3087 3092
subst 3059 763 96 3055 3093
refl 3056
law 3095
subst 3058 1180 96 3094 3096
+ 0 2882
= 3031 3098
refl 2877
law 3100
subst 3099 51 1 854 3101
subst 3054 3056 763 3097 3102
subst 3054 763 96 3055 3103
subst 3053 2877 96 3104 3101
mp 3030 3052 3105
+ 387 2883
= 0 3107
= 3107 0
+ 1 951
+ 1 2883
= 3111 5
= 2883 0
+ 20 877
= 3114 28
= 877 0
+ 1 656
= 3117 5
= 656 0
= 656 2
spec 52 96 265
refl 645
law 3122
subst 3120 396 1 3121 3123
subst 3119 744 1 831 3124
refl 975
law 3126
subst 3118 645 1 3125 3127
+ 0 656
= 877 3129
refl 868
law 3131
subst 3130 199 1 833 3132
subst 3116 975 744 3128 3133
subst 3116 744 1 831 3134
refl 971
law 3136
subst 3115 868 1 3135 3137
+ 0 877
= 2883 3139
refl 951
law 3141
subst 3140 376 8 843 3142
subst 3113 971 823 3138 3143
subst 3113 823 8 825 3144
refl 3110
law 3146
subst 3112 951 8 3145 3147
+ 0 2883
= 3107 3149
refl 2878
law 3151
subst 3150 51 1 854 3152
subst 3109 3110 817 3148 3153
subst 3109 817 8 818 3154
subst 3108 2878 8 3155 3152
mp 3029 3106 3156
subst 2876 2879 2677 3028 3157
mp 2853 2875 3158
+ 51 1156
+ 51 793
+ 3160 3161
+ 1156 793
= 3163 2678
+ 199 658
+ 199 657
+ 3165 3166
= 3167 2684
+ 51 3165
+ 51 3166
+ 3169 3170
= 3171 2688
imp 3168 3172
imp 745 3173
+ 396 670
+ 396 669
+ 3175 3176
= 3177 8
+ 51 3175
+ 51 3176
+ 3179 3180
= 3181 752
imp 3178 3182
imp 745 3183
all 3184
+ 413 1075
+ 413 682
+ 3186 3187
= 3188 8
+ 51 3186
+ 51 3187
+ 3190 3191
= 3192 217
imp 3189 3193
imp 757 3194
all 3195
all 3196
* 1 2404
+ 3198 54
+ 446 3199
+ 430 3200
+ 3201 96
= 3202 8
+ 51 3201
+ 3204 452
= 3205 217
imp 3203 3206
imp 757 3207
all 3208
all 3209
all 3210
spec 779 1156 780
spec 3211 793 3212
spec 3197 1 3213
spec 3185 2678 3214
spec 3174 0 3215
mp 745 3216 786
+ 647 646
= 3218 398
+ 658 657
= 3220 415
+ 881 661
= 3222 2742
imp 3221 3223
imp 745 3224
+ 670 669
= 3226 8
+ 891 673
= 3228 752
imp 3227 3229
imp 745 3230
all 3231
+ 1075 682
= 3233 8
+ 1078 685
= 3235 217
imp 3234 3236
imp 757 3237
all 3238
all 3239
+ 3200 96
= 3241 8
+ 51 3200
+ 3243 452
= 3244 217
imp 3242 3245
imp 757 3246
all 3247
all 3248
all 3249
spec 779 647 780
spec 3250 646 3251
spec 3240 1 3252
spec 3232 398 3253
spec 3225 8 3254
mp 745 3255 786
= 2079 414
+ 712 711
= 3258 502
imp 3257 3259
imp 538 3260
+ 721 720
= 3262 424
imp 2087 3263
imp 538 3264
all 3265
+ 447 681
= 3267 8
+ 1118 730
= 3269 217
imp 3268 3270
imp 551 3271
all 3272
all 3273
+ 3199 96
= 3275 8
+ 51 3199
+ 3277 559
= 3278 217
imp 3276 3279
imp 551 3280
all 3281
all 3282
all 3283
spec 575 397 588
spec 3284 645 3285
spec 3274 54 3286
spec 3266 397 3287
spec 3261 20 3288
mp 538 3289 594
spec 2102 96 2122
mp 745 3291 786
mp 395 3292 487
mp 2074 3290 3293
mp 3219 3256 3294
mp 3164 3217 3295
= 20 3161
= 54 3160
+ 387 3165
= 54 3299
+ 3299 0
= 557 3301
imp 1158 3302
imp 3300 3303
spec 1169 3160 1176
spec 3304 3161 3305
spec 1003 1156 1005
= 54 647
spec 1009 647 1015
= 54 397
spec 1019 397 1025
= 54 1020
imp 953 3312
+ 430 0
= 8 3314
imp 88 3315
all 3316
spec 204 96 265
spec 3317 54 3318
spec 3313 54 3319
mp 1017 3320 1028
mp 3310 3311 3321
mp 3308 3309 3322
mp 1157 3307 3323
mp 3298 3306 3324
+ 387 3166
= 0 3326
= 3326 0
+ 1 793
+ 1 3166
= 3330 5
= 3166 0
+ 1 657
= 3333 5
= 657 0
+ 96 656
= 3336 97
refl 827
law 3338
subst 3337 645 1 3125 3339
= 657 3129
refl 646
law 3342
subst 3341 377 20 1197 3343
subst 3335 827 1193 3340 3344
subst 3335 1193 20 1195 3345
refl 820
law 3347
subst 3334 646 20 3346 3348
+ 0 657
= 3166 3350
refl 793
law 3352
subst 3351 387 1 981 3353
subst 3332 820 1183 3349 3354
subst 3332 1183 20 1184 3355
refl 3329
law 3357
subst 3331 793 20 3356 3358
+ 0 3166
= 3326 3360
refl 3161
law 3362
subst 3361 51 1 854 3363
subst 3328 3329 1183 3359 3364
subst 3328 1183 20 1184 3365
subst 3327 3161 20 3366 3363
mp 3297 3325 3367
subst 1038 3162 2679 3296 3368
subst 612 1037 2679 3369 1225
mp 2852 3159 3370
subst 2675 2680 2515 2851 3371
mp 2650 2674 3372
+ 376 2522
= 0 3374
= 3374 0
+ 0 2516
+ 8 2522
= 3378 11
= 2522 0
+ 1 868
+ 1 877
= 3382 5
refl 3381
law 3384
subst 3383 868 1 3135 3385
= 2522 3139
refl 2516
law 3388
subst 3387 387 1 981 3389
subst 3380 3381 744 3386 3390
subst 3380 744 1 831 3391
refl 3377
law 3393
subst 3379 2516 1 3392 3394
+ 0 2522
= 3374 3396
refl 2517
law 3398
subst 3397 55 0 992 3399
subst 3376 3377 2 3395 3400
subst 3376 2 0 969 3401
subst 3375 2517 0 3402 3399
mp 2649 3373 3403
subst 2514 2518 2512 2648 3404
refl 2501
law 3406
subst 2513 2501 2512 3405 3407
+ 51 2516
+ 2512 3409
+ 51 2522
+ 2528 3411
= 3412 2528
imp 2524 3413
imp 395 3414
+ 55 2532
+ 51 2533
+ 3416 3417
= 3418 424
imp 2535 3419
imp 395 3420
all 3421
+ 55 2543
+ 51 2544
+ 3423 3424
= 3425 217
imp 2546 3426
imp 429 3427
all 3428
all 3429
+ 55 2558
+ 3431 452
= 3432 217
imp 2560 3433
imp 429 3434
all 3435
all 3436
all 3437
spec 468 2511 481
spec 3438 2516 3439
spec 3430 54 3440
spec 3422 2511 3441
spec 3415 0 3442
mp 395 3443 487
mp 2520 3444 2647
= 1 3409
= 2502 2512
+ 376 2521
= 2440 3448
+ 3448 0
= 2509 3450
imp 1365 3451
imp 3449 3452
= 2464 8
+ 2464 1
= 3455 11
imp 1365 3456
imp 3454 3457
all 3458
= 2487 8
+ 2487 20
= 3461 11
imp 187 3462
imp 3460 3463
all 3464
all 3465
spec 194 2502 265
spec 3466 1 3467
spec 3459 2512 3468
spec 3453 3409 3469
= 2440 0
+ 54 2448
+ 54 2439
= 3473 0
+ 377 1045
+ 376 3475
+ 55 3476
+ 3160 3477
+ 1156 3476
= 3479 2511
+ 399 1054
+ 377 3481
+ 3165 3482
= 3483 2521
+ 55 3482
+ 3169 3485
= 3486 2528
imp 3484 3487
imp 538 3488
+ 416 1064
+ 399 3490
+ 3175 3491
= 3492 8
+ 55 3491
+ 3179 3494
= 3495 424
imp 3493 3496
imp 538 3497
all 3498
+ 433 2704
+ 416 3500
+ 3186 3501
= 3502 8
+ 55 3501
+ 3190 3504
= 3505 217
imp 3503 3506
imp 551 3507
all 3508
all 3509
+ 3204 559
= 3511 217
imp 3203 3512
imp 551 3513
all 3514
all 3515
all 3516
spec 575 1156 588
spec 3517 3476 3518
spec 3510 54 3519
spec 3499 2511 3520
spec 3489 0 3521
mp 538 3522 594
+ 647 3475
= 3524 1396
+ 658 3481
= 3526 1404
+ 55 3481
+ 881 3528
= 3529 1407
imp 3527 3530
imp 538 3531
+ 670 3490
= 3533 8
+ 55 3490
+ 891 3535
= 3536 424
imp 3534 3537
imp 538 3538
all 3539
+ 1075 3500
= 3541 8
+ 55 3500
+ 1078 3543
= 3544 217
imp 3542 3545
imp 551 3546
all 3547
all 3548
+ 3243 559
= 3550 217
imp 3242 3551
imp 551 3552
all 3553
all 3554
all 3555
spec 575 647 588
spec 3556 3475 3557
spec 3549 54 3558
spec 3540 1396 3559
spec 3532 8 3560
mp 538 3561 594
= 1101 417
+ 55 1054
+ 712 3564
= 3565 1441
imp 3563 3566
imp 538 3567
+ 55 1064
+ 721 3569
= 3570 424
imp 1110 3571
imp 538 3572
all 3573
+ 447 2704
= 3575 8
+ 55 2704
+ 1118 3577
= 3578 217
imp 3576 3579
imp 551 3580
all 3581
all 3582
spec 3284 1045 3285
spec 3583 54 3584
spec 3574 400 3585
spec 3568 20 3586
mp 538 3587 594
spec 1136 96 1149
mp 538 3589 594
mp 395 3590 487
mp 1095 3588 3591
mp 3525 3562 3592
mp 3480 3523 3593
= 2448 3477
= 2439 0
= 3473 3301
imp 3596 3597
imp 3300 3598
= 2463 0
+ 54 2463
= 3601 11
imp 3600 3602
imp 1163 3603
all 3604
spec 1174 2448 1175
spec 3605 3160 3606
spec 3599 3477 3607
mp 3298 3608 3324
+ 387 3475
+ 55 3610
+ 3611 2878
+ 3610 951
= 3613 3476
+ 199 3481
+ 3615 2883
= 3616 3482
+ 55 3615
+ 3618 2887
= 3619 3485
imp 3617 3620
imp 395 3621
+ 396 3490
+ 3623 2893
= 3624 8
+ 55 3623
+ 3626 2897
= 3627 424
imp 3625 3628
imp 395 3629
all 3630
+ 413 3500
+ 3632 2904
= 3633 8
+ 55 3632
+ 3635 2908
= 3636 217
imp 3634 3637
imp 429 3638
all 3639
all 3640
+ 1266 2718
+ 430 3642
+ 3643 96
= 3644 8
+ 55 3643
+ 3646 452
= 3647 217
imp 3645 3648
imp 429 3649
all 3650
all 3651
all 3652
spec 468 3610 481
spec 3653 951 3654
spec 3641 54 3655
spec 3631 3476 3656
spec 3622 0 3657
mp 395 3658 487
+ 3475 868
= 3660 3475
+ 3481 877
= 3662 3481
+ 51 3481
+ 3664 880
= 3665 3528
imp 3663 3666
imp 538 3667
+ 3490 887
= 3669 8
+ 51 3490
+ 3671 890
= 3672 424
imp 3670 3673
imp 538 3674
all 3675
+ 3500 898
= 3677 8
+ 51 3500
+ 3679 901
= 3680 217
imp 3678 3681
imp 551 3682
all 3683
all 3684
+ 3642 96
= 3686 8
+ 51 3642
+ 3688 559
= 3689 217
imp 3687 3690
imp 551 3691
all 3692
all 3693
all 3694
spec 575 3475 588
spec 3695 868 3696
spec 3685 54 3697
spec 3676 3475 3698
spec 3668 8 3699
mp 538 3700 594
+ 3564 920
= 3702 3564
imp 2973 3703
imp 395 3704
+ 3569 926
= 3706 424
imp 2979 3707
imp 395 3708
all 3709
+ 3577 933
= 3711 217
imp 2986 3712
imp 429 3713
all 3714
all 3715
+ 55 2718
+ 3717 452
= 3718 217
imp 2807 3719
imp 429 3720
all 3721
all 3722
all 3723
spec 468 1045 481
spec 3724 645 3725
spec 3716 54 3726
spec 3710 1045 3727
spec 3705 20 3728
mp 395 3729 487
mp 2971 3730 3025
mp 3661 3701 3731
mp 3614 3659 3732
= 2447 3611
+ 376 3615
= 2438 3735
+ 3735 0
= 2439 3737
imp 187 3738
imp 3736 3739
= 2462 8
= 2463 11
imp 1158 3742
imp 3741 3743
all 3744
= 2485 8
+ 2485 20
= 3747 11
imp 187 3748
imp 3746 3749
all 3750
all 3751
spec 194 2447 265
spec 3752 8 3753
spec 3745 3611 3754
spec 3740 2878 3755
= 2438 0
+ 51 3610
+ 3758 2517
+ 3610 2516
= 3760 3610
+ 3615 2522
= 3762 3615
+ 51 3615
+ 3764 2526
= 3765 3618
imp 3763 3766
imp 538 3767
+ 3623 2533
= 3769 8
+ 51 3623
+ 3771 2537
= 3772 424
imp 3770 3773
imp 538 3774
all 3775
+ 3632 2544
= 3777 8
+ 51 3632
+ 3779 2548
= 3780 217
imp 3778 3781
imp 551 3782
all 3783
all 3784
+ 51 3643
+ 3786 559
= 3787 217
imp 3645 3788
imp 551 3789
all 3790
all 3791
all 3792
spec 575 3610 588
spec 3793 2516 3794
spec 3785 54 3795
spec 3776 3610 3796
spec 3768 0 3797
mp 538 3798 594
+ 3664 1248
= 3800 3664
imp 3663 3801
imp 745 3802
+ 3671 1259
= 3804 752
imp 3670 3805
imp 745 3806
all 3807
+ 3679 2588
= 3809 217
imp 3678 3810
imp 757 3811
all 3812
all 3813
+ 3688 452
= 3815 217
imp 3687 3816
imp 757 3817
all 3818
all 3819
all 3820
spec 779 3475 780
spec 3821 868 3822
spec 3814 1 3823
spec 3808 3475 3824
spec 3803 8 3825
mp 745 3826 786
mp 3661 3827 3731
mp 3761 3799 3828
= 2446 3758
+ 387 3615
= 2437 3831
+ 3831 0
= 2438 3833
imp 88 3834
imp 3832 3835
= 2461 8
= 2462 11
imp 187 3838
imp 3837 3839
all 3840
= 2484 8
+ 2484 20
= 3843 11
imp 187 3844
imp 3842 3845
all 3846
all 3847
spec 194 2446 265
spec 3848 0 3849
spec 3841 3758 3850
spec 3836 2517 3851
= 2437 0
+ 3161 2877
+ 793 1180
= 3855 3610
+ 3166 2882
= 3857 3615
+ 3170 2886
= 3859 3764
imp 3858 3860
imp 745 3861
+ 3176 2892
= 3863 8
+ 3180 2896
= 3865 752
imp 3864 3866
imp 745 3867
all 3868
+ 3187 2903
= 3870 8
+ 3191 2907
= 3872 217
imp 3871 3873
imp 757 3874
all 3875
all 3876
+ 3198 1
+ 1266 3878
+ 430 3879
+ 3880 96
= 3881 8
+ 51 3880
+ 3883 452
= 3884 217
imp 3882 3885
imp 757 3886
all 3887
all 3888
all 3889
spec 779 793 780
spec 3890 1180 3891
spec 3877 1 3892
spec 3869 3610 3893
spec 3862 0 3894
mp 745 3895 786
+ 646 1046
= 3897 3475
+ 657 1055
= 3899 3481
+ 661 1058
= 3901 3664
imp 3900 3902
imp 745 3903
+ 669 1065
= 3905 8
+ 673 1068
= 3907 752
imp 3906 3908
imp 745 3909
all 3910
+ 682 2705
= 3912 8
+ 685 2949
= 3914 217
imp 3913 3915
imp 757 3916
all 3917
all 3918
+ 3879 96
= 3920 8
+ 51 3879
+ 3922 452
= 3923 217
imp 3921 3924
imp 757 3925
all 3926
all 3927
all 3928
spec 779 646 780
spec 3929 1046 3930
spec 3919 1 3931
spec 3911 3475 3932
spec 3904 8 3933
mp 745 3934 786
+ 645 1045
= 3936 1045
+ 656 1054
= 3938 1054
+ 711 1103
= 3940 3564
imp 3939 3941
imp 395 3942
+ 668 1064
= 3944 8
+ 720 1111
= 3946 424
imp 3945 3947
imp 395 3948
all 3949
+ 681 2704
= 3951 8
+ 730 2799
= 3953 217
imp 3952 3954
imp 429 3955
all 3956
all 3957
+ 3878 96
= 3959 8
+ 55 3878
+ 3961 452
= 3962 217
imp 3960 3963
imp 429 3964
all 3965
all 3966
all 3967
spec 468 645 481
spec 3968 1045 3969
spec 3958 54 3970
spec 3950 1045 3971
spec 3943 20 3972
mp 395 3973 487
+ 746 1132
= 3975 1132
imp 745 3976
imp 538 3977
= 3975 424
imp 3010 3979
imp 538 3980
all 3981
= 3975 217
imp 3010 3983
imp 551 3984
all 3985
all 3986
+ 746 559
= 3988 217
imp 764 3989
imp 551 3990
all 3991
all 3992
all 3993
spec 575 1 588
spec 3994 1 3995
spec 3987 54 3996
spec 3982 1 3997
spec 3978 96 3998
mp 538 3999 594
mp 745 4000 786
mp 3937 3974 4001
mp 3898 3935 4002
mp 3856 3896 4003
= 96 3326
+ 3326 0
= 2437 4006
imp 1164 4007
imp 4005 4008
= 207 0
= 2461 11
imp 4010 4011
imp 805 4012
all 4013
= 1846 11
imp 187 4015
imp 3037 4016
all 4017
all 4018
spec 194 20 265
spec 4019 96 4020
spec 4014 3161 4021
spec 4009 2877 4022
mp 3297 4023 3367
mp 3030 4024 3105
subst 3853 3854 3758 4004 4025
mp 3830 3852 4026
mp 2649 4027 3403
subst 3757 3759 3611 3829 4028
mp 3734 3756 4029
mp 3029 4030 3156
subst 3596 3612 3477 3733 4031
mp 3595 3609 4032
subst 3474 3478 2512 3594 4033
spec 197 2448 265
subst 3471 3472 2512 4034 4035
mp 3447 3470 4036
= 1 2516
spec 1729 2516 1730
= 1 868
spec 1734 868 1735
= 1 645
spec 1739 645 1740
= 1 1020
imp 1365 4044
spec 3317 1 3318
spec 4045 1 4046
mp 1737 4047 1743
mp 4042 4043 4048
mp 4040 4041 4049
mp 4038 4039 4050
mp 3446 4037 4051
subst 2510 3410 2512 3445 4052
subst 2510 2512 2501 3408 4053
mp 2507 2508 4054
intro 4055
mp 2460 2505 4056
+ 2450 0
= 4058 2438
imp 4059 83
all 4060
imp 4061 83
+ 2467 0
= 4063 2462
imp 4064 83
all 4065
imp 4066 83
+ 2462 8
= 2473 4068
imp 4069 83
all 4070
imp 4071 83
imp 92 4072
imp 4067 4073
+ 2663 0
= 4075 2485
imp 4076 83
all 4077
imp 4078 83
+ 2665 0
+ 2485 8
= 4080 4081
imp 4082 83
all 4083
imp 4084 83
imp 92 4085
imp 4079 4086
all 4087
+ 2404 207
+ 4089 2291
+ 4090 0
= 4091 96
imp 4092 83
all 4093
imp 4094 83
+ 4090 20
+ 4096 0
= 4097 119
imp 4098 83
all 4099
imp 4100 83
imp 92 4101
imp 4095 4102
all 4103
all 4104
spec 128 2500 265
spec 4105 2447 4106
spec 4088 0 4107
spec 4074 8 4108
= 118 2437
imp 4110 83
all 4111
imp 4112 83
+ 2466 0
= 4114 2461
imp 4115 83
all 4116
imp 4117 83
+ 2461 8
= 4063 4119
imp 4120 83
all 4121
imp 4122 83
imp 297 4123
imp 4118 4124
+ 2662 0
= 4126 2484
imp 4127 83
all 4128
imp 4129 83
+ 2866 0
+ 2484 8
= 4131 4132
imp 4133 83
all 4134
imp 4135 83
imp 92 4136
imp 4130 4137
all 4138
+ 4089 0
= 4140 96
imp 4141 83
all 4142
imp 4143 83
+ 4089 20
+ 4145 0
= 4146 119
imp 4147 83
all 4148
imp 4149 83
imp 92 4150
imp 4144 4151
all 4152
all 4153
spec 128 119 265
spec 4154 2446 4155
spec 4139 130 4156
spec 4125 0 4157
= 28 111
imp 4159 83
all 4160
imp 4161 83
= 4114 2332
imp 4163 83
all 4164
imp 4165 83
imp 105 4166
imp 241 4167
+ 3043 0
+ 207 8
= 4169 4170
imp 4171 83
all 4172
imp 4173 83
imp 92 4174
imp 2398 4175
all 4176
= 2405 96
imp 4178 83
all 4179
imp 4180 83
+ 2404 20
+ 4182 0
= 4183 119
imp 4184 83
all 4185
imp 4186 83
imp 92 4187
imp 4181 4188
all 4189
all 4190
spec 128 96 265
spec 4191 20 4192
spec 4177 8 4193
spec 4168 96 4194
mp 116 4195 265
spec 1860 96 1861
mp 244 4197 265
mp 4162 4196 4198
mp 4113 4158 4199
spec 2360 0 2361
refl 0
law 4202
subst 261 0 130 265 4203
mp 2031 4201 4204
mp 292 4200 4205
mp 4062 4109 4206
mp 158 4207 265
mp 2456 4057 4208
mp 2445 2449 4209
intro 4210
mp 2434 2436 4211
intro 4212
intro 4213
intro 4214
gen 4215
gen 4216
gen 4217
gen 4218
spec 2433 111 4219
spec 2428 96 4220
spec 2415 20 4221
spec 2403 8 4222
mp 241 4223 265
mp 242 4224 265
mp 247 4225 265
mp 253 265 4226
mp 255 2393 4227
intro 4228
mp 241 265 265
mp 247 4229 4230
intro 4231
mp 242 4232 4230
intro 4233
= 2326 8
imp 4235 83
all 4236
imp 4237 83
imp 4238 83
= 11 207
imp 4240 83
all 4241
imp 4242 83
imp 4239 4243
spec 184 96 265
spec 4244 111 4245
mp 263 4246 265
mp 241 4234 4247
mp 264 265 4248
intro 4249
imp 278 268
imp 242 4251
= 8 207
imp 261 273
imp 4253 4254
all 4255
= 8 20
imp 261 278
imp 4257 4258
all 4259
all 4260
+ 188 8
s 4262
+ 4263 0
= 4264 4262
imp 4265 83
all 4266
imp 4267 83
spec 143 22 265
+ 21 246
+ 4270 0
= 4271 4262
imp 4272 83
all 4273
imp 4274 83
= 4264 4270
imp 4276 83
all 4277
imp 4278 83
+ 210 20
s 4280
+ 4281 0
+ 188 228
= 4282 4283
imp 4284 83
all 4285
imp 4286 83
+ 4283 0
= 4288 8
imp 4289 83
all 4290
imp 4291 83
= 4282 8
imp 4293 83
all 4294
imp 4295 83
imp 4292 4296
imp 4287 4297
+ 207 111
+ 4299 96
s 4300
+ 4301 0
= 4302 20
imp 4303 83
all 4304
imp 4305 83
= 4302 8
imp 4307 83
all 4308
imp 4309 83
imp 92 4310
imp 4306 4311
all 4312
+ 11 130
s 22
spec 109 4315 265
spec 4313 4314 4316
spec 4298 22 4317
+ 4315 1
= 4319 4314
spec 4277 1 265
+ 4263 1
= 4322 0
= 0 4270
= 4270 0
+ 55 638
+ 4326 390
+ 638 389
= 4328 1391
+ 646 401
= 4330 1396
+ 55 646
+ 4332 407
= 4333 1399
imp 4331 4334
imp 395 4335
+ 657 418
= 4337 8
+ 55 657
+ 4339 422
= 4340 424
imp 4338 4341
imp 395 4342
all 4343
+ 669 435
= 4345 8
+ 55 669
+ 4347 439
= 4348 217
imp 4346 4349
imp 429 4350
all 4351
all 4352
+ 55 682
+ 4354 452
= 4355 217
imp 684 4356
imp 429 4357
all 4358
all 4359
all 4360
spec 468 638 481
spec 4361 389 4362
spec 4353 54 4363
spec 4344 1391 4364
spec 4336 0 4365
mp 395 4366 487
+ 637 388
= 4368 388
+ 645 400
= 4370 400
+ 703 494
= 4372 1436
imp 4371 4373
imp 395 4374
+ 656 417
= 4376 8
+ 711 503
= 4378 424
imp 4377 4379
imp 395 4380
all 4381
+ 668 434
= 4383 8
+ 720 512
= 4385 217
imp 4384 4386
imp 429 4387
all 4388
all 4389
spec 737 388 738
spec 4390 54 4391
spec 4382 388 4392
spec 4375 8 4393
mp 395 4394 487
+ 746 540
= 4396 540
imp 538 4397
imp 538 4398
= 4396 424
imp 751 4400
imp 538 4401
all 4402
= 4396 217
imp 751 4404
imp 551 4405
all 4406
all 4407
spec 3994 54 3995
spec 4408 54 4409
spec 4403 54 4410
spec 4399 20 4411
mp 538 4412 594
mp 538 4413 594
mp 4369 4395 4414
mp 4329 4367 4415
= 11 4326
+ 376 646
= 21 4418
+ 4418 0
= 4270 4420
imp 612 4421
imp 4419 4422
= 188 8
= 4283 11
imp 618 4425
imp 4424 4426
all 4427
= 4280 11
imp 187 4429
imp 211 4430
all 4431
all 4432
spec 194 11 265
spec 4433 130 4434
spec 4428 4326 4435
spec 4423 390 4436
= 21 0
+ 639 863
+ 638 862
= 4440 638
+ 646 868
= 4442 646
+ 650 871
= 4444 4332
imp 4443 4445
imp 538 4446
+ 657 877
= 4448 8
+ 661 880
= 4450 424
imp 4449 4451
imp 538 4452
all 4453
+ 669 887
= 4455 8
+ 673 890
= 4457 217
imp 4456 4458
imp 551 4459
all 4460
all 4461
spec 692 862 693
spec 4462 54 4463
spec 4454 638 4464
spec 4447 0 4465
mp 538 4466 594
+ 637 637
= 4468 637
+ 645 645
= 4470 645
+ 703 915
= 4472 703
imp 4471 4473
imp 395 4474
+ 656 656
= 4476 8
+ 711 920
= 4478 424
imp 4477 4479
imp 395 4480
all 4481
+ 668 668
= 4483 8
+ 720 926
= 4485 217
imp 4484 4486
imp 429 4487
all 4488
all 4489
spec 737 637 738
spec 4490 54 4491
spec 4482 637 4492
spec 4475 8 4493
mp 395 4494 487
+ 746 746
= 4496 746
imp 745 4497
imp 745 4498
= 4496 752
imp 3010 4500
imp 745 4501
all 4502
= 4496 217
imp 3010 4504
imp 757 4505
all 4506
all 4507
spec 771 1 781
spec 4508 1 4509
spec 4503 1 4510
spec 4499 20 4511
mp 745 4512 786
mp 745 4513 786
mp 4469 4495 4514
mp 4441 4467 4515
= 21 796
imp 88 4517
imp 794 4518
spec 810 0 811
spec 192 639 4520
spec 4519 863 4521
mp 792 4522 860
mp 950 4523 998
subst 4438 4439 4326 4516 4524
mp 4417 4437 4525
mp 608 4526 1226
subst 4325 4327 1392 4416 4527
refl 4314
law 4529
subst 4324 4314 1392 4528 4530
+ 1392 1232
+ 1399 1238
= 4533 1399
imp 1489 4534
imp 395 4535
= 2576 424
imp 1496 4537
imp 395 4538
all 4539
= 2580 217
imp 1504 4541
imp 429 4542
all 4543
all 4544
+ 2587 452
= 4546 217
imp 1515 4547
imp 429 4548
all 4549
all 4550
all 4551
spec 468 1391 481
spec 4552 862 4553
spec 4545 54 4554
spec 4540 1391 4555
spec 4536 0 4556
mp 395 4557 487
mp 1487 4558 1596
= 4315 1392
= 4263 2511
+ 2511 0
= 4322 4562
imp 1365 4563
imp 4561 4564
= 4281 8
+ 4281 1
= 4567 11
imp 1365 4568
imp 4566 4569
all 4570
= 4301 8
+ 4301 20
= 4573 11
imp 187 4574
imp 4572 4575
all 4576
all 4577
spec 194 4315 265
spec 4578 1 4579
spec 4571 1392 4580
spec 4565 1232 4581
= 4263 0
+ 54 22
+ 54 4262
= 4585 0
+ 376 1039
+ 55 4587
+ 864 4588
+ 640 4587
= 4590 1391
+ 55 3475
+ 872 4592
= 4593 1399
imp 3525 4594
imp 538 4595
= 3526 8
= 3529 424
imp 4597 4598
imp 538 4599
all 4600
= 3536 217
imp 3534 4602
imp 551 4603
all 4604
all 4605
spec 1429 4587 1430
spec 4606 54 4607
spec 4601 1391 4608
spec 4596 0 4609
mp 538 4610 594
+ 55 1045
+ 704 4612
= 4613 1436
imp 1095 4614
imp 538 4615
= 3565 424
imp 1102 4617
imp 538 4618
all 4619
= 3570 217
imp 1110 4621
imp 551 4622
all 4623
all 4624
spec 1460 1039 1461
spec 4625 54 4626
spec 4620 388 4627
spec 4616 8 4628
mp 538 4629 594
mp 1093 4630 1152
mp 4591 4611 4631
= 22 4588
= 4262 0
= 4585 1159
imp 4634 4635
imp 1157 4636
= 4280 0
+ 54 4280
= 4639 11
imp 4638 4640
imp 1163 4641
all 4642
spec 1174 22 1175
spec 4643 864 4644
spec 4637 4588 4645
mp 949 4646 1031
+ 51 4587
+ 4648 863
+ 4587 862
= 4650 4587
+ 51 3475
+ 4652 871
= 4653 4592
imp 3661 4654
imp 538 4655
= 3662 8
= 3665 424
imp 4657 4658
imp 538 4659
all 4660
= 3672 217
imp 3670 4662
imp 551 4663
all 4664
all 4665
+ 3500 96
= 4667 8
+ 3679 559
= 4669 217
imp 4668 4670
imp 551 4671
all 4672
all 4673
all 4674
spec 575 4587 588
spec 4675 862 4676
spec 4666 54 4677
spec 4661 4587 4678
spec 4656 0 4679
mp 538 4680 594
+ 1039 637
= 4682 1039
+ 4612 915
= 4684 4612
imp 2971 4685
imp 395 4686
= 2972 8
= 3702 424
imp 4688 4689
imp 395 4690
all 4691
= 3706 217
imp 2979 4693
imp 429 4694
all 4695
all 4696
+ 2704 96
= 4698 8
+ 3577 452
= 4700 217
imp 4699 4701
imp 429 4702
all 4703
all 4704
all 4705
spec 468 1039 481
spec 4706 637 4707
spec 4697 54 4708
spec 4692 1039 4709
spec 4687 8 4710
mp 395 4711 487
spec 3009 20 3022
mp 395 4713 487
mp 745 4714 786
mp 4683 4712 4715
mp 4651 4681 4716
= 21 4648
= 188 3610
+ 3610 0
= 4262 4720
imp 88 4721
imp 4719 4722
= 4299 8
+ 4299 20
= 4725 11
imp 187 4726
imp 4724 4727
all 4728
all 4729
spec 194 21 265
spec 4730 0 4731
spec 4432 4648 4732
spec 4723 863 4733
= 188 0
+ 1041 639
+ 1040 638
= 4737 4587
+ 1046 646
= 4739 3475
+ 1049 650
= 4741 4652
imp 4740 4742
imp 745 4743
+ 1055 657
= 4745 8
+ 1058 661
= 4747 752
imp 4746 4748
imp 745 4749
all 4750
+ 1065 669
= 4752 8
+ 1068 673
= 4754 217
imp 4753 4755
imp 757 4756
all 4757
all 4758
+ 2705 96
= 4760 8
+ 2949 452
= 4762 217
imp 4761 4763
imp 757 4764
all 4765
all 4766
all 4767
spec 779 1040 780
spec 4768 638 4769
spec 4759 1 4770
spec 4751 4587 4771
spec 4744 0 4772
mp 745 4773 786
+ 1096 703
= 4775 4612
imp 2971 4776
imp 538 4777
+ 1103 711
= 4779 424
imp 4688 4780
imp 538 4781
all 4782
+ 1111 720
= 4784 217
imp 2979 4785
imp 551 4786
all 4787
all 4788
+ 2799 559
= 4790 217
imp 4699 4791
imp 551 4792
all 4793
all 4794
all 4795
spec 575 1039 588
spec 4796 637 4797
spec 4789 54 4798
spec 4783 1039 4799
spec 4778 8 4800
mp 538 4801 594
mp 4683 4802 4715
mp 4738 4774 4803
= 96 1180
+ 1180 0
= 188 4806
imp 187 4807
imp 4805 4808
= 210 11
imp 1158 4810
imp 805 4811
all 4812
spec 4019 8 4020
spec 4813 1041 4814
spec 4809 639 4815
mp 1155 4816 1222
mp 792 4817 860
subst 4735 4736 4648 4804 4818
mp 4718 4734 4819
mp 950 4820 998
subst 4634 4649 4588 4717 4821
mp 4633 4647 4822
subst 4586 4589 1392 4632 4823
spec 197 22 265
subst 4583 4584 1392 4824 4825
mp 4560 4582 4826
mp 1361 4827 1746
subst 4323 4532 1392 4559 4828
subst 4323 1392 4314 4531 4829
mp 4320 4321 4830
intro 4831
mp 4279 4318 4832
= 22 188
imp 4834 83
all 4835
imp 4836 83
+ 188 0
= 4838 210
imp 4839 83
all 4840
imp 4841 83
+ 210 8
= 4288 4843
imp 4844 83
all 4845
imp 4846 83
imp 297 4847
imp 4842 4848
+ 210 0
= 4850 4299
imp 4851 83
all 4852
imp 4853 83
+ 4280 0
+ 4299 8
= 4855 4856
imp 4857 83
all 4858
imp 4859 83
imp 92 4860
imp 4854 4861
all 4862
+ 4299 0
= 4864 96
imp 4865 83
all 4866
imp 4867 83
+ 4725 0
= 4869 119
imp 4870 83
all 4871
imp 4872 83
imp 92 4873
imp 4868 4874
all 4875
all 4876
spec 128 11 265
spec 4877 21 4878
spec 4863 130 4879
spec 4849 0 4880
= 97 111
imp 4882 83
all 4883
imp 4884 83
= 4838 2332
imp 4886 83
all 4887
imp 4888 83
imp 92 4889
imp 4885 4890
= 112 207
imp 4892 83
all 4893
imp 4894 83
= 118 4170
imp 4896 83
all 4897
imp 4898 83
imp 92 4899
imp 4895 4900
all 4901
spec 1855 20 1856
spec 4902 0 4903
spec 4891 8 4904
spec 1860 20 1861
mp 4257 4906 265
mp 260 4905 4907
spec 94 0 265
spec 93 8 4909
mp 261 4910 265
mp 158 4908 4911
mp 4837 4881 4912
mp 292 4913 265
mp 4275 4833 4914
mp 4268 4269 4915
intro 4916
mp 293 305 4917
mp 286 288 4918
+ 21 96
s 4920
+ 4921 0
= 4922 4920
imp 4923 83
all 4924
imp 4925 83
+ 11 20
spec 143 4927 265
+ 188 9
+ 4929 0
= 4930 4920
imp 4931 83
all 4932
imp 4933 83
= 4922 4929
imp 4935 83
all 4936
imp 4937 83
+ 188 111
s 4939
+ 4940 0
+ 210 130
= 4941 4942
imp 4943 83
all 4944
imp 4945 83
+ 4942 0
= 4947 8
imp 4948 83
all 4949
imp 4950 83
= 4941 8
imp 4952 83
all 4953
imp 4954 83
imp 4951 4955
imp 4946 4956
+ 210 207
s 4958
+ 4959 0
= 4960 20
imp 4961 83
all 4962
imp 4963 83
= 4960 8
imp 4965 83
all 4966
imp 4967 83
imp 92 4968
imp 4964 4969
all 4970
+ 21 147
s 4927
spec 109 4973 265
spec 4971 4972 4974
spec 4957 4927 4975
+ 4973 1
= 4977 4972
spec 4936 1 265
+ 4921 1
= 4980 0
= 0 4929
= 4929 0
+ 4648 641
+ 4587 640
= 4985 1391
+ 3475 647
= 4987 1396
+ 4652 651
= 4989 1399
imp 4988 4990
imp 538 4991
+ 3481 658
= 4993 8
+ 3664 662
= 4995 424
imp 4994 4996
imp 538 4997
all 4998
+ 3490 670
= 5000 8
+ 3671 674
= 5002 217
imp 5001 5003
imp 551 5004
all 5005
all 5006
spec 4675 640 4676
spec 5007 54 5008
spec 4999 1391 5009
spec 4992 0 5010
mp 538 5011 594
+ 1039 384
= 5013 388
+ 4612 704
= 5015 1436
imp 2783 5016
imp 395 5017
= 2784 8
+ 3564 712
= 5020 424
imp 5019 5021
imp 395 5022
all 5023
+ 3569 721
= 5025 217
imp 2791 5026
imp 429 5027
all 5028
all 5029
spec 4706 384 4707
spec 5030 54 5031
spec 5024 388 5032
spec 5018 8 5033
mp 395 5034 487
spec 2825 20 2845
mp 395 5036 487
mp 538 5037 594
mp 5014 5035 5038
mp 4986 5012 5039
= 4929 4720
imp 2027 5041
imp 4719 5042
= 4942 11
imp 2031 5044
imp 211 5045
all 5046
spec 4730 147 4731
spec 5047 4648 5048
spec 5043 641 5049
mp 4718 5050 4819
mp 2026 5051 2138
subst 4983 4984 1392 5040 5052
refl 4972
law 5054
subst 4982 4972 1392 5053 5055
= 4973 1392
= 4921 2511
= 4980 4562
imp 1365 5059
imp 5058 5060
= 4940 8
+ 4940 1
= 5063 11
imp 1365 5064
imp 5062 5065
all 5066
= 4959 8
+ 4959 20
= 5069 11
imp 187 5070
imp 5068 5071
all 5072
all 5073
spec 194 4973 265
spec 5074 1 5075
spec 5067 1392 5076
spec 5061 1232 5077
= 4921 0
+ 54 4927
+ 54 4920
= 5081 0
= 4927 4588
= 4920 0
= 5081 1159
imp 5084 5085
imp 1157 5086
= 4939 0
+ 54 4939
= 5089 11
imp 5088 5090
imp 1163 5091
all 5092
spec 1174 4927 1175
spec 5093 864 5094
spec 5087 4588 5095
mp 949 5096 1031
+ 4326 1041
+ 638 1040
= 5099 4587
+ 4332 1049
= 5101 4592
imp 3898 5102
imp 395 5103
= 3899 8
+ 4339 1058
= 5106 424
imp 5105 5107
imp 395 5108
all 5109
+ 4347 1068
= 5111 217
imp 3906 5112
imp 429 5113
all 5114
all 5115
spec 4361 1040 4362
spec 5116 54 5117
spec 5110 4587 5118
spec 5104 0 5119
mp 395 5120 487
+ 637 1039
= 5122 1039
+ 703 1096
= 5124 4612
imp 3937 5125
imp 395 5126
= 3938 8
= 3940 424
imp 5128 5129
imp 395 5130
all 5131
= 3946 217
imp 3945 5133
imp 429 5134
all 5135
all 5136
spec 737 1039 738
spec 5137 54 5138
spec 5132 1039 5139
spec 5127 8 5140
mp 395 5141 487
spec 3978 20 3998
mp 538 5143 594
mp 745 5144 786
mp 5123 5142 5145
mp 5100 5121 5146
= 4920 4420
imp 1158 5148
imp 4419 5149
= 4939 11
imp 1164 5151
imp 4424 5152
all 5153
spec 4433 20 4434
spec 5154 4326 5155
spec 5150 1041 5156
mp 4417 5157 4525
mp 1155 5158 1222
subst 5084 5098 4588 5147 5159
mp 5083 5097 5160
subst 5082 4589 1392 4632 5161
spec 197 4927 265
subst 5079 5080 1392 5162 5163
mp 5057 5078 5164
mp 1361 5165 1746
subst 4981 4532 1392 4559 5166
subst 4981 1392 4972 5056 5167
mp 4978 4979 5168
intro 5169
mp 4938 4976 5170
= 4838 21
imp 5172 83
all 5173
imp 5174 83
= 4850 188
imp 5176 83
all 5177
imp 5178 83
= 4947 4262
imp 5180 83
all 5181
imp 5182 83
imp 166 5183
imp 5179 5184
= 4864 210
imp 5186 83
all 5187
imp 5188 83
= 4869 4843
imp 5190 83
all 5191
imp 5192 83
imp 92 5193
imp 5189 5194
all 5195
+ 208 0
= 5197 96
imp 5198 83
all 5199
imp 5200 83
+ 208 20
+ 5202 0
= 5203 119
imp 5204 83
all 5205
imp 5206 83
imp 92 5207
imp 5201 5208
all 5209
all 5210
spec 128 21 265
spec 5211 11 5212
spec 5196 147 5213
spec 5185 20 5214
= 4850 119
imp 5216 83
all 5217
imp 5218 83
imp 105 5219
imp 116 5220
= 1847 2332
imp 5222 83
all 5223
imp 5224 83
imp 92 5225
imp 241 5226
all 5227
= 2394 96
imp 5229 83
all 5230
imp 5231 83
= 4169 119
imp 5233 83
all 5234
imp 5235 83
imp 92 5236
imp 5232 5237
all 5238
all 5239
spec 128 20 265
spec 5240 8 5241
spec 5228 8 5242
spec 5221 0 5243
= 112 8
imp 5245 83
all 5246
imp 5247 83
imp 1158 5248
spec 94 20 265
spec 5249 8 5250
subst 278 8 20 265 2364
mp 40 5251 5252
mp 101 5244 5253
spec 1860 0 1861
subst 261 0 8 265 4203
mp 88 5255 5256
mp 92 5254 5257
mp 5175 5215 5258
mp 1880 5259 265
mp 4934 5171 5260
mp 4926 4928 5261
intro 5262
mp 1881 1883 5263
mp 105 4919 5264
intro 5265
intro 5266
gen 5267
gen 5268
gen 5269
spec 4261 96 5270
spec 4256 8 5271
spec 4252 0 5272
mp 244 5273 265
mp 261 5274 265
intro 5275
= 2326 206
imp 5277 83
all 5278
imp 5279 83
= 623 207
imp 268 302
imp 5281 5282
imp 5280 5283
= 2340 2404
imp 5285 83
all 5286
imp 5287 83
= 317 206
imp 273 158
imp 5289 5290
imp 5288 5291
all 5292
= 249 2416
imp 5294 83
all 5295
imp 5296 83
= 317 2404
imp 278 158
imp 5298 5299
imp 5297 5300
all 5301
all 5302
= 249 111
imp 5304 83
all 5305
imp 5306 83
= 317 96
imp 5308 5299
imp 5307 5309
all 5310
all 5311
all 5312
imp 293 286
spec 184 8 265
spec 5314 0 5315
+ 111 234
+ 5317 96
+ 5318 8
s 5319
+ 5320 0
= 5321 5319
imp 5322 83
all 5323
imp 5324 83
+ 96 317
+ 5326 20
+ 5327 0
spec 143 5328 265
+ 246 111
+ 5330 8
+ 5331 130
+ 5332 0
= 5333 5319
imp 5334 83
all 5335
imp 5336 83
= 5321 5332
imp 5338 83
all 5339
imp 5340 83
+ 207 623
+ 5342 111
+ 5343 20
s 5344
+ 5345 0
+ 228 207
+ 5347 20
+ 5348 246
= 5346 5349
imp 5350 83
all 5351
imp 5352 83
+ 5349 0
= 5354 8
imp 5355 83
all 5356
imp 5357 83
= 5346 8
imp 5359 83
all 5360
imp 5361 83
imp 5358 5362
imp 5353 5363
+ 206 1784
+ 5365 207
+ 5366 96
s 5367
+ 5368 0
= 5369 20
imp 5370 83
all 5371
imp 5372 83
= 5369 8
imp 5374 83
all 5375
imp 5376 83
imp 92 5377
imp 5373 5378
all 5379
+ 130 96
+ 5381 0
+ 5382 9
s 5328
spec 109 5384 265
spec 5380 5383 5385
spec 5364 5328 5386
+ 5384 1
= 5388 5383
spec 5339 1 265
+ 5320 1
= 5391 0
+ 55 1363
= 0 5332
= 5332 0
+ 55 1599
+ 376 647
+ 51 5397
+ 5396 5398
+ 1599 5397
= 5400 1363
+ 199 1404
+ 377 658
+ 5402 5403
+ 377 1244
= 5404 5405
+ 55 5402
+ 51 5403
+ 5407 5408
+ 55 5405
= 5409 5410
imp 5406 5411
imp 395 5412
+ 396 1413
+ 399 670
+ 5414 5415
= 5416 8
+ 55 5414
+ 51 5415
+ 5418 5419
= 5420 424
imp 5417 5421
imp 395 5422
all 5423
+ 413 1513
+ 416 1075
+ 5425 5426
= 5427 8
+ 55 5425
+ 51 5426
+ 5429 5430
= 5431 217
imp 5428 5432
imp 429 5433
all 5434
all 5435
+ 430 2557
+ 5437 96
= 5438 8
+ 55 5437
+ 5440 452
= 5441 217
imp 5439 5442
imp 429 5443
all 5444
all 5445
all 5446
spec 468 1599 481
spec 5447 5397 5448
spec 5436 54 5449
spec 5424 1363 5450
spec 5413 0 5451
mp 395 5452 487
= 1957 1244
= 1959 1247
imp 5454 5455
imp 538 5456
= 1966 424
imp 1965 5458
imp 538 5459
all 5460
+ 1513 1075
= 5462 8
+ 55 1075
+ 1516 5464
= 5465 217
imp 5463 5466
imp 551 5467
all 5468
all 5469
+ 51 2557
+ 5471 559
= 5472 217
imp 2596 5473
imp 551 5474
all 5475
all 5476
all 5477
spec 575 1396 588
spec 5478 647 5479
spec 5470 54 5480
spec 5461 404 5481
spec 5457 8 5482
mp 538 5483 594
= 1985 1243
= 1987 1295
imp 5485 5486
imp 395 5487
= 1994 424
imp 1993 5489
imp 395 5490
all 5491
+ 1512 447
= 5493 8
+ 1555 1118
= 5495 217
imp 5494 5496
imp 429 5497
all 5498
all 5499
spec 2636 397 2637
spec 5500 54 5501
spec 5492 403 5502
spec 5488 20 5503
mp 395 5504 487
spec 2008 96 2020
mp 395 5506 487
mp 536 5507 604
mp 1980 5505 5508
mp 1952 5484 5509
mp 5401 5453 5510
= 9 5398
= 5382 5396
+ 376 5402
= 5331 5514
+ 5514 0
= 5332 5516
imp 2031 5517
imp 5515 5518
= 5348 8
= 5349 11
imp 612 5521
imp 5520 5522
all 5523
+ 271 206
+ 5525 96
= 5526 8
+ 5526 20
= 5528 11
imp 187 5529
imp 5527 5530
all 5531
all 5532
spec 194 5382 265
spec 5533 9 5534
spec 5524 5396 5535
spec 5519 5398 5536
= 5331 0
+ 51 1599
+ 5539 2517
+ 1599 2516
= 5541 1599
+ 5402 2522
= 5543 5402
+ 51 5402
+ 5545 2526
= 5546 5407
imp 5544 5547
imp 538 5548
+ 5414 2533
= 5550 8
+ 51 5414
+ 5552 2537
= 5553 424
imp 5551 5554
imp 538 5555
all 5556
+ 5425 2544
= 5558 8
+ 51 5425
+ 5560 2548
= 5561 217
imp 5559 5562
imp 551 5563
all 5564
all 5565
+ 51 5437
+ 5567 559
= 5568 217
imp 5439 5569
imp 551 5570
all 5571
all 5572
all 5573
spec 575 1599 588
spec 5574 2516 5575
spec 5566 54 5576
spec 5557 1599 5577
spec 5549 0 5578
mp 538 5579 594
+ 1497 1248
= 5581 1497
imp 2575 5582
imp 745 5583
+ 1505 1259
= 5585 752
imp 1504 5586
imp 745 5587
all 5588
+ 1516 2588
= 5590 217
imp 2586 5591
imp 757 5592
all 5593
all 5594
+ 5471 452
= 5596 217
imp 2596 5597
imp 757 5598
all 5599
all 5600
all 5601
spec 779 1396 780
spec 5602 868 5603
spec 5595 1 5604
spec 5589 1396 5605
spec 5584 8 5606
mp 745 5607 786
mp 1489 5608 2646
mp 5542 5580 5609
= 5381 5539
+ 387 5402
= 5330 5612
+ 5612 0
= 5331 5614
imp 88 5615
imp 5613 5616
= 5347 8
= 5348 11
imp 187 5619
imp 5618 5620
all 5621
= 5525 8
+ 5525 20
= 5624 11
imp 187 5625
imp 5623 5626
all 5627
all 5628
spec 194 5381 265
spec 5629 0 5630
spec 5622 5539 5631
spec 5617 2517 5632
= 5330 0
+ 2679 2877
+ 2678 1180
= 5636 1599
+ 2684 2882
= 5638 5402
+ 2688 2886
= 5640 5545
imp 5639 5641
imp 745 5642
+ 2694 2892
= 5644 8
+ 2698 2896
= 5646 752
imp 5645 5647
imp 745 5648
all 5649
+ 2707 2903
= 5651 8
+ 2711 2907
= 5653 217
imp 5652 5654
imp 757 5655
all 5656
all 5657
+ 1266 3199
+ 430 5659
+ 5660 96
= 5661 8
+ 51 5660
+ 5663 452
= 5664 217
imp 5662 5665
imp 757 5666
all 5667
all 5668
all 5669
spec 779 2678 780
spec 5670 1180 5671
spec 5658 1 5672
spec 5650 1599 5673
spec 5643 0 5674
mp 745 5675 786
= 2194 1404
+ 2742 1058
= 5678 1497
imp 5677 5679
imp 745 5680
+ 2750 1068
= 5682 752
imp 2202 5683
imp 745 5684
all 5685
+ 448 2705
= 5687 8
+ 2759 2949
= 5689 217
imp 5688 5690
imp 757 5691
all 5692
all 5693
+ 5659 96
= 5695 8
+ 51 5659
+ 5697 452
= 5698 217
imp 5696 5699
imp 757 5700
all 5701
all 5702
all 5703
spec 779 398 780
spec 5704 1046 5705
spec 5694 1 5706
spec 5686 1396 5707
spec 5681 8 5708
mp 745 5709 786
= 2218 1441
imp 3563 5711
imp 395 5712
= 2223 424
imp 1110 5714
imp 395 5715
all 5716
+ 521 2799
= 5718 217
imp 3576 5719
imp 429 5720
all 5721
all 5722
+ 55 3199
+ 5724 452
= 5725 217
imp 3276 5726
imp 429 5727
all 5728
all 5729
all 5730
spec 468 397 481
spec 5731 1045 5732
spec 5723 54 5733
spec 5717 400 5734
spec 5713 20 5735
mp 395 5736 487
mp 1095 5737 3591
mp 2189 5710 5738
mp 5637 5676 5739
+ 387 2684
= 246 5741
+ 5741 0
= 5330 5743
imp 1164 5744
imp 5742 5745
= 5347 11
imp 4010 5747
imp 1700 5748
all 5749
spec 1711 96 1712
spec 5750 2679 5751
spec 5746 2877 5752
mp 2852 5753 3370
mp 3030 5754 3105
subst 5634 5635 5539 5740 5755
mp 5611 5633 5756
mp 2649 5757 3403
subst 5538 5540 5396 5610 5758
mp 5513 5537 5759
= 1037 0
+ 3160 2878
+ 1156 951
= 5763 5397
+ 3165 2883
= 5765 5403
+ 3169 2887
= 5767 5408
imp 5766 5768
imp 745 5769
+ 3175 2893
= 5771 8
+ 3179 2897
= 5773 752
imp 5772 5774
imp 745 5775
all 5776
+ 3186 2904
= 5778 8
+ 3190 2908
= 5780 217
imp 5779 5781
imp 757 5782
all 5783
all 5784
spec 3211 951 3212
spec 5785 1 5786
spec 5777 5397 5787
spec 5770 0 5788
mp 745 5789 786
= 2051 658
= 2053 662
imp 5791 5792
imp 538 5793
= 2060 424
imp 2059 5795
imp 538 5796
all 5797
+ 1075 898
= 5799 8
+ 1078 901
= 5801 217
imp 5800 5802
imp 551 5803
all 5804
all 5805
spec 3556 868 3557
spec 5806 54 5807
spec 5798 647 5808
spec 5794 8 5809
mp 538 5810 594
= 2081 712
imp 3257 5812
imp 745 5813
= 2088 752
imp 2087 5815
imp 745 5816
all 5817
+ 1118 933
= 5819 217
imp 3268 5820
imp 757 5821
all 5822
all 5823
+ 3277 452
= 5825 217
imp 3276 5826
imp 757 5827
all 5828
all 5829
all 5830
spec 779 397 780
spec 5831 645 5832
spec 5824 1 5833
spec 5818 397 5834
spec 5814 20 5835
mp 745 5836 786
mp 2074 5837 3293
mp 2046 5811 5838
mp 5764 5790 5839
= 1037 3301
imp 187 5841
imp 3300 5842
= 557 11
imp 1158 5844
imp 1163 5845
all 5846
spec 1174 8 1175
spec 5847 3160 5848
spec 5843 2878 5849
mp 3298 5850 3324
mp 3029 5851 3156
subst 5761 5762 5398 5840 5852
spec 197 8 265
subst 2031 2040 5398 5853 5854
mp 5512 5760 5855
subst 5395 5399 5393 5511 5856
refl 5383
law 5858
subst 5394 5383 5393 5857 5859
+ 5393 3409
+ 1363 2516
= 5862 1363
+ 5405 2522
= 5864 5405
+ 5410 3411
= 5866 5410
imp 5865 5867
imp 395 5868
+ 399 1255
+ 5870 2533
= 5871 8
+ 55 5870
+ 5873 3417
= 5874 424
imp 5872 5875
imp 395 5876
all 5877
+ 416 1268
+ 5879 2544
= 5880 8
+ 55 5879
+ 5882 3424
= 5883 217
imp 5881 5884
imp 429 5885
all 5886
all 5887
+ 2555 378
+ 1266 5889
+ 433 5890
+ 5891 96
= 5892 8
+ 55 5891
+ 5894 452
= 5895 217
imp 5893 5896
imp 429 5897
all 5898
all 5899
all 5900
spec 468 1363 481
spec 5901 2516 5902
spec 5888 54 5903
spec 5878 1363 5904
spec 5869 0 5905
mp 395 5906 487
= 1245 1244
= 1249 1247
imp 5908 5909
imp 395 5910
= 1260 424
imp 1257 5912
imp 395 5913
all 5914
+ 1268 898
= 5916 8
+ 1271 2588
= 5918 217
imp 5917 5919
imp 429 5920
all 5921
all 5922
+ 5890 96
= 5924 8
+ 55 5890
+ 5926 452
= 5927 217
imp 5925 5928
imp 429 5929
all 5930
all 5931
all 5932
spec 468 404 481
spec 5933 868 5934
spec 5923 54 5935
spec 5915 404 5936
spec 5911 8 5937
mp 395 5938 487
= 1293 1243
= 1296 1295
imp 5940 5941
imp 395 5942
= 1304 424
imp 1302 5944
imp 395 5945
all 5946
+ 1267 681
= 5948 8
+ 1312 933
= 5950 217
imp 5949 5951
imp 429 5952
all 5953
all 5954
+ 5889 96
= 5956 8
+ 55 5889
+ 5958 452
= 5959 217
imp 5957 5960
imp 429 5961
all 5962
all 5963
all 5964
spec 468 403 481
spec 5965 645 5966
spec 5955 54 5967
spec 5947 403 5968
spec 5943 20 5969
mp 395 5970 487
spec 1331 96 1354
mp 395 5972 487
mp 1327 5973 1357
mp 1288 5971 5974
mp 1237 5939 5975
mp 5863 5907 5976
= 5384 5393
+ 376 5405
= 5320 5979
+ 5979 0
= 5391 5981
imp 1365 5982
imp 5980 5983
= 5345 8
+ 5345 1
= 5986 11
imp 1365 5987
imp 5985 5988
all 5989
= 5368 8
+ 5368 20
= 5992 11
imp 187 5993
imp 5991 5994
all 5995
all 5996
spec 194 5384 265
spec 5997 1 5998
spec 5990 5393 5999
spec 5984 3409 6000
= 5320 0
+ 54 5328
+ 54 5319
= 6004 0
+ 3160 2512
+ 1156 2511
= 6007 1363
+ 3165 2521
= 6009 5405
+ 3169 2528
= 6011 5410
imp 6010 6012
imp 538 6013
+ 3175 2532
= 6015 8
+ 3179 3416
= 6017 424
imp 6016 6018
imp 538 6019
all 6020
+ 3186 2543
= 6022 8
+ 3190 3423
= 6024 217
imp 6023 6025
imp 551 6026
all 6027
all 6028
spec 3517 2511 3518
spec 6029 54 6030
spec 6021 1363 6031
spec 6014 0 6032
mp 538 6033 594
= 1405 1244
= 1408 1247
imp 6035 6036
imp 538 6037
= 1417 424
imp 1415 6039
imp 538 6040
all 6041
+ 1075 1513
= 6043 8
+ 1078 2587
= 6045 217
imp 6044 6046
imp 551 6047
all 6048
all 6049
spec 3556 1396 3557
spec 6050 54 6051
spec 6042 404 6052
spec 6038 8 6053
mp 538 6054 594
= 500 1243
= 1442 1295
imp 6056 6057
imp 538 6058
= 1448 424
imp 510 6060
imp 538 6061
all 6062
+ 447 1512
= 6064 8
+ 1118 1555
= 6066 217
imp 6065 6067
imp 551 6068
all 6069
all 6070
spec 3284 400 3285
spec 6071 54 6072
spec 6063 403 6073
spec 6059 20 6074
mp 538 6075 594
spec 545 96 592
mp 538 6077 594
mp 536 6078 604
mp 492 6076 6079
mp 1398 6055 6080
mp 6008 6034 6081
= 5328 2512
= 5319 0
= 6004 3301
imp 6084 6085
imp 3300 6086
= 5344 0
+ 54 5344
= 6089 11
imp 6088 6090
imp 1163 6091
all 6092
spec 1174 5328 1175
spec 6093 3160 6094
spec 6087 2512 6095
mp 3298 6096 3324
= 5327 2515
= 5318 2651
= 5319 2653
imp 88 6100
imp 6099 6101
= 5343 8
= 5344 11
imp 187 6104
imp 6103 6105
all 6106
= 5366 8
+ 5366 20
= 6109 11
imp 187 6110
imp 6108 6111
all 6112
all 6113
spec 194 5327 265
spec 6114 0 6115
spec 6107 2515 6116
spec 6102 2517 6117
= 5318 0
+ 376 401
+ 51 6120
+ 6121 3161
+ 6120 793
= 6123 2511
+ 377 418
+ 6125 3166
= 6126 2521
+ 51 6125
+ 6128 3170
= 6129 2525
imp 6127 6130
imp 745 6131
+ 399 435
+ 6133 3176
= 6134 8
+ 51 6133
+ 6136 3180
= 6137 752
imp 6135 6138
imp 745 6139
all 6140
+ 416 1646
+ 6142 3187
= 6143 8
+ 51 6142
+ 6145 3191
= 6146 217
imp 6144 6147
imp 757 6148
all 6149
all 6150
+ 446 2556
+ 433 6152
+ 6153 96
= 6154 8
+ 51 6153
+ 6156 452
= 6157 217
imp 6155 6158
imp 757 6159
all 6160
all 6161
all 6162
spec 779 6120 780
spec 6163 793 6164
spec 6151 1 6165
spec 6141 2511 6166
spec 6132 0 6167
mp 745 6168 786
= 1631 1404
+ 55 418
+ 6171 661
= 6172 1407
imp 6170 6173
imp 395 6174
+ 55 435
+ 6176 673
= 6177 424
imp 1639 6178
imp 395 6179
all 6180
+ 1646 682
= 6182 8
+ 55 1646
+ 6184 685
= 6185 217
imp 6183 6186
imp 429 6187
all 6188
all 6189
+ 6152 96
= 6191 8
+ 55 6152
+ 6193 452
= 6194 217
imp 6192 6195
imp 429 6196
all 6197
all 6198
all 6199
spec 468 401 481
spec 6200 646 6201
spec 6190 54 6202
spec 6181 1396 6203
spec 6175 8 6204
mp 395 6205 487
= 1667 1441
imp 2611 6207
imp 538 6208
= 1672 424
imp 1546 6210
imp 538 6211
all 6212
+ 1678 730
= 6214 217
imp 2620 6215
imp 551 6216
all 6217
all 6218
+ 51 2556
+ 6220 559
= 6221 217
imp 2628 6222
imp 551 6223
all 6224
all 6225
all 6226
spec 575 400 588
spec 6227 645 6228
spec 6219 54 6229
spec 6213 400 6230
spec 6209 20 6231
mp 538 6232 594
mp 1533 6233 2645
mp 1626 6206 6234
mp 6124 6169 6235
= 5326 6121
+ 387 6125
= 5317 6238
+ 6238 0
= 5318 6240
imp 1158 6241
imp 6239 6242
= 5342 8
= 5343 11
imp 1164 6245
imp 6244 6246
all 6247
= 5365 8
+ 5365 20
= 6250 11
imp 187 6251
imp 6249 6252
all 6253
all 6254
spec 194 5326 265
spec 6255 20 6256
spec 6248 6121 6257
spec 6243 3161 6258
= 5317 0
+ 2877 5398
+ 1180 5397
= 6262 6120
+ 2882 5403
= 6264 6125
+ 2886 5408
= 6266 6128
imp 6265 6267
imp 745 6268
+ 2892 5415
= 6270 8
+ 2896 5419
= 6272 752
imp 6271 6273
imp 745 6274
all 6275
+ 2903 5426
= 6277 8
+ 2907 5430
= 6279 217
imp 6278 6280
imp 757 6281
all 6282
all 6283
spec 2925 5397 2926
spec 6284 1 6285
spec 6276 6120 6286
spec 6269 0 6287
mp 745 6288 786
+ 1046 647
= 6290 401
+ 1055 658
= 6292 418
+ 1058 662
= 6294 6171
imp 6293 6295
imp 538 6296
+ 1065 670
= 6298 8
+ 1068 674
= 6300 424
imp 6299 6301
imp 538 6302
all 6303
+ 2705 1075
= 6305 8
+ 2949 5464
= 6307 217
imp 6306 6308
imp 551 6309
all 6310
all 6311
spec 2963 647 2964
spec 6312 54 6313
spec 6304 401 6314
spec 6297 8 6315
mp 538 6316 594
+ 1103 712
= 6318 503
imp 2785 6319
imp 745 6320
+ 1111 721
= 6322 752
imp 2791 6323
imp 745 6324
all 6325
+ 2799 1118
= 6327 217
imp 2798 6328
imp 757 6329
all 6330
all 6331
spec 2999 397 3000
spec 6332 1 6333
spec 6326 400 6334
spec 6321 20 6335
mp 745 6336 786
mp 2783 6337 2848
mp 6291 6317 6338
mp 6263 6289 6339
= 317 5398
= 5317 3033
imp 800 6342
imp 3032 6343
= 623 0
= 5342 11
imp 6345 6346
imp 3037 6347
all 6348
spec 3048 317 3049
spec 6349 2877 6350
spec 6344 5398 6351
mp 3030 6352 3105
+ 2878 3160
+ 951 1156
= 6355 5397
+ 2883 3165
= 6357 5403
+ 2887 3169
= 6359 5408
imp 6358 6360
imp 745 6361
+ 2893 3175
= 6363 8
+ 2897 3179
= 6365 752
imp 6364 6366
imp 745 6367
all 6368
+ 2904 3186
= 6370 8
+ 2908 3190
= 6372 217
imp 6371 6373
imp 757 6374
all 6375
all 6376
+ 446 3878
+ 433 6378
+ 6379 96
= 6380 8
+ 51 6379
+ 6382 452
= 6383 217
imp 6381 6384
imp 757 6385
all 6386
all 6387
all 6388
spec 779 951 780
spec 6389 1156 6390
spec 6377 1 6391
spec 6369 5397 6392
spec 6362 0 6393
mp 745 6394 786
= 878 658
= 882 662
imp 6396 6397
imp 395 6398
= 892 424
imp 889 6400
imp 395 6401
all 6402
+ 898 1075
= 6404 8
+ 901 1078
= 6406 217
imp 6405 6407
imp 429 6408
all 6409
all 6410
+ 6378 96
= 6412 8
+ 55 6378
+ 6414 452
= 6415 217
imp 6413 6416
imp 429 6417
all 6418
all 6419
all 6420
spec 468 868 481
spec 6421 647 6422
spec 6411 54 6423
spec 6403 647 6424
spec 6399 8 6425
mp 395 6426 487
= 709 414
= 921 712
imp 6428 6429
imp 745 6430
= 927 752
imp 719 6432
imp 745 6433
all 6434
+ 681 447
= 6436 8
+ 933 1118
= 6438 217
imp 6437 6439
imp 757 6440
all 6441
all 6442
+ 51 3878
+ 6444 452
= 6445 217
imp 3960 6446
imp 757 6447
all 6448
all 6449
all 6450
spec 779 645 780
spec 6451 397 6452
spec 6443 1 6453
spec 6435 397 6454
spec 6431 20 6455
mp 745 6456 786
spec 750 96 784
mp 745 6458 786
mp 538 6459 594
mp 702 6457 6460
mp 870 6427 6461
mp 6356 6395 6462
= 20 3107
+ 3107 0
= 234 6465
imp 953 6466
imp 6464 6467
= 623 11
imp 953 6469
imp 186 6470
all 6471
spec 810 54 811
spec 6472 2878 6473
spec 6468 3160 6474
mp 3029 6475 3156
mp 3298 6476 3324
subst 800 6354 5398 6463 6477
mp 6341 6353 6478
subst 6260 6261 6121 6340 6479
mp 6237 6259 6480
mp 3297 6481 3367
subst 6119 6122 2515 6236 6482
mp 6098 6118 6483
mp 2649 6484 3403
subst 6084 2518 2512 2648 6485
mp 6083 6097 6486
subst 6005 6006 5393 6082 6487
spec 197 5328 265
subst 6002 6003 5393 6488 6489
mp 5978 6001 6490
mp 3446 6491 4051
subst 5392 5861 5393 5977 6492
subst 5392 5393 5383 5860 6493
mp 5389 5390 6494
intro 6495
mp 5341 5387 6496
+ 5331 0
= 6498 5318
imp 6499 83
all 6500
imp 6501 83
+ 5348 0
= 6503 5343
imp 6504 83
all 6505
imp 6506 83
+ 5343 8
= 5354 6508
imp 6509 83
all 6510
imp 6511 83
imp 292 6512
imp 6507 6513
+ 5526 0
= 6515 5366
imp 6516 83
all 6517
imp 6518 83
+ 5528 0
+ 5366 8
= 6520 6521
imp 6522 83
all 6523
imp 6524 83
imp 92 6525
imp 6519 6526
all 6527
+ 2291 2404
+ 6529 111
+ 6530 0
= 6531 96
imp 6532 83
all 6533
imp 6534 83
+ 6530 20
+ 6536 0
= 6537 119
imp 6538 83
all 6539
imp 6540 83
imp 92 6541
imp 6535 6542
all 6543
all 6544
spec 128 5382 265
spec 6545 5327 6546
spec 6528 9 6547
spec 6514 0 6548
+ 5330 0
= 6550 5317
imp 6551 83
all 6552
imp 6553 83
+ 5347 0
= 6555 5342
imp 6556 83
all 6557
imp 6558 83
+ 5342 8
= 6503 6560
imp 6561 83
all 6562
imp 6563 83
imp 92 6564
imp 6559 6565
+ 5525 0
= 6567 5365
imp 6568 83
all 6569
imp 6570 83
+ 5624 0
+ 5365 8
= 6572 6573
imp 6574 83
all 6575
imp 6576 83
imp 92 6577
imp 6571 6578
all 6579
+ 6529 0
= 6581 96
imp 6582 83
all 6583
imp 6584 83
+ 6529 20
+ 6586 0
= 6587 119
imp 6588 83
all 6589
imp 6590 83
imp 92 6591
imp 6585 6592
all 6593
all 6594
spec 128 5381 265
spec 6595 5326 6596
spec 6580 0 6597
spec 6566 20 6598
= 112 234
imp 6600 83
all 6601
imp 6602 83
= 237 8
imp 6604 83
all 6605
imp 6606 83
= 6555 4170
imp 6608 83
all 6609
imp 6610 83
imp 6607 6611
imp 233 6612
+ 206 8
= 2331 6614
imp 6615 83
all 6616
imp 6617 83
imp 92 6618
imp 5280 6619
all 6620
spec 2354 96 2355
spec 6621 96 6622
spec 6613 317 6623
mp 5307 6624 265
= 96 317
imp 1164 6607
spec 94 96 265
spec 6627 317 6628
= 0 234
refl 317
law 6631
subst 6630 317 96 265 6632
mp 6626 6629 6633
mp 6603 6625 6634
mp 6554 6599 6635
spec 93 20 4909
mp 278 6637 265
mp 286 6636 6638
mp 6502 6549 6639
mp 166 6640 265
mp 5337 6497 6641
mp 5325 5329 6642
intro 6643
mp 182 5316 6644
intro 6645
intro 6646
intro 6647
gen 6648
gen 6649
gen 6650
gen 6651
spec 5313 111 6652
spec 5303 96 6653
spec 5293 20 6654
spec 5284 8 6655
mp 233 6656 265
mp 235 6657 265
mp 244 6658 265
mp 260 265 6659
mp 261 5276 6660
intro 6661
mp 233 265 265
mp 244 6662 6663
intro 6664
mp 235 6665 6663
mp 264 265 6666
intro 6667
mp 263 4250 6668
intro 6669
dne 6670
intro 6671
imp 262 83
imp 256 6673
mp 262 265 265
intro 6675
intro 6676
mp 6674 265 6677
intro 6678
dne 6679
mp 262 6672 6680
intro 6681
mp 256 265 265
intro 6683
intro 6684
mp 6674 265 6685
intro 6686
dne 6687
mp 256 6682 6688
intro 6689
imp 248 83
imp 245 6691
mp 248 265 265
intro 6693
intro 6694
mp 6692 265 6695
intro 6696
dne 6697
mp 248 6690 6698
intro 6699
mp 245 265 265
intro 6701
intro 6702
mp 6692 265 6703
intro 6704
dne 6705
mp 245 6700 6706
intro 6707
imp 243 83
imp 236 6709
mp 243 265 265
intro 6711
intro 6712
mp 6710 265 6713
intro 6714
dne 6715
mp 243 6708 6716
intro 6717
mp 236 265 265
intro 6719
intro 6720
mp 6710 265 6721
intro 6722
dne 6723
mp 236 6718 6724
intro 6725
intro 6726
intro 6727
gen 6728
gen 6729
gen 6730
gen 6731
gen 6732
intro 6733
* 2404 8
+ 6735 207
* 206 8
+ 6737 111
+ 6736 6738
= 6739 0
* 208 0
+ 6741 210
+ 2404 206
* 6743 8
+ 6744 4299
= 6745 0
+ 70 210
* 96 8
+ 6748 4299
+ 6748 0
= 6749 6750
refl 6747
law 6752
subst 6751 210 8 265 6753
+ 64 4299
= 6745 6755
refl 6742
law 6757
subst 6756 208 20 265 6758
subst 6746 6747 217 6754 6759
* 0 207
* 0 206
+ 6762 2437
+ 6761 6763
= 0 6745
+ 6761 6762
+ 6766 2437
* 8 206
* 8 2404
+ 6768 6769
+ 6770 0
+ 6769 0
+ 6768 6772
= 6771 6773
* 20 2404
+ 6775 8
+ 6776 0
+ 6775 11
= 6777 6778
all 6779
spec 26 6761 265
spec 6780 6762 6781
spec 6774 2437 6782
+ 6766 210
+ 6770 4299
= 6785 6771
+ 0 207
= 237 6787
spec 18 111 265
spec 6788 96 6789
refl 6784
law 6791
subst 6786 210 2437 6790 6792
+ 0 4299
= 6745 6794
= 6744 0
* 2484 0
+ 206 2404
* 6798 8
= 6799 0
+ 214 212
+ 6737 6735
= 6802 0
+ 6761 212
+ 6768 6735
+ 6768 0
= 6805 6806
* 2404 0
* 0 2404
= 6808 6809
spec 66 206 265
spec 6810 0 6811
refl 6804
law 6813
subst 6807 212 6762 6812 6814
+ 0 6735
= 6802 6816
= 212 6762
spec 66 207 265
spec 6818 0 6819
refl 6801
law 6821
subst 6817 214 6761 6820 6822
subst 6803 6804 6766 6815 6823
* 6798 0
+ 212 6808
= 6825 6826
+ 2404 8
* 6828 0
+ 6808 59
= 6829 6830
all 6831
spec 80 207 265
spec 6832 206 6833
spec 6827 0 6834
subst 6800 6801 6766 6824 6835
= 6744 64
+ 0 2404
= 2405 6838
spec 18 206 265
spec 6839 207 6840
refl 6741
law 6842
subst 6837 208 2484 6841 6843
subst 6796 6797 6766 6836 6844
subst 6795 6741 6766 6845 6758
subst 6746 6784 6767 6793 6846
subst 6746 6767 6764 6783 6847
subst 6765 6742 6764 6848 6758
+ 6762 111
+ 6761 96
+ 6850 6851
+ 6769 207
+ 6768 111
+ 6853 6854
= 6855 0
+ 6761 2437
+ 6762 6857
+ 6769 6806
= 6859 6773
* 20 2416
+ 6861 11
+ 6861 0
+ 8 6863
= 6862 6864
all 6865
spec 37 6762 265
spec 6866 6761 6867
spec 6860 2437 6868
+ 111 6851
+ 6762 6870
+ 207 6854
+ 6769 6872
= 6873 6772
= 6872 0
+ 6761 210
+ 6768 4299
= 6877 6806
refl 6876
law 6879
subst 6878 210 2437 6790 6880
+ 207 6806
+ 6768 237
= 6882 6883
+ 206 11
+ 8 2394
= 6885 6886
all 6887
spec 37 111 265
spec 6888 6761 6889
spec 6884 96 6890
subst 6875 6876 6857 6881 6891
refl 6871
law 6893
subst 6874 6870 6857 6892 6894
+ 6853 0
+ 6769 237
= 6896 6897
+ 6861 8
+ 6899 0
= 6900 6862
all 6901
spec 26 6762 265
spec 6902 111 6903
spec 6898 6851 6904
subst 6856 6871 6858 6895 6905
subst 6856 6858 6764 6869 6906
+ 6850 215
+ 6853 6738
= 6909 6896
+ 0 111
= 6738 6911
refl 215
law 6913
subst 6912 214 6761 6820 6914
refl 6908
law 6916
subst 6910 215 6851 6915 6917
+ 0 6738
= 6739 6919
= 6736 6787
refl 213
law 6922
subst 6921 212 6762 6812 6923
refl 216
law 6925
subst 6920 213 6850 6924 6926
subst 6740 6908 6852 6918 6927
subst 6740 6852 6764 6907 6928
subst 6740 6764 6742 6849 6929
subst 6740 6742 217 6760 6930
intro 6931
intro 6932
gen 6933
gen 6934
gen 6935
gen 6936
gen 6937
gen 6938
gen 6939
mp 227 6734 6940
intro 6941
+ 396 8
= 0 6943
= 6943 0
spec 6 0 265
= 6943 16
refl 200
law 6948
subst 6947 199 1 833 6949
subst 6945 5 0 6946 6950
subst 6944 200 0 6951 6949
subst 187 0 200 6952 265
intro 6953
gen 6954
gen 6955
gen 6956
mp 205 6942 6957
intro 6958
spec 18 0 265
spec 17 54 6960
s 2
s 823
= 6963 147
refl 6962
law 6965
subst 6964 2 0 969 6966
addS 0 1
law 6968
subst 795 6962 147 6967 6969
subst 2370 254 147 6970 2372
subst 2027 254 196 6961 6971
gen 6972
mp 198 6959 6973
intro 6974
= 210 0
+ 8 20
= 2446 28
refl 6977
law 6979
subst 6978 20 0 265 6980
+ 0 96
= 210 6982
refl 188
law 6984
subst 6983 96 8 265 6985
subst 6976 6977 11 6981 6986
intro 6987
intro 6988
gen 6989
gen 6990
gen 6991
gen 6992
mp 195 6975 6993
intro 6994
mp 2434 2436 265
mp 166 265 6996
intro 6997
dne 6998
intro 6999
gen 7000
gen 7001
mp 185 6995 7002
intro 7003
imp 261 83
spec 169 0 265
spec 168 8 7006
imp 105 83
imp 7008 286
spec 160 8 265
spec 7009 0 7010
mp 154 7011 265
mp 158 7007 7012
mp 92 265 5257
intro 7014
mp 7005 7013 7015
intro 7016
gen 7017
gen 7018
mp 181 7004 7019
intro 7020
= 131 20
imp 7022 83
all 7023
imp 7024 83
spec 143 8 265
imp 92 292
imp 253 7027
= 229 20
imp 7029 83
all 7030
imp 7031 83
imp 92 297
imp 7032 7033
all 7034
spec 109 9 265
spec 7035 0 7036
spec 7028 8 7037
imp 187 83
imp 7039 292
imp 105 7040
spec 169 8 265
spec 7041 0 7042
mp 92 7043 265
mp 162 7044 265
mp 166 7038 7045
mp 158 7046 265
mp 7025 7026 7047
intro 7048
dne 7049
intro 7050
intro 7051
gen 7052
gen 7053
mp 174 7021 7054
intro 7055
spec 152 0 265
mp 146 7057 265
spec 2317 0 265
= 1823 0
= 0 117
refl 119
law 7062
subst 7061 119 20 265 7063
refl 20
law 7065
subst 264 20 119 7064 7066
= 1823 112
subst 278 8 147 265 2364
+ 54 6982
+ 96 147
+ 111 9
= 0 7072
= 7072 0
+ 96 196
+ 111 2040
= 7076 0
+ 54 97
+ 54 2332
= 7079 196
= 112 6911
spec 18 96 265
spec 7081 0 7082
refl 7078
law 7084
subst 7080 97 6982 7083 7085
+ 111 196
+ 54 112
= 7087 7088
+ 207 11
+ 8 237
= 7090 7091
all 7092
spec 37 96 265
spec 7093 54 7094
spec 7089 0 7095
subst 7077 7078 7070 7086 7096
= 7072 112
refl 7071
law 7099
subst 7098 147 196 6972 7100
subst 7074 7075 7070 7097 7101
subst 7073 7071 7070 7102 7100
+ 557 0
+ 1165 8
= 7105 0
+ 1165 0
= 7107 7088
+ 2040 0
+ 54 11
= 7109 7110
all 7111
spec 26 54 265
spec 7112 96 7113
spec 7108 0 7114
subst 7106 7078 7070 7086 7115
= 1823 16
spec 7081 54 7082
= 0 1784
= 1784 0
s 3066
+ 111 1
s 7122
= 7123 147
refl 7121
law 7125
subst 7124 3066 96 3068 7126
addS 96 1
law 7128
subst 7120 7121 246 7127 7129
refl 623
law 7131
subst 7119 623 246 7130 7132
subst 618 623 557 7118 7133
refl 249
law 7135
subst 7117 246 557 7134 7136
subst 7060 7104 7070 7116 7137
subst 7060 7070 7071 7103 7138
subst 7068 147 8 7069 7139
subst 7060 119 20 7067 7140
mp 250 7059 7141
intro 7142
mp 2319 265 7143
intro 7144
gen 7145
mp 150 7058 7146
intro 7147
dne 7148
mp 253 265 7149
intro 7150
= 96 97
subst 261 0 1 265 4203
= 0 3066
refl 1193
law 7155
subst 7154 1193 20 1195 7156
subst 7152 1 0 7153 7157
subst 1158 28 8 265 7158
mp 40 265 7159
intro 7160
dne 7161
mp 253 265 7162
intro 7163
mp 146 7151 7164
intro 7165
dne 7166
mp 253 265 7167
intro 7168
gen 7169
mp 91 265 7170
intro 7171
dne 7172
intro 7173
intro 7174
gen 7175
gen 7176
mp 170 7056 7177
intro 7178
= 11 130
imp 7180 83
all 7181
imp 7182 83
imp 182 7183
all 7184
imp 160 7185
all 7186
imp 86 83
= 11 1
imp 7189 83
all 7190
imp 7191 83
imp 7188 7192
all 7193
ind 160
spec 86 0 265
mp 86 265 7196
intro 7197
dne 7198
intro 7199
gen 7200
mp 7194 7195 7201
= 11 228
imp 7203 83
all 7204
imp 7205 83
spec 137 0 265
spec 136 20 7207
imp 5248 83
imp 7209 302
spec 7210 0 265
= 229 9
imp 7212 83
all 7213
imp 7214 83
imp 5248 7215
spec 137 20 265
spec 7216 0 7217
mp 105 7218 265
subst 297 147 8 7069 7219
mp 253 265 7220
intro 7221
mp 7008 7211 7222
mp 286 7208 7223
subst 7206 147 8 7069 7224
mp 1813 265 7225
intro 7226
gen 7227
mp 150 7058 7228
intro 7229
dne 7230
mp 7183 265 7231
intro 7232
= 11 246
imp 7234 83
all 7235
imp 7236 83
spec 86 9 265
subst 7237 1 0 7153 7238
mp 7183 265 7239
intro 7240
mp 146 7233 7241
intro 7242
dne 7243
intro 7244
gen 7245
intro 7246
gen 7247
mp 7187 7202 7248
mp 161 7179 7249
intro 7250
= 147 1
imp 7252 83
= 9 147
imp 7254 83
all 7255
imp 7256 83
imp 7253 7257
imp 152 7258
all 7259
imp 1737 83
= 1 147
imp 7262 83
all 7263
imp 7264 83
imp 7261 7265
ind 152
mp 1737 265 1743
intro 7268
dne 7269
intro 7270
mp 7266 7267 7271
= 147 147
spec 7255 0 265
refl 147
law 7275
mp 7273 7274 7276
intro 7277
intro 7278
intro 7279
gen 7280
mp 7260 7272 7281
mp 153 7251 7282
intro 7283
nz 0
law 7285
+ 8 147
= 7287 823
+ 0 9
= 7289 2
= 9 1
imp 7290 7291
+ 0 130
= 7293 16
imp 7294 2359
all 7295
spec 49 147 265
spec 7296 1 7297
spec 7292 8 7298
+ 20 9
= 7300 0
= 314 0
= 0 1193
refl 823
law 7304
subst 7303 823 8 825 7305
subst 7302 8 823 7306 265
+ 54 16
= 0 314
+ 1037 8
= 7310 0
+ 54 21
= 7312 196
= 28 45
spec 18 8 265
spec 7314 0 7315
refl 7110
law 7317
subst 7313 11 16 7316 7318
+ 1037 0
+ 54 28
= 7320 7321
spec 7112 8 7113
spec 7322 0 7323
subst 7311 7110 7308 7319 7324
= 314 16
spec 7314 54 7315
s 1193
= 7328 147
refl 6963
law 7330
subst 7329 823 8 825 7331
addS 8 1
law 7333
subst 800 6963 9 7332 7334
subst 6630 317 9 7335 6632
subst 2031 317 2040 7327 7336
refl 10
law 7338
subst 7326 9 2040 7337 7339
subst 7302 7109 7308 7325 7340
subst 7309 10 7308 7341 7339
+ 8 196
+ 20 2040
= 7344 0
+ 20 196
= 7346 7321
+ 96 11
+ 8 97
= 7348 7349
all 7350
spec 37 8 265
spec 7351 54 7352
spec 7347 0 7353
subst 7345 7110 7308 7319 7354
= 7300 28
refl 7287
law 7357
subst 7356 147 196 6972 7358
subst 7301 7343 7308 7355 7359
subst 7301 7308 10 7342 7360
subst 7301 10 823 7307 7361
mp 7288 7299 7362
mp 7252 7286 7363
mp 83 265 7364
intro 7365
gen 7366
mp 141 265 7367
intro 7368
dne 7369
intro 7370
gen 7371
mp 144 7284 7372
intro 7373
= 249 130
imp 7375 83
all 7376
imp 7377 83
spec 7376 0 265
+ 246 8
= 7380 147
= 0 119
refl 28
law 7383
subst 7382 28 8 265 7384
subst 278 8 28 7385 2364
= 7380 0
+ 54 45
s 28
s 119
= 0 7390
= 7390 0
+ 45 54
+ 8 96
+ 7394 54
= 7395 0
+ 0 1037
= 7343 7110
spec 37 0 265
spec 36 54 7399
spec 7398 20 7400
+ 0 234
+ 8 623
= 7403 11
= 97 6982
spec 18 20 265
spec 7405 54 7406
refl 7402
law 7408
subst 7404 234 1037 7407 7409
+ 7394 0
= 7411 7349
spec 26 0 265
spec 25 20 7413
spec 7412 54 7414
subst 7396 7402 7397 7410 7415
subst 7396 7397 7388 7401 7416
s 45
= 0 7395
+ 45 1
s 7420
+ 7394 1
s 7422
= 7423 147
add0 45
law 7425
refl 7421
law 7427
subst 7424 7420 45 7426 7428
addS 45 1
law 7430
subst 7396 7421 7418 7429 7431
refl 7393
law 7433
subst 7419 7393 7418 7432 7434
= 7390 147
spec 7405 0 7406
refl 7389
law 7438
subst 7436 28 45 7437 7439
subst 7392 7418 7393 7435 7440
subst 7392 7393 7388 7417 7441
subst 7391 7389 7388 7442 7439
+ 557 8
= 7444 0
+ 54 119
= 7446 196
refl 7321
law 7448
subst 7447 28 45 7437 7449
= 7104 7078
spec 7112 20 7113
spec 7451 0 7452
subst 7445 7321 7388 7450 7453
= 7380 16
= 0 623
= 7121 147
refl 7328
law 7458
subst 7457 1193 20 1195 7459
addS 20 1
law 7461
subst 6345 7328 130 7460 7462
refl 234
law 7464
subst 7456 234 130 7463 7465
subst 612 234 1037 7407 7466
refl 131
law 7468
subst 7455 130 1037 7467 7469
subst 7387 7320 7388 7454 7470
subst 7387 7388 7389 7443 7471
subst 7381 28 8 7386 7472
mp 132 7379 7473
intro 7474
mp 7378 265 7475
intro 7476
gen 7477
mp 91 265 7478
intro 7479
dne 7480
intro 7481
gen 7482
gen 7483
mp 138 7374 7484
intro 7485
= 4114 117
imp 7487 83
all 7488
imp 7489 83
= 4126 2466
imp 7491 83
all 7492
imp 7493 83
+ 2466 11
= 7495 117
spec 7492 11 265
+ 2662 21
= 7498 6982
= 0 3043
refl 4170
law 7501
subst 7500 4170 111 265 7502
refl 111
law 7504
subst 273 111 4170 7503 7505
= 7498 4169
= 0 2332
refl 97
law 7509
subst 7508 97 20 265 7510
subst 264 20 97 7511 7066
= 7498 0
+ 96 207
+ 8 7514
+ 0 7515
+ 4170 97
+ 3043 2332
= 0 7518
= 7518 0
+ 8 207
+ 7521 6982
+ 20 206
+ 8 111
+ 7523 7524
= 7525 0
+ 0 7514
+ 8 7527
spec 7351 0 7352
spec 35 7514 7529
+ 207 6982
+ 8 7531
+ 206 7524
+ 20 7533
= 7534 28
= 7533 0
+ 0 2466
+ 8 2662
= 7538 11
+ 0 206
= 2394 7540
spec 18 207 265
spec 7541 96 7542
refl 7537
law 7544
subst 7539 2466 7514 7543 7545
+ 2404 11
+ 8 2405
= 7547 7548
all 7549
spec 37 207 265
spec 7550 0 7551
spec 6887 96 7552
subst 7536 7537 7527 7546 7553
refl 7532
law 7555
subst 7535 7531 7527 7554 7556
+ 7523 0
+ 20 2394
= 7558 7559
+ 119 0
= 7561 7348
all 7562
spec 26 8 265
spec 7563 207 7564
spec 7560 6982 7565
subst 7526 7532 7528 7557 7566
subst 7526 7528 7516 7530 7567
+ 7521 97
+ 7523 2332
= 7570 7558
refl 7569
law 7572
subst 7571 97 6982 7083 7573
+ 0 2332
= 7518 7575
spec 7541 8 7542
refl 7517
law 7578
subst 7576 4170 7521 7577 7579
subst 7520 7569 7522 7574 7580
subst 7520 7522 7516 7568 7581
subst 7519 7517 7516 7582 7579
+ 7514 16
+ 111 206
+ 7585 6977
= 7586 0
+ 0 7521
+ 96 7588
+ 8 7523
+ 111 7590
= 7591 0
+ 96 7521
+ 0 7593
+ 111 7523
+ 8 7595
= 7596 11
+ 111 28
+ 20 112
= 7598 7599
spec 7093 8 7094
spec 7600 207 7601
refl 7594
law 7603
subst 7597 7593 7515 7602 7604
+ 111 11
+ 8 112
= 7606 7607
spec 7093 0 7094
spec 7608 7521 7609
subst 7592 7594 7516 7605 7610
+ 207 16
+ 96 7612
+ 206 6977
+ 111 7614
= 7615 112
= 7614 0
+ 0 4170
+ 8 3043
= 7619 11
refl 7618
law 7621
subst 7620 4170 7521 7577 7622
spec 6887 8 7552
subst 7617 7618 7588 7623 7624
refl 7613
law 7626
subst 7616 7612 7588 7625 7627
+ 7585 0
+ 111 2394
= 7629 7630
+ 4170 0
= 7632 7090
all 7633
spec 26 96 265
spec 7634 207 7635
spec 7631 16 7636
subst 7587 7613 7589 7628 7637
subst 7587 7589 7516 7611 7638
+ 7514 11
+ 7585 21
= 7641 7629
refl 7640
law 7643
subst 7642 11 16 7316 7644
+ 0 21
= 7498 7646
refl 7495
law 7648
subst 7647 2466 7514 7543 7649
subst 7513 7640 7584 7645 7650
subst 7513 7584 7516 7639 7651
subst 7513 7516 7517 7583 7652
subst 7507 97 20 7512 7653
subst 7499 4170 111 7506 7654
mp 7496 7497 7655
intro 7656
mp 7494 265 7657
intro 7658
gen 7659
mp 100 265 7660
intro 7661
dne 7662
mp 7490 265 7663
intro 7664
gen 7665
mp 115 265 7666
intro 7667
dne 7668
intro 7669
intro 7670
gen 7671
gen 7672
gen 7673
gen 7674
mp 129 7486 7675
intro 7676
= 112 20
imp 7678 83
all 7679
imp 7680 83
= 7606 20
spec 1843 11 265
+ 207 21
= 7684 0
= 7684 16
= 0 1846
refl 2332
law 7688
subst 7687 2332 96 265 7689
refl 96
law 7691
subst 268 96 2332 7690 7692
+ 0 7524
+ 2332 0
+ 1846 8
= 0 7696
= 7696 0
+ 7524 0
+ 20 207
+ 7700 8
= 7701 0
+ 8 6911
spec 35 111 7529
+ 20 4170
= 7705 28
spec 6788 0 6789
refl 7607
law 7708
subst 7706 112 6911 7707 7709
+ 7700 0
+ 20 237
= 7711 7712
spec 7563 111 7564
spec 7713 0 7714
subst 7702 7607 7703 7710 7715
subst 7702 7703 7694 7704 7716
= 7696 16
spec 6788 8 6789
refl 7695
law 7720
subst 7718 2332 7524 7719 7721
subst 7698 7699 7694 7717 7722
subst 7697 7695 7694 7723 7721
+ 111 16
+ 207 6977
= 7726 0
+ 8 1846
= 7728 11
refl 7575
law 7730
subst 7729 2332 7524 7719 7731
spec 6888 0 6889
spec 7092 8 7733
subst 7727 7575 7694 7732 7734
= 7684 237
refl 7606
law 7737
subst 7736 11 16 7316 7738
subst 7685 7725 7694 7735 7739
subst 7685 7694 7695 7724 7740
subst 7686 2332 96 7693 7741
subst 7685 97 20 7512 7742
mp 7682 7683 7743
intro 7744
mp 1845 265 7745
intro 7746
gen 7747
mp 100 265 7748
intro 7749
dne 7750
mp 7681 265 7751
intro 7752
gen 7753
mp 100 265 7754
intro 7755
dne 7756
intro 7757
intro 7758
gen 7759
gen 7760
gen 7761
mp 110 7677 7762
intro 7763
= 823 0
spec 90 1 265
= 1193 0
subst 7767 8 0 265 825
mp 7765 7766 7768
intro 7769
intro 7770
gen 7771
gen 7772
mp 95 7764 7773
intro 7774
spec 84 0 265
mp 6 7776 6946
intro 7777
gen 7778
mp 87 7775 7779
intro 7780
* 188 8
= 7782 0
* 0 21
* 8 188
= 7785 0
* 0 20
+ 7787 64
* 8 96
* 8 20
+ 7789 7790
= 7791 0
+ 70 64
+ 6748 7790
= 7794 6750
spec 66 0 265
spec 65 8 7796
refl 7793
law 7798
subst 7795 64 59 7797 7799
+ 0 7790
= 7791 7801
spec 65 20 7796
refl 7788
law 7804
subst 7802 7787 70 7803 7805
subst 7792 7793 77 7800 7806
* 8 97
+ 7789 59
= 7808 7809
spec 74 0 265
spec 73 20 7811
spec 7810 8 7812
subst 7786 7788 77 7807 7813
* 188 0
* 0 188
= 7815 7816
spec 66 21 265
spec 7817 0 7818
subst 7783 7784 77 7814 7819
gen 7820
gen 7821
gen 7822
mp 81 7781 7823
intro 7824
* 20 7287
* 20 147
+ 69 7827
= 7826 7828
imp 72 7829
all 7830
* 8 2
* 8 1
+ 59 7833
= 7832 7834
ind 72
* 20 823
= 7837 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 7841 7842
* 20 1
= 0 7844
mul0 8
law 7846
refl 7833
law 7848
subst 7845 7833 1 7847 7849
refl 7840
law 7851
subst 7843 1 7833 7850 7852
= 0 7841
add0 59
law 7855
subst 7854 7840 59 7856 7852
subst 7839 7840 7834 7853 7857
= 7837 70
refl 7832
law 7860
subst 7859 2 0 969 7861
subst 7838 59 7834 7858 7862
mp 7835 7836 7863
* 96 7300
= 7865 0
* 20 12
s 21
* 96 7868
= 7869 0
+ 68 20
* 96 21
+ 7872 96
= 7873 0
+ 71 20
* 96 20
+ 7876 6748
+ 7877 96
= 7878 0
+ 70 20
+ 69 7880
+ 6748 96
+ 7876 7882
+ 7876 0
= 7883 7884
* 96 9
= 0 7886
mulS 20 0
law 7888
refl 7827
law 7890
subst 7887 7827 7880 7889 7891
refl 7881
law 7893
subst 7885 7880 7827 7892 7894
+ 7877 0
+ 7876 6750
= 7896 7897
* 111 96
+ 7899 8
+ 7900 0
+ 7899 11
= 7901 7902
all 7903
spec 26 69 265
spec 7904 70 7905
spec 7898 20 7906
subst 7879 7881 7828 7895 7907
= 7873 6982
refl 7871
law 7910
subst 7909 68 71 265 7911
subst 7874 7875 7828 7908 7912
mulS 20 11
law 7914
subst 7870 7871 7828 7913 7915
* 96 0
= 7865 7917
addS 8 0
law 7919
refl 7826
law 7921
subst 7918 7287 12 7920 7922
subst 7866 7867 7828 7916 7923
intro 7924
gen 7925
mp 7831 7864 7926
gen 7927
gen 7928
mp 75 7825 7929
intro 7930
* 8 147
* 147 8
= 7932 7933
imp 65 7934
all 7935
* 0 1
= 7937 51
ind 65
= 7833 0
= 0 387
refl 51
law 7942
subst 7941 51 1 854 7943
mul0 0
law 7945
subst 7940 1 51 7944 7946
mp 7938 7939 7947
* 20 9
= 7949 0
+ 59 8
+ 69 20
= 7952 0
+ 64 8
* 9 20
= 0 7955
spec 62 0 265
spec 61 8 7957
refl 7933
law 7959
subst 7956 7933 7954 7958 7960
= 7952 45
refl 7951
law 7963
subst 7962 59 64 265 7964
subst 7953 7954 7933 7961 7965
mulS 8 0
law 7967
subst 7950 7951 7933 7966 7968
intro 7969
gen 7970
mp 7936 7948 7971
gen 7972
mp 67 7931 7973
intro 7974
* 9 147
+ 7932 147
= 7976 7977
imp 61 7978
all 7979
* 147 1
+ 7937 1
= 7981 7982
ind 61
* 9 1
= 7985 0
+ 7833 1
= 0 7987
add0 7937
law 7989
refl 7982
law 7991
subst 7988 7982 7937 7990 7992
= 0 7833
refl 7937
law 7995
subst 7994 7937 1 7946 7996
subst 1365 7937 7982 7993 7997
mul0 147
law 7999
subst 7986 1 7982 7998 8000
mp 7983 7984 8001
* 130 9
= 8003 0
+ 58 9
* 130 8
+ 8006 130
= 8007 0
+ 60 9
+ 69 8
+ 8010 130
= 8011 0
+ 60 8
s 8013
+ 8010 20
s 8015
= 8016 0
+ 7951 0
s 8018
+ 7952 8
s 8020
= 8021 0
+ 7951 147
+ 7952 9
= 8024 7289
= 0 7949
refl 7932
law 8027
subst 8026 7932 7951 7968 8028
refl 8023
law 8030
subst 8025 7951 7932 8029 8031
= 0 8024
addS 7951 0
law 8034
subst 8033 8023 8019 8035 8031
subst 8022 8023 7977 8032 8036
= 8016 147
+ 8010 0
+ 7842 8
= 8039 8040
+ 7876 8
+ 8042 0
+ 7884 8
= 8043 8044
all 8045
spec 32 59 265
spec 8046 0 8047
spec 8041 8 8048
refl 8014
law 8050
subst 8038 8013 8018 8049 8051
subst 8017 8019 7977 8037 8052
addS 60 8
law 8054
subst 8012 8014 7977 8053 8055
= 8007 7293
refl 8005
law 8058
subst 8057 58 60 265 8059
subst 8008 8009 7977 8056 8060
mulS 9 0
law 8062
subst 8004 8005 7977 8061 8063
intro 8064
gen 8065
mp 7980 8002 8066
gen 8067
mp 63 7975 8068
intro 8069
* 54 147
= 8071 147
imp 56 8072
all 8073
* 54 1
= 8075 1
ind 56
mul0 54
law 8078
mp 8076 8077 8079
* 54 9
= 8081 0
+ 376 54
= 8083 0
s 1132
+ 376 1
s 8086
= 8087 0
s 55
s 376
= 8090 147
refl 8089
law 8092
subst 8091 55 0 265 8093
= 8087 147
add0 55
law 8096
refl 8085
law 8098
subst 8095 1132 55 8097 8099
subst 8088 8089 147 8094 8100
addS 55 1
law 8102
subst 8084 8085 147 8101 8103
mulS 54 0
law 8105
subst 8082 540 147 8104 8106
intro 8107
gen 8108
mp 8074 8080 8109
mp 57 8070 8110
intro 8111
* 1 147
= 8113 1
imp 52 8114
all 8115
* 1 1
= 8117 1
ind 52
mul0 1
law 8120
mp 8118 8119 8121
* 1 9
= 8123 0
+ 387 1
= 8125 0
add0 51
law 8127
subst 8126 51 1 265 8128
mulS 1 0
law 8130
subst 8124 746 1 8129 8131
intro 8132
gen 8133
mp 8116 8122 8134
mp 53 8112 8135
intro 8136
= 97 28
= 96 20
imp 8138 8139
= 112 11
imp 8141 805
all 8142
spec 43 20 265
spec 8143 8 8144
spec 8140 0 8145
= 119 0
= 7394 0
spec 17 8 6960
subst 8148 16 11 8149 265
subst 8147 45 11 8150 7437
mp 39 8146 8151
intro 8152
gen 8153
gen 8154
gen 8155
mp 50 8137 8156
intro 8157
+ 20 147
= 8159 7287
imp 8160 40
imp 41 8161
all 8162
= 823 2
imp 8164 88
ind 41
subst 7767 2 0 969 265
subst 187 823 0 8167 7306
intro 8168
mp 8165 8166 8169
= 7389 12
inj 28 11
law 8172
+ 96 9
= 8174 0
subst 8175 7287 12 7920 265
= 0 8174
addS 20 0
law 8178
refl 8159
law 8180
subst 8177 8159 7389 8179 8181
subst 7392 8159 12 8176 8182
mp 8171 8173 8183
mp 39 265 8184
intro 8185
intro 8186
gen 8187
mp 8163 8170 8188
gen 8189
gen 8190
mp 44 8158 8191
intro 8192
+ 96 21
= 8194 0
+ 6977 0
+ 20 97
= 2447 8197
spec 7563 20 7564
spec 8198 0 8199
= 4262 16
spec 7405 8 7406
refl 22
law 8203
subst 8201 21 6977 8202 8204
subst 4634 8196 34 8200 8205
= 0 4262
+ 96 28
= 4838 8208
= 7695 7606
all 8210
spec 26 20 265
spec 8211 8 8212
spec 8209 0 8213
subst 8207 22 23 8214 8204
subst 8195 22 34 8206 8215
gen 8216
gen 8217
gen 8218
mp 38 8193 8219
intro 8220
+ 20 16
+ 119 20
= 0 8223
spec 8211 0 8212
spec 7562 8 8225
refl 29
law 8227
subst 8224 29 8222 8226 8228
= 8194 97
refl 23
law 8231
subst 8230 11 16 7316 8232
subst 8195 8222 29 8229 8233
subst 4634 23 29 8234 8214
gen 8235
gen 8236
gen 8237
mp 33 8221 8238
intro 8239
+ 20 7287
= 4972 8241
imp 24 8242
all 8243
+ 11 1
+ 8 2
= 8245 8246
ind 24
+ 21 1
= 8249 0
= 21 28
= 0 823
refl 2
law 8253
subst 8252 2 0 969 8254
refl 11
law 8256
subst 8251 0 2 8255 8257
add0 11
law 8259
subst 8250 11 8246 8258 8260
mp 8247 8248 8261
s 23
s 8194
= 8264 0
+ 20 12
+ 96 7868
= 8267 97
= 0 7300
subst 8269 7287 12 7920 7358
refl 8266
law 8271
subst 8268 12 7287 8270 8272
= 0 8267
addS 20 11
law 8275
subst 8274 8266 8263 8276 8272
subst 8265 8266 8241 8273 8277
= 4263 147
refl 4315
law 8280
subst 8279 22 23 265 8281
subst 4583 8263 8241 8278 8282
addS 21 0
law 8284
subst 4983 4315 8241 8283 8285
intro 8286
gen 8287
mp 8244 8262 8288
gen 8289
gen 8290
mp 27 8240 8291
intro 8292
+ 147 8
= 7287 8294
imp 17 8295
all 8296
= 2 5
ind 17
= 0 817
refl 5
law 8301
subst 8300 5 0 6946 8302
subst 7765 0 5 8303 969
mp 8298 8299 8304
= 7868 0
s 16
+ 9 20
= 0 8308
spec 14 0 265
spec 13 8 8310
refl 8294
law 8312
subst 8309 8294 8307 8311 8313
= 7868 147
refl 12
law 8316
subst 8315 11 16 265 8317
subst 8306 8307 8294 8314 8318
subst 7301 12 8294 8319 7920
intro 8320
gen 8321
mp 8297 8305 8322
gen 8323
mp 19 8293 8324
intro 8325
+ 9 147
s 7287
= 8327 8328
imp 13 8329
all 8330
+ 147 1
= 8332 6962
ind 13
+ 9 1
= 8335 0
subst 7254 0 2 8255 7276
add0 147
law 8338
subst 8336 147 6962 8337 8339
mp 8333 8334 8340
+ 130 9
= 8342 0
s 10
s 314
= 8345 0
s 12
s 7868
= 8348 147
refl 8347
law 8350
subst 8349 12 7287 8270 8351
= 8345 147
refl 8344
law 8354
subst 8353 10 12 265 8355
subst 8346 8347 8328 8352 8356
addS 9 0
law 8358
subst 8343 8344 8328 8357 8359
intro 8360
gen 8361
mp 8331 8341 8362
gen 8363
mp 15 8326 8364
intro 8365
+ 1 147
= 8367 147
imp 6 8368
all 8369
ind 6
mp 745 8371 831
+ 1 9
= 8373 0
s 5
s 817
= 8376 147
refl 8375
law 8378
subst 8377 5 0 265 8379
addS 1 0
law 8381
subst 8374 8375 147 8380 8382
intro 8383
gen 8384
mp 8370 8372 8385
mp 7 8366 8386
intro 8387
gen 969
mp 4 8388 8389"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → ((n2 + (Nat.succ 0)) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n2 = n0)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n3) → False)) → False) → ((n4 + (Nat.succ 0)) = n3)) → ((((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → (n4 = n3)) → False)) → False) → (n4 = n1))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((n2 + (Nat.succ 0)) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n2 = n0))) → ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (n3 = n1)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = (Nat.succ n1)))) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = n3)) → ((n4 + (Nat.succ 0)) = n3)) ∧ ((∃ n5 : Nat, ((n3 + n5) = n2)) → (n4 = n3))) → (n4 = n1))))))))) :=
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
