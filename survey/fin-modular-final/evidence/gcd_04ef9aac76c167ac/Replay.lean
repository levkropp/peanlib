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
  peanis_table% "v n5
z
= 0 1
v n2
v n4
v n3
+ 4 5
= 3 6
imp 2 7
s 1
v n0
+ 9 10
v n6
= 11 12
bot
imp 13 14
all 15
imp 16 14
s 5
+ 18 10
= 19 12
imp 20 14
all 21
imp 22 14
* 12 10
+ 24 5
+ 0 4
= 25 26
imp 27 14
all 28
imp 29 14
imp 30 14
imp 23 31
imp 32 14
imp 17 33
imp 34 14
imp 8 35
imp 36 14
+ 4 9
+ 38 10
= 39 12
imp 40 14
all 41
imp 42 14
+ 5 9
v n1
+ 44 45
= 46 0
imp 43 47
+ 12 10
= 49 38
imp 50 14
all 51
imp 52 14
= 45 1
imp 53 54
imp 55 14
imp 48 56
imp 57 14
= 49 26
imp 59 14
all 60
imp 61 14
+ 0 10
= 63 6
imp 62 64
+ 26 10
= 66 12
imp 67 14
all 68
imp 69 14
= 10 1
imp 70 71
imp 72 14
imp 65 73
imp 74 14
s 0
+ 76 10
= 77 12
imp 78 14
all 79
imp 80 14
s 4
+ 82 10
= 83 12
imp 84 14
all 85
imp 86 14
= 19 0
imp 88 14
all 89
imp 90 14
s 3
+ 92 10
= 93 0
imp 94 14
all 95
imp 96 14
imp 91 97
imp 97 91
imp 99 14
imp 98 100
imp 101 14
imp 87 102
imp 81 103
imp 75 104
imp 58 105
imp 37 106
all 107
all 108
all 109
all 110
all 111
all 112"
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
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 161 8
imp 175 95
all 176
imp 177 95
imp 105 95
imp 178 179
all 180
all 181
= 0 1
imp 183 95
s 0
= 8 185
imp 186 95
all 187
imp 188 95
imp 184 189
all 190
imp 109 95
= 11 20
imp 193 95
all 194
imp 195 95
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
imp 196 105
imp 109 204
all 205
all 206
= 28 113
imp 208 95
all 209
imp 210 95
imp 211 193
imp 118 183
imp 213 95
imp 212 214
imp 215 95
imp 216 212
all 217
all 218
all 219
+ 57 0
= 221 8
imp 222 95
all 223
imp 224 95
imp 225 189
all 226
= 10 20
imp 228 95
all 229
imp 230 95
imp 192 231
all 232
all 233
s 128
+ 235 0
v n5
s 237
= 236 238
imp 239 95
all 240
imp 241 95
* 235 8
+ 243 113
= 244 237
* 235 0
+ 246 20
= 247 237
imp 248 196
imp 245 249
imp 242 250
all 251
all 252
all 253
all 254
all 255
all 256
s 113
+ 258 0
= 259 237
imp 260 95
all 261
imp 262 95
* 128 113
+ 264 20
= 265 237
imp 266 95
imp 263 267
imp 268 95
= 10 237
imp 270 95
all 271
imp 272 95
* 128 8
+ 274 0
= 275 237
imp 276 95
imp 273 277
imp 278 95
= 113 8
= 20 0
imp 281 95
imp 280 282
imp 283 95
imp 279 284
imp 269 285
all 286
all 287
all 288
all 289
all 290
all 291
= 20 1
= 8 113
imp 293 294
= 221 113
imp 296 95
all 297
imp 298 95
= 161 113
imp 300 95
all 301
imp 302 95
* 113 0
+ 304 20
= 305 128
imp 306 95
all 307
imp 308 95
imp 309 95
imp 303 310
imp 311 95
imp 299 312
imp 313 95
imp 295 314
imp 315 95
= 0 113
imp 293 317
= 10 113
imp 319 95
all 320
imp 321 95
+ 304 8
= 323 128
imp 324 95
all 325
imp 326 95
imp 327 95
imp 322 328
imp 329 95
imp 299 330
imp 331 95
imp 318 332
imp 333 95
imp 334 105
imp 316 335
all 336
all 337
all 338
all 339
imp 178 95
imp 341 196
all 342
all 343
+ 113 20
= 345 11
imp 281 346
imp 280 347
all 348
all 349
all 350
all 351
= 185 221
all 353
* 1 20
+ 355 0
= 8 356
imp 105 357
all 358
all 359
all 360
v n6
+ 362 237
= 363 20
+ 128 113
= 365 8
* 362 0
+ 367 128
* 237 0
+ 369 113
+ 368 370
+ 76 8
= 371 372
imp 366 373
imp 364 374
all 375
all 376
all 377
all 378
all 379
all 380
all 381
* 113 20
= 383 65
imp 281 384
imp 280 385
all 386
all 387
all 388
all 389
* 237 128
= 391 20
* 237 113
= 393 8
* 128 0
+ 395 113
* 237 396
= 397 372
imp 394 398
imp 392 399
all 400
all 401
all 402
all 403
all 404
all 405
= 221 9
imp 407 95
all 408
imp 409 95
all 410
= 10 258
imp 412 95
all 413
imp 414 95
* 258 0
+ 416 8
= 417 20
imp 418 95
all 419
imp 420 95
imp 421 95
imp 415 422
imp 423 95
imp 424 95
all 425
imp 426 95
all 427
all 428
+ 75 0
= 430 113
imp 431 95
imp 322 432
imp 433 95
imp 434 95
all 435
imp 436 95
imp 437 95
all 438
imp 439 95
imp 225 440
all 441
all 442
= 8 1
imp 293 444
= 10 128
imp 446 95
all 447
imp 448 95
+ 383 0
= 450 128
imp 451 95
imp 449 452
imp 453 95
imp 454 95
all 455
imp 456 95
imp 299 457
imp 458 95
imp 445 459
imp 460 95
imp 434 461
all 462
all 463
all 464
all 465
imp 444 183
= 221 20
imp 468 95
all 469
imp 470 95
imp 471 437
imp 472 95
imp 467 473
imp 474 95
imp 475 95
all 476
imp 477 95
all 478
all 479
imp 334 434
imp 461 481
imp 299 482
all 483
all 484
all 485
all 486
imp 334 431
imp 461 488
all 489
all 490
all 491
all 492
= 0 20
imp 444 494
= 372 113
imp 496 95
all 497
imp 498 95
imp 499 95
imp 231 500
imp 501 95
imp 471 502
imp 503 95
imp 495 504
imp 505 95
= 11 113
imp 507 95
all 508
imp 509 95
imp 506 510
all 511
all 512
all 513
imp 216 510
all 515
all 516
all 517
= 221 362
imp 519 95
all 520
imp 521 95
= 259 362
imp 523 95
all 524
imp 525 95
imp 522 526
+ 128 57
+ 528 0
= 529 362
imp 530 95
all 531
imp 532 95
+ 113 57
+ 534 8
= 535 237
imp 533 536
+ 362 0
= 538 528
imp 539 95
all 540
imp 541 95
imp 542 444
+ 237 128
= 538 544
imp 545 95
all 546
imp 547 95
+ 237 0
= 549 365
imp 548 550
+ 544 0
= 552 362
imp 553 95
all 554
imp 555 95
imp 556 183
s 544
+ 558 0
+ 362 362
= 559 560
imp 561 95
all 562
imp 563 95
imp 564 281
imp 548 565
= 114 544
imp 567 95
all 568
imp 569 95
= 28 362
imp 571 95
all 572
imp 573 95
= 11 544
imp 575 95
all 576
imp 577 95
= 559 362
imp 579 95
all 580
imp 581 95
= 20 365
imp 582 583
= 161 237
imp 585 95
all 586
imp 587 95
imp 588 263
imp 263 588
hyp
imp 542 95
s 528
+ 593 0
= 594 362
imp 595 95
all 596
imp 597 95
imp 548 95
= 236 362
imp 600 95
all 601
imp 602 95
= 113 544
= 10 362
imp 605 95
all 606
imp 607 95
imp 604 608
imp 603 609
v n7
= 161 611
imp 612 95
all 613
imp 614 95
= 8 363
= 10 611
imp 617 95
all 618
imp 619 95
imp 616 620
imp 615 621
all 622
v n8
= 161 624
imp 625 95
all 626
imp 627 95
+ 611 20
= 8 629
= 10 624
imp 631 95
all 632
imp 633 95
imp 630 634
imp 628 635
all 636
all 637
= 161 128
imp 639 95
all 640
imp 641 95
= 8 345
imp 643 449
imp 642 644
all 645
all 646
all 647
= 129 8
imp 649 95
all 650
imp 651 95
imp 652 95
= 549 8
imp 654 95
all 655
imp 656 95
imp 657 95
imp 658 273
spec 233 113 591
spec 659 0 660
s 134
+ 662 0
= 663 134
imp 664 95
all 665
imp 666 95
spec 173 136 591
+ 160 365
+ 669 0
= 670 134
imp 671 95
all 672
imp 673 95
= 663 669
imp 675 95
all 676
imp 677 95
+ 237 113
s 679
+ 680 0
+ 258 544
= 681 682
imp 683 95
all 684
imp 685 95
+ 682 0
= 687 8
imp 688 95
all 689
imp 690 95
= 681 8
imp 692 95
all 693
imp 694 95
imp 691 695
imp 686 696
+ 362 128
s 698
+ 699 0
= 700 20
imp 701 95
all 702
imp 703 95
= 700 8
imp 705 95
all 706
imp 707 95
imp 109 708
imp 704 709
all 710
+ 9 345
s 136
spec 126 713 591
spec 711 712 714
spec 697 136 715
+ 713 20
= 717 712
spec 676 20 591
+ 662 113
= 720 0
* 57 8
* 57 20
* 57 113
+ 724 57
+ 723 725
+ 722 726
+ 54 727
= 0 669
= 669 0
* 1 113
+ 731 57
+ 355 732
+ 722 733
+ 54 734
* 1 8
+ 724 1
+ 723 737
+ 736 738
+ 54 739
+ 735 740
+ 734 739
= 742 727
+ 1 1
= 744 1
* 1 128
+ 746 57
+ 731 747
+ 723 748
* 57 128
+ 750 1
+ 724 751
+ 355 752
+ 749 753
+ 750 57
+ 724 755
+ 723 756
= 754 757
+ 54 749
+ 54 753
+ 759 760
+ 54 757
= 761 762
imp 758 763
imp 745 764
* 1 237
+ 766 57
+ 746 767
+ 724 768
* 57 237
+ 770 1
+ 750 771
+ 731 772
+ 769 773
= 774 8
+ 54 769
+ 54 773
+ 776 777
+ 54 8
= 778 779
imp 775 780
imp 745 781
all 782
= 744 20
* 1 362
+ 785 57
+ 766 786
+ 750 787
* 57 362
+ 789 1
+ 770 790
+ 746 791
+ 788 792
= 793 8
+ 54 788
+ 54 792
+ 795 796
= 797 372
imp 794 798
imp 784 799
all 800
all 801
* 1 611
+ 803 57
+ 785 804
+ 770 805
+ 806 113
= 807 8
+ 54 806
+ 54 113
+ 809 810
= 811 372
imp 808 812
imp 784 813
all 814
all 815
all 816
+ 54 128
+ 818 810
= 819 372
imp 366 820
imp 784 821
all 822
all 823
all 824
all 825
+ 1 237
= 827 20
+ 818 370
= 829 372
imp 366 830
imp 828 831
all 832
all 833
all 834
all 835
all 836
spec 381 1 591
spec 837 1 838
spec 826 734 839
spec 817 739 840
spec 802 1 841
spec 783 727 842
spec 765 0 843
spec 3 1 591
mp 745 844 845
+ 733 738
= 847 726
+ 57 1
= 849 57
+ 748 752
= 851 756
+ 61 748
+ 54 752
+ 853 854
+ 61 756
= 855 856
imp 852 857
imp 850 858
+ 768 772
= 860 8
+ 61 768
+ 54 772
+ 862 863
+ 61 8
= 864 865
imp 861 866
imp 850 867
all 868
= 849 20
+ 787 791
= 871 8
+ 61 787
+ 54 791
+ 873 874
= 875 372
imp 872 876
imp 870 877
all 878
all 879
+ 805 113
= 881 8
+ 61 805
+ 883 810
= 884 372
imp 882 885
imp 870 886
all 887
all 888
all 889
+ 61 128
+ 891 810
= 892 372
imp 366 893
imp 870 894
all 895
all 896
all 897
all 898
+ 57 237
= 900 20
+ 891 370
= 902 372
imp 366 903
imp 901 904
all 905
all 906
all 907
all 908
all 909
spec 381 57 591
spec 910 1 911
spec 899 733 912
spec 890 738 913
spec 880 57 914
spec 869 726 915
spec 859 8 916
spec 3 57 591
mp 850 917 918
+ 732 737
= 920 725
+ 1 57
= 922 57
+ 747 751
= 924 755
+ 54 747
+ 61 751
+ 926 927
+ 61 755
= 928 929
imp 925 930
imp 923 931
+ 767 771
= 933 8
+ 54 767
+ 61 771
+ 935 936
= 937 865
imp 934 938
imp 923 939
all 940
= 922 20
+ 786 790
= 943 8
+ 54 786
+ 61 790
+ 945 946
= 947 372
imp 944 948
imp 942 949
all 950
all 951
+ 804 113
= 953 8
+ 54 804
+ 61 113
+ 955 956
= 957 372
imp 954 958
imp 942 959
all 960
all 961
all 962
+ 818 956
= 964 372
imp 366 965
imp 942 966
all 967
all 968
all 969
all 970
spec 837 57 838
spec 971 732 972
spec 963 737 973
spec 952 57 974
spec 941 725 975
spec 932 20 976
spec 6 57 591
mp 923 977 978
+ 54 57
+ 61 1
+ 980 981
+ 61 57
= 982 983
imp 850 984
imp 923 985
= 849 8
= 982 865
imp 987 988
imp 923 989
all 990
= 982 372
imp 987 992
imp 942 993
all 994
all 995
+ 57 113
= 997 8
+ 980 956
= 999 372
imp 998 1000
imp 942 1001
all 1002
all 1003
all 1004
spec 971 57 972
spec 1005 1 1006
spec 996 57 1007
spec 991 57 1008
spec 986 113 1009
mp 923 1010 978
mp 850 1011 918
mp 921 979 1012
mp 848 919 1013
mp 743 846 1014
= 345 740
= 9 735
+ 736 749
= 160 1018
= 365 0
+ 1018 0
= 669 1021
imp 1020 1022
imp 1019 1023
= 258 8
= 544 0
= 682 11
imp 1026 1027
imp 1025 1028
all 1029
= 235 8
+ 235 20
= 1032 11
imp 281 1033
imp 1031 1034
all 1035
all 1036
spec 351 9 591
spec 1037 345 1038
spec 1030 735 1039
spec 1024 740 1040
= 160 0
+ 57 8
+ 57 20
= 1044 0
+ 736 733
+ 54 1046
+ 731 1
+ 355 1048
+ 722 1049
+ 54 1050
+ 1047 1051
+ 1046 1050
= 1053 734
+ 355 748
+ 746 1
+ 731 1056
+ 723 1057
+ 1055 1058
= 1059 749
+ 54 1055
+ 54 1058
+ 1061 1062
= 1063 759
imp 1060 1064
imp 745 1065
+ 731 768
+ 766 1
+ 746 1068
+ 724 1069
+ 1067 1070
= 1071 8
+ 54 1067
+ 54 1070
+ 1073 1074
= 1075 779
imp 1072 1076
imp 745 1077
all 1078
+ 746 787
+ 785 1
+ 766 1081
+ 750 1082
+ 1080 1083
= 1084 8
+ 54 1080
+ 54 1083
+ 1086 1087
= 1088 372
imp 1085 1089
imp 784 1090
all 1091
all 1092
+ 766 805
+ 1094 113
= 1095 8
+ 54 1094
+ 1097 810
= 1098 372
imp 1096 1099
imp 784 1100
all 1101
all 1102
all 1103
spec 826 1046 839
spec 1104 1050 1105
spec 1093 1 1106
spec 1079 734 1107
spec 1066 0 1108
mp 745 1109 845
+ 733 1049
= 1111 733
+ 748 1057
= 1113 748
+ 54 748
+ 61 1057
+ 1115 1116
= 1117 853
imp 1114 1118
imp 923 1119
+ 768 1069
= 1121 8
+ 54 768
+ 61 1069
+ 1123 1124
= 1125 865
imp 1122 1126
imp 923 1127
all 1128
+ 787 1082
= 1130 8
+ 54 787
+ 61 1082
+ 1132 1133
= 1134 372
imp 1131 1135
imp 942 1136
all 1137
all 1138
+ 54 805
+ 1140 956
= 1141 372
imp 882 1142
imp 942 1143
all 1144
all 1145
all 1146
spec 971 733 972
spec 1147 1049 1148
spec 1139 57 1149
spec 1129 733 1150
spec 1120 8 1151
mp 923 1152 978
+ 732 1048
= 1154 732
+ 747 1056
= 1156 747
+ 54 1056
+ 926 1158
= 1159 926
imp 1157 1160
imp 745 1161
+ 767 1068
= 1163 8
+ 54 1068
+ 935 1165
= 1166 779
imp 1164 1167
imp 745 1168
all 1169
+ 786 1081
= 1171 8
+ 54 1081
+ 945 1173
= 1174 372
imp 1172 1175
imp 784 1176
all 1177
all 1178
+ 955 810
= 1180 372
imp 954 1181
imp 784 1182
all 1183
all 1184
all 1185
spec 826 732 839
spec 1186 1048 1187
spec 1179 1 1188
spec 1170 732 1189
spec 1162 20 1190
mp 745 1191 845
+ 54 1
+ 980 1193
= 1194 980
imp 850 1195
imp 745 1196
= 1194 779
imp 987 1198
imp 745 1199
all 1200
= 1194 372
imp 987 1202
imp 784 1203
all 1204
all 1205
+ 980 810
= 1207 372
imp 998 1208
imp 784 1209
all 1210
all 1211
all 1212
spec 826 57 839
spec 1213 1 1214
spec 1206 1 1215
spec 1201 57 1216
spec 1197 113 1217
mp 745 1218 845
mp 850 1219 918
mp 1155 1192 1220
mp 1112 1153 1221
mp 1054 1110 1222
= 8 1051
= 57 1047
+ 736 1055
= 57 1226
+ 1226 0
= 1044 1228
imp 281 1229
imp 1227 1230
= 57 8
= 113 0
= 997 11
imp 1233 1234
imp 1232 1235
all 1236
= 1044 11
imp 281 1238
imp 1232 1239
all 1240
all 1241
spec 351 57 591
spec 1242 8 1243
spec 1237 1047 1244
spec 1231 1051 1245
= 57 1046
= 57 0
+ 736 0
= 57 1249
imp 1248 1250
spec 360 0 591
spec 359 57 1252
spec 1251 1046 1253
= 57 733
= 57 356
imp 1248 1256
+ 731 0
= 8 1258
imp 105 1259
all 1260
spec 360 8 591
spec 1261 57 1262
spec 1257 733 1263
= 57 732
= 57 1258
imp 1248 1266
+ 746 0
= 8 1268
imp 105 1269
all 1270
spec 360 20 591
spec 1271 57 1272
spec 1267 732 1273
= 57 57
= 57 1268
imp 1248 1276
+ 766 0
= 8 1278
imp 105 1279
all 1280
spec 360 113 591
spec 1281 57 1282
spec 1277 57 1283
refl 57
law 1285
mp 1275 1284 1286
mp 1265 1274 1287
mp 1255 1264 1288
mp 1247 1254 1289
mp 1225 1246 1290
+ 736 1058
= 0 1292
= 1292 0
+ 1 8
spec 6 8 591
+ 1 1050
+ 1 1058
= 1298 5
= 1058 0
+ 8 1
add0 8
law 1302
+ 8 1049
+ 20 1057
= 1305 28
= 1057 0
add0 1
law 1308
+ 1 1048
+ 1 1056
= 1311 5
= 1056 0
= 1056 2
spec 55 113 591
refl 1048
law 1316
subst 1314 731 1 1315 1317
subst 1313 744 1 1309 1318
refl 1310
law 1320
subst 1312 1048 1 1319 1321
+ 0 1056
= 1057 1323
spec 55 20 591
refl 1049
law 1326
subst 1324 355 1 1325 1327
subst 1307 1310 744 1322 1328
subst 1307 744 1 1309 1329
refl 1304
law 1331
subst 1306 1049 1 1330 1332
+ 0 1057
= 1058 1334
spec 62 8 591
refl 1050
law 1337
subst 1335 722 8 1336 1338
subst 1300 1304 1301 1333 1339
subst 1300 1301 8 1303 1340
refl 1297
law 1342
subst 1299 1050 8 1341 1343
+ 0 1058
= 1292 1345
spec 55 0 591
refl 1051
law 1348
subst 1346 54 1 1347 1349
subst 1294 1297 1295 1344 1350
subst 1294 1295 8 1296 1351
subst 1293 1051 8 1352 1349
mp 1224 1291 1353
subst 1045 1052 735 1223 1354
spec 353 8 591
subst 1042 1043 735 1355 1356
mp 1017 1041 1357
+ 355 737
+ 736 1359
+ 54 1360
+ 723 1048
+ 736 1362
+ 54 1363
+ 1361 1364
+ 1360 1363
= 1366 739
+ 731 751
+ 355 1368
+ 724 1056
+ 355 1370
+ 1369 1371
= 1372 753
+ 54 1369
+ 54 1371
+ 1374 1375
= 1376 760
imp 1373 1377
imp 745 1378
+ 746 771
+ 731 1380
+ 750 1068
+ 731 1382
+ 1381 1383
= 1384 8
+ 54 1381
+ 54 1383
+ 1386 1387
= 1388 779
imp 1385 1389
imp 745 1390
all 1391
+ 766 790
+ 746 1393
+ 770 1081
+ 746 1395
+ 1394 1396
= 1397 8
+ 54 1394
+ 54 1396
+ 1399 1400
= 1401 372
imp 1398 1402
imp 784 1403
all 1404
all 1405
* 57 611
+ 1407 1
+ 785 1408
+ 766 1409
+ 1410 113
= 1411 8
+ 54 1410
+ 1413 810
= 1414 372
imp 1412 1415
imp 784 1416
all 1417
all 1418
all 1419
spec 826 1360 839
spec 1420 1363 1421
spec 1406 1 1422
spec 1392 739 1423
spec 1379 0 1424
mp 745 1425 845
+ 1359 1362
= 1427 738
+ 1368 1370
= 1429 752
+ 54 1368
+ 54 1370
+ 1431 1432
= 1433 854
imp 1430 1434
imp 745 1435
+ 1380 1382
= 1437 8
+ 54 1380
+ 54 1382
+ 1439 1440
= 1441 779
imp 1438 1442
imp 745 1443
all 1444
+ 1393 1395
= 1446 8
+ 54 1393
+ 54 1395
+ 1448 1449
= 1450 372
imp 1447 1451
imp 784 1452
all 1453
all 1454
+ 1409 113
= 1456 8
+ 54 1409
+ 1458 810
= 1459 372
imp 1457 1460
imp 784 1461
all 1462
all 1463
all 1464
spec 826 1359 839
spec 1465 1362 1466
spec 1455 1 1467
spec 1445 738 1468
spec 1436 8 1469
mp 745 1470 845
+ 737 1048
= 1472 737
+ 751 1056
= 1474 751
+ 54 751
+ 61 1056
+ 1476 1477
= 1478 927
imp 1475 1479
imp 923 1480
+ 771 1068
= 1482 8
+ 54 771
+ 61 1068
+ 1484 1485
= 1486 865
imp 1483 1487
imp 923 1488
all 1489
+ 790 1081
= 1491 8
+ 54 790
+ 61 1081
+ 1493 1494
= 1495 372
imp 1492 1496
imp 942 1497
all 1498
all 1499
+ 1408 113
= 1501 8
+ 54 1408
+ 1503 956
= 1504 372
imp 1502 1505
imp 942 1506
all 1507
all 1508
all 1509
spec 971 737 972
spec 1510 1048 1511
spec 1500 57 1512
spec 1490 737 1513
spec 1481 20 1514
mp 923 1515 978
+ 981 1193
= 1517 981
imp 745 1518
imp 850 1519
= 744 8
= 1517 865
imp 1521 1522
imp 850 1523
all 1524
= 1517 372
imp 1521 1526
imp 870 1527
all 1528
all 1529
+ 1 113
= 1531 8
+ 981 810
= 1533 372
imp 1532 1534
imp 870 1535
all 1536
all 1537
all 1538
spec 899 1 912
spec 1539 1 1540
spec 1530 57 1541
spec 1525 1 1542
spec 1520 113 1543
mp 850 1544 918
mp 745 1545 845
mp 1473 1516 1546
mp 1428 1471 1547
mp 1367 1426 1548
= 20 1364
= 113 1361
+ 736 1369
= 128 1552
+ 1552 0
= 365 1554
imp 1233 1555
imp 1553 1556
= 237 8
= 128 0
= 544 11
imp 1559 1560
imp 1558 1561
all 1562
= 362 8
+ 362 20
= 1565 11
imp 281 1566
imp 1564 1567
all 1568
all 1569
spec 351 113 591
spec 1570 20 1571
spec 1563 1361 1572
spec 1557 1364 1573
= 0 1552
= 1552 0
spec 6 113 591
+ 1 1360
+ 1 1369
= 1579 5
= 1369 0
+ 1 1359
+ 1 1368
= 1583 5
= 1368 0
+ 1 737
+ 1 751
= 1587 5
= 751 0
+ 113 1
add0 113
law 1591
= 751 2
spec 62 113 591
refl 737
law 1595
subst 1593 724 113 1594 1596
subst 1589 1590 113 1592 1597
refl 1586
law 1599
subst 1588 737 113 1598 1600
+ 0 751
= 1368 1602
refl 1359
law 1604
subst 1603 355 1 1325 1605
subst 1585 1586 1531 1601 1606
subst 1585 1531 113 1577 1607
refl 1582
law 1609
subst 1584 1359 113 1608 1610
+ 0 1368
= 1369 1612
spec 55 8 591
refl 1360
law 1615
subst 1613 736 1 1614 1616
subst 1581 1582 1531 1611 1617
subst 1581 1531 113 1577 1618
refl 1578
law 1620
subst 1580 1360 113 1619 1621
+ 0 1369
= 1552 1623
refl 1361
law 1625
subst 1624 54 1 1347 1626
subst 1576 1578 1531 1622 1627
subst 1576 1531 113 1577 1628
subst 1575 1361 113 1629 1626
mp 1551 1574 1630
+ 736 1371
= 0 1632
= 1632 0
+ 1 20
spec 6 20 591
+ 1 1363
+ 1 1371
= 1638 5
= 1371 0
+ 1 1362
+ 1 1370
= 1642 5
= 1370 0
+ 20 1
add0 20
law 1646
+ 20 1048
+ 113 1056
= 1649 114
refl 1648
law 1651
subst 1650 1048 1 1319 1652
= 1370 1323
spec 62 20 591
refl 1362
law 1656
subst 1654 723 20 1655 1657
subst 1644 1648 1645 1653 1658
subst 1644 1645 20 1647 1659
refl 1641
law 1661
subst 1643 1362 20 1660 1662
+ 0 1370
= 1371 1664
refl 1363
law 1666
subst 1665 736 1 1614 1667
subst 1640 1641 1635 1663 1668
subst 1640 1635 20 1636 1669
refl 1637
law 1671
subst 1639 1363 20 1670 1672
+ 0 1371
= 1632 1674
refl 1364
law 1676
subst 1675 54 1 1347 1677
subst 1634 1637 1635 1673 1678
subst 1634 1635 20 1636 1679
subst 1633 1364 20 1680 1677
mp 1550 1631 1681
subst 1020 1365 740 1549 1682
mp 1016 1358 1683
subst 730 741 728 1015 1684
refl 712
law 1686
subst 729 712 728 1685 1687
+ 355 725
+ 722 1689
+ 54 1690
+ 1691 1364
+ 1690 1363
= 1693 727
+ 731 755
+ 723 1695
+ 1696 1371
= 1697 757
+ 54 1696
+ 1699 1375
= 1700 762
imp 1698 1701
imp 745 1702
+ 770 57
+ 746 1704
+ 724 1705
+ 1706 1383
= 1707 8
+ 54 1706
+ 1709 1387
= 1710 779
imp 1708 1711
imp 745 1712
all 1713
+ 789 57
+ 766 1715
+ 750 1716
+ 1717 1396
= 1718 8
+ 54 1717
+ 1720 1400
= 1721 372
imp 1719 1722
imp 784 1723
all 1724
all 1725
+ 1407 57
+ 785 1727
+ 770 1728
+ 1729 113
= 1730 8
+ 54 1729
+ 1732 810
= 1733 372
imp 1731 1734
imp 784 1735
all 1736
all 1737
all 1738
spec 826 1690 839
spec 1739 1363 1740
spec 1726 1 1741
spec 1714 727 1742
spec 1703 0 1743
mp 745 1744 845
+ 1689 1362
= 1746 726
+ 1695 1370
= 1748 756
+ 61 1695
+ 1750 1432
= 1751 856
imp 1749 1752
imp 850 1753
+ 1705 1382
= 1755 8
+ 61 1705
+ 1757 1440
= 1758 865
imp 1756 1759
imp 850 1760
all 1761
+ 1716 1395
= 1763 8
+ 61 1716
+ 1765 1449
= 1766 372
imp 1764 1767
imp 870 1768
all 1769
all 1770
+ 1728 113
= 1772 8
+ 61 1728
+ 1774 810
= 1775 372
imp 1773 1776
imp 870 1777
all 1778
all 1779
all 1780
spec 899 1689 912
spec 1781 1362 1782
spec 1771 57 1783
spec 1762 726 1784
spec 1754 8 1785
mp 850 1786 918
+ 725 1048
= 1788 725
+ 755 1056
= 1790 755
+ 54 755
+ 1792 1477
= 1793 929
imp 1791 1794
imp 923 1795
+ 1704 1068
= 1797 8
+ 54 1704
+ 1799 1485
= 1800 865
imp 1798 1801
imp 923 1802
all 1803
+ 1715 1081
= 1805 8
+ 54 1715
+ 1807 1494
= 1808 372
imp 1806 1809
imp 942 1810
all 1811
all 1812
+ 1727 113
= 1814 8
+ 54 1727
+ 1816 956
= 1817 372
imp 1815 1818
imp 942 1819
all 1820
all 1821
all 1822
spec 971 725 972
spec 1823 1048 1824
spec 1813 57 1825
spec 1804 725 1826
spec 1796 20 1827
mp 923 1828 978
+ 983 1193
= 1830 983
imp 850 1831
imp 850 1832
= 1830 865
imp 987 1834
imp 850 1835
all 1836
= 1830 372
imp 987 1838
imp 870 1839
all 1840
all 1841
+ 983 810
= 1843 372
imp 998 1844
imp 870 1845
all 1846
all 1847
all 1848
spec 899 57 912
spec 1849 1 1850
spec 1842 57 1851
spec 1837 57 1852
spec 1833 113 1853
mp 850 1854 918
mp 850 1855 918
mp 1789 1829 1856
mp 1747 1787 1857
mp 1694 1745 1858
= 713 1691
+ 736 1696
= 662 1861
+ 1861 0
= 720 1863
imp 1233 1864
imp 1862 1865
= 680 8
+ 680 128
= 1868 11
imp 1559 1869
imp 1867 1870
all 1871
= 699 8
+ 699 20
= 1874 11
imp 281 1875
imp 1873 1876
all 1877
all 1878
spec 351 713 591
spec 1879 20 1880
spec 1872 1691 1881
spec 1866 1364 1882
= 662 0
+ 57 136
+ 57 134
= 1886 0
+ 722 1359
+ 54 1888
+ 1047 1889
+ 1046 1888
= 1891 1690
+ 723 1368
+ 1055 1893
= 1894 1696
+ 54 1893
+ 1061 1896
= 1897 1699
imp 1895 1898
imp 745 1899
+ 724 1380
+ 1067 1901
= 1902 8
+ 54 1901
+ 1073 1904
= 1905 779
imp 1903 1906
imp 745 1907
all 1908
+ 750 1393
+ 1080 1910
= 1911 8
+ 54 1910
+ 1086 1913
= 1914 372
imp 1912 1915
imp 784 1916
all 1917
all 1918
spec 1104 1888 1105
spec 1919 1 1920
spec 1909 1690 1921
spec 1900 0 1922
mp 745 1923 845
+ 733 1359
= 1925 1689
+ 748 1368
= 1927 1695
+ 61 1368
+ 1115 1929
= 1930 1750
imp 1928 1931
imp 923 1932
+ 768 1380
= 1934 8
+ 61 1380
+ 1123 1936
= 1937 865
imp 1935 1938
imp 923 1939
all 1940
+ 787 1393
= 1942 8
+ 61 1393
+ 1132 1944
= 1945 372
imp 1943 1946
imp 942 1947
all 1948
all 1949
spec 1147 1359 1148
spec 1950 57 1951
spec 1941 1689 1952
spec 1933 8 1953
mp 923 1954 978
+ 926 1476
= 1956 1792
imp 925 1957
imp 745 1958
+ 935 1484
= 1960 779
imp 934 1961
imp 745 1962
all 1963
+ 945 1493
= 1965 372
imp 944 1966
imp 784 1967
all 1968
all 1969
spec 1186 737 1187
spec 1970 1 1971
spec 1964 725 1972
spec 1959 20 1973
mp 745 1974 845
mp 921 1975 1012
mp 1926 1955 1976
mp 1892 1924 1977
= 136 1889
= 134 0
= 1886 1228
imp 1980 1981
imp 1227 1982
= 679 0
+ 57 679
= 1985 11
imp 1984 1986
imp 1232 1987
all 1988
spec 1242 136 1243
spec 1989 1047 1990
spec 1983 1889 1991
mp 1225 1992 1290
+ 1361 1051
+ 1360 1050
= 1995 1888
+ 1369 1058
= 1997 1893
+ 1374 1062
= 1999 1896
imp 1998 2000
imp 745 2001
+ 1381 1070
= 2003 8
+ 1386 1074
= 2005 779
imp 2004 2006
imp 745 2007
all 2008
+ 1394 1083
= 2010 8
+ 1399 1087
= 2012 372
imp 2011 2013
imp 784 2014
all 2015
all 2016
spec 1420 1050 1421
spec 2017 1 2018
spec 2009 1888 2019
spec 2002 0 2020
mp 745 2021 845
+ 1359 1049
= 2023 1359
+ 1368 1057
= 2025 1368
+ 1431 1116
= 2027 1929
imp 2026 2028
imp 923 2029
+ 1380 1069
= 2031 8
+ 1439 1124
= 2033 865
imp 2032 2034
imp 923 2035
all 2036
+ 1393 1082
= 2038 8
+ 1448 1133
= 2040 372
imp 2039 2041
imp 942 2042
all 2043
all 2044
+ 1458 956
= 2046 372
imp 1457 2047
imp 942 2048
all 2049
all 2050
all 2051
spec 971 1359 972
spec 2052 1049 2053
spec 2045 57 2054
spec 2037 1359 2055
spec 2030 8 2056
mp 923 2057 978
+ 1476 1158
= 2059 1476
imp 1475 2060
imp 745 2061
+ 1484 1165
= 2063 779
imp 1483 2064
imp 745 2065
all 2066
+ 1493 1173
= 2068 372
imp 1492 2069
imp 784 2070
all 2071
all 2072
+ 1503 810
= 2074 372
imp 1502 2075
imp 784 2076
all 2077
all 2078
all 2079
spec 826 737 839
spec 2080 1048 2081
spec 2073 1 2082
spec 2067 737 2083
spec 2062 20 2084
mp 745 2085 845
mp 1473 2086 1546
mp 2024 2058 2087
mp 1996 2022 2088
= 134 1554
imp 281 2090
imp 1553 2091
= 679 11
imp 1233 2093
imp 1558 2094
all 2095
spec 1570 8 1571
spec 2096 1361 2097
spec 2092 1051 2098
mp 1551 2099 1630
mp 1224 2100 1353
subst 1980 1994 1889 2089 2101
mp 1979 1993 2102
subst 1887 1890 1691 1978 2103
spec 353 136 591
subst 1884 1885 1691 2104 2105
mp 1860 1883 2106
mp 1550 2107 1681
subst 721 1692 728 1859 2108
subst 721 728 712 1688 2109
mp 718 719 2110
intro 2111
mp 678 716 2112
+ 365 0
= 2114 20
imp 2115 95
all 2116
imp 2117 95
= 552 8
imp 2119 95
all 2120
imp 2121 95
+ 237 8
= 687 2123
imp 2124 95
all 2125
imp 2126 95
imp 2122 2127
imp 263 2128
+ 1032 0
+ 362 8
= 2130 2131
imp 2132 95
all 2133
imp 2134 95
imp 109 2135
imp 603 2136
all 2137
+ 238 0
= 2139 113
imp 2140 95
all 2141
imp 2142 95
+ 238 20
+ 2144 0
= 2145 136
imp 2146 95
all 2147
imp 2148 95
imp 109 2149
imp 2143 2150
all 2151
all 2152
spec 145 9 591
spec 2153 113 2154
spec 2138 345 2155
spec 2129 8 2156
mp 642 2157 591
= 345 8
imp 1020 2122
spec 111 345 591
spec 2160 8 2161
refl 8
law 2163
subst 494 8 345 591 2164
mp 2159 2162 2165
mp 2118 2158 2166
mp 674 2113 2167
mp 667 668 2168
intro 2169
mp 653 661 2170
intro 2171
intro 2172
gen 2173
gen 2174
gen 2175
gen 2176
spec 648 128 2177
spec 638 113 2178
spec 623 20 2179
spec 610 8 2180
mp 263 2181 591
mp 583 2182 591
intro 2183
mp 582 591 591
mp 583 2184 2185
intro 2186
s 2131
+ 2188 0
= 2189 611
imp 2190 95
all 2191
imp 2192 95
+ 2131 0
= 2194 611
imp 2195 95
all 2196
imp 2197 95
imp 2193 2198
s 21
+ 2200 0
= 2201 624
imp 2202 95
all 2203
imp 2204 95
= 22 624
imp 2206 95
all 2207
imp 2208 95
imp 2205 2209
all 2210
= 2201 113
imp 2212 95
all 2213
imp 2214 95
= 22 113
imp 2216 95
all 2217
imp 2218 95
imp 2215 2219
all 2220
all 2221
= 259 21
imp 2223 95
all 2224
imp 2225 95
imp 2226 95
= 236 8
imp 2228 95
all 2229
imp 2230 95
imp 2231 95
= 11 128
imp 2233 95
all 2234
imp 2235 95
imp 2232 2236
spec 343 20 591
spec 2237 11 2238
+ 113 21
s 2240
+ 2241 0
= 2242 2240
imp 2243 95
all 2244
imp 2245 95
spec 173 23 591
+ 2200 258
+ 2248 0
= 2249 2240
imp 2250 95
all 2251
imp 2252 95
= 2242 2248
imp 2254 95
all 2255
imp 2256 95
+ 128 345
s 2258
+ 2259 0
s 345
+ 2261 235
= 2260 2262
imp 2263 95
all 2264
imp 2265 95
+ 2262 0
= 2267 8
imp 2268 95
all 2269
imp 2270 95
= 2260 8
imp 2272 95
all 2273
imp 2274 95
imp 2271 2275
imp 2266 2276
+ 237 365
s 2278
+ 2279 0
= 2280 20
imp 2281 95
all 2282
imp 2283 95
= 2280 8
imp 2285 95
all 2286
imp 2287 95
imp 109 2288
imp 2284 2289
all 2290
+ 12 160
s 23
spec 126 2293 591
spec 2291 2292 2294
spec 2277 23 2295
+ 2293 57
= 2297 2292
spec 2255 57 591
+ 2241 57
= 2300 0
s 57
+ 723 2302
+ 722 2303
+ 61 2304
= 0 2248
= 2248 0
+ 355 57
+ 722 2308
+ 61 2309
+ 723 57
+ 736 2311
+ 54 2312
+ 2310 2313
+ 2309 2312
= 2315 2304
+ 723 732
+ 2317 1689
+ 724 2302
+ 723 2319
= 2318 2320
+ 61 2317
+ 54 1689
+ 2322 2323
+ 61 2320
= 2324 2325
imp 2321 2326
imp 850 2327
+ 724 747
+ 2329 1695
= 2330 8
+ 61 2329
+ 54 1695
+ 2332 2333
= 2334 865
imp 2331 2335
imp 850 2336
all 2337
+ 750 767
+ 2339 1705
= 2340 8
+ 61 2339
+ 54 1705
+ 2342 2343
= 2344 372
imp 2341 2345
imp 870 2346
all 2347
all 2348
+ 770 786
+ 2350 113
= 2351 8
+ 61 2350
+ 2353 810
= 2354 372
imp 2352 2355
imp 870 2356
all 2357
all 2358
all 2359
spec 899 2309 912
spec 2360 2312 2361
spec 2349 57 2362
spec 2338 2304 2363
spec 2328 0 2364
mp 850 2365 918
+ 2308 2311
= 2367 2303
+ 732 725
= 2369 2319
+ 61 732
+ 54 725
+ 2371 2372
+ 61 2319
= 2373 2374
imp 2370 2375
imp 850 2376
+ 747 755
= 2378 8
+ 61 747
+ 2380 1792
= 2381 865
imp 2379 2382
imp 850 2383
all 2384
+ 767 1704
= 2386 8
+ 61 767
+ 2388 1799
= 2389 372
imp 2387 2390
imp 870 2391
all 2392
all 2393
+ 786 113
= 2395 8
+ 61 786
+ 2397 810
= 2398 372
imp 2396 2399
imp 870 2400
all 2401
all 2402
all 2403
spec 899 2308 912
spec 2404 2311 2405
spec 2394 57 2406
spec 2385 2303 2407
spec 2377 8 2408
mp 850 2409 918
+ 57 57
= 2411 2302
+ 980 983
+ 61 2302
= 2413 2414
imp 2412 2415
imp 923 2416
= 2411 8
= 2413 865
imp 2418 2419
imp 923 2420
all 2421
= 2413 372
imp 2418 2423
imp 942 2424
all 2425
all 2426
spec 1005 57 1006
spec 2427 57 2428
spec 2422 2302 2429
spec 2417 20 2430
mp 923 2431 978
= 2411 0
s 849
= 2434 185
refl 2434
law 2436
subst 2435 849 57 918 2437
addS 57 1
law 2439
subst 2433 2434 2302 2438 2440
mp 2412 2432 2441
mp 2368 2410 2442
mp 2316 2366 2443
= 160 2313
= 12 2310
+ 722 2317
= 2200 2447
= 258 0
+ 2447 0
= 2248 2450
imp 2449 2451
imp 2448 2452
= 2261 8
= 235 0
= 2262 11
imp 2455 2456
imp 2454 2457
all 2458
s 365
= 2460 8
+ 2460 20
= 2462 11
imp 281 2463
imp 2461 2464
all 2465
all 2466
spec 351 12 591
spec 2467 160 2468
spec 2459 2310 2469
spec 2453 2313 2470
= 2200 0
+ 57 11
+ 57 21
= 2474 0
+ 736 2308
+ 54 2476
+ 355 1
+ 722 2478
+ 61 2479
+ 2477 2480
+ 2476 2479
= 2482 2309
+ 733 1362
= 2484 2317
+ 54 733
+ 61 1362
+ 2486 2487
= 2488 2322
imp 2485 2489
imp 923 2490
+ 748 1370
= 2492 8
+ 61 1370
+ 1115 2494
= 2495 865
imp 2493 2496
imp 923 2497
all 2498
+ 768 1382
= 2500 8
+ 61 1382
+ 1123 2502
= 2503 372
imp 2501 2504
imp 942 2505
all 2506
all 2507
+ 787 113
= 2509 8
+ 1132 956
= 2511 372
imp 2510 2512
imp 942 2513
all 2514
all 2515
all 2516
spec 971 2476 972
spec 2517 2479 2518
spec 2508 57 2519
spec 2499 2309 2520
spec 2491 0 2521
mp 923 2522 978
+ 2308 2478
= 2524 2308
+ 54 732
+ 61 1048
+ 2526 2527
= 2528 2371
imp 1155 2529
imp 923 2530
= 1156 8
+ 926 1477
= 2533 865
imp 2532 2534
imp 923 2535
all 2536
+ 935 1485
= 2538 372
imp 1164 2539
imp 942 2540
all 2541
all 2542
+ 945 956
= 2544 372
imp 2396 2545
imp 942 2546
all 2547
all 2548
all 2549
spec 971 2308 972
spec 2550 2478 2551
spec 2543 57 2552
spec 2537 2308 2553
spec 2531 8 2554
mp 923 2555 978
spec 1197 20 1217
mp 745 2557 845
mp 850 2558 918
mp 2525 2556 2559
mp 2483 2523 2560
= 11 2480
= 57 2477
= 21 0
+ 1046 0
= 2474 2565
imp 2564 2566
imp 1247 2567
= 345 0
+ 57 345
= 2570 11
imp 2569 2571
imp 1232 2572
all 2573
spec 1242 11 1243
spec 2574 2477 2575
spec 2568 2480 2576
= 57 2476
spec 1251 2476 1253
= 57 2308
spec 1257 2308 1263
spec 1267 57 1273
mp 1275 2582 1286
mp 2580 2581 2583
mp 2578 2579 2584
mp 2563 2577 2585
+ 54 2479
+ 736 2478
+ 61 2588
+ 2587 2589
+ 2479 2588
= 2591 2479
+ 1362 1049
= 2593 1362
+ 54 1362
+ 61 1049
+ 2595 2596
= 2597 2487
imp 2594 2598
imp 923 2599
+ 1370 1057
= 2601 8
+ 1432 1116
= 2603 865
imp 2602 2604
imp 923 2605
all 2606
+ 1382 1069
= 2608 8
+ 1440 1124
= 2610 372
imp 2609 2611
imp 942 2612
all 2613
all 2614
+ 1395 113
= 2616 8
+ 1449 956
= 2618 372
imp 2617 2619
imp 942 2620
all 2621
all 2622
all 2623
spec 971 2479 972
spec 2624 2588 2625
spec 2615 57 2626
spec 2607 2479 2627
spec 2600 0 2628
mp 923 2629 978
+ 2478 2478
= 2631 2478
+ 1048 1048
= 2633 1048
+ 54 1048
+ 2527 2635
= 2636 2527
imp 2634 2637
imp 850 2638
+ 1056 1056
= 2640 8
+ 1477 1158
= 2642 865
imp 2641 2643
imp 850 2644
all 2645
+ 1068 1068
= 2647 8
+ 1485 1165
= 2649 372
imp 2648 2650
imp 870 2651
all 2652
all 2653
+ 1081 113
= 2655 8
+ 1494 810
= 2657 372
imp 2656 2658
imp 870 2659
all 2660
all 2661
all 2662
spec 899 2478 912
spec 2663 2478 2664
spec 2654 57 2665
spec 2646 2478 2666
spec 2639 8 2667
mp 850 2668 918
+ 1193 1193
= 2670 1193
imp 745 2671
imp 745 2672
= 2670 779
imp 1521 2674
imp 745 2675
all 2676
= 2670 372
imp 1521 2678
imp 784 2679
all 2680
all 2681
+ 1193 810
= 2683 372
imp 1532 2684
imp 784 2685
all 2686
all 2687
all 2688
spec 826 1 839
spec 2689 1 2690
spec 2682 1 2691
spec 2677 1 2692
spec 2673 20 2693
mp 745 2694 845
mp 745 2695 845
mp 2632 2669 2696
mp 2592 2630 2697
= 0 2589
= 8 2587
= 20 1363
+ 1363 0
= 21 2702
imp 105 2703
imp 2701 2704
= 128 8
= 134 11
imp 281 2707
imp 2706 2708
all 2709
all 2710
spec 351 8 591
spec 2711 0 2712
spec 349 2587 2713
spec 2705 2589 2714
= 0 1363
= 1363 0
+ 1 2479
= 1641 5
= 1362 0
+ 8 2478
= 1648 28
= 1048 0
= 1048 2
refl 2478
law 2725
subst 2724 355 1 1325 2726
subst 2723 744 1 1309 2727
refl 2721
law 2729
subst 2722 2478 1 2728 2730
+ 0 1048
= 1362 2732
refl 2479
law 2734
subst 2733 722 8 1336 2735
subst 2720 2721 1301 2731 2736
subst 2720 1301 8 1303 2737
refl 2718
law 2739
subst 2719 2479 8 2738 2740
+ 0 1362
= 1363 2742
refl 2587
law 2744
subst 2743 54 1 1347 2745
subst 2717 2718 1295 2741 2746
subst 2717 1295 8 1296 2747
subst 2716 2587 8 2748 2745
mp 2700 2715 2749
= 0 1050
= 1050 0
add0 0
law 2753
+ 0 2588
= 1304 11
= 1049 0
+ 1 2478
= 1310 5
refl 2758
law 2760
subst 2759 2478 1 2728 2761
= 1049 2732
refl 2588
law 2764
subst 2763 736 1 1614 2765
subst 2757 2758 744 2762 2766
subst 2757 744 1 1309 2767
refl 2755
law 2769
subst 2756 2588 1 2768 2770
+ 0 1049
= 1050 2772
spec 62 0 591
refl 2589
law 2775
subst 2773 61 0 2774 2776
subst 2752 2755 2 2771 2777
subst 2752 2 0 2754 2778
subst 2751 2589 0 2779 2776
mp 2699 2750 2780
subst 2564 2590 2480 2698 2781
mp 2562 2586 2782
subst 2475 2481 2310 2561 2783
spec 353 11 591
subst 2472 2473 2310 2784 2785
mp 2446 2471 2786
= 997 0
+ 723 1
+ 736 2789
+ 54 2790
+ 2477 2791
+ 2476 2790
= 2793 2312
+ 54 1359
+ 2486 2795
= 2796 2323
imp 1926 2797
imp 745 2798
= 1927 8
+ 1115 1431
= 2801 779
imp 2800 2802
imp 745 2803
all 2804
+ 1123 1439
= 2806 372
imp 1935 2807
imp 784 2808
all 2809
all 2810
+ 1132 810
= 2812 372
imp 2510 2813
imp 784 2814
all 2815
all 2816
all 2817
spec 826 2476 839
spec 2818 2790 2819
spec 2811 1 2820
spec 2805 2312 2821
spec 2799 0 2822
mp 745 2823 845
+ 2308 2789
= 2825 2311
+ 54 737
+ 2526 2827
= 2828 2372
imp 921 2829
imp 745 2830
= 924 8
= 1956 779
imp 2832 2833
imp 745 2834
all 2835
= 1960 372
imp 934 2837
imp 784 2838
all 2839
all 2840
+ 945 810
= 2842 372
imp 2396 2843
imp 784 2844
all 2845
all 2846
all 2847
spec 826 2308 839
spec 2848 2789 2849
spec 2841 1 2850
spec 2836 2311 2851
spec 2831 8 2852
mp 745 2853 845
spec 986 20 1009
mp 923 2855 978
mp 850 2856 918
mp 2826 2854 2857
mp 2794 2824 2858
= 20 2791
= 997 2565
imp 1233 2861
imp 1247 2862
+ 57 128
= 2864 11
imp 1559 2865
imp 1232 2866
all 2867
spec 1242 20 1243
spec 2868 2477 2869
spec 2863 2791 2870
mp 2563 2871 2585
= 0 1360
= 1360 0
+ 1 2790
= 1582 5
= 1359 0
+ 1 2789
= 1586 5
= 737 0
= 737 2
refl 2789
law 2882
subst 2881 723 20 1655 2883
subst 2880 1645 20 1647 2884
refl 2878
law 2886
subst 2879 2789 20 2885 2887
+ 0 737
= 1359 2889
refl 2790
law 2891
subst 2890 736 1 1614 2892
subst 2877 2878 1635 2888 2893
subst 2877 1635 20 1636 2894
refl 2875
law 2896
subst 2876 2790 20 2895 2897
+ 0 1359
= 1360 2899
refl 2791
law 2901
subst 2900 54 1 1347 2902
subst 2874 2875 1635 2898 2903
subst 2874 1635 20 1636 2904
subst 2873 2791 20 2905 2902
mp 2860 2872 2906
subst 2788 2792 2313 2859 2907
spec 353 20 591
subst 2449 1044 2313 2908 2909
mp 2445 2787 2910
subst 2307 2314 2305 2444 2911
refl 2292
law 2913
subst 2306 2292 2305 2912 2914
+ 722 2311
+ 61 2916
+ 2917 2477
+ 2916 2476
= 2919 2304
+ 726 733
= 2921 2320
+ 61 726
+ 2923 2486
= 2924 2325
imp 2922 2925
imp 850 2926
+ 756 748
= 2928 8
+ 856 1115
= 2930 865
imp 2929 2931
imp 850 2932
all 2933
+ 750 1704
+ 2935 768
= 2936 8
+ 61 2935
+ 2938 1123
= 2939 372
imp 2937 2940
imp 870 2941
all 2942
all 2943
+ 770 1715
+ 2945 113
= 2946 8
+ 61 2945
+ 2948 810
= 2949 372
imp 2947 2950
imp 870 2951
all 2952
all 2953
all 2954
spec 899 2916 912
spec 2955 2476 2956
spec 2944 57 2957
spec 2934 2304 2958
spec 2927 0 2959
mp 850 2960 918
+ 2311 2308
= 2962 2303
+ 725 732
= 2964 2319
+ 61 725
+ 2966 2526
= 2967 2374
imp 2965 2968
imp 850 2969
+ 755 747
= 2971 8
+ 929 926
= 2973 865
imp 2972 2974
imp 850 2975
all 2976
+ 1704 767
= 2978 8
+ 61 1704
+ 2980 935
= 2981 372
imp 2979 2982
imp 870 2983
all 2984
all 2985
+ 1715 113
= 2987 8
+ 61 1715
+ 2989 810
= 2990 372
imp 2988 2991
imp 870 2992
all 2993
all 2994
all 2995
spec 899 2311 912
spec 2996 2308 2997
spec 2986 57 2998
spec 2977 2303 2999
spec 2970 8 3000
mp 850 3001 918
+ 983 980
= 3003 2414
imp 2412 3004
imp 850 3005
= 3003 865
imp 2418 3007
imp 850 3008
all 3009
= 3003 372
imp 2418 3011
imp 870 3012
all 3013
all 3014
spec 1849 57 1850
spec 3015 57 3016
spec 3010 2302 3017
spec 3006 20 3018
mp 850 3019 918
mp 2412 3020 2441
mp 2963 3002 3021
mp 2920 2961 3022
= 2293 2917
= 2241 727
+ 727 0
= 2300 3026
imp 1248 3027
imp 3025 3028
= 2259 8
+ 2259 57
= 3031 11
imp 1248 3032
imp 3030 3033
all 3034
= 2279 8
+ 2279 20
= 3037 11
imp 281 3038
imp 3036 3039
all 3040
all 3041
spec 351 2293 591
spec 3042 57 3043
spec 3035 2917 3044
spec 3029 2477 3045
= 2241 0
+ 57 23
+ 57 2240
= 3049 0
+ 722 2789
+ 61 3051
+ 2477 3052
+ 2476 3051
= 3054 2916
+ 61 738
+ 2486 3056
= 3057 2923
imp 848 3058
imp 923 3059
= 851 8
+ 61 752
+ 1115 3062
= 3063 865
imp 3061 3064
imp 923 3065
all 3066
+ 61 772
+ 1123 3068
= 3069 372
imp 861 3070
imp 942 3071
all 3072
all 3073
spec 2517 3051 2518
spec 3074 57 3075
spec 3067 2916 3076
spec 3060 0 3077
mp 923 3078 978
+ 61 737
+ 2526 3080
= 3081 2966
imp 921 3082
imp 923 3083
= 928 865
imp 2832 3085
imp 923 3086
all 3087
= 937 372
imp 934 3089
imp 942 3090
all 3091
all 3092
spec 2550 2789 2551
spec 3093 57 3094
spec 3088 2311 3095
spec 3084 8 3096
mp 923 3097 978
mp 2826 3098 2857
mp 3055 3079 3099
= 23 3052
= 2240 0
= 3049 2565
imp 3102 3103
imp 1247 3104
= 2258 0
+ 57 2258
= 3107 11
imp 3106 3108
imp 1232 3109
all 3110
spec 1242 23 1243
spec 3111 2477 3112
spec 3105 3052 3113
mp 2563 3114 2585
+ 2791 2480
+ 2790 2479
= 3117 3051
+ 2795 2487
= 3119 3056
imp 1428 3120
imp 923 3121
= 1429 8
+ 1431 2494
= 3124 865
imp 3123 3125
imp 923 3126
all 3127
+ 1439 2502
= 3129 372
imp 1438 3130
imp 942 3131
all 3132
all 3133
+ 1393 113
= 3135 8
+ 1448 956
= 3137 372
imp 3136 3138
imp 942 3139
all 3140
all 3141
all 3142
spec 971 2790 972
spec 3143 2479 3144
spec 3134 57 3145
spec 3128 3051 3146
spec 3122 0 3147
mp 923 3148 978
+ 2789 2478
= 3150 2789
+ 2827 2527
= 3152 3080
imp 1473 3153
imp 923 3154
= 1474 8
= 1478 865
imp 3156 3157
imp 923 3158
all 3159
= 1486 372
imp 1483 3161
imp 942 3162
all 3163
all 3164
+ 790 113
= 3166 8
+ 1493 956
= 3168 372
imp 3167 3169
imp 942 3170
all 3171
all 3172
all 3173
spec 971 2789 972
spec 3174 2478 3175
spec 3165 57 3176
spec 3160 2789 3177
spec 3155 8 3178
mp 923 3179 978
spec 1520 20 1543
mp 850 3181 918
mp 745 3182 845
mp 3151 3180 3183
mp 3118 3149 3184
= 113 1360
+ 1360 0
= 2240 3187
imp 2564 3188
imp 3186 3189
= 2258 11
imp 2569 3191
imp 2706 3192
all 3193
+ 237 20
= 3195 11
imp 281 3196
imp 1558 3197
all 3198
all 3199
spec 351 20 591
spec 3200 11 3201
spec 3194 2791 3202
spec 3190 2480 3203
mp 2860 3204 2906
mp 2562 3205 2782
subst 3102 3116 3052 3185 3206
mp 3101 3115 3207
subst 3050 3053 2917 3100 3208
spec 353 23 591
subst 3047 3048 2917 3209 3210
mp 3024 3046 3211
mp 2563 3212 2585
subst 2301 2918 2305 3023 3213
subst 2301 2305 2292 2915 3214
mp 2298 2299 3215
intro 3216
mp 2257 2296 3217
+ 2261 0
= 3219 128
imp 3220 95
all 3221
imp 3222 95
+ 128 8
= 2267 3224
imp 3225 95
all 3226
imp 3227 95
imp 2231 3228
imp 3223 3229
+ 2460 0
= 3231 237
imp 3232 95
all 3233
imp 3234 95
+ 2462 0
= 3236 2123
imp 3237 95
all 3238
imp 3239 95
imp 109 3240
imp 3235 3241
all 3242
= 559 113
imp 3244 95
all 3245
imp 3246 95
+ 558 20
+ 3248 0
= 3249 136
imp 3250 95
all 3251
imp 3252 95
imp 109 3253
imp 3247 3254
all 3255
all 3256
spec 145 12 591
spec 3257 20 3258
spec 3243 160 3259
spec 3230 11 3260
mp 2215 3261 591
mp 2226 3262 591
mp 2253 3218 3263
mp 2246 2247 3264
intro 3265
mp 2227 2239 3266
intro 3267
gen 3268
gen 3269
gen 3270
spec 2222 237 3271
spec 2211 128 3272
spec 2199 113 3273
mp 582 3274 591
mp 556 591 3275
mp 183 2187 3276
intro 3277
+ 611 0
= 3279 8
imp 3280 95
all 3281
imp 3282 95
imp 3283 95
imp 3284 620
spec 233 237 591
spec 3285 365 3286
mp 599 3287 591
mp 582 3278 3288
mp 588 591 3289
intro 3290
= 3279 363
imp 3292 95
all 3293
imp 3294 95
imp 3295 608
imp 530 3296
+ 8 57
+ 3298 0
= 3299 611
+ 624 0
= 3301 629
imp 3302 95
all 3303
imp 3304 95
imp 3305 620
imp 3300 3306
all 3307
= 3299 624
v n9
+ 3310 0
= 3311 345
imp 3312 95
all 3313
imp 3314 95
imp 3315 322
imp 3309 3316
all 3317
all 3318
= 3299 113
= 129 345
imp 3321 95
all 3322
imp 3323 95
imp 3324 322
imp 3320 3325
all 3326
all 3327
all 3328
imp 122 95
imp 653 449
spec 233 20 591
spec 3331 0 3332
+ 2258 8
s 3334
+ 3335 0
= 3336 3334
imp 3337 95
all 3338
imp 3339 95
+ 2240 0
spec 173 3341 591
+ 20 57
+ 3343 8
+ 3344 128
+ 3345 113
+ 3346 0
= 3347 3334
imp 3348 95
all 3349
imp 3350 95
= 3336 3346
imp 3352 95
all 3353
imp 3354 95
+ 2278 20
s 3356
+ 3357 0
+ 534 20
+ 3359 237
+ 3360 128
= 3358 3361
imp 3362 95
all 3363
imp 3364 95
+ 3361 0
= 3366 8
imp 3367 95
all 3368
imp 3369 95
= 3358 8
imp 3371 95
all 3372
imp 3373 95
imp 3370 3374
imp 3365 3375
+ 362 544
+ 3377 113
s 3378
+ 3379 0
= 3380 20
imp 3381 95
all 3382
imp 3383 95
= 3380 8
imp 3385 95
all 3386
imp 3387 95
imp 109 3388
imp 3384 3389
all 3390
+ 3299 113
+ 3392 20
s 3341
spec 126 3394 591
spec 3391 3393 3395
spec 3376 3341 3396
+ 3394 1
= 3398 3393
spec 3353 1 591
+ 3335 1
= 3401 0
+ 61 727
= 0 3346
= 3346 0
+ 61 1690
+ 3406 1364
+ 61 1696
+ 3408 1375
+ 61 757
= 3409 3410
imp 1698 3411
imp 850 3412
+ 61 1706
+ 3414 1387
= 3415 865
imp 1708 3416
imp 850 3417
all 3418
+ 61 1717
+ 3420 1400
= 3421 372
imp 1719 3422
imp 870 3423
all 3424
all 3425
+ 61 1729
+ 3427 810
= 3428 372
imp 1731 3429
imp 870 3430
all 3431
all 3432
all 3433
spec 899 1690 912
spec 3434 1363 3435
spec 3426 57 3436
spec 3419 727 3437
spec 3413 0 3438
mp 850 3439 918
mp 1694 3440 1858
= 3392 3406
+ 722 1696
= 3345 3443
+ 3443 0
= 3346 3445
imp 1233 3446
imp 3444 3447
= 3360 8
= 3361 11
imp 1559 3450
imp 3449 3451
all 3452
+ 528 113
+ 3454 362
= 3455 8
+ 3455 20
= 3457 11
imp 281 3458
imp 3456 3459
all 3460
all 3461
spec 351 3392 591
spec 3462 20 3463
spec 3453 3406 3464
spec 3448 1364 3465
= 3345 0
+ 61 734
+ 3468 1361
+ 734 1360
= 3470 1690
+ 749 1369
= 3472 1696
+ 61 749
+ 3474 1374
= 3475 3408
imp 3473 3476
imp 850 3477
+ 769 1381
= 3479 8
+ 61 769
+ 3481 1386
= 3482 865
imp 3480 3483
imp 850 3484
all 3485
+ 788 1394
= 3487 8
+ 61 788
+ 3489 1399
= 3490 372
imp 3488 3491
imp 870 3492
all 3493
all 3494
+ 61 806
+ 3496 810
= 3497 372
imp 808 3498
imp 870 3499
all 3500
all 3501
all 3502
spec 899 734 912
spec 3503 1360 3504
spec 3495 57 3505
spec 3486 1690 3506
spec 3478 0 3507
mp 850 3508 918
+ 853 1431
= 3510 1750
imp 1928 3511
imp 850 3512
+ 862 1439
= 3514 865
imp 1935 3515
imp 850 3516
all 3517
+ 873 1448
= 3519 372
imp 1943 3520
imp 870 3521
all 3522
all 3523
spec 890 1359 913
spec 3524 57 3525
spec 3518 1689 3526
spec 3513 8 3527
mp 850 3528 918
mp 1926 3529 1976
mp 3471 3509 3530
= 3299 3468
+ 722 749
= 3344 3533
+ 3533 0
= 3345 3535
imp 1559 3536
imp 3534 3537
= 3359 8
= 237 0
= 3360 11
imp 3540 3541
imp 3539 3542
all 3543
= 3454 8
+ 3454 20
= 3546 11
imp 281 3547
imp 3545 3548
all 3549
all 3550
spec 351 3299 591
spec 3551 113 3552
spec 3544 3468 3553
spec 3538 1361 3554
= 3344 0
+ 736 1049
+ 61 3557
+ 735 3558
+ 734 3557
= 3560 734
+ 355 1057
+ 749 3562
= 3563 749
+ 61 3562
+ 759 3565
= 3566 3474
imp 3564 3567
imp 923 3568
+ 731 1069
+ 769 3570
= 3571 8
+ 61 3570
+ 776 3573
= 3574 865
imp 3572 3575
imp 923 3576
all 3577
+ 746 1082
+ 788 3579
= 3580 8
+ 61 3579
+ 795 3582
= 3583 372
imp 3581 3584
imp 942 3585
all 3586
all 3587
+ 809 956
= 3589 372
imp 808 3590
imp 942 3591
all 3592
all 3593
all 3594
spec 971 734 972
spec 3595 3557 3596
spec 3588 57 3597
spec 3578 734 3598
spec 3569 0 3599
mp 923 3600 978
+ 54 1057
+ 853 3602
= 3603 853
imp 1114 3604
imp 850 3605
+ 54 1069
+ 862 3607
= 3608 865
imp 1122 3609
imp 850 3610
all 3611
+ 54 1082
+ 873 3613
= 3614 372
imp 1131 3615
imp 870 3616
all 3617
all 3618
spec 890 1049 913
spec 3619 57 3620
spec 3612 733 3621
spec 3606 8 3622
mp 850 3623 918
mp 1112 3624 1221
mp 3561 3601 3625
= 0 3558
= 3298 735
= 3343 1018
= 3344 1021
imp 105 3630
imp 3629 3631
= 534 8
= 3359 11
imp 281 3634
imp 3633 3635
all 3636
= 528 8
+ 528 20
= 3639 11
imp 281 3640
imp 3638 3641
all 3642
all 3643
spec 351 3298 591
spec 3644 0 3645
spec 3637 735 3646
spec 3632 3558 3647
= 3343 0
+ 1051 1047
+ 1050 1046
= 3651 734
+ 1058 1055
= 3653 749
+ 1062 1061
= 3655 759
imp 3654 3656
imp 745 3657
+ 1070 1067
= 3659 8
+ 1074 1073
= 3661 779
imp 3660 3662
imp 745 3663
all 3664
+ 1083 1080
= 3666 8
+ 1087 1086
= 3668 372
imp 3667 3669
imp 784 3670
all 3671
all 3672
+ 803 1
+ 785 3674
+ 770 3675
+ 3676 113
= 3677 8
+ 54 3676
+ 3679 810
= 3680 372
imp 3678 3681
imp 784 3682
all 3683
all 3684
all 3685
spec 826 1050 839
spec 3686 1046 3687
spec 3673 1 3688
spec 3665 734 3689
spec 3658 0 3690
mp 745 3691 845
+ 1049 733
= 3693 733
+ 1057 748
= 3695 748
+ 1116 1115
= 3697 853
imp 3696 3698
imp 850 3699
+ 1069 768
= 3701 8
+ 1124 1123
= 3703 865
imp 3702 3704
imp 850 3705
all 3706
+ 1082 787
= 3708 8
+ 1133 1132
= 3710 372
imp 3709 3711
imp 870 3712
all 3713
all 3714
+ 3675 113
= 3716 8
+ 61 3675
+ 3718 810
= 3719 372
imp 3717 3720
imp 870 3721
all 3722
all 3723
all 3724
spec 899 1049 912
spec 3725 733 3726
spec 3715 57 3727
spec 3707 733 3728
spec 3700 8 3729
mp 850 3730 918
+ 1048 732
= 3732 732
+ 1056 747
= 3734 747
+ 1158 926
= 3736 926
imp 3735 3737
imp 745 3738
+ 1068 767
= 3740 8
+ 1165 935
= 3742 779
imp 3741 3743
imp 745 3744
all 3745
+ 1081 786
= 3747 8
+ 1173 945
= 3749 372
imp 3748 3750
imp 784 3751
all 3752
all 3753
+ 3674 113
= 3755 8
+ 54 3674
+ 3757 810
= 3758 372
imp 3756 3759
imp 784 3760
all 3761
all 3762
all 3763
spec 826 1048 839
spec 3764 732 3765
spec 3754 1 3766
spec 3746 732 3767
spec 3739 20 3768
mp 745 3769 845
+ 1193 980
= 3771 980
imp 923 3772
imp 745 3773
= 922 8
= 3771 779
imp 3775 3776
imp 745 3777
all 3778
= 3771 372
imp 3775 3780
imp 784 3781
all 3782
all 3783
spec 2689 57 2690
spec 3784 1 3785
spec 3779 57 3786
spec 3774 113 3787
mp 745 3788 845
mp 923 3789 978
mp 3733 3770 3790
mp 3694 3731 3791
mp 3652 3692 3792
= 20 1292
+ 1292 0
= 3343 3795
imp 1248 3796
imp 3794 3797
= 534 11
imp 1248 3799
imp 280 3800
all 3801
spec 2711 57 2712
spec 3802 1051 3803
spec 3798 1047 3804
mp 1224 3805 1353
mp 1225 3806 1290
subst 3649 3650 735 3793 3807
mp 3628 3648 3808
+ 722 3562
= 0 3810
= 3810 0
+ 0 3557
+ 8 3562
= 3814 11
= 3562 0
+ 1 1049
+ 1 1057
= 3818 5
refl 3817
law 3820
subst 3819 1049 1 1330 3821
= 3562 1334
refl 3557
law 3824
subst 3823 736 1 1614 3825
subst 3816 3817 744 3822 3826
subst 3816 744 1 1309 3827
refl 3813
law 3829
subst 3815 3557 1 3828 3830
+ 0 3562
= 3810 3832
refl 3558
law 3834
subst 3833 61 0 2774 3835
subst 3812 3813 2 3831 3836
subst 3812 2 0 2754 3837
subst 3811 3558 0 3838 3835
mp 3627 3809 3839
subst 3556 3559 3468 3626 3840
mp 3532 3555 3841
mp 1551 3842 1630
subst 3467 3469 3406 3531 3843
mp 3442 3466 3844
mp 1550 3845 1681
subst 3405 3407 3403 3441 3846
refl 3393
law 3848
subst 3404 3393 3403 3847 3849
+ 54 3557
+ 3403 3851
+ 727 3557
= 3853 727
+ 757 3562
= 3855 757
+ 54 3562
+ 3410 3857
= 3858 3410
imp 3856 3859
imp 850 3860
+ 724 2935
+ 3862 3570
= 3863 8
+ 61 3862
+ 54 3570
+ 3865 3866
= 3867 865
imp 3864 3868
imp 850 3869
all 3870
+ 750 2945
+ 3872 3579
= 3873 8
+ 61 3872
+ 54 3579
+ 3875 3876
= 3877 372
imp 3874 3878
imp 870 3879
all 3880
all 3881
+ 789 1727
+ 770 3883
+ 3884 113
= 3885 8
+ 61 3884
+ 3887 810
= 3888 372
imp 3886 3889
imp 870 3890
all 3891
all 3892
all 3893
spec 899 727 912
spec 3894 3557 3895
spec 3882 57 3896
spec 3871 727 3897
spec 3861 0 3898
mp 850 3899 918
+ 726 1049
= 3901 726
+ 756 1057
= 3903 756
+ 856 3602
= 3905 856
imp 3904 3906
imp 850 3907
+ 2935 1069
= 3909 8
+ 2938 3607
= 3911 865
imp 3910 3912
imp 850 3913
all 3914
+ 2945 1082
= 3916 8
+ 2948 3613
= 3918 372
imp 3917 3919
imp 870 3920
all 3921
all 3922
+ 3883 113
= 3924 8
+ 61 3883
+ 3926 810
= 3927 372
imp 3925 3928
imp 870 3929
all 3930
all 3931
all 3932
spec 899 726 912
spec 3933 1049 3934
spec 3923 57 3935
spec 3915 726 3936
spec 3908 8 3937
mp 850 3938 918
+ 929 1158
= 3940 929
imp 1791 3941
imp 850 3942
+ 2980 1165
= 3944 865
imp 1798 3945
imp 850 3946
all 3947
+ 2989 1173
= 3949 372
imp 1806 3950
imp 870 3951
all 3952
all 3953
+ 61 1727
+ 3955 810
= 3956 372
imp 1815 3957
imp 870 3958
all 3959
all 3960
all 3961
spec 899 725 912
spec 3962 1048 3963
spec 3954 57 3964
spec 3948 725 3965
spec 3943 20 3966
mp 850 3967 918
mp 1789 3968 1856
mp 3902 3939 3969
mp 3854 3900 3970
= 1 3851
= 3394 3403
+ 722 757
= 3335 3974
= 1 0
+ 3974 0
= 3401 3977
imp 3976 3978
imp 3975 3979
= 3357 8
+ 3357 1
= 3982 11
imp 3976 3983
imp 3981 3984
all 3985
= 3379 8
+ 3379 20
= 3988 11
imp 281 3989
imp 3987 3990
all 3991
all 3992
spec 351 3394 591
spec 3993 1 3994
spec 3986 3403 3995
spec 3980 3851 3996
= 3335 0
+ 57 3341
+ 57 3334
= 4000 0
+ 722 738
+ 61 4002
+ 1047 4003
+ 1046 4002
= 4005 727
+ 723 752
+ 1055 4007
= 4008 757
+ 61 4007
+ 1061 4010
= 4011 3410
imp 4009 4012
imp 923 4013
+ 724 772
+ 1067 4015
= 4016 8
+ 61 4015
+ 1073 4018
= 4019 865
imp 4017 4020
imp 923 4021
all 4022
+ 750 791
+ 1080 4024
= 4025 8
+ 61 4024
+ 1086 4027
= 4028 372
imp 4026 4029
imp 942 4030
all 4031
all 4032
+ 1097 956
= 4034 372
imp 1096 4035
imp 942 4036
all 4037
all 4038
all 4039
spec 971 1046 972
spec 4040 4002 4041
spec 4033 57 4042
spec 4023 727 4043
spec 4014 0 4044
mp 923 4045 978
= 3063 856
imp 852 4047
imp 923 4048
= 3069 865
imp 861 4050
imp 923 4051
all 4052
+ 61 791
+ 1132 4054
= 4055 372
imp 872 4056
imp 942 4057
all 4058
all 4059
spec 1147 738 1148
spec 4060 57 4061
spec 4053 726 4062
spec 4049 8 4063
mp 923 4064 978
mp 848 4065 1013
mp 4006 4046 4066
= 3341 4003
= 3334 0
= 4000 1228
imp 4069 4070
imp 1227 4071
= 3356 0
+ 57 3356
= 4074 11
imp 4073 4075
imp 1232 4076
all 4077
spec 1242 3341 1243
spec 4078 1047 4079
spec 4072 4003 4080
mp 1225 4081 1290
+ 54 4002
+ 4083 3558
+ 4002 3557
= 4085 4002
+ 4007 3562
= 4087 4007
+ 54 4007
+ 4089 3565
= 4090 4010
imp 4088 4091
imp 923 4092
+ 4015 3570
= 4094 8
+ 54 4015
+ 4096 3573
= 4097 865
imp 4095 4098
imp 923 4099
all 4100
+ 4024 3579
= 4102 8
+ 54 4024
+ 4104 3582
= 4105 372
imp 4103 4106
imp 942 4107
all 4108
all 4109
+ 789 1408
+ 770 4111
+ 4112 113
= 4113 8
+ 54 4112
+ 4115 956
= 4116 372
imp 4114 4117
imp 942 4118
all 4119
all 4120
all 4121
spec 971 4002 972
spec 4122 3557 4123
spec 4110 57 4124
spec 4101 4002 4125
spec 4093 0 4126
mp 923 4127 978
+ 738 1049
= 4129 738
+ 752 1057
= 4131 752
+ 3062 3602
= 4133 3062
imp 4132 4134
imp 850 4135
+ 772 1069
= 4137 8
+ 3068 3607
= 4139 865
imp 4138 4140
imp 850 4141
all 4142
+ 791 1082
= 4144 8
+ 4054 3613
= 4146 372
imp 4145 4147
imp 870 4148
all 4149
all 4150
+ 4111 113
= 4152 8
+ 61 4111
+ 4154 810
= 4155 372
imp 4153 4156
imp 870 4157
all 4158
all 4159
all 4160
spec 899 738 912
spec 4161 1049 4162
spec 4151 57 4163
spec 4143 738 4164
spec 4136 8 4165
mp 850 4166 918
+ 927 1158
= 4168 927
imp 1475 4169
imp 850 4170
+ 936 1165
= 4172 865
imp 1483 4173
imp 850 4174
all 4175
+ 946 1173
= 4177 372
imp 1492 4178
imp 870 4179
all 4180
all 4181
+ 61 1408
+ 4183 810
= 4184 372
imp 1502 4185
imp 870 4186
all 4187
all 4188
all 4189
spec 899 737 912
spec 4190 1048 4191
spec 4182 57 4192
spec 4176 737 4193
spec 4171 20 4194
mp 850 4195 918
mp 1473 4196 1546
mp 4130 4167 4197
mp 4086 4128 4198
= 2240 4083
+ 736 4007
= 2258 4201
+ 4201 0
= 3334 4203
imp 105 4204
imp 4202 4205
= 2278 8
= 3356 11
imp 281 4208
imp 4207 4209
all 4210
= 3377 8
+ 3377 20
= 4213 11
imp 281 4214
imp 4212 4215
all 4216
all 4217
spec 351 2240 591
spec 4218 0 4219
spec 4211 4083 4220
spec 4206 3558 4221
+ 722 1362
+ 54 4223
+ 1361 4224
+ 1360 4223
= 4226 4002
+ 723 1370
+ 1369 4228
= 4229 4007
+ 54 4228
+ 1374 4231
= 4232 4089
imp 4230 4233
imp 745 4234
+ 724 1382
+ 1381 4236
= 4237 8
+ 54 4236
+ 1386 4239
= 4240 779
imp 4238 4241
imp 745 4242
all 4243
+ 750 1395
+ 1394 4245
= 4246 8
+ 54 4245
+ 1399 4248
= 4249 372
imp 4247 4250
imp 784 4251
all 4252
all 4253
spec 1420 4223 1421
spec 4254 1 4255
spec 4244 4002 4256
spec 4235 0 4257
mp 745 4258 845
= 3124 3062
imp 1430 4260
imp 923 4261
= 3129 865
imp 1438 4263
imp 923 4264
all 4265
+ 61 1395
+ 1448 4267
= 4268 372
imp 1447 4269
imp 942 4270
all 4271
all 4272
spec 2052 1362 2053
spec 4273 57 4274
spec 4266 738 4275
spec 4262 8 4276
mp 923 4277 978
mp 1428 4278 1547
mp 4227 4259 4279
= 21 4224
= 2258 1554
imp 2569 4282
imp 1553 4283
= 2278 11
imp 1020 4285
imp 1558 4286
all 4287
spec 1570 21 1571
spec 4288 1361 4289
spec 4284 4224 4290
mp 1551 4291 1630
+ 1364 1051
+ 1363 1050
= 4294 4223
+ 1371 1058
= 4296 4228
+ 1375 1062
= 4298 4231
imp 4297 4299
imp 745 4300
+ 1383 1070
= 4302 8
+ 1387 1074
= 4304 779
imp 4303 4305
imp 745 4306
all 4307
+ 1396 1083
= 4309 8
+ 1400 1087
= 4311 372
imp 4310 4312
imp 784 4313
all 4314
all 4315
+ 789 3674
+ 766 4317
+ 4318 113
= 4319 8
+ 54 4318
+ 4321 810
= 4322 372
imp 4320 4323
imp 784 4324
all 4325
all 4326
all 4327
spec 826 1363 839
spec 4328 1050 4329
spec 4316 1 4330
spec 4308 4223 4331
spec 4301 0 4332
mp 745 4333 845
= 2601 1370
= 2603 2494
imp 4335 4336
imp 923 4337
= 2610 865
imp 2609 4339
imp 923 4340
all 4341
+ 1395 1082
= 4343 8
+ 1449 1133
= 4345 372
imp 4344 4346
imp 942 4347
all 4348
all 4349
+ 4317 113
= 4351 8
+ 54 4317
+ 4353 956
= 4354 372
imp 4352 4355
imp 942 4356
all 4357
all 4358
all 4359
spec 971 1362 972
spec 4360 1049 4361
spec 4350 57 4362
spec 4342 1362 4363
spec 4338 8 4364
mp 923 4365 978
= 2640 1056
= 2642 1477
imp 4367 4368
imp 850 4369
= 2649 865
imp 2648 4371
imp 850 4372
all 4373
+ 1081 1081
= 4375 8
+ 1494 1173
= 4377 372
imp 4376 4378
imp 870 4379
all 4380
all 4381
+ 61 3674
+ 4383 810
= 4384 372
imp 3756 4385
imp 870 4386
all 4387
all 4388
all 4389
spec 899 1048 912
spec 4390 1048 4391
spec 4382 57 4392
spec 4374 1048 4393
spec 4370 20 4394
mp 850 4395 918
spec 2673 113 2693
mp 745 4397 845
mp 745 4398 845
mp 2634 4396 4399
mp 2594 4366 4400
mp 4295 4334 4401
= 113 1632
+ 1632 0
= 345 4404
imp 281 4405
imp 4403 4406
= 365 11
imp 1233 4408
imp 2706 4409
all 4410
spec 3200 8 3201
spec 4411 1364 4412
spec 4407 1051 4413
mp 1550 4414 1681
mp 1224 4415 1353
subst 2569 4293 4224 4402 4416
mp 4281 4292 4417
subst 3106 4225 4083 4280 4418
mp 4200 4222 4419
mp 3627 4420 3839
subst 4069 4084 4003 4199 4421
mp 4068 4082 4422
subst 4001 4004 3403 4067 4423
spec 353 3341 591
subst 3998 3999 3403 4424 4425
mp 3973 3997 4426
= 1 3557
= 1 1249
imp 3976 4429
spec 359 1 1252
spec 4430 3557 4431
= 1 1049
= 1 356
imp 3976 4434
spec 1261 1 1262
spec 4435 1049 4436
= 1 1048
= 1 1258
imp 3976 4439
spec 1271 1 1272
spec 4440 1048 4441
= 1 1
= 1 1268
imp 3976 4444
spec 1281 1 1282
spec 4445 1 4446
refl 1
law 4448
mp 4443 4447 4449
mp 4438 4442 4450
mp 4433 4437 4451
mp 4428 4432 4452
mp 3972 4427 4453
subst 3402 3852 3403 3971 4454
subst 3402 3403 3393 3850 4455
mp 3399 3400 4456
intro 4457
mp 3355 3397 4458
+ 3345 0
= 4460 2258
imp 4461 95
all 4462
imp 4463 95
+ 3360 0
= 4465 2278
imp 4466 95
all 4467
imp 4468 95
+ 2278 8
= 3366 4470
imp 4471 95
all 4472
imp 4473 95
imp 652 4474
imp 4469 4475
+ 3455 0
= 4477 3377
imp 4478 95
all 4479
imp 4480 95
+ 3457 0
+ 3377 8
= 4482 4483
imp 4484 95
all 4485
imp 4486 95
imp 109 4487
imp 4481 4488
all 4489
+ 237 57
+ 4491 128
+ 4492 611
+ 4493 0
= 4494 113
imp 4495 95
all 4496
imp 4497 95
+ 4493 20
+ 4499 0
= 4500 136
imp 4501 95
all 4502
imp 4503 95
imp 109 4504
imp 4498 4505
all 4506
all 4507
spec 145 3392 591
spec 4508 2240 4509
spec 4490 20 4510
spec 4476 0 4511
+ 3344 0
= 4513 128
imp 4514 95
all 4515
imp 4516 95
+ 3359 0
= 4518 237
imp 4519 95
all 4520
imp 4521 95
= 4465 2123
imp 4523 95
all 4524
imp 4525 95
imp 657 4526
imp 4522 4527
+ 3454 0
= 4529 362
imp 4530 95
all 4531
imp 4532 95
+ 3546 0
= 4534 2131
imp 4535 95
all 4536
imp 4537 95
imp 109 4538
imp 4533 4539
all 4540
+ 4492 0
= 4542 113
imp 4543 95
all 4544
imp 4545 95
+ 4492 20
+ 4547 0
= 4548 136
imp 4549 95
all 4550
imp 4551 95
imp 109 4552
imp 4546 4553
all 4554
all 4555
spec 145 3299 591
spec 4556 113 4557
spec 4541 113 4558
spec 4528 21 4559
= 4518 8
imp 4561 95
all 4562
imp 4563 95
imp 3556 4564
spec 111 3299 591
spec 4565 113 4566
mp 3320 4567 591
mp 4517 4560 4568
mp 3324 4569 591
mp 4464 4512 4570
mp 122 4571 591
mp 3351 4459 4572
mp 3340 3342 4573
intro 4574
mp 3330 3333 4575
intro 4576
intro 4577
gen 4578
gen 4579
gen 4580
gen 4581
spec 3329 237 4582
spec 3319 128 4583
spec 3308 113 4584
spec 3297 8 4585
mp 536 4586 591
mp 548 4587 591
mp 588 591 4588
intro 4589
mp 599 3291 4590
intro 4591
dne 4592
intro 4593
spec 3285 534 3286
mp 592 4595 591
mp 598 4594 4596
mp 588 591 4597
intro 4598
= 3279 4491
imp 4600 95
all 4601
imp 4602 95
imp 4603 608
imp 530 4604
imp 603 4605
+ 4491 0
= 4607 611
+ 362 57
= 3301 4609
imp 4610 95
all 4611
imp 4612 95
imp 4613 620
imp 4608 4614
imp 615 4615
all 4616
+ 3343 0
= 4618 624
= 3311 534
imp 4620 95
all 4621
imp 4622 95
imp 4623 634
imp 4619 4624
imp 628 4625
all 4626
all 4627
= 4618 3310
v n10
+ 4630 0
= 4631 534
imp 4632 95
all 4633
imp 4634 95
imp 4635 449
imp 4629 4636
imp 642 4637
all 4638
all 4639
all 4640
= 4618 128
= 549 534
imp 4643 95
all 4644
imp 4645 95
imp 4646 449
imp 4642 4647
imp 642 4648
all 4649
all 4650
all 4651
all 4652
+ 128 237
+ 4654 534
+ 4655 8
s 4656
+ 4657 0
= 4658 4656
imp 4659 95
all 4660
imp 4661 95
+ 113 128
+ 4663 3343
+ 4664 0
spec 173 4665 591
+ 160 535
+ 4667 237
+ 4668 128
+ 4669 0
= 4670 4656
imp 4671 95
all 4672
imp 4673 95
= 4658 4669
imp 4675 95
all 4676
imp 4677 95
+ 237 362
+ 4679 528
+ 4680 20
s 4681
+ 4682 0
+ 258 3639
+ 4684 362
+ 4685 237
= 4683 4686
imp 4687 95
all 4688
imp 4689 95
+ 4686 0
= 4691 8
imp 4692 95
all 4693
imp 4694 95
= 4683 8
imp 4696 95
all 4697
imp 4698 95
imp 4695 4699
imp 4690 4700
+ 362 611
+ 4702 4491
+ 4703 113
s 4704
+ 4705 0
= 4706 20
imp 4707 95
all 4708
imp 4709 95
= 4706 8
imp 4711 95
all 4712
imp 4713 95
imp 109 4714
imp 4710 4715
all 4716
+ 9 4618
+ 4718 128
+ 4719 113
s 4665
spec 126 4721 591
spec 4717 4720 4722
spec 4701 4665 4723
+ 4721 8
= 4725 4720
spec 4676 8 591
+ 4657 20
= 4728 0
+ 750 2302
+ 724 4730
+ 723 4731
+ 722 4732
+ 61 4733
= 0 4669
= 4669 0
+ 731 4730
+ 723 4737
+ 722 4738
+ 61 4739
+ 54 1632
+ 4740 4741
+ 4739 1632
= 4743 4733
+ 770 2302
+ 746 4745
+ 724 4746
+ 723 4747
+ 355 1383
+ 4748 4749
+ 750 4745
+ 724 4751
+ 723 4752
= 4750 4753
+ 61 4748
+ 54 4749
+ 4755 4756
+ 61 4753
= 4757 4758
imp 4754 4759
imp 850 4760
+ 789 2302
+ 766 4762
+ 750 4763
+ 724 4764
+ 731 1396
+ 4765 4766
= 4767 8
+ 61 4765
+ 54 4766
+ 4769 4770
= 4771 865
imp 4768 4772
imp 850 4773
all 4774
+ 1407 2302
+ 785 4776
+ 770 4777
+ 750 4778
+ 746 4318
+ 4779 4780
= 4781 8
+ 61 4779
+ 54 4780
+ 4783 4784
= 4785 372
imp 4782 4786
imp 870 4787
all 4788
all 4789
* 57 624
+ 4791 2302
+ 803 4792
+ 789 4793
+ 770 4794
+ 4795 113
= 4796 8
+ 61 4795
+ 4798 810
= 4799 372
imp 4797 4800
imp 870 4801
all 4802
all 4803
all 4804
spec 899 4739 912
spec 4805 1632 4806
spec 4790 57 4807
spec 4775 4733 4808
spec 4761 0 4809
mp 850 4810 918
+ 4738 1371
= 4812 4732
+ 4747 1383
= 4814 4752
+ 61 4747
+ 4816 1387
+ 61 4752
= 4817 4818
imp 4815 4819
imp 850 4820
+ 4764 1396
= 4822 8
+ 61 4764
+ 4824 1400
= 4825 865
imp 4823 4826
imp 850 4827
all 4828
+ 4778 4318
= 4830 8
+ 61 4778
+ 4832 4321
= 4833 372
imp 4831 4834
imp 870 4835
all 4836
all 4837
+ 4794 113
= 4839 8
+ 61 4794
+ 4841 810
= 4842 372
imp 4840 4843
imp 870 4844
all 4845
all 4846
all 4847
spec 899 4738 912
spec 4848 1371 4849
spec 4838 57 4850
spec 4829 4732 4851
spec 4821 8 4852
mp 850 4853 918
+ 4737 1370
= 4855 4731
+ 4746 1382
= 4857 4751
+ 61 4746
+ 4859 1440
+ 61 4751
= 4860 4861
imp 4858 4862
imp 850 4863
+ 4763 1395
= 4865 8
+ 61 4763
+ 4867 1449
= 4868 865
imp 4866 4869
imp 850 4870
all 4871
+ 4777 4317
= 4873 8
+ 61 4777
+ 4875 4353
= 4876 372
imp 4874 4877
imp 870 4878
all 4879
all 4880
+ 4793 113
= 4882 8
+ 61 4793
+ 4884 810
= 4885 372
imp 4883 4886
imp 870 4887
all 4888
all 4889
all 4890
spec 899 4737 912
spec 4891 1370 4892
spec 4881 57 4893
spec 4872 4731 4894
spec 4864 20 4895
mp 850 4896 918
+ 4730 1056
= 4898 4730
+ 4745 1068
= 4900 4745
+ 54 4745
+ 4902 1485
+ 61 4745
= 4903 4904
imp 4901 4905
imp 923 4906
+ 4762 1081
= 4908 8
+ 54 4762
+ 4910 1494
= 4911 865
imp 4909 4912
imp 923 4913
all 4914
+ 4776 3674
= 4916 8
+ 54 4776
+ 4918 4383
= 4919 372
imp 4917 4920
imp 942 4921
all 4922
all 4923
+ 4792 113
= 4925 8
+ 54 4792
+ 4927 956
= 4928 372
imp 4926 4929
imp 942 4930
all 4931
all 4932
all 4933
spec 971 4730 972
spec 4934 1056 4935
spec 4924 57 4936
spec 4915 4730 4937
spec 4907 113 4938
mp 923 4939 978
+ 2302 1
= 4941 2302
+ 2414 1193
= 4943 2414
imp 4942 4944
imp 850 4945
= 4941 8
= 4943 865
imp 4947 4948
imp 850 4949
all 4950
= 4943 372
imp 4947 4952
imp 870 4953
all 4954
all 4955
+ 2302 113
= 4957 8
+ 2414 810
= 4959 372
imp 4958 4960
imp 870 4961
all 4962
all 4963
all 4964
spec 899 2302 912
spec 4965 1 4966
spec 4956 57 4967
spec 4951 2302 4968
spec 4946 128 4969
mp 850 4970 918
spec 3 2302 591
mp 4942 4971 4972
mp 4899 4940 4973
mp 4856 4897 4974
mp 4813 4854 4975
mp 4744 4811 4976
= 113 4741
= 4719 4740
+ 722 4748
= 4668 4980
+ 4980 0
= 4669 4982
imp 1559 4983
imp 4981 4984
= 4685 8
= 4686 11
imp 3540 4987
imp 4986 4988
all 4989
+ 4491 113
+ 235 4991
+ 4992 611
= 4993 8
+ 4993 20
= 4995 11
imp 281 4996
imp 4994 4997
all 4998
all 4999
spec 351 4719 591
spec 5000 113 5001
spec 4990 4740 5002
spec 4985 4741 5003
= 4668 0
+ 746 2302
+ 731 5006
+ 723 5007
+ 722 5008
+ 61 5009
+ 54 1552
+ 5010 5011
+ 5009 1552
= 5013 4739
+ 766 2302
+ 746 5015
+ 724 5016
+ 723 5017
+ 355 1381
+ 5018 5019
= 5020 4748
+ 61 5018
+ 54 5019
+ 5022 5023
= 5024 4755
imp 5021 5025
imp 850 5026
+ 785 2302
+ 766 5028
+ 750 5029
+ 724 5030
+ 731 1394
+ 5031 5032
= 5033 8
+ 61 5031
+ 54 5032
+ 5035 5036
= 5037 865
imp 5034 5038
imp 850 5039
all 5040
+ 803 2302
+ 785 5042
+ 770 5043
+ 750 5044
+ 746 1410
+ 5045 5046
= 5047 8
+ 61 5045
+ 54 5046
+ 5049 5050
= 5051 372
imp 5048 5052
imp 870 5053
all 5054
all 5055
* 1 624
+ 5057 2302
+ 803 5058
+ 789 5059
+ 770 5060
+ 5061 113
= 5062 8
+ 61 5061
+ 5064 810
= 5065 372
imp 5063 5066
imp 870 5067
all 5068
all 5069
all 5070
spec 899 5009 912
spec 5071 1552 5072
spec 5056 57 5073
spec 5041 4739 5074
spec 5027 0 5075
mp 850 5076 918
+ 5008 1369
= 5078 4738
+ 5017 1381
= 5080 4747
+ 61 5017
+ 5082 1386
= 5083 4816
imp 5081 5084
imp 850 5085
+ 5030 1394
= 5087 8
+ 61 5030
+ 5089 1399
= 5090 865
imp 5088 5091
imp 850 5092
all 5093
+ 5044 1410
= 5095 8
+ 61 5044
+ 5097 1413
= 5098 372
imp 5096 5099
imp 870 5100
all 5101
all 5102
+ 5060 113
= 5104 8
+ 61 5060
+ 5106 810
= 5107 372
imp 5105 5108
imp 870 5109
all 5110
all 5111
all 5112
spec 899 5008 912
spec 5113 1369 5114
spec 5103 57 5115
spec 5094 4738 5116
spec 5086 8 5117
mp 850 5118 918
+ 5007 1368
= 5120 4737
+ 5016 1380
= 5122 4746
+ 61 5016
+ 5124 1439
= 5125 4859
imp 5123 5126
imp 850 5127
+ 5029 1393
= 5129 8
+ 61 5029
+ 5131 1448
= 5132 865
imp 5130 5133
imp 850 5134
all 5135
+ 5043 1409
= 5137 8
+ 61 5043
+ 5139 1458
= 5140 372
imp 5138 5141
imp 870 5142
all 5143
all 5144
+ 5059 113
= 5146 8
+ 61 5059
+ 5148 810
= 5149 372
imp 5147 5150
imp 870 5151
all 5152
all 5153
all 5154
spec 899 5007 912
spec 5155 1368 5156
spec 5145 57 5157
spec 5136 4737 5158
spec 5128 20 5159
mp 850 5160 918
+ 5006 751
= 5162 4730
+ 5015 771
= 5164 4745
+ 54 5015
+ 5166 1484
= 5167 4902
imp 5165 5168
imp 745 5169
+ 5028 790
= 5171 8
+ 54 5028
+ 5173 1493
= 5174 779
imp 5172 5175
imp 745 5176
all 5177
+ 5042 1408
= 5179 8
+ 54 5042
+ 5181 1503
= 5182 372
imp 5180 5183
imp 784 5184
all 5185
all 5186
+ 5058 113
= 5188 8
+ 54 5058
+ 5190 810
= 5191 372
imp 5189 5192
imp 784 5193
all 5194
all 5195
all 5196
spec 826 5006 839
spec 5197 751 5198
spec 5187 1 5199
spec 5178 4730 5200
spec 5170 113 5201
mp 745 5202 845
+ 54 2302
+ 5204 981
= 5205 2414
imp 4942 5206
imp 923 5207
= 5205 865
imp 4947 5209
imp 923 5210
all 5211
= 5205 372
imp 4947 5213
imp 942 5214
all 5215
all 5216
+ 5204 956
= 5218 372
imp 4958 5219
imp 942 5220
all 5221
all 5222
all 5223
spec 971 2302 972
spec 5224 1 5225
spec 5217 57 5226
spec 5212 2302 5227
spec 5208 128 5228
mp 923 5229 978
mp 4942 5230 4972
mp 5163 5203 5231
mp 5121 5161 5232
mp 5079 5119 5233
mp 5014 5077 5234
= 128 5011
= 4718 5010
+ 722 5018
= 4667 5238
+ 5238 0
= 4668 5240
imp 3540 5241
imp 5239 5242
= 4684 8
= 362 0
= 4685 11
imp 5245 5246
imp 5244 5247
all 5248
= 4992 8
+ 4992 20
= 5251 11
imp 281 5252
imp 5250 5253
all 5254
all 5255
spec 351 4718 591
spec 5256 128 5257
spec 5249 5010 5258
spec 5243 5011 5259
= 4667 0
+ 722 1055
+ 54 5262
+ 61 1018
+ 5263 5264
+ 5262 1018
= 5266 5009
+ 723 1067
+ 355 769
+ 5268 5269
= 5270 5018
+ 54 5268
+ 61 5269
+ 5272 5273
= 5274 5022
imp 5271 5275
imp 923 5276
+ 724 1080
+ 731 788
+ 5278 5279
= 5280 8
+ 54 5278
+ 61 5279
+ 5282 5283
= 5284 865
imp 5281 5285
imp 923 5286
all 5287
+ 750 1094
+ 746 806
+ 5289 5290
= 5291 8
+ 54 5289
+ 61 5290
+ 5293 5294
= 5295 372
imp 5292 5296
imp 942 5297
all 5298
all 5299
+ 5057 57
+ 803 5301
+ 785 5302
+ 770 5303
+ 5304 113
= 5305 8
+ 54 5304
+ 5307 956
= 5308 372
imp 5306 5309
imp 942 5310
all 5311
all 5312
all 5313
spec 971 5262 972
spec 5314 1018 5315
spec 5300 57 5316
spec 5288 5009 5317
spec 5277 0 5318
mp 923 5319 978
+ 1055 749
= 5321 5008
+ 1067 769
= 5323 5017
+ 61 1067
+ 5325 776
= 5326 5082
imp 5324 5327
imp 850 5328
+ 1080 788
= 5330 8
+ 61 1080
+ 5332 795
= 5333 865
imp 5331 5334
imp 850 5335
all 5336
+ 1094 806
= 5338 8
+ 61 1094
+ 5340 809
= 5341 372
imp 5339 5342
imp 870 5343
all 5344
all 5345
+ 5303 113
= 5347 8
+ 61 5303
+ 5349 810
= 5350 372
imp 5348 5351
imp 870 5352
all 5353
all 5354
all 5355
spec 899 1055 912
spec 5356 749 5357
spec 5346 57 5358
spec 5337 5008 5359
spec 5329 8 5360
mp 850 5361 918
+ 748 748
= 5363 5007
+ 768 768
= 5365 5016
+ 1123 862
= 5367 5124
imp 5366 5368
imp 923 5369
+ 787 787
= 5371 8
+ 1132 873
= 5373 865
imp 5372 5374
imp 923 5375
all 5376
+ 805 805
= 5378 8
+ 1140 883
= 5380 372
imp 5379 5381
imp 942 5382
all 5383
all 5384
+ 5302 113
= 5386 8
+ 54 5302
+ 5388 956
= 5389 372
imp 5387 5390
imp 942 5391
all 5392
all 5393
all 5394
spec 971 748 972
spec 5395 748 5396
spec 5385 57 5397
spec 5377 5007 5398
spec 5370 20 5399
mp 923 5400 978
+ 747 747
= 5402 5006
+ 767 767
= 5404 5015
+ 935 935
= 5406 5166
imp 5405 5407
imp 745 5408
+ 786 786
= 5410 8
+ 945 945
= 5412 779
imp 5411 5413
imp 745 5414
all 5415
+ 804 804
= 5417 8
+ 955 955
= 5419 372
imp 5418 5420
imp 784 5421
all 5422
all 5423
+ 5301 113
= 5425 8
+ 54 5301
+ 5427 810
= 5428 372
imp 5426 5429
imp 784 5430
all 5431
all 5432
all 5433
spec 826 747 839
spec 5434 747 5435
spec 5424 1 5436
spec 5416 5006 5437
spec 5409 113 5438
mp 745 5439 845
+ 980 980
= 5441 5204
imp 2412 5442
imp 745 5443
= 5441 779
imp 2418 5445
imp 745 5446
all 5447
= 5441 372
imp 2418 5449
imp 784 5450
all 5451
all 5452
spec 1213 57 1214
spec 5453 1 5454
spec 5448 2302 5455
spec 5444 128 5456
mp 745 5457 845
mp 2412 5458 2441
mp 5403 5440 5459
mp 5364 5401 5460
mp 5322 5362 5461
mp 5267 5320 5462
= 4618 5264
= 9 5263
+ 736 5268
= 160 5466
= 535 0
+ 5466 0
= 4667 5469
imp 5468 5470
imp 5467 5471
= 3639 0
= 4684 11
imp 5473 5474
imp 1025 5475
all 5476
spec 1037 4618 1038
spec 5477 5263 5478
spec 5472 5264 5479
+ 54 1226
+ 54 3810
+ 5481 5482
+ 1226 3810
= 5484 5262
+ 355 1067
+ 723 3570
+ 5486 5487
= 5488 5268
+ 54 5486
+ 54 5487
+ 5490 5491
= 5492 5272
imp 5489 5493
imp 745 5494
+ 731 1080
+ 724 3579
+ 5496 5497
= 5498 8
+ 54 5496
+ 54 5497
+ 5500 5501
= 5502 779
imp 5499 5503
imp 745 5504
all 5505
+ 746 1094
+ 766 3675
+ 750 5508
+ 5507 5509
= 5510 8
+ 54 5507
+ 54 5509
+ 5512 5513
= 5514 372
imp 5511 5515
imp 784 5516
all 5517
all 5518
+ 766 5303
+ 5520 113
= 5521 8
+ 54 5520
+ 5523 810
= 5524 372
imp 5522 5525
imp 784 5526
all 5527
all 5528
all 5529
spec 826 1226 839
spec 5530 3810 5531
spec 5519 1 5532
spec 5506 5262 5533
spec 5495 0 5534
mp 745 5535 845
+ 1055 3562
= 5537 1055
+ 1067 3570
= 5539 1067
+ 1073 3573
= 5541 5325
imp 5540 5542
imp 923 5543
+ 1080 3579
= 5545 8
+ 1086 3582
= 5547 865
imp 5546 5548
imp 923 5549
all 5550
+ 1094 5508
= 5552 8
+ 61 5508
+ 1097 5554
= 5555 372
imp 5553 5556
imp 942 5557
all 5558
all 5559
+ 54 5303
+ 5561 956
= 5562 372
imp 5348 5563
imp 942 5564
all 5565
all 5566
all 5567
spec 971 1055 972
spec 5568 3562 5569
spec 5560 57 5570
spec 5551 1055 5571
spec 5544 8 5572
mp 923 5573 978
= 1121 768
+ 1123 3607
= 5576 1123
imp 5575 5577
imp 745 5578
+ 1132 3613
= 5580 779
imp 1131 5581
imp 745 5582
all 5583
+ 805 3675
= 5585 8
+ 54 3675
+ 1140 5587
= 5588 372
imp 5586 5589
imp 784 5590
all 5591
all 5592
+ 5388 810
= 5594 372
imp 5387 5595
imp 784 5596
all 5597
all 5598
all 5599
spec 826 748 839
spec 5600 1057 5601
spec 5593 1 5602
spec 5584 748 5603
spec 5579 20 5604
mp 745 5605 845
= 1163 767
= 1166 935
imp 5607 5608
imp 745 5609
= 1174 779
imp 1172 5611
imp 745 5612
all 5613
+ 804 3674
= 5615 8
+ 955 3757
= 5617 372
imp 5616 5618
imp 784 5619
all 5620
all 5621
spec 5434 1056 5435
spec 5622 1 5623
spec 5614 747 5624
spec 5610 113 5625
mp 745 5626 845
spec 1197 128 1217
mp 745 5628 845
mp 850 5629 918
mp 1157 5627 5630
mp 1114 5606 5631
mp 5538 5574 5632
mp 5485 5536 5633
= 8 5482
= 57 5481
+ 736 5486
= 57 5637
+ 5637 0
= 1044 5639
imp 281 5640
imp 5638 5641
spec 1237 5481 1244
spec 5642 5482 5643
spec 1251 1226 1253
= 57 1055
spec 1257 1055 1263
= 57 748
spec 1267 748 1273
= 57 747
spec 1277 747 1283
= 57 1278
imp 1248 5652
+ 785 0
= 8 5654
imp 105 5655
all 5656
spec 360 128 591
spec 5657 57 5658
spec 5653 57 5659
mp 1275 5660 1286
mp 5650 5651 5661
mp 5648 5649 5662
mp 5646 5647 5663
mp 1227 5645 5664
mp 5636 5644 5665
+ 736 5487
= 0 5667
= 5667 0
+ 1 3810
+ 1 5487
= 5671 5
= 5487 0
+ 20 3570
= 5674 28
= 3570 0
+ 1 1069
= 5677 5
= 1069 0
+ 1 1068
= 5680 5
= 1068 0
= 1068 2
spec 55 128 591
refl 1056
law 5685
subst 5683 746 1 5684 5686
subst 5682 744 1 1309 5687
refl 1311
law 5689
subst 5681 1056 1 5688 5690
+ 0 1068
= 1069 5692
refl 1057
law 5694
subst 5693 731 1 1315 5695
subst 5679 1311 744 5691 5696
subst 5679 744 1 1309 5697
refl 3818
law 5699
subst 5678 1057 1 5698 5700
+ 0 1069
= 3570 5702
refl 3562
law 5704
subst 5703 355 1 1325 5705
subst 5676 3818 744 5701 5706
subst 5676 744 1 1309 5707
refl 3814
law 5709
subst 5675 3562 1 5708 5710
+ 0 3570
= 5487 5712
refl 3810
law 5714
subst 5713 722 8 1336 5715
subst 5673 3814 1301 5711 5716
subst 5673 1301 8 1303 5717
refl 5670
law 5719
subst 5672 3810 8 5718 5720
+ 0 5487
= 5667 5722
refl 5482
law 5724
subst 5723 54 1 1347 5725
subst 5669 5670 1295 5721 5726
subst 5669 1295 8 1296 5727
subst 5668 5482 8 5728 5725
mp 5635 5666 5729
subst 1045 5483 5263 5634 5730
subst 1042 1043 5263 5731 1356
mp 5465 5480 5732
+ 54 1018
+ 736 3562
+ 61 5735
+ 5734 5736
+ 1018 5735
= 5738 1018
+ 355 3570
+ 5269 5740
= 5741 5269
+ 54 5269
+ 61 5740
+ 5743 5744
= 5745 5273
imp 5742 5746
imp 923 5747
+ 731 3579
+ 5279 5749
= 5750 8
+ 54 5279
+ 61 5749
+ 5752 5753
= 5754 865
imp 5751 5755
imp 923 5756
all 5757
+ 746 5508
+ 5290 5759
= 5760 8
+ 54 5290
+ 61 5759
+ 5762 5763
= 5764 372
imp 5761 5765
imp 942 5766
all 5767
all 5768
+ 789 5302
+ 766 5770
+ 5771 113
= 5772 8
+ 54 5771
+ 5774 956
= 5775 372
imp 5773 5776
imp 942 5777
all 5778
all 5779
all 5780
spec 971 1018 972
spec 5781 5735 5782
spec 5769 57 5783
spec 5758 1018 5784
spec 5748 0 5785
mp 923 5786 978
= 3571 769
+ 776 3866
= 5789 776
imp 5788 5790
imp 745 5791
+ 795 3876
= 5793 779
imp 3581 5794
imp 745 5795
all 5796
+ 806 5508
= 5798 8
+ 54 5508
+ 809 5800
= 5801 372
imp 5799 5802
imp 784 5803
all 5804
all 5805
+ 5770 113
= 5807 8
+ 54 5770
+ 5809 810
= 5810 372
imp 5808 5811
imp 784 5812
all 5813
all 5814
all 5815
spec 826 749 839
spec 5816 3562 5817
spec 5806 1 5818
spec 5797 749 5819
spec 5792 8 5820
mp 745 5821 845
= 3608 862
imp 5575 5823
imp 850 5824
= 3614 865
imp 1131 5826
imp 850 5827
all 5828
+ 883 5587
= 5830 372
imp 5586 5831
imp 870 5832
all 5833
all 5834
+ 61 5302
+ 5836 810
= 5837 372
imp 5387 5838
imp 870 5839
all 5840
all 5841
all 5842
spec 899 748 912
spec 5843 1057 5844
spec 5835 57 5845
spec 5829 748 5846
spec 5825 20 5847
mp 850 5848 918
mp 1114 5849 5631
mp 3564 5822 5850
mp 5739 5787 5851
= 0 5736
= 3343 5734
+ 736 5269
= 534 5855
+ 5855 0
= 535 5857
imp 105 5858
imp 5856 5859
= 4491 8
+ 4491 20
= 5862 11
imp 281 5863
imp 5861 5864
all 5865
all 5866
spec 351 3343 591
spec 5867 0 5868
spec 3643 5734 5869
spec 5860 5736 5870
= 534 0
+ 54 1292
+ 5873 5481
+ 1292 1226
= 5875 1018
+ 355 1070
+ 5877 5486
= 5878 5269
+ 54 5877
+ 5880 5490
= 5881 5743
imp 5879 5882
imp 745 5883
+ 731 1083
+ 5885 5496
= 5886 8
+ 54 5885
+ 5888 5500
= 5889 779
imp 5887 5890
imp 745 5891
all 5892
+ 746 3676
+ 5894 5507
= 5895 8
+ 54 5894
+ 5897 5512
= 5898 372
imp 5896 5899
imp 784 5900
all 5901
all 5902
+ 5057 1
+ 803 5904
+ 789 5905
+ 766 5906
+ 5907 113
= 5908 8
+ 54 5907
+ 5910 810
= 5911 372
imp 5909 5912
imp 784 5913
all 5914
all 5915
all 5916
spec 826 1292 839
spec 5917 1226 5918
spec 5903 1 5919
spec 5893 1018 5920
spec 5884 0 5921
mp 745 5922 845
= 3659 769
= 3661 776
imp 5924 5925
imp 745 5926
= 3668 779
imp 3667 5928
imp 745 5929
all 5930
+ 3676 1094
= 5932 8
+ 3679 1097
= 5934 372
imp 5933 5935
imp 784 5936
all 5937
all 5938
+ 5906 113
= 5940 8
+ 54 5906
+ 5942 810
= 5943 372
imp 5941 5944
imp 784 5945
all 5946
all 5947
all 5948
spec 826 1058 839
spec 5949 1055 5950
spec 5939 1 5951
spec 5931 749 5952
spec 5927 8 5953
mp 745 5954 845
= 3701 768
= 3703 862
imp 5956 5957
imp 850 5958
= 3710 865
imp 3709 5960
imp 850 5961
all 5962
+ 3675 805
= 5964 8
+ 3718 1140
= 5966 372
imp 5965 5967
imp 870 5968
all 5969
all 5970
+ 5905 113
= 5972 8
+ 61 5905
+ 5974 810
= 5975 372
imp 5973 5976
imp 870 5977
all 5978
all 5979
all 5980
spec 899 1057 912
spec 5981 748 5982
spec 5971 57 5983
spec 5963 748 5984
spec 5959 20 5985
mp 850 5986 918
= 3740 767
= 3742 935
imp 5988 5989
imp 745 5990
= 3749 779
imp 3748 5992
imp 745 5993
all 5994
+ 3674 804
= 5996 8
+ 3757 955
= 5998 372
imp 5997 5999
imp 784 6000
all 6001
all 6002
+ 5904 113
= 6004 8
+ 54 5904
+ 6006 810
= 6007 372
imp 6005 6008
imp 784 6009
all 6010
all 6011
all 6012
spec 826 1056 839
spec 6013 747 6014
spec 6003 1 6015
spec 5995 747 6016
spec 5991 113 6017
mp 745 6018 845
spec 3774 128 3787
mp 745 6020 845
mp 923 6021 978
mp 3735 6019 6022
mp 3696 5987 6023
mp 3654 5955 6024
mp 5876 5923 6025
= 20 5873
+ 736 5877
= 113 6028
+ 6028 0
= 534 6030
imp 1248 6031
imp 6029 6032
= 528 11
imp 1248 6034
imp 2706 6035
all 6036
spec 3200 57 3201
spec 6037 5873 6038
spec 6033 5481 6039
= 0 6028
= 6028 0
+ 1 1292
+ 1 5877
= 6044 5
= 5877 0
+ 1 1070
= 6047 5
= 1070 0
+ 113 1069
= 6050 114
refl 1305
law 6052
subst 6051 1057 1 5698 6053
= 1070 5702
refl 1058
law 6056
subst 6055 723 20 1655 6057
subst 6049 1305 1645 6054 6058
subst 6049 1645 20 1647 6059
refl 1298
law 6061
subst 6048 1058 20 6060 6062
+ 0 1070
= 5877 6064
refl 1292
law 6066
subst 6065 736 1 1614 6067
subst 6046 1298 1635 6063 6068
subst 6046 1635 20 1636 6069
refl 6043
law 6071
subst 6045 1292 20 6070 6072
+ 0 5877
= 6028 6074
refl 5873
law 6076
subst 6075 54 1 1347 6077
subst 6042 6043 1635 6073 6078
subst 6042 1635 20 1636 6079
subst 6041 5873 20 6080 6077
mp 6027 6040 6081
mp 5636 6082 5665
subst 5872 5874 5734 6026 6083
mp 5854 5871 6084
+ 722 5740
= 0 6086
= 6086 0
+ 0 5735
+ 8 5740
= 6090 11
= 5740 0
+ 1 3562
+ 1 3570
= 6094 5
refl 6093
law 6096
subst 6095 3562 1 5708 6097
= 5740 5712
refl 5735
law 6100
subst 6099 736 1 1614 6101
subst 6092 6093 744 6098 6102
subst 6092 744 1 1309 6103
refl 6089
law 6105
subst 6091 5735 1 6104 6106
+ 0 5740
= 6086 6108
refl 5736
law 6110
subst 6109 61 0 2774 6111
subst 6088 6089 2 6107 6112
subst 6088 2 0 2754 6113
subst 6087 5736 0 6114 6111
mp 5853 6085 6115
subst 5468 5737 5264 5852 6116
mp 5464 5733 6117
subst 5261 5265 5010 5463 6118
mp 5237 5260 6119
+ 736 5019
= 0 6121
= 6121 0
+ 1 128
spec 6 128 591
+ 1 1552
+ 1 5019
= 6127 5
= 5019 0
+ 1 1381
= 6130 5
= 1381 0
+ 1 1380
= 6133 5
= 1380 0
+ 1 771
= 6136 5
= 771 0
+ 128 1
add0 128
law 6140
= 771 2
spec 62 128 591
refl 751
law 6144
subst 6142 750 128 6143 6145
subst 6138 6139 128 6141 6146
refl 1587
law 6148
subst 6137 751 128 6147 6149
+ 0 771
= 1380 6151
refl 1368
law 6153
subst 6152 731 1 1315 6154
subst 6135 1587 6124 6150 6155
subst 6135 6124 128 6125 6156
refl 1583
law 6158
subst 6134 1368 128 6157 6159
+ 0 1380
= 1381 6161
refl 1369
law 6163
subst 6162 355 1 1325 6164
subst 6132 1583 6124 6160 6165
subst 6132 6124 128 6125 6166
refl 1579
law 6168
subst 6131 1369 128 6167 6169
+ 0 1381
= 5019 6171
refl 1552
law 6173
subst 6172 736 1 1614 6174
subst 6129 1579 6124 6170 6175
subst 6129 6124 128 6125 6176
refl 6126
law 6178
subst 6128 1552 128 6177 6179
+ 0 5019
= 6121 6181
refl 5011
law 6183
subst 6182 54 1 1347 6184
subst 6123 6126 6124 6180 6185
subst 6123 6124 128 6125 6186
subst 6122 5011 128 6187 6184
mp 5236 6120 6188
subst 5005 5012 4740 5235 6189
mp 4979 5004 6190
+ 736 4749
= 0 6192
= 6192 0
+ 1 1632
+ 1 4749
= 6196 5
= 4749 0
+ 1 1383
= 6199 5
= 1383 0
+ 1 1382
= 6202 5
= 1382 0
+ 128 1068
= 6205 129
refl 1649
law 6207
subst 6206 1056 1 5688 6208
= 1382 5692
refl 1370
law 6211
subst 6210 724 113 1594 6212
subst 6204 1649 1590 6209 6213
subst 6204 1590 113 1592 6214
refl 1642
law 6216
subst 6203 1370 113 6215 6217
+ 0 1382
= 1383 6219
refl 1371
law 6221
subst 6220 355 1 1325 6222
subst 6201 1642 1531 6218 6223
subst 6201 1531 113 1577 6224
refl 1638
law 6226
subst 6200 1371 113 6225 6227
+ 0 1383
= 4749 6229
refl 1632
law 6231
subst 6230 736 1 1614 6232
subst 6198 1638 1531 6228 6233
subst 6198 1531 113 1577 6234
refl 6195
law 6236
subst 6197 1632 113 6235 6237
+ 0 4749
= 6192 6239
refl 4741
law 6241
subst 6240 54 1 1347 6242
subst 6194 6195 1531 6238 6243
subst 6194 1531 113 1577 6244
subst 6193 4741 113 6245 6242
mp 4978 6191 6246
subst 4736 4742 4734 4977 6247
refl 4720
law 6249
subst 4735 4720 4734 6248 6250
+ 736 4732
+ 61 6252
+ 6253 5482
+ 6252 3810
= 6255 4733
+ 355 4752
+ 6257 5487
= 6258 4753
+ 61 6257
+ 6260 5491
= 6261 4758
imp 6259 6262
imp 850 6263
+ 770 4762
+ 750 6265
+ 731 6266
+ 6267 5497
= 6268 8
+ 61 6267
+ 6270 5501
= 6271 865
imp 6269 6272
imp 850 6273
all 6274
+ 789 4776
+ 770 6276
+ 746 6277
+ 6278 5509
= 6279 8
+ 61 6278
+ 6281 5513
= 6282 372
imp 6280 6283
imp 870 6284
all 6285
all 6286
+ 1407 4792
+ 789 6288
+ 766 6289
+ 6290 113
= 6291 8
+ 61 6290
+ 6293 810
= 6294 372
imp 6292 6295
imp 870 6296
all 6297
all 6298
all 6299
spec 899 6252 912
spec 6300 3810 6301
spec 6287 57 6302
spec 6275 4733 6303
spec 6264 0 6304
mp 850 6305 918
+ 4732 3562
= 6307 4732
+ 4752 3570
= 6309 4752
+ 54 4752
+ 6311 3573
= 6312 4818
imp 6310 6313
imp 923 6314
+ 6266 3579
= 6316 8
+ 54 6266
+ 6318 3582
= 6319 865
imp 6317 6320
imp 923 6321
all 6322
+ 6277 5508
= 6324 8
+ 54 6277
+ 6326 5554
= 6327 372
imp 6325 6328
imp 942 6329
all 6330
all 6331
+ 6289 113
= 6333 8
+ 54 6289
+ 6335 956
= 6336 372
imp 6334 6337
imp 942 6338
all 6339
all 6340
all 6341
spec 971 4732 972
spec 6342 3562 6343
spec 6332 57 6344
spec 6323 4732 6345
spec 6315 8 6346
mp 923 6347 978
+ 4731 1057
= 6349 4731
+ 4751 1069
= 6351 4751
+ 4861 3607
= 6353 4861
imp 6352 6354
imp 850 6355
+ 6265 1082
= 6357 8
+ 61 6265
+ 6359 3613
= 6360 865
imp 6358 6361
imp 850 6362
all 6363
+ 6276 3675
= 6365 8
+ 61 6276
+ 6367 5587
= 6368 372
imp 6366 6369
imp 870 6370
all 6371
all 6372
+ 6288 113
= 6374 8
+ 61 6288
+ 6376 810
= 6377 372
imp 6375 6378
imp 870 6379
all 6380
all 6381
all 6382
spec 899 4731 912
spec 6383 1057 6384
spec 6373 57 6385
spec 6364 4731 6386
spec 6356 20 6387
mp 850 6388 918
+ 4904 1165
= 6390 4904
imp 4901 6391
imp 850 6392
+ 61 4762
+ 6394 1173
= 6395 865
imp 4909 6396
imp 850 6397
all 6398
+ 61 4776
+ 6400 3757
= 6401 372
imp 4917 6402
imp 870 6403
all 6404
all 6405
+ 61 4792
+ 6407 810
= 6408 372
imp 4926 6409
imp 870 6410
all 6411
all 6412
all 6413
spec 899 4730 912
spec 6414 1056 6415
spec 6406 57 6416
spec 6399 4730 6417
spec 6393 113 6418
mp 850 6419 918
mp 4899 6420 4973
mp 6350 6389 6421
mp 6308 6348 6422
mp 6256 6306 6423
= 4721 6253
+ 722 6257
= 4657 6426
+ 6426 0
= 4728 6428
imp 281 6429
imp 6427 6430
= 4682 8
+ 4682 113
= 6433 11
imp 1233 6434
imp 6432 6435
all 6436
= 4705 8
+ 4705 20
= 6439 11
imp 281 6440
imp 6438 6441
all 6442
all 6443
spec 351 4721 591
spec 6444 8 6445
spec 6437 6253 6446
spec 6431 5482 6447
= 4657 0
+ 57 4665
+ 57 4656
= 6451 0
+ 736 757
+ 61 6453
+ 5481 6454
+ 1226 6453
= 6456 6252
+ 355 3862
+ 5486 6458
= 6459 6257
+ 61 6458
+ 5490 6461
= 6462 6260
imp 6460 6463
imp 923 6464
+ 731 3872
+ 5496 6466
= 6467 8
+ 61 6466
+ 5500 6469
= 6470 865
imp 6468 6471
imp 923 6472
all 6473
+ 746 3884
+ 5507 6475
= 6476 8
+ 61 6475
+ 5512 6478
= 6479 372
imp 6477 6480
imp 942 6481
all 6482
all 6483
+ 5523 956
= 6485 372
imp 5522 6486
imp 942 6487
all 6488
all 6489
all 6490
spec 971 1226 972
spec 6491 6453 6492
spec 6484 57 6493
spec 6474 6252 6494
spec 6465 0 6495
mp 923 6496 978
+ 1055 757
= 6498 4732
+ 1067 3862
= 6500 4752
+ 54 3862
+ 1073 6502
= 6503 6311
imp 6501 6504
imp 745 6505
+ 1080 3872
= 6507 8
+ 54 3872
+ 1086 6509
= 6510 779
imp 6508 6511
imp 745 6512
all 6513
+ 1094 3884
= 6515 8
+ 54 3884
+ 1097 6517
= 6518 372
imp 6516 6519
imp 784 6520
all 6521
all 6522
+ 5561 810
= 6524 372
imp 5348 6525
imp 784 6526
all 6527
all 6528
all 6529
spec 826 1055 839
spec 6530 757 6531
spec 6523 1 6532
spec 6514 4732 6533
spec 6506 8 6534
mp 745 6535 845
+ 748 756
= 6537 4731
+ 768 2935
= 6539 4751
+ 1123 2938
= 6541 4861
imp 6540 6542
imp 923 6543
+ 787 2945
= 6545 8
+ 1132 2948
= 6547 865
imp 6546 6548
imp 923 6549
all 6550
+ 805 3883
= 6552 8
+ 1140 3926
= 6554 372
imp 6553 6555
imp 942 6556
all 6557
all 6558
spec 5395 756 5396
spec 6559 57 6560
spec 6551 4731 6561
spec 6544 20 6562
mp 923 6563 978
= 2378 4730
= 2386 4745
+ 935 2980
= 6567 4904
imp 6566 6568
imp 923 6569
+ 786 1715
= 6571 8
+ 945 2989
= 6573 865
imp 6572 6574
imp 923 6575
all 6576
+ 804 1727
= 6578 8
+ 955 3955
= 6580 372
imp 6579 6581
imp 942 6582
all 6583
all 6584
+ 5427 956
= 6586 372
imp 5426 6587
imp 942 6588
all 6589
all 6590
all 6591
spec 971 747 972
spec 6592 755 6593
spec 6585 57 6594
spec 6577 4730 6595
spec 6570 113 6596
mp 923 6597 978
spec 2417 128 2430
mp 923 6599 978
mp 2412 6600 2441
mp 6565 6598 6601
mp 6538 6564 6602
mp 6499 6536 6603
mp 6457 6497 6604
= 4665 6454
= 4656 0
= 6451 5639
imp 6607 6608
imp 5638 6609
= 4681 0
+ 57 4681
= 6612 11
imp 6611 6613
imp 1232 6614
all 6615
spec 1242 4665 1243
spec 6616 5481 6617
spec 6610 6454 6618
mp 5636 6619 5665
+ 54 6453
+ 6621 5736
+ 6453 5735
= 6623 6453
+ 6458 5740
= 6625 6458
+ 54 6458
+ 6627 5744
= 6628 6461
imp 6626 6629
imp 923 6630
+ 6466 5749
= 6632 8
+ 54 6466
+ 6634 5753
= 6635 865
imp 6633 6636
imp 923 6637
all 6638
+ 6475 5759
= 6640 8
+ 54 6475
+ 6642 5763
= 6643 372
imp 6641 6644
imp 942 6645
all 6646
all 6647
+ 4791 57
+ 1407 6649
+ 789 6650
+ 766 6651
+ 6652 113
= 6653 8
+ 54 6652
+ 6655 956
= 6656 372
imp 6654 6657
imp 942 6658
all 6659
all 6660
all 6661
spec 971 6453 972
spec 6662 5735 6663
spec 6648 57 6664
spec 6639 6453 6665
spec 6631 0 6666
mp 923 6667 978
= 3863 3862
+ 6502 3866
= 6670 6502
imp 6669 6671
imp 745 6672
+ 6509 3876
= 6674 779
imp 3874 6675
imp 745 6676
all 6677
+ 3884 5508
= 6679 8
+ 6517 5800
= 6681 372
imp 6680 6682
imp 784 6683
all 6684
all 6685
+ 6651 113
= 6687 8
+ 54 6651
+ 6689 810
= 6690 372
imp 6688 6691
imp 784 6692
all 6693
all 6694
all 6695
spec 826 757 839
spec 6696 3562 6697
spec 6686 1 6698
spec 6678 757 6699
spec 6673 8 6700
mp 745 6701 845
= 3909 2935
= 3911 2938
imp 6703 6704
imp 850 6705
= 3918 865
imp 3917 6707
imp 850 6708
all 6709
+ 3883 3675
= 6711 8
+ 3926 5587
= 6713 372
imp 6712 6714
imp 870 6715
all 6716
all 6717
+ 6650 113
= 6719 8
+ 61 6650
+ 6721 810
= 6722 372
imp 6720 6723
imp 870 6724
all 6725
all 6726
all 6727
spec 899 756 912
spec 6728 1057 6729
spec 6718 57 6730
spec 6710 756 6731
spec 6706 20 6732
mp 850 6733 918
= 1797 1704
= 3944 2980
imp 6735 6736
imp 850 6737
= 3949 865
imp 1806 6739
imp 850 6740
all 6741
+ 1727 3674
= 6743 8
+ 3955 3757
= 6745 372
imp 6744 6746
imp 870 6747
all 6748
all 6749
+ 6649 113
= 6751 8
+ 61 6649
+ 6753 810
= 6754 372
imp 6752 6755
imp 870 6756
all 6757
all 6758
all 6759
spec 899 755 912
spec 6760 1056 6761
spec 6750 57 6762
spec 6742 755 6763
spec 6738 113 6764
mp 850 6765 918
spec 1833 128 1853
mp 850 6767 918
mp 850 6768 918
mp 1791 6766 6769
mp 3904 6734 6770
mp 3856 6702 6771
mp 6624 6668 6772
= 4664 6621
+ 736 6458
= 4655 6775
+ 6775 0
= 4656 6777
imp 105 6778
imp 6776 6779
= 4680 8
= 4681 11
imp 281 6782
imp 6781 6783
all 6784
= 4703 8
+ 4703 20
= 6787 11
imp 281 6788
imp 6786 6789
all 6790
all 6791
spec 351 4664 591
spec 6792 0 6793
spec 6785 6621 6794
spec 6780 5736 6795
= 4655 0
+ 736 753
+ 54 6798
+ 6799 5734
+ 6798 1018
= 6801 6453
+ 355 773
+ 6803 5269
= 6804 6458
+ 54 6803
+ 6806 5743
= 6807 6627
imp 6805 6808
imp 745 6809
+ 731 792
+ 6811 5279
= 6812 8
+ 54 6811
+ 6814 5752
= 6815 779
imp 6813 6816
imp 745 6817
all 6818
+ 766 4111
+ 746 6820
+ 6821 5290
= 6822 8
+ 54 6821
+ 6824 5762
= 6825 372
imp 6823 6826
imp 784 6827
all 6828
all 6829
+ 4791 1
+ 1407 6831
+ 785 6832
+ 766 6833
+ 6834 113
= 6835 8
+ 54 6834
+ 6837 810
= 6838 372
imp 6836 6839
imp 784 6840
all 6841
all 6842
all 6843
spec 826 6798 839
spec 6844 1018 6845
spec 6830 1 6846
spec 6819 6453 6847
spec 6810 0 6848
mp 745 6849 845
+ 753 749
= 6851 757
+ 773 769
= 6853 3862
+ 777 776
= 6855 6502
imp 6854 6856
imp 745 6857
+ 792 788
= 6859 8
+ 796 795
= 6861 779
imp 6860 6862
imp 745 6863
all 6864
+ 6820 806
= 6866 8
+ 54 6820
+ 6868 809
= 6869 372
imp 6867 6870
imp 784 6871
all 6872
all 6873
+ 6833 113
= 6875 8
+ 54 6833
+ 6877 810
= 6878 372
imp 6876 6879
imp 784 6880
all 6881
all 6882
all 6883
spec 826 753 839
spec 6884 749 6885
spec 6874 1 6886
spec 6865 757 6887
spec 6858 8 6888
mp 745 6889 845
+ 752 748
= 6891 756
+ 772 768
= 6893 2935
+ 863 862
= 6895 2938
imp 6894 6896
imp 923 6897
+ 791 787
= 6899 8
+ 874 873
= 6901 865
imp 6900 6902
imp 923 6903
all 6904
+ 4111 805
= 6906 8
+ 54 4111
+ 6908 883
= 6909 372
imp 6907 6910
imp 942 6911
all 6912
all 6913
+ 6832 113
= 6915 8
+ 54 6832
+ 6917 956
= 6918 372
imp 6916 6919
imp 942 6920
all 6921
all 6922
all 6923
spec 971 752 972
spec 6924 748 6925
spec 6914 57 6926
spec 6905 756 6927
spec 6898 20 6928
mp 923 6929 978
+ 751 747
= 6931 755
+ 771 767
= 6933 1704
+ 936 935
= 6935 2980
imp 6934 6936
imp 850 6937
+ 790 786
= 6939 8
+ 946 945
= 6941 865
imp 6940 6942
imp 850 6943
all 6944
+ 1408 804
= 6946 8
+ 4183 955
= 6948 372
imp 6947 6949
imp 870 6950
all 6951
all 6952
+ 6831 113
= 6954 8
+ 61 6831
+ 6956 810
= 6957 372
imp 6955 6958
imp 870 6959
all 6960
all 6961
all 6962
spec 899 751 912
spec 6963 747 6964
spec 6953 57 6965
spec 6945 755 6966
spec 6938 113 6967
mp 850 6968 918
+ 981 980
= 6970 983
imp 923 6971
imp 850 6972
= 6970 865
imp 3775 6974
imp 850 6975
all 6976
= 6970 372
imp 3775 6978
imp 870 6979
all 6980
all 6981
spec 1539 57 1540
spec 6982 57 6983
spec 6977 57 6984
spec 6973 128 6985
mp 850 6986 918
mp 923 6987 978
mp 6932 6969 6988
mp 6892 6930 6989
mp 6852 6890 6990
mp 6802 6850 6991
= 4663 6799
+ 736 6803
= 4654 6994
+ 6994 0
= 4655 6996
imp 5872 6997
imp 6995 6998
= 4679 8
= 528 0
= 4680 11
imp 7001 7002
imp 7000 7003
all 7004
= 4702 8
+ 4702 20
= 7007 11
imp 281 7008
imp 7006 7009
all 7010
all 7011
spec 351 4663 591
spec 7012 3343 7013
spec 7005 6799 7014
spec 6999 5734 7015
= 4654 0
+ 4741 5011
+ 1632 1552
= 7019 6798
+ 4749 5019
= 7021 6803
+ 4756 5023
= 7023 6806
imp 7022 7024
imp 745 7025
+ 4766 5032
= 7027 8
+ 4770 5036
= 7029 779
imp 7028 7030
imp 745 7031
all 7032
+ 4780 5046
= 7034 8
+ 4784 5050
= 7036 372
imp 7035 7037
imp 784 7038
all 7039
all 7040
+ 1407 5904
+ 785 7042
+ 766 7043
+ 7044 113
= 7045 8
+ 54 7044
+ 7047 810
= 7048 372
imp 7046 7049
imp 784 7050
all 7051
all 7052
all 7053
spec 826 1632 839
spec 7054 1552 7055
spec 7041 1 7056
spec 7033 6798 7057
spec 7026 0 7058
mp 745 7059 845
+ 1371 1369
= 7061 753
+ 1383 1381
= 7063 773
+ 1387 1386
= 7065 777
imp 7064 7066
imp 745 7067
+ 1396 1394
= 7069 8
+ 1400 1399
= 7071 779
imp 7070 7072
imp 745 7073
all 7074
+ 4318 1410
= 7076 8
+ 4321 1413
= 7078 372
imp 7077 7079
imp 784 7080
all 7081
all 7082
+ 7043 113
= 7084 8
+ 54 7043
+ 7086 810
= 7087 372
imp 7085 7088
imp 784 7089
all 7090
all 7091
all 7092
spec 826 1371 839
spec 7093 1369 7094
spec 7083 1 7095
spec 7075 753 7096
spec 7068 8 7097
mp 745 7098 845
+ 1370 1368
= 7100 752
+ 1382 1380
= 7102 772
+ 1440 1439
= 7104 863
imp 7103 7105
imp 745 7106
+ 1395 1393
= 7108 8
+ 1449 1448
= 7110 779
imp 7109 7111
imp 745 7112
all 7113
+ 4317 1409
= 7115 8
+ 4353 1458
= 7117 372
imp 7116 7118
imp 784 7119
all 7120
all 7121
+ 7042 113
= 7123 8
+ 54 7042
+ 7125 810
= 7126 372
imp 7124 7127
imp 784 7128
all 7129
all 7130
all 7131
spec 826 1370 839
spec 7132 1368 7133
spec 7122 1 7134
spec 7114 752 7135
spec 7107 20 7136
mp 745 7137 845
+ 1056 751
= 7139 751
+ 1068 771
= 7141 771
+ 1485 1484
= 7143 936
imp 7142 7144
imp 850 7145
+ 1081 790
= 7147 8
+ 1494 1493
= 7149 865
imp 7148 7150
imp 850 7151
all 7152
+ 3674 1408
= 7154 8
+ 4383 1503
= 7156 372
imp 7155 7157
imp 870 7158
all 7159
all 7160
+ 61 5904
+ 7162 810
= 7163 372
imp 6005 7164
imp 870 7165
all 7166
all 7167
all 7168
spec 899 1056 912
spec 7169 751 7170
spec 7161 57 7171
spec 7153 751 7172
spec 7146 113 7173
mp 850 7174 918
+ 1193 981
= 7176 981
imp 745 7177
imp 923 7178
= 7176 865
imp 1521 7180
imp 923 7181
all 7182
= 7176 372
imp 1521 7184
imp 942 7185
all 7186
all 7187
+ 1193 956
= 7189 372
imp 1532 7190
imp 942 7191
all 7192
all 7193
all 7194
spec 971 1 972
spec 7195 1 7196
spec 7188 57 7197
spec 7183 1 7198
spec 7179 128 7199
mp 923 7200 978
mp 745 7201 845
mp 7140 7175 7202
mp 7101 7138 7203
mp 7062 7099 7204
mp 7020 7060 7205
= 128 6192
+ 6192 0
= 4654 7208
imp 3540 7209
imp 7207 7210
= 4679 11
imp 5245 7212
imp 1558 7213
all 7214
spec 1570 128 1571
spec 7215 4741 7216
spec 7211 5011 7217
mp 4978 7218 6246
mp 5236 7219 6188
subst 7017 7018 6799 7206 7220
mp 6993 7016 7221
mp 5854 7222 6084
subst 6797 6800 6621 6992 7223
mp 6774 6796 7224
mp 5853 7225 6115
subst 6607 6622 6454 6773 7226
mp 6606 6620 7227
subst 6452 6455 6253 6605 7228
spec 353 4665 591
subst 6449 6450 6253 7229 7230
mp 6425 6448 7231
mp 5635 7232 5729
subst 4729 6254 4734 6424 7233
subst 4729 4734 4720 6251 7234
mp 4726 4727 7235
intro 7236
mp 4678 4724 7237
+ 4668 0
= 7239 4655
imp 7240 95
all 7241
imp 7242 95
+ 4685 0
= 7244 4680
imp 7245 95
all 7246
imp 7247 95
+ 4680 8
= 4691 7249
imp 7250 95
all 7251
imp 7252 95
imp 657 7253
imp 7248 7254
+ 4993 0
= 7256 4703
imp 7257 95
all 7258
imp 7259 95
+ 4995 0
+ 4703 8
= 7261 7262
imp 7263 95
all 7264
imp 7265 95
imp 109 7266
imp 7260 7267
all 7268
+ 4609 128
+ 238 7270
+ 7271 624
+ 7272 0
= 7273 113
imp 7274 95
all 7275
imp 7276 95
+ 7272 20
+ 7278 0
= 7279 136
imp 7280 95
all 7281
imp 7282 95
imp 109 7283
imp 7277 7284
all 7285
all 7286
spec 145 4719 591
spec 7287 4664 7288
spec 7269 113 7289
spec 7255 0 7290
+ 4667 0
= 7292 4654
imp 7293 95
all 7294
imp 7295 95
+ 4684 0
= 7297 4679
imp 7298 95
all 7299
imp 7300 95
= 538 8
imp 7302 95
all 7303
imp 7304 95
+ 4679 8
= 7244 7306
imp 7307 95
all 7308
imp 7309 95
imp 7305 7310
imp 7301 7311
+ 4992 0
= 7313 4702
imp 7314 95
all 7315
imp 7316 95
+ 5251 0
+ 4702 8
= 7318 7319
imp 7320 95
all 7321
imp 7322 95
imp 109 7323
imp 7317 7324
all 7325
+ 7271 0
= 7327 113
imp 7328 95
all 7329
imp 7330 95
+ 7271 20
+ 7332 0
= 7333 136
imp 7334 95
all 7335
imp 7336 95
imp 109 7337
imp 7331 7338
all 7339
all 7340
spec 145 4718 591
spec 7341 4663 7342
spec 7326 128 7343
spec 7312 3343 7344
+ 535 0
= 7346 237
imp 7347 95
all 7348
imp 7349 95
+ 3639 0
= 7351 8
imp 7352 95
all 7353
imp 7354 95
= 7297 2123
imp 7356 95
all 7357
imp 7358 95
imp 7355 7359
imp 263 7360
spec 2138 4618 2155
spec 7361 128 7362
mp 642 7363 591
imp 5468 7355
spec 111 4618 591
spec 7365 128 7366
mp 4642 7367 591
mp 7350 7364 7368
mp 7296 7345 7369
mp 4646 7370 591
mp 7243 7291 7371
mp 652 7372 591
mp 4674 7238 7373
mp 4662 4666 7374
intro 7375
mp 653 661 7376
intro 7377
intro 7378
intro 7379
gen 7380
gen 7381
gen 7382
gen 7383
gen 7384
spec 4653 237 7385
spec 4641 128 7386
spec 4628 113 7387
spec 4617 20 7388
spec 4606 8 7389
mp 263 7390 591
mp 536 7391 591
mp 542 7392 591
mp 588 591 7393
intro 7394
mp 592 4599 7395
intro 7396
dne 7397
intro 7398
imp 3300 95
all 7400
imp 7401 95
imp 620 7402
= 3299 20
imp 7404 95
all 7405
imp 7406 95
imp 231 7407
all 7408
= 161 3298
imp 7410 95
all 7411
imp 7412 95
imp 7413 95
= 259 8
imp 7415 95
all 7416
imp 7417 95
imp 7418 95
imp 7419 510
+ 0 57
spec 343 8 591
spec 7420 7421 7422
+ 20 3298
s 7424
+ 7425 0
= 7426 7424
imp 7427 95
all 7428
imp 7429 95
+ 8 7421
spec 173 7431 591
+ 9 160
+ 7433 0
= 7434 7424
imp 7435 95
all 7436
imp 7437 95
= 7426 7433
imp 7439 95
all 7440
imp 7441 95
+ 113 3343
s 7443
+ 7444 0
+ 160 258
= 7445 7446
imp 7447 95
all 7448
imp 7449 95
+ 7446 0
= 7451 8
imp 7452 95
all 7453
imp 7454 95
= 7445 8
imp 7456 95
all 7457
imp 7458 95
imp 7455 7459
imp 7450 7460
+ 128 534
s 7462
+ 7463 0
= 7464 20
imp 7465 95
all 7466
imp 7467 95
= 7464 8
imp 7469 95
all 7470
imp 7471 95
imp 109 7472
imp 7468 7473
all 7474
+ 185 9
s 7431
spec 126 7477 591
spec 7475 7476 7478
spec 7461 7431 7479
+ 7477 1
= 7481 7476
spec 7440 1 591
+ 7425 1
= 7484 0
+ 722 2302
+ 61 7486
= 0 7433
= 7433 0
+ 736 57
+ 61 7490
+ 722 57
+ 54 7492
+ 7491 7493
+ 7490 7492
= 7495 7486
+ 61 2308
+ 54 2311
+ 7497 7498
+ 61 2303
= 7499 7500
imp 2368 7501
imp 850 7502
= 2369 8
= 2373 865
imp 7504 7505
imp 850 7506
all 7507
= 2381 372
imp 2379 7509
imp 870 7510
all 7511
all 7512
+ 767 113
= 7514 8
+ 2388 810
= 7516 372
imp 7515 7517
imp 870 7518
all 7519
all 7520
all 7521
spec 899 7490 912
spec 7522 7492 7523
spec 7513 57 7524
spec 7508 7486 7525
spec 7503 0 7526
mp 850 7527 918
spec 2417 8 2430
mp 923 7529 978
mp 2412 7530 2441
mp 7496 7528 7531
= 9 7493
= 185 7491
= 9 2309
+ 2309 0
= 7433 7536
imp 1042 7537
imp 7535 7538
= 160 8
= 7446 11
imp 2449 7541
imp 7540 7542
all 7543
+ 258 20
= 7545 11
imp 281 7546
imp 1025 7547
all 7548
all 7549
spec 351 185 591
spec 7550 9 7551
spec 7544 7491 7552
spec 7539 7493 7553
= 9 0
= 1043 0
+ 54 7490
+ 736 1
+ 61 7558
+ 7557 7559
+ 7490 7558
= 7561 7490
+ 54 2308
+ 61 2478
+ 7563 7564
= 7565 7497
imp 2525 7566
imp 923 7567
= 1154 8
= 2528 865
imp 7569 7570
imp 923 7571
all 7572
= 2533 372
imp 2532 7574
imp 942 7575
all 7576
all 7577
+ 935 956
= 7579 372
imp 7515 7580
imp 942 7581
all 7582
all 7583
all 7584
spec 971 7490 972
spec 7585 7558 7586
spec 7578 57 7587
spec 7573 7490 7588
spec 7568 0 7589
mp 923 7590 978
spec 1197 8 1217
mp 745 7592 845
mp 850 7593 918
mp 7562 7591 7594
= 0 7559
= 57 7557
+ 2476 0
= 1043 7598
imp 105 7599
imp 2578 7600
spec 1242 0 1243
spec 1241 7557 7602
spec 7601 7559 7603
= 57 7490
spec 1251 7490 1253
spec 1257 57 1263
mp 1275 7607 1286
mp 7605 7606 7608
mp 7597 7604 7609
= 0 2479
= 2479 0
+ 0 7558
= 2721 11
= 2478 0
= 2478 2
refl 7558
law 7617
subst 7616 736 1 1614 7618
subst 7615 744 1 1309 7619
refl 7613
law 7621
subst 7614 7558 1 7620 7622
+ 0 2478
= 2479 7624
refl 7559
law 7626
subst 7625 61 0 2774 7627
subst 7612 7613 2 7623 7628
subst 7612 2 0 2754 7629
subst 7611 7559 0 7630 7627
mp 7596 7610 7631
subst 7556 7560 7491 7595 7632
spec 353 0 591
subst 7555 221 7491 7633 7634
mp 7534 7554 7635
+ 722 1
+ 54 7637
+ 7557 7638
+ 7490 7637
= 7640 7492
+ 54 2789
+ 7563 7642
= 7643 7498
imp 2826 7644
imp 745 7645
= 920 8
= 2828 779
imp 7647 7648
imp 745 7649
all 7650
= 1956 372
imp 2832 7652
imp 784 7653
all 7654
all 7655
+ 935 810
= 7657 372
imp 7515 7658
imp 784 7659
all 7660
all 7661
all 7662
spec 826 7490 839
spec 7663 7637 7664
spec 7656 1 7665
spec 7651 7492 7666
spec 7646 0 7667
mp 745 7668 845
spec 986 8 1009
mp 923 7670 978
mp 850 7671 918
mp 7641 7669 7672
= 8 7638
= 1044 7598
imp 281 7675
imp 2578 7676
spec 1237 7557 1244
spec 7677 7638 7678
mp 7597 7679 7609
= 0 2790
= 2790 0
+ 1 7637
= 2878 5
= 2789 0
= 2789 2
refl 7637
law 7687
subst 7686 722 8 1336 7688
subst 7685 1301 8 1303 7689
refl 7683
law 7691
subst 7684 7637 8 7690 7692
+ 0 2789
= 2790 7694
refl 7638
law 7696
subst 7695 54 1 1347 7697
subst 7682 7683 1295 7693 7698
subst 7682 1295 8 1296 7699
subst 7681 7638 8 7700 7697
mp 7674 7680 7701
subst 1045 7639 7493 7673 7702
subst 1042 1043 7493 7703 1356
mp 7533 7636 7704
subst 7489 7494 7487 7532 7705
refl 7476
law 7707
subst 7488 7476 7487 7706 7708
+ 54 7558
+ 7487 7710
+ 7486 7558
= 7712 7486
+ 2303 2478
= 7714 2303
+ 54 2478
+ 7500 7716
= 7717 7500
imp 7715 7718
imp 850 7719
+ 2319 1048
= 7721 8
+ 2374 2635
= 7723 865
imp 7722 7724
imp 850 7725
all 7726
= 4898 8
+ 61 4730
+ 7729 1158
= 7730 372
imp 7728 7731
imp 870 7732
all 7733
all 7734
+ 4745 113
= 7736 8
+ 4904 810
= 7738 372
imp 7737 7739
imp 870 7740
all 7741
all 7742
all 7743
spec 899 7486 912
spec 7744 7558 7745
spec 7735 57 7746
spec 7727 7486 7747
spec 7720 0 7748
mp 850 7749 918
spec 4946 8 4969
mp 850 7751 918
mp 4942 7752 4972
mp 7713 7750 7753
= 1 7710
= 7477 7487
= 7425 2304
+ 2304 0
= 7484 7758
imp 3976 7759
imp 7757 7760
= 7444 8
+ 7444 1
= 7763 11
imp 3976 7764
imp 7762 7765
all 7766
= 7463 8
+ 7463 20
= 7769 11
imp 281 7770
imp 7768 7771
all 7772
all 7773
spec 351 7477 591
spec 7774 1 7775
spec 7767 7487 7776
spec 7761 7710 7777
= 7425 0
+ 57 7431
+ 57 7424
= 7781 0
+ 61 7492
+ 7557 7783
+ 61 2311
+ 7563 7785
= 7786 7500
imp 2368 7787
imp 923 7788
+ 2526 2966
= 7790 865
imp 7504 7791
imp 923 7792
all 7793
+ 926 929
= 7795 372
imp 2379 7796
imp 942 7797
all 7798
all 7799
spec 7585 7492 7586
spec 7800 57 7801
spec 7794 7486 7802
spec 7789 0 7803
mp 923 7804 978
mp 7496 7805 7531
= 7431 7783
= 7424 0
= 7781 7598
imp 7808 7809
imp 2578 7810
= 7443 0
+ 57 7443
= 7813 11
imp 7812 7814
imp 1232 7815
all 7816
spec 1242 7431 1243
spec 7817 7557 7818
spec 7811 7783 7819
mp 7597 7820 7609
+ 7638 7491
+ 7637 7490
= 7823 7492
+ 2789 2308
= 7825 2311
+ 7642 7497
= 7827 7785
imp 7826 7828
imp 923 7829
+ 737 732
= 7831 8
+ 2827 2371
= 7833 865
imp 7832 7834
imp 923 7835
all 7836
= 6931 8
+ 1476 2380
= 7839 372
imp 7838 7840
imp 942 7841
all 7842
all 7843
+ 771 113
= 7845 8
+ 1484 956
= 7847 372
imp 7846 7848
imp 942 7849
all 7850
all 7851
all 7852
spec 971 7637 972
spec 7853 7490 7854
spec 7844 57 7855
spec 7837 7492 7856
spec 7830 0 7857
mp 923 7858 978
spec 6973 8 6985
mp 850 7860 918
mp 923 7861 978
mp 7824 7859 7862
= 7421 7491
= 20 2790
= 3298 0
+ 2790 0
= 7424 7867
imp 7866 7868
imp 7865 7869
= 7443 11
imp 3649 7871
imp 280 7872
all 7873
spec 2711 7421 2712
spec 7874 7638 7875
spec 7870 7491 7876
mp 7674 7877 7701
+ 7559 7557
+ 7558 7490
= 7880 7490
+ 2478 2308
= 7882 2308
+ 7564 7563
= 7884 7497
imp 7883 7885
imp 850 7886
= 3732 8
+ 2527 2526
= 7889 865
imp 7888 7890
imp 850 7891
all 7892
= 3734 8
+ 1477 926
= 7895 372
imp 7894 7896
imp 870 7897
all 7898
all 7899
+ 1068 113
= 7901 8
+ 1485 810
= 7903 372
imp 7902 7904
imp 870 7905
all 7906
all 7907
all 7908
spec 899 7558 912
spec 7909 7490 7910
spec 7900 57 7911
spec 7893 7490 7912
spec 7887 0 7913
mp 850 7914 918
spec 3774 8 3787
mp 745 7916 845
mp 923 7917 978
mp 7881 7915 7918
= 8 2479
+ 2479 0
= 3298 7921
imp 1248 7922
imp 7920 7923
= 3343 11
imp 1248 7925
imp 40 7926
all 7927
spec 351 0 591
spec 350 57 7929
spec 7928 7559 7930
spec 7924 7557 7931
mp 7596 7932 7631
mp 7597 7933 7609
subst 7866 7879 7491 7919 7934
mp 7864 7878 7935
subst 7808 7822 7783 7863 7936
mp 7807 7821 7937
subst 7782 7784 7487 7806 7938
spec 353 7431 591
subst 7779 7780 7487 7939 7940
mp 7756 7778 7941
= 1 7558
spec 4430 7558 4431
spec 4435 1 4436
mp 4443 7945 4449
mp 7943 7944 7946
mp 7755 7942 7947
subst 7485 7711 7487 7754 7948
subst 7485 7487 7476 7709 7949
mp 7482 7483 7950
intro 7951
mp 7442 7480 7952
= 7451 136
imp 7954 95
all 7955
imp 7956 95
imp 7418 7957
imp 303 7958
= 259 128
imp 7960 95
all 7961
imp 7962 95
+ 7545 0
= 7964 3224
imp 7965 95
all 7966
imp 7967 95
imp 109 7968
imp 7963 7969
all 7970
= 236 113
imp 7972 95
all 7973
imp 7974 95
= 2130 136
imp 7976 95
all 7977
imp 7978 95
imp 109 7979
imp 7975 7980
all 7981
all 7982
spec 145 185 591
spec 7983 8 7984
spec 7971 9 7985
spec 7959 7421 7986
mp 231 7987 591
mp 7413 7988 591
mp 7438 7953 7989
mp 7430 7432 7990
intro 7991
mp 7414 7423 7992
intro 7993
gen 7994
gen 7995
spec 7409 237 7996
spec 7403 113 7997
mp 603 7998 591
mp 533 591 7999
mp 536 7399 8000
intro 8001
= 2139 362
imp 8003 95
all 8004
imp 8005 95
= 221 611
imp 8007 95
all 8008
imp 8009 95
imp 620 8010
imp 231 471
all 8012
= 28 1
imp 8014 95
all 8015
imp 8016 95
imp 8017 95
imp 3330 322
spec 233 8 591
spec 8019 1 8020
s 1645
+ 8022 0
= 8023 1645
imp 8024 95
all 8025
imp 8026 95
spec 173 1301 591
+ 9 20
+ 8029 0
= 8030 1645
imp 8031 95
all 8032
imp 8033 95
= 8023 8029
imp 8035 95
all 8036
imp 8037 95
s 1590
+ 8039 0
+ 160 113
= 8040 8041
imp 8042 95
all 8043
imp 8044 95
+ 8041 0
= 8046 8
imp 8047 95
all 8048
imp 8049 95
= 8040 8
imp 8051 95
all 8052
imp 8053 95
imp 8050 8054
imp 8045 8055
s 6139
+ 8057 0
= 8058 20
imp 8059 95
all 8060
imp 8061 95
= 8058 8
imp 8063 95
all 8064
imp 8065 95
imp 109 8066
imp 8062 8067
all 8068
+ 185 8
s 1301
spec 126 8071 591
spec 8069 8070 8072
spec 8056 1301 8073
+ 8071 0
= 8075 8070
spec 8036 0 591
+ 8022 8
= 8078 0
= 0 8029
= 8029 0
+ 7491 7638
+ 7497 7642
= 8083 7785
imp 2826 8084
imp 850 8085
+ 2371 2827
= 8087 865
imp 7647 8088
imp 850 8089
all 8090
+ 2380 1476
= 8092 372
imp 2832 8093
imp 870 8094
all 8095
all 8096
spec 7522 7637 7523
spec 8097 57 8098
spec 8091 7492 8099
spec 8086 0 8100
mp 850 8101 918
mp 7641 8102 7672
= 8029 7536
imp 281 8104
imp 7535 8105
= 8041 11
imp 1233 8107
imp 7540 8108
all 8109
spec 7550 8 7551
spec 8110 7491 8111
spec 8106 7638 8112
mp 7534 8113 7635
mp 7674 8114 7701
subst 8081 8082 7783 8103 8115
refl 8070
law 8117
subst 8080 8070 7783 8116 8118
+ 7493 7559
+ 7492 7558
= 8121 7492
+ 2311 2478
= 8123 2311
+ 7498 7564
= 8125 7785
imp 8124 8126
imp 923 8127
= 1788 8
+ 2372 2527
= 8130 865
imp 8129 8131
imp 923 8132
all 8133
= 1790 8
= 1793 372
imp 8135 8136
imp 942 8137
all 8138
all 8139
+ 1704 113
= 8141 8
+ 1799 956
= 8143 372
imp 8142 8144
imp 942 8145
all 8146
all 8147
all 8148
spec 971 7492 972
spec 8149 7558 8150
spec 8140 57 8151
spec 8134 7492 8152
spec 8128 0 8153
mp 923 8154 978
spec 1833 8 1853
mp 850 8156 918
mp 850 8157 918
mp 8122 8155 8158
= 8071 7493
= 8022 2312
+ 2312 0
= 8078 8162
imp 105 8163
imp 8161 8164
= 8039 8
+ 8039 20
= 8167 11
imp 281 8168
imp 8166 8169
all 8170
= 8057 8
+ 8057 20
= 8173 11
imp 281 8174
imp 8172 8175
all 8176
all 8177
spec 351 8071 591
spec 8178 0 8179
spec 8171 7493 8180
spec 8165 7559 8181
= 8022 0
+ 57 1301
+ 57 1645
= 8185 0
= 1301 7638
= 1645 0
= 8185 7598
imp 8188 8189
imp 2578 8190
= 1590 0
+ 57 1590
= 8193 11
imp 8192 8194
imp 1232 8195
all 8196
spec 1242 1301 1243
spec 8197 7557 8198
spec 8191 7638 8199
mp 7597 8200 7609
+ 7638 7710
+ 7637 7558
= 8203 7637
+ 7642 7716
= 8205 7642
imp 3151 8206
imp 745 8207
= 1472 8
+ 2827 2635
= 8210 779
imp 8209 8211
imp 745 8212
all 8213
= 2059 372
imp 3156 8215
imp 784 8216
all 8217
all 8218
+ 1484 810
= 8220 372
imp 7846 8221
imp 784 8222
all 8223
all 8224
all 8225
spec 826 7637 839
spec 8226 7558 8227
spec 8219 1 8228
spec 8214 7637 8229
spec 8208 0 8230
mp 745 8231 845
spec 1520 8 1543
mp 850 8233 918
mp 745 8234 845
mp 8204 8232 8235
= 1645 7867
imp 3976 8237
imp 7865 8238
= 1590 11
imp 3976 8240
imp 280 8241
all 8242
spec 2711 1 2712
spec 8243 7638 8244
spec 8239 7710 8245
mp 7674 8246 7701
mp 7755 8247 7947
subst 8188 8202 7638 8236 8248
mp 8187 8201 8249
subst 8186 7639 7493 7673 8250
spec 353 1301 591
subst 8183 8184 7493 8251 8252
mp 8160 8182 8253
mp 7596 8254 7631
subst 8079 8120 7783 8159 8255
subst 8079 7783 8070 8119 8256
mp 8076 8077 8257
intro 8258
mp 8038 8074 8259
= 8046 136
imp 8261 95
all 8262
imp 8263 95
imp 122 8264
imp 303 8265
spec 7971 8 7985
spec 8266 1 8267
mp 231 8268 591
mp 8017 8269 591
mp 8034 8260 8270
mp 8027 8028 8271
intro 8272
mp 8018 8021 8273
intro 8274
gen 8275
gen 8276
spec 8013 237 8277
spec 8011 128 8278
mp 8006 8279 591
mp 522 591 8280
mp 526 8002 8281
intro 8282
mp 590 591 8283
= 2139 611
imp 8285 95
all 8286
imp 8287 95
imp 1233 603
imp 545 8289
imp 8288 8290
s 362
+ 8292 0
= 8293 624
imp 8294 95
all 8295
imp 8296 95
imp 105 615
imp 3292 8298
imp 8297 8299
all 8300
= 259 3310
imp 8302 95
all 8303
imp 8304 95
imp 105 628
imp 3302 8306
imp 8305 8307
all 8308
all 8309
= 259 4630
imp 8311 95
all 8312
imp 8313 95
imp 105 642
imp 3312 8315
imp 8314 8316
all 8317
all 8318
all 8319
imp 3321 8315
imp 263 8321
all 8322
all 8323
all 8324
all 8325
= 129 20
imp 8327 95
all 8328
imp 8329 95
imp 8330 95
spec 659 8 660
+ 4470 20
s 8333
+ 8334 0
= 8335 8333
imp 8336 95
all 8337
imp 8338 95
+ 2258 0
+ 8340 8
spec 173 8341 591
+ 258 2123
+ 8343 20
+ 8344 128
+ 8345 0
= 8346 8333
imp 8347 95
all 8348
imp 8349 95
= 8335 8345
imp 8351 95
all 8352
imp 8353 95
+ 4213 113
s 8355
+ 8356 0
+ 235 1565
+ 8358 113
+ 8359 237
= 8357 8360
imp 8361 95
all 8362
imp 8363 95
+ 8360 0
= 8365 8
imp 8366 95
all 8367
imp 8368 95
= 8357 8
imp 8370 95
all 8371
imp 8372 95
imp 8369 8373
imp 8364 8374
+ 611 363
+ 8376 113
+ 8377 128
s 8378
+ 8379 0
= 8380 20
imp 8381 95
all 8382
imp 8383 95
= 8380 8
imp 8385 95
all 8386
imp 8387 95
imp 109 8388
imp 8384 8389
all 8390
+ 160 129
+ 8392 8
+ 8393 113
s 8341
spec 126 8395 591
spec 8391 8394 8396
spec 8375 8341 8397
+ 8395 1
= 8399 8394
spec 8352 1 591
+ 8334 1
= 8402 0
+ 61 3974
= 0 8345
= 8345 0
+ 61 3443
+ 8407 4741
+ 3443 1632
= 8409 3974
+ 723 1706
+ 8411 4749
+ 723 3862
= 8412 8413
+ 61 8411
+ 8415 4756
+ 61 8413
= 8416 8417
imp 8414 8418
imp 850 8419
+ 724 1717
+ 8421 4766
= 8422 8
+ 61 8421
+ 8424 4770
= 8425 865
imp 8423 8426
imp 850 8427
all 8428
+ 750 1729
+ 8430 4780
= 8431 8
+ 61 8430
+ 8433 4784
= 8434 372
imp 8432 8435
imp 870 8436
all 8437
all 8438
+ 803 6649
+ 789 8440
+ 770 8441
+ 8442 113
= 8443 8
+ 61 8442
+ 8445 810
= 8446 372
imp 8444 8447
imp 870 8448
all 8449
all 8450
all 8451
spec 899 3443 912
spec 8452 1632 8453
spec 8439 57 8454
spec 8429 3974 8455
spec 8420 0 8456
mp 850 8457 918
= 1707 3862
= 3415 3865
imp 8459 8460
imp 850 8461
= 3421 865
imp 1719 8463
imp 850 8464
all 8465
+ 1729 4318
= 8467 8
+ 3427 4321
= 8469 372
imp 8468 8470
imp 870 8471
all 8472
all 8473
+ 8441 113
= 8475 8
+ 61 8441
+ 8477 810
= 8478 372
imp 8476 8479
imp 870 8480
all 8481
all 8482
all 8483
spec 899 1696 912
spec 8484 1371 8485
spec 8474 57 8486
spec 8466 757 8487
spec 8462 8 8488
mp 850 8489 918
= 1755 2935
= 1758 2938
imp 8491 8492
imp 850 8493
= 1766 865
imp 1764 8495
imp 850 8496
all 8497
+ 1728 4317
= 8499 8
+ 1774 4353
= 8501 372
imp 8500 8502
imp 870 8503
all 8504
all 8505
+ 8440 113
= 8507 8
+ 61 8440
+ 8509 810
= 8510 372
imp 8508 8511
imp 870 8512
all 8513
all 8514
all 8515
spec 899 1695 912
spec 8516 1370 8517
spec 8506 57 8518
spec 8498 756 8519
spec 8494 20 8520
mp 850 8521 918
= 1800 2980
imp 6735 8523
imp 923 8524
= 1808 865
imp 1806 8526
imp 923 8527
all 8528
+ 1816 4383
= 8530 372
imp 6744 8531
imp 942 8532
all 8533
all 8534
+ 54 6649
+ 8536 956
= 8537 372
imp 6752 8538
imp 942 8539
all 8540
all 8541
all 8542
spec 971 755 972
spec 8543 1056 8544
spec 8535 57 8545
spec 8529 755 8546
spec 8525 113 8547
mp 923 8548 978
mp 1791 8549 6769
mp 1749 8522 8550
mp 1698 8490 8551
mp 8410 8458 8552
= 8393 8407
+ 722 8411
= 8344 8555
+ 8555 0
= 8345 8557
imp 1559 8558
imp 8556 8559
= 8359 8
= 8360 11
imp 3540 8562
imp 8561 8563
all 8564
+ 611 113
+ 238 8566
+ 8567 128
= 8568 8
+ 8568 20
= 8570 11
imp 281 8571
imp 8569 8572
all 8573
all 8574
spec 351 8393 591
spec 8575 113 8576
spec 8565 8407 8577
spec 8560 4741 8578
= 8344 0
+ 61 1861
+ 8581 5482
+ 1861 3810
= 8583 3443
+ 355 1706
+ 8585 5487
= 8586 8411
+ 61 8585
+ 8588 5491
= 8589 8415
imp 8587 8590
imp 850 8591
+ 731 1717
+ 8593 5497
= 8594 8
+ 61 8593
+ 8596 5501
= 8597 865
imp 8595 8598
imp 850 8599
all 8600
+ 746 1729
+ 8602 5509
= 8603 8
+ 61 8602
+ 8605 5513
= 8606 372
imp 8604 8607
imp 870 8608
all 8609
all 8610
+ 766 8441
+ 8612 113
= 8613 8
+ 61 8612
+ 8615 810
= 8616 372
imp 8614 8617
imp 870 8618
all 8619
all 8620
all 8621
spec 899 1861 912
spec 8622 3810 8623
spec 8611 57 8624
spec 8601 3443 8625
spec 8592 0 8626
mp 850 8627 918
+ 1696 3562
= 8629 1696
+ 1706 3570
= 8631 1706
+ 1709 3573
= 8633 3414
imp 8632 8634
imp 923 8635
+ 1717 3579
= 8637 8
+ 1720 3582
= 8639 865
imp 8638 8640
imp 923 8641
all 8642
+ 1729 5508
= 8644 8
+ 1732 5554
= 8646 372
imp 8645 8647
imp 942 8648
all 8649
all 8650
+ 54 8441
+ 8652 956
= 8653 372
imp 8476 8654
imp 942 8655
all 8656
all 8657
all 8658
spec 971 1696 972
spec 8659 3562 8660
spec 8651 57 8661
spec 8643 1696 8662
spec 8636 8 8663
mp 923 8664 978
+ 1695 1057
= 8666 1695
+ 1705 1069
= 8668 1705
+ 1757 3607
= 8670 1757
imp 8669 8671
imp 850 8672
+ 1716 1082
= 8674 8
+ 1765 3613
= 8676 865
imp 8675 8677
imp 850 8678
all 8679
+ 1728 3675
= 8681 8
+ 1774 5587
= 8683 372
imp 8682 8684
imp 870 8685
all 8686
all 8687
spec 8516 1057 8517
spec 8688 57 8689
spec 8680 1695 8690
spec 8673 20 8691
mp 850 8692 918
+ 1799 1165
= 8694 1799
imp 6735 8695
imp 745 8696
+ 1807 1173
= 8698 779
imp 1806 8699
imp 745 8700
all 8701
+ 1816 3757
= 8703 372
imp 6744 8704
imp 784 8705
all 8706
all 8707
+ 8536 810
= 8709 372
imp 6752 8710
imp 784 8711
all 8712
all 8713
all 8714
spec 826 755 839
spec 8715 1056 8716
spec 8708 1 8717
spec 8702 755 8718
spec 8697 113 8719
mp 745 8720 845
mp 1791 8721 6769
mp 8667 8693 8722
mp 8630 8665 8723
mp 8584 8628 8724
= 8392 8581
+ 722 8585
= 8343 8727
+ 8727 0
= 8344 8729
imp 281 8730
imp 8728 8731
= 8358 8
= 8359 11
imp 1233 8734
imp 8733 8735
all 8736
= 8567 8
+ 8567 20
= 8739 11
imp 281 8740
imp 8738 8741
all 8742
all 8743
spec 351 8392 591
spec 8744 8 8745
spec 8737 8581 8746
spec 8732 5482 8747
= 8343 0
+ 61 1552
+ 5734 8750
+ 1018 1552
= 8752 1861
+ 5269 5019
= 8754 8585
+ 61 5019
+ 5743 8756
= 8757 8588
imp 8755 8758
imp 923 8759
+ 5279 5032
= 8761 8
+ 61 5032
+ 5752 8763
= 8764 865
imp 8762 8765
imp 923 8766
all 8767
+ 5290 5046
= 8769 8
+ 61 5046
+ 5762 8771
= 8772 372
imp 8770 8773
imp 942 8774
all 8775
all 8776
spec 5781 1552 5782
spec 8777 57 8778
spec 8768 1861 8779
spec 8760 0 8780
mp 923 8781 978
= 3479 1706
+ 776 1386
= 8784 1709
imp 8783 8785
imp 745 8786
+ 795 1399
= 8788 779
imp 3488 8789
imp 745 8790
all 8791
+ 806 1410
= 8793 8
+ 809 1413
= 8795 372
imp 8794 8796
imp 784 8797
all 8798
all 8799
spec 5816 1369 5817
spec 8800 1 8801
spec 8792 1696 8802
spec 8787 8 8803
mp 745 8804 845
= 1934 1705
= 3514 1757
imp 8806 8807
imp 850 8808
= 3519 865
imp 1943 8810
imp 850 8811
all 8812
+ 805 1409
= 8814 8
+ 883 1458
= 8816 372
imp 8815 8817
imp 870 8818
all 8819
all 8820
spec 5843 1368 5844
spec 8821 57 8822
spec 8813 1695 8823
spec 8809 20 8824
mp 850 8825 918
= 933 1704
= 1960 1799
imp 8827 8828
imp 745 8829
= 1965 779
imp 944 8831
imp 745 8832
all 8833
+ 804 1408
= 8835 8
+ 955 1503
= 8837 372
imp 8836 8838
imp 784 8839
all 8840
all 8841
spec 5434 751 5435
spec 8842 1 8843
spec 8834 755 8844
spec 8830 113 8845
mp 745 8846 845
spec 986 128 1009
mp 923 8848 978
mp 850 8849 918
mp 925 8847 8850
mp 1928 8826 8851
mp 3473 8805 8852
mp 8753 8782 8853
= 129 8750
= 160 5734
= 258 5855
= 2123 0
= 8343 5857
imp 8858 8859
imp 8857 8860
= 1565 0
= 8358 11
imp 8862 8863
imp 1031 8864
all 8865
= 238 8
= 2144 11
imp 281 8868
imp 8867 8869
all 8870
all 8871
spec 351 160 591
spec 8872 129 8873
spec 8866 5734 8874
spec 8861 8750 8875
+ 5481 5873
+ 1226 1292
= 8878 1018
+ 5486 5877
= 8880 5269
+ 5490 5880
= 8882 5743
imp 8881 8883
imp 745 8884
+ 5496 5885
= 8886 8
+ 5500 5888
= 8888 779
imp 8887 8889
imp 745 8890
all 8891
+ 5507 5894
= 8893 8
+ 5512 5897
= 8895 372
imp 8894 8896
imp 784 8897
all 8898
all 8899
spec 5530 1292 5531
spec 8900 1 8901
spec 8892 1018 8902
spec 8885 0 8903
mp 745 8904 845
= 1071 769
= 1075 776
imp 8906 8907
imp 745 8908
= 1088 779
imp 1085 8910
imp 745 8911
all 8912
+ 1094 3676
= 8914 8
+ 1097 3679
= 8916 372
imp 8915 8917
imp 784 8918
all 8919
all 8920
spec 6530 1058 6531
spec 8921 1 8922
spec 8913 749 8923
spec 8909 8 8924
mp 745 8925 845
= 1125 862
imp 5575 8927
imp 923 8928
= 1134 865
imp 1131 8930
imp 923 8931
all 8932
+ 1140 3718
= 8934 372
imp 5586 8935
imp 942 8936
all 8937
all 8938
spec 5395 1057 5396
spec 8939 57 8940
spec 8933 748 8941
spec 8929 20 8942
mp 923 8943 978
mp 1114 8944 5631
mp 1060 8926 8945
mp 8879 8905 8946
= 997 5639
imp 1233 8948
imp 5638 8949
spec 2868 5481 2869
spec 8950 5873 8951
mp 5636 8952 5665
mp 6027 8953 6081
subst 2788 8877 5734 8947 8954
subst 2449 1044 5734 8955 2909
mp 8856 8876 8956
+ 5011 5736
+ 1552 5735
= 8959 1552
+ 5019 5740
= 8961 5019
+ 5023 5744
= 8963 8756
imp 8962 8964
imp 923 8965
+ 5032 5749
= 8967 8
+ 5036 5753
= 8969 865
imp 8968 8970
imp 923 8971
all 8972
+ 5046 5759
= 8974 8
+ 5050 5763
= 8976 372
imp 8975 8977
imp 942 8978
all 8979
all 8980
+ 803 6831
+ 785 8982
+ 766 8983
+ 8984 113
= 8985 8
+ 54 8984
+ 8987 956
= 8988 372
imp 8986 8989
imp 942 8990
all 8991
all 8992
all 8993
spec 971 1552 972
spec 8994 5735 8995
spec 8981 57 8996
spec 8973 1552 8997
spec 8966 0 8998
mp 923 8999 978
+ 1369 3562
= 9001 1369
+ 1381 3570
= 9003 1381
+ 1386 3866
= 9005 1386
imp 9004 9006
imp 745 9007
+ 1394 3579
= 9009 8
+ 1399 3876
= 9011 779
imp 9010 9012
imp 745 9013
all 9014
+ 1410 5508
= 9016 8
+ 1413 5800
= 9018 372
imp 9017 9019
imp 784 9020
all 9021
all 9022
+ 8983 113
= 9024 8
+ 54 8983
+ 9026 810
= 9027 372
imp 9025 9028
imp 784 9029
all 9030
all 9031
all 9032
spec 826 1369 839
spec 9033 3562 9034
spec 9023 1 9035
spec 9015 1369 9036
spec 9008 8 9037
mp 745 9038 845
= 2031 1380
+ 1439 3607
= 9041 1439
imp 9040 9042
imp 745 9043
+ 1448 3613
= 9045 779
imp 2039 9046
imp 745 9047
all 9048
+ 1409 3675
= 9050 8
+ 1458 5587
= 9052 372
imp 9051 9053
imp 784 9054
all 9055
all 9056
+ 8982 113
= 9058 8
+ 54 8982
+ 9060 810
= 9061 372
imp 9059 9062
imp 784 9063
all 9064
all 9065
all 9066
spec 826 1368 839
spec 9067 1057 9068
spec 9057 1 9069
spec 9049 1368 9070
spec 9044 20 9071
mp 745 9072 845
= 1482 771
= 2063 1484
imp 9074 9075
imp 745 9076
= 2068 779
imp 1492 9078
imp 745 9079
all 9080
+ 1408 3674
= 9082 8
+ 1503 3757
= 9084 372
imp 9083 9085
imp 784 9086
all 9087
all 9088
+ 54 6831
+ 9090 810
= 9091 372
imp 6955 9092
imp 784 9093
all 9094
all 9095
all 9096
spec 826 751 839
spec 9097 1056 9098
spec 9089 1 9099
spec 9081 751 9100
spec 9077 113 9101
mp 745 9102 845
spec 1520 128 1543
mp 850 9104 918
mp 745 9105 845
mp 1475 9103 9106
mp 2026 9073 9107
mp 9002 9039 9108
mp 8960 9000 9109
= 237 6121
+ 6121 0
= 2123 9112
imp 105 9113
imp 9111 9114
= 611 8
= 629 11
imp 281 9117
imp 9116 9118
all 9119
all 9120
spec 351 128 591
spec 9121 0 9122
spec 1569 5011 9123
spec 9115 5736 9124
mp 5236 9125 6188
mp 5853 9126 6115
subst 8858 8958 8750 9110 9127
mp 8855 8957 9128
subst 8749 8751 8581 8854 9129
mp 8726 8748 9130
mp 5635 9131 5729
subst 8580 8582 8407 8725 9132
mp 8554 8579 9133
mp 4978 9134 6246
subst 8406 8408 8404 8553 9135
refl 8394
law 9137
subst 8405 8394 8404 9136 9138
+ 54 5735
+ 8404 9140
+ 3974 5735
= 9142 3974
+ 8413 5740
= 9144 8413
+ 54 5740
+ 8417 9146
= 9147 8417
imp 9145 9148
imp 850 9149
+ 724 3872
+ 9151 5749
= 9152 8
+ 61 9151
+ 54 5749
+ 9154 9155
= 9156 865
imp 9153 9157
imp 850 9158
all 9159
+ 750 3884
+ 9161 5759
= 9162 8
+ 61 9161
+ 54 5759
+ 9164 9165
= 9166 372
imp 9163 9167
imp 870 9168
all 9169
all 9170
+ 770 6651
+ 9172 113
= 9173 8
+ 61 9172
+ 9175 810
= 9176 372
imp 9174 9177
imp 870 9178
all 9179
all 9180
all 9181
spec 899 3974 912
spec 9182 5735 9183
spec 9171 57 9184
spec 9160 3974 9185
spec 9150 0 9186
mp 850 9187 918
= 3867 3865
imp 6669 9189
imp 850 9190
= 3877 865
imp 3874 9192
imp 850 9193
all 9194
+ 3887 5800
= 9196 372
imp 6680 9197
imp 870 9198
all 9199
all 9200
+ 61 6651
+ 9202 810
= 9203 372
imp 6688 9204
imp 870 9205
all 9206
all 9207
all 9208
spec 899 757 912
spec 9209 3562 9210
spec 9201 57 9211
spec 9195 757 9212
spec 9191 8 9213
mp 850 9214 918
mp 3856 9215 6771
mp 9143 9188 9216
= 1 9140
= 8395 8404
+ 722 8413
= 8334 9220
+ 9220 0
= 8402 9222
imp 3976 9223
imp 9221 9224
= 8356 8
+ 8356 1
= 9227 11
imp 3976 9228
imp 9226 9229
all 9230
= 8379 8
+ 8379 20
= 9233 11
imp 281 9234
imp 9232 9235
all 9236
all 9237
spec 351 8395 591
spec 9238 1 9239
spec 9231 8404 9240
spec 9225 9140 9241
= 8334 0
+ 57 8341
+ 57 8333
= 9245 0
+ 722 4007
+ 61 9247
+ 5481 9248
+ 1226 9247
= 9250 3974
+ 723 4015
+ 5486 9252
= 9253 8413
+ 61 9252
+ 5490 9255
= 9256 8417
imp 9254 9257
imp 923 9258
+ 724 4024
+ 5496 9260
= 9261 8
+ 61 9260
+ 5500 9263
= 9264 865
imp 9262 9265
imp 923 9266
all 9267
+ 750 4112
+ 5507 9269
= 9270 8
+ 61 9269
+ 5512 9272
= 9273 372
imp 9271 9274
imp 942 9275
all 9276
all 9277
spec 6491 9247 6492
spec 9278 57 9279
spec 9268 3974 9280
spec 9259 0 9281
mp 923 9282 978
= 4016 3862
= 4019 3865
imp 9284 9285
imp 923 9286
= 4028 865
imp 4026 9288
imp 923 9289
all 9290
+ 1094 4112
= 9292 8
+ 61 4112
+ 1097 9294
= 9295 372
imp 9293 9296
imp 942 9297
all 9298
all 9299
spec 5568 4007 5569
spec 9300 57 9301
spec 9291 757 9302
spec 9287 8 9303
mp 923 9304 978
= 860 2935
= 3069 2938
imp 9306 9307
imp 923 9308
= 4055 865
imp 872 9310
imp 923 9311
all 9312
+ 805 4111
= 9314 8
+ 1140 4154
= 9316 372
imp 9315 9317
imp 942 9318
all 9319
all 9320
spec 5395 752 5396
spec 9321 57 9322
spec 9313 756 9323
spec 9309 20 9324
mp 923 9325 978
= 937 2980
imp 8827 9327
imp 923 9328
= 947 865
imp 944 9330
imp 923 9331
all 9332
+ 955 4183
= 9334 372
imp 8836 9335
imp 942 9336
all 9337
all 9338
spec 6592 751 6593
spec 9339 57 9340
spec 9333 755 9341
spec 9329 113 9342
mp 923 9343 978
mp 925 9344 8850
mp 852 9326 9345
mp 4009 9305 9346
mp 9251 9283 9347
= 8341 9248
= 8333 0
= 9245 5639
imp 9350 9351
imp 5638 9352
= 8355 0
+ 57 8355
= 9355 11
imp 9354 9356
imp 1232 9357
all 9358
spec 1242 8341 1243
spec 9359 5481 9360
spec 9353 9248 9361
mp 5636 9362 5665
+ 61 4201
+ 9364 5482
+ 4201 3810
= 9366 9247
+ 355 4015
+ 9368 5487
= 9369 9252
+ 61 9368
+ 9371 5491
= 9372 9255
imp 9370 9373
imp 850 9374
+ 731 4024
+ 9376 5497
= 9377 8
+ 61 9376
+ 9379 5501
= 9380 865
imp 9378 9381
imp 850 9382
all 9383
+ 746 4112
+ 9385 5509
= 9386 8
+ 61 9385
+ 9388 5513
= 9389 372
imp 9387 9390
imp 870 9391
all 9392
all 9393
+ 789 6832
+ 766 9395
+ 9396 113
= 9397 8
+ 61 9396
+ 9399 810
= 9400 372
imp 9398 9401
imp 870 9402
all 9403
all 9404
all 9405
spec 899 4201 912
spec 9406 3810 9407
spec 9394 57 9408
spec 9384 9247 9409
spec 9375 0 9410
mp 850 9411 918
= 4094 4015
= 4097 4018
imp 9413 9414
imp 923 9415
= 4105 865
imp 4103 9417
imp 923 9418
all 9419
+ 4112 5508
= 9421 8
+ 4115 5554
= 9423 372
imp 9422 9424
imp 942 9425
all 9426
all 9427
+ 9395 113
= 9429 8
+ 54 9395
+ 9431 956
= 9432 372
imp 9430 9433
imp 942 9434
all 9435
all 9436
all 9437
spec 971 4007 972
spec 9438 3562 9439
spec 9428 57 9440
spec 9420 4007 9441
spec 9416 8 9442
mp 923 9443 978
= 4137 772
= 4139 3068
imp 9445 9446
imp 850 9447
= 4146 865
imp 4145 9449
imp 850 9450
all 9451
+ 4111 3675
= 9453 8
+ 4154 5587
= 9455 372
imp 9454 9456
imp 870 9457
all 9458
all 9459
+ 61 6832
+ 9461 810
= 9462 372
imp 6916 9463
imp 870 9464
all 9465
all 9466
all 9467
spec 899 752 912
spec 9468 1057 9469
spec 9460 57 9470
spec 9452 752 9471
spec 9448 20 9472
mp 850 9473 918
= 4172 936
imp 9074 9475
imp 850 9476
= 4177 865
imp 1492 9478
imp 850 9479
all 9480
+ 4183 3757
= 9482 372
imp 9083 9483
imp 870 9484
all 9485
all 9486
spec 6963 1056 6964
spec 9487 57 9488
spec 9481 751 9489
spec 9477 113 9490
mp 850 9491 918
mp 1475 9492 9106
mp 4132 9474 9493
mp 4088 9444 9494
mp 9367 9412 9495
= 8340 9364
+ 722 9368
= 4470 9498
+ 9498 0
= 8333 9500
imp 281 9501
imp 9499 9502
= 4213 8
= 8355 11
imp 1233 9505
imp 9504 9506
all 9507
= 8377 8
+ 8377 20
= 9510 11
imp 281 9511
imp 9509 9512
all 9513
all 9514
spec 351 8340 591
spec 9515 8 9516
spec 9508 9364 9517
spec 9503 5482 9518
= 4470 0
+ 54 4201
+ 9521 5736
+ 4201 5735
= 9523 4201
+ 9368 5740
= 9525 9368
+ 54 9368
+ 9527 5744
= 9528 9371
imp 9526 9529
imp 923 9530
+ 9376 5749
= 9532 8
+ 54 9376
+ 9534 5753
= 9535 865
imp 9533 9536
imp 923 9537
all 9538
+ 9385 5759
= 9540 8
+ 54 9385
+ 9542 5763
= 9543 372
imp 9541 9544
imp 942 9545
all 9546
all 9547
+ 54 9396
+ 9549 956
= 9550 372
imp 9398 9551
imp 942 9552
all 9553
all 9554
all 9555
spec 971 4201 972
spec 9556 5735 9557
spec 9548 57 9558
spec 9539 4201 9559
spec 9531 0 9560
mp 923 9561 978
+ 4096 3866
= 9563 4096
imp 9413 9564
imp 745 9565
+ 4104 3876
= 9567 779
imp 4103 9568
imp 745 9569
all 9570
+ 4115 5800
= 9572 372
imp 9422 9573
imp 784 9574
all 9575
all 9576
+ 9431 810
= 9578 372
imp 9430 9579
imp 784 9580
all 9581
all 9582
all 9583
spec 826 4007 839
spec 9584 3562 9585
spec 9577 1 9586
spec 9571 4007 9587
spec 9566 8 9588
mp 745 9589 845
mp 4088 9590 9494
mp 9524 9562 9591
= 2258 9521
+ 736 9368
= 2278 9594
+ 9594 0
= 4470 9596
imp 105 9597
imp 9595 9598
= 8376 8
+ 8376 20
= 9601 11
imp 281 9602
imp 9600 9603
all 9604
all 9605
spec 351 2258 591
spec 9606 0 9607
spec 4217 9521 9608
spec 9599 5736 9609
= 2278 0
+ 736 4228
+ 54 9612
+ 5011 9613
+ 1552 9612
= 9615 4201
+ 355 4236
+ 5019 9617
= 9618 9368
+ 54 9617
+ 5023 9620
= 9621 9527
imp 9619 9622
imp 745 9623
+ 731 4245
+ 5032 9625
= 9626 8
+ 54 9625
+ 5036 9628
= 9629 779
imp 9627 9630
imp 745 9631
all 9632
+ 770 4317
+ 746 9634
+ 5046 9635
= 9636 8
+ 54 9635
+ 5050 9638
= 9639 372
imp 9637 9640
imp 784 9641
all 9642
all 9643
+ 8987 810
= 9645 372
imp 8986 9646
imp 784 9647
all 9648
all 9649
all 9650
spec 826 1552 839
spec 9651 9612 9652
spec 9644 1 9653
spec 9633 4201 9654
spec 9624 0 9655
mp 745 9656 845
= 4237 4015
= 4240 4096
imp 9658 9659
imp 745 9660
= 4249 779
imp 4247 9662
imp 745 9663
all 9664
+ 1410 9634
= 9666 8
+ 54 9634
+ 1413 9668
= 9669 372
imp 9667 9670
imp 784 9671
all 9672
all 9673
spec 9033 4228 9034
spec 9674 1 9675
spec 9665 4007 9676
spec 9661 8 9677
mp 745 9678 845
= 1437 772
= 3129 3068
imp 9680 9681
imp 923 9682
= 4268 865
imp 1447 9684
imp 923 9685
all 9686
+ 1409 4317
= 9688 8
+ 61 4317
+ 1458 9690
= 9691 372
imp 9689 9692
imp 942 9693
all 9694
all 9695
+ 9060 956
= 9697 372
imp 9059 9698
imp 942 9699
all 9700
all 9701
all 9702
spec 971 1368 972
spec 9703 1370 9704
spec 9696 57 9705
spec 9687 752 9706
spec 9683 20 9707
mp 923 9708 978
= 1486 936
imp 9074 9710
imp 923 9711
= 1495 865
imp 1492 9713
imp 923 9714
all 9715
+ 1503 4383
= 9717 372
imp 9083 9718
imp 942 9719
all 9720
all 9721
+ 9090 956
= 9723 372
imp 6955 9724
imp 942 9725
all 9726
all 9727
all 9728
spec 971 751 972
spec 9729 1056 9730
spec 9722 57 9731
spec 9716 751 9732
spec 9712 113 9733
mp 923 9734 978
mp 1475 9735 9106
mp 1430 9709 9736
mp 4230 9679 9737
mp 9616 9657 9738
= 345 9613
= 2278 9112
imp 1020 9741
imp 9111 9742
= 3377 11
imp 1026 9744
imp 1564 9745
all 9746
spec 9121 345 9122
spec 9747 5011 9748
spec 9743 9613 9749
mp 5236 9750 6188
+ 4741 5873
+ 1632 1292
= 9753 9612
+ 4749 5877
= 9755 9617
+ 4756 5880
= 9757 9620
imp 9756 9758
imp 745 9759
+ 4766 5885
= 9761 8
+ 4770 5888
= 9763 779
imp 9762 9764
imp 745 9765
all 9766
+ 4780 5894
= 9768 8
+ 4784 5897
= 9770 372
imp 9769 9771
imp 784 9772
all 9773
all 9774
spec 7054 1292 7055
spec 9775 1 9776
spec 9767 9612 9777
spec 9760 0 9778
mp 745 9779 845
= 4302 4236
= 4304 4239
imp 9781 9782
imp 745 9783
= 4311 779
imp 4310 9785
imp 745 9786
all 9787
+ 4318 3676
= 9789 8
+ 4321 3679
= 9791 372
imp 9790 9792
imp 784 9793
all 9794
all 9795
spec 7093 1058 7094
spec 9796 1 9797
spec 9788 4228 9798
spec 9784 8 9799
mp 745 9800 845
= 2608 1382
= 2610 2502
imp 9802 9803
imp 923 9804
= 4345 865
imp 4344 9806
imp 923 9807
all 9808
+ 4317 3675
= 9810 8
+ 4353 3718
= 9812 372
imp 9811 9813
imp 942 9814
all 9815
all 9816
+ 7125 956
= 9818 372
imp 7124 9819
imp 942 9820
all 9821
all 9822
all 9823
spec 971 1370 972
spec 9824 1057 9825
spec 9817 57 9826
spec 9809 1370 9827
spec 9805 20 9828
mp 923 9829 978
= 2647 1068
= 2649 1485
imp 9831 9832
imp 850 9833
= 4377 865
imp 4376 9835
imp 850 9836
all 9837
+ 3674 3674
= 9839 8
+ 4383 3757
= 9841 372
imp 9840 9842
imp 870 9843
all 9844
all 9845
spec 7169 1056 7170
spec 9846 57 9847
spec 9838 1056 9848
spec 9834 113 9849
mp 850 9850 918
spec 2673 128 2693
mp 745 9852 845
mp 745 9853 845
mp 4367 9851 9854
mp 4335 9830 9855
mp 4297 9801 9856
mp 9754 9780 9857
= 365 7208
imp 1233 9859
imp 7207 9860
spec 1563 4741 1572
spec 9861 5873 9862
mp 4978 9863 6246
mp 6027 9864 6081
subst 1020 9752 9613 9858 9865
mp 9740 9751 9866
subst 9611 9614 9521 9739 9867
mp 9593 9610 9868
mp 5853 9869 6115
subst 9520 9522 9364 9592 9870
mp 9497 9519 9871
mp 5635 9872 5729
subst 9350 9365 9248 9496 9873
mp 9349 9363 9874
subst 9246 9249 8404 9348 9875
spec 353 8341 591
subst 9243 9244 8404 9876 9877
mp 9219 9242 9878
= 1 5735
spec 4430 5735 4431
= 1 3562
spec 4435 3562 4436
= 1 1057
spec 4440 1057 4441
= 1 1056
spec 4445 1056 4446
= 1 1278
imp 3976 9888
spec 5657 1 5658
spec 9889 1 9890
mp 4443 9891 4449
mp 9886 9887 9892
mp 9884 9885 9893
mp 9882 9883 9894
mp 9880 9881 9895
mp 9218 9879 9896
subst 8403 9141 8404 9217 9897
subst 8403 8404 8394 9139 9898
mp 8400 8401 9899
intro 9900
mp 8354 8398 9901
+ 8344 0
= 9903 4470
imp 9904 95
all 9905
imp 9906 95
+ 8359 0
= 9908 4213
imp 9909 95
all 9910
imp 9911 95
+ 4213 8
= 8365 9913
imp 9914 95
all 9915
imp 9916 95
imp 657 9917
imp 9912 9918
+ 8568 0
= 9920 8377
imp 9921 95
all 9922
imp 9923 95
+ 8570 0
+ 8377 8
= 9925 9926
imp 9927 95
all 9928
imp 9929 95
imp 109 9930
imp 9924 9931
all 9932
+ 624 128
+ 8292 9934
+ 9935 237
+ 9936 0
= 9937 113
imp 9938 95
all 9939
imp 9940 95
+ 9936 20
+ 9942 0
= 9943 136
imp 9944 95
all 9945
imp 9946 95
imp 109 9947
imp 9941 9948
all 9949
all 9950
spec 145 8393 591
spec 9951 8340 9952
spec 9933 113 9953
spec 9919 8 9954
+ 8343 0
= 9956 2278
imp 9957 95
all 9958
imp 9959 95
+ 8358 0
= 9961 3377
imp 9962 95
all 9963
imp 9964 95
= 9908 4483
imp 9966 95
all 9967
imp 9968 95
imp 122 9969
imp 9965 9970
+ 8567 0
= 9972 8376
imp 9973 95
all 9974
imp 9975 95
+ 8739 0
+ 8376 8
= 9977 9978
imp 9979 95
all 9980
imp 9981 95
imp 109 9982
imp 9976 9983
all 9984
+ 9935 0
= 9986 113
imp 9987 95
all 9988
imp 9989 95
+ 9935 20
+ 9991 0
= 9992 136
imp 9993 95
all 9994
imp 9995 95
imp 109 9996
imp 9990 9997
all 9998
all 9999
spec 145 8392 591
spec 10000 2258 10001
spec 9985 8 10002
spec 9971 0 10003
+ 2123 0
= 10005 365
imp 10006 95
all 10007
imp 10008 95
+ 1565 0
= 10010 8
imp 10011 95
all 10012
imp 10013 95
= 9961 2131
imp 10015 95
all 10016
imp 10017 95
imp 10014 10018
imp 603 10019
+ 611 8
= 2145 10021
imp 10022 95
all 10023
imp 10024 95
imp 109 10025
imp 8288 10026
all 10027
= 8293 113
imp 10029 95
all 10030
imp 10031 95
+ 8292 20
+ 10033 0
= 10034 136
imp 10035 95
all 10036
imp 10037 95
imp 109 10038
imp 10032 10039
all 10040
all 10041
spec 145 160 591
spec 10042 128 10043
spec 10028 129 10044
spec 10020 345 10045
mp 263 10046 591
imp 8858 10014
spec 111 129 591
spec 10048 345 10049
mp 3321 10050 591
mp 10009 10047 10051
mp 9960 10004 10052
imp 281 122
spec 111 8 591
spec 10054 0 10055
mp 105 10056 591
mp 109 10053 10057
mp 9907 9955 10058
mp 8330 10059 591
mp 8350 9902 10060
mp 8339 8342 10061
intro 10062
mp 8331 8332 10063
intro 10064
intro 10065
intro 10066
gen 10067
gen 10068
gen 10069
gen 10070
gen 10071
spec 8326 237 10072
spec 8320 128 10073
spec 8310 113 10074
spec 8301 20 10075
spec 8291 0 10076
mp 603 10077 591
mp 550 10078 591
mp 281 10079 591
intro 10080
= 8293 611
imp 10082 95
all 10083
imp 10084 95
+ 611 611
= 2189 10086
imp 10087 95
all 10088
imp 10089 95
imp 620 10090
imp 10085 10091
+ 624 624
= 2201 10093
imp 10094 95
all 10095
imp 10096 95
imp 634 10097
imp 628 10098
all 10099
+ 113 113
= 2201 10101
imp 10102 95
all 10103
imp 10104 95
imp 322 10105
imp 303 10106
all 10107
all 10108
+ 10101 0
= 10110 21
imp 10111 95
all 10112
imp 10113 95
imp 10114 95
+ 128 128
+ 10116 0
= 10117 8
imp 10118 95
all 10119
imp 10120 95
imp 10121 95
= 10 10116
imp 10123 95
all 10124
imp 10125 95
imp 10122 10126
+ 20 20
spec 233 10128 591
spec 10127 11 10129
+ 10101 21
s 10131
+ 10132 0
= 10133 10131
imp 10134 95
all 10135
imp 10136 95
+ 10128 11
spec 173 10138 591
+ 160 9
+ 10140 10101
+ 10141 0
= 10142 10131
imp 10143 95
all 10144
imp 10145 95
= 10133 10141
imp 10147 95
all 10148
imp 10149 95
+ 10116 345
s 10151
+ 10152 0
+ 258 160
+ 10154 10116
= 10153 10155
imp 10156 95
all 10157
imp 10158 95
+ 10155 0
= 10160 8
imp 10161 95
all 10162
imp 10163 95
= 10153 8
imp 10165 95
all 10166
imp 10167 95
imp 10164 10168
imp 10159 10169
+ 237 237
+ 10171 365
s 10172
+ 10173 0
= 10174 20
imp 10175 95
all 10176
imp 10177 95
= 10174 8
imp 10179 95
all 10180
imp 10181 95
imp 109 10182
imp 10178 10183
all 10184
+ 9 185
+ 10186 10128
s 10138
spec 126 10188 591
spec 10185 10187 10189
spec 10170 10138 10190
+ 10188 57
= 10192 10187
spec 10148 57 591
+ 10132 57
= 10195 0
* 2302 20
+ 10197 2302
+ 722 10198
+ 61 10199
= 0 10141
= 10141 0
+ 355 2302
+ 722 10203
+ 61 10204
+ 10197 1
+ 736 10206
+ 54 10207
+ 10205 10208
+ 10204 10207
= 10210 10199
+ 731 2302
+ 723 10212
* 2302 113
+ 10214 1
+ 355 10215
+ 10213 10216
+ 10214 2302
+ 723 10218
= 10217 10219
+ 61 10213
+ 54 10216
+ 10221 10222
+ 61 10219
= 10223 10224
imp 10220 10225
imp 850 10226
+ 724 5006
* 2302 128
+ 10229 1
+ 731 10230
+ 10228 10231
= 10232 8
+ 61 10228
+ 54 10231
+ 10234 10235
= 10236 865
imp 10233 10237
imp 850 10238
all 10239
+ 750 5015
* 2302 237
+ 10242 1
+ 746 10243
+ 10241 10244
= 10245 8
+ 61 10241
+ 54 10244
+ 10247 10248
= 10249 372
imp 10246 10250
imp 870 10251
all 10252
all 10253
+ 770 5028
+ 10255 113
= 10256 8
+ 61 10255
+ 10258 810
= 10259 372
imp 10257 10260
imp 870 10261
all 10262
all 10263
all 10264
spec 899 10204 912
spec 10265 10207 10266
spec 10254 57 10267
spec 10240 10199 10268
spec 10227 0 10269
mp 850 10270 918
+ 10203 10206
= 10272 10198
+ 10212 10215
= 10274 10218
+ 61 10212
+ 54 10215
+ 10276 10277
+ 61 10218
= 10278 10279
imp 10275 10280
imp 850 10281
+ 5006 10230
= 10283 8
+ 61 5006
+ 54 10230
+ 10285 10286
= 10287 865
imp 10284 10288
imp 850 10289
all 10290
+ 5015 10243
= 10292 8
+ 61 5015
+ 54 10243
+ 10294 10295
= 10296 372
imp 10293 10297
imp 870 10298
all 10299
all 10300
+ 5028 113
= 10302 8
+ 61 5028
+ 10304 810
= 10305 372
imp 10303 10306
imp 870 10307
all 10308
all 10309
all 10310
spec 899 10203 912
spec 10311 10206 10312
spec 10301 57 10313
spec 10291 10198 10314
spec 10282 8 10315
mp 850 10316 918
+ 1 2302
= 10318 2302
* 2302 0
+ 10320 1
+ 5204 10321
+ 10320 2302
= 10322 10323
imp 4942 10324
imp 10319 10325
+ 10320 8
= 10322 10327
imp 4947 10328
imp 10319 10329
all 10330
= 10318 20
= 10322 372
imp 4947 10333
imp 10332 10334
all 10335
all 10336
+ 10320 113
+ 5204 10338
= 10339 372
imp 4958 10340
imp 10332 10341
all 10342
all 10343
all 10344
+ 818 10338
= 10346 372
imp 366 10347
imp 10332 10348
all 10349
all 10350
all 10351
all 10352
spec 837 2302 838
spec 10353 2302 10354
spec 10345 1 10355
spec 10337 2302 10356
spec 10331 2302 10357
spec 10326 20 10358
spec 6 2302 591
mp 10319 10359 10360
mp 4942 10361 4972
mp 10273 10317 10362
mp 10211 10271 10363
= 10128 10208
= 10186 10205
+ 722 10213
= 10140 10367
= 10101 0
+ 10367 0
= 10141 10370
imp 10369 10371
imp 10368 10372
= 10154 8
= 10116 0
= 10155 11
imp 10375 10376
imp 10374 10377
all 10378
+ 235 258
= 10380 8
+ 10380 20
= 10382 11
imp 281 10383
imp 10381 10384
all 10385
all 10386
spec 351 10186 591
spec 10387 10128 10388
spec 10379 10205 10389
spec 10373 10208 10390
= 10140 0
+ 54 2309
+ 61 2476
+ 10393 10394
+ 2309 2476
= 10396 10204
+ 2317 733
= 10398 10213
+ 54 2317
+ 61 733
+ 10400 10401
= 10402 10221
imp 10399 10403
imp 923 10404
+ 2329 748
= 10406 8
+ 54 2329
+ 10408 853
= 10409 865
imp 10407 10410
imp 923 10411
all 10412
+ 2339 768
= 10414 8
+ 54 2339
+ 10416 862
= 10417 372
imp 10415 10418
imp 942 10419
all 10420
all 10421
+ 54 2350
+ 10423 956
= 10424 372
imp 2352 10425
imp 942 10426
all 10427
all 10428
all 10429
spec 971 2309 972
spec 10430 2476 10431
spec 10422 57 10432
spec 10413 10204 10433
spec 10405 0 10434
mp 923 10435 978
+ 2308 2308
= 10437 10203
+ 732 732
= 10439 10212
+ 2371 2526
= 10441 10276
imp 10440 10442
imp 850 10443
= 5402 8
+ 2380 926
= 10446 865
imp 10445 10447
imp 850 10448
all 10449
= 5404 8
+ 2388 935
= 10452 372
imp 10451 10453
imp 870 10454
all 10455
all 10456
spec 2404 2308 2405
spec 10457 57 10458
spec 10450 10203 10459
spec 10444 8 10460
mp 850 10461 918
spec 5444 20 5456
mp 745 10463 845
mp 2412 10464 2441
mp 10438 10462 10465
mp 10397 10436 10466
= 185 10394
= 9 10393
+ 736 2317
= 160 10470
+ 10470 0
= 10140 10472
imp 7555 10473
imp 10471 10474
= 10154 11
imp 1042 10476
imp 1025 10477
all 10478
spec 1037 185 1038
spec 10479 10393 10480
spec 10475 10394 10481
+ 2477 2587
+ 2486 2595
= 10484 10400
imp 2485 10485
imp 745 10486
+ 1115 1432
= 10488 779
imp 2493 10489
imp 745 10490
all 10491
+ 1123 1440
= 10493 372
imp 2501 10494
imp 784 10495
all 10496
all 10497
spec 2818 2479 2819
spec 10498 1 10499
spec 10492 2309 10500
spec 10487 0 10501
mp 745 10502 845
mp 2483 10503 2560
= 1044 2565
imp 281 10505
imp 1247 10506
spec 1237 2477 1244
spec 10507 2587 10508
mp 2563 10509 2585
mp 2700 10510 2749
subst 1045 10483 10393 10504 10511
subst 1042 1043 10393 10512 1356
mp 10469 10482 10513
+ 2477 2589
+ 2476 2588
= 10516 2476
+ 2486 2596
= 10518 10401
imp 1112 10519
imp 923 10520
= 1113 8
= 1117 865
imp 10522 10523
imp 923 10524
all 10525
= 1125 372
imp 1122 10527
imp 942 10528
all 10529
all 10530
spec 2517 2588 2518
spec 10531 57 10532
spec 10526 2476 10533
spec 10521 0 10534
mp 923 10535 978
+ 2526 2635
= 10537 2526
imp 1155 10538
imp 745 10539
= 1159 779
imp 2532 10541
imp 745 10542
all 10543
= 1166 372
imp 1164 10545
imp 784 10546
all 10547
all 10548
spec 2848 2478 2849
spec 10549 1 10550
spec 10544 2308 10551
spec 10540 8 10552
mp 745 10553 845
mp 2525 10554 2559
mp 10517 10536 10555
= 1043 2565
imp 105 10557
imp 1247 10558
spec 1241 2477 7602
spec 10559 2589 10560
mp 2563 10561 2585
mp 2699 10562 2780
subst 7556 10515 10394 10556 10563
subst 7555 221 10394 10564 7634
mp 10468 10514 10565
subst 10392 10395 10205 10467 10566
mp 10366 10391 10567
+ 2791 2791
+ 2790 2790
= 10570 10207
+ 1359 1359
= 10572 10216
+ 2795 2795
= 10574 10222
imp 10573 10575
imp 745 10576
+ 1368 1368
= 10578 8
+ 1431 1431
= 10580 779
imp 10579 10581
imp 745 10582
all 10583
+ 1380 1380
= 10585 8
+ 1439 1439
= 10587 372
imp 10586 10588
imp 784 10589
all 10590
all 10591
+ 1448 810
= 10593 372
imp 3136 10594
imp 784 10595
all 10596
all 10597
all 10598
spec 826 2790 839
spec 10599 2790 10600
spec 10592 1 10601
spec 10584 10207 10602
spec 10577 0 10603
mp 745 10604 845
+ 2789 2789
= 10606 10206
+ 737 737
= 10608 10215
+ 2827 2827
= 10610 10277
imp 10609 10611
imp 745 10612
+ 751 751
= 10614 8
+ 1476 1476
= 10616 779
imp 10615 10617
imp 745 10618
all 10619
+ 771 771
= 10621 8
+ 1484 1484
= 10623 372
imp 10622 10624
imp 784 10625
all 10626
all 10627
+ 1493 810
= 10629 372
imp 3167 10630
imp 784 10631
all 10632
all 10633
all 10634
spec 826 2789 839
spec 10635 2789 10636
spec 10628 1 10637
spec 10620 10206 10638
spec 10613 8 10639
mp 745 10640 845
+ 981 981
= 10642 10321
imp 745 10643
imp 2412 10644
= 10642 10327
imp 1521 10646
imp 2412 10647
all 10648
= 2411 20
= 10642 372
imp 1521 10651
imp 10650 10652
all 10653
all 10654
+ 981 956
= 10656 372
imp 1532 10657
imp 10650 10658
all 10659
all 10660
all 10661
+ 891 956
= 10663 372
imp 366 10664
imp 10650 10665
all 10666
all 10667
all 10668
all 10669
spec 910 57 911
spec 10670 1 10671
spec 10662 1 10672
spec 10655 2302 10673
spec 10649 1 10674
spec 10645 20 10675
mp 2412 10676 2441
mp 745 10677 845
mp 10607 10641 10678
mp 10571 10605 10679
= 10101 3187
imp 1233 10681
imp 3186 10682
= 10116 11
imp 1559 10684
imp 2706 10685
all 10686
spec 3200 20 3201
spec 10687 2791 10688
spec 10683 2791 10689
mp 2860 10690 2906
mp 2860 10691 2906
subst 10369 10569 10208 10680 10692
mp 10365 10568 10693
subst 10202 10209 10200 10364 10694
refl 10187
law 10696
subst 10201 10187 10200 10695 10697
+ 10197 57
+ 722 10699
+ 61 10700
+ 10701 2477
+ 10700 2476
= 10703 10199
+ 10214 57
+ 723 10705
+ 10706 733
= 10707 10219
+ 61 10706
+ 10709 2486
= 10710 10224
imp 10708 10711
imp 850 10712
+ 10229 57
+ 724 10714
+ 10715 748
= 10716 8
+ 61 10715
+ 10718 1115
= 10719 865
imp 10717 10720
imp 850 10721
all 10722
+ 10242 57
+ 750 10724
+ 10725 768
= 10726 8
+ 61 10725
+ 10728 1123
= 10729 372
imp 10727 10730
imp 870 10731
all 10732
all 10733
* 2302 362
+ 10735 57
+ 770 10736
+ 10737 113
= 10738 8
+ 61 10737
+ 10740 810
= 10741 372
imp 10739 10742
imp 870 10743
all 10744
all 10745
all 10746
spec 899 10700 912
spec 10747 2476 10748
spec 10734 57 10749
spec 10723 10199 10750
spec 10713 0 10751
mp 850 10752 918
+ 10699 2308
= 10754 10198
+ 10705 732
= 10756 10218
+ 61 10705
+ 10758 2526
= 10759 10279
imp 10757 10760
imp 850 10761
+ 10714 747
= 10763 8
+ 61 10714
+ 10765 926
= 10766 865
imp 10764 10767
imp 850 10768
all 10769
+ 10724 767
= 10771 8
+ 61 10724
+ 10773 935
= 10774 372
imp 10772 10775
imp 870 10776
all 10777
all 10778
+ 10736 113
= 10780 8
+ 61 10736
+ 10782 810
= 10783 372
imp 10781 10784
imp 870 10785
all 10786
all 10787
all 10788
spec 899 10699 912
spec 10789 2308 10790
spec 10779 57 10791
spec 10770 10198 10792
spec 10762 8 10793
mp 850 10794 918
+ 10320 57
+ 10796 980
= 10797 10323
imp 2412 10798
imp 4942 10799
= 10797 10327
imp 2418 10801
imp 4942 10802
all 10803
= 4941 20
= 10797 372
imp 2418 10806
imp 10805 10807
all 10808
all 10809
+ 10796 810
= 10811 372
imp 998 10812
imp 10805 10813
all 10814
all 10815
all 10816
+ 10320 128
+ 10818 810
= 10819 372
imp 366 10820
imp 10805 10821
all 10822
all 10823
all 10824
all 10825
+ 2302 237
= 10827 20
+ 10818 370
= 10829 372
imp 366 10830
imp 10828 10831
all 10832
all 10833
all 10834
all 10835
all 10836
spec 381 2302 591
spec 10837 1 10838
spec 10826 57 10839
spec 10817 57 10840
spec 10810 2302 10841
spec 10804 2302 10842
spec 10800 20 10843
mp 4942 10844 4972
mp 2412 10845 2441
mp 10755 10795 10846
mp 10704 10753 10847
= 10188 10701
+ 722 10706
= 10132 10850
+ 10850 0
= 10195 10852
imp 1248 10853
imp 10851 10854
= 10152 8
+ 10152 57
= 10857 11
imp 1248 10858
imp 10856 10859
all 10860
= 10173 8
+ 10173 20
= 10863 11
imp 281 10864
imp 10862 10865
all 10866
all 10867
spec 351 10188 591
spec 10868 57 10869
spec 10861 10701 10870
spec 10855 2477 10871
= 10132 0
+ 57 10138
+ 57 10131
= 10875 0
+ 722 10206
+ 61 10877
+ 2477 10878
+ 2476 10877
= 10880 10700
+ 723 10215
+ 733 10882
= 10883 10706
+ 61 10882
+ 2486 10885
= 10886 10709
imp 10884 10887
imp 923 10888
+ 724 10230
+ 748 10890
= 10891 8
+ 61 10890
+ 1115 10893
= 10894 865
imp 10892 10895
imp 923 10896
all 10897
+ 750 10243
+ 768 10899
= 10900 8
+ 61 10899
+ 1123 10902
= 10903 372
imp 10901 10904
imp 942 10905
all 10906
all 10907
spec 2517 10877 2518
spec 10908 57 10909
spec 10898 10700 10910
spec 10889 0 10911
mp 923 10912 978
+ 2308 10206
= 10914 10699
+ 732 10215
= 10916 10705
+ 61 10215
+ 2526 10918
= 10919 10758
imp 10917 10920
imp 923 10921
+ 747 10230
= 10923 8
+ 61 10230
+ 926 10925
= 10926 865
imp 10924 10927
imp 923 10928
all 10929
+ 767 10243
= 10931 8
+ 61 10243
+ 935 10933
= 10934 372
imp 10932 10935
imp 942 10936
all 10937
all 10938
spec 2550 10206 2551
spec 10939 57 10940
spec 10930 10699 10941
spec 10922 8 10942
mp 923 10943 978
+ 980 10321
= 10945 10796
imp 850 10946
imp 10319 10947
= 10945 10327
imp 987 10949
imp 10319 10950
all 10951
= 10945 372
imp 987 10953
imp 10332 10954
all 10955
all 10956
+ 980 10338
= 10958 372
imp 998 10959
imp 10332 10960
all 10961
all 10962
all 10963
spec 10353 57 10354
spec 10964 1 10965
spec 10957 2302 10966
spec 10952 57 10967
spec 10948 20 10968
mp 10319 10969 10360
mp 850 10970 918
mp 10915 10944 10971
mp 10881 10913 10972
= 10138 10878
= 10131 0
= 10875 2565
imp 10975 10976
imp 1247 10977
= 10151 0
+ 57 10151
= 10980 11
imp 10979 10981
imp 1232 10982
all 10983
spec 1242 10138 1243
spec 10984 2477 10985
spec 10978 10878 10986
mp 2563 10987 2585
+ 10208 2480
+ 10207 2479
= 10990 10877
+ 10216 1362
= 10992 10882
+ 10222 2487
= 10994 10885
imp 10993 10995
imp 923 10996
+ 10231 1370
= 10998 8
+ 10235 2494
= 11000 865
imp 10999 11001
imp 923 11002
all 11003
+ 10244 1382
= 11005 8
+ 10248 2502
= 11007 372
imp 11006 11008
imp 942 11009
all 11010
all 11011
+ 10735 1
+ 766 11013
+ 11014 113
= 11015 8
+ 54 11014
+ 11017 956
= 11018 372
imp 11016 11019
imp 942 11020
all 11021
all 11022
all 11023
spec 971 10207 972
spec 11024 2479 11025
spec 11012 57 11026
spec 11004 10877 11027
spec 10997 0 11028
mp 923 11029 978
+ 10206 2478
= 11031 10206
+ 10215 1048
= 11033 10215
+ 10277 2527
= 11035 10918
imp 11034 11036
imp 923 11037
+ 10230 1056
= 11039 8
+ 10286 1477
= 11041 865
imp 11040 11042
imp 923 11043
all 11044
+ 10243 1068
= 11046 8
+ 10295 1485
= 11048 372
imp 11047 11049
imp 942 11050
all 11051
all 11052
+ 11013 113
= 11054 8
+ 54 11013
+ 11056 956
= 11057 372
imp 11055 11058
imp 942 11059
all 11060
all 11061
all 11062
spec 971 10206 972
spec 11063 2478 11064
spec 11053 57 11065
spec 11045 10206 11066
spec 11038 8 11067
mp 923 11068 978
+ 10321 1193
= 11070 10321
imp 745 11071
imp 4942 11072
= 11070 10327
imp 1521 11074
imp 4942 11075
all 11076
= 11070 372
imp 1521 11078
imp 10805 11079
all 11080
all 11081
+ 10321 810
= 11083 372
imp 1532 11084
imp 10805 11085
all 11086
all 11087
all 11088
spec 10826 1 10839
spec 11089 1 11090
spec 11082 2302 11091
spec 11077 1 11092
spec 11073 20 11093
mp 4942 11094 4972
mp 745 11095 845
mp 11032 11069 11096
mp 10991 11030 11097
+ 736 10216
= 10101 11099
+ 11099 0
= 10131 11101
imp 2564 11102
imp 11100 11103
= 10116 8
= 10151 11
imp 2569 11106
imp 11105 11107
all 11108
= 10171 8
+ 10171 20
= 11111 11
imp 281 11112
imp 11110 11113
all 11114
all 11115
spec 351 10128 591
spec 11116 11 11117
spec 11109 10208 11118
spec 11104 2480 11119
mp 10365 11120 10693
mp 2562 11121 2782
subst 10975 10989 10878 11098 11122
mp 10974 10988 11123
subst 10876 10879 10701 10973 11124
spec 353 10138 591
subst 10873 10874 10701 11125 11126
mp 10849 10872 11127
mp 2563 11128 2585
subst 10196 10702 10200 10848 11129
subst 10196 10200 10187 10698 11130
mp 10193 10194 11131
intro 11132
mp 10150 10191 11133
+ 10140 0
= 11135 10101
imp 11136 95
all 11137
imp 11138 95
+ 10154 0
= 11140 10116
imp 11141 95
all 11142
imp 11143 95
+ 10116 8
= 10160 11145
imp 11146 95
all 11147
imp 11148 95
imp 10121 11149
imp 11144 11150
+ 10380 0
= 11152 10171
imp 11153 95
all 11154
imp 11155 95
+ 10382 0
+ 10171 8
= 11157 11158
imp 11159 95
all 11160
imp 11161 95
imp 109 11162
imp 11156 11163
all 11164
+ 238 235
+ 11166 0
= 11167 113
imp 11168 95
all 11169
imp 11170 95
+ 11166 20
+ 11172 0
= 11173 136
imp 11174 95
all 11175
imp 11176 95
imp 109 11177
imp 11171 11178
all 11179
all 11180
spec 145 10186 591
spec 11181 10128 11182
spec 11165 10128 11183
spec 11151 11 11184
= 11140 3224
imp 11186 95
all 11187
imp 11188 95
imp 178 11189
imp 7963 11190
= 236 237
imp 11192 95
all 11193
imp 11194 95
= 2130 2123
imp 11196 95
all 11197
imp 11198 95
imp 109 11199
imp 11195 11200
all 11201
spec 2153 20 2154
spec 11202 185 11203
spec 11191 20 11204
mp 303 11205 591
mp 322 11206 591
mp 11139 11185 11207
mp 10114 11208 591
mp 10146 11134 11209
mp 10137 10139 11210
intro 11211
mp 10115 10130 11212
intro 11213
intro 11214
gen 11215
gen 11216
gen 11217
spec 10109 237 11218
spec 10100 128 11219
spec 10092 113 11220
mp 8006 11221 591
mp 603 11222 591
mp 564 591 11223
mp 281 10081 11224
intro 11225
imp 545 3295
= 3279 2131
imp 11228 3305
all 11229
= 3301 21
imp 11231 3315
all 11232
all 11233
= 114 21
imp 11235 3324
all 11236
all 11237
all 11238
imp 3223 95
= 3231 8
imp 11241 95
all 11242
imp 11243 95
imp 11244 95
= 11 365
imp 11246 95
all 11247
imp 11248 95
imp 11245 11249
spec 343 21 591
spec 11250 113 11251
+ 345 128
s 11253
+ 11254 0
= 11255 11253
imp 11256 95
all 11257
imp 11258 95
+ 21 113
spec 173 11260 591
+ 3224 2261
+ 11262 0
= 11263 11253
imp 11264 95
all 11265
imp 11266 95
= 11255 11262
imp 11268 95
all 11269
imp 11270 95
+ 365 237
s 11272
+ 11273 0
+ 3195 2460
= 11274 11275
imp 11276 95
all 11277
imp 11278 95
+ 11275 0
= 11280 8
imp 11281 95
all 11282
imp 11283 95
= 11274 8
imp 11285 95
all 11286
imp 11287 95
imp 11284 11288
imp 11279 11289
+ 544 362
s 11291
+ 11292 0
= 11293 20
imp 11294 95
all 11295
imp 11296 95
= 11293 8
imp 11298 95
all 11299
imp 11300 95
imp 109 11301
imp 11297 11302
all 11303
+ 114 2200
s 11260
spec 126 11306 591
spec 11304 11305 11307
spec 11290 11260 11308
+ 11306 0
= 11310 11305
spec 11269 0 591
+ 11254 8
= 11313 0
= 0 11262
= 11262 0
+ 61 1360
+ 54 2447
+ 11317 11318
+ 1360 2447
= 11320 727
+ 723 2329
+ 1369 11322
= 11323 757
+ 61 1369
+ 54 11322
+ 11325 11326
= 11327 3410
imp 11324 11328
imp 850 11329
+ 724 2339
+ 1381 11331
= 11332 8
+ 61 1381
+ 54 11331
+ 11334 11335
= 11336 865
imp 11333 11337
imp 850 11338
all 11339
+ 750 2350
+ 1394 11341
= 11342 8
+ 61 1394
+ 54 11341
+ 11344 11345
= 11346 372
imp 11343 11347
imp 870 11348
all 11349
all 11350
+ 61 1410
+ 11352 810
= 11353 372
imp 1412 11354
imp 870 11355
all 11356
all 11357
all 11358
spec 899 1360 912
spec 11359 2447 11360
spec 11351 57 11361
spec 11340 727 11362
spec 11330 0 11363
mp 850 11364 918
+ 1359 2317
= 11366 726
+ 1368 2329
= 11368 756
+ 1431 2332
= 11370 856
imp 11369 11371
imp 923 11372
+ 1380 2339
= 11374 8
+ 1439 2342
= 11376 865
imp 11375 11377
imp 923 11378
all 11379
+ 1393 2350
= 11381 8
+ 1448 2353
= 11383 372
imp 11382 11384
imp 942 11385
all 11386
all 11387
spec 2052 2317 2053
spec 11388 57 11389
spec 11380 726 11390
spec 11373 8 11391
mp 923 11392 978
= 7831 725
= 7839 929
imp 6932 11395
imp 923 11396
= 6933 8
+ 1484 2388
= 11399 865
imp 11398 11400
imp 923 11401
all 11402
+ 1493 2397
= 11404 372
imp 6940 11405
imp 942 11406
all 11407
all 11408
spec 1510 732 1511
spec 11409 57 11410
spec 11403 725 11411
spec 11397 20 11412
mp 923 11413 978
spec 6973 113 6985
mp 850 11415 918
mp 923 11416 978
mp 11394 11414 11417
mp 11367 11393 11418
mp 11321 11365 11419
= 2200 11318
= 114 11317
+ 722 1369
= 3224 11423
= 2261 0
+ 11423 0
= 11262 11426
imp 11425 11427
imp 11424 11428
= 3195 8
= 2460 0
= 11275 11
imp 11431 11432
imp 11430 11433
all 11434
+ 362 113
= 11436 8
+ 11436 20
= 11438 11
imp 281 11439
imp 11437 11440
all 11441
all 11442
spec 351 114 591
spec 11443 2200 11444
spec 11435 11317 11445
spec 11429 11318 11446
= 3224 0
+ 1361 3558
+ 1360 3557
= 11450 1360
+ 1374 3565
= 11452 11325
imp 9002 11453
imp 923 11454
= 9003 8
+ 1386 3573
= 11457 865
imp 11456 11458
imp 923 11459
all 11460
+ 1399 3582
= 11462 372
imp 9010 11463
imp 942 11464
all 11465
all 11466
+ 1413 956
= 11468 372
imp 1412 11469
imp 942 11470
all 11471
all 11472
all 11473
spec 971 1360 972
spec 11474 3557 11475
spec 11467 57 11476
spec 11461 1360 11477
spec 11455 0 11478
mp 923 11479 978
+ 1431 3602
= 11481 1431
imp 2026 11482
imp 745 11483
= 9041 779
imp 2032 11485
imp 745 11486
all 11487
= 9045 372
imp 2039 11489
imp 784 11490
all 11491
all 11492
spec 1465 1049 1466
spec 11493 1 11494
spec 11488 1359 11495
spec 11484 8 11496
mp 745 11497 845
mp 2024 11498 2087
mp 11451 11480 11499
= 3224 1554
imp 105 11501
imp 1553 11502
spec 1570 0 1571
spec 3199 1361 11504
spec 11503 3558 11505
mp 1551 11506 1630
mp 3627 11507 3839
subst 11448 11449 11317 11500 11508
mp 11422 11447 11509
= 2570 0
+ 1047 4224
+ 1046 4223
= 11513 2447
+ 1055 4228
= 11515 11322
+ 1061 4231
= 11517 11326
imp 11516 11518
imp 745 11519
+ 1067 4236
= 11521 8
+ 1073 4239
= 11523 779
imp 11522 11524
imp 745 11525
all 11526
+ 1080 4245
= 11528 8
+ 1086 4248
= 11530 372
imp 11529 11531
imp 784 11532
all 11533
all 11534
spec 1104 4223 1105
spec 11535 1 11536
spec 11527 2447 11537
spec 11520 0 11538
mp 745 11539 845
= 2492 2329
= 2495 2332
imp 11541 11542
imp 923 11543
= 2503 865
imp 2501 11545
imp 923 11546
all 11547
+ 787 1395
= 11549 8
+ 1132 4267
= 11551 372
imp 11550 11552
imp 942 11553
all 11554
all 11555
spec 1147 1362 1148
spec 11556 57 11557
spec 11548 2317 11558
spec 11544 8 11559
mp 923 11560 978
= 2533 2380
imp 1157 11562
imp 923 11563
= 2538 865
imp 1164 11565
imp 923 11566
all 11567
+ 945 1494
= 11569 372
imp 1172 11570
imp 942 11571
all 11572
all 11573
spec 963 1048 973
spec 11574 57 11575
spec 11568 732 11576
spec 11564 20 11577
mp 923 11578 978
mp 1155 11579 1220
mp 2485 11561 11580
mp 11514 11540 11581
= 2570 1228
imp 2569 11583
imp 1227 11584
+ 57 365
= 11586 11
imp 1020 11587
imp 1232 11588
all 11589
spec 1242 21 1243
spec 11590 1047 11591
spec 11585 4224 11592
mp 1225 11593 1290
mp 4281 11594 4417
subst 11511 11512 11318 11582 11595
spec 353 21 591
subst 11425 2474 11318 11596 11597
mp 11421 11510 11598
subst 11316 11319 3403 11420 11599
refl 11305
law 11601
subst 11315 11305 3403 11600 11602
+ 728 3558
+ 762 3565
= 11605 3410
imp 3856 11606
imp 923 11607
+ 6502 3573
= 11609 865
imp 3864 11610
imp 923 11611
all 11612
+ 6509 3582
= 11614 372
imp 3874 11615
imp 942 11616
all 11617
all 11618
+ 6517 956
= 11620 372
imp 3886 11621
imp 942 11622
all 11623
all 11624
all 11625
spec 971 727 972
spec 11626 3557 11627
spec 11619 57 11628
spec 11613 727 11629
spec 11608 0 11630
mp 923 11631 978
mp 3854 11632 3970
= 11306 728
= 11254 6453
+ 6453 0
= 11313 11636
imp 105 11637
imp 11635 11638
= 11273 8
+ 11273 20
= 11641 11
imp 281 11642
imp 11640 11643
all 11644
= 11292 8
+ 11292 20
= 11647 11
imp 281 11648
imp 11646 11649
all 11650
all 11651
spec 351 11306 591
spec 11652 0 11653
spec 11645 728 11654
spec 11639 3558 11655
= 11254 0
+ 57 11260
+ 57 11253
= 11659 0
+ 1047 4083
+ 1061 4089
= 11662 762
imp 4009 11663
imp 745 11664
+ 1073 4096
= 11666 779
imp 4017 11667
imp 745 11668
all 11669
+ 1086 4104
= 11671 372
imp 4026 11672
imp 784 11673
all 11674
all 11675
spec 1104 4002 1105
spec 11676 1 11677
spec 11670 727 11678
spec 11665 0 11679
mp 745 11680 845
mp 4006 11681 4066
= 11260 4083
= 11253 0
= 11659 1228
imp 11684 11685
imp 1227 11686
= 11272 0
+ 57 11272
= 11689 11
imp 11688 11690
imp 1232 11691
all 11692
spec 1242 11260 1243
spec 11693 1047 11694
spec 11687 4083 11695
mp 1225 11696 1290
+ 4224 1361
+ 4223 1360
= 11699 4002
+ 4228 1369
= 11701 4007
+ 4231 1374
= 11703 4089
imp 11702 11704
imp 745 11705
+ 4236 1381
= 11707 8
+ 4239 1386
= 11709 779
imp 11708 11710
imp 745 11711
all 11712
+ 4245 1394
= 11714 8
+ 4248 1399
= 11716 372
imp 11715 11717
imp 784 11718
all 11719
all 11720
+ 9634 113
= 11722 8
+ 9668 810
= 11724 372
imp 11723 11725
imp 784 11726
all 11727
all 11728
all 11729
spec 826 4223 839
spec 11730 1360 11731
spec 11721 1 11732
spec 11713 4002 11733
spec 11706 0 11734
mp 745 11735 845
+ 1362 1359
= 11737 738
+ 2494 1431
= 11739 3062
imp 7101 11740
imp 850 11741
= 7102 8
+ 2502 1439
= 11744 865
imp 11743 11745
imp 850 11746
all 11747
+ 4267 1448
= 11749 372
imp 7109 11750
imp 870 11751
all 11752
all 11753
+ 9690 810
= 11755 372
imp 4352 11756
imp 870 11757
all 11758
all 11759
all 11760
spec 899 1362 912
spec 11761 1359 11762
spec 11754 57 11763
spec 11748 738 11764
spec 11742 8 11765
mp 850 11766 918
+ 1048 737
= 11768 737
+ 1477 1476
= 11770 927
imp 7140 11771
imp 850 11772
= 7141 8
= 7143 865
imp 11774 11775
imp 850 11776
all 11777
= 7149 372
imp 7148 11779
imp 870 11780
all 11781
all 11782
spec 4390 737 4391
spec 11783 57 11784
spec 11778 737 11785
spec 11773 20 11786
mp 850 11787 918
spec 7179 113 7199
mp 923 11789 978
mp 745 11790 845
mp 11769 11788 11791
mp 11738 11767 11792
mp 11700 11736 11793
= 345 9612
+ 9612 0
= 11253 11796
imp 1559 11797
imp 11795 11798
= 11272 11
imp 3540 11800
imp 366 11801
all 11802
= 544 8
+ 544 20
= 11805 11
imp 281 11806
imp 11804 11807
all 11808
all 11809
spec 351 21 591
spec 11810 113 11811
spec 11803 4224 11812
spec 11799 1361 11813
mp 4281 11814 4417
mp 1551 11815 1630
subst 11684 11698 4083 11794 11816
mp 11683 11697 11817
subst 11660 11661 728 11682 11818
spec 353 11260 591
subst 11657 11658 728 11819 11820
mp 11634 11656 11821
mp 3627 11822 3839
subst 11314 11604 3403 11633 11823
subst 11314 3403 11305 11603 11824
mp 11311 11312 11825
intro 11826
mp 11271 11309 11827
+ 3224 0
= 11829 345
imp 11830 95
all 11831
imp 11832 95
+ 3195 0
= 11834 365
imp 11835 95
all 11836
imp 11837 95
+ 365 8
= 11280 11839
imp 11840 95
all 11841
imp 11842 95
imp 11244 11843
imp 11838 11844
+ 11436 0
= 11846 544
imp 11847 95
all 11848
imp 11849 95
+ 11438 0
+ 544 8
= 11851 11852
imp 11853 95
all 11854
imp 11855 95
imp 109 11856
imp 11850 11857
all 11858
+ 611 128
+ 11860 0
= 11861 113
imp 11862 95
all 11863
imp 11864 95
+ 11860 20
+ 11866 0
= 11867 136
imp 11868 95
all 11869
imp 11870 95
imp 109 11871
imp 11865 11872
all 11873
all 11874
spec 145 114 591
spec 11875 21 11876
spec 11859 2200 11877
spec 11845 113 11878
= 11834 8
imp 11880 95
all 11881
imp 11882 95
imp 11448 11883
spec 111 114 591
spec 11884 21 11885
mp 11235 11886 591
mp 11833 11879 11887
mp 3223 11888 591
mp 11267 11828 11889
mp 11259 11261 11890
intro 11891
mp 11240 11252 11892
intro 11893
gen 11894
gen 11895
gen 11896
gen 11897
spec 11239 237 11898
spec 11234 128 11899
spec 11230 113 11900
spec 11227 0 11901
mp 550 11902 591
mp 548 591 11903
mp 565 11226 11904
intro 11905
imp 530 3295
imp 608 11907
imp 3300 3305
imp 620 11909
all 11910
imp 3309 3315
imp 322 11912
all 11913
all 11914
imp 3320 3324
imp 322 11916
all 11917
all 11918
all 11919
+ 113 3344
+ 11921 128
s 11922
+ 11923 0
= 11924 11922
imp 11925 95
all 11926
imp 11927 95
+ 20 3299
+ 11929 113
spec 173 11930 591
+ 9 128
+ 11932 2261
+ 11933 0
= 11934 11922
imp 11935 95
all 11936
imp 11937 95
= 11924 11933
imp 11939 95
all 11940
imp 11941 95
+ 128 3359
+ 11943 237
s 11944
+ 11945 0
+ 160 237
+ 11947 2460
= 11946 11948
imp 11949 95
all 11950
imp 11951 95
+ 11948 0
= 11953 8
imp 11954 95
all 11955
imp 11956 95
= 11946 8
imp 11958 95
all 11959
imp 11960 95
imp 11957 11961
imp 11952 11962
+ 237 3454
+ 11964 362
s 11965
+ 11966 0
= 11967 20
imp 11968 95
all 11969
imp 11970 95
= 11967 8
imp 11972 95
all 11973
imp 11974 95
imp 109 11975
imp 11971 11976
all 11977
+ 185 113
+ 11979 2200
s 11930
spec 126 11981 591
spec 11978 11980 11982
spec 11963 11930 11983
+ 11981 1
= 11985 11980
spec 11940 1 591
+ 11923 1
= 11988 0
+ 722 2320
+ 61 11990
= 0 11933
= 11933 0
+ 736 1689
+ 61 11994
+ 11995 11318
+ 11994 2447
= 11997 11990
+ 355 1695
+ 11999 11322
= 12000 4732
+ 61 11999
+ 12002 11326
+ 61 4732
= 12003 12004
imp 12001 12005
imp 850 12006
+ 731 1705
+ 12008 11331
= 12009 8
+ 61 12008
+ 12011 11335
= 12012 865
imp 12010 12013
imp 850 12014
all 12015
+ 746 1716
+ 12017 11341
= 12018 8
+ 61 12017
+ 12020 11345
= 12021 372
imp 12019 12022
imp 870 12023
all 12024
all 12025
+ 766 1728
+ 12027 113
= 12028 8
+ 61 12027
+ 12030 810
= 12031 372
imp 12029 12032
imp 870 12033
all 12034
all 12035
all 12036
spec 899 11994 912
spec 12037 2447 12038
spec 12026 57 12039
spec 12016 11990 12040
spec 12007 0 12041
mp 850 12042 918
+ 1689 2317
= 12044 2320
+ 1695 2329
= 12046 4731
+ 2333 2332
+ 61 4731
= 12048 12049
imp 12047 12050
imp 923 12051
+ 1705 2339
= 12053 8
+ 2343 2342
= 12055 865
imp 12054 12056
imp 923 12057
all 12058
+ 1716 2350
= 12060 8
+ 54 1716
+ 12062 2353
= 12063 372
imp 12061 12064
imp 942 12065
all 12066
all 12067
+ 54 1728
+ 12069 956
= 12070 372
imp 1773 12071
imp 942 12072
all 12073
all 12074
all 12075
spec 971 1689 972
spec 12076 2317 12077
spec 12068 57 12078
spec 12059 2320 12079
spec 12052 8 12080
mp 923 12081 978
= 2971 4730
+ 1792 2380
= 12084 7729
imp 12083 12085
imp 923 12086
+ 1799 2388
= 12088 865
imp 2979 12089
imp 923 12090
all 12091
+ 1715 786
= 12093 8
+ 1807 2397
= 12095 372
imp 12094 12096
imp 942 12097
all 12098
all 12099
spec 1823 732 1824
spec 12100 57 12101
spec 12092 2319 12102
spec 12087 20 12103
mp 923 12104 978
spec 3006 113 3018
mp 850 12106 918
mp 2412 12107 2441
mp 2965 12105 12108
mp 12045 12082 12109
mp 11998 12043 12110
= 11979 11995
+ 722 11999
= 11932 12113
+ 12113 0
= 11933 12115
imp 11425 12116
imp 12114 12117
= 11947 8
= 11948 11
imp 11431 12120
imp 12119 12121
all 12122
+ 258 362
= 12124 8
+ 12124 20
= 12126 11
imp 281 12127
imp 12125 12128
all 12129
all 12130
spec 351 11979 591
spec 12131 2200 12132
spec 12123 11995 12133
spec 12118 11318 12134
= 11932 0
+ 61 1046
+ 12137 1361
+ 1046 1360
= 12139 11994
+ 1055 1369
= 12141 11999
+ 61 1055
+ 12143 1374
= 12144 12002
imp 12142 12145
imp 850 12146
+ 1067 1381
= 12148 8
+ 5325 1386
= 12150 865
imp 12149 12151
imp 850 12152
all 12153
+ 1080 1394
= 12155 8
+ 5332 1399
= 12157 372
imp 12156 12158
imp 870 12159
all 12160
all 12161
+ 5340 810
= 12163 372
imp 1096 12164
imp 870 12165
all 12166
all 12167
all 12168
spec 899 1046 912
spec 12169 1360 12170
spec 12162 57 12171
spec 12154 11994 12172
spec 12147 0 12173
mp 850 12174 918
= 2801 2333
imp 1928 12176
imp 745 12177
= 2806 779
imp 1935 12179
imp 745 12180
all 12181
+ 1132 1448
= 12183 372
imp 1943 12184
imp 784 12185
all 12186
all 12187
+ 1140 810
= 12189 372
imp 882 12190
imp 784 12191
all 12192
all 12193
all 12194
spec 826 733 839
spec 12195 1359 12196
spec 12188 1 12197
spec 12182 1689 12198
spec 12178 8 12199
mp 745 12200 845
mp 1926 12201 1976
mp 12140 12175 12202
= 185 12137
= 9 5262
+ 5262 0
= 11932 12206
imp 1559 12207
imp 12205 12208
= 11947 11
imp 3540 12210
imp 7540 12211
all 12212
spec 7550 113 7551
spec 12213 12137 12214
spec 12209 1361 12215
+ 1047 3558
+ 1046 3557
= 12218 1046
+ 1061 3565
= 12220 12143
imp 5538 12221
imp 923 12222
= 5539 8
= 5541 865
imp 12224 12225
imp 923 12226
all 12227
= 5547 372
imp 5546 12229
imp 942 12230
all 12231
all 12232
spec 4040 3557 4041
spec 12233 57 12234
spec 12228 1046 12235
spec 12223 0 12236
mp 923 12237 978
+ 1115 3602
= 12239 1115
imp 1114 12240
imp 745 12241
= 5576 779
imp 1122 12243
imp 745 12244
all 12245
= 5580 372
imp 1131 12247
imp 784 12248
all 12249
all 12250
spec 12195 1049 12196
spec 12251 1 12252
spec 12246 733 12253
spec 12242 8 12254
mp 745 12255 845
mp 1112 12256 1221
mp 12219 12238 12257
= 1043 1228
imp 105 12259
imp 1227 12260
spec 1241 1047 7602
spec 12261 3558 12262
mp 1225 12263 1290
mp 3627 12264 3839
subst 7556 12217 12137 12258 12265
subst 7555 221 12137 12266 7634
mp 12204 12216 12267
mp 1551 12268 1630
subst 12136 12138 11995 12203 12269
mp 12112 12135 12270
mp 11421 12271 11598
subst 11993 11996 11991 12111 12272
refl 11980
law 12274
subst 11992 11980 11991 12273 12275
+ 11991 3851
+ 11990 3557
= 12278 11990
+ 12004 3857
= 12280 12004
imp 6308 12281
imp 850 12282
= 6309 8
+ 4818 3866
= 12285 865
imp 12284 12286
imp 850 12287
all 12288
+ 61 6266
+ 12290 3876
= 12291 372
imp 6317 12292
imp 870 12293
all 12294
all 12295
+ 6277 113
= 12297 8
+ 61 6277
+ 12299 810
= 12300 372
imp 12298 12301
imp 870 12302
all 12303
all 12304
all 12305
spec 899 11990 912
spec 12306 3557 12307
spec 12296 57 12308
spec 12289 11990 12309
spec 12283 0 12310
mp 850 12311 918
+ 2320 1049
= 12313 2320
+ 12049 3602
= 12315 12049
imp 6350 12316
imp 850 12317
= 6351 8
= 6353 865
imp 12319 12320
imp 850 12321
all 12322
= 6360 372
imp 6358 12324
imp 870 12325
all 12326
all 12327
+ 6276 113
= 12329 8
+ 6367 810
= 12331 372
imp 12330 12332
imp 870 12333
all 12334
all 12335
all 12336
spec 899 2320 912
spec 12337 1049 12338
spec 12328 57 12339
spec 12323 2320 12340
spec 12318 8 12341
mp 850 12342 918
= 7721 2319
= 7730 7729
imp 4899 12345
imp 850 12346
= 4900 8
= 6390 865
imp 12348 12349
imp 850 12350
all 12351
= 6395 372
imp 4909 12353
imp 870 12354
all 12355
all 12356
+ 4776 113
= 12358 8
+ 6400 810
= 12360 372
imp 12359 12361
imp 870 12362
all 12363
all 12364
all 12365
spec 899 2319 912
spec 12366 1048 12367
spec 12357 57 12368
spec 12352 2319 12369
spec 12347 20 12370
mp 850 12371 918
spec 4946 113 4969
mp 850 12373 918
mp 4942 12374 4972
mp 12344 12372 12375
mp 12314 12343 12376
mp 12279 12312 12377
= 11981 11991
= 11923 4733
+ 4733 0
= 11988 12381
imp 3976 12382
imp 12380 12383
= 11945 8
+ 11945 1
= 12386 11
imp 3976 12387
imp 12385 12388
all 12389
= 11966 8
+ 11966 20
= 12392 11
imp 281 12393
imp 12391 12394
all 12395
all 12396
spec 351 11981 591
spec 12397 1 12398
spec 12390 11991 12399
spec 12384 3851 12400
= 11923 0
+ 57 11930
+ 57 11922
= 12404 0
+ 1047 3403
+ 1046 727
= 12407 11990
+ 1061 3410
= 12409 12004
imp 6499 12410
imp 923 12411
= 6500 8
+ 1073 3865
= 12414 865
imp 12413 12415
imp 923 12416
all 12417
+ 1086 3875
= 12419 372
imp 6508 12420
imp 942 12421
all 12422
all 12423
spec 4040 727 4041
spec 12424 57 12425
spec 12418 11990 12426
spec 12412 0 12427
mp 923 12428 978
+ 733 726
= 12430 2320
+ 1115 856
= 12432 12049
imp 6538 12433
imp 923 12434
= 6539 8
= 6541 865
imp 12436 12437
imp 923 12438
all 12439
= 6547 372
imp 6546 12441
imp 942 12442
all 12443
all 12444
spec 1147 726 1148
spec 12445 57 12446
spec 12440 2320 12447
spec 12435 8 12448
mp 923 12449 978
= 7795 7729
imp 6565 12451
imp 923 12452
= 6567 865
imp 2387 12454
imp 923 12455
all 12456
= 6573 372
imp 6572 12458
imp 942 12459
all 12460
all 12461
spec 963 725 973
spec 12462 57 12463
spec 12457 2319 12464
spec 12453 20 12465
mp 923 12466 978
spec 2417 113 2430
mp 923 12468 978
mp 2412 12469 2441
mp 2370 12467 12470
mp 12431 12450 12471
mp 12408 12429 12472
= 11930 3403
= 11922 0
= 12404 1228
imp 12475 12476
imp 1227 12477
= 11944 0
+ 57 11944
= 12480 11
imp 12479 12481
imp 1232 12482
all 12483
spec 1242 11930 1243
spec 12484 1047 12485
spec 12478 3403 12486
mp 1225 12487 1290
+ 61 2447
+ 12489 1361
+ 2447 1360
= 12491 727
+ 11322 1369
= 12493 757
+ 61 11322
+ 12495 1374
= 12496 3410
imp 12494 12497
imp 850 12498
+ 11331 1381
= 12500 8
+ 61 11331
+ 12502 1386
= 12503 865
imp 12501 12504
imp 850 12505
all 12506
+ 11341 1394
= 12508 8
+ 61 11341
+ 12510 1399
= 12511 372
imp 12509 12512
imp 870 12513
all 12514
all 12515
+ 789 804
+ 770 12517
+ 12518 113
= 12519 8
+ 61 12518
+ 12521 810
= 12522 372
imp 12520 12523
imp 870 12524
all 12525
all 12526
all 12527
spec 899 2447 912
spec 12528 1360 12529
spec 12516 57 12530
spec 12507 727 12531
spec 12499 0 12532
mp 850 12533 918
+ 2317 1359
= 12535 726
+ 2329 1368
= 12537 756
+ 2332 1431
= 12539 856
imp 12538 12540
imp 850 12541
+ 2339 1380
= 12543 8
+ 2342 1439
= 12545 865
imp 12544 12546
imp 850 12547
all 12548
+ 2350 1393
= 12550 8
+ 2353 1448
= 12552 372
imp 12551 12553
imp 870 12554
all 12555
all 12556
+ 12517 113
= 12558 8
+ 61 12517
+ 12560 810
= 12561 372
imp 12559 12562
imp 870 12563
all 12564
all 12565
all 12566
spec 899 2317 912
spec 12567 1359 12568
spec 12557 57 12569
spec 12549 726 12570
spec 12542 8 12571
mp 850 12572 918
= 8092 929
imp 925 12574
imp 850 12575
+ 2388 1484
= 12577 865
imp 934 12578
imp 850 12579
all 12580
+ 2397 1493
= 12582 372
imp 944 12583
imp 870 12584
all 12585
all 12586
+ 61 804
+ 12588 810
= 12589 372
imp 954 12590
imp 870 12591
all 12592
all 12593
all 12594
spec 899 732 912
spec 12595 737 12596
spec 12587 57 12597
spec 12581 725 12598
spec 12576 20 12599
mp 850 12600 918
mp 921 12601 1012
mp 12536 12573 12602
mp 12492 12534 12603
= 11929 12489
+ 722 11322
= 11921 12606
+ 12606 0
= 11922 12608
imp 1559 12609
imp 12607 12610
= 11943 8
= 11944 11
imp 3540 12613
imp 12612 12614
all 12615
= 11964 8
+ 11964 20
= 12618 11
imp 281 12619
imp 12617 12620
all 12621
all 12622
spec 351 11929 591
spec 12623 113 12624
spec 12616 12489 12625
spec 12611 1361 12626
= 11921 0
+ 1364 3468
+ 1363 734
= 12630 2447
+ 1371 749
= 12632 11322
+ 1375 3474
= 12634 12495
imp 12633 12635
imp 923 12636
+ 1383 769
= 12638 8
+ 1387 3481
= 12640 865
imp 12639 12641
imp 923 12642
all 12643
+ 1396 788
= 12645 8
+ 1400 3489
= 12647 372
imp 12646 12648
imp 942 12649
all 12650
all 12651
+ 4321 956
= 12653 372
imp 4320 12654
imp 942 12655
all 12656
all 12657
all 12658
spec 971 1363 972
spec 12659 734 12660
spec 12652 57 12661
spec 12644 2447 12662
spec 12637 0 12663
mp 923 12664 978
+ 1362 733
= 12666 2317
+ 1370 748
= 12668 2329
+ 1432 853
= 12670 2332
imp 12669 12671
imp 923 12672
+ 1382 768
= 12674 8
+ 1440 862
= 12676 865
imp 12675 12677
imp 923 12678
all 12679
+ 1395 787
= 12681 8
+ 1449 873
= 12683 372
imp 12682 12684
imp 942 12685
all 12686
all 12687
spec 4360 733 4361
spec 12688 57 12689
spec 12680 2317 12690
spec 12673 8 12691
mp 923 12692 978
= 7895 2380
imp 3735 12694
imp 850 12695
+ 1485 935
= 12697 865
imp 3741 12698
imp 850 12699
all 12700
+ 1494 945
= 12702 372
imp 3748 12703
imp 870 12704
all 12705
all 12706
spec 4390 732 4391
spec 12707 57 12708
spec 12701 732 12709
spec 12696 20 12710
mp 850 12711 918
mp 3733 12712 3790
mp 12667 12693 12713
mp 12631 12665 12714
= 11921 4404
imp 3556 12716
imp 4403 12717
= 3359 0
= 11943 11
imp 12719 12720
imp 2706 12721
all 12722
spec 3200 3299 3201
spec 12723 1364 12724
spec 12718 3468 12725
mp 1550 12726 1681
mp 3532 12727 3841
subst 12628 12629 12489 12715 12728
mp 12605 12627 12729
mp 1551 12730 1630
subst 12475 12490 3403 12604 12731
mp 12474 12488 12732
subst 12405 12406 11991 12473 12733
spec 353 11930 591
subst 12402 12403 11991 12734 12735
mp 12379 12401 12736
mp 3972 12737 4453
subst 11989 12277 11991 12378 12738
subst 11989 11991 11980 12276 12739
mp 11986 11987 12740
intro 12741
mp 11942 11984 12742
+ 11932 0
= 12744 11921
imp 12745 95
all 12746
imp 12747 95
+ 11947 0
= 12749 11943
imp 12750 95
all 12751
imp 12752 95
+ 11943 8
= 11953 12754
imp 12755 95
all 12756
imp 12757 95
imp 11244 12758
imp 12753 12759
+ 12124 0
= 12761 11964
imp 12762 95
all 12763
imp 12764 95
+ 12126 0
+ 11964 8
= 12766 12767
imp 12768 95
all 12769
imp 12770 95
imp 109 12771
imp 12765 12772
all 12773
+ 235 611
+ 12775 0
= 12776 113
imp 12777 95
all 12778
imp 12779 95
+ 12775 20
+ 12781 0
= 12782 136
imp 12783 95
all 12784
imp 12785 95
imp 109 12786
imp 12780 12787
all 12788
all 12789
spec 145 11979 591
spec 12790 11929 12791
spec 12774 2200 12792
spec 12760 113 12793
= 129 3344
imp 12795 95
all 12796
imp 12797 95
= 12749 3224
imp 12799 95
all 12800
imp 12801 95
imp 657 12802
imp 642 12803
= 7964 2123
imp 12805 95
all 12806
imp 12807 95
imp 109 12808
imp 263 12809
all 12810
spec 7983 20 7984
spec 12811 113 12812
spec 12804 3299 12813
mp 322 12814 591
= 113 3299
imp 1559 657
spec 111 113 591
spec 12817 3299 12818
= 0 3344
refl 3299
law 12821
subst 12820 3299 113 591 12822
mp 12816 12819 12823
mp 12798 12815 12824
mp 12748 12794 12825
mp 3223 12826 591
mp 11938 12743 12827
mp 11928 11931 12828
intro 12829
mp 11240 11252 12830
intro 12831
intro 12832
gen 12833
gen 12834
gen 12835
gen 12836
spec 11920 237 12837
spec 11915 128 12838
spec 11911 113 12839
spec 11908 8 12840
mp 588 12841 591
mp 536 12842 591
mp 548 591 12843
mp 550 11906 12844
intro 12845
mp 536 12846 8000
intro 12847
mp 526 12848 8281
intro 12849
mp 589 8284 12850
intro 12851
intro 12852
= 237 1
= 365 365
imp 12854 12855
+ 367 544
= 12857 544
imp 12858 95
all 12859
imp 12860 95
imp 12861 95
imp 582 12862
imp 12863 95
imp 522 12864
imp 12865 95
imp 12856 12866
imp 12867 95
imp 12854 583
+ 367 113
= 12870 544
imp 12871 95
all 12872
imp 12873 95
imp 12874 95
imp 526 12875
imp 12876 95
imp 522 12877
imp 12878 95
imp 12869 12879
imp 12880 95
= 362 1
imp 12882 604
= 236 611
imp 12884 95
all 12885
imp 12886 95
* 611 0
+ 12888 128
= 12889 363
imp 12890 95
all 12891
imp 12892 95
imp 12893 95
imp 12887 12894
imp 12895 95
imp 8010 12896
imp 12897 95
imp 12883 12898
imp 12899 95
= 0 544
imp 12882 12901
+ 12888 8
= 12903 363
imp 12904 95
all 12905
imp 12906 95
imp 12907 95
imp 620 12908
imp 12909 95
imp 8010 12910
imp 12911 95
imp 12902 12912
imp 12913 95
imp 12914 1233
imp 12900 12915
= 611 1
imp 12917 616
= 221 624
imp 12919 95
all 12920
imp 12921 95
* 624 0
+ 12923 20
+ 611 362
= 12924 12925
imp 12926 95
all 12927
imp 12928 95
imp 12929 95
imp 628 12930
imp 12931 95
imp 12922 12932
imp 12933 95
imp 12918 12934
imp 12935 95
= 0 363
imp 12917 12937
+ 12923 8
= 12939 12925
imp 12940 95
all 12941
imp 12942 95
imp 12943 95
imp 634 12944
imp 12945 95
imp 12922 12946
imp 12947 95
imp 12938 12948
imp 12949 95
imp 12950 105
imp 12936 12951
all 12952
= 8 12925
imp 293 12954
+ 624 611
= 305 12956
imp 12957 95
all 12958
imp 12959 95
imp 12960 95
imp 303 12961
imp 12962 95
imp 299 12963
imp 12964 95
imp 12955 12965
imp 12966 95
= 0 12925
imp 293 12968
= 323 12956
imp 12970 95
all 12971
imp 12972 95
imp 12973 95
imp 322 12974
imp 12975 95
imp 299 12976
imp 12977 95
imp 12969 12978
imp 12979 95
imp 12980 105
imp 12967 12981
all 12982
all 12983
spec 339 365 591
spec 12984 237 12985
spec 12953 20 12986
spec 12916 365 12987
mp 12881 12988 591
refl 365
law 12990
intro 12991
mp 12856 591 12992
* 237 1
+ 12994 365
= 12995 365
spec 12859 1 591
* 362 1
+ 12998 544
= 12999 0
+ 0 237
= 549 13001
spec 18 128 591
spec 13002 113 13003
subst 12901 365 4663 13004 12991
+ 1 4663
spec 6 4663 591
+ 1 365
+ 1 544
= 13009 5
refl 13008
law 13011
subst 13010 365 4663 13004 13012
+ 0 544
= 12999 13014
mul0 237
law 13016
refl 12995
law 13018
subst 13015 12994 1 13017 13019
subst 13000 13008 13006 13013 13020
subst 13000 13006 4663 13007 13021
subst 13000 4663 365 13005 13022
mp 12996 12997 13023
intro 13024
mp 12861 2185 13025
intro 13026
intro 13027
mp 12865 12993 13028
intro 13029
mp 12868 12989 13030
intro 13031
mp 584 12853 13032
intro 13033
imp 557 95
imp 551 13035
imp 13036 95
imp 3295 545
+ 363 0
= 13039 611
imp 13040 95
all 13041
imp 13042 95
imp 13043 183
imp 13044 95
imp 13038 13045
imp 13046 95
= 11 363
imp 13048 95
all 13049
imp 13050 95
imp 13047 13051
= 28 12925
imp 13053 95
all 13054
imp 13055 95
imp 13056 13048
+ 12925 0
= 13058 20
imp 13059 95
all 13060
imp 13061 95
imp 13062 183
imp 13063 95
imp 13057 13064
imp 13065 95
= 11 12925
imp 13067 95
all 13068
imp 13069 95
imp 13066 13070
all 13071
spec 517 365 591
spec 13072 237 13073
spec 13052 0 13074
mp 13037 13075 591
mp 578 13034 13076
intro 13077
imp 543 95
imp 537 13079
imp 13080 95
imp 4608 95
all 13082
imp 13083 95
imp 13084 530
imp 4603 183
imp 13086 95
imp 13085 13087
imp 13088 95
= 11 611
imp 13090 95
all 13091
imp 13092 95
imp 13089 13093
= 28 624
imp 13095 95
all 13096
imp 13097 95
imp 13098 13090
= 3301 20
imp 13100 95
all 13101
imp 13102 95
imp 13103 183
imp 13104 95
imp 13099 13105
imp 13106 95
= 11 624
imp 13108 95
all 13109
imp 13110 95
imp 13107 13111
all 13112
spec 517 237 591
spec 13113 534 13114
spec 13094 8 13115
mp 13081 13116 591
mp 574 13078 13117
intro 13118
imp 12914 13051
imp 444 12937
= 372 12925
imp 13122 95
all 13123
imp 13124 95
imp 13125 95
imp 231 13126
imp 13127 95
imp 471 13128
imp 13129 95
imp 13121 13130
imp 13131 95
imp 13132 13070
all 13133
spec 513 365 591
spec 13134 237 13135
spec 13120 20 13136
mp 12881 13137 591
mp 570 13119 13138
intro 13139
= 0 365
imp 12854 13141
+ 367 8
= 13143 544
imp 13144 95
all 13145
imp 13146 95
imp 13147 95
imp 608 13148
imp 13149 95
imp 522 13150
imp 13151 95
imp 13142 13152
imp 13153 95
spec 12916 0 12987
mp 12881 13155 591
imp 545 12902
= 0 2131
imp 12917 13158
imp 11228 13159
all 13160
= 624 1
= 0 21
imp 13162 13163
imp 11231 13164
all 13165
all 13166
= 113 1
imp 13168 13163
imp 11235 13169
all 13170
all 13171
all 13172
+ 345 0
= 13174 8
imp 13175 95
all 13176
imp 13177 95
= 11 345
imp 13179 95
all 13180
imp 13181 95
spec 206 0 591
spec 205 21 13183
= 3219 8
imp 13185 95
all 13186
imp 13187 95
imp 13188 95
spec 11250 0 11251
+ 345 8
s 13191
+ 13192 0
= 13193 13191
imp 13194 95
all 13195
imp 13196 95
spec 173 22 591
= 11263 13191
imp 13199 95
all 13200
imp 13201 95
= 13193 11262
imp 13203 95
all 13204
imp 13205 95
+ 365 20
s 13207
+ 13208 0
= 13209 11275
imp 13210 95
all 13211
imp 13212 95
= 13209 8
imp 13214 95
all 13215
imp 13216 95
imp 11284 13217
imp 13213 13218
+ 544 113
s 13220
+ 13221 0
= 13222 20
imp 13223 95
all 13224
imp 13225 95
= 13222 8
imp 13227 95
all 13228
imp 13229 95
imp 109 13230
imp 13226 13231
all 13232
s 22
spec 126 13234 591
spec 13233 11305 13235
spec 13219 22 13236
+ 13234 113
= 13238 11305
spec 13204 113 591
+ 13192 128
= 13241 0
= 13234 12489
= 13192 12606
= 13241 12608
imp 1559 13245
imp 13244 13246
= 13208 8
+ 13208 237
= 13249 11
imp 3540 13250
imp 13248 13251
all 13252
= 13221 8
+ 13221 20
= 13255 11
imp 281 13256
imp 13254 13257
all 13258
all 13259
spec 351 13234 591
spec 13260 113 13261
spec 13253 12489 13262
spec 13247 1361 13263
= 13192 0
+ 57 22
+ 57 13191
= 13267 0
+ 61 4223
+ 1047 13269
+ 61 4228
+ 1061 13271
= 13272 12495
imp 11516 13273
imp 923 13274
+ 61 4236
+ 1073 13276
= 13277 865
imp 11522 13278
imp 923 13279
all 13280
+ 61 4245
+ 1086 13282
= 13283 372
imp 11529 13284
imp 942 13285
all 13286
all 13287
spec 4040 4223 4041
spec 13288 57 13289
spec 13281 2447 13290
spec 13275 0 13291
mp 923 13292 978
mp 11514 13293 11581
= 22 13269
= 13191 0
= 13267 1228
imp 13296 13297
imp 1227 13298
= 13207 0
+ 57 13207
= 13301 11
imp 13300 13302
imp 1232 13303
all 13304
spec 1242 22 1243
spec 13305 1047 13306
spec 13299 13269 13307
mp 1225 13308 1290
+ 4224 3558
+ 4223 3557
= 13311 4223
+ 4228 3562
= 13313 4228
+ 4231 3565
= 13315 13271
imp 13314 13316
imp 923 13317
+ 4236 3570
= 13319 8
+ 4239 3573
= 13321 865
imp 13320 13322
imp 923 13323
all 13324
+ 4245 3579
= 13326 8
+ 4248 3582
= 13328 372
imp 13327 13329
imp 942 13330
all 13331
all 13332
+ 9668 956
= 13334 372
imp 11723 13335
imp 942 13336
all 13337
all 13338
all 13339
spec 971 4223 972
spec 13340 3557 13341
spec 13333 57 13342
spec 13325 4223 13343
spec 13318 0 13344
mp 923 13345 978
+ 2494 3602
= 13347 2494
imp 4335 13348
imp 850 13349
+ 2502 3607
= 13351 865
imp 2609 13352
imp 850 13353
all 13354
+ 4267 3613
= 13356 372
imp 4344 13357
imp 870 13358
all 13359
all 13360
spec 11761 1049 11762
spec 13361 57 13362
spec 13355 1362 13363
spec 13350 8 13364
mp 850 13365 918
mp 2594 13366 4400
mp 13312 13346 13367
= 13191 11796
imp 105 13369
imp 11795 13370
= 13207 11
imp 281 13372
imp 366 13373
all 13374
spec 11810 0 11811
spec 13375 4224 13376
spec 13371 3558 13377
mp 4281 13378 4417
mp 3627 13379 3839
subst 13296 13310 13269 13368 13380
mp 13295 13309 13381
subst 13268 13270 12489 13294 13382
spec 353 22 591
subst 13265 13266 12489 13383 13384
mp 13243 13264 13385
mp 1551 13386 1630
subst 13242 12490 3403 12604 13387
subst 13242 3403 11305 11603 13388
mp 13239 13240 13389
intro 13390
mp 13206 13237 13391
spec 11845 0 11878
mp 11833 13393 11887
mp 13188 13394 591
mp 13202 13392 13395
mp 13197 13198 13396
intro 13397
mp 13189 13190 13398
mp 13182 13184 13399
= 10 345
imp 13401 95
all 13402
imp 13403 95
imp 13404 95
spec 343 0 591
spec 342 21 13406
+ 3224 1
+ 13408 345
s 13409
+ 13410 0
= 13411 13409
imp 13412 95
all 13413
imp 13414 95
+ 114 1
+ 13416 21
spec 173 13417 591
+ 11253 9
+ 13419 0
= 13420 13409
imp 13421 95
all 13422
imp 13423 95
= 13411 13419
imp 13425 95
all 13426
imp 13427 95
+ 3195 1
+ 13429 365
s 13430
+ 13431 0
+ 11272 160
= 13432 13433
imp 13434 95
all 13435
imp 13436 95
+ 13433 0
= 13438 8
imp 13439 95
all 13440
imp 13441 95
= 13432 8
imp 13443 95
all 13444
imp 13445 95
imp 13442 13446
imp 13437 13447
+ 11436 1
+ 13449 544
s 13450
+ 13451 0
= 13452 20
imp 13453 95
all 13454
imp 13455 95
= 13452 8
imp 13457 95
all 13458
imp 13459 95
imp 109 13460
imp 13456 13461
all 13462
+ 11260 185
s 13417
spec 126 13465 591
spec 13463 13464 13466
spec 13448 13417 13467
+ 13465 1
= 13469 13464
spec 13426 1 591
+ 13410 1
= 13472 0
= 0 13419
= 13419 0
+ 4083 12137
+ 4002 1046
= 13477 727
+ 4007 1055
= 13479 757
+ 4089 12143
= 13481 3410
imp 13480 13482
imp 923 13483
+ 4015 1067
= 13485 8
+ 4096 5325
= 13487 865
imp 13486 13488
imp 923 13489
all 13490
+ 4024 1080
= 13492 8
+ 4104 5332
= 13494 372
imp 13493 13495
imp 942 13496
all 13497
all 13498
spec 4122 1046 4123
spec 13499 57 13500
spec 13491 727 13501
spec 13484 0 13502
mp 923 13503 978
+ 738 733
= 13505 726
+ 3062 1115
= 13507 856
imp 6892 13508
imp 850 13509
= 6893 8
+ 3068 1123
= 13512 865
imp 13511 13513
imp 850 13514
all 13515
+ 4054 1132
= 13517 372
imp 6900 13518
imp 870 13519
all 13520
all 13521
spec 4161 733 4162
spec 13522 57 13523
spec 13516 726 13524
spec 13510 8 13525
mp 850 13526 918
+ 927 926
= 13528 929
imp 6932 13529
imp 850 13530
= 6935 865
imp 11398 13532
imp 850 13533
all 13534
= 6941 372
imp 6940 13536
imp 870 13537
all 13538
all 13539
spec 4190 732 4191
spec 13540 57 13541
spec 13535 725 13542
spec 13531 20 13543
mp 850 13544 918
mp 11394 13545 11417
mp 13506 13527 13546
mp 13478 13504 13547
= 11253 4201
= 13419 4203
imp 7555 13550
imp 13549 13551
= 11272 8
= 13433 11
imp 1042 13554
imp 13553 13555
all 13556
= 11291 8
+ 11291 20
= 13559 11
imp 281 13560
imp 13558 13561
all 13562
all 13563
spec 351 11260 591
spec 13564 185 13565
spec 13557 4083 13566
spec 13552 12137 13567
mp 11683 13568 11817
mp 12204 13569 12267
subst 13475 13476 3403 13548 13570
refl 13464
law 13572
subst 13474 13464 3403 13571 13573
= 13465 3403
= 13410 3974
= 13472 3977
imp 3976 13577
imp 13576 13578
= 13431 8
+ 13431 1
= 13581 11
imp 3976 13582
imp 13580 13583
all 13584
= 13451 8
+ 13451 20
= 13587 11
imp 281 13588
imp 13586 13589
all 13590
all 13591
spec 351 13465 591
spec 13592 1 13593
spec 13585 3403 13594
spec 13579 3851 13595
= 13410 0
+ 57 13417
+ 57 13409
= 13599 0
= 13417 4003
= 13409 0
= 13599 1228
imp 13602 13603
imp 1227 13604
= 13430 0
+ 57 13430
= 13607 11
imp 13606 13608
imp 1232 13609
all 13610
spec 1242 13417 1243
spec 13611 1047 13612
spec 13605 4003 13613
mp 1225 13614 1290
+ 11317 4224
+ 11325 4231
= 13617 4010
imp 4230 13618
imp 850 13619
+ 11334 4239
= 13621 865
imp 4238 13622
imp 850 13623
all 13624
+ 11344 4248
= 13626 372
imp 4247 13627
imp 870 13628
all 13629
all 13630
spec 11359 4223 11360
spec 13631 57 13632
spec 13625 4002 13633
spec 13620 0 13634
mp 850 13635 918
mp 4227 13636 4279
= 13416 11317
= 13408 11423
= 13409 11426
imp 2569 13640
imp 13639 13641
= 13429 8
= 13430 11
imp 1020 13644
imp 13643 13645
all 13646
= 13449 8
+ 13449 20
= 13649 11
imp 281 13650
imp 13648 13651
all 13652
all 13653
spec 351 13416 591
spec 13654 21 13655
spec 13647 11317 13656
spec 13642 4224 13657
= 13408 0
+ 11317 3851
+ 11325 3857
= 13661 11325
imp 9002 13662
imp 850 13663
+ 11334 3866
= 13665 865
imp 11456 13666
imp 850 13667
all 13668
+ 11344 3876
= 13670 372
imp 9010 13671
imp 870 13672
all 13673
all 13674
spec 11359 3557 11360
spec 13675 57 13676
spec 13669 1360 13677
spec 13664 0 13678
mp 850 13679 918
mp 11451 13680 11499
= 13408 11426
imp 3976 13682
imp 11424 13683
= 13429 11
imp 3976 13685
imp 11430 13686
all 13687
spec 11443 1 11444
spec 13688 11317 13689
spec 13684 3851 13690
mp 11422 13691 11509
mp 3972 13692 4453
subst 13659 13660 11317 13681 13693
mp 13638 13658 13694
mp 4281 13695 4417
subst 13602 13616 4003 13637 13696
mp 13601 13615 13697
subst 13600 4004 3403 4067 13698
spec 353 13417 591
subst 13597 13598 3403 13699 13700
mp 13575 13596 13701
mp 3972 13702 4453
subst 13473 3852 3403 3971 13703
subst 13473 3403 13464 13574 13704
mp 13470 13471 13705
intro 13706
mp 13428 13468 13707
+ 11253 0
= 13709 13408
imp 13710 95
all 13711
imp 13712 95
+ 11272 0
= 13714 13429
imp 13715 95
all 13716
imp 13717 95
+ 13429 8
= 13438 13719
imp 13720 95
all 13721
imp 13722 95
imp 178 13723
imp 13718 13724
+ 11291 0
= 13726 13449
imp 13727 95
all 13728
imp 13729 95
+ 13559 0
+ 13449 8
= 13731 13732
imp 13733 95
all 13734
imp 13735 95
imp 109 13736
imp 13730 13737
all 13738
+ 363 611
+ 13740 0
= 13741 113
imp 13742 95
all 13743
imp 13744 95
+ 13740 20
+ 13746 0
= 13747 136
imp 13748 95
all 13749
imp 13750 95
imp 109 13751
imp 13745 13752
all 13753
all 13754
spec 145 11260 591
spec 13755 13416 13756
spec 13739 185 13757
spec 13725 21 13758
= 129 1
imp 13760 95
all 13761
imp 13762 95
= 13174 3224
imp 13764 95
all 13765
imp 13766 95
= 2114 3195
imp 13768 95
all 13769
imp 13770 95
+ 3195 8
= 13714 13772
imp 13773 95
all 13774
imp 13775 95
imp 657 13776
imp 13771 13777
= 552 11436
imp 13779 95
all 13780
imp 13781 95
+ 11805 0
+ 11436 8
= 13783 13784
imp 13785 95
all 13786
imp 13787 95
imp 109 13788
imp 13782 13789
all 13790
= 13039 113
imp 13792 95
all 13793
imp 13794 95
+ 363 20
+ 13796 0
= 13797 136
imp 13798 95
all 13799
imp 13800 95
imp 109 13801
imp 13795 13802
all 13803
all 13804
spec 145 21 591
spec 13805 114 13806
spec 13791 113 13807
spec 13778 1 13808
= 21 114
= 2114 8
imp 13811 95
all 13812
imp 13813 95
imp 2569 13814
spec 111 21 591
spec 13815 114 13816
= 0 3224
refl 114
law 13819
subst 13818 114 21 591 13820
mp 13810 13817 13821
mp 13767 13809 13822
spec 12817 1 12818
mp 13168 13824 591
mp 13763 13823 13825
mp 13713 13759 13826
mp 13404 13827 591
mp 13424 13708 13828
mp 13415 13418 13829
intro 13830
mp 13405 13407 13831
mp 13178 13400 13832
intro 13833
intro 13834
gen 13835
gen 13836
gen 13837
gen 13838
spec 13173 237 13839
spec 13167 128 13840
spec 13161 113 13841
spec 13157 0 13842
mp 550 13843 591
mp 12854 13844 591
intro 13845
mp 13142 591 13846
s 363
+ 13848 0
= 13849 10086
imp 13850 95
all 13851
imp 13852 95
imp 13853 620
imp 545 13854
s 629
+ 13856 0
= 13857 10093
imp 13858 95
all 13859
imp 13860 95
imp 13861 634
imp 11228 13862
all 13863
+ 3310 3310
= 3219 13865
imp 13866 95
all 13867
imp 13868 95
= 10 3310
imp 13870 95
all 13871
imp 13872 95
imp 13869 13873
imp 11231 13874
all 13875
all 13876
= 3219 10116
imp 13878 95
all 13879
imp 13880 95
imp 13881 449
imp 11235 13882
all 13883
all 13884
all 13885
+ 345 10116
+ 13887 8
s 13888
+ 13889 0
= 13890 13888
imp 13891 95
all 13892
imp 13893 95
+ 21 10101
+ 13895 0
spec 173 13896 591
+ 11262 128
+ 13898 0
= 13899 13888
imp 13900 95
all 13901
imp 13902 95
= 13890 13898
imp 13904 95
all 13905
imp 13906 95
+ 365 10171
+ 13908 20
s 13909
+ 13910 0
+ 11275 237
= 13911 13912
imp 13913 95
all 13914
imp 13915 95
+ 13912 0
= 13917 8
imp 13918 95
all 13919
imp 13920 95
= 13911 8
imp 13922 95
all 13923
imp 13924 95
imp 13921 13925
imp 13916 13926
+ 544 560
+ 13928 113
s 13929
+ 13930 0
= 13931 20
imp 13932 95
all 13933
imp 13934 95
= 13931 8
imp 13936 95
all 13937
imp 13938 95
imp 109 13939
imp 13935 13940
all 13941
+ 11305 113
s 13896
spec 126 13944 591
spec 13942 13943 13945
spec 13927 13896 13946
+ 13944 1
= 13948 13943
spec 13905 1 591
+ 13889 1
= 13951 0
+ 61 10850
= 0 13898
= 13898 0
+ 3403 1361
+ 727 1360
= 13957 10850
+ 757 1369
+ 723 10715
= 13959 13960
+ 3410 1374
+ 61 13960
= 13962 13963
imp 13961 13964
imp 850 13965
+ 3862 1381
= 13967 8
+ 3865 1386
= 13969 865
imp 13968 13970
imp 850 13971
all 13972
+ 3872 1394
= 13974 8
+ 3875 1399
= 13976 372
imp 13975 13977
imp 870 13978
all 13979
all 13980
spec 3894 1360 3895
spec 13981 57 13982
spec 13973 10850 13983
spec 13966 0 13984
mp 850 13985 918
+ 726 1359
= 13987 10706
+ 756 1368
= 13989 10715
+ 856 1431
= 13991 10718
imp 13990 13992
imp 850 13993
+ 2935 1380
= 13995 8
+ 2938 1439
= 13997 865
imp 13996 13998
imp 850 13999
all 14000
+ 2945 1393
= 14002 8
+ 2948 1448
= 14004 372
imp 14003 14005
imp 870 14006
all 14007
all 14008
spec 3933 1359 3934
spec 14009 57 14010
spec 14001 10706 14011
spec 13994 8 14012
mp 850 14013 918
+ 725 737
= 14015 10705
+ 755 751
= 14017 10714
+ 929 1476
= 14019 10765
imp 14018 14020
imp 850 14021
+ 1704 771
= 14023 8
+ 2980 1484
= 14025 865
imp 14024 14026
imp 850 14027
all 14028
+ 1715 790
= 14030 8
+ 2989 1493
= 14032 372
imp 14031 14033
imp 870 14034
all 14035
all 14036
spec 3962 737 3963
spec 14037 57 14038
spec 14029 10705 14039
spec 14022 20 14040
mp 850 14041 918
+ 983 981
= 14043 10796
imp 850 14044
imp 2412 14045
= 14043 10327
imp 987 14047
imp 2412 14048
all 14049
= 14043 372
imp 987 14051
imp 10650 14052
all 14053
all 14054
+ 983 956
= 14056 372
imp 998 14057
imp 10650 14058
all 14059
all 14060
all 14061
spec 10670 57 10671
spec 14062 1 14063
spec 14055 2302 14064
spec 14050 57 14065
spec 14046 113 14066
mp 2412 14067 2441
mp 850 14068 918
mp 14016 14042 14069
mp 13988 14014 14070
mp 13958 13986 14071
= 11305 3403
= 11262 3974
= 13898 3977
imp 1559 14075
imp 14074 14076
= 11275 8
= 13912 11
imp 3540 14079
imp 14078 14080
all 14081
+ 11436 558
= 14083 8
+ 14083 20
= 14085 11
imp 281 14086
imp 14084 14087
all 14088
all 14089
spec 351 11305 591
spec 14090 113 14091
spec 14082 3403 14092
spec 14077 1361 14093
mp 14073 14094 11600
mp 1551 14095 1630
subst 13955 13956 13953 14072 14096
refl 13943
law 14098
subst 13954 13943 13953 14097 14099
+ 13953 3851
+ 10850 3557
= 14102 10850
+ 13960 3562
= 14104 13960
+ 13963 3857
= 14106 13963
imp 14105 14107
imp 850 14108
+ 724 10725
+ 14110 3570
= 14111 8
+ 61 14110
+ 14113 3866
= 14114 865
imp 14112 14115
imp 850 14116
all 14117
+ 750 10737
+ 14119 3579
= 14120 8
+ 61 14119
+ 14122 3876
= 14123 372
imp 14121 14124
imp 870 14125
all 14126
all 14127
* 2302 611
+ 14129 57
+ 789 14130
+ 770 14131
+ 14132 113
= 14133 8
+ 61 14132
+ 14135 810
= 14136 372
imp 14134 14137
imp 870 14138
all 14139
all 14140
all 14141
spec 899 10850 912
spec 14142 3557 14143
spec 14128 57 14144
spec 14118 10850 14145
spec 14109 0 14146
mp 850 14147 918
+ 10706 1049
= 14149 10706
+ 10715 1057
= 14151 10715
+ 10718 3602
= 14153 10718
imp 14152 14154
imp 850 14155
+ 10725 1069
= 14157 8
+ 10728 3607
= 14159 865
imp 14158 14160
imp 850 14161
all 14162
+ 10737 1082
= 14164 8
+ 10740 3613
= 14166 372
imp 14165 14167
imp 870 14168
all 14169
all 14170
+ 14131 113
= 14172 8
+ 61 14131
+ 14174 810
= 14175 372
imp 14173 14176
imp 870 14177
all 14178
all 14179
all 14180
spec 899 10706 912
spec 14181 1049 14182
spec 14171 57 14183
spec 14163 10706 14184
spec 14156 8 14185
mp 850 14186 918
+ 10705 1048
= 14188 10705
+ 10714 1056
= 14190 10714
+ 10765 1158
= 14192 10765
imp 14191 14193
imp 850 14194
+ 10724 1068
= 14196 8
+ 10773 1165
= 14198 865
imp 14197 14199
imp 850 14200
all 14201
+ 10736 1081
= 14203 8
+ 10782 1173
= 14205 372
imp 14204 14206
imp 870 14207
all 14208
all 14209
+ 14130 113
= 14211 8
+ 61 14130
+ 14213 810
= 14214 372
imp 14212 14215
imp 870 14216
all 14217
all 14218
all 14219
spec 899 10705 912
spec 14220 1048 14221
spec 14210 57 14222
spec 14202 10705 14223
spec 14195 20 14224
mp 850 14225 918
+ 10796 1193
= 14227 10796
imp 850 14228
imp 4942 14229
= 14227 10327
imp 987 14231
imp 4942 14232
all 14233
= 14227 372
imp 987 14235
imp 10805 14236
all 14237
all 14238
spec 10817 1 10840
spec 14239 2302 14240
spec 14234 57 14241
spec 14230 113 14242
mp 4942 14243 4972
mp 850 14244 918
mp 14189 14226 14245
mp 14150 14187 14246
mp 14103 14148 14247
= 13944 13953
+ 722 13960
= 13889 14250
+ 14250 0
= 13951 14252
imp 3976 14253
imp 14251 14254
= 13910 8
+ 13910 1
= 14257 11
imp 3976 14258
imp 14256 14259
all 14260
= 13930 8
+ 13930 20
= 14263 11
imp 281 14264
imp 14262 14265
all 14266
all 14267
spec 351 13944 591
spec 14268 1 14269
spec 14261 13953 14270
spec 14255 3851 14271
= 13889 0
+ 57 13896
+ 57 13888
= 14275 0
+ 722 10882
+ 61 14277
+ 1047 14278
+ 1046 14277
= 14280 10850
+ 723 10890
+ 1055 14282
= 14283 13960
+ 61 14282
+ 1061 14285
= 14286 13963
imp 14284 14287
imp 923 14288
+ 724 10899
+ 1067 14290
= 14291 8
+ 61 14290
+ 1073 14293
= 14294 865
imp 14292 14295
imp 923 14296
all 14297
+ 770 11013
+ 750 14299
+ 1080 14300
= 14301 8
+ 61 14300
+ 1086 14303
= 14304 372
imp 14302 14305
imp 942 14306
all 14307
all 14308
spec 4040 14277 4041
spec 14309 57 14310
spec 14298 10850 14311
spec 14289 0 14312
mp 923 14313 978
= 10891 10715
= 10894 10718
imp 14315 14316
imp 923 14317
= 10903 865
imp 10901 14319
imp 923 14320
all 14321
+ 787 14299
= 14323 8
+ 61 14299
+ 1132 14325
= 14326 372
imp 14324 14327
imp 942 14328
all 14329
all 14330
spec 1147 10882 1148
spec 14331 57 14332
spec 14322 10706 14333
spec 14318 8 14334
mp 923 14335 978
= 10923 10714
= 10926 10765
imp 14337 14338
imp 923 14339
= 10934 865
imp 10932 14341
imp 923 14342
all 14343
+ 786 11013
= 14345 8
+ 61 11013
+ 945 14347
= 14348 372
imp 14346 14349
imp 942 14350
all 14351
all 14352
spec 963 10215 973
spec 14353 57 14354
spec 14344 10705 14355
spec 14340 20 14356
mp 923 14357 978
spec 10948 113 10968
mp 10319 14359 10360
mp 850 14360 918
mp 10917 14358 14361
mp 10884 14336 14362
mp 14281 14314 14363
= 13896 14278
= 13888 0
= 14275 1228
imp 14366 14367
imp 1227 14368
= 13909 0
+ 57 13909
= 14371 11
imp 14370 14372
imp 1232 14373
all 14374
spec 1242 13896 1243
spec 14375 1047 14376
spec 14369 14278 14377
mp 1225 14378 1290
+ 54 14277
+ 14380 3558
+ 14277 3557
= 14382 14277
+ 14282 3562
= 14384 14282
+ 54 14282
+ 14386 3565
= 14387 14285
imp 14385 14388
imp 923 14389
+ 14290 3570
= 14391 8
+ 54 14290
+ 14393 3573
= 14394 865
imp 14392 14395
imp 923 14396
all 14397
+ 14300 3579
= 14399 8
+ 54 14300
+ 14401 3582
= 14402 372
imp 14400 14403
imp 942 14404
all 14405
all 14406
+ 14129 1
+ 789 14408
+ 770 14409
+ 14410 113
= 14411 8
+ 54 14410
+ 14413 956
= 14414 372
imp 14412 14415
imp 942 14416
all 14417
all 14418
all 14419
spec 971 14277 972
spec 14420 3557 14421
spec 14407 57 14422
spec 14398 14277 14423
spec 14390 0 14424
mp 923 14425 978
+ 10882 1049
= 14427 10882
+ 10890 1057
= 14429 10890
+ 10893 3602
= 14431 10893
imp 14430 14432
imp 850 14433
+ 10899 1069
= 14435 8
+ 10902 3607
= 14437 865
imp 14436 14438
imp 850 14439
all 14440
+ 14299 1082
= 14442 8
+ 14325 3613
= 14444 372
imp 14443 14445
imp 870 14446
all 14447
all 14448
+ 14409 113
= 14450 8
+ 61 14409
+ 14452 810
= 14453 372
imp 14451 14454
imp 870 14455
all 14456
all 14457
all 14458
spec 899 10882 912
spec 14459 1049 14460
spec 14449 57 14461
spec 14441 10882 14462
spec 14434 8 14463
mp 850 14464 918
= 11039 10230
+ 10925 1158
= 14467 10925
imp 14466 14468
imp 850 14469
+ 10933 1165
= 14471 865
imp 11047 14472
imp 850 14473
all 14474
+ 11013 1081
= 14476 8
+ 14347 1173
= 14478 372
imp 14477 14479
imp 870 14480
all 14481
all 14482
+ 14408 113
= 14484 8
+ 61 14408
+ 14486 810
= 14487 372
imp 14485 14488
imp 870 14489
all 14490
all 14491
all 14492
spec 899 10215 912
spec 14493 1048 14494
spec 14483 57 14495
spec 14475 10215 14496
spec 14470 20 14497
mp 850 14498 918
spec 11073 113 11093
mp 4942 14500 4972
mp 745 14501 845
mp 11034 14499 14502
mp 14428 14465 14503
mp 14383 14426 14504
= 13895 14380
+ 736 14282
= 13887 14507
+ 14507 0
= 13888 14509
imp 105 14510
imp 14508 14511
= 13908 8
= 13909 11
imp 281 14514
imp 14513 14515
all 14516
= 13928 8
+ 13928 20
= 14519 11
imp 281 14520
imp 14518 14521
all 14522
all 14523
spec 351 13895 591
spec 14524 0 14525
spec 14517 14380 14526
spec 14512 3558 14527
= 13887 0
+ 54 11099
+ 4224 14530
+ 4223 11099
= 14532 14277
+ 355 10231
+ 4228 14534
= 14535 14282
+ 54 14534
+ 4231 14537
= 14538 14386
imp 14536 14539
imp 745 14540
+ 731 10244
+ 4236 14542
= 14543 8
+ 54 14542
+ 4239 14545
= 14546 779
imp 14544 14547
imp 745 14548
all 14549
+ 746 11014
+ 4245 14551
= 14552 8
+ 54 14551
+ 4248 14554
= 14555 372
imp 14553 14556
imp 784 14557
all 14558
all 14559
spec 11730 11099 11731
spec 14560 1 14561
spec 14550 14277 14562
spec 14541 0 14563
mp 745 14564 845
+ 1362 10216
= 14566 10882
+ 1370 10231
= 14568 10890
+ 2494 10235
= 14570 10893
imp 14569 14571
imp 850 14572
+ 1382 10244
= 14574 8
+ 2502 10248
= 14576 865
imp 14575 14577
imp 850 14578
all 14579
+ 1395 11014
= 14581 8
+ 4267 11017
= 14583 372
imp 14582 14584
imp 870 14585
all 14586
all 14587
spec 11761 10216 11762
spec 14588 57 14589
spec 14580 10882 14590
spec 14573 8 14591
mp 850 14592 918
+ 1048 10215
= 14594 10215
+ 1056 10230
= 14596 10230
+ 1477 10286
= 14598 10925
imp 14597 14599
imp 850 14600
+ 1068 10243
= 14602 8
+ 1485 10295
= 14604 865
imp 14603 14605
imp 850 14606
all 14607
+ 1081 11013
= 14609 8
+ 1494 11056
= 14611 372
imp 14610 14612
imp 870 14613
all 14614
all 14615
spec 4390 10215 4391
spec 14616 57 14617
spec 14608 10215 14618
spec 14601 20 14619
mp 850 14620 918
+ 1193 10321
= 14622 10321
imp 745 14623
imp 10319 14624
= 14622 10327
imp 1521 14626
imp 10319 14627
all 14628
= 14622 372
imp 1521 14630
imp 10332 14631
all 14632
all 14633
+ 1193 10338
= 14635 372
imp 1532 14636
imp 10332 14637
all 14638
all 14639
all 14640
spec 10353 1 10354
spec 14641 1 14642
spec 14634 2302 14643
spec 14629 1 14644
spec 14625 113 14645
mp 10319 14646 10360
mp 745 14647 845
mp 14595 14621 14648
mp 14567 14593 14649
mp 14533 14565 14650
= 10101 14530
= 13887 11796
imp 10375 14653
imp 11795 14654
= 10171 0
= 13908 11
imp 14656 14657
imp 366 14658
all 14659
spec 11810 10101 11811
spec 14660 4224 14661
spec 14655 14530 14662
mp 4281 14663 4417
+ 1361 1361
+ 1360 1360
= 14666 11099
+ 1369 1369
= 14668 14534
+ 1374 1374
= 14670 14537
imp 14669 14671
imp 745 14672
+ 1381 1381
= 14674 8
+ 1386 1386
= 14676 779
imp 14675 14677
imp 745 14678
all 14679
+ 1394 1394
= 14681 8
+ 1399 1399
= 14683 372
imp 14682 14684
imp 784 14685
all 14686
all 14687
spec 1420 1360 1421
spec 14688 1 14689
spec 14680 11099 14690
spec 14673 0 14691
mp 745 14692 845
= 10578 10231
= 10580 10235
imp 14694 14695
imp 745 14696
= 10587 779
imp 10586 14698
imp 745 14699
all 14700
+ 1393 1393
= 14702 8
+ 1448 1448
= 14704 372
imp 14703 14705
imp 784 14706
all 14707
all 14708
spec 1465 1359 1466
spec 14709 1 14710
spec 14701 10216 14711
spec 14697 8 14712
mp 745 14713 845
= 10614 10230
= 10616 10286
imp 14715 14716
imp 745 14717
= 10623 779
imp 10622 14719
imp 745 14720
all 14721
+ 790 790
= 14723 8
+ 1493 1493
= 14725 372
imp 14724 14726
imp 784 14727
all 14728
all 14729
spec 2080 737 2081
spec 14730 1 14731
spec 14722 10215 14732
spec 14718 20 14733
mp 745 14734 845
spec 10645 113 10675
mp 2412 14736 2441
mp 745 14737 845
mp 10609 14735 14738
mp 10573 14714 14739
mp 14667 14693 14740
= 10116 1554
imp 1559 14742
imp 1553 14743
= 10171 11
imp 3540 14745
imp 1558 14746
all 14747
spec 1570 113 1571
spec 14748 1361 14749
spec 14744 1361 14750
mp 1551 14751 1630
mp 1551 14752 1630
subst 10375 14665 14530 14741 14753
mp 14652 14664 14754
subst 14529 14531 14380 14651 14755
mp 14506 14528 14756
mp 3627 14757 3839
subst 14366 14381 14278 14505 14758
mp 14365 14379 14759
subst 14276 14279 13953 14364 14760
spec 353 13896 591
subst 14273 14274 13953 14761 14762
mp 14249 14272 14763
mp 3972 14764 4453
subst 13952 14101 13953 14248 14765
subst 13952 13953 13943 14100 14766
mp 13949 13950 14767
intro 14768
mp 13907 13947 14769
= 11263 13887
imp 14771 95
all 14772
imp 14773 95
= 11280 13908
imp 14775 95
all 14776
imp 14777 95
+ 13908 8
= 13917 14779
imp 14780 95
all 14781
imp 14782 95
imp 657 14783
imp 14778 14784
+ 14083 0
= 14786 13928
imp 14787 95
all 14788
imp 14789 95
+ 14085 0
+ 13928 8
= 14791 14792
imp 14793 95
all 14794
imp 14795 95
imp 109 14796
imp 14790 14797
all 14798
+ 11860 13848
+ 14800 0
= 14801 113
imp 14802 95
all 14803
imp 14804 95
+ 14800 20
+ 14806 0
= 14807 136
imp 14808 95
all 14809
imp 14810 95
imp 109 14811
imp 14805 14812
all 14813
all 14814
spec 145 11305 591
spec 14815 13895 14816
spec 14799 113 14817
spec 14785 0 14818
spec 11845 10101 11878
mp 11833 14820 11887
mp 13881 14821 591
mp 14774 14819 14822
mp 652 14823 591
mp 13903 14770 14824
mp 13894 13897 14825
intro 14826
mp 653 661 14827
intro 14828
intro 14829
gen 14830
gen 14831
gen 14832
gen 14833
spec 13886 237 14834
spec 13877 128 14835
spec 13864 113 14836
spec 13855 0 14837
mp 550 14838 591
mp 564 14839 591
mp 608 591 14840
* 237 57
+ 14842 0
= 14843 365
spec 13145 57 591
* 362 57
+ 14846 0
= 14847 544
imp 545 14848
* 611 57
+ 14850 0
= 14851 2131
imp 11228 14852
all 14853
* 624 57
+ 14855 0
= 14856 21
imp 11231 14857
all 14858
all 14859
* 113 57
+ 14861 0
= 14862 21
imp 11235 14863
all 14864
all 14865
all 14866
* 128 57
+ 14868 8
= 13174 14869
imp 14870 95
all 14871
imp 14872 95
+ 14869 0
= 14874 345
imp 14875 95
all 14876
imp 14877 95
+ 14842 20
+ 14879 0
= 14880 8
imp 14881 95
all 14882
imp 14883 95
= 11 14879
imp 14885 95
all 14886
imp 14887 95
= 14869 0
imp 14888 14889
imp 14884 14890
spec 206 14862 591
spec 14891 21 14892
= 3219 14869
imp 14894 95
all 14895
imp 14896 95
imp 14897 95
spec 11250 14862 11251
+ 345 14869
s 14900
+ 14901 0
= 14902 14900
imp 14903 95
all 14904
imp 14905 95
+ 21 14862
spec 173 14907 591
= 11263 14900
imp 14909 95
all 14910
imp 14911 95
= 14902 11262
imp 14913 95
all 14914
imp 14915 95
+ 365 14879
s 14917
+ 14918 0
= 14919 11275
imp 14920 95
all 14921
imp 14922 95
= 14919 8
imp 14924 95
all 14925
imp 14926 95
imp 11284 14927
imp 14923 14928
+ 14846 113
+ 544 14930
s 14931
+ 14932 0
= 14933 20
imp 14934 95
all 14935
imp 14936 95
= 14933 8
imp 14938 95
all 14939
imp 14940 95
imp 109 14941
imp 14937 14942
all 14943
s 14907
spec 126 14945 591
spec 14944 11305 14946
spec 14929 14907 14947
+ 14945 1
= 14949 11305
spec 14914 1 591
+ 14901 1
= 14952 0
= 14945 3403
= 14901 3974
= 14952 3977
imp 3976 14956
imp 14955 14957
= 14918 8
+ 14918 1
= 14960 11
imp 3976 14961
imp 14959 14962
all 14963
= 14932 8
+ 14932 20
= 14966 11
imp 281 14967
imp 14965 14968
all 14969
all 14970
spec 351 14945 591
spec 14971 1 14972
spec 14964 3403 14973
spec 14958 3851 14974
= 14901 0
+ 57 14907
+ 57 14900
= 14978 0
= 14907 4003
= 14900 0
= 14978 1228
imp 14981 14982
imp 1227 14983
= 14917 0
+ 57 14917
= 14986 11
imp 14985 14987
imp 1232 14988
all 14989
spec 1242 14907 1243
spec 14990 1047 14991
spec 14984 4003 14992
mp 1225 14993 1290
+ 4224 11317
+ 4231 11325
= 14996 4010
imp 11702 14997
imp 923 14998
+ 4239 11334
= 15000 865
imp 11708 15001
imp 923 15002
all 15003
+ 4248 11344
= 15005 372
imp 11715 15006
imp 942 15007
all 15008
all 15009
spec 13340 1360 13341
spec 15010 57 15011
spec 15004 4002 15012
spec 14999 0 15013
mp 923 15014 978
mp 11700 15015 11793
= 14862 11317
= 14900 11796
imp 14889 15018
imp 11795 15019
= 14879 0
= 14917 11
imp 15021 15022
imp 366 15023
all 15024
spec 11810 14862 11811
spec 15025 4224 15026
spec 15020 11317 15027
mp 4281 15028 4417
= 14861 1361
= 14868 1552
= 14869 1554
imp 105 15032
imp 15031 15033
= 14842 8
= 14879 11
imp 281 15036
imp 15035 15037
all 15038
= 14846 8
+ 14846 20
= 15041 11
imp 281 15042
imp 15040 15043
all 15044
all 15045
spec 351 14861 591
spec 15046 0 15047
spec 15039 1361 15048
spec 15034 3558 15049
= 14868 0
= 750 0
* 57 1361
* 57 1360
= 15054 1360
* 57 1
= 15056 1
* 57 1369
= 15058 1369
* 57 1374
= 15060 1374
imp 15059 15061
imp 15057 15062
* 57 1381
= 15064 8
* 57 1386
= 15066 779
imp 15065 15067
imp 15057 15068
all 15069
= 15056 20
* 57 1394
= 15072 8
* 57 1399
= 15074 372
imp 15073 15075
imp 15071 15076
all 15077
all 15078
= 724 8
* 57 810
= 15081 372
imp 15080 15082
imp 15071 15083
all 15084
all 15085
all 15086
= 750 20
* 57 396
= 15089 372
imp 15080 15090
imp 15088 15091
all 15092
all 15093
all 15094
all 15095
spec 405 57 591
spec 15096 1 15097
spec 15087 1360 15098
spec 15079 1 15099
spec 15070 1360 15100
spec 15063 0 15101
spec 52 57 591
mp 15057 15102 15103
* 57 1359
= 15105 1359
* 57 1368
= 15107 1368
* 57 1431
= 15109 1431
imp 15108 15110
imp 15057 15111
* 57 1380
= 15113 8
* 57 1439
= 15115 779
imp 15114 15116
imp 15057 15117
all 15118
* 57 1393
= 15120 8
* 57 1448
= 15122 372
imp 15121 15123
imp 15071 15124
all 15125
all 15126
spec 15087 1359 15098
spec 15127 1 15128
spec 15119 1359 15129
spec 15112 8 15130
mp 15057 15131 15103
* 57 737
= 15133 737
* 57 751
= 15135 751
* 57 1476
= 15137 1476
imp 15136 15138
imp 15057 15139
* 57 771
= 15141 8
* 57 1484
= 15143 779
imp 15142 15144
imp 15057 15145
all 15146
* 57 790
= 15148 8
* 57 1493
= 15150 372
imp 15149 15151
imp 15071 15152
all 15153
all 15154
spec 15087 737 15098
spec 15155 1 15156
spec 15147 737 15157
spec 15140 20 15158
mp 15057 15159 15103
* 57 57
= 15161 57
* 57 981
= 15163 981
imp 15057 15164
imp 15162 15165
= 15056 8
= 15163 865
imp 15167 15168
imp 15162 15169
all 15170
= 15161 20
= 15163 372
imp 15167 15173
imp 15172 15174
all 15175
all 15176
* 57 956
= 15178 372
imp 15080 15179
imp 15172 15180
all 15181
all 15182
all 15183
spec 15096 57 15097
spec 15184 1 15185
spec 15177 57 15186
spec 15171 1 15187
spec 15166 113 15188
spec 59 57 591
mp 15162 15189 15190
mp 15057 15191 15103
mp 15134 15160 15192
mp 15106 15132 15193
mp 15055 15104 15194
= 750 61
imp 1559 15196
imp 1275 15197
= 770 65
imp 3540 15199
imp 1232 15200
all 15201
= 723 65
imp 281 15203
imp 1232 15204
all 15205
all 15206
spec 389 57 591
spec 15207 113 15208
spec 15202 57 15209
spec 15198 1361 15210
mp 1275 15211 1286
mp 1551 15212 1630
subst 15052 15053 1361 15195 15213
* 0 128
= 395 15215
spec 72 113 591
spec 15216 57 15217
subst 15051 724 1361 15214 15218
mp 15030 15050 15219
mp 3627 15220 3839
subst 14889 11449 11317 11500 15221
mp 15017 15029 15222
subst 14981 14995 4003 15016 15223
mp 14980 14994 15224
subst 14979 4004 3403 4067 15225
spec 353 14907 591
subst 14976 14977 3403 15226 15227
mp 14954 14975 15228
mp 3972 15229 4453
subst 14953 3852 3403 3971 15230
subst 14953 3403 11305 11603 15231
mp 14950 14951 15232
intro 15233
mp 14916 14948 15234
spec 11845 14862 11878
mp 11833 15236 11887
mp 14897 15237 591
mp 14912 15235 15238
mp 14906 14908 15239
intro 15240
mp 14898 14899 15241
mp 14878 14893 15242
s 14869
+ 15244 0
= 15245 345
imp 15246 95
all 15247
imp 15248 95
imp 15249 95
s 14879
+ 15251 0
= 15252 8
imp 15253 95
all 15254
imp 15255 95
imp 15256 95
imp 15257 14888
spec 343 14862 591
spec 15258 21 15259
+ 3224 345
s 15261
+ 15262 0
= 15263 15261
imp 15264 95
all 15265
imp 15266 95
+ 114 21
spec 173 15268 591
+ 345 15244
+ 15270 0
= 15271 15261
imp 15272 95
all 15273
imp 15274 95
= 15263 15270
imp 15276 95
all 15277
imp 15278 95
+ 3195 365
s 15280
+ 15281 0
+ 365 15251
= 15282 15283
imp 15284 95
all 15285
imp 15286 95
+ 15283 0
= 15288 8
imp 15289 95
all 15290
imp 15291 95
= 15282 8
imp 15293 95
all 15294
imp 15295 95
imp 15292 15296
imp 15287 15297
+ 11436 544
s 15299
+ 15300 0
= 15301 20
imp 15302 95
all 15303
imp 15304 95
= 15301 8
imp 15306 95
all 15307
imp 15308 95
imp 109 15309
imp 15305 15310
all 15311
s 14862
+ 21 15313
s 15268
spec 126 15315 591
spec 15312 15314 15316
spec 15298 15268 15317
+ 15315 1
= 15319 15314
spec 15277 1 591
+ 15262 1
= 15322 0
= 0 15270
= 15270 0
+ 4224 11995
+ 4223 11994
= 15327 727
+ 4228 11999
= 15329 757
+ 4231 12002
= 15331 3410
imp 15330 15332
imp 923 15333
+ 4236 12008
= 15335 8
+ 4239 12011
= 15337 865
imp 15336 15338
imp 923 15339
all 15340
+ 4245 12017
= 15342 8
+ 4248 12020
= 15344 372
imp 15343 15345
imp 942 15346
all 15347
all 15348
spec 13340 11994 13341
spec 15349 57 15350
spec 15341 727 15351
spec 15334 0 15352
mp 923 15353 978
+ 1362 1689
= 15355 726
+ 1370 1695
= 15357 756
+ 2494 2333
= 15359 856
imp 15358 15360
imp 850 15361
+ 1382 1705
= 15363 8
+ 2502 2343
= 15365 865
imp 15364 15366
imp 850 15367
all 15368
+ 1395 1716
= 15370 8
+ 4267 12062
= 15372 372
imp 15371 15373
imp 870 15374
all 15375
all 15376
spec 11761 1689 11762
spec 15377 57 15378
spec 15369 726 15379
spec 15362 8 15380
mp 850 15381 918
+ 1048 725
= 15383 725
+ 1056 755
= 15385 755
+ 1477 1792
= 15387 929
imp 15386 15388
imp 850 15389
+ 1068 1704
= 15391 8
+ 1485 1799
= 15393 865
imp 15392 15394
imp 850 15395
all 15396
+ 1081 1715
= 15398 8
+ 1494 1807
= 15400 372
imp 15399 15401
imp 870 15402
all 15403
all 15404
spec 4390 725 4391
spec 15405 57 15406
spec 15397 725 15407
spec 15390 20 15408
mp 850 15409 918
+ 1193 983
= 15411 983
imp 923 15412
imp 923 15413
= 15411 865
imp 3775 15415
imp 923 15416
all 15417
= 15411 372
imp 3775 15419
imp 942 15420
all 15421
all 15422
spec 7195 57 7196
spec 15423 57 15424
spec 15418 57 15425
spec 15414 113 15426
mp 923 15427 978
mp 923 15428 978
mp 15384 15410 15429
mp 15356 15382 15430
mp 15328 15354 15431
= 15313 11995
= 15244 0
= 15270 11796
imp 15434 15435
imp 11795 15436
= 15251 0
= 15283 11
imp 15438 15439
imp 366 15440
all 15441
spec 11810 15313 11811
spec 15442 4224 15443
spec 15437 11995 15444
mp 4281 15445 4417
+ 57 14862
+ 57 14869
= 15448 0
+ 1047 11317
+ 1061 11325
= 15451 12002
imp 12142 15452
imp 923 15453
+ 1073 11334
= 15455 865
imp 12149 15456
imp 923 15457
all 15458
+ 1086 11344
= 15460 372
imp 12156 15461
imp 942 15462
all 15463
all 15464
spec 4040 1360 4041
spec 15465 57 15466
spec 15459 11994 15467
spec 15454 0 15468
mp 923 15469 978
mp 12140 15470 12202
= 15448 1228
imp 14889 15472
imp 1227 15473
+ 57 14879
= 15475 11
imp 15021 15476
imp 1232 15477
all 15478
spec 1242 14862 1243
spec 15479 1047 15480
spec 15474 11317 15481
mp 1225 15482 1290
mp 15017 15483 15222
subst 15449 15450 11995 15471 15484
spec 353 14862 591
subst 15434 15447 11995 15485 15486
mp 15433 15446 15487
subst 15325 15326 3403 15432 15488
refl 15314
law 15490
subst 15324 15314 3403 15489 15491
= 15315 3403
= 15262 3974
= 15322 3977
imp 3976 15495
imp 15494 15496
= 15281 8
+ 15281 1
= 15499 11
imp 3976 15500
imp 15498 15501
all 15502
= 15300 8
+ 15300 20
= 15505 11
imp 281 15506
imp 15504 15507
all 15508
all 15509
spec 351 15315 591
spec 15510 1 15511
spec 15503 3403 15512
spec 15497 3851 15513
= 15262 0
+ 57 15268
+ 57 15261
= 15517 0
= 15268 4003
= 15261 0
= 15517 1228
imp 15520 15521
imp 1227 15522
= 15280 0
+ 57 15280
= 15525 11
imp 15524 15526
imp 1232 15527
all 15528
spec 1242 15268 1243
spec 15529 1047 15530
spec 15523 4003 15531
mp 1225 15532 1290
= 15261 11426
imp 2569 15534
imp 11424 15535
= 15280 11
imp 1020 15537
imp 11430 15538
all 15539
spec 11443 21 11444
spec 15540 11317 15541
spec 15536 4224 15542
mp 11422 15543 11509
mp 4281 15544 4417
subst 15520 13616 4003 13637 15545
mp 15519 15533 15546
subst 15518 4004 3403 4067 15547
spec 353 15268 591
subst 15515 15516 3403 15548 15549
mp 15493 15514 15550
mp 3972 15551 4453
subst 15323 3852 3403 3971 15552
subst 15323 3403 15314 15492 15553
mp 15320 15321 15554
intro 15555
mp 15279 15318 15556
= 15288 13772
imp 15558 95
all 15559
imp 15560 95
imp 15256 15561
imp 13771 15562
spec 13791 15313 13807
spec 15563 21 15564
mp 13767 15565 13822
mp 15249 15566 591
mp 15275 15557 15567
mp 15267 15269 15568
intro 15569
mp 15250 15260 15570
mp 14873 15243 15571
intro 15572
gen 15573
gen 15574
gen 15575
gen 15576
spec 14867 237 15577
spec 14860 128 15578
spec 14854 113 15579
spec 14849 0 15580
mp 550 15581 591
mp 14844 14845 15582
intro 15583
mp 13147 14841 15584
intro 15585
intro 15586
mp 13151 13847 15587
intro 15588
mp 13154 13156 15589
intro 15590
imp 13047 13038
imp 13066 13057
all 15593
spec 219 365 591
spec 15594 237 15595
spec 15592 0 15596
mp 13037 15597 591
mp 548 15598 591
mp 550 15591 15599
intro 15600
intro 15601
mp 566 13140 15602
intro 15603
mp 557 591 591
intro 15605
intro 15606
mp 13036 591 15607
intro 15608
dne 15609
mp 557 15604 15610
intro 15611
mp 551 591 591
intro 15613
intro 15614
mp 13036 591 15615
intro 15616
dne 15617
mp 551 15612 15618
intro 15619
mp 543 591 591
intro 15621
intro 15622
mp 13080 591 15623
intro 15624
dne 15625
mp 543 15620 15626
intro 15627
mp 537 591 591
intro 15629
intro 15630
mp 13080 591 15631
intro 15632
dne 15633
mp 537 15628 15634
intro 15635
mp 12878 591 591
intro 15637
intro 15638
mp 12880 591 15639
intro 15640
dne 15641
mp 522 15642 591
mp 526 591 591
intro 15644
intro 15645
mp 12876 15643 15646
intro 15647
dne 15648
intro 15649
mp 527 15636 15650
intro 15651
intro 15652
intro 15653
intro 15654
intro 15655
gen 15656
gen 15657
gen 15658
gen 15659
gen 15660
gen 15661
intro 15662
imp 118 95
= 16 20
spec 508 8 591
+ 8 20
= 15667 0
mp 212 591 591
intro 15669
intro 15670
mp 215 591 15671
intro 15672
dne 15673
imp 653 2236
spec 198 20 591
spec 15675 8 15676
mp 15664 15677 591
mp 211 15674 15678
spec 18 0 591
spec 17 8 15680
subst 15668 11 20 15679 15681
mp 15665 15666 15682
intro 15683
mp 510 591 15684
intro 15685
= 0 8
mp 213 591 591
intro 15688
intro 15689
mp 215 591 15690
intro 15691
dne 15692
mp 118 15693 591
refl 0
law 15695
subst 15687 0 1 15694 15696
spec 103 20 591
subst 2236 1 0 15697 15698
mp 510 591 15699
intro 15700
mp 15664 15686 15701
intro 15702
dne 15703
intro 15704
gen 15705
gen 15706
gen 15707
mp 518 15663 15708
intro 15709
imp 293 183
+ 149 0
= 15712 128
imp 15713 95
imp 449 15714
imp 15715 95
imp 15716 95
all 15717
imp 15718 95
imp 299 15719
imp 15720 95
imp 15711 15721
imp 15722 95
imp 15723 95
all 15724
= 430 237
imp 15726 95
imp 322 15727
imp 15728 95
imp 15729 95
all 15730
imp 15731 95
imp 471 15732
imp 15733 95
imp 467 15734
imp 15735 95
imp 15736 95
all 15737
imp 15738 95
spec 479 20 591
spec 15739 8 15740
= 28 128
imp 15742 95
all 15743
imp 15744 95
+ 8 76
= 15746 113
spec 15743 76 591
+ 20 149
= 15749 0
imp 13168 444
= 221 128
imp 15752 95
all 15753
imp 15754 95
= 148 237
imp 15756 95
imp 273 15757
imp 15758 95
imp 15759 95
all 15760
imp 15761 95
imp 15755 15762
imp 15763 95
imp 15751 15764
imp 15765 95
= 0 128
imp 13168 15767
+ 395 8
= 15769 237
imp 15770 95
all 15771
imp 15772 95
imp 15773 95
imp 449 15774
imp 15775 95
imp 15755 15776
imp 15777 95
imp 15768 15778
imp 15779 95
imp 15780 15713
imp 15766 15781
= 128 1
imp 15783 444
= 221 237
imp 15785 95
all 15786
imp 15787 95
* 237 20
+ 15789 0
= 15790 362
imp 15791 95
imp 608 15792
imp 15793 95
imp 15794 95
all 15795
imp 15796 95
imp 15788 15797
imp 15798 95
imp 15784 15799
imp 15800 95
= 0 237
imp 15783 15802
+ 369 8
= 15804 362
imp 15805 95
all 15806
imp 15807 95
imp 15808 95
imp 273 15809
imp 15810 95
imp 15788 15811
imp 15812 95
imp 15803 15813
imp 15814 95
imp 15815 276
imp 15801 15816
all 15817
= 450 611
imp 15819 95
imp 449 15820
imp 15821 95
imp 15822 95
all 15823
imp 15824 95
imp 299 15825
imp 15826 95
imp 445 15827
imp 15828 95
= 0 362
imp 293 15830
= 323 611
imp 15832 95
all 15833
imp 15834 95
imp 15835 95
imp 322 15836
imp 15837 95
imp 299 15838
imp 15839 95
imp 15831 15840
imp 15841 95
= 430 362
imp 15842 15843
imp 15829 15844
all 15845
all 15846
spec 492 113 591
spec 15847 20 15848
spec 15818 0 15849
spec 15782 8 15850
mp 15723 15851 591
mp 316 15852 591
* 0 20
+ 15854 8
+ 149 20
= 0 15856
= 15856 45
* 0 113
= 304 15859
spec 72 20 591
spec 15860 0 15861
refl 372
law 15863
subst 15858 76 15854 15862 15864
subst 15857 372 15855 15865 15864
+ 8 15854
= 28 45
spec 18 8 591
spec 15868 15854 15869
= 15749 28
refl 15746
law 15872
subst 15871 76 15854 15862 15873
subst 15750 15867 15855 15870 15874
subst 15750 15855 372 15866 15875
subst 15750 372 113 15853 15876
mp 15747 15748 15877
intro 15878
mp 15745 591 15879
intro 15880
gen 15881
mp 15725 15741 15882
intro 15883
dne 15884
intro 15885
gen 15886
gen 15887
gen 15888
mp 514 15710 15889
intro 15890
imp 293 95
imp 13168 293
+ 264 0
= 15894 237
imp 15895 95
imp 273 15896
imp 15897 95
imp 15898 95
all 15899
imp 15900 95
imp 15755 15901
imp 15902 95
imp 15893 15903
imp 15904 95
imp 15780 454
imp 15905 15906
imp 15755 15907
imp 15815 279
imp 15801 15909
imp 15788 15910
all 15911
imp 15843 95
imp 322 15913
imp 15914 95
imp 15842 15915
imp 15829 15916
imp 299 15917
all 15918
all 15919
spec 486 113 591
spec 15920 20 15921
spec 15912 8 15922
spec 15908 0 15923
= 1 20
imp 15925 95
= 5 113
imp 15927 95
all 15928
imp 15929 95
imp 3976 95
imp 15931 225
imp 103 15932
spec 202 1 591
spec 15933 20 15934
mp 15930 15935 15698
subst 183 1 20 591 4449
mp 293 591 15937
intro 15938
mp 15926 15936 15939
mp 299 15924 15940
mp 461 15941 591
mp 334 15942 591
mp 431 591 591
intro 15944
intro 15945
mp 433 15943 15946
intro 15947
dne 15948
mp 431 591 15949
intro 15950
+ 383 8
= 15952 0
mp 318 591 591
intro 15954
intro 15955
mp 333 591 15956
intro 15957
dne 15958
mp 293 15959 591
spec 6 0 591
= 15952 16
= 383 0
= 383 15854
refl 75
law 15965
subst 15964 20 1 591 15966
subst 15963 736 1 1614 15967
refl 430
law 15969
subst 15962 75 1 15968 15970
subst 15953 5 0 15961 15971
subst 15953 0 113 15960 15972
mp 431 591 15973
intro 15974
mp 15892 15951 15975
intro 15976
dne 15977
intro 15978
intro 15979
gen 15980
gen 15981
gen 15982
gen 15983
mp 493 15891 15984
intro 15985
mp 458 591 591
intro 15987
intro 15988
mp 460 591 15989
intro 15990
dne 15991
mp 299 15992 591
= 15952 128
imp 15994 95
imp 642 15995
imp 15996 95
+ 395 20
= 15998 237
imp 15999 95
all 16000
imp 16001 95
imp 16002 95
imp 642 16003
imp 16004 95
imp 263 16000
imp 16006 95
+ 391 0
= 16008 362
imp 16009 95
imp 608 16010
imp 16011 95
= 8 20
imp 16013 95
imp 1233 16014
+ 264 8
= 16016 237
imp 16017 95
imp 588 16018
imp 16019 95
+ 391 20
= 16021 362
imp 16022 95
imp 526 16023
imp 16024 95
* 237 8
+ 16026 0
= 16027 362
imp 16028 95
imp 608 16029
imp 16030 95
imp 2706 282
imp 16032 95
imp 16031 16033
imp 16025 16034
* 362 237
+ 16036 113
= 16037 611
imp 16038 95
imp 12887 16039
imp 16040 95
* 362 8
+ 16042 0
= 16043 611
imp 16044 95
imp 620 16045
imp 16046 95
imp 1233 95
imp 1558 16048
imp 16049 95
imp 16047 16050
imp 16041 16051
all 16052
= 259 624
imp 16054 95
all 16055
imp 16056 95
* 611 362
+ 16058 20
= 16059 624
imp 16060 95
imp 16057 16061
imp 16062 95
* 611 8
+ 16064 0
= 16065 624
imp 16066 95
imp 634 16067
imp 16068 95
imp 1564 282
imp 16070 95
imp 16069 16071
imp 16063 16072
all 16073
all 16074
* 624 113
+ 16076 20
= 16077 3310
imp 16078 95
imp 8305 16079
imp 16080 95
* 624 8
+ 16082 0
= 16083 3310
imp 16084 95
imp 13873 16085
imp 16086 95
imp 16087 284
imp 16081 16088
all 16089
all 16090
all 16091
= 265 4630
imp 16093 95
imp 263 16094
imp 16095 95
= 275 4630
imp 16097 95
imp 273 16098
imp 16099 95
imp 16100 284
imp 16096 16101
all 16102
all 16103
all 16104
all 16105
spec 291 237 591
spec 16106 128 16107
spec 16092 113 16108
spec 16075 8 16109
spec 16053 0 16110
spec 16035 20 16111
mp 16020 16112 591
mp 16007 16113 591
mp 16013 591 591
intro 16115
intro 16116
mp 16015 16114 16117
intro 16118
dne 16119
subst 16012 8 20 16120 591
intro 16121
mp 263 591 591
mp 15999 16123 591
intro 16124
mp 16007 16122 16125
mp 269 591 16126
intro 16127
gen 16128
mp 16001 591 16129
intro 16130
dne 16131
intro 16132
mp 16002 591 591
intro 16134
intro 16135
mp 16004 591 16136
intro 16137
dne 16138
mp 16002 16133 16139
intro 16140
mp 642 591 591
intro 16142
intro 16143
mp 16004 591 16144
intro 16145
dne 16146
mp 642 16141 16147
intro 16148
= 8 128
imp 13168 16150
imp 15755 16005
imp 16152 95
imp 16151 16153
mp 16152 591 591
intro 16155
intro 16156
mp 16154 591 16157
intro 16158
dne 16159
mp 15755 16160 591
mp 16005 16149 16161
intro 16162
mp 451 591 591
intro 16164
intro 16165
mp 453 591 16166
intro 16167
dne 16168
mp 451 16163 16169
intro 16170
mp 449 591 591
intro 16172
intro 16173
mp 453 591 16174
intro 16175
dne 16176
mp 449 16171 16177
intro 16178
mp 454 16179 591
mp 15997 591 16180
intro 16181
gen 16182
mp 456 15993 16183
intro 16184
dne 16185
intro 16186
intro 16187
intro 16188
gen 16189
gen 16190
gen 16191
gen 16192
mp 487 15986 16193
intro 16194
= 430 128
imp 16196 95
imp 322 16197
imp 16198 95
imp 16199 95
all 16200
imp 16201 95
imp 16202 95
all 16203
imp 16204 95
imp 225 16205
spec 442 8 591
spec 16206 0 16207
spec 15933 0 15934
spec 103 0 591
mp 103 16209 16210
subst 183 1 0 591 4449
mp 183 591 16212
intro 16213
mp 15931 16211 16214
mp 225 16208 16215
imp 15725 95
imp 13168 183
imp 279 95
all 16219
imp 16220 95
imp 15755 16221
imp 16222 95
imp 16218 16223
imp 16224 95
imp 16225 95
all 16226
imp 16227 95
spec 16226 8 591
imp 454 15905
imp 279 15801
all 16231
imp 15915 15829
all 16233
all 16234
spec 465 113 591
spec 16235 20 16236
spec 16232 8 16237
spec 16230 0 16238
mp 434 16239 591
mp 461 16229 16240
intro 16241
mp 16228 591 16242
intro 16243
gen 16244
mp 436 591 16245
intro 16246
dne 16247
mp 16217 591 16248
intro 16249
gen 16250
mp 439 16216 16251
intro 16252
dne 16253
mp 478 591 16254
intro 16255
imp 183 4443
* 8 1
+ 16258 0
= 16259 20
imp 16260 95
imp 231 16261
imp 16262 95
imp 16263 95
all 16264
imp 16265 95
imp 225 16266
imp 16267 95
imp 16257 16268
imp 16269 95
spec 476 1 591
intro 4449
mp 16257 591 16272
imp 225 15931
spec 181 1 591
spec 16274 0 16275
mp 225 16276 591
subst 15687 0 1 591 15696
mp 3976 16277 16278
intro 16279
dne 16280
intro 16281
mp 16267 16273 16282
intro 16283
mp 16270 16271 16284
intro 16285
mp 478 591 16286
intro 16287
mp 184 16256 16288
intro 16289
dne 16290
gen 16291
gen 16292
mp 480 16195 16293
intro 16294
spec 16274 20 16275
= 221 160
imp 16297 95
all 16298
imp 16299 95
imp 178 225
imp 16300 16301
imp 109 225
imp 471 16303
all 16304
spec 126 57 591
spec 16305 185 16306
spec 16302 20 16307
imp 103 410
spec 167 1 591
spec 16309 0 16310
mp 103 16311 16210
mp 410 16308 16312
mp 322 591 591
intro 16314
intro 16315
mp 433 591 16316
intro 16317
dne 16318
mp 322 16313 16319
mp 299 16296 16320
refl 20
law 16322
subst 317 20 1 591 16323
mp 15925 16321 16324
intro 16325
dne 16326
intro 16327
mp 445 591 16328
spec 455 0 591
mp 434 16330 591
intro 16331
intro 16332
mp 458 16329 16333
intro 16334
intro 16335
gen 16336
gen 16337
gen 16338
gen 16339
mp 466 16295 16340
intro 16341
spec 226 0 591
mp 225 16343 591
imp 15719 95
all 16345
imp 16346 95
imp 15732 95
all 16348
imp 16349 95
subst 494 8 185 591 2164
= 10 160
imp 16352 95
all 16353
imp 16354 95
* 160 0
+ 16356 8
= 16357 128
imp 16358 95
all 16359
imp 16360 95
imp 16361 95
imp 16355 16362
imp 16363 95
imp 16364 95
all 16365
spec 428 0 591
spec 427 20 16367
= 10 235
imp 16369 95
all 16370
imp 16371 95
* 258 8
+ 16373 0
= 16374 237
imp 16375 95
imp 16372 16376
imp 16377 95
imp 16378 95
all 16379
imp 16380 95
imp 16381 95
all 16382
imp 16383 95
= 10 238
imp 16385 95
all 16386
imp 16387 95
+ 243 0
= 16389 362
imp 16390 95
imp 16388 16391
imp 16392 95
imp 16393 95
all 16394
imp 16395 95
imp 16396 95
all 16397
imp 16398 95
spec 16397 0 591
= 161 258
imp 16401 95
all 16402
imp 16403 95
imp 16404 16359
imp 16405 95
spec 16379 8 591
mp 16404 591 591
mp 16358 16408 591
intro 16409
mp 16406 16407 16410
intro 16411
mp 16381 16400 16412
intro 16413
mp 16399 591 16414
intro 16415
gen 16416
mp 16360 591 16417
intro 16418
dne 16419
intro 16420
mp 16361 591 591
intro 16422
intro 16423
mp 16363 591 16424
intro 16425
dne 16426
mp 16361 16421 16427
intro 16428
mp 16355 591 591
intro 16430
intro 16431
mp 16363 591 16432
intro 16433
dne 16434
mp 16355 16429 16435
intro 16436
mp 16364 16437 591
mp 16384 591 16438
intro 16439
gen 16440
mp 16366 16368 16441
intro 16442
dne 16443
subst 16350 185 8 16351 16444
mp 16347 591 16445
intro 16446
gen 16447
mp 188 16344 16448
intro 16449
dne 16450
intro 16451
gen 16452
gen 16453
mp 443 16342 16454
intro 16455
= 417 160
imp 16457 95
all 16458
imp 16459 95
imp 16460 95
imp 415 16461
imp 16462 95
imp 16463 95
all 16464
imp 16465 95
imp 427 16466
all 16467
= 16357 1
imp 16469 95
all 16470
imp 16471 95
imp 16472 95
imp 16355 16473
imp 16474 95
imp 16475 95
all 16476
imp 16477 95
ind 427
+ 64 1
= 16480 1
imp 16481 95
all 16482
imp 16483 95
imp 16484 95
imp 410 16485
imp 16486 95
spec 16476 1 591
spec 410 0 591
mp 410 591 16489
* 185 1
+ 16491 1
= 16492 1
spec 16482 1 591
* 9 1
+ 16495 1
= 16496 0
mul0 185
law 16498
add0 16491
law 16500
subst 16497 16491 1 16499 16501
mp 16493 16494 16502
intro 16503
mp 16484 16490 16504
intro 16505
mp 16487 16488 16506
intro 16507
mp 16478 16479 16508
+ 246 8
= 16510 258
imp 16511 95
all 16512
imp 16513 95
imp 16514 95
imp 16372 16515
imp 16516 95
imp 16517 95
all 16518
imp 16519 95
mp 421 591 591
intro 16521
intro 16522
mp 423 591 16523
intro 16524
dne 16525
* 238 0
+ 16527 8
= 16528 235
imp 16529 95
all 16530
imp 16531 95
imp 16532 95
imp 16388 16533
imp 16534 95
imp 16535 95
all 16536
imp 16537 95
= 9 258
imp 16539 95
s 160
+ 16541 0
= 16542 235
imp 16543 95
all 16544
imp 16545 95
+ 246 160
= 16547 258
imp 16548 95
all 16549
imp 16550 95
imp 16551 95
imp 16546 16552
imp 16553 95
spec 16536 9 591
= 161 235
imp 16556 95
all 16557
imp 16558 95
imp 1042 95
s 258
+ 16561 0
= 16562 8
imp 16563 95
all 16564
imp 16565 95
imp 16560 16566
imp 7418 16567
spec 202 9 591
spec 16568 258 16569
mp 16559 16570 591
mp 16540 16571 591
mp 16546 591 16572
+ 416 9
= 16574 160
spec 16549 0 591
+ 243 160
= 16577 0
s 417
+ 243 20
s 16580
= 16581 185
refl 16579
law 16583
subst 16582 417 20 591 16584
addS 416 8
law 16586
subst 16578 16579 160 16585 16587
mp 16575 16576 16588
intro 16589
mp 16551 16573 16590
intro 16591
mp 16554 16555 16592
intro 16593
mp 16538 591 16594
intro 16595
= 221 235
imp 16597 95
all 16598
imp 16599 95
+ 246 1
= 16601 258
imp 16602 95
all 16603
imp 16604 95
imp 16605 95
imp 16600 16606
imp 16607 95
spec 16536 1 591
spec 410 113 591
mp 16600 591 16610
* 258 185
+ 16612 1
= 16613 160
spec 16603 185 591
* 235 9
+ 16616 1
= 16617 0
+ 416 258
+ 243 235
= 16620 0
+ 70 0
+ 70 160
= 16622 16623
= 0 235
= 0 160
refl 9
law 16627
subst 16626 9 258 591 16628
refl 258
law 16630
subst 16625 258 9 16629 16631
+ 64 9
refl 16633
law 16634
subst 16624 9 258 16632 16635
subst 16621 16574 160 16588 16636
mulS 258 0
law 16638
add0 16612
law 16640
subst 16618 16612 16619 16639 16641
subst 16618 16619 160 16637 16642
mp 16614 16615 16643
intro 16644
mp 16605 16611 16645
intro 16646
mp 16608 16609 16647
intro 16648
mp 16538 591 16649
intro 16650
mp 16540 16596 16651
intro 16652
dne 16653
mp 16538 591 16654
intro 16655
gen 16656
mp 420 16526 16657
intro 16658
dne 16659
intro 16660
mp 415 591 591
intro 16662
intro 16663
mp 423 591 16664
intro 16665
dne 16666
mp 415 16661 16667
mp 16520 591 16668
intro 16669
gen 16670
mp 426 591 16671
intro 16672
dne 16673
intro 16674
gen 16675
mp 16468 16509 16676
gen 16677
mp 429 16456 16678
intro 16679
gen 16312
mp 411 16680 16681
intro 16682
+ 16026 128
* 362 16684
= 16685 0
* 391 0
+ 16687 393
* 16036 8
* 362 128
+ 16689 16690
= 16691 0
+ 76 393
+ 149 16690
= 16694 15712
refl 16693
law 16696
subst 16695 393 8 591 16697
+ 70 16690
= 16691 16699
refl 16688
law 16701
subst 16700 391 20 591 16702
subst 16692 16693 372 16698 16703
* 128 237
* 0 16705
* 113 237
+ 16706 16707
= 0 16691
+ 16706 393
* 237 362
* 8 16711
+ 16712 16690
+ 16712 0
= 16713 16714
* 0 362
= 367 16716
spec 72 237 591
spec 16717 113 16718
refl 16710
law 16720
subst 16715 393 16707 16719 16721
+ 0 16690
= 16691 16723
= 16689 0
* 16705 0
* 16711 8
= 16727 0
* 0 237
* 128 16729
* 8 362
* 237 16731
= 16732 0
* 15215 237
* 8 237
* 16735 0
* 8 369
= 16736 16737
spec 92 0 591
spec 91 128 16739
spec 16738 237 16740
* 395 237
* 16026 362
= 16743 16716
= 369 16729
spec 72 128 591
spec 16745 0 16746
refl 16742
law 16748
subst 16744 395 15215 16747 16749
= 0 16743
* 16026 0
* 237 65
= 16752 16753
* 16042 0
* 362 65
= 16755 16756
all 16757
spec 92 128 591
spec 16758 0 16759
spec 16754 237 16760
subst 16751 16742 16730 16761 16749
subst 16733 16742 16734 16750 16762
subst 16733 16734 16706 16741 16763
* 128 369
* 237 16042
= 16766 369
spec 16717 0 16718
refl 16765
law 16769
subst 16767 369 16729 16768 16770
* 16711 0
* 237 367
= 16772 16773
spec 16758 237 16759
spec 16774 0 16775
subst 16728 16765 16730 16771 16776
subst 16728 16730 16706 16764 16777
= 16689 70
spec 16717 128 16718
refl 16687
law 16781
subst 16779 391 16705 16780 16782
subst 16725 16726 16706 16778 16783
subst 16724 16687 16706 16784 16702
subst 16692 16710 16708 16722 16785
subst 16709 16688 16708 16786 16702
+ 15215 113
* 237 16788
+ 16735 128
* 362 16790
= 16791 0
* 237 15215
+ 16793 393
* 362 16735
+ 16795 16690
= 16796 0
= 16796 16723
= 16795 0
* 0 391
* 8 16036
= 16801 65
refl 16800
law 16803
subst 16802 391 16705 16780 16804
* 16729 128
* 16731 0
* 8 367
= 16807 16808
spec 91 237 16739
spec 16809 128 16810
* 369 128
* 16042 237
= 16813 16729
refl 16812
law 16815
subst 16814 369 16729 16768 16816
= 0 16813
* 16064 0
* 611 65
= 16819 16820
all 16821
spec 92 237 591
spec 16822 0 16823
spec 16757 128 16824
subst 16818 16812 16793 16825 16816
subst 16799 16812 16806 16817 16826
subst 16799 16806 16800 16811 16827
subst 16799 16800 16706 16805 16828
refl 16794
law 16830
subst 16798 16793 16706 16829 16831
subst 16797 16710 16708 16722 16832
+ 16735 0
* 362 16834
+ 16795 367
= 16835 16836
* 611 11
+ 16064 12888
= 16838 16839
all 16840
spec 80 237 591
spec 16841 15215 16842
spec 16837 113 16843
subst 16792 16794 16708 16833 16844
= 16685 367
+ 0 128
= 16684 16847
refl 396
law 16849
subst 16848 395 15215 16747 16850
refl 397
law 16852
subst 16846 396 16788 16851 16853
subst 16686 16789 16708 16845 16854
subst 16686 16708 16688 16787 16855
subst 16686 16688 372 16704 16856
intro 16857
intro 16858
gen 16859
gen 16860
gen 16861
gen 16862
gen 16863
gen 16864
mp 406 16683 16865
intro 16866
= 264 0
* 8 20
* 20 113
= 16870 76
refl 16869
law 16872
subst 16871 20 0 591 16873
= 264 15859
refl 383
law 16876
subst 16875 113 8 591 16877
subst 16868 16869 65 16874 16878
intro 16879
intro 16880
gen 16881
gen 16882
gen 16883
gen 16884
mp 390 16867 16885
intro 16886
+ 16064 237
+ 16042 128
+ 16888 16889
= 16890 0
* 363 0
+ 16892 365
* 12925 8
+ 16894 544
= 16895 0
+ 76 365
+ 149 544
= 16898 15712
refl 16897
law 16900
subst 16899 365 8 591 16901
+ 70 544
= 16895 16903
refl 16893
law 16905
subst 16904 363 20 591 16906
subst 16896 16897 372 16902 16907
+ 16716 4663
+ 16729 16909
= 0 16895
+ 16729 16716
+ 16912 4663
* 8 611
+ 16731 16914
+ 16915 0
+ 16914 0
+ 16731 16917
= 16916 16918
* 20 611
+ 16920 8
+ 16921 0
+ 16920 11
= 16922 16923
all 16924
spec 26 16729 591
spec 16925 16716 16926
spec 16919 4663 16927
+ 16912 365
+ 16915 544
= 16930 16916
refl 16929
law 16932
subst 16931 365 4663 13004 16933
= 16895 13014
= 16894 0
* 4679 0
* 4702 8
= 16938 0
+ 369 367
+ 16042 16064
= 16941 0
+ 16729 367
+ 16731 16064
+ 16731 0
= 16944 16945
* 0 611
= 12888 16947
spec 72 362 591
spec 16948 0 16949
refl 16943
law 16951
subst 16946 367 16716 16950 16952
+ 0 16064
= 16941 16954
refl 16940
law 16956
subst 16955 369 16729 16768 16957
subst 16942 16943 16912 16953 16958
* 4702 0
+ 367 12888
= 16960 16961
* 10021 0
+ 12888 65
= 16963 16964
all 16965
spec 86 237 591
spec 16966 362 16967
spec 16962 0 16968
subst 16939 16940 16912 16959 16969
= 16894 70
+ 0 611
= 3279 16972
spec 18 362 591
spec 16973 237 16974
refl 16892
law 16976
subst 16971 363 4679 16975 16977
subst 16936 16937 16912 16970 16978
subst 16935 16892 16912 16979 16906
subst 16896 16929 16913 16934 16980
subst 16896 16913 16910 16928 16981
subst 16911 16893 16910 16982 16906
+ 16716 128
+ 16729 113
+ 16984 16985
+ 16914 237
+ 16731 128
+ 16987 16988
= 16989 0
+ 16729 4663
+ 16716 16991
+ 16914 16945
= 16993 16918
* 20 624
+ 16995 11
+ 16995 0
+ 8 16997
= 16996 16998
all 16999
spec 37 16716 591
spec 17000 16729 17001
spec 16994 4663 17002
+ 128 16985
+ 16716 17004
+ 237 16988
+ 16914 17006
= 17007 16917
= 17006 0
+ 16729 365
+ 16731 544
= 17011 16945
refl 17010
law 17013
subst 17012 365 4663 13004 17014
+ 237 16945
+ 16731 549
= 17016 17017
+ 362 11
+ 8 538
= 17019 17020
all 17021
spec 37 128 591
spec 17022 16729 17023
spec 17018 113 17024
subst 17009 17010 16991 17015 17025
refl 17005
law 17027
subst 17008 17004 16991 17026 17028
+ 16987 0
+ 16914 549
= 17030 17031
+ 16995 8
+ 17033 0
= 17034 16996
all 17035
spec 26 16716 591
spec 17036 128 17037
spec 17032 16985 17038
subst 16990 17005 16992 17029 17039
subst 16990 16992 16910 17003 17040
+ 16984 370
+ 16987 16889
= 17043 17030
= 16889 16847
refl 370
law 17046
subst 17045 369 16729 16768 17047
refl 17042
law 17049
subst 17044 370 16985 17048 17050
+ 0 16889
= 16890 17052
= 16888 13001
refl 368
law 17055
subst 17054 367 16716 16950 17056
refl 371
law 17058
subst 17053 368 16984 17057 17059
subst 16891 17042 16986 17051 17060
subst 16891 16986 16910 17041 17061
subst 16891 16910 16893 16983 17062
subst 16891 16893 372 16908 17063
intro 17064
intro 17065
gen 17066
gen 17067
gen 17068
gen 17069
gen 17070
gen 17071
gen 17072
mp 382 16887 17073
intro 17074
+ 731 8
= 0 17076
= 17076 0
= 17076 16
refl 356
law 17080
subst 17079 355 1 1325 17081
subst 17078 5 0 15961 17082
subst 17077 356 0 17083 17081
subst 281 0 356 17084 591
intro 17085
gen 17086
gen 17087
gen 17088
mp 361 17075 17089
intro 17090
spec 17 57 15680
= 0 3298
s 2
= 8071 185
refl 17094
law 17096
subst 17095 2 0 2754 17097
addS 0 1
law 17099
subst 7866 17094 185 17098 17100
refl 7421
law 17102
subst 17093 7421 185 17101 17103
subst 7555 7421 221 17092 17104
gen 17105
mp 354 17091 17106
intro 17107
+ 20 113
= 17109 28
refl 15667
law 17111
subst 17110 20 0 591 17112
+ 0 113
= 365 17114
refl 345
law 17116
subst 17115 113 8 591 17117
subst 1020 15667 11 17113 17118
intro 17119
intro 17120
gen 17121
gen 17122
gen 17123
gen 17124
mp 352 17108 17125
intro 17126
imp 196 95
spec 233 0 591
spec 232 8 17129
mp 17128 17130 591
mp 178 591 17131
intro 17132
dne 17133
intro 17134
gen 17135
gen 17136
mp 344 17127 17137
intro 17138
imp 7963 307
imp 17140 95
= 113 20
imp 17142 95
imp 105 17143
+ 274 113
= 17145 237
imp 17146 95
imp 11195 17147
imp 17148 95
+ 15789 128
= 17150 362
imp 17151 95
imp 8006 17152
imp 17153 95
imp 1559 95
imp 40 17155
imp 17156 95
imp 16031 17157
imp 17154 17158
* 362 113
+ 17160 237
= 17161 611
imp 17162 95
imp 10085 17163
imp 17164 95
imp 3540 95
imp 280 17166
imp 17167 95
imp 16047 17168
imp 17165 17169
all 17170
* 611 128
+ 17172 20
= 17173 624
imp 17174 95
imp 16057 17175
imp 17176 95
imp 16069 16033
imp 17177 17178
all 17179
all 17180
spec 16092 8 16108
spec 17181 113 17182
spec 17171 0 17183
spec 17159 20 17184
mp 17149 17185 591
mp 16007 17186 591
mp 17142 591 591
intro 17188
intro 17189
mp 17144 17187 17190
intro 17191
dne 17192
intro 17193
mp 16007 17194 16125
mp 17142 591 17195
intro 17196
gen 17197
mp 16001 591 17198
intro 17199
dne 17200
intro 17201
mp 16002 17202 16139
intro 17203
mp 642 17204 16147
intro 17205
= 1 113
imp 17207 95
= 5 128
imp 17209 95
all 17210
imp 17211 95
spec 15933 113 15934
spec 103 113 591
mp 17212 17213 17214
subst 183 1 113 591 4449
mp 13168 591 17216
intro 17217
mp 17208 17215 17218
mp 15755 16160 17219
mp 16005 17206 17220
intro 17221
mp 7963 591 591
mp 306 17223 591
intro 17224
mp 17141 17222 17225
mp 40 591 17226
intro 17227
gen 17228
mp 308 591 17229
intro 17230
dne 17231
intro 17232
mp 309 591 591
intro 17234
intro 17235
mp 311 591 17236
intro 17237
dne 17238
mp 309 17233 17239
intro 17240
mp 303 591 591
intro 17242
intro 17243
mp 311 591 17244
intro 17245
dne 17246
mp 303 17241 17247
intro 17248
mp 313 591 591
intro 17250
intro 17251
mp 315 591 17252
intro 17253
dne 17254
mp 299 17255 15940
mp 312 17249 17256
mp 105 591 17257
intro 17258
subst 15687 0 113 15960 15696
mp 295 591 591
intro 17261
intro 17262
mp 315 591 17263
intro 17264
dne 17265
mp 293 17266 591
subst 281 113 0 17260 17267
mp 105 591 17268
intro 17269
mp 15892 17259 17270
intro 17271
dne 17272
intro 17273
intro 17274
gen 17275
gen 17276
gen 17277
gen 17278
mp 340 17139 17279
intro 17280
= 237 185
imp 17282 95
all 17283
spec 226 128 591
= 221 258
imp 17286 95
all 17287
imp 17288 95
imp 2231 225
imp 16600 17290
spec 16305 160 16306
spec 17291 128 17292
spec 16309 20 16310
mp 15930 17294 15698
mp 17289 17293 17295
intro 16123
intro 17297
mp 268 591 17298
intro 17299
dne 17300
mp 263 17296 17301
mp 15788 17285 17302
= 128 20
imp 280 95
imp 17304 17305
imp 17306 95
= 236 9
imp 17308 95
all 17309
imp 17310 95
* 185 128
+ 17312 113
= 17313 362
imp 17314 95
imp 17311 17315
imp 17316 95
* 185 20
+ 17318 8
= 17319 362
imp 17320 95
imp 165 17321
imp 17322 95
= 114 237
imp 17324 95
all 17325
imp 17326 95
= 549 113
imp 17328 95
all 17329
imp 17330 95
= 11 362
imp 17332 95
all 17333
imp 17334 95
imp 17335 3540
imp 7305 17336
spec 206 128 591
spec 17337 20 17338
= 259 160
imp 17340 95
all 17341
imp 17342 95
* 9 113
+ 17344 20
= 17345 611
+ 64 128
= 17347 611
imp 17348 2236
imp 17346 17349
imp 17343 17350
= 236 258
imp 17352 95
all 17353
imp 17354 95
* 160 8
+ 17356 113
= 17357 624
+ 16356 237
= 17359 624
imp 17360 196
imp 17358 17361
imp 17355 17362
all 17363
= 2139 235
imp 17365 95
all 17366
imp 17367 95
+ 16373 128
= 17369 3310
+ 416 20
= 17371 3310
imp 17372 196
imp 17370 17373
imp 17368 17374
all 17375
all 17376
= 244 4630
= 247 4630
imp 17379 196
imp 17378 17380
imp 242 17381
all 17382
all 17383
all 17384
v n11
= 244 17386
= 247 17386
imp 17388 196
imp 17387 17389
imp 242 17390
all 17391
all 17392
all 17393
all 17394
spec 256 362 591
spec 17395 0 17396
spec 17385 8 17397
spec 17377 113 17398
spec 17364 20 17399
spec 17351 128 17400
mp 165 17401 591
mp 17320 17402 591
mp 17314 17403 591
mp 17331 17339 17404
= 2139 160
imp 17406 95
all 17407
imp 17408 95
* 9 237
+ 17410 128
= 17411 611
+ 64 20
= 17413 611
imp 17414 17335
imp 17412 17415
imp 17409 17416
= 8293 258
imp 17418 95
all 17419
imp 17420 95
+ 17356 237
= 17422 624
+ 16356 113
= 17424 624
imp 17425 196
imp 17423 17426
imp 17421 17427
all 17428
s 611
+ 17430 0
= 17431 235
imp 17432 95
all 17433
imp 17434 95
+ 16373 362
= 17436 3310
imp 17437 17373
imp 17435 17438
all 17439
all 17440
spec 17385 113 17397
spec 17441 8 17442
spec 17429 128 17443
spec 17417 20 17444
mp 17311 17445 591
mp 17314 17446 591
mp 17320 17447 591
mp 17327 17405 17448
mp 17304 591 17449
+ 17312 8
= 17313 17451
= 16847 45
imp 17453 17304
= 13001 16
imp 17455 1558
all 17456
spec 49 113 591
spec 17457 8 17458
spec 17454 17312 17459
= 17411 0
= 611 0
= 17345 17413
refl 128
law 17464
subst 15802 128 20 17449 17465
refl 17319
law 17467
subst 17463 20 128 17466 17468
= 0 17345
subst 17470 17319 362 591 17468
subst 17462 17319 17451 17469 17471
subst 17461 362 17451 17472 591
mp 17452 17460 17473
mp 280 17450 17474
intro 17475
intro 17476
mp 17320 591 591
intro 17478
intro 17479
mp 17322 591 17480
intro 17481
dne 17482
mp 17320 17477 17483
intro 17484
mp 165 591 591
intro 17486
intro 17487
mp 17322 591 17488
intro 17489
dne 17490
mp 165 17485 17491
intro 17492
+ 15859 20
= 17494 611
imp 17495 95
imp 7418 17496
imp 17497 95
subst 17498 237 185 591 591
mp 17323 17493 17499
intro 17500
mp 17314 591 591
intro 17502
intro 17503
mp 17316 591 17504
intro 17505
dne 17506
mp 17314 17501 17507
intro 17508
mp 17311 591 591
intro 17510
intro 17511
mp 17316 591 17512
intro 17513
dne 17514
mp 17311 17509 17515
intro 17516
= 2139 8
imp 17518 95
all 17519
imp 17520 95
+ 16729 128
= 17522 611
imp 17523 95
imp 17521 17524
imp 17525 95
subst 17526 237 185 591 591
mp 17317 17517 17527
mp 17307 591 17528
intro 17529
gen 17530
mp 17284 17303 17531
intro 17532
dne 17533
intro 17534
intro 17535
gen 17536
gen 17537
gen 17538
gen 17539
gen 17540
gen 17541
mp 292 17281 17542
intro 17543
* 238 20
+ 17545 128
s 17546
+ 17547 0
= 17548 17546
imp 17549 95
all 17550
imp 17551 95
spec 173 244 591
* 238 8
+ 17554 113
+ 17555 0
= 17556 17546
imp 17557 95
all 17558
imp 17559 95
= 17548 17555
imp 17561 95
all 17562
imp 17563 95
* 8292 113
+ 17565 237
s 17566
+ 17567 0
* 8292 20
+ 17569 128
= 17568 17570
imp 17571 95
all 17572
imp 17573 95
+ 17570 0
= 17575 8
imp 17576 95
all 17577
imp 17578 95
= 17568 8
imp 17580 95
all 17581
imp 17582 95
imp 17579 17583
imp 17574 17584
* 17430 128
+ 17586 362
s 17587
+ 17588 0
= 17589 20
imp 17590 95
all 17591
imp 17592 95
= 17589 8
imp 17594 95
all 17595
imp 17596 95
imp 109 17597
imp 17593 17598
all 17599
s 244
spec 126 17601 591
spec 17600 247 17602
spec 17585 244 17603
+ 17545 238
+ 17605 0
= 17606 17555
imp 17607 95
all 17608
imp 17609 95
= 17548 17605
imp 17611 95
all 17612
imp 17613 95
+ 17565 8292
= 17568 17615
imp 17616 95
all 17617
imp 17618 95
+ 17615 0
= 17620 8
imp 17621 95
all 17622
imp 17623 95
imp 17624 17583
imp 17619 17625
spec 17600 16620 17602
spec 17626 247 17627
+ 17545 235
+ 17629 0
= 17630 17605
imp 17631 95
all 17632
imp 17633 95
= 17548 17629
imp 17635 95
all 17636
imp 17637 95
+ 17565 238
= 17568 17639
imp 17640 95
all 17641
imp 17642 95
+ 17639 0
= 17644 8
imp 17645 95
all 17646
imp 17647 95
imp 17648 17583
imp 17643 17649
+ 243 258
spec 17600 17651 17602
spec 17650 16620 17652
= 17601 17651
= 17547 0
imp 17655 17583
spec 111 17601 591
spec 17656 17651 17657
= 0 17629
addS 243 113
law 17660
refl 17651
law 17662
subst 17659 17651 17601 17661 17663
mp 17654 17658 17664
mp 17638 17653 17665
+ 17545 0
= 17667 17545
imp 17668 95
all 17669
imp 17670 95
+ 17565 0
= 17672 17565
imp 17673 95
all 17674
imp 17675 95
+ 17565 8
= 17644 17677
imp 17678 95
all 17679
imp 17680 95
imp 17521 17681
imp 17676 17682
+ 17586 0
= 17684 17586
imp 17685 95
all 17686
imp 17687 95
+ 17586 20
+ 17689 0
+ 17586 8
= 17690 17691
imp 17692 95
all 17693
imp 17694 95
imp 109 17695
imp 17688 17696
all 17697
s 624
* 17699 237
+ 17700 0
= 17701 113
imp 17702 95
all 17703
imp 17704 95
+ 17700 20
+ 17706 0
= 17707 136
imp 17708 95
all 17709
imp 17710 95
imp 109 17711
imp 17705 17712
all 17713
all 17714
spec 145 243 591
spec 17715 243 17716
spec 17698 258 17717
spec 17683 235 17718
spec 98 243 591
mp 17671 17719 17720
mp 242 17721 591
mp 17634 17666 17722
mp 17614 17628 17723
+ 17554 0
= 17725 17555
imp 17726 95
all 17727
imp 17728 95
= 17606 17554
imp 17730 95
all 17731
imp 17732 95
= 17620 17569
imp 17734 95
all 17735
imp 17736 95
+ 17569 0
= 17738 8
imp 17739 95
all 17740
imp 17741 95
imp 17742 17624
imp 17737 17743
+ 17586 17430
+ 17745 0
= 17746 20
imp 17747 95
all 17748
imp 17749 95
= 17746 8
imp 17751 95
all 17752
imp 17753 95
imp 109 17754
imp 17750 17755
all 17756
spec 126 16620 591
spec 17757 246 17758
spec 17744 247 17759
* 238 160
+ 17761 0
= 17762 17554
imp 17763 95
all 17764
imp 17765 95
= 17606 17761
imp 17767 95
all 17768
imp 17769 95
* 8292 258
= 17620 17771
imp 17772 95
all 17773
imp 17774 95
+ 17771 0
= 17776 8
imp 17777 95
all 17778
imp 17779 95
imp 17780 17624
imp 17775 17781
spec 17757 16616 17758
spec 17782 246 17783
= 16620 16616
= 17605 0
imp 17786 17624
spec 111 16620 591
spec 17787 16616 17788
= 0 17761
mulS 235 8
law 17791
refl 16616
law 17793
subst 17790 16616 16620 17792 17794
mp 17785 17789 17795
mp 17770 17784 17796
= 2139 238
imp 17798 95
all 17799
imp 17800 95
= 8293 8292
imp 17802 95
all 17803
imp 17804 95
* 8292 8
= 17776 17806
imp 17807 95
all 17808
imp 17809 95
imp 7418 17810
imp 17805 17811
= 17431 17430
imp 17813 95
all 17814
imp 17815 95
* 17430 20
+ 17817 0
* 17430 8
= 17818 17819
imp 17820 95
all 17821
imp 17822 95
imp 109 17823
imp 17816 17824
all 17825
+ 17699 0
= 17827 113
imp 17828 95
all 17829
imp 17830 95
* 17699 20
+ 17832 0
= 17833 149
imp 17834 95
all 17835
imp 17836 95
imp 109 17837
imp 17831 17838
all 17839
all 17840
spec 158 235 591
spec 17841 235 17842
spec 17826 9 17843
spec 17812 0 17844
spec 98 235 591
mp 17801 17845 17846
mp 178 17847 591
mp 17766 17797 17848
mp 17733 17760 17849
= 247 247
spec 17727 20 591
refl 247
law 17853
mp 17851 17852 17854
intro 17855
mp 17729 17850 17856
mp 17610 17724 17857
mp 17564 17604 17858
= 247 244
= 17555 0
imp 17861 17579
spec 111 247 591
spec 17862 244 17863
= 0 17546
refl 244
law 17866
subst 17865 244 237 591 17867
subst 17861 237 244 17868 591
mp 17860 17864 17869
mp 17560 17859 17870
mp 17552 17553 17871
intro 17872
mp 178 17873 17131
intro 17874
dne 17875
intro 17876
intro 17877
intro 17878
gen 17879
gen 17880
gen 17881
gen 17882
gen 17883
gen 17884
mp 257 17544 17885
intro 17886
imp 15687 95
spec 202 0 591
spec 201 8 17889
imp 3330 510
spec 198 8 591
spec 17891 0 17892
mp 192 17893 591
mp 196 17890 17894
subst 15687 0 8 591 15696
mp 105 10056 17896
mp 109 591 17897
intro 17898
mp 17888 17895 17899
intro 17900
gen 17901
gen 17902
mp 234 17887 17903
intro 17904
spec 190 0 591
mp 184 17906 16280
intro 17907
gen 17908
mp 227 17905 17909
intro 17910
mp 211 15674 591
intro 17912
intro 17913
gen 17914
gen 17915
gen 17916
mp 220 17911 17917
intro 17918
= 161 20
imp 17920 95
all 17921
imp 17922 95
spec 173 8 591
= 259 20
imp 17925 95
all 17926
imp 17927 95
imp 109 7418
imp 17928 17929
= 236 20
imp 17931 95
all 17932
imp 17933 95
imp 109 2231
imp 17934 17935
all 17936
spec 126 9 591
spec 17937 0 17938
spec 17930 8 17939
imp 282 7418
imp 122 17941
spec 202 8 591
spec 17942 0 17943
mp 109 17944 591
mp 179 17945 591
mp 178 17940 17946
mp 196 17947 591
mp 17923 17924 17948
intro 17949
dne 17950
intro 17951
intro 17952
gen 17953
gen 17954
mp 207 17919 17955
intro 17956
mp 184 17906 591
spec 7973 0 591
+ 235 8
= 17960 0
= 0 134
refl 136
law 17963
subst 17962 136 20 591 17964
subst 317 20 136 17965 16323
= 17960 129
+ 57 17114
+ 113 185
+ 128 9
= 0 17970
= 17970 0
+ 113 221
+ 128 1043
= 17974 0
+ 57 114
+ 57 3224
= 17977 221
= 129 16847
spec 18 113 591
spec 17979 0 17980
refl 17976
law 17982
subst 17978 114 17114 17981 17983
+ 128 221
+ 57 129
= 17985 17986
+ 237 11
+ 8 549
= 17988 17989
all 17990
spec 37 113 591
spec 17991 57 17992
spec 17987 0 17993
subst 17975 17976 17968 17984 17994
= 17970 129
refl 17969
law 17997
subst 17996 185 221 17105 17998
subst 17972 17973 17968 17995 17999
subst 17971 17969 17968 18000 17998
+ 997 0
+ 2864 8
= 18003 0
+ 2864 0
= 18005 17986
+ 1043 0
= 18007 2473
all 18008
spec 26 57 591
spec 18009 113 18010
spec 18006 0 18011
subst 18004 17976 17968 17984 18012
= 17960 16
spec 17979 57 17980
= 0 528
= 8057 185
refl 8039
law 18018
subst 18017 1590 113 1592 18019
addS 113 1
law 18021
subst 7001 8039 258 18020 18022
refl 534
law 18024
subst 18016 534 258 18023 18025
subst 2455 534 997 18015 18026
refl 259
law 18028
subst 18014 258 997 18027 18029
subst 17961 18002 17968 18013 18030
subst 17961 17968 17969 18001 18031
subst 17967 185 8 16351 18032
subst 17961 136 20 17966 18033
mp 17925 17959 18034
intro 18035
mp 7975 591 18036
intro 18037
gen 18038
mp 188 17958 18039
intro 18040
dne 18041
mp 17928 591 18042
intro 18043
= 113 114
= 0 1590
refl 1645
law 18047
subst 18046 1645 20 1647 18048
subst 18045 1 0 16278 18049
subst 1233 28 8 591 18050
mp 40 591 18051
intro 18052
dne 18053
mp 17928 591 18054
intro 18055
mp 184 18044 18056
intro 18057
dne 18058
mp 17928 591 18059
intro 18060
gen 18061
mp 108 591 18062
intro 18063
dne 18064
intro 18065
intro 18066
gen 18067
gen 18068
mp 203 17957 18069
intro 18070
= 11 160
imp 18072 95
all 18073
imp 18074 95
imp 341 18075
all 18076
imp 198 18077
all 18078
imp 103 95
= 11 1
imp 18081 95
all 18082
imp 18083 95
imp 18080 18084
all 18085
ind 198
mp 103 591 16210
intro 18088
dne 18089
intro 18090
gen 18091
mp 18086 18087 18092
= 28 258
imp 18094 95
all 18095
imp 18096 95
= 11 235
imp 18098 95
all 18099
imp 18100 95
spec 167 0 591
spec 166 20 18102
spec 15675 0 591
imp 652 17311
spec 167 20 591
spec 18105 0 18106
mp 122 18107 591
subst 2231 185 8 16351 18108
mp 17928 591 18109
intro 18110
mp 3330 18104 18111
mp 510 18103 18112
subst 18101 185 8 16351 18113
mp 18097 591 18114
intro 18115
gen 18116
mp 188 17958 18117
intro 18118
dne 18119
mp 18075 591 18120
intro 18121
= 11 258
imp 18123 95
all 18124
imp 18125 95
spec 103 9 591
subst 18126 1 0 16278 18127
mp 18075 591 18128
intro 18129
mp 184 18122 18130
intro 18131
dne 18132
intro 18133
gen 18134
intro 18135
gen 18136
mp 18079 18093 18137
mp 199 18071 18138
intro 18139
= 185 1
imp 18141 95
= 9 185
imp 18143 95
all 18144
imp 18145 95
imp 18142 18146
imp 190 18147
all 18148
imp 4443 95
= 1 185
imp 18151 95
all 18152
imp 18153 95
imp 18150 18154
ind 190
mp 4443 591 4449
intro 18157
dne 18158
intro 18159
mp 18155 18156 18160
= 185 185
spec 18144 0 591
refl 185
law 18164
mp 18162 18163 18165
intro 18166
intro 18167
intro 18168
gen 18169
mp 18149 18161 18170
mp 191 18140 18171
intro 18172
mp 178 17940 591
spec 111 0 591
spec 110 8 18175
subst 494 8 0 591 2164
mp 15687 18176 18177
mp 196 18174 18178
mp 17923 17924 18179
intro 18180
intro 18181
gen 18182
gen 18183
mp 182 18173 18184
intro 18185
nz 0
law 18187
+ 8 185
= 18189 1301
+ 0 9
= 18191 2
= 9 1
imp 18192 18193
+ 0 160
= 18195 16
imp 18196 7540
all 18197
spec 49 185 591
spec 18198 1 18199
spec 18194 8 18200
+ 20 9
= 18202 0
+ 160 8
= 18204 0
= 0 1645
refl 1301
law 18207
subst 18206 1301 8 1303 18208
subst 18205 8 1301 18209 591
+ 57 16
= 0 18204
+ 1044 8
= 18213 0
= 2474 221
spec 15868 0 15869
refl 2473
law 18217
subst 18215 11 16 18216 18218
+ 1044 0
+ 57 28
= 18220 18221
spec 18009 8 18010
spec 18222 0 18223
subst 18214 2473 18211 18219 18224
= 18204 16
spec 15868 57 15869
= 0 3343
= 8022 185
refl 8071
law 18230
subst 18229 1301 8 1303 18231
addS 8 1
law 18233
subst 3649 8071 9 18232 18234
refl 3298
law 18236
subst 18228 3298 9 18235 18237
subst 1042 3298 1043 18227 18238
refl 10
law 18240
subst 18226 9 1043 18239 18241
subst 18205 18007 18211 18225 18242
subst 18212 10 18211 18243 18241
+ 8 221
+ 20 1043
= 18246 0
+ 20 221
= 18248 18221
+ 113 11
+ 8 114
= 18250 18251
all 18252
spec 37 8 591
spec 18253 57 18254
spec 18249 0 18255
subst 18247 2473 18211 18219 18256
= 18202 28
refl 18189
law 18259
subst 18258 185 221 17105 18260
subst 18203 18245 18211 18257 18261
subst 18203 18211 10 18244 18262
subst 18203 10 1301 18210 18263
mp 18190 18201 18264
mp 18141 18188 18265
mp 95 591 18266
intro 18267
gen 18268
mp 171 591 18269
intro 18270
dne 18271
intro 18272
gen 18273
mp 174 18186 18274
intro 18275
spec 17341 0 591
+ 258 8
= 18278 185
= 0 136
refl 28
law 18281
subst 18280 28 8 591 18282
subst 494 8 28 18283 2164
= 18278 0
+ 57 45
s 28
= 0 713
= 713 0
+ 45 57
+ 8 113
+ 18291 57
= 18292 0
+ 0 1044
= 18245 2473
spec 37 0 591
spec 36 57 18296
spec 18295 20 18297
+ 0 3343
+ 8 534
= 18300 11
= 114 17114
spec 18 20 591
spec 18302 57 18303
refl 18299
law 18305
subst 18301 3343 1044 18304 18306
+ 18291 0
= 18308 18251
spec 26 0 591
spec 25 20 18310
spec 18309 57 18311
subst 18293 18299 18294 18307 18312
subst 18293 18294 18286 18298 18313
s 45
= 0 18292
+ 45 1
s 18317
+ 18291 1
s 18319
= 18320 185
add0 45
law 18322
refl 18318
law 18324
subst 18321 18317 45 18323 18325
addS 45 1
law 18327
subst 18293 18318 18315 18326 18328
refl 18290
law 18330
subst 18316 18290 18315 18329 18331
= 713 185
spec 18302 0 18303
refl 18287
law 18335
subst 18333 28 45 18334 18336
subst 18289 18315 18290 18332 18337
subst 18289 18290 18286 18314 18338
subst 18288 18287 18286 18339 18336
+ 997 8
= 18341 0
= 1885 221
refl 18221
law 18344
subst 18343 28 45 18334 18345
= 18002 17976
spec 18009 20 18010
spec 18347 0 18348
subst 18342 18221 18286 18346 18349
= 18278 16
= 0 534
= 8039 185
refl 8022
law 18354
subst 18353 1645 20 1647 18355
addS 20 1
law 18357
subst 5872 8022 160 18356 18358
refl 3343
law 18360
subst 18352 3343 160 18359 18361
subst 2449 3343 1044 18304 18362
refl 161
law 18364
subst 18351 160 1044 18363 18365
subst 18285 18220 18286 18350 18366
subst 18285 18286 18287 18340 18367
subst 18279 28 8 18284 18368
mp 162 18277 18369
intro 18370
mp 17343 591 18371
intro 18372
gen 18373
mp 108 591 18374
intro 18375
dne 18376
intro 18377
gen 18378
gen 18379
mp 168 18276 18380
intro 18381
+ 393 0
= 18383 147
imp 18384 95
all 18385
imp 18386 95
+ 16690 0
= 18388 393
imp 18389 95
all 18390
imp 18391 95
* 8 113
+ 18393 395
+ 393 18394
= 18395 147
spec 18390 18394 591
* 20 128
+ 18398 70
+ 16690 18399
= 18400 15859
= 0 1565
refl 2123
law 18403
subst 18402 2123 128 591 18404
subst 15802 128 2123 18405 17465
* 1565 8
+ 18398 18407
+ 16690 18408
* 1565 0
= 18409 18410
subst 13818 114 20 591 13820
subst 317 20 114 18412 16323
= 18409 0
+ 18393 16707
+ 16729 18415
+ 70 18416
* 2123 114
* 1565 3224
= 0 18419
= 18419 0
+ 8 237
* 18422 17114
+ 20 362
+ 8 128
* 18424 18425
= 18426 0
+ 70 18393
+ 16729 16707
+ 18428 18429
+ 16869 18398
* 128 362
+ 16731 18432
+ 18431 18433
= 18434 0
+ 18393 18429
+ 70 18436
+ 18398 18433
+ 16869 18438
+ 16869 0
= 18439 18440
+ 18398 16945
+ 18398 0
+ 16731 18443
= 18442 18444
+ 16707 11
+ 16707 0
+ 8 18447
= 18446 18448
all 18449
spec 37 18393 591
spec 18450 16729 18451
spec 18445 16707 18452
refl 18437
law 18454
subst 18441 18436 18416 18453 18455
+ 18431 0
+ 16869 18443
= 18457 18458
+ 16870 8
+ 18460 0
+ 16870 11
= 18461 18462
all 18463
spec 26 70 591
spec 18464 18393 18465
spec 18459 18429 18466
subst 18435 18437 18417 18456 18467
* 8 17114
* 237 17114
+ 18469 18470
* 20 18425
* 362 18425
+ 18472 18473
= 18474 0
+ 18428 18470
+ 18431 18473
= 18477 18457
= 18473 0
+ 369 393
+ 16042 16690
= 18481 0
+ 16729 393
+ 16731 16690
= 18484 16945
refl 18483
law 18486
subst 18485 393 16707 16719 18487
= 18481 16723
refl 18480
law 18490
subst 18489 369 16729 16768 18491
subst 18482 18483 18429 18488 18492
* 362 11
+ 16042 367
= 18494 18495
spec 16841 0 16842
spec 18496 113 18497
subst 18479 18480 18429 18493 18498
refl 18476
law 18500
subst 18478 18470 18429 18499 18501
+ 0 18473
= 18474 18503
= 18472 0
+ 65 18393
+ 75 18398
+ 0 18398
= 18507 18508
= 76 15854
spec 72 8 591
spec 18510 0 18511
refl 18506
law 18513
subst 18509 65 70 18512 18514
* 113 11
+ 149 304
= 18516 18517
all 18518
spec 80 8 591
spec 18519 0 18520
spec 78 113 18521
subst 18505 18506 18428 18515 18522
refl 18471
law 18524
subst 18504 18469 18428 18523 18525
subst 18475 18476 18430 18502 18526
* 18424 0
+ 76 367
= 18528 18529
* 136 0
+ 304 65
= 18531 18532
all 18533
spec 86 8 591
spec 18534 237 18535
spec 18530 17114 18536
subst 18427 18471 18430 18527 18537
subst 18427 18430 18417 18468 18538
* 18422 114
* 18424 3224
= 18541 18528
refl 18540
law 18543
subst 18542 114 17114 17981 18544
* 0 3224
= 18419 18546
+ 0 362
= 538 18548
spec 18 237 591
spec 18549 8 18550
refl 18418
law 18552
subst 18547 2123 18422 18551 18553
subst 18421 18540 18423 18545 18554
subst 18421 18423 18417 18539 18555
subst 18420 18418 18417 18556 18553
+ 16729 18393
+ 70 18558
+ 16707 18559
+ 16731 18398
+ 16869 18561
+ 18432 18562
= 18563 0
+ 16707 18558
+ 70 18565
+ 18432 18561
+ 16869 18567
= 18568 18440
= 18567 0
+ 16707 18393
+ 16729 18571
+ 18432 18398
+ 16731 18573
= 18574 16945
+ 18432 0
+ 0 18432
= 18576 18577
spec 18 16707 591
spec 18578 18393 18579
refl 18572
law 18581
subst 18575 18571 18415 18580 18582
+ 18432 16945
+ 16731 18576
= 18584 18585
* 237 611
+ 18587 11
+ 18587 0
+ 8 18589
= 18588 18590
all 18591
spec 37 16707 591
spec 18592 16729 18593
spec 18586 18393 18594
subst 18570 18572 18416 18583 18595
refl 18566
law 18597
subst 18569 18565 18416 18596 18598
+ 18432 18440
+ 16869 18576
= 18600 18601
spec 18592 70 18593
spec 18602 18558 18603
subst 18564 18566 18417 18599 18604
* 2123 0
+ 18393 18606
+ 16707 18607
+ 18432 18408
= 18609 18576
= 18408 0
+ 70 16729
+ 18393 18612
+ 16869 16731
+ 18398 18614
= 18615 0
+ 18393 16729
+ 70 18617
+ 18398 16731
+ 16869 18619
= 18620 18440
= 18443 18508
spec 18 18393 591
spec 18622 16729 18623
refl 18618
law 18625
subst 18621 18617 18558 18624 18626
+ 18398 18440
= 18628 18458
spec 18450 70 18451
spec 18629 16729 18630
subst 18616 18618 18559 18627 18631
= 18408 18443
= 18407 0
* 18422 0
* 18424 8
= 18636 0
+ 65 369
+ 75 16042
= 18639 0
+ 70 369
+ 16869 16042
= 18642 18440
refl 18641
law 18644
subst 18643 369 16729 16768 18645
+ 0 16042
= 18639 18647
refl 18638
law 18649
subst 18648 65 70 18512 18650
subst 18640 18641 18612 18646 18651
spec 18530 0 18536
subst 18637 18638 18612 18652 18653
= 18407 70
refl 18606
law 18656
subst 18655 2123 18422 18551 18657
subst 18634 18635 18612 18654 18658
refl 18607
law 18660
subst 18633 18606 18612 18659 18661
subst 18611 18613 18559 18632 18662
refl 18608
law 18664
subst 18610 18607 18559 18663 18665
+ 0 18408
= 18409 18667
+ 393 18607
refl 18669
law 18670
subst 18668 393 16707 16719 18671
subst 18414 18608 18560 18666 18672
subst 18414 18560 18417 18605 18673
subst 18414 18417 18418 18557 18674
subst 18411 114 20 18413 18675
subst 18401 2123 128 18406 18676
mp 18396 18397 18677
intro 18678
mp 18392 591 18679
intro 18680
gen 18681
mp 117 591 18682
intro 18683
dne 18684
mp 18387 591 18685
intro 18686
gen 18687
mp 132 591 18688
intro 18689
dne 18690
intro 18691
intro 18692
gen 18693
gen 18694
gen 18695
gen 18696
mp 159 18382 18697
intro 18698
+ 679 0
= 18700 134
imp 18701 95
all 18702
imp 18703 95
+ 698 0
= 18705 679
imp 18706 95
all 18707
imp 18708 95
+ 679 11
= 18710 134
spec 18707 11 591
+ 698 21
= 18713 17114
= 18713 10010
= 18713 0
+ 113 237
+ 8 18717
+ 0 18718
+ 2123 114
+ 1565 3224
= 0 18721
= 18721 0
+ 18422 17114
+ 18424 18425
= 18725 0
+ 0 18717
+ 8 18727
spec 18253 0 18254
spec 35 18717 18729
+ 237 17114
+ 8 18731
+ 362 18425
+ 20 18733
= 18734 28
= 18733 0
+ 0 679
+ 8 698
= 18738 11
spec 18549 113 18550
refl 18737
law 18741
subst 18739 679 18717 18740 18742
+ 611 11
+ 8 3279
= 18744 18745
all 18746
spec 37 237 591
spec 18747 0 18748
spec 17021 113 18749
subst 18736 18737 18727 18743 18750
refl 18732
law 18752
subst 18735 18731 18727 18751 18753
+ 18424 0
+ 20 538
= 18755 18756
+ 136 0
= 18758 18250
all 18759
spec 26 8 591
spec 18760 237 18761
spec 18757 17114 18762
subst 18726 18732 18728 18754 18763
subst 18726 18728 18719 18730 18764
+ 18422 114
+ 18424 3224
= 18767 18755
refl 18766
law 18769
subst 18768 114 17114 17981 18770
+ 0 3224
= 18721 18772
refl 18720
law 18774
subst 18773 2123 18422 18551 18775
subst 18723 18766 18724 18771 18776
subst 18723 18724 18719 18765 18777
subst 18722 18720 18719 18778 18775
+ 18717 16
+ 128 362
+ 18781 15667
= 18782 0
+ 0 18422
+ 113 18784
+ 8 18424
+ 128 18786
= 18787 0
+ 113 18422
+ 0 18789
+ 128 18424
+ 8 18791
= 18792 11
+ 128 28
+ 20 129
= 18794 18795
spec 17991 8 17992
spec 18796 237 18797
refl 18790
law 18799
subst 18793 18789 18718 18798 18800
+ 128 11
+ 8 129
= 18802 18803
spec 17991 0 17992
spec 18804 18422 18805
subst 18788 18790 18719 18801 18806
+ 237 16
+ 113 18808
+ 362 15667
+ 128 18810
= 18811 129
= 18810 0
+ 0 2123
+ 8 1565
= 18815 11
refl 18814
law 18817
subst 18816 2123 18422 18551 18818
spec 17021 8 18749
subst 18813 18814 18784 18819 18820
refl 18809
law 18822
subst 18812 18808 18784 18821 18823
+ 18781 0
+ 128 538
= 18825 18826
= 10005 17988
all 18828
spec 26 113 591
spec 18829 237 18830
spec 18827 16 18831
subst 18783 18809 18785 18824 18832
subst 18783 18785 18719 18807 18833
+ 18717 11
+ 18781 21
= 18836 18825
refl 18835
law 18838
subst 18837 11 16 18216 18839
+ 0 21
= 18713 18841
refl 18710
law 18843
subst 18842 679 18717 18740 18844
subst 18716 18835 18780 18840 18845
subst 18716 18780 18719 18834 18846
subst 18716 18719 18720 18779 18847
subst 18715 114 20 18413 18848
subst 18714 2123 128 18406 18849
mp 18711 18712 18850
intro 18851
mp 18709 591 18852
intro 18853
gen 18854
mp 117 591 18855
intro 18856
dne 18857
mp 18704 591 18858
intro 18859
gen 18860
mp 132 591 18861
intro 18862
dne 18863
intro 18864
intro 18865
gen 18866
gen 18867
gen 18868
gen 18869
mp 146 18699 18870
intro 18871
= 18802 20
spec 17329 11 591
+ 237 21
= 18875 0
= 18875 16
= 0 3195
refl 3224
law 18879
subst 18878 3224 113 591 18880
refl 113
law 18882
subst 15767 113 3224 18881 18883
+ 0 18425
= 0 13772
= 13772 0
+ 18425 0
+ 20 237
+ 18889 8
= 18890 0
+ 8 16847
spec 35 128 18729
+ 20 2123
= 18894 28
spec 13002 0 13003
refl 18803
law 18897
subst 18895 129 16847 18896 18898
+ 18889 0
+ 20 549
= 18900 18901
spec 18760 128 18761
spec 18902 0 18903
subst 18891 18803 18892 18899 18904
subst 18891 18892 18885 18893 18905
= 13772 16
spec 13002 8 13003
refl 11829
law 18909
subst 18907 3224 18425 18908 18910
subst 18887 18888 18885 18906 18911
subst 18886 11829 18885 18912 18910
+ 128 16
+ 237 15667
= 18915 0
+ 8 3195
= 18917 11
refl 18772
law 18919
subst 18918 3224 18425 18908 18920
spec 17022 0 17023
spec 17990 8 18922
subst 18916 18772 18885 18921 18923
= 18875 549
refl 18802
law 18926
subst 18925 11 16 18216 18927
subst 18876 18914 18885 18924 18928
subst 18876 18885 11829 18913 18929
subst 18877 3224 113 18884 18930
subst 18876 114 20 18413 18931
mp 18873 18874 18932
intro 18933
mp 17331 591 18934
intro 18935
gen 18936
mp 117 591 18937
intro 18938
dne 18939
mp 8330 591 18940
intro 18941
gen 18942
mp 117 591 18943
intro 18944
dne 18945
intro 18946
intro 18947
gen 18948
gen 18949
gen 18950
mp 127 18872 18951
intro 18952
= 1301 0
spec 107 1 591
subst 8188 8 0 591 1303
mp 18954 18955 18956
intro 18957
intro 18958
gen 18959
gen 18960
mp 112 18953 18961
intro 18962
spec 101 0 591
mp 6 18964 15961
intro 18965
gen 18966
mp 104 18963 18967
intro 18968
spec 96 1 591
mp 3 18970 2754
intro 18971
gen 18972
mp 99 18969 18973
intro 18974
* 75 185
* 8 185
* 20 18977
= 18976 18978
imp 90 18979
all 18980
* 65 1
* 8 51
= 18982 18983
ind 90
* 75 1
= 18986 0
* 20 1
= 18988 76
= 0 16258
mul0 0
law 18991
refl 51
law 18993
subst 18990 51 1 18992 18994
refl 16258
law 18996
subst 18989 1 51 18995 18997
= 0 18988
mul0 8
law 19000
subst 18999 16258 1 19001 18997
subst 3976 16258 18983 18998 19002
mul0 65
law 19004
subst 18987 1 18983 19003 19005
mp 18984 18985 19006
* 383 9
= 19008 0
+ 88 75
* 383 8
+ 19011 383
= 19012 0
+ 89 75
* 113 75
+ 19015 383
= 19016 0
+ 65 8
* 20 19018
+ 75 20
* 113 19020
= 19021 304
* 20 9
= 0 19023
mulS 8 0
law 19025
refl 18977
law 19027
subst 19024 18977 19018 19026 19028
refl 19019
law 19030
subst 19022 19018 18977 19029 19031
= 0 19021
* 113 430
+ 19015 304
= 19034 19035
* 128 11
+ 274 395
= 19037 19038
all 19039
spec 80 20 591
spec 19040 65 19041
spec 19036 8 19042
subst 19033 19019 19014 19043 19031
subst 19017 19019 18978 19032 19044
+ 0 383
= 19012 19046
refl 19010
law 19048
subst 19047 88 89 591 19049
subst 19013 19014 18978 19045 19050
mulS 75 0
law 19052
subst 19009 19010 18978 19051 19053
intro 19054
gen 19055
mp 18981 19007 19056
gen 19057
gen 19058
mp 93 18975 19059
intro 19060
* 345 8
= 19062 0
* 0 21
* 8 345
= 19065 0
+ 15854 70
+ 18393 16869
= 19068 0
+ 76 70
+ 149 16869
= 19071 15712
spec 72 0 591
spec 71 8 19073
refl 19070
law 19075
subst 19072 70 65 19074 19076
+ 0 16869
= 19068 19078
spec 71 20 19073
refl 19067
law 19081
subst 19079 15854 76 19080 19082
subst 19069 19070 83 19077 19083
* 8 114
+ 18393 65
= 19085 19086
spec 80 0 591
spec 79 20 19088
spec 19087 8 19089
subst 19066 19067 83 19084 19090
* 345 0
* 0 345
= 19092 19093
spec 72 21 591
spec 19094 0 19095
subst 19063 19064 83 19091 19096
gen 19097
gen 19098
gen 19099
mp 87 19061 19100
intro 19101
* 20 18189
* 20 185
+ 75 19104
= 19103 19105
imp 78 19106
all 19107
* 8 2
+ 65 16258
= 19109 19110
ind 78
* 20 1301
= 19113 0
= 75 0
+ 65 1
+ 75 1
= 19117 430
refl 19116
law 19119
subst 19118 1 16258 19002 19120
= 0 19117
add0 65
law 19123
subst 19122 19116 65 19124 19120
subst 19115 19116 19110 19121 19125
= 19113 76
refl 19109
law 19128
subst 19127 2 0 2754 19129
subst 19114 65 19110 19126 19130
mp 19111 19112 19131
* 113 18202
= 19133 0
* 20 12
* 113 2200
= 19136 0
+ 74 20
* 113 21
+ 19139 113
= 19140 0
+ 77 20
+ 383 149
+ 19143 113
= 19144 0
+ 76 20
+ 75 19146
+ 149 113
+ 383 19148
= 19149 450
* 113 9
= 0 19151
mulS 20 0
law 19153
refl 19104
law 19155
subst 19152 19104 19146 19154 19156
refl 19147
law 19158
subst 19150 19146 19104 19157 19159
+ 19143 0
+ 383 15712
= 19161 19162
+ 16016 0
+ 264 11
= 19164 19165
all 19166
spec 26 75 591
spec 19167 76 19168
spec 19163 20 19169
subst 19145 19147 19105 19160 19170
= 19140 17114
refl 19138
law 19173
subst 19172 74 77 591 19174
subst 19141 19142 19105 19171 19175
mulS 20 11
law 19177
subst 19137 19138 19105 19176 19178
= 19133 304
addS 8 0
law 19181
refl 19103
law 19183
subst 19180 18189 12 19182 19184
subst 19134 19135 19105 19179 19185
intro 19186
gen 19187
mp 19108 19132 19188
gen 19189
gen 19190
mp 81 19102 19191
intro 19192
* 185 8
= 18977 19194
imp 71 19195
all 19196
= 51 54
ind 71
= 16258 0
= 0 736
refl 54
law 19202
subst 19201 54 1 1347 19203
subst 19200 1 54 19204 18992
mp 19198 19199 19205
= 19023 0
= 19020 0
+ 70 8
* 9 20
= 0 19210
spec 68 0 591
spec 67 8 19212
refl 19194
law 19214
subst 19211 19194 19209 19213 19215
= 19020 45
refl 19018
law 19218
subst 19217 65 70 591 19219
subst 19208 19209 19194 19216 19220
subst 19207 19018 19194 19221 19026
intro 19222
gen 19223
mp 19197 19206 19224
gen 19225
mp 73 19193 19226
intro 19227
* 9 185
+ 18977 185
= 19229 19230
imp 67 19231
all 19232
+ 51 1
= 16491 19234
ind 67
= 16495 0
+ 16258 1
= 0 19238
add0 51
law 19240
refl 19234
law 19242
subst 19239 19234 51 19241 19243
subst 3976 51 19234 19244 18995
subst 19237 1 19234 19245 16499
mp 19235 19236 19246
* 160 9
= 19248 0
+ 17356 160
= 19250 0
+ 66 9
+ 75 8
+ 19253 160
= 19254 0
+ 66 8
s 19256
+ 19253 20
s 19258
= 19259 0
+ 19018 0
s 19261
+ 19020 8
s 19263
= 19264 0
+ 19018 185
+ 19020 9
= 19267 18191
refl 19266
law 19269
subst 19268 19018 18977 19029 19270
= 0 19267
addS 19018 0
law 19273
subst 19272 19266 19262 19274 19270
subst 19265 19266 19230 19271 19275
= 19259 185
+ 19253 0
+ 430 8
= 19278 19279
+ 15952 0
+ 450 8
= 19281 19282
all 19283
spec 32 65 591
spec 19284 0 19285
spec 19280 8 19286
refl 19257
law 19288
subst 19277 19256 19261 19287 19289
subst 19260 19262 19230 19276 19290
addS 66 8
law 19292
subst 19255 19257 19230 19291 19293
= 19250 18195
subst 19295 64 66 591 16635
subst 19251 19252 19230 19294 19296
mulS 9 0
law 19298
subst 19249 16633 19230 19297 19299
intro 19300
gen 19301
mp 19233 19247 19302
gen 19303
mp 69 19228 19304
intro 19305
* 57 185
= 19307 185
imp 62 19308
all 19309
ind 62
mul0 57
law 19312
mp 15057 19311 19313
* 57 9
= 19315 0
= 7492 0
s 981
s 7637
= 19319 0
s 61
s 722
= 19322 185
refl 19321
law 19324
subst 19323 61 0 591 19325
= 19319 185
add0 61
law 19328
refl 19318
law 19330
subst 19327 981 61 19329 19331
subst 19320 19321 185 19326 19332
addS 61 1
law 19334
subst 19317 19318 185 19333 19335
mulS 57 0
law 19337
subst 19316 983 185 19336 19338
intro 19339
gen 19340
mp 19310 19314 19341
mp 63 19306 19342
intro 19343
* 8 57
= 19345 0
+ 51 0
+ 16258 8
= 19348 0
= 19348 16
refl 19347
law 19351
subst 19350 51 1 18992 19352
subst 19349 5 0 15961 19353
mulS 0 1
law 19355
subst 19346 19347 0 19354 19356
gen 19357
mp 60 19344 19358
intro 19359
* 1 185
= 19361 1
imp 55 19362
all 19363
* 1 1
= 19365 1
ind 55
mul0 1
law 19368
mp 19366 19367 19369
* 1 9
= 19371 0
= 7558 0
add0 54
law 19374
subst 19373 54 1 591 19375
mulS 1 0
law 19377
subst 19372 1193 1 19376 19378
intro 19379
gen 19380
mp 19364 19370 19381
mp 56 19360 19382
intro 19383
gen 18992
mp 53 19384 19385
intro 19386
= 114 28
imp 19388 17142
= 129 11
imp 19390 2706
all 19391
spec 43 20 591
spec 19392 8 19393
spec 19389 0 19394
= 136 0
= 18291 0
subst 19397 16 11 15681 591
subst 19396 45 11 19398 18334
mp 39 19395 19399
intro 19400
gen 19401
gen 19402
gen 19403
mp 50 19387 19404
intro 19405
+ 20 185
= 19407 18189
imp 19408 40
imp 41 19409
all 19410
= 1301 2
imp 19412 105
ind 41
subst 8188 2 0 2754 591
subst 281 1301 0 19415 18209
intro 19416
mp 19413 19414 19417
= 18287 12
inj 28 11
law 19420
+ 113 9
= 19422 0
subst 19423 18189 12 19182 591
= 0 19422
addS 20 0
law 19426
refl 19407
law 19428
subst 19425 19407 18287 19427 19429
subst 18289 19407 12 19424 19430
mp 19419 19421 19431
mp 39 591 19432
intro 19433
intro 19434
gen 19435
mp 19411 19418 19436
gen 19437
gen 19438
mp 44 19406 19439
intro 19440
+ 15667 0
+ 17109 0
+ 20 114
= 19443 19444
spec 18760 20 18761
spec 19445 0 19446
= 13191 16
spec 18302 8 18303
refl 22
law 19450
subst 19448 21 15667 19449 19451
subst 13296 19442 34 19447 19452
= 0 13191
+ 113 28
= 13174 19455
= 11829 18802
all 19457
spec 26 20 591
spec 19458 8 19459
spec 19456 0 19460
subst 19454 22 23 19461 19451
subst 3102 22 34 19453 19462
gen 19463
gen 19464
gen 19465
mp 38 19441 19466
intro 19467
+ 20 16
+ 136 20
= 0 19470
spec 19458 0 19459
spec 18759 8 19472
refl 29
law 19474
subst 19471 29 19469 19473 19475
= 2240 114
refl 23
law 19478
subst 19477 11 16 18216 19479
subst 3102 19469 29 19476 19480
subst 13296 23 29 19481 19461
gen 19482
gen 19483
gen 19484
mp 33 19468 19485
intro 19486
+ 21 185
+ 20 18189
= 19488 19489
imp 24 19490
all 19491
+ 11 1
+ 8 2
= 19493 19494
ind 24
+ 21 1
= 19497 0
= 21 28
= 0 1301
refl 2
law 19501
subst 19500 2 0 2754 19502
refl 11
law 19504
subst 19499 0 2 19503 19505
add0 11
law 19507
subst 19498 11 19494 19506 19508
mp 19495 19496 19509
+ 345 9
= 19511 0
+ 20 12
+ 113 2200
= 19514 114
= 0 18202
subst 19516 18189 12 19182 18260
refl 19513
law 19518
subst 19515 12 18189 19517 19519
= 0 19514
addS 20 11
law 19522
subst 19521 19513 2293 19523 19519
subst 3047 19513 19489 19520 19524
= 13192 185
refl 13234
law 19527
subst 19526 22 23 591 19528
subst 13265 2293 19489 19525 19529
addS 21 0
law 19531
subst 19512 13234 19489 19530 19532
intro 19533
gen 19534
mp 19492 19510 19535
gen 19536
gen 19537
mp 27 19487 19538
intro 19539
= 18189 8070
imp 17 19541
all 19542
= 2 5
ind 17
= 0 1295
refl 5
law 19547
subst 19546 5 0 15961 19548
subst 18954 0 5 19549 2754
mp 19544 19545 19550
s 16
spec 14 0 591
spec 13 8 19553
subst 8080 8070 19552 19554 8118
= 2200 185
refl 12
law 19557
subst 19556 11 16 591 19558
subst 2472 19552 8070 19555 19559
subst 18203 12 8070 19560 19182
intro 19561
gen 19562
mp 19543 19551 19563
gen 19564
mp 19 19540 19565
intro 19566
s 18189
= 10186 19568
imp 13 19569
all 19570
+ 185 1
= 19572 17094
ind 13
+ 9 1
= 19575 0
subst 18143 0 2 19503 18165
add0 185
law 19578
subst 19576 185 17094 19577 19579
mp 19573 19574 19580
s 10
s 18204
= 19583 0
s 12
s 2200
= 19586 185
refl 19585
law 19588
subst 19587 12 18189 19517 19589
= 19583 185
refl 19582
law 19592
subst 19591 10 12 591 19593
subst 19584 19585 19568 19590 19594
addS 9 0
law 19596
subst 10392 19582 19568 19595 19597
intro 19598
gen 19599
mp 19571 19581 19600
gen 19601
mp 15 19567 19602
intro 19603
+ 1 185
= 19605 185
imp 6 19606
all 19607
ind 6
mp 745 19609 1309
+ 1 9
= 19611 0
s 5
s 1295
= 19614 185
refl 19613
law 19616
subst 19615 5 0 591 19617
addS 1 0
law 19619
subst 19612 19613 185 19618 19620
intro 19621
gen 19622
mp 19608 19610 19623
mp 7 19604 19624
intro 19625
gen 2754
mp 4 19626 19627"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 4 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 = 0) → (n3 = (n1 + n2))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((n2 + (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n4) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = (n2 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (n1 + n2)) → False)) → False) → ((n0 + n5) = (n1 + n2))) → ((((∀ n6 : Nat, ((((n1 + n2) + n6) = n0) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False)) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 = 0) → (n3 = (n1 + n2))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n3) = (n1 + n2)))))) → ((((∃ n6 : Nat, (((n2 + (Nat.succ 0)) + n6) = n0)) → (((n2 + (Nat.succ 0)) + n4) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = (n2 + (Nat.succ 0)))) → (n4 = 0))) → ((((∃ n6 : Nat, ((n0 + n6) = (n1 + n2))) → ((n0 + n5) = (n1 + n2))) ∧ ((∃ n6 : Nat, (((n1 + n2) + n6) = n0)) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = n1)) → (∃ n6 : Nat, (((Nat.succ n4) + n6) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (∃ n6 : Nat, (((Nat.succ n3) + n6) = n1))))))))))))))) :=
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
