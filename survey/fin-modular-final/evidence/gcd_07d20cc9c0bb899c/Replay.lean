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
  peanis_table% "v n8
z
s 1
+ 0 2
= 3 1
v n6
= 5 2
imp 4 6
v n0
+ 2 8
v n9
+ 10 2
= 9 11
bot
imp 12 13
all 14
imp 15 13
v n7
s 17
+ 18 8
= 19 11
imp 20 13
all 21
imp 22 13
* 11 8
+ 24 17
= 25 2
imp 26 13
all 27
imp 28 13
imp 29 13
imp 23 30
imp 31 13
imp 16 32
imp 33 13
imp 7 34
imp 35 13
+ 17 8
= 37 11
imp 38 13
all 39
imp 40 13
v n5
+ 5 42
= 43 3
imp 41 44
+ 11 8
= 46 17
imp 47 13
all 48
imp 49 13
= 42 1
imp 50 51
imp 52 13
imp 45 53
imp 54 13
v n4
+ 42 17
= 56 57
imp 4 58
s 42
+ 60 8
= 61 11
imp 62 13
all 63
imp 64 13
+ 24 42
+ 5 0
= 66 67
imp 68 13
all 69
imp 70 13
imp 71 13
imp 65 72
imp 73 13
imp 16 74
imp 75 13
imp 59 76
imp 77 13
v n3
= 79 1
imp 4 80
s 56
+ 82 8
= 83 11
imp 84 13
all 85
imp 86 13
+ 24 56
= 88 1
imp 89 13
all 90
imp 91 13
imp 92 13
imp 87 93
imp 94 13
imp 16 95
imp 96 13
imp 81 97
imp 98 13
= 46 2
imp 100 13
all 101
imp 102 13
v n2
+ 3 104
= 105 2
imp 103 106
= 104 1
imp 16 108
imp 109 13
imp 107 110
imp 111 13
= 46 67
imp 113 13
all 114
imp 115 13
v n1
+ 3 117
= 118 57
imp 116 119
+ 67 8
= 121 11
imp 122 13
all 123
imp 124 13
= 117 1
imp 125 126
imp 127 13
imp 120 128
imp 129 13
= 46 1
imp 131 13
all 132
imp 133 13
+ 3 8
= 135 1
imp 134 136
+ 1 8
= 138 11
imp 139 13
all 140
imp 141 13
= 8 1
imp 142 143
imp 144 13
imp 137 145
imp 146 13
s 0
+ 148 8
= 149 11
imp 150 13
all 151
imp 152 13
= 61 0
imp 154 13
all 155
imp 156 13
= 83 0
imp 158 13
all 159
imp 160 13
imp 157 161
imp 161 157
imp 163 13
imp 162 164
imp 165 13
imp 153 166
imp 147 167
imp 130 168
imp 112 169
imp 99 170
imp 78 171
imp 55 172
imp 36 173
all 174
all 175
all 176
all 177
all 178
all 179
all 180
all 181
all 182"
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
= 372 1
imp 519 95
all 520
imp 521 95
imp 522 95
imp 231 523
imp 524 95
imp 471 525
imp 526 95
imp 467 527
imp 528 95
imp 529 183
all 530
all 531
v n9
+ 533 57
= 221 534
imp 535 95
all 536
imp 537 95
v n7
s 539
+ 540 0
= 541 534
imp 542 95
all 543
imp 544 95
imp 538 545
+ 238 0
= 547 534
imp 548 95
all 549
imp 550 95
imp 538 551
= 236 534
imp 553 95
all 554
imp 555 95
imp 538 556
+ 539 0
= 558 534
imp 559 95
all 560
imp 561 95
v n8
+ 563 57
= 363 564
imp 562 565
+ 534 0
= 567 539
imp 568 95
all 569
imp 570 95
= 237 1
imp 571 572
= 567 57
imp 574 95
all 575
imp 576 95
+ 564 20
= 578 57
imp 577 579
imp 538 293
+ 362 563
= 567 582
imp 583 95
all 584
imp 585 95
+ 564 8
+ 237 539
= 587 588
imp 586 589
+ 582 0
= 591 534
imp 592 95
all 593
imp 594 95
imp 595 444
= 567 1
imp 597 95
all 598
imp 599 95
+ 564 0
= 601 1
imp 600 602
= 5 534
imp 604 95
all 605
imp 606 95
imp 607 183
s 57
+ 609 0
+ 534 534
= 610 611
imp 612 95
all 613
imp 614 95
= 362 20
imp 615 616
imp 577 617
s 582
+ 619 0
= 620 611
imp 621 95
all 622
imp 623 95
= 128 8
imp 624 625
imp 586 626
= 221 611
imp 628 95
all 629
imp 630 95
= 113 0
imp 631 632
imp 600 633
= 558 57
imp 635 95
all 636
imp 637 95
+ 362 0
= 639 534
imp 640 95
all 641
imp 642 95
+ 237 0
= 644 582
imp 645 95
all 646
imp 647 95
= 129 1
imp 649 95
all 650
imp 651 95
= 114 57
imp 653 95
all 654
imp 655 95
= 28 582
imp 657 95
all 658
imp 659 95
= 11 1
imp 661 95
all 662
imp 663 95
= 610 534
imp 665 95
all 666
imp 667 95
= 362 57
imp 668 669
= 620 534
imp 671 95
all 672
imp 673 95
= 128 588
imp 674 675
= 113 1
imp 538 677
= 236 563
imp 679 95
all 680
imp 681 95
= 547 563
imp 683 95
all 684
imp 685 95
imp 682 686
imp 686 682
hyp
s 362
+ 690 0
= 691 533
imp 692 95
all 693
imp 694 95
= 10 533
imp 696 95
all 697
imp 698 95
imp 695 699
imp 664 700
v n10
= 161 702
imp 703 95
all 704
imp 705 95
= 10 702
imp 707 95
all 708
imp 709 95
imp 706 710
imp 664 711
all 712
imp 303 322
imp 664 714
all 715
all 716
imp 122 95
= 129 8
imp 719 95
all 720
imp 721 95
imp 722 95
imp 723 449
spec 233 20 689
spec 724 0 725
+ 1 113
+ 727 8
s 728
+ 729 0
= 730 728
imp 731 95
all 732
imp 733 95
+ 1 20
+ 735 0
spec 173 736 689
+ 8 160
+ 738 113
+ 739 0
= 740 728
imp 741 95
all 742
imp 743 95
= 730 739
imp 745 95
all 746
imp 747 95
+ 1 128
+ 749 20
s 750
+ 751 0
+ 20 258
+ 753 128
= 752 754
imp 755 95
all 756
imp 757 95
+ 754 0
= 759 8
imp 760 95
all 761
imp 762 95
= 752 8
imp 764 95
all 765
imp 766 95
imp 763 767
imp 758 768
+ 1 237
+ 770 113
s 771
+ 772 0
= 773 20
imp 774 95
all 775
imp 776 95
= 773 8
imp 778 95
all 779
imp 780 95
imp 109 781
imp 777 782
all 783
+ 0 9
+ 785 20
s 736
spec 126 787 689
spec 784 786 788
spec 769 736 789
+ 787 8
= 791 786
spec 746 8 689
+ 729 20
= 794 0
* 57 8
* 57 20
+ 797 57
+ 796 798
+ 61 799
= 0 739
= 739 0
+ 355 57
+ 796 803
+ 61 804
* 1 8
+ 797 1
+ 806 807
+ 54 808
+ 805 809
+ 804 808
= 811 799
+ 57 1
= 813 57
* 1 113
+ 815 57
+ 797 816
* 57 113
+ 818 1
+ 355 819
+ 817 820
+ 818 57
+ 797 822
= 821 823
+ 61 817
+ 54 820
+ 825 826
+ 61 823
= 827 828
imp 824 829
imp 814 830
* 1 128
+ 832 57
+ 818 833
* 57 128
+ 835 1
+ 815 836
+ 834 837
= 838 8
+ 61 834
+ 54 837
+ 840 841
+ 61 8
= 842 843
imp 839 844
imp 814 845
all 846
= 813 20
* 1 237
+ 849 57
+ 835 850
* 57 237
+ 852 1
+ 832 853
+ 851 854
= 855 8
+ 61 851
+ 54 854
+ 857 858
= 859 372
imp 856 860
imp 848 861
all 862
all 863
* 1 362
+ 865 57
+ 852 866
+ 867 113
= 868 8
+ 61 867
+ 54 113
+ 870 871
= 872 372
imp 869 873
imp 848 874
all 875
all 876
all 877
+ 61 128
+ 879 871
= 880 372
imp 366 881
imp 848 882
all 883
all 884
all 885
all 886
+ 57 237
= 888 20
+ 879 370
= 890 372
imp 366 891
imp 889 892
all 893
all 894
all 895
all 896
all 897
spec 381 57 689
spec 898 1 899
spec 887 804 900
spec 878 808 901
spec 864 57 902
spec 847 799 903
spec 831 0 904
spec 3 57 689
mp 814 905 906
+ 803 807
= 908 798
+ 816 819
= 910 822
+ 61 816
+ 54 819
+ 912 913
+ 61 822
= 914 915
imp 911 916
imp 814 917
+ 833 836
= 919 8
+ 61 833
+ 54 836
+ 921 922
= 923 843
imp 920 924
imp 814 925
all 926
+ 850 853
= 928 8
+ 61 850
+ 54 853
+ 930 931
= 932 372
imp 929 933
imp 848 934
all 935
all 936
+ 866 113
= 938 8
+ 61 866
+ 940 871
= 941 372
imp 939 942
imp 848 943
all 944
all 945
all 946
spec 887 803 900
spec 947 807 948
spec 937 57 949
spec 927 798 950
spec 918 8 951
mp 814 952 906
+ 1 57
= 954 57
+ 54 57
+ 61 1
+ 956 957
+ 61 57
= 958 959
imp 814 960
imp 955 961
= 813 8
= 958 843
imp 963 964
imp 955 965
all 966
= 954 20
= 958 372
imp 963 969
imp 968 970
all 971
all 972
+ 57 113
= 974 8
+ 61 113
+ 956 976
= 977 372
imp 975 978
imp 968 979
all 980
all 981
all 982
+ 54 128
+ 984 976
= 985 372
imp 366 986
imp 968 987
all 988
all 989
all 990
all 991
= 770 20
+ 984 370
= 994 372
imp 366 995
imp 993 996
all 997
all 998
all 999
all 1000
all 1001
spec 381 1 689
spec 1002 57 1003
spec 992 57 1004
spec 983 1 1005
spec 973 57 1006
spec 967 57 1007
spec 962 20 1008
spec 6 57 689
mp 955 1009 1010
mp 814 1011 906
mp 909 953 1012
mp 812 907 1013
= 20 809
= 785 805
+ 796 817
= 738 1017
+ 1017 0
= 739 1019
imp 632 1020
imp 1018 1021
= 753 8
= 128 0
= 754 11
imp 1024 1025
imp 1023 1026
all 1027
+ 113 235
= 1029 8
+ 1029 20
= 1031 11
imp 281 1032
imp 1030 1033
all 1034
all 1035
spec 351 785 689
spec 1036 20 1037
spec 1028 805 1038
spec 1022 809 1039
= 738 0
+ 355 1
+ 806 1042
+ 61 1043
+ 54 804
+ 1044 1045
+ 1043 804
= 1047 804
+ 815 1
+ 355 1049
+ 1050 817
= 1051 817
+ 61 1050
+ 54 817
+ 1053 1054
= 1055 825
imp 1052 1056
imp 814 1057
+ 832 1
+ 815 1059
+ 1060 834
= 1061 8
+ 61 1060
+ 54 834
+ 1063 1064
= 1065 843
imp 1062 1066
imp 814 1067
all 1068
+ 849 1
+ 832 1070
+ 1071 851
= 1072 8
+ 61 1071
+ 54 851
+ 1074 1075
= 1076 372
imp 1073 1077
imp 848 1078
all 1079
all 1080
+ 865 1
+ 849 1082
+ 1083 113
= 1084 8
+ 61 1083
+ 1086 871
= 1087 372
imp 1085 1088
imp 848 1089
all 1090
all 1091
all 1092
spec 887 1043 900
spec 1093 804 1094
spec 1081 57 1095
spec 1069 804 1096
spec 1058 0 1097
mp 814 1098 906
+ 1042 803
= 1100 803
+ 1049 816
= 1102 816
+ 54 1049
+ 1104 912
= 1105 912
imp 1103 1106
imp 955 1107
+ 1059 833
= 1109 8
+ 54 1059
+ 1111 921
= 1112 843
imp 1110 1113
imp 955 1114
all 1115
+ 1070 850
= 1117 8
+ 54 1070
+ 1119 930
= 1120 372
imp 1118 1121
imp 968 1122
all 1123
all 1124
+ 1082 113
= 1126 8
+ 54 1082
+ 1128 976
= 1129 372
imp 1127 1130
imp 968 1131
all 1132
all 1133
all 1134
spec 992 1042 1004
spec 1135 803 1136
spec 1125 57 1137
spec 1116 803 1138
spec 1108 8 1139
mp 955 1140 1010
+ 1 1
= 1142 1
+ 54 1
+ 1144 956
= 1145 956
imp 955 1146
imp 1143 1147
= 954 8
+ 54 8
= 1145 1150
imp 1149 1151
imp 1143 1152
all 1153
= 1142 20
= 1145 372
imp 1149 1156
imp 1155 1157
all 1158
all 1159
= 727 8
+ 1144 871
= 1162 372
imp 1161 1163
imp 1155 1164
all 1165
all 1166
all 1167
+ 984 871
= 1169 372
imp 366 1170
imp 1155 1171
all 1172
all 1173
all 1174
all 1175
spec 1002 1 1003
spec 1176 1 1177
spec 1168 57 1178
spec 1160 1 1179
spec 1154 57 1180
spec 1148 20 1181
spec 3 1 689
mp 1143 1182 1183
mp 955 1184 1010
mp 1101 1141 1185
mp 1048 1099 1186
= 9 1045
= 0 1044
+ 796 1050
= 8 1190
= 160 0
+ 1190 0
= 738 1193
imp 1192 1194
imp 1191 1195
= 258 0
= 753 11
imp 1197 1198
imp 40 1199
all 1200
spec 351 0 689
spec 350 9 1202
spec 1201 1044 1203
spec 1196 1045 1204
= 0 1190
= 1190 0
add0 0
law 1208
+ 0 1043
+ 8 1050
= 1211 11
= 1050 0
add0 1
law 1214
+ 1 1042
+ 1 1049
= 1217 5
= 1049 0
= 1049 2
spec 55 20 689
refl 1042
law 1222
subst 1220 355 1 1221 1223
subst 1219 1142 1 1215 1224
refl 1216
law 1226
subst 1218 1042 1 1225 1227
+ 0 1049
= 1050 1229
spec 55 8 689
refl 1043
law 1232
subst 1230 806 1 1231 1233
subst 1213 1216 1142 1228 1234
subst 1213 1142 1 1215 1235
refl 1210
law 1237
subst 1212 1043 1 1236 1238
+ 0 1050
= 1190 1240
spec 62 0 689
refl 1044
law 1243
subst 1241 61 0 1242 1244
subst 1207 1210 2 1239 1245
subst 1207 2 0 1209 1246
subst 1206 1044 0 1247 1244
mp 1189 1205 1248
+ 57 8
+ 57 20
= 1251 0
+ 806 803
+ 54 1253
+ 796 1042
+ 54 1255
+ 1254 1256
+ 1253 1255
= 1258 804
+ 355 816
+ 797 1049
+ 1260 1261
= 1262 817
+ 54 1260
+ 54 1261
+ 1264 1265
= 1266 1054
imp 1263 1267
imp 1143 1268
+ 815 833
+ 818 1059
+ 1270 1271
= 1272 8
+ 54 1270
+ 54 1271
+ 1274 1275
= 1276 1150
imp 1273 1277
imp 1143 1278
all 1279
+ 832 850
+ 835 1070
+ 1281 1282
= 1283 8
+ 54 1281
+ 54 1282
+ 1285 1286
= 1287 372
imp 1284 1288
imp 1155 1289
all 1290
all 1291
+ 849 866
+ 1293 113
= 1294 8
+ 54 1293
+ 1296 871
= 1297 372
imp 1295 1298
imp 1155 1299
all 1300
all 1301
all 1302
spec 1176 1253 1177
spec 1303 1255 1304
spec 1292 1 1305
spec 1280 804 1306
spec 1269 0 1307
mp 1143 1308 1183
+ 803 1042
= 1310 803
+ 816 1049
= 1312 816
+ 54 816
+ 61 1049
+ 1314 1315
= 1316 912
imp 1313 1317
imp 955 1318
+ 833 1059
= 1320 8
+ 54 833
+ 61 1059
+ 1322 1323
= 1324 843
imp 1321 1325
imp 955 1326
all 1327
+ 850 1070
= 1329 8
+ 54 850
+ 61 1070
+ 1331 1332
= 1333 372
imp 1330 1334
imp 968 1335
all 1336
all 1337
+ 54 866
+ 1339 976
= 1340 372
imp 939 1341
imp 968 1342
all 1343
all 1344
all 1345
spec 992 803 1004
spec 1346 1042 1347
spec 1338 57 1348
spec 1328 803 1349
spec 1319 8 1350
mp 955 1351 1010
+ 956 1144
= 1353 956
imp 814 1354
imp 1143 1355
= 1353 1150
imp 963 1357
imp 1143 1358
all 1359
= 1353 372
imp 963 1361
imp 1155 1362
all 1363
all 1364
+ 956 871
= 1366 372
imp 975 1367
imp 1155 1368
all 1369
all 1370
all 1371
spec 1176 57 1177
spec 1372 1 1373
spec 1365 1 1374
spec 1360 57 1375
spec 1356 20 1376
mp 1143 1377 1183
mp 814 1378 906
mp 1311 1352 1379
mp 1259 1309 1380
= 8 1256
= 57 1254
+ 806 1260
= 57 1384
+ 1384 0
= 1251 1386
imp 281 1387
imp 1385 1388
= 57 8
= 974 11
imp 632 1391
imp 1390 1392
all 1393
= 1251 11
imp 281 1395
imp 1390 1396
all 1397
all 1398
spec 351 57 689
spec 1399 8 1400
spec 1394 1254 1401
spec 1389 1256 1402
= 57 1253
= 57 0
+ 806 0
= 57 1406
imp 1405 1407
spec 360 0 689
spec 359 57 1409
spec 1408 1253 1410
= 57 803
= 57 356
imp 1405 1413
+ 815 0
= 8 1415
imp 105 1416
all 1417
spec 360 8 689
spec 1418 57 1419
spec 1414 803 1420
= 57 57
= 57 1415
imp 1405 1423
+ 832 0
= 8 1425
imp 105 1426
all 1427
spec 360 20 689
spec 1428 57 1429
spec 1424 57 1430
refl 57
law 1432
mp 1422 1431 1433
mp 1412 1421 1434
mp 1404 1411 1435
mp 1383 1403 1436
+ 806 1261
= 0 1438
= 1438 0
+ 1 8
spec 6 8 689
+ 1 1255
+ 1 1261
= 1444 5
= 1261 0
+ 8 1
add0 8
law 1448
+ 8 1042
+ 20 1049
= 1451 28
refl 1450
law 1453
subst 1452 1042 1 1225 1454
= 1261 1229
spec 62 8 689
refl 1255
law 1458
subst 1456 796 8 1457 1459
subst 1446 1450 1447 1455 1460
subst 1446 1447 8 1449 1461
refl 1443
law 1463
subst 1445 1255 8 1462 1464
+ 0 1261
= 1438 1466
spec 55 0 689
refl 1256
law 1469
subst 1467 54 1 1468 1470
subst 1440 1443 1441 1465 1471
subst 1440 1441 8 1442 1472
subst 1439 1256 8 1473 1470
mp 1382 1437 1474
subst 1252 1257 1045 1381 1475
spec 353 8 689
subst 1192 1250 1045 1476 1477
mp 1188 1249 1478
subst 1041 1046 805 1187 1479
mp 1016 1040 1480
+ 806 820
= 0 1482
= 1482 0
spec 6 20 689
+ 1 808
+ 1 820
= 1487 5
= 820 0
+ 1 807
+ 1 819
= 1491 5
= 819 0
+ 20 1
add0 20
law 1495
= 819 2
spec 62 20 689
refl 807
law 1499
subst 1497 797 20 1498 1500
subst 1493 1494 20 1496 1501
refl 1490
law 1503
subst 1492 807 20 1502 1504
+ 0 819
= 820 1506
refl 808
law 1508
subst 1507 806 1 1231 1509
subst 1489 1490 735 1505 1510
subst 1489 735 20 1485 1511
refl 1486
law 1513
subst 1488 808 20 1512 1514
+ 0 820
= 1482 1516
refl 809
law 1518
subst 1517 54 1 1468 1519
subst 1484 1486 735 1515 1520
subst 1484 735 20 1485 1521
subst 1483 809 20 1522 1519
mp 1015 1481 1523
subst 802 810 800 1014 1524
refl 786
law 1526
subst 801 786 800 1525 1527
+ 806 798
+ 61 1529
+ 1530 1256
+ 1529 1255
= 1532 799
+ 355 822
+ 1534 1261
= 1535 823
+ 61 1534
+ 1537 1265
= 1538 828
imp 1536 1539
imp 814 1540
+ 835 57
+ 815 1542
+ 1543 1271
= 1544 8
+ 61 1543
+ 1546 1275
= 1547 843
imp 1545 1548
imp 814 1549
all 1550
+ 852 57
+ 832 1552
+ 1553 1282
= 1554 8
+ 61 1553
+ 1556 1286
= 1557 372
imp 1555 1558
imp 848 1559
all 1560
all 1561
* 57 362
+ 1563 57
+ 849 1564
+ 1565 113
= 1566 8
+ 61 1565
+ 1568 871
= 1569 372
imp 1567 1570
imp 848 1571
all 1572
all 1573
all 1574
spec 887 1529 900
spec 1575 1255 1576
spec 1562 57 1577
spec 1551 799 1578
spec 1541 0 1579
mp 814 1580 906
+ 798 1042
= 1582 798
+ 822 1049
= 1584 822
+ 54 822
+ 1586 1315
= 1587 915
imp 1585 1588
imp 955 1589
+ 1542 1059
= 1591 8
+ 54 1542
+ 1593 1323
= 1594 843
imp 1592 1595
imp 955 1596
all 1597
+ 1552 1070
= 1599 8
+ 54 1552
+ 1601 1332
= 1602 372
imp 1600 1603
imp 968 1604
all 1605
all 1606
+ 1564 113
= 1608 8
+ 54 1564
+ 1610 976
= 1611 372
imp 1609 1612
imp 968 1613
all 1614
all 1615
all 1616
spec 992 798 1004
spec 1617 1042 1618
spec 1607 57 1619
spec 1598 798 1620
spec 1590 8 1621
mp 955 1622 1010
+ 959 1144
= 1624 959
imp 814 1625
imp 814 1626
= 1624 843
imp 963 1628
imp 814 1629
all 1630
= 1624 372
imp 963 1632
imp 848 1633
all 1634
all 1635
+ 959 871
= 1637 372
imp 975 1638
imp 848 1639
all 1640
all 1641
all 1642
spec 887 57 900
spec 1643 1 1644
spec 1636 57 1645
spec 1631 57 1646
spec 1627 20 1647
mp 814 1648 906
mp 814 1649 906
mp 1583 1623 1650
mp 1533 1581 1651
= 787 1530
+ 796 1534
= 729 1654
+ 1654 0
= 794 1656
imp 281 1657
imp 1655 1658
= 751 8
+ 751 113
= 1661 11
imp 632 1662
imp 1660 1663
all 1664
= 772 8
+ 772 20
= 1667 11
imp 281 1668
imp 1666 1669
all 1670
all 1671
spec 351 787 689
spec 1672 8 1673
spec 1665 1530 1674
spec 1659 1256 1675
= 729 0
+ 57 736
+ 57 728
= 1679 0
+ 61 808
+ 1254 1681
+ 1253 808
= 1683 1529
+ 1260 820
= 1685 1534
+ 61 820
+ 1264 1687
= 1688 1537
imp 1686 1689
imp 955 1690
+ 1270 837
= 1692 8
+ 61 837
+ 1274 1694
= 1695 843
imp 1693 1696
imp 955 1697
all 1698
+ 1281 854
= 1700 8
+ 61 854
+ 1285 1702
= 1703 372
imp 1701 1704
imp 968 1705
all 1706
all 1707
+ 1296 976
= 1709 372
imp 1295 1710
imp 968 1711
all 1712
all 1713
all 1714
spec 992 1253 1004
spec 1715 808 1716
spec 1708 57 1717
spec 1699 1529 1718
spec 1691 0 1719
mp 955 1720 1010
+ 1314 913
= 1722 1586
imp 911 1723
imp 1143 1724
+ 1322 922
= 1726 1150
imp 920 1727
imp 1143 1728
all 1729
+ 1331 931
= 1731 372
imp 929 1732
imp 1155 1733
all 1734
all 1735
+ 1339 871
= 1737 372
imp 939 1738
imp 1155 1739
all 1740
all 1741
all 1742
spec 1176 803 1177
spec 1743 807 1744
spec 1736 1 1745
spec 1730 798 1746
spec 1725 8 1747
mp 1143 1748 1183
mp 909 1749 1012
mp 1684 1721 1750
= 736 1681
= 728 0
= 1679 1386
imp 1753 1754
imp 1385 1755
= 750 0
+ 57 750
= 1758 11
imp 1757 1759
imp 1390 1760
all 1761
spec 1399 736 1400
spec 1762 1254 1763
spec 1756 1681 1764
mp 1383 1765 1436
+ 809 1044
+ 808 1043
= 1768 808
+ 820 1050
= 1770 820
+ 826 1053
= 1772 1687
imp 1771 1773
imp 955 1774
+ 837 1060
= 1776 8
+ 841 1063
= 1778 843
imp 1777 1779
imp 955 1780
all 1781
+ 854 1071
= 1783 8
+ 858 1074
= 1785 372
imp 1784 1786
imp 968 1787
all 1788
all 1789
+ 1563 1
+ 849 1791
+ 1792 113
= 1793 8
+ 54 1792
+ 1795 976
= 1796 372
imp 1794 1797
imp 968 1798
all 1799
all 1800
all 1801
spec 992 808 1004
spec 1802 1043 1803
spec 1790 57 1804
spec 1782 808 1805
spec 1775 0 1806
mp 955 1807 1010
+ 807 1042
= 1809 807
+ 819 1049
= 1811 819
+ 913 1104
= 1813 913
imp 1812 1814
imp 1143 1815
+ 836 1059
= 1817 8
+ 922 1111
= 1819 1150
imp 1818 1820
imp 1143 1821
all 1822
+ 853 1070
= 1824 8
+ 931 1119
= 1826 372
imp 1825 1827
imp 1155 1828
all 1829
all 1830
+ 1791 113
= 1832 8
+ 54 1791
+ 1834 871
= 1835 372
imp 1833 1836
imp 1155 1837
all 1838
all 1839
all 1840
spec 1176 807 1177
spec 1841 1042 1842
spec 1831 1 1843
spec 1823 807 1844
spec 1816 8 1845
mp 1143 1846 1183
+ 957 1144
= 1848 957
imp 1143 1849
imp 814 1850
= 1142 8
= 1848 843
imp 1852 1853
imp 814 1854
all 1855
= 1848 372
imp 1852 1857
imp 848 1858
all 1859
all 1860
+ 957 871
= 1862 372
imp 1161 1863
imp 848 1864
all 1865
all 1866
all 1867
spec 887 1 900
spec 1868 1 1869
spec 1861 57 1870
spec 1856 1 1871
spec 1851 20 1872
mp 814 1873 906
mp 1143 1874 1183
mp 1810 1847 1875
mp 1769 1808 1876
= 735 809
= 727 1482
+ 1482 0
= 728 1880
imp 105 1881
imp 1879 1882
= 749 8
= 750 11
imp 281 1885
imp 1884 1886
all 1887
= 770 8
+ 770 20
= 1890 11
imp 281 1891
imp 1889 1892
all 1893
all 1894
spec 351 735 689
spec 1895 0 1896
spec 1888 809 1897
spec 1883 1044 1898
= 727 0
+ 54 1043
+ 1901 809
+ 1043 808
= 1903 808
+ 1050 820
= 1905 820
+ 54 1050
+ 1907 826
= 1908 826
imp 1906 1909
imp 1143 1910
+ 1060 837
= 1912 8
+ 54 1060
+ 1914 841
= 1915 1150
imp 1913 1916
imp 1143 1917
all 1918
+ 1071 854
= 1920 8
+ 54 1071
+ 1922 858
= 1923 372
imp 1921 1924
imp 1155 1925
all 1926
all 1927
+ 54 1083
+ 1929 871
= 1930 372
imp 1085 1931
imp 1155 1932
all 1933
all 1934
all 1935
spec 1176 1043 1177
spec 1936 808 1937
spec 1928 1 1938
spec 1919 808 1939
spec 1911 0 1940
mp 1143 1941 1183
+ 1042 807
= 1943 807
+ 1049 819
= 1945 819
+ 1104 913
= 1947 913
imp 1946 1948
imp 1143 1949
+ 1059 836
= 1951 8
+ 1111 922
= 1953 1150
imp 1952 1954
imp 1143 1955
all 1956
+ 1070 853
= 1958 8
+ 1119 931
= 1960 372
imp 1959 1961
imp 1155 1962
all 1963
all 1964
+ 1128 871
= 1966 372
imp 1127 1967
imp 1155 1968
all 1969
all 1970
all 1971
spec 1176 1042 1177
spec 1972 807 1973
spec 1965 1 1974
spec 1957 807 1975
spec 1950 8 1976
mp 1143 1977 1183
+ 1144 957
= 1979 957
imp 1143 1980
imp 955 1981
= 1979 843
imp 1852 1983
imp 955 1984
all 1985
= 1979 372
imp 1852 1987
imp 968 1988
all 1989
all 1990
+ 1144 976
= 1992 372
imp 1161 1993
imp 968 1994
all 1995
all 1996
all 1997
spec 992 1 1004
spec 1998 1 1999
spec 1991 57 2000
spec 1986 1 2001
spec 1982 20 2002
mp 955 2003 1010
mp 1143 2004 1183
mp 1944 1978 2005
mp 1904 1942 2006
= 1 1901
+ 806 1050
= 1 2009
+ 2009 0
= 727 2011
imp 632 2012
imp 2010 2013
= 1 8
= 749 11
imp 1024 2016
imp 2015 2017
all 2018
= 735 11
imp 281 2020
imp 2015 2021
all 2022
all 2023
spec 351 1 689
spec 2024 20 2025
spec 2019 1901 2026
spec 2014 809 2027
= 1 1043
= 1 0
= 1 1406
imp 2030 2031
spec 359 1 1409
spec 2032 1043 2033
= 1 1042
= 1 356
imp 2030 2036
spec 1418 1 1419
spec 2037 1042 2038
= 1 1
= 1 1415
imp 2030 2041
spec 1428 1 1429
spec 2042 1 2043
refl 1
law 2045
mp 2040 2044 2046
mp 2035 2039 2047
mp 2029 2034 2048
mp 2008 2028 2049
mp 1015 2050 1523
subst 1900 1902 809 2007 2051
mp 1878 1899 2052
mp 1189 2053 1248
subst 1753 1767 1681 1877 2054
mp 1752 1766 2055
subst 1680 1682 1530 1751 2056
spec 353 736 689
subst 1677 1678 1530 2057 2058
mp 1653 1676 2059
mp 1382 2060 1474
subst 795 1531 800 1652 2061
subst 795 800 786 1528 2062
mp 792 793 2063
intro 2064
mp 748 790 2065
+ 738 0
= 2067 727
imp 2068 95
all 2069
imp 2070 95
+ 753 0
= 2072 749
imp 2073 95
all 2074
imp 2075 95
+ 749 8
= 759 2077
imp 2078 95
all 2079
imp 2080 95
imp 722 2081
imp 2076 2082
+ 1029 0
= 2084 770
imp 2085 95
all 2086
imp 2087 95
+ 1031 0
+ 770 8
= 2089 2090
imp 2091 95
all 2092
imp 2093 95
imp 109 2094
imp 2088 2095
all 2096
+ 128 238
+ 2098 0
= 2099 113
imp 2100 95
all 2101
imp 2102 95
+ 2098 20
+ 2104 0
= 2105 136
imp 2106 95
all 2107
imp 2108 95
imp 109 2109
imp 2103 2110
all 2111
all 2112
spec 145 785 689
spec 2113 735 2114
spec 2097 20 2115
spec 2083 0 2116
= 28 1
imp 2118 95
all 2119
imp 2120 95
= 259 8
imp 2122 95
all 2123
imp 2124 95
= 2072 1441
imp 2126 95
all 2127
imp 2128 95
imp 2125 2129
imp 2121 2130
= 114 1
imp 2132 95
all 2133
imp 2134 95
+ 345 0
= 2136 1441
imp 2137 95
all 2138
imp 2139 95
imp 109 2140
imp 2135 2141
all 2142
spec 145 0 689
spec 144 1 2144
spec 2143 9 2145
spec 2131 20 2146
mp 664 2147 689
mp 303 2148 689
mp 2071 2117 2149
mp 122 2150 689
mp 744 2066 2151
mp 734 737 2152
intro 2153
mp 718 726 2154
intro 2155
intro 2156
gen 2157
gen 2158
gen 2159
spec 717 539 2160
spec 713 128 2161
spec 701 113 2162
mp 652 2163 689
mp 686 2164 689
intro 2165
mp 688 689 2166
+ 539 362
= 2168 534
= 539 57
= 237 0
imp 2171 695
imp 2170 2172
imp 583 2173
imp 2169 2174
+ 563 539
+ 702 57
= 2176 2177
+ 2177 0
+ 539 533
= 2179 2180
= 563 57
imp 105 706
imp 2182 2183
imp 2181 2184
imp 2178 2185
all 2186
+ 533 20
v n11
+ 2189 57
= 2188 2190
+ 2190 0
+ 20 702
= 2192 2193
= 533 57
= 161 2189
imp 2196 95
all 2197
imp 2198 95
imp 105 2199
imp 2195 2200
imp 2194 2201
imp 2191 2202
all 2203
all 2204
v n12
+ 2206 57
= 345 2207
+ 2207 0
+ 20 2189
= 2209 2210
= 113 57
= 161 2206
imp 2213 95
all 2214
imp 2215 95
imp 105 2216
imp 2212 2217
imp 2211 2218
imp 2208 2219
all 2220
all 2221
all 2222
v n13
+ 2224 57
= 345 2225
+ 2225 0
+ 20 128
= 2227 2228
= 161 237
imp 2230 95
all 2231
imp 2232 95
imp 105 2233
imp 2212 2234
imp 2229 2235
imp 2226 2236
all 2237
all 2238
all 2239
all 2240
+ 237 57
= 345 2242
+ 2242 0
= 2244 2228
imp 2245 2235
imp 2243 2246
all 2247
all 2248
all 2249
all 2250
all 2251
= 644 20
imp 2253 95
all 2254
imp 2255 95
imp 2256 95
= 639 8
imp 2258 95
all 2259
imp 2260 95
imp 2261 95
= 10 362
imp 2263 95
all 2264
imp 2265 95
imp 2262 2266
spec 233 128 689
spec 2267 8 2268
+ 362 57
+ 113 237
+ 2270 2271
+ 2272 128
+ 2273 8
+ 2274 20
s 2275
+ 2276 0
= 2277 2275
imp 2278 95
all 2279
imp 2280 95
+ 2242 2228
+ 2282 113
+ 2283 0
+ 2284 8
spec 173 2285 689
+ 2270 8
+ 365 2287
+ 2288 57
+ 2289 20
+ 2290 237
+ 2291 0
= 2292 2275
imp 2293 95
all 2294
imp 2295 95
= 2277 2291
imp 2297 95
all 2298
imp 2299 95
+ 539 57
+ 128 362
+ 2301 2302
+ 2303 237
+ 2304 20
+ 2305 113
s 2306
+ 2307 0
+ 237 128
+ 2301 20
+ 2309 2310
+ 2311 57
+ 2312 113
+ 2313 362
= 2308 2314
imp 2315 95
all 2316
imp 2317 95
+ 2314 0
= 2319 8
imp 2320 95
all 2321
imp 2322 95
= 2308 8
imp 2324 95
all 2325
imp 2326 95
imp 2323 2327
imp 2318 2328
+ 564 588
+ 2330 362
+ 2331 113
+ 2332 128
s 2333
+ 2334 0
= 2335 20
imp 2336 95
all 2337
imp 2338 95
= 2335 8
imp 2340 95
all 2341
imp 2342 95
imp 109 2343
imp 2339 2344
all 2345
+ 345 2244
+ 2347 57
+ 2348 8
+ 2349 128
s 2285
spec 126 2351 689
spec 2346 2350 2352
spec 2329 2285 2353
+ 2351 1
= 2355 2350
spec 2298 1 689
+ 2276 1
= 2358 0
+ 852 609
+ 835 2360
+ 818 2361
+ 797 2362
+ 796 2363
+ 61 2364
= 0 2291
= 2291 0
+ 832 2360
+ 818 2368
+ 797 2369
+ 796 2370
+ 61 2371
+ 815 1282
+ 355 2373
+ 806 2374
+ 54 2375
+ 2372 2376
+ 2371 2375
= 2378 2364
+ 1563 609
+ 849 2380
+ 835 2381
+ 818 2382
+ 797 2383
+ 852 1082
+ 832 2385
+ 815 2386
+ 355 2387
+ 2384 2388
+ 852 2380
+ 835 2390
+ 818 2391
+ 797 2392
= 2389 2393
+ 61 2384
+ 54 2388
+ 2395 2396
+ 61 2393
= 2397 2398
imp 2394 2399
imp 814 2400
* 57 539
+ 2402 609
+ 865 2403
+ 852 2404
+ 835 2405
+ 818 2406
* 1 539
+ 2408 1
+ 1563 2409
+ 849 2410
+ 832 2411
+ 815 2412
+ 2407 2413
= 2414 8
+ 61 2407
+ 54 2413
+ 2416 2417
= 2418 843
imp 2415 2419
imp 814 2420
all 2421
* 57 563
+ 2423 609
+ 2408 2424
+ 1563 2425
+ 852 2426
+ 835 2427
* 1 563
+ 2429 1
+ 2402 2430
+ 865 2431
+ 849 2432
+ 832 2433
+ 2428 2434
= 2435 8
+ 61 2428
+ 54 2434
+ 2437 2438
= 2439 372
imp 2436 2440
imp 848 2441
all 2442
all 2443
* 57 533
+ 2445 609
+ 2429 2446
+ 2402 2447
+ 1563 2448
+ 852 2449
+ 2450 113
= 2451 8
+ 61 2450
+ 2453 871
= 2454 372
imp 2452 2455
imp 848 2456
all 2457
all 2458
all 2459
spec 887 2371 900
spec 2460 2375 2461
spec 2444 57 2462
spec 2422 2364 2463
spec 2401 0 2464
mp 814 2465 906
+ 2370 2374
= 2467 2363
+ 2383 2387
= 2469 2392
+ 61 2383
+ 54 2387
+ 2471 2472
+ 61 2392
= 2473 2474
imp 2470 2475
imp 814 2476
+ 2406 2412
= 2478 8
+ 61 2406
+ 54 2412
+ 2480 2481
= 2482 843
imp 2479 2483
imp 814 2484
all 2485
+ 2427 2433
= 2487 8
+ 61 2427
+ 54 2433
+ 2489 2490
= 2491 372
imp 2488 2492
imp 848 2493
all 2494
all 2495
+ 2449 113
= 2497 8
+ 61 2449
+ 2499 871
= 2500 372
imp 2498 2501
imp 848 2502
all 2503
all 2504
all 2505
spec 887 2370 900
spec 2506 2374 2507
spec 2496 57 2508
spec 2486 2363 2509
spec 2477 8 2510
mp 814 2511 906
+ 2369 2373
= 2513 2362
+ 2382 2386
= 2515 2391
+ 61 2382
+ 54 2386
+ 2517 2518
+ 61 2391
= 2519 2520
imp 2516 2521
imp 814 2522
+ 2405 2411
= 2524 8
+ 61 2405
+ 54 2411
+ 2526 2527
= 2528 843
imp 2525 2529
imp 814 2530
all 2531
+ 2426 2432
= 2533 8
+ 61 2426
+ 54 2432
+ 2535 2536
= 2537 372
imp 2534 2538
imp 848 2539
all 2540
all 2541
+ 2448 113
= 2543 8
+ 61 2448
+ 2545 871
= 2546 372
imp 2544 2547
imp 848 2548
all 2549
all 2550
all 2551
spec 887 2369 900
spec 2552 2373 2553
spec 2542 57 2554
spec 2532 2362 2555
spec 2523 20 2556
mp 814 2557 906
+ 2368 1282
= 2559 2361
+ 2381 2385
= 2561 2390
+ 61 2381
+ 54 2385
+ 2563 2564
+ 61 2390
= 2565 2566
imp 2562 2567
imp 814 2568
+ 2404 2410
= 2570 8
+ 61 2404
+ 54 2410
+ 2572 2573
= 2574 843
imp 2571 2575
imp 814 2576
all 2577
+ 2425 2431
= 2579 8
+ 61 2425
+ 54 2431
+ 2581 2582
= 2583 372
imp 2580 2584
imp 848 2585
all 2586
all 2587
+ 2447 113
= 2589 8
+ 61 2447
+ 2591 871
= 2592 372
imp 2590 2593
imp 848 2594
all 2595
all 2596
all 2597
spec 887 2368 900
spec 2598 1282 2599
spec 2588 57 2600
spec 2578 2361 2601
spec 2569 113 2602
mp 814 2603 906
+ 2360 1070
= 2605 2360
+ 2380 1082
= 2607 2380
+ 54 2380
+ 61 1082
+ 2609 2610
+ 61 2380
= 2611 2612
imp 2608 2613
imp 955 2614
+ 2403 2409
= 2616 8
+ 54 2403
+ 61 2409
+ 2618 2619
= 2620 843
imp 2617 2621
imp 955 2622
all 2623
+ 2424 2430
= 2625 8
+ 54 2424
+ 61 2430
+ 2627 2628
= 2629 372
imp 2626 2630
imp 968 2631
all 2632
all 2633
+ 2446 113
= 2635 8
+ 54 2446
+ 2637 976
= 2638 372
imp 2636 2639
imp 968 2640
all 2641
all 2642
all 2643
spec 992 2360 1004
spec 2644 1070 2645
spec 2634 57 2646
spec 2624 2360 2647
spec 2615 128 2648
mp 955 2649 1010
+ 609 1
= 2651 609
+ 61 609
+ 2653 1144
= 2654 2653
imp 2652 2655
imp 814 2656
= 2651 8
= 2654 843
imp 2658 2659
imp 814 2660
all 2661
= 2654 372
imp 2658 2663
imp 848 2664
all 2665
all 2666
+ 609 113
= 2668 8
+ 2653 871
= 2670 372
imp 2669 2671
imp 848 2672
all 2673
all 2674
all 2675
spec 887 609 900
spec 2676 1 2677
spec 2667 57 2678
spec 2662 609 2679
spec 2657 237 2680
mp 814 2681 906
spec 3 609 689
mp 2652 2682 2683
mp 2606 2650 2684
mp 2560 2604 2685
mp 2514 2558 2686
mp 2468 2512 2687
mp 2379 2466 2688
= 128 2376
= 2349 2372
+ 796 2384
= 2290 2692
+ 2692 0
= 2291 2694
imp 2171 2695
imp 2693 2696
= 2313 8
= 362 0
= 2314 11
imp 2699 2700
imp 2698 2701
all 2702
+ 564 113
+ 363 2704
+ 2705 57
+ 2706 128
= 2707 8
+ 2707 20
= 2709 11
imp 281 2710
imp 2708 2711
all 2712
all 2713
spec 351 2349 689
spec 2714 128 2715
spec 2703 2372 2716
spec 2697 2376 2717
= 2290 0
+ 806 2370
+ 61 2720
+ 815 1071
+ 355 2722
+ 796 2723
+ 54 2724
+ 2721 2725
+ 2720 2724
= 2727 2371
+ 355 2383
+ 832 1083
+ 815 2730
+ 797 2731
+ 2729 2732
= 2733 2384
+ 61 2729
+ 54 2732
+ 2735 2736
= 2737 2395
imp 2734 2738
imp 814 2739
+ 815 2406
+ 865 2409
+ 849 2742
+ 832 2743
+ 818 2744
+ 2741 2745
= 2746 8
+ 61 2741
+ 54 2745
+ 2748 2749
= 2750 843
imp 2747 2751
imp 814 2752
all 2753
+ 832 2427
+ 2408 2430
+ 865 2756
+ 849 2757
+ 835 2758
+ 2755 2759
= 2760 8
+ 61 2755
+ 54 2759
+ 2762 2763
= 2764 372
imp 2761 2765
imp 848 2766
all 2767
all 2768
+ 849 2449
+ 2770 113
= 2771 8
+ 61 2770
+ 2773 871
= 2774 372
imp 2772 2775
imp 848 2776
all 2777
all 2778
all 2779
spec 887 2720 900
spec 2780 2724 2781
spec 2769 57 2782
spec 2754 2371 2783
spec 2740 0 2784
mp 814 2785 906
+ 2370 2723
= 2787 2370
+ 2383 2731
= 2789 2383
+ 54 2383
+ 61 2731
+ 2791 2792
= 2793 2471
imp 2790 2794
imp 955 2795
+ 2406 2744
= 2797 8
+ 54 2406
+ 61 2744
+ 2799 2800
= 2801 843
imp 2798 2802
imp 955 2803
all 2804
+ 2427 2758
= 2806 8
+ 54 2427
+ 61 2758
+ 2808 2809
= 2810 372
imp 2807 2811
imp 968 2812
all 2813
all 2814
+ 54 2449
+ 2816 976
= 2817 372
imp 2498 2818
imp 968 2819
all 2820
all 2821
all 2822
spec 992 2370 1004
spec 2823 2723 2824
spec 2815 57 2825
spec 2805 2370 2826
spec 2796 8 2827
mp 955 2828 1010
+ 2369 2722
= 2830 2369
+ 2382 2730
= 2832 2382
+ 54 2730
+ 2517 2834
= 2835 2517
imp 2833 2836
imp 814 2837
+ 2405 2743
= 2839 8
+ 54 2743
+ 2526 2841
= 2842 843
imp 2840 2843
imp 814 2844
all 2845
+ 2426 2757
= 2847 8
+ 54 2757
+ 2535 2849
= 2850 372
imp 2848 2851
imp 848 2852
all 2853
all 2854
spec 2552 2722 2553
spec 2855 57 2856
spec 2846 2369 2857
spec 2838 20 2858
mp 814 2859 906
+ 2368 1071
= 2861 2368
+ 2381 1083
= 2863 2381
+ 2563 1929
= 2865 2563
imp 2864 2866
imp 814 2867
+ 2404 2742
= 2869 8
+ 54 2742
+ 2572 2871
= 2872 843
imp 2870 2873
imp 814 2874
all 2875
+ 2425 2756
= 2877 8
+ 54 2756
+ 2581 2879
= 2880 372
imp 2878 2881
imp 848 2882
all 2883
all 2884
spec 2598 1071 2599
spec 2885 57 2886
spec 2876 2368 2887
spec 2868 113 2888
mp 814 2889 906
+ 2609 1128
= 2891 2609
imp 2608 2892
imp 1143 2893
+ 54 2409
+ 2618 2895
= 2896 1150
imp 2617 2897
imp 1143 2898
all 2899
+ 54 2430
+ 2627 2901
= 2902 372
imp 2626 2903
imp 1155 2904
all 2905
all 2906
+ 2637 871
= 2908 372
imp 2636 2909
imp 1155 2910
all 2911
all 2912
all 2913
spec 1176 2360 1177
spec 2914 1070 2915
spec 2907 1 2916
spec 2900 2360 2917
spec 2894 128 2918
mp 1143 2919 1183
mp 2606 2920 2684
mp 2862 2890 2921
mp 2831 2860 2922
mp 2788 2829 2923
mp 2728 2786 2924
= 8 2725
= 2348 2721
+ 796 2729
= 2289 2928
+ 2928 0
= 2290 2930
imp 281 2931
imp 2929 2932
= 2312 8
= 2313 11
imp 632 2935
imp 2934 2936
all 2937
= 2706 8
+ 2706 20
= 2940 11
imp 281 2941
imp 2939 2942
all 2943
all 2944
spec 351 2348 689
spec 2945 8 2946
spec 2938 2721 2947
spec 2933 2725 2948
= 2289 0
+ 818 1553
+ 797 2951
+ 806 2952
+ 61 2953
+ 815 1281
+ 355 2955
+ 806 2956
+ 54 2957
+ 2954 2958
+ 2953 2957
= 2960 2720
+ 835 1565
+ 818 2962
+ 355 2963
+ 832 1293
+ 815 2965
+ 355 2966
+ 2964 2967
= 2968 2729
+ 61 2964
+ 54 2967
+ 2970 2971
= 2972 2735
imp 2969 2973
imp 814 2974
+ 2402 57
+ 865 2976
+ 852 2977
+ 835 2978
+ 815 2979
+ 2408 57
+ 865 2981
+ 849 2982
+ 832 2983
+ 815 2984
+ 2980 2985
= 2986 8
+ 61 2980
+ 54 2985
+ 2988 2989
= 2990 843
imp 2987 2991
imp 814 2992
all 2993
+ 2423 57
+ 2408 2995
+ 1563 2996
+ 852 2997
+ 832 2998
+ 2429 57
+ 2408 3000
+ 865 3001
+ 849 3002
+ 832 3003
+ 2999 3004
= 3005 8
+ 61 2999
+ 54 3004
+ 3007 3008
= 3009 372
imp 3006 3010
imp 848 3011
all 3012
all 3013
+ 2445 57
+ 2429 3015
+ 2402 3016
+ 1563 3017
+ 849 3018
+ 3019 113
= 3020 8
+ 61 3019
+ 3022 871
= 3023 372
imp 3021 3024
imp 848 3025
all 3026
all 3027
all 3028
spec 887 2953 900
spec 3029 2957 3030
spec 3014 57 3031
spec 2994 2720 3032
spec 2975 0 3033
mp 814 3034 906
+ 2952 2956
= 3036 2370
+ 2963 2966
= 3038 2383
+ 54 2963
+ 54 2966
+ 3040 3041
= 3042 2791
imp 3039 3043
imp 1143 3044
+ 2979 2984
= 3046 8
+ 54 2979
+ 54 2984
+ 3048 3049
= 3050 1150
imp 3047 3051
imp 1143 3052
all 3053
+ 2998 3003
= 3055 8
+ 54 2998
+ 54 3003
+ 3057 3058
= 3059 372
imp 3056 3060
imp 1155 3061
all 3062
all 3063
+ 3018 113
= 3065 8
+ 54 3018
+ 3067 871
= 3068 372
imp 3066 3069
imp 1155 3070
all 3071
all 3072
all 3073
spec 1176 2952 1177
spec 3074 2956 3075
spec 3064 1 3076
spec 3054 2370 3077
spec 3045 8 3078
mp 1143 3079 1183
+ 2951 2955
= 3081 2369
+ 2962 2965
= 3083 2382
+ 61 2962
+ 54 2965
+ 3085 3086
= 3087 2517
imp 3084 3088
imp 814 3089
+ 2978 2983
= 3091 8
+ 61 2978
+ 54 2983
+ 3093 3094
= 3095 843
imp 3092 3096
imp 814 3097
all 3098
+ 2997 3002
= 3100 8
+ 61 2997
+ 54 3002
+ 3102 3103
= 3104 372
imp 3101 3105
imp 848 3106
all 3107
all 3108
+ 3017 113
= 3110 8
+ 61 3017
+ 3112 871
= 3113 372
imp 3111 3114
imp 848 3115
all 3116
all 3117
all 3118
spec 887 2951 900
spec 3119 2955 3120
spec 3109 57 3121
spec 3099 2369 3122
spec 3090 20 3123
mp 814 3124 906
+ 1553 1281
= 3126 2368
+ 1565 1293
= 3128 2381
+ 1568 1296
= 3130 2563
imp 3129 3131
imp 814 3132
+ 2977 2982
= 3134 8
+ 61 2977
+ 54 2982
+ 3136 3137
= 3138 843
imp 3135 3139
imp 814 3140
all 3141
+ 2996 3001
= 3143 8
+ 61 2996
+ 54 3001
+ 3145 3146
= 3147 372
imp 3144 3148
imp 848 3149
all 3150
all 3151
+ 3016 113
= 3153 8
+ 61 3016
+ 3155 871
= 3156 372
imp 3154 3157
imp 848 3158
all 3159
all 3160
all 3161
spec 887 1553 900
spec 3162 1281 3163
spec 3152 57 3164
spec 3142 2368 3165
spec 3133 113 3166
mp 814 3167 906
+ 1552 850
= 3169 2360
+ 1564 866
= 3171 2380
+ 1610 1339
= 3173 2609
imp 3172 3174
imp 1143 3175
+ 2976 2981
= 3177 8
+ 54 2976
+ 54 2981
+ 3179 3180
= 3181 1150
imp 3178 3182
imp 1143 3183
all 3184
+ 2995 3000
= 3186 8
+ 54 2995
+ 54 3000
+ 3188 3189
= 3190 372
imp 3187 3191
imp 1155 3192
all 3193
all 3194
+ 3015 113
= 3196 8
+ 54 3015
+ 3198 871
= 3199 372
imp 3197 3200
imp 1155 3201
all 3202
all 3203
all 3204
spec 1176 1552 1177
spec 3205 850 3206
spec 3195 1 3207
spec 3185 2360 3208
spec 3176 128 3209
mp 1143 3210 1183
+ 57 57
= 3212 609
+ 959 956
= 3214 2653
imp 3213 3215
imp 814 3216
= 3212 8
= 3214 843
imp 3218 3219
imp 814 3220
all 3221
= 3214 372
imp 3218 3223
imp 848 3224
all 3225
all 3226
spec 1643 57 1644
spec 3227 57 3228
spec 3222 609 3229
spec 3217 237 3230
mp 814 3231 906
= 3212 0
s 813
= 3234 185
refl 3234
law 3236
subst 3235 813 57 906 3237
addS 57 1
law 3239
subst 3233 3234 609 3238 3240
mp 3213 3232 3241
mp 3170 3211 3242
mp 3127 3168 3243
mp 3082 3125 3244
mp 3037 3080 3245
mp 2961 3035 3246
= 57 2958
= 2347 2954
+ 796 2964
= 2288 3250
+ 3250 0
= 2289 3252
imp 1405 3253
imp 3251 3254
= 2311 8
= 2312 11
imp 1405 3257
imp 3256 3258
all 3259
= 2705 8
+ 2705 20
= 3262 11
imp 281 3263
imp 3261 3264
all 3265
all 3266
spec 351 2347 689
spec 3267 57 3268
spec 3260 2954 3269
spec 3255 2958 3270
= 2288 0
+ 818 1071
+ 797 3273
+ 806 3274
+ 54 3275
+ 815 1553
+ 355 3277
+ 806 3278
+ 61 3279
+ 3276 3280
+ 3275 3279
= 3282 2953
+ 835 1083
+ 818 3284
+ 355 3285
+ 832 1565
+ 815 3287
+ 355 3288
+ 3286 3289
= 3290 2964
+ 54 3286
+ 61 3289
+ 3292 3293
= 3294 2970
imp 3291 3295
imp 955 3296
+ 852 2742
+ 835 3298
+ 815 3299
+ 849 2977
+ 832 3301
+ 815 3302
+ 3300 3303
= 3304 8
+ 54 3300
+ 61 3303
+ 3306 3307
= 3308 843
imp 3305 3309
imp 955 3310
all 3311
+ 1563 2756
+ 852 3313
+ 832 3314
+ 865 2996
+ 849 3316
+ 832 3317
+ 3315 3318
= 3319 8
+ 54 3315
+ 61 3318
+ 3321 3322
= 3323 372
imp 3320 3324
imp 968 3325
all 3326
all 3327
* 1 533
+ 3329 1
+ 2429 3330
+ 2402 3331
+ 1563 3332
+ 849 3333
+ 3334 113
= 3335 8
+ 54 3334
+ 3337 976
= 3338 372
imp 3336 3339
imp 968 3340
all 3341
all 3342
all 3343
spec 992 3275 1004
spec 3344 3279 3345
spec 3328 57 3346
spec 3312 2953 3347
spec 3297 0 3348
mp 955 3349 1010
+ 3274 3278
= 3351 2952
+ 3285 3288
= 3353 2963
+ 54 3285
+ 54 3288
+ 3355 3356
= 3357 3040
imp 3354 3358
imp 1143 3359
+ 3299 3302
= 3361 8
+ 54 3299
+ 54 3302
+ 3363 3364
= 3365 1150
imp 3362 3366
imp 1143 3367
all 3368
+ 3314 3317
= 3370 8
+ 54 3314
+ 54 3317
+ 3372 3373
= 3374 372
imp 3371 3375
imp 1155 3376
all 3377
all 3378
+ 3333 113
= 3380 8
+ 54 3333
+ 3382 871
= 3383 372
imp 3381 3384
imp 1155 3385
all 3386
all 3387
all 3388
spec 1176 3274 1177
spec 3389 3278 3390
spec 3379 1 3391
spec 3369 2952 3392
spec 3360 8 3393
mp 1143 3394 1183
+ 3273 3277
= 3396 2951
+ 3284 3287
= 3398 2962
+ 61 3284
+ 54 3287
+ 3400 3401
= 3402 3085
imp 3399 3403
imp 814 3404
+ 3298 3301
= 3406 8
+ 61 3298
+ 54 3301
+ 3408 3409
= 3410 843
imp 3407 3411
imp 814 3412
all 3413
+ 3313 3316
= 3415 8
+ 61 3313
+ 54 3316
+ 3417 3418
= 3419 372
imp 3416 3420
imp 848 3421
all 3422
all 3423
+ 3332 113
= 3425 8
+ 61 3332
+ 3427 871
= 3428 372
imp 3426 3429
imp 848 3430
all 3431
all 3432
all 3433
spec 887 3273 900
spec 3434 3277 3435
spec 3424 57 3436
spec 3414 2951 3437
spec 3405 20 3438
mp 814 3439 906
+ 1071 1553
= 3441 1553
+ 1083 1565
= 3443 1565
+ 54 1565
+ 1086 3445
= 3446 1568
imp 3444 3447
imp 814 3448
+ 2742 2977
= 3450 8
+ 61 2742
+ 54 2977
+ 3452 3453
= 3454 843
imp 3451 3455
imp 814 3456
all 3457
+ 2756 2996
= 3459 8
+ 61 2756
+ 54 2996
+ 3461 3462
= 3463 372
imp 3460 3464
imp 848 3465
all 3466
all 3467
+ 3331 113
= 3469 8
+ 61 3331
+ 3471 871
= 3472 372
imp 3470 3473
imp 848 3474
all 3475
all 3476
all 3477
spec 887 1071 900
spec 3478 1553 3479
spec 3468 57 3480
spec 3458 1553 3481
spec 3449 113 3482
mp 814 3483 906
+ 1070 1552
= 3485 1552
+ 1082 1564
= 3487 1564
+ 1128 1610
= 3489 1610
imp 3488 3490
imp 1143 3491
+ 2409 2976
= 3493 8
+ 2895 3179
= 3495 1150
imp 3494 3496
imp 1143 3497
all 3498
+ 2430 2995
= 3500 8
+ 2901 3188
= 3502 372
imp 3501 3503
imp 1155 3504
all 3505
all 3506
+ 3330 113
= 3508 8
+ 54 3330
+ 3510 871
= 3511 372
imp 3509 3512
imp 1155 3513
all 3514
all 3515
all 3516
spec 1176 1070 1177
spec 3517 1552 3518
spec 3507 1 3519
spec 3499 1552 3520
spec 3492 128 3521
mp 1143 3522 1183
+ 1144 959
= 3524 959
imp 955 3525
imp 955 3526
= 3524 843
imp 1149 3528
imp 955 3529
all 3530
= 3524 372
imp 1149 3532
imp 968 3533
all 3534
all 3535
spec 1998 57 1999
spec 3536 57 3537
spec 3531 57 3538
spec 3527 237 3539
mp 955 3540 1010
mp 955 3541 1010
mp 3486 3523 3542
mp 3442 3484 3543
mp 3397 3440 3544
mp 3352 3395 3545
mp 3283 3350 3546
= 2244 3280
= 345 3276
+ 806 3286
= 365 3550
= 2287 0
+ 3550 0
= 2288 3553
imp 3552 3554
imp 3551 3555
= 2309 8
= 2310 0
= 2311 11
imp 3558 3559
imp 3557 3560
all 3561
= 363 8
+ 363 20
= 3564 11
imp 281 3565
imp 3563 3566
all 3567
all 3568
spec 351 345 689
spec 3569 2244 3570
spec 3562 3276 3571
spec 3556 3280 3572
= 365 0
+ 355 3273
+ 806 3575
+ 54 3576
+ 797 2722
+ 806 3578
+ 54 3579
+ 3577 3580
+ 3576 3579
= 3582 3275
+ 815 3284
+ 355 3584
+ 818 2730
+ 355 3586
+ 3585 3587
= 3588 3286
+ 54 3585
+ 54 3587
+ 3590 3591
= 3592 3292
imp 3589 3593
imp 1143 3594
+ 832 3298
+ 815 3596
+ 835 2743
+ 815 3598
+ 3597 3599
= 3600 8
+ 54 3597
+ 54 3599
+ 3602 3603
= 3604 1150
imp 3601 3605
imp 1143 3606
all 3607
+ 849 3313
+ 832 3609
+ 852 2757
+ 832 3611
+ 3610 3612
= 3613 8
+ 54 3610
+ 54 3612
+ 3615 3616
= 3617 372
imp 3614 3618
imp 1155 3619
all 3620
all 3621
+ 865 3332
+ 849 3623
+ 3624 113
= 3625 8
+ 54 3624
+ 3627 871
= 3628 372
imp 3626 3629
imp 1155 3630
all 3631
all 3632
all 3633
spec 1176 3576 1177
spec 3634 3579 3635
spec 3622 1 3636
spec 3608 3275 3637
spec 3595 0 3638
mp 1143 3639 1183
+ 3575 3578
= 3641 3274
+ 3584 3586
= 3643 3285
+ 54 3584
+ 54 3586
+ 3645 3646
= 3647 3355
imp 3644 3648
imp 1143 3649
+ 3596 3598
= 3651 8
+ 54 3596
+ 54 3598
+ 3653 3654
= 3655 1150
imp 3652 3656
imp 1143 3657
all 3658
+ 3609 3611
= 3660 8
+ 54 3609
+ 54 3611
+ 3662 3663
= 3664 372
imp 3661 3665
imp 1155 3666
all 3667
all 3668
+ 3623 113
= 3670 8
+ 54 3623
+ 3672 871
= 3673 372
imp 3671 3674
imp 1155 3675
all 3676
all 3677
all 3678
spec 1176 3575 1177
spec 3679 3578 3680
spec 3669 1 3681
spec 3659 3274 3682
spec 3650 8 3683
mp 1143 3684 1183
+ 3273 2722
= 3686 3273
+ 3284 2730
= 3688 3284
+ 54 3284
+ 61 2730
+ 3690 3691
= 3692 3400
imp 3689 3693
imp 955 3694
+ 3298 2743
= 3696 8
+ 54 3298
+ 61 2743
+ 3698 3699
= 3700 843
imp 3697 3701
imp 955 3702
all 3703
+ 3313 2757
= 3705 8
+ 54 3313
+ 61 2757
+ 3707 3708
= 3709 372
imp 3706 3710
imp 968 3711
all 3712
all 3713
+ 54 3332
+ 3715 976
= 3716 372
imp 3426 3717
imp 968 3718
all 3719
all 3720
all 3721
spec 992 3273 1004
spec 3722 2722 3723
spec 3714 57 3724
spec 3704 3273 3725
spec 3695 20 3726
mp 955 3727 1010
+ 1071 1071
= 3729 1071
+ 1083 1083
= 3731 1083
+ 1086 1929
= 3733 1086
imp 3732 3734
imp 814 3735
+ 2742 2742
= 3737 8
+ 3452 2871
= 3739 843
imp 3738 3740
imp 814 3741
all 3742
+ 2756 2756
= 3744 8
+ 3461 2879
= 3746 372
imp 3745 3747
imp 848 3748
all 3749
all 3750
spec 3478 1071 3479
spec 3751 57 3752
spec 3743 1071 3753
spec 3736 113 3754
mp 814 3755 906
+ 1070 1070
= 3757 1070
+ 1082 1082
= 3759 1082
+ 1128 1128
= 3761 1128
imp 3760 3762
imp 1143 3763
+ 2409 2409
= 3765 8
+ 2895 2895
= 3767 1150
imp 3766 3768
imp 1143 3769
all 3770
+ 2430 2430
= 3772 8
+ 2901 2901
= 3774 372
imp 3773 3775
imp 1155 3776
all 3777
all 3778
spec 3517 1070 3518
spec 3779 1 3780
spec 3771 1070 3781
spec 3764 128 3782
mp 1143 3783 1183
+ 1144 1144
= 3785 1144
imp 1143 3786
imp 1143 3787
= 3785 1150
imp 1852 3789
imp 1143 3790
all 3791
= 3785 372
imp 1852 3793
imp 1155 3794
all 3795
all 3796
spec 1168 1 1178
spec 3797 1 3798
spec 3792 1 3799
spec 3788 237 3800
mp 1143 3801 1183
mp 1143 3802 1183
mp 3758 3784 3803
mp 3730 3756 3804
mp 3687 3728 3805
mp 3642 3685 3806
mp 3583 3640 3807
= 20 3580
= 113 3577
+ 806 3585
= 128 3811
+ 3811 0
= 365 3813
imp 632 3814
imp 3812 3815
= 237 8
= 2309 11
imp 1024 3818
imp 3817 3819
all 3820
= 362 8
+ 362 20
= 3823 11
imp 281 3824
imp 3822 3825
all 3826
all 3827
spec 351 113 689
spec 3828 20 3829
spec 3821 3577 3830
spec 3816 3580 3831
= 0 3811
= 3811 0
spec 6 113 689
+ 1 3576
+ 1 3585
= 3837 5
= 3585 0
+ 1 3575
+ 1 3584
= 3841 5
= 3584 0
+ 1 3273
+ 1 3284
= 3845 5
= 3284 0
+ 113 1
add0 113
law 3849
+ 113 1071
+ 128 1083
= 3852 129
= 1083 0
+ 1 1070
+ 1 1082
= 3856 5
= 1082 0
= 1082 2
spec 55 237 689
refl 1070
law 3861
subst 3859 849 1 3860 3862
subst 3858 1142 1 1215 3863
refl 3855
law 3865
subst 3857 1070 1 3864 3866
+ 0 1082
= 1083 3868
spec 55 128 689
refl 1071
law 3871
subst 3869 832 1 3870 3872
subst 3854 3855 1142 3867 3873
subst 3854 1142 1 1215 3874
refl 3851
law 3876
subst 3853 1071 1 3875 3877
+ 0 1083
= 3284 3879
spec 62 113 689
refl 3273
law 3882
subst 3880 818 113 3881 3883
subst 3847 3851 3848 3878 3884
subst 3847 3848 113 3850 3885
refl 3844
law 3887
subst 3846 3273 113 3886 3888
+ 0 3284
= 3584 3890
refl 3575
law 3892
subst 3891 355 1 1221 3893
subst 3843 3844 727 3889 3894
subst 3843 727 113 3835 3895
refl 3840
law 3897
subst 3842 3575 113 3896 3898
+ 0 3584
= 3585 3900
refl 3576
law 3902
subst 3901 806 1 1231 3903
subst 3839 3840 727 3899 3904
subst 3839 727 113 3835 3905
refl 3836
law 3907
subst 3838 3576 113 3906 3908
+ 0 3585
= 3811 3910
refl 3577
law 3912
subst 3911 54 1 1468 3913
subst 3834 3836 727 3909 3914
subst 3834 727 113 3835 3915
subst 3833 3577 113 3916 3913
mp 3810 3832 3917
+ 806 3587
= 0 3919
= 3919 0
+ 1 3579
+ 1 3587
= 3923 5
= 3587 0
+ 1 3578
+ 1 3586
= 3927 5
= 3586 0
+ 20 2722
+ 113 2730
= 3931 114
= 2730 0
+ 1 1071
+ 1 1083
= 3935 5
refl 3934
law 3937
subst 3936 1071 1 3875 3938
= 2730 3879
spec 55 113 689
refl 2722
law 3942
subst 3940 815 1 3941 3943
subst 3933 3934 1142 3939 3944
subst 3933 1142 1 1215 3945
refl 3930
law 3947
subst 3932 2722 1 3946 3948
+ 0 2730
= 3586 3950
refl 3578
law 3952
subst 3951 797 20 1498 3953
subst 3929 3930 1494 3949 3954
subst 3929 1494 20 1496 3955
refl 3926
law 3957
subst 3928 3578 20 3956 3958
+ 0 3586
= 3587 3960
refl 3579
law 3962
subst 3961 806 1 1231 3963
subst 3925 3926 735 3959 3964
subst 3925 735 20 1485 3965
refl 3922
law 3967
subst 3924 3579 20 3966 3968
+ 0 3587
= 3919 3970
refl 3580
law 3972
subst 3971 54 1 1468 3973
subst 3921 3922 735 3969 3974
subst 3921 735 20 1485 3975
subst 3920 3580 20 3976 3973
mp 3809 3918 3977
subst 3574 3581 3276 3808 3978
mp 3549 3573 3979
+ 54 3279
+ 806 2723
+ 61 3982
+ 3981 3983
+ 3279 3982
= 3985 3279
+ 355 2731
+ 3289 3987
= 3988 3289
+ 54 3289
+ 61 3987
+ 3990 3991
= 3992 3293
imp 3989 3993
imp 955 3994
+ 815 2744
+ 3303 3996
= 3997 8
+ 54 3303
+ 61 3996
+ 3999 4000
= 4001 843
imp 3998 4002
imp 955 4003
all 4004
+ 832 2758
+ 3318 4006
= 4007 8
+ 54 3318
+ 61 4006
+ 4009 4010
= 4011 372
imp 4008 4012
imp 968 4013
all 4014
all 4015
+ 2408 3016
+ 865 4017
+ 849 4018
+ 4019 113
= 4020 8
+ 54 4019
+ 4022 976
= 4023 372
imp 4021 4024
imp 968 4025
all 4026
all 4027
all 4028
spec 992 3279 1004
spec 4029 3982 4030
spec 4016 57 4031
spec 4005 3279 4032
spec 3995 0 4033
mp 955 4034 1010
+ 3278 2723
= 4036 3278
+ 3288 2731
= 4038 3288
+ 54 2731
+ 3356 4040
= 4041 3356
imp 4039 4042
imp 1143 4043
+ 3302 2744
= 4045 8
+ 54 2744
+ 3364 4047
= 4048 1150
imp 4046 4049
imp 1143 4050
all 4051
+ 3317 2758
= 4053 8
+ 54 2758
+ 3373 4055
= 4056 372
imp 4054 4057
imp 1155 4058
all 4059
all 4060
+ 4018 113
= 4062 8
+ 54 4018
+ 4064 871
= 4065 372
imp 4063 4066
imp 1155 4067
all 4068
all 4069
all 4070
spec 1176 3278 1177
spec 4071 2723 4072
spec 4061 1 4073
spec 4052 3278 4074
spec 4044 8 4075
mp 1143 4076 1183
+ 3277 2722
= 4078 3277
+ 3287 2730
= 4080 3287
+ 3401 2834
= 4082 3401
imp 4081 4083
imp 1143 4084
+ 3301 2743
= 4086 8
+ 3409 2841
= 4088 1150
imp 4087 4089
imp 1143 4090
all 4091
+ 3316 2757
= 4093 8
+ 3418 2849
= 4095 372
imp 4094 4096
imp 1155 4097
all 4098
all 4099
+ 4017 113
= 4101 8
+ 54 4017
+ 4103 871
= 4104 372
imp 4102 4105
imp 1155 4106
all 4107
all 4108
all 4109
spec 1176 3277 1177
spec 4110 2722 4111
spec 4100 1 4112
spec 4092 3277 4113
spec 4085 20 4114
mp 1143 4115 1183
+ 1553 1071
= 4117 1553
+ 1565 1083
= 4119 1565
+ 3445 1929
= 4121 3445
imp 4120 4122
imp 1143 4123
+ 2977 2742
= 4125 8
+ 3453 2871
= 4127 1150
imp 4126 4128
imp 1143 4129
all 4130
+ 2996 2756
= 4132 8
+ 3462 2879
= 4134 372
imp 4133 4135
imp 1155 4136
all 4137
all 4138
+ 54 3016
+ 4140 871
= 4141 372
imp 3154 4142
imp 1155 4143
all 4144
all 4145
all 4146
spec 1176 1553 1177
spec 4147 1071 4148
spec 4139 1 4149
spec 4131 1553 4150
spec 4124 113 4151
mp 1143 4152 1183
= 1599 1552
+ 1564 1082
= 4155 1564
+ 1610 1128
= 4157 1610
imp 4156 4158
imp 1143 4159
+ 2976 2409
= 4161 8
+ 3179 2895
= 4163 1150
imp 4162 4164
imp 1143 4165
all 4166
+ 2995 2430
= 4168 8
+ 3188 2901
= 4170 372
imp 4169 4171
imp 1155 4172
all 4173
all 4174
spec 3205 1070 3206
spec 4175 1 4176
spec 4167 1552 4177
spec 4160 128 4178
mp 1143 4179 1183
spec 1627 237 1647
mp 814 4181 906
mp 814 4182 906
mp 4154 4180 4183
mp 4118 4153 4184
mp 4079 4116 4185
mp 4037 4077 4186
mp 3986 4035 4187
= 0 3983
= 2242 3981
+ 806 3289
= 2270 4191
+ 4191 0
= 2287 4193
imp 105 4194
imp 4192 4195
= 2301 8
= 2310 11
imp 281 4198
imp 4197 4199
all 4200
= 564 8
= 578 11
imp 281 4203
imp 4202 4204
all 4205
all 4206
spec 351 2242 689
spec 4207 0 4208
spec 4201 3981 4209
spec 4196 3983 4210
= 2270 0
+ 815 854
+ 355 4213
+ 806 4214
+ 54 4215
+ 4216 2958
+ 4215 2957
= 4218 3279
+ 832 1792
+ 815 4220
+ 355 4221
+ 4222 2967
= 4223 3289
+ 54 4222
+ 4225 2971
= 4226 3990
imp 4224 4227
imp 1143 4228
+ 2402 1
+ 865 4230
+ 849 4231
+ 832 4232
+ 815 4233
+ 4234 2985
= 4235 8
+ 54 4234
+ 4237 2989
= 4238 1150
imp 4236 4239
imp 1143 4240
all 4241
+ 2423 1
+ 2408 4243
+ 865 4244
+ 849 4245
+ 832 4246
+ 4247 3004
= 4248 8
+ 54 4247
+ 4250 3008
= 4251 372
imp 4249 4252
imp 1155 4253
all 4254
all 4255
+ 2445 1
+ 2429 4257
+ 2408 4258
+ 865 4259
+ 849 4260
+ 4261 113
= 4262 8
+ 54 4261
+ 4264 871
= 4265 372
imp 4263 4266
imp 1155 4267
all 4268
all 4269
all 4270
spec 1176 4215 1177
spec 4271 2957 4272
spec 4256 1 4273
spec 4242 3279 4274
spec 4229 0 4275
mp 1143 4276 1183
+ 4214 2956
= 4278 3278
+ 4221 2966
= 4280 3288
+ 54 4221
+ 4282 3041
= 4283 3356
imp 4281 4284
imp 1143 4285
+ 4233 2984
= 4287 8
+ 54 4233
+ 4289 3049
= 4290 1150
imp 4288 4291
imp 1143 4292
all 4293
+ 4246 3003
= 4295 8
+ 54 4246
+ 4297 3058
= 4298 372
imp 4296 4299
imp 1155 4300
all 4301
all 4302
+ 4260 113
= 4304 8
+ 54 4260
+ 4306 871
= 4307 372
imp 4305 4308
imp 1155 4309
all 4310
all 4311
all 4312
spec 1176 4214 1177
spec 4313 2956 4314
spec 4303 1 4315
spec 4294 3278 4316
spec 4286 8 4317
mp 1143 4318 1183
+ 4213 2955
= 4320 3277
+ 4220 2965
= 4322 3287
+ 54 4220
+ 4324 3086
= 4325 3401
imp 4323 4326
imp 1143 4327
+ 4232 2983
= 4329 8
+ 54 4232
+ 4331 3094
= 4332 1150
imp 4330 4333
imp 1143 4334
all 4335
+ 4245 3002
= 4337 8
+ 54 4245
+ 4339 3103
= 4340 372
imp 4338 4341
imp 1155 4342
all 4343
all 4344
+ 4259 113
= 4346 8
+ 54 4259
+ 4348 871
= 4349 372
imp 4347 4350
imp 1155 4351
all 4352
all 4353
all 4354
spec 1176 4213 1177
spec 4355 2955 4356
spec 4345 1 4357
spec 4336 3277 4358
spec 4328 20 4359
mp 1143 4360 1183
+ 854 1281
= 4362 1553
+ 1792 1293
= 4364 1565
+ 1795 1296
= 4366 3445
imp 4365 4367
imp 1143 4368
+ 4231 2982
= 4370 8
+ 54 4231
+ 4372 3137
= 4373 1150
imp 4371 4374
imp 1143 4375
all 4376
+ 4244 3001
= 4378 8
+ 54 4244
+ 4380 3146
= 4381 372
imp 4379 4382
imp 1155 4383
all 4384
all 4385
+ 4258 113
= 4387 8
+ 54 4258
+ 4389 871
= 4390 372
imp 4388 4391
imp 1155 4392
all 4393
all 4394
all 4395
spec 1176 854 1177
spec 4396 1281 4397
spec 4386 1 4398
spec 4377 1553 4399
spec 4369 113 4400
mp 1143 4401 1183
+ 853 850
= 4403 1552
+ 1791 866
= 4405 1564
+ 1834 1339
= 4407 1610
imp 4406 4408
imp 1143 4409
+ 4230 2981
= 4411 8
+ 54 4230
+ 4413 3180
= 4414 1150
imp 4412 4415
imp 1143 4416
all 4417
+ 4243 3000
= 4419 8
+ 54 4243
+ 4421 3189
= 4422 372
imp 4420 4423
imp 1155 4424
all 4425
all 4426
+ 4257 113
= 4428 8
+ 54 4257
+ 4430 871
= 4431 372
imp 4429 4432
imp 1155 4433
all 4434
all 4435
all 4436
spec 1176 853 1177
spec 4437 850 4438
spec 4427 1 4439
spec 4418 1552 4440
spec 4410 128 4441
mp 1143 4442 1183
+ 957 956
= 4444 959
imp 955 4445
imp 814 4446
= 4444 843
imp 1149 4448
imp 814 4449
all 4450
= 4444 372
imp 1149 4452
imp 848 4453
all 4454
all 4455
spec 1868 57 1869
spec 4456 57 4457
spec 4451 57 4458
spec 4447 237 4459
mp 814 4460 906
mp 955 4461 1010
mp 4404 4443 4462
mp 4363 4402 4463
mp 4321 4361 4464
mp 4279 4319 4465
mp 4219 4277 4466
= 237 4216
+ 806 4222
= 362 4469
+ 4469 0
= 2270 4471
imp 1405 4472
imp 4470 4473
= 539 8
= 2301 11
imp 1405 4476
imp 4475 4477
all 4478
= 563 8
+ 563 20
= 4481 11
imp 281 4482
imp 4480 4483
all 4484
all 4485
spec 351 237 689
spec 4486 57 4487
spec 4479 4216 4488
spec 4474 2958 4489
= 0 4469
= 4469 0
spec 6 237 689
+ 1 4215
+ 1 4222
= 4495 5
= 4222 0
+ 1 4214
+ 1 4221
= 4499 5
= 4221 0
+ 1 4213
+ 1 4220
= 4503 5
= 4220 0
+ 1 854
+ 1 1792
= 4507 5
= 1792 0
+ 1 853
+ 1 1791
= 4511 5
= 1791 0
+ 237 1
add0 237
law 4515
= 1791 2
spec 62 237 689
refl 853
law 4519
subst 4517 852 237 4518 4520
subst 4513 4514 237 4516 4521
refl 4510
law 4523
subst 4512 853 237 4522 4524
+ 0 1791
= 1792 4526
refl 854
law 4528
subst 4527 832 1 3870 4529
subst 4509 4510 770 4525 4530
subst 4509 770 237 4493 4531
refl 4506
law 4533
subst 4508 854 237 4532 4534
+ 0 1792
= 4220 4536
refl 4213
law 4538
subst 4537 815 1 3941 4539
subst 4505 4506 770 4535 4540
subst 4505 770 237 4493 4541
refl 4502
law 4543
subst 4504 4213 237 4542 4544
+ 0 4220
= 4221 4546
refl 4214
law 4548
subst 4547 355 1 1221 4549
subst 4501 4502 770 4545 4550
subst 4501 770 237 4493 4551
refl 4498
law 4553
subst 4500 4214 237 4552 4554
+ 0 4221
= 4222 4556
refl 4215
law 4558
subst 4557 806 1 1231 4559
subst 4497 4498 770 4555 4560
subst 4497 770 237 4493 4561
refl 4494
law 4563
subst 4496 4215 237 4562 4564
+ 0 4222
= 4469 4566
refl 4216
law 4568
subst 4567 54 1 1468 4569
subst 4492 4494 770 4565 4570
subst 4492 770 237 4493 4571
subst 4491 4216 237 4572 4569
mp 4468 4490 4573
= 57 2957
spec 1408 2957 1410
= 57 2956
spec 1414 2956 1420
= 57 2955
spec 1424 2955 1430
= 57 1281
= 57 1425
imp 1405 4582
+ 849 0
= 8 4584
imp 105 4585
all 4586
spec 360 113 689
spec 4587 57 4588
spec 4583 1281 4589
= 57 850
= 57 4584
imp 1405 4592
+ 865 0
= 8 4594
imp 105 4595
all 4596
spec 360 128 689
spec 4597 57 4598
spec 4593 850 4599
= 57 4594
imp 1405 4601
+ 2408 0
= 8 4603
imp 105 4604
all 4605
spec 360 237 689
spec 4606 57 4607
spec 4602 57 4608
mp 1422 4609 1433
mp 4591 4600 4610
mp 4581 4590 4611
mp 4579 4580 4612
mp 4577 4578 4613
mp 4575 4576 4614
mp 3248 4574 4615
subst 4212 4217 3981 4467 4616
mp 4190 4211 4617
+ 796 3987
= 0 4619
= 4619 0
+ 0 3982
+ 8 3987
= 4623 11
= 3987 0
+ 1 2723
+ 1 2731
= 4627 5
= 2731 0
+ 1 2722
+ 1 2730
= 4631 5
refl 4630
law 4633
subst 4632 2722 1 3946 4634
= 2731 3950
refl 2723
law 4637
subst 4636 355 1 1221 4638
subst 4629 4630 1142 4635 4639
subst 4629 1142 1 1215 4640
refl 4626
law 4642
subst 4628 2723 1 4641 4643
+ 0 2731
= 3987 4645
refl 3982
law 4647
subst 4646 806 1 1231 4648
subst 4625 4626 1142 4644 4649
subst 4625 1142 1 1215 4650
refl 4622
law 4652
subst 4624 3982 1 4651 4653
+ 0 3987
= 4619 4655
refl 3983
law 4657
subst 4656 61 0 1242 4658
subst 4621 4622 2 4654 4659
subst 4621 2 0 1209 4660
subst 4620 3983 0 4661 4658
mp 4189 4618 4662
subst 3552 3984 3280 4188 4663
mp 3548 3980 4664
subst 3272 3281 2954 3547 4665
mp 3249 3271 4666
mp 3248 4667 4615
subst 2950 2959 2721 3247 4668
mp 2927 2949 4669
+ 806 2732
= 0 4671
= 4671 0
+ 1 2724
+ 1 2732
= 4675 5
= 2732 0
+ 8 2723
+ 20 2731
= 4679 28
refl 4678
law 4681
subst 4680 2723 1 4641 4682
= 2732 4645
refl 2724
law 4685
subst 4684 796 8 1457 4686
subst 4677 4678 1447 4683 4687
subst 4677 1447 8 1449 4688
refl 4674
law 4690
subst 4676 2724 8 4689 4691
+ 0 2732
= 4671 4693
refl 2725
law 4695
subst 4694 54 1 1468 4696
subst 4673 4674 1441 4692 4697
subst 4673 1441 8 1442 4698
subst 4672 2725 8 4699 4696
mp 2926 4670 4700
subst 2719 2726 2372 2925 4701
mp 2691 2718 4702
+ 806 2388
= 0 4704
= 4704 0
spec 6 128 689
+ 1 2375
+ 1 2388
= 4709 5
= 2388 0
+ 1 2374
+ 1 2387
= 4713 5
= 2387 0
+ 1 2373
+ 1 2386
= 4717 5
= 2386 0
+ 1 1282
+ 1 2385
= 4721 5
= 2385 0
+ 128 1
add0 128
law 4725
+ 128 1070
+ 237 1082
= 4728 644
refl 4727
law 4730
subst 4729 1070 1 3864 4731
= 2385 3868
spec 62 128 689
refl 1282
law 4735
subst 4733 835 128 4734 4736
subst 4723 4727 4724 4732 4737
subst 4723 4724 128 4726 4738
refl 4720
law 4740
subst 4722 1282 128 4739 4741
+ 0 2385
= 2386 4743
refl 2373
law 4745
subst 4744 815 1 3941 4746
subst 4719 4720 749 4742 4747
subst 4719 749 128 4707 4748
refl 4716
law 4750
subst 4718 2373 128 4749 4751
+ 0 2386
= 2387 4753
refl 2374
law 4755
subst 4754 355 1 1221 4756
subst 4715 4716 749 4752 4757
subst 4715 749 128 4707 4758
refl 4712
law 4760
subst 4714 2374 128 4759 4761
+ 0 2387
= 2388 4763
refl 2375
law 4765
subst 4764 806 1 1231 4766
subst 4711 4712 749 4762 4767
subst 4711 749 128 4707 4768
refl 4708
law 4770
subst 4710 2375 128 4769 4771
+ 0 2388
= 4704 4773
refl 2376
law 4775
subst 4774 54 1 1468 4776
subst 4706 4708 749 4772 4777
subst 4706 749 128 4707 4778
subst 4705 2376 128 4779 4776
mp 2690 4703 4780
subst 2367 2377 2365 2689 4781
refl 2350
law 4783
subst 2366 2350 2365 4782 4784
+ 54 3982
+ 2365 4786
+ 2364 3982
= 4788 2364
+ 2393 3987
= 4790 2393
+ 54 3987
+ 2398 4792
= 4793 2398
imp 4791 4794
imp 814 4795
+ 1563 2403
+ 852 4797
+ 835 4798
+ 818 4799
+ 4800 3996
= 4801 8
+ 61 4800
+ 54 3996
+ 4803 4804
= 4805 843
imp 4802 4806
imp 814 4807
all 4808
+ 2402 2424
+ 1563 4810
+ 852 4811
+ 835 4812
+ 4813 4006
= 4814 8
+ 61 4813
+ 54 4006
+ 4816 4817
= 4818 372
imp 4815 4819
imp 848 4820
all 4821
all 4822
+ 2423 2446
+ 2402 4824
+ 1563 4825
+ 852 4826
+ 4827 113
= 4828 8
+ 61 4827
+ 4830 871
= 4831 372
imp 4829 4832
imp 848 4833
all 4834
all 4835
all 4836
spec 887 2364 900
spec 4837 3982 4838
spec 4823 57 4839
spec 4809 2364 4840
spec 4796 0 4841
mp 814 4842 906
+ 2363 2723
= 4844 2363
+ 2392 2731
= 4846 2392
+ 2474 4040
= 4848 2474
imp 4847 4849
imp 814 4850
+ 4799 2744
= 4852 8
+ 61 4799
+ 4854 4047
= 4855 843
imp 4853 4856
imp 814 4857
all 4858
+ 4812 2758
= 4860 8
+ 61 4812
+ 4862 4055
= 4863 372
imp 4861 4864
imp 848 4865
all 4866
all 4867
+ 4826 113
= 4869 8
+ 61 4826
+ 4871 871
= 4872 372
imp 4870 4873
imp 848 4874
all 4875
all 4876
all 4877
spec 887 2363 900
spec 4878 2723 4879
spec 4868 57 4880
spec 4859 2363 4881
spec 4851 8 4882
mp 814 4883 906
+ 2362 2722
= 4885 2362
+ 2391 2730
= 4887 2391
+ 2520 2834
= 4889 2520
imp 4888 4890
imp 814 4891
+ 4798 2743
= 4893 8
+ 61 4798
+ 4895 2841
= 4896 843
imp 4894 4897
imp 814 4898
all 4899
+ 4811 2757
= 4901 8
+ 61 4811
+ 4903 2849
= 4904 372
imp 4902 4905
imp 848 4906
all 4907
all 4908
+ 4825 113
= 4910 8
+ 61 4825
+ 4912 871
= 4913 372
imp 4911 4914
imp 848 4915
all 4916
all 4917
all 4918
spec 887 2362 900
spec 4919 2722 4920
spec 4909 57 4921
spec 4900 2362 4922
spec 4892 20 4923
mp 814 4924 906
+ 2361 1071
= 4926 2361
+ 2390 1083
= 4928 2390
+ 2566 1929
= 4930 2566
imp 4929 4931
imp 814 4932
+ 4797 2742
= 4934 8
+ 61 4797
+ 4936 2871
= 4937 843
imp 4935 4938
imp 814 4939
all 4940
+ 4810 2756
= 4942 8
+ 61 4810
+ 4944 2879
= 4945 372
imp 4943 4946
imp 848 4947
all 4948
all 4949
+ 4824 113
= 4951 8
+ 61 4824
+ 4953 871
= 4954 372
imp 4952 4955
imp 848 4956
all 4957
all 4958
all 4959
spec 887 2361 900
spec 4960 1071 4961
spec 4950 57 4962
spec 4941 2361 4963
spec 4933 113 4964
mp 814 4965 906
+ 2612 1128
= 4967 2612
imp 2608 4968
imp 814 4969
+ 61 2403
+ 4971 2895
= 4972 843
imp 2617 4973
imp 814 4974
all 4975
+ 61 2424
+ 4977 2901
= 4978 372
imp 2626 4979
imp 848 4980
all 4981
all 4982
+ 61 2446
+ 4984 871
= 4985 372
imp 2636 4986
imp 848 4987
all 4988
all 4989
all 4990
spec 887 2360 900
spec 4991 1070 4992
spec 4983 57 4993
spec 4976 2360 4994
spec 4970 128 4995
mp 814 4996 906
mp 2606 4997 2684
mp 4927 4966 4998
mp 4886 4925 4999
mp 4845 4884 5000
mp 4789 4843 5001
= 1 4786
= 2351 2365
+ 796 2393
= 2276 5005
+ 5005 0
= 2358 5007
imp 2030 5008
imp 5006 5009
= 2307 8
+ 2307 1
= 5012 11
imp 2030 5013
imp 5011 5014
all 5015
= 2334 8
+ 2334 20
= 5018 11
imp 281 5019
imp 5017 5020
all 5021
all 5022
spec 351 2351 689
spec 5023 1 5024
spec 5016 2365 5025
spec 5010 4786 5026
= 2276 0
+ 57 2285
+ 57 2275
= 5030 0
+ 835 1552
+ 818 5032
+ 797 5033
+ 796 5034
+ 61 5035
+ 2958 5036
+ 2957 5035
= 5038 2364
+ 852 1564
+ 835 5040
+ 818 5041
+ 797 5042
+ 2967 5043
= 5044 2393
+ 61 5043
+ 2971 5046
= 5047 2398
imp 5045 5048
imp 955 5049
+ 1563 2976
+ 852 5051
+ 835 5052
+ 818 5053
+ 2985 5054
= 5055 8
+ 61 5054
+ 2989 5057
= 5058 843
imp 5056 5059
imp 955 5060
all 5061
+ 2402 2995
+ 1563 5063
+ 852 5064
+ 835 5065
+ 3004 5066
= 5067 8
+ 61 5066
+ 3008 5069
= 5070 372
imp 5068 5071
imp 968 5072
all 5073
all 5074
+ 3329 57
+ 2429 5076
+ 2408 5077
+ 865 5078
+ 849 5079
+ 5080 113
= 5081 8
+ 54 5080
+ 5083 976
= 5084 372
imp 5082 5085
imp 968 5086
all 5087
all 5088
all 5089
spec 992 2957 1004
spec 5090 5035 5091
spec 5075 57 5092
spec 5062 2364 5093
spec 5050 0 5094
mp 955 5095 1010
+ 2956 5034
= 5097 2363
+ 2966 5042
= 5099 2392
+ 61 5042
+ 3041 5101
= 5102 2474
imp 5100 5103
imp 955 5104
+ 2984 5053
= 5106 8
+ 61 5053
+ 3049 5108
= 5109 843
imp 5107 5110
imp 955 5111
all 5112
+ 3003 5065
= 5114 8
+ 61 5065
+ 3058 5116
= 5117 372
imp 5115 5118
imp 968 5119
all 5120
all 5121
+ 5079 113
= 5123 8
+ 54 5079
+ 5125 976
= 5126 372
imp 5124 5127
imp 968 5128
all 5129
all 5130
all 5131
spec 992 2956 1004
spec 5132 5034 5133
spec 5122 57 5134
spec 5113 2363 5135
spec 5105 8 5136
mp 955 5137 1010
+ 2955 5033
= 5139 2362
+ 2965 5041
= 5141 2391
+ 61 5041
+ 3086 5143
= 5144 2520
imp 5142 5145
imp 955 5146
+ 2983 5052
= 5148 8
+ 61 5052
+ 3094 5150
= 5151 843
imp 5149 5152
imp 955 5153
all 5154
+ 3002 5064
= 5156 8
+ 61 5064
+ 3103 5158
= 5159 372
imp 5157 5160
imp 968 5161
all 5162
all 5163
+ 5078 113
= 5165 8
+ 54 5078
+ 5167 976
= 5168 372
imp 5166 5169
imp 968 5170
all 5171
all 5172
all 5173
spec 992 2955 1004
spec 5174 5033 5175
spec 5164 57 5176
spec 5155 2362 5177
spec 5147 20 5178
mp 955 5179 1010
+ 1281 5032
= 5181 2361
+ 1293 5040
= 5183 2390
+ 61 5040
+ 1296 5185
= 5186 2566
imp 5184 5187
imp 955 5188
+ 2982 5051
= 5190 8
+ 61 5051
+ 3137 5192
= 5193 843
imp 5191 5194
imp 955 5195
all 5196
+ 3001 5063
= 5198 8
+ 61 5063
+ 3146 5200
= 5201 372
imp 5199 5202
imp 968 5203
all 5204
all 5205
+ 5077 113
= 5207 8
+ 54 5077
+ 5209 976
= 5210 372
imp 5208 5211
imp 968 5212
all 5213
all 5214
all 5215
spec 992 1281 1004
spec 5216 5032 5217
spec 5206 57 5218
spec 5197 2361 5219
spec 5189 113 5220
mp 955 5221 1010
+ 850 1552
= 5223 2360
+ 866 1564
= 5225 2380
+ 61 1564
+ 1339 5227
= 5228 2612
imp 5226 5229
imp 955 5230
+ 2981 2976
= 5232 8
+ 61 2976
+ 3180 5234
= 5235 843
imp 5233 5236
imp 955 5237
all 5238
+ 3000 2995
= 5240 8
+ 61 2995
+ 3189 5242
= 5243 372
imp 5241 5244
imp 968 5245
all 5246
all 5247
+ 5076 113
= 5249 8
+ 54 5076
+ 5251 976
= 5252 372
imp 5250 5253
imp 968 5254
all 5255
all 5256
all 5257
spec 992 850 1004
spec 5258 1552 5259
spec 5248 57 5260
spec 5239 2360 5261
spec 5231 128 5262
mp 955 5263 1010
+ 956 959
= 5265 2653
imp 3213 5266
imp 955 5267
= 5265 843
imp 3218 5269
imp 955 5270
all 5271
= 5265 372
imp 3218 5273
imp 968 5274
all 5275
all 5276
spec 983 57 1005
spec 5277 57 5278
spec 5272 609 5279
spec 5268 237 5280
mp 955 5281 1010
mp 3213 5282 3241
mp 5224 5264 5283
mp 5182 5222 5284
mp 5140 5180 5285
mp 5098 5138 5286
mp 5039 5096 5287
= 2285 5036
+ 806 2967
= 57 5290
= 2275 0
+ 5290 0
= 5030 5293
imp 5292 5294
imp 5291 5295
= 2306 0
+ 57 2306
= 5298 11
imp 5297 5299
imp 1390 5300
all 5301
spec 1399 2285 1400
spec 5302 2958 5303
spec 5296 5036 5304
mp 3248 5305 4615
+ 806 5034
+ 61 5307
+ 5308 2725
+ 5307 2724
= 5310 5035
+ 355 5042
+ 5312 2732
= 5313 5043
+ 61 5312
+ 5315 2736
= 5316 5046
imp 5314 5317
imp 814 5318
+ 815 5053
+ 5320 2745
= 5321 8
+ 61 5320
+ 5323 2749
= 5324 843
imp 5322 5325
imp 814 5326
all 5327
+ 832 5065
+ 5329 2759
= 5330 8
+ 61 5329
+ 5332 2763
= 5333 372
imp 5331 5334
imp 848 5335
all 5336
all 5337
+ 2423 3015
+ 2402 5339
+ 1563 5340
+ 849 5341
+ 5342 113
= 5343 8
+ 61 5342
+ 5345 871
= 5346 372
imp 5344 5347
imp 848 5348
all 5349
all 5350
all 5351
spec 887 5307 900
spec 5352 2724 5353
spec 5338 57 5354
spec 5328 5035 5355
spec 5319 0 5356
mp 814 5357 906
+ 5034 2723
= 5359 5034
+ 5042 2731
= 5361 5042
+ 54 5042
+ 5363 2792
= 5364 5101
imp 5362 5365
imp 955 5366
+ 5053 2744
= 5368 8
+ 54 5053
+ 5370 2800
= 5371 843
imp 5369 5372
imp 955 5373
all 5374
+ 5065 2758
= 5376 8
+ 54 5065
+ 5378 2809
= 5379 372
imp 5377 5380
imp 968 5381
all 5382
all 5383
+ 5341 113
= 5385 8
+ 54 5341
+ 5387 976
= 5388 372
imp 5386 5389
imp 968 5390
all 5391
all 5392
all 5393
spec 992 5034 1004
spec 5394 2723 5395
spec 5384 57 5396
spec 5375 5034 5397
spec 5367 8 5398
mp 955 5399 1010
+ 5033 2722
= 5401 5033
+ 5041 2730
= 5403 5041
+ 5143 2834
= 5405 5143
imp 5404 5406
imp 814 5407
+ 5052 2743
= 5409 8
+ 5150 2841
= 5411 843
imp 5410 5412
imp 814 5413
all 5414
+ 5064 2757
= 5416 8
+ 5158 2849
= 5418 372
imp 5417 5419
imp 848 5420
all 5421
all 5422
+ 5340 113
= 5424 8
+ 61 5340
+ 5426 871
= 5427 372
imp 5425 5428
imp 848 5429
all 5430
all 5431
all 5432
spec 887 5033 900
spec 5433 2722 5434
spec 5423 57 5435
spec 5415 5033 5436
spec 5408 20 5437
mp 814 5438 906
+ 5032 1071
= 5440 5032
+ 5040 1083
= 5442 5040
+ 5185 1929
= 5444 5185
imp 5443 5445
imp 814 5446
+ 5051 2742
= 5448 8
+ 5192 2871
= 5450 843
imp 5449 5451
imp 814 5452
all 5453
+ 5063 2756
= 5455 8
+ 5200 2879
= 5457 372
imp 5456 5458
imp 848 5459
all 5460
all 5461
+ 5339 113
= 5463 8
+ 61 5339
+ 5465 871
= 5466 372
imp 5464 5467
imp 848 5468
all 5469
all 5470
all 5471
spec 887 5032 900
spec 5472 1071 5473
spec 5462 57 5474
spec 5454 5032 5475
spec 5447 113 5476
mp 814 5477 906
+ 5227 1128
= 5479 5227
imp 4156 5480
imp 814 5481
+ 5234 2895
= 5483 843
imp 4162 5484
imp 814 5485
all 5486
+ 5242 2901
= 5488 372
imp 4169 5489
imp 848 5490
all 5491
all 5492
+ 61 3015
+ 5494 871
= 5495 372
imp 3197 5496
imp 848 5497
all 5498
all 5499
all 5500
spec 887 1552 900
spec 5501 1070 5502
spec 5493 57 5503
spec 5487 1552 5504
spec 5482 128 5505
mp 814 5506 906
mp 4154 5507 4183
mp 5441 5478 5508
mp 5402 5439 5509
mp 5360 5400 5510
mp 5311 5358 5511
= 2284 5308
+ 796 5312
= 2274 5514
+ 5514 0
= 2275 5516
imp 281 5517
imp 5515 5518
= 2305 8
= 2306 11
imp 632 5521
imp 5520 5522
all 5523
= 2332 8
+ 2332 20
= 5526 11
imp 281 5527
imp 5525 5528
all 5529
all 5530
spec 351 2284 689
spec 5531 8 5532
spec 5524 5308 5533
spec 5519 2725 5534
= 2274 0
+ 54 5307
+ 5537 3983
+ 5307 3982
= 5539 5307
+ 5312 3987
= 5541 5312
+ 54 5312
+ 5543 3991
= 5544 5315
imp 5542 5545
imp 955 5546
+ 5320 3996
= 5548 8
+ 54 5320
+ 5550 4000
= 5551 843
imp 5549 5552
imp 955 5553
all 5554
+ 5329 4006
= 5556 8
+ 54 5329
+ 5558 4010
= 5559 372
imp 5557 5560
imp 968 5561
all 5562
all 5563
+ 54 5342
+ 5565 976
= 5566 372
imp 5344 5567
imp 968 5568
all 5569
all 5570
all 5571
spec 992 5307 1004
spec 5572 3982 5573
spec 5564 57 5574
spec 5555 5307 5575
spec 5547 0 5576
mp 955 5577 1010
+ 5363 4040
= 5579 5363
imp 5362 5580
imp 1143 5581
+ 5370 4047
= 5583 1150
imp 5369 5584
imp 1143 5585
all 5586
+ 5378 4055
= 5588 372
imp 5377 5589
imp 1155 5590
all 5591
all 5592
+ 5387 871
= 5594 372
imp 5386 5595
imp 1155 5596
all 5597
all 5598
all 5599
spec 1176 5034 1177
spec 5600 2723 5601
spec 5593 1 5602
spec 5587 5034 5603
spec 5582 8 5604
mp 1143 5605 1183
mp 5360 5606 5510
mp 5540 5578 5607
= 2283 5537
+ 806 5312
= 2273 5610
+ 5610 0
= 2274 5612
imp 105 5613
imp 5611 5614
= 2304 8
= 2305 11
imp 281 5617
imp 5616 5618
all 5619
= 2331 8
+ 2331 20
= 5622 11
imp 281 5623
imp 5621 5624
all 5625
all 5626
spec 351 2283 689
spec 5627 0 5628
spec 5620 5537 5629
spec 5615 3983 5630
= 2273 0
+ 815 5032
+ 797 5633
+ 806 5634
+ 54 5635
+ 5636 3577
+ 5635 3576
= 5638 5307
+ 832 5040
+ 818 5640
+ 355 5641
+ 5642 3585
= 5643 5312
+ 54 5642
+ 5645 3590
= 5646 5543
imp 5644 5647
imp 1143 5648
+ 849 5051
+ 835 5650
+ 815 5651
+ 5652 3597
= 5653 8
+ 54 5652
+ 5655 3602
= 5656 1150
imp 5654 5657
imp 1143 5658
all 5659
+ 865 5063
+ 852 5661
+ 832 5662
+ 5663 3610
= 5664 8
+ 54 5663
+ 5666 3615
= 5667 372
imp 5665 5668
imp 1155 5669
all 5670
all 5671
+ 2408 5339
+ 1563 5673
+ 849 5674
+ 5675 113
= 5676 8
+ 54 5675
+ 5678 871
= 5679 372
imp 5677 5680
imp 1155 5681
all 5682
all 5683
all 5684
spec 1176 5635 1177
spec 5685 3576 5686
spec 5672 1 5687
spec 5660 5307 5688
spec 5649 0 5689
mp 1143 5690 1183
+ 5634 3575
= 5692 5034
+ 5641 3584
= 5694 5042
+ 54 5641
+ 5696 3645
= 5697 5363
imp 5695 5698
imp 1143 5699
+ 5651 3596
= 5701 8
+ 54 5651
+ 5703 3653
= 5704 1150
imp 5702 5705
imp 1143 5706
all 5707
+ 5662 3609
= 5709 8
+ 54 5662
+ 5711 3662
= 5712 372
imp 5710 5713
imp 1155 5714
all 5715
all 5716
+ 5674 113
= 5718 8
+ 54 5674
+ 5720 871
= 5721 372
imp 5719 5722
imp 1155 5723
all 5724
all 5725
all 5726
spec 1176 5634 1177
spec 5727 3575 5728
spec 5717 1 5729
spec 5708 5034 5730
spec 5700 8 5731
mp 1143 5732 1183
+ 5633 3273
= 5734 5033
+ 5640 3284
= 5736 5041
+ 61 5640
+ 5738 3690
= 5739 5143
imp 5737 5740
imp 814 5741
+ 5650 3298
= 5743 8
+ 61 5650
+ 5745 3698
= 5746 843
imp 5744 5747
imp 814 5748
all 5749
+ 5661 3313
= 5751 8
+ 61 5661
+ 5753 3707
= 5754 372
imp 5752 5755
imp 848 5756
all 5757
all 5758
+ 5673 113
= 5760 8
+ 61 5673
+ 5762 871
= 5763 372
imp 5761 5764
imp 848 5765
all 5766
all 5767
all 5768
spec 887 5633 900
spec 5769 3273 5770
spec 5759 57 5771
spec 5750 5033 5772
spec 5742 20 5773
mp 814 5774 906
+ 54 5040
+ 5776 1086
= 5777 5185
imp 5443 5778
imp 955 5779
+ 54 5051
+ 5781 3452
= 5782 843
imp 5449 5783
imp 955 5784
all 5785
+ 54 5063
+ 5787 3461
= 5788 372
imp 5456 5789
imp 968 5790
all 5791
all 5792
+ 54 5339
+ 5794 976
= 5795 372
imp 5464 5796
imp 968 5797
all 5798
all 5799
all 5800
spec 992 5032 1004
spec 5801 1071 5802
spec 5793 57 5803
spec 5786 5032 5804
spec 5780 113 5805
mp 955 5806 1010
mp 5441 5807 5508
mp 5735 5775 5808
mp 5693 5733 5809
mp 5639 5691 5810
= 2282 5636
+ 806 5642
= 2272 5813
+ 5813 0
= 2273 5815
imp 1024 5816
imp 5814 5817
= 2303 8
= 2304 11
imp 2171 5820
imp 5819 5821
all 5822
= 2330 8
+ 2330 20
= 5825 11
imp 281 5826
imp 5824 5827
all 5828
all 5829
spec 351 2282 689
spec 5830 113 5831
spec 5823 5636 5832
spec 5818 3577 5833
= 2272 0
+ 797 2373
+ 806 5836
+ 54 5837
+ 3981 5838
+ 3279 5837
= 5840 5635
+ 818 2386
+ 355 5842
+ 3289 5843
= 5844 5642
+ 54 5843
+ 3990 5846
= 5847 5645
imp 5845 5848
imp 1143 5849
+ 835 2411
+ 815 5851
+ 3303 5852
= 5853 8
+ 54 5852
+ 3999 5855
= 5856 1150
imp 5854 5857
imp 1143 5858
all 5859
+ 852 2432
+ 832 5861
+ 3318 5862
= 5863 8
+ 54 5862
+ 4009 5865
= 5866 372
imp 5864 5867
imp 1155 5868
all 5869
all 5870
+ 4022 871
= 5872 372
imp 4021 5873
imp 1155 5874
all 5875
all 5876
all 5877
spec 1176 3279 1177
spec 5878 5837 5879
spec 5871 1 5880
spec 5860 5635 5881
spec 5850 0 5882
mp 1143 5883 1183
+ 3278 5836
= 5885 5634
+ 3288 5842
= 5887 5641
+ 54 5842
+ 3356 5889
= 5890 5696
imp 5888 5891
imp 1143 5892
+ 3302 5851
= 5894 8
+ 54 5851
+ 3364 5896
= 5897 1150
imp 5895 5898
imp 1143 5899
all 5900
+ 3317 5861
= 5902 8
+ 54 5861
+ 3373 5904
= 5905 372
imp 5903 5906
imp 1155 5907
all 5908
all 5909
spec 4071 5836 4072
spec 5910 1 5911
spec 5901 5634 5912
spec 5893 8 5913
mp 1143 5914 1183
+ 3277 2373
= 5916 5633
+ 3287 2386
= 5918 5640
+ 61 2386
+ 3401 5920
= 5921 5738
imp 5919 5922
imp 955 5923
+ 3301 2411
= 5925 8
+ 61 2411
+ 3409 5927
= 5928 843
imp 5926 5929
imp 955 5930
all 5931
+ 3316 2432
= 5933 8
+ 61 2432
+ 3418 5935
= 5936 372
imp 5934 5937
imp 968 5938
all 5939
all 5940
+ 4103 976
= 5942 372
imp 4102 5943
imp 968 5944
all 5945
all 5946
all 5947
spec 992 3277 1004
spec 5948 2373 5949
spec 5941 57 5950
spec 5932 5633 5951
spec 5924 20 5952
mp 955 5953 1010
= 1554 5032
+ 1565 2385
= 5956 5040
+ 3445 2564
= 5958 5776
imp 5957 5959
imp 1143 5960
+ 2977 2410
= 5962 8
+ 3453 2573
= 5964 1150
imp 5963 5965
imp 1143 5966
all 5967
+ 2996 2431
= 5969 8
+ 3462 2582
= 5971 372
imp 5970 5972
imp 1155 5973
all 5974
all 5975
spec 4147 1282 4148
spec 5976 1 5977
spec 5968 5032 5978
spec 5961 113 5979
mp 1143 5980 1183
+ 1610 2610
= 5982 5227
imp 4156 5983
imp 955 5984
+ 3179 2619
= 5986 843
imp 4162 5987
imp 955 5988
all 5989
+ 3188 2628
= 5991 372
imp 4169 5992
imp 968 5993
all 5994
all 5995
+ 3198 976
= 5997 372
imp 3197 5998
imp 968 5999
all 6000
all 6001
all 6002
spec 992 1552 1004
spec 6003 1070 6004
spec 5996 57 6005
spec 5990 1552 6006
spec 5985 128 6007
mp 955 6008 1010
mp 4154 6009 4183
mp 5955 5981 6010
mp 5917 5954 6011
mp 5886 5915 6012
mp 5841 5884 6013
= 2228 5838
= 2271 0
= 2272 4193
imp 6016 6017
imp 4192 6018
= 2302 0
= 2303 11
imp 6020 6021
imp 4197 6022
all 6023
spec 4207 2228 4208
spec 6024 3981 6025
spec 6019 5838 6026
mp 4190 6027 4617
+ 3580 2376
+ 3579 2375
= 6030 5837
+ 3587 2388
= 6032 5843
+ 3591 2396
= 6034 5846
imp 6033 6035
imp 1143 6036
+ 3599 2413
= 6038 8
+ 3603 2417
= 6040 1150
imp 6039 6041
imp 1143 6042
all 6043
+ 3612 2434
= 6045 8
+ 3616 2438
= 6047 372
imp 6046 6048
imp 1155 6049
all 6050
all 6051
+ 2408 3331
+ 1563 6053
+ 849 6054
+ 6055 113
= 6056 8
+ 54 6055
+ 6058 871
= 6059 372
imp 6057 6060
imp 1155 6061
all 6062
all 6063
all 6064
spec 1176 3579 1177
spec 6065 2375 6066
spec 6052 1 6067
spec 6044 5837 6068
spec 6037 0 6069
mp 1143 6070 1183
+ 3578 2374
= 6072 5836
+ 3586 2387
= 6074 5842
+ 3646 2472
= 6076 5889
imp 6075 6077
imp 1143 6078
+ 3598 2412
= 6080 8
+ 3654 2481
= 6082 1150
imp 6081 6083
imp 1143 6084
all 6085
+ 3611 2433
= 6087 8
+ 3663 2490
= 6089 372
imp 6088 6090
imp 1155 6091
all 6092
all 6093
+ 6054 113
= 6095 8
+ 54 6054
+ 6097 871
= 6098 372
imp 6096 6099
imp 1155 6100
all 6101
all 6102
all 6103
spec 1176 3578 1177
spec 6104 2374 6105
spec 6094 1 6106
spec 6086 5836 6107
spec 6079 8 6108
mp 1143 6109 1183
+ 2722 2373
= 6111 2373
+ 2730 2386
= 6113 2386
+ 3691 2518
= 6115 5920
imp 6114 6116
imp 814 6117
+ 2743 2411
= 6119 8
+ 3699 2527
= 6121 843
imp 6120 6122
imp 814 6123
all 6124
+ 2757 2432
= 6126 8
+ 3708 2536
= 6128 372
imp 6127 6129
imp 848 6130
all 6131
all 6132
+ 6053 113
= 6134 8
+ 61 6053
+ 6136 871
= 6137 372
imp 6135 6138
imp 848 6139
all 6140
all 6141
all 6142
spec 887 2722 900
spec 6143 2373 6144
spec 6133 57 6145
spec 6125 2373 6146
spec 6118 20 6147
mp 814 6148 906
+ 1071 1282
= 6150 1282
+ 1083 2385
= 6152 2385
+ 1929 2564
= 6154 2564
imp 6153 6155
imp 1143 6156
+ 2742 2410
= 6158 8
+ 2871 2573
= 6160 1150
imp 6159 6161
imp 1143 6162
all 6163
+ 2756 2431
= 6165 8
+ 2879 2582
= 6167 372
imp 6166 6168
imp 1155 6169
all 6170
all 6171
+ 54 3331
+ 6173 871
= 6174 372
imp 3470 6175
imp 1155 6176
all 6177
all 6178
all 6179
spec 1176 1071 1177
spec 6180 1282 6181
spec 6172 1 6182
spec 6164 1282 6183
spec 6157 113 6184
mp 1143 6185 1183
+ 1128 2610
= 6187 2610
imp 3760 6188
imp 955 6189
+ 2895 2619
= 6191 843
imp 3766 6192
imp 955 6193
all 6194
+ 2901 2628
= 6196 372
imp 3773 6197
imp 968 6198
all 6199
all 6200
+ 3510 976
= 6202 372
imp 3509 6203
imp 968 6204
all 6205
all 6206
all 6207
spec 992 1070 1004
spec 6208 1070 6209
spec 6201 57 6210
spec 6195 1070 6211
spec 6190 128 6212
mp 955 6213 1010
mp 3758 6214 3803
mp 6151 6186 6215
mp 6112 6149 6216
mp 6073 6110 6217
mp 6031 6071 6218
= 113 3919
+ 3919 0
= 2271 6221
imp 2171 6222
imp 6220 6223
= 2302 11
imp 2699 6225
imp 625 6226
all 6227
+ 237 20
= 6229 11
imp 281 6230
imp 3817 6231
all 6232
all 6233
spec 351 20 689
spec 6234 128 6235
spec 6228 3580 6236
spec 6224 2376 6237
mp 3809 6238 3977
mp 2690 6239 4780
subst 6016 6029 5838 6219 6240
mp 6015 6028 6241
subst 5835 5839 5636 6014 6242
mp 5812 5834 6243
mp 3810 6244 3917
subst 5632 5637 5537 5811 6245
mp 5609 5631 6246
mp 4189 6247 4662
subst 5536 5538 5308 5608 6248
mp 5513 5535 6249
mp 2926 6250 4700
subst 5292 5309 5036 5512 6251
mp 5289 5306 6252
subst 5031 5037 2365 5288 6253
spec 353 2285 689
subst 5028 5029 2365 6254 6255
mp 5004 5027 6256
= 1 3982
spec 2032 3982 2033
= 1 2723
spec 2037 2723 2038
= 1 2722
spec 2042 2722 2043
= 1 1071
= 1 1425
imp 2030 6265
spec 4587 1 4588
spec 6266 1071 6267
= 1 1070
= 1 4584
imp 2030 6270
spec 4597 1 4598
spec 6271 1070 6272
= 1 4594
imp 2030 6274
spec 4606 1 4607
spec 6275 1 6276
mp 2040 6277 2046
mp 6269 6273 6278
mp 6264 6268 6279
mp 6262 6263 6280
mp 6260 6261 6281
mp 6258 6259 6282
mp 5003 6257 6283
subst 2359 4787 2365 5002 6284
subst 2359 2365 2350 4785 6285
mp 2356 2357 6286
intro 6287
mp 2300 2354 6288
+ 2290 0
= 6290 2274
imp 6291 95
all 6292
imp 6293 95
+ 2313 0
= 6295 2305
imp 6296 95
all 6297
imp 6298 95
+ 2305 8
= 2319 6300
imp 6301 95
all 6302
imp 6303 95
imp 2261 6304
imp 6299 6305
+ 2707 0
= 6307 2332
imp 6308 95
all 6309
imp 6310 95
+ 2709 0
+ 2332 8
= 6312 6313
imp 6314 95
all 6315
imp 6316 95
imp 109 6317
imp 6311 6318
all 6319
+ 534 128
+ 2168 6321
+ 6322 57
+ 6323 237
+ 6324 0
= 6325 113
imp 6326 95
all 6327
imp 6328 95
+ 6324 20
+ 6330 0
= 6331 136
imp 6332 95
all 6333
imp 6334 95
imp 109 6335
imp 6329 6336
all 6337
all 6338
spec 145 2349 689
spec 6339 2284 6340
spec 6320 128 6341
spec 6306 8 6342
+ 2289 0
= 6344 2273
imp 6345 95
all 6346
imp 6347 95
+ 2312 0
= 6349 2304
imp 6350 95
all 6351
imp 6352 95
+ 2304 8
= 6295 6354
imp 6355 95
all 6356
imp 6357 95
imp 122 6358
imp 6353 6359
+ 2706 0
= 6361 2331
imp 6362 95
all 6363
imp 6364 95
+ 2940 0
+ 2331 8
= 6366 6367
imp 6368 95
all 6369
imp 6370 95
imp 109 6371
imp 6365 6372
all 6373
+ 6323 0
= 6375 113
imp 6376 95
all 6377
imp 6378 95
+ 6323 20
+ 6380 0
= 6381 136
imp 6382 95
all 6383
imp 6384 95
imp 109 6385
imp 6379 6386
all 6387
all 6388
spec 145 2348 689
spec 6389 2283 6390
spec 6374 8 6391
spec 6360 0 6392
= 221 128
imp 6394 95
all 6395
imp 6396 95
+ 2288 0
= 6398 2272
imp 6399 95
all 6400
imp 6401 95
+ 2311 0
= 6403 2303
imp 6404 95
all 6405
imp 6406 95
+ 2303 8
= 6349 6408
imp 6409 95
all 6410
imp 6411 95
imp 225 6412
imp 6407 6413
+ 2705 0
= 6415 2330
imp 6416 95
all 6417
imp 6418 95
+ 3262 0
+ 2330 8
= 6420 6421
imp 6422 95
all 6423
imp 6424 95
imp 109 6425
imp 6419 6426
all 6427
+ 6322 0
= 6429 113
imp 6430 95
all 6431
imp 6432 95
+ 6322 20
+ 6434 0
= 6435 136
imp 6436 95
all 6437
imp 6438 95
imp 109 6439
imp 6433 6440
all 6441
all 6442
spec 145 2347 689
spec 6443 2282 6444
spec 6428 57 6445
spec 6414 113 6446
+ 2287 0
= 6448 2271
imp 6449 95
all 6450
imp 6451 95
+ 365 0
= 6453 2270
imp 6454 95
all 6455
imp 6456 95
+ 2309 0
= 6458 2301
imp 6459 95
all 6460
imp 6461 95
+ 2310 0
= 6463 8
imp 6464 95
all 6465
imp 6466 95
+ 2301 8
= 6403 6468
imp 6469 95
all 6470
imp 6471 95
imp 6467 6472
imp 6462 6473
+ 363 0
= 6475 564
imp 6476 95
all 6477
imp 6478 95
+ 3564 0
= 6480 587
imp 6481 95
all 6482
imp 6483 95
imp 109 6484
imp 6479 6485
all 6486
+ 2168 0
= 6488 113
imp 6489 95
all 6490
imp 6491 95
+ 2168 20
+ 6493 0
= 6494 136
imp 6495 95
all 6496
imp 6497 95
imp 109 6498
imp 6492 6499
all 6500
all 6501
spec 145 345 689
spec 6502 2242 6503
spec 6487 2244 6504
spec 6474 2228 6505
= 6458 8
imp 6507 95
all 6508
imp 6509 95
imp 3574 6510
spec 111 345 689
spec 6511 2242 6512
mp 2243 6513 689
mp 6457 6506 6514
imp 3552 6467
spec 111 2244 689
spec 6516 2228 6517
mp 2245 6518 689
mp 6452 6515 6519
mp 6402 6447 6520
= 57 113
imp 1405 225
spec 111 57 689
spec 6523 113 6524
= 0 128
refl 113
law 6527
subst 6526 113 57 689 6528
mp 6522 6525 6529
mp 6397 6521 6530
mp 6348 6393 6531
imp 281 122
spec 111 8 689
spec 6533 0 6534
mp 105 6535 689
mp 109 6532 6536
mp 6294 6343 6537
mp 2256 6538 689
mp 2296 6289 6539
mp 2281 2286 6540
intro 6541
mp 2257 2269 6542
intro 6543
intro 6544
intro 6545
intro 6546
gen 6547
gen 6548
gen 6549
gen 6550
gen 6551
gen 6552
spec 2252 563 6553
spec 2241 539 6554
spec 2223 362 6555
spec 2205 237 6556
spec 2187 128 6557
spec 2175 8 6558
mp 565 6559 689
mp 589 6560 689
mp 669 6561 689
mp 625 6562 689
intro 6563
s 563
+ 6565 0
= 6566 534
imp 6567 95
all 6568
imp 6569 95
s 533
+ 6571 0
= 6572 2177
imp 6573 95
all 6574
imp 6575 95
= 11 2177
imp 6577 95
all 6578
imp 6579 95
+ 8 533
s 6581
+ 6582 0
+ 2177 2177
= 6583 6584
imp 6585 95
all 6586
imp 6587 95
imp 6580 6588
imp 6576 6589
= 161 2190
imp 6591 95
all 6592
imp 6593 95
= 11 2190
imp 6595 95
all 6596
imp 6597 95
+ 8 20
s 6599
+ 6600 0
+ 2190 2190
= 6601 6602
imp 6603 95
all 6604
imp 6605 95
imp 6598 6606
imp 6594 6607
all 6608
+ 113 57
= 161 6610
imp 6611 95
all 6612
imp 6613 95
= 11 6610
imp 6615 95
all 6616
imp 6617 95
+ 6610 6610
= 6601 6619
imp 6620 95
all 6621
imp 6622 95
imp 6618 6623
imp 6614 6624
all 6625
all 6626
+ 6619 0
= 6628 6599
imp 6629 95
all 6630
imp 6631 95
imp 6632 95
+ 128 57
+ 6634 6634
+ 6635 0
= 6636 8
imp 6637 95
all 6638
imp 6639 95
imp 6640 95
= 10 6635
imp 6642 95
all 6643
imp 6644 95
imp 6641 6645
+ 20 57
+ 6647 6647
spec 233 6648 689
spec 6646 16 6649
+ 6619 6599
s 6651
+ 6652 0
= 6653 6651
imp 6654 95
all 6655
imp 6656 95
+ 6648 16
spec 173 6658 689
+ 160 8
+ 6660 6619
+ 6661 0
= 6662 6651
imp 6663 95
all 6664
imp 6665 95
= 6653 6661
imp 6667 95
all 6668
imp 6669 95
+ 20 113
+ 6635 6671
s 6672
+ 6673 0
+ 258 20
+ 6675 6635
= 6674 6676
imp 6677 95
all 6678
imp 6679 95
+ 6676 0
= 6681 8
imp 6682 95
all 6683
imp 6684 95
= 6674 8
imp 6686 95
all 6687
imp 6688 95
imp 6685 6689
imp 6680 6690
+ 2242 2242
+ 113 128
+ 6692 6693
s 6694
+ 6695 0
= 6696 20
imp 6697 95
all 6698
imp 6699 95
= 6696 8
imp 6701 95
all 6702
imp 6703 95
imp 109 6704
imp 6700 6705
all 6706
+ 10 6648
s 6658
spec 126 6709 689
spec 6707 6708 6710
spec 6691 6658 6711
+ 6709 1
= 6713 6708
spec 6668 1 689
+ 6652 1
= 6716 0
* 609 20
s 609
+ 6718 6719
+ 796 6720
+ 61 6721
= 0 6661
= 6661 0
+ 6718 609
+ 806 6725
+ 54 6726
+ 805 6727
+ 804 6726
= 6729 6721
* 609 113
+ 6731 609
+ 355 6732
+ 817 6733
+ 6731 6719
+ 797 6735
= 6734 6736
+ 54 6733
+ 825 6738
+ 61 6736
= 6739 6740
imp 6737 6741
imp 814 6742
* 609 128
+ 6744 609
+ 815 6745
+ 834 6746
= 6747 8
+ 54 6746
+ 840 6749
= 6750 843
imp 6748 6751
imp 814 6752
all 6753
* 609 237
+ 6755 609
+ 832 6756
+ 851 6757
= 6758 8
+ 54 6757
+ 857 6760
= 6761 372
imp 6759 6762
imp 848 6763
all 6764
all 6765
spec 878 6726 901
spec 6766 57 6767
spec 6754 6721 6768
spec 6743 0 6769
mp 814 6770 906
+ 803 6725
= 6772 6720
+ 816 6732
= 6774 6735
+ 54 6732
+ 912 6776
+ 61 6735
= 6777 6778
imp 6775 6779
imp 814 6780
+ 833 6745
= 6782 8
+ 54 6745
+ 921 6784
= 6785 843
imp 6783 6786
imp 814 6787
all 6788
+ 850 6756
= 6790 8
+ 54 6756
+ 930 6792
= 6793 372
imp 6791 6794
imp 848 6795
all 6796
all 6797
spec 947 6725 948
spec 6798 57 6799
spec 6789 6720 6800
spec 6781 8 6801
mp 814 6802 906
+ 57 609
= 6804 6719
+ 1 609
= 6806 609
* 609 0
+ 6808 609
+ 956 6809
+ 6808 6719
= 6810 6811
imp 6805 6812
imp 6807 6813
= 6804 8
+ 6808 8
= 6810 6816
imp 6815 6817
imp 6807 6818
all 6819
= 6806 20
= 6810 372
imp 6815 6822
imp 6821 6823
all 6824
all 6825
+ 6808 113
+ 956 6827
= 6828 372
imp 975 6829
imp 6821 6830
all 6831
all 6832
all 6833
+ 984 6827
= 6835 372
imp 366 6836
imp 6821 6837
all 6838
all 6839
all 6840
all 6841
spec 1002 609 1003
spec 6842 57 6843
spec 6834 609 6844
spec 6826 609 6845
spec 6820 6719 6846
spec 6814 20 6847
spec 6 609 689
mp 6807 6848 6849
= 6804 0
+ 609 57
= 6852 0
s 2651
= 6854 185
refl 6854
law 6856
subst 6855 2651 609 2683 6857
addS 609 1
law 6859
subst 6853 6854 6719 6858 6860
+ 0 57
= 221 6862
spec 18 57 689
spec 6863 609 6864
subst 6851 6852 6719 6861 6865
mp 6805 6850 6866
mp 6773 6803 6867
mp 6730 6771 6868
= 6648 6727
= 10 805
= 6660 1017
= 6619 0
= 6661 1019
imp 6873 6874
imp 6872 6875
= 6675 8
= 6635 0
= 6676 11
imp 6878 6879
imp 6877 6880
all 6881
+ 235 113
= 6883 8
+ 6883 20
= 6885 11
imp 281 6886
imp 6884 6887
all 6888
all 6889
spec 351 10 689
spec 6890 6648 6891
spec 6882 805 6892
spec 6876 6727 6893
= 6660 0
+ 1045 1044
+ 804 1043
= 6897 804
+ 817 1050
= 6899 817
+ 1054 1053
= 6901 825
imp 6900 6902
imp 955 6903
+ 834 1060
= 6905 8
+ 1064 1063
= 6907 843
imp 6906 6908
imp 955 6909
all 6910
+ 851 1071
= 6912 8
+ 1075 1074
= 6914 372
imp 6913 6915
imp 968 6916
all 6917
all 6918
+ 54 867
+ 6920 976
= 6921 372
imp 869 6922
imp 968 6923
all 6924
all 6925
all 6926
spec 992 804 1004
spec 6927 1043 6928
spec 6919 57 6929
spec 6911 804 6930
spec 6904 0 6931
mp 955 6932 1010
+ 912 1104
= 6934 912
imp 1313 6935
imp 814 6936
+ 921 1111
= 6938 843
imp 1321 6939
imp 814 6940
all 6941
+ 930 1119
= 6943 372
imp 1330 6944
imp 848 6945
all 6946
all 6947
spec 947 1042 948
spec 6948 57 6949
spec 6942 803 6950
spec 6937 8 6951
mp 814 6952 906
mp 1311 6953 1379
mp 6898 6933 6954
+ 806 817
= 160 6956
+ 6956 0
= 6660 6958
imp 105 6959
imp 6957 6960
= 258 8
= 6675 11
imp 281 6963
imp 6962 6964
all 6965
= 235 8
+ 235 20
= 6968 11
imp 281 6969
imp 6967 6970
all 6971
all 6972
spec 351 9 689
spec 6973 0 6974
spec 6966 1045 6975
spec 6961 1044 6976
mp 1188 6977 1478
mp 1189 6978 1248
subst 6895 6896 805 6955 6979
mp 6871 6894 6980
+ 54 1529
+ 6982 6982
+ 1529 1529
= 6984 6726
+ 1534 1534
= 6986 6733
+ 54 1534
+ 6988 6988
= 6989 6738
imp 6987 6990
imp 1143 6991
+ 1543 1543
= 6993 8
+ 54 1543
+ 6995 6995
= 6996 1150
imp 6994 6997
imp 1143 6998
all 6999
+ 1553 1553
= 7001 8
+ 54 1553
+ 7003 7003
= 7004 372
imp 7002 7005
imp 1155 7006
all 7007
all 7008
+ 3445 871
= 7010 372
imp 1567 7011
imp 1155 7012
all 7013
all 7014
all 7015
spec 1176 1529 1177
spec 7016 1529 7017
spec 7009 1 7018
spec 7000 6726 7019
spec 6992 0 7020
mp 1143 7021 1183
+ 798 798
= 7023 6725
+ 822 822
= 7025 6732
+ 1586 1586
= 7027 6776
imp 7026 7028
imp 1143 7029
+ 1542 1542
= 7031 8
+ 1593 1593
= 7033 1150
imp 7032 7034
imp 1143 7035
all 7036
+ 1552 1552
= 7038 8
+ 1601 1601
= 7040 372
imp 7039 7041
imp 1155 7042
all 7043
all 7044
+ 1610 871
= 7046 372
imp 1609 7047
imp 1155 7048
all 7049
all 7050
all 7051
spec 1176 798 1177
spec 7052 798 7053
spec 7045 1 7054
spec 7037 6725 7055
spec 7030 8 7056
mp 1143 7057 1183
+ 959 959
= 7059 6809
imp 3213 7060
imp 3213 7061
= 7059 6816
imp 3218 7063
imp 3213 7064
all 7065
= 3212 20
= 7059 372
imp 3218 7068
imp 7067 7069
all 7070
all 7071
+ 959 976
= 7073 372
imp 975 7074
imp 7067 7075
all 7076
all 7077
all 7078
+ 879 976
= 7080 372
imp 366 7081
imp 7067 7082
all 7083
all 7084
all 7085
all 7086
spec 898 57 899
spec 7087 57 7088
spec 7079 57 7089
spec 7072 609 7090
spec 7066 609 7091
spec 7062 20 7092
mp 3213 7093 3241
mp 3213 7094 3241
mp 7024 7058 7095
mp 6985 7022 7096
= 6647 6982
+ 806 1534
= 6610 7099
= 6610 0
+ 7099 0
= 6619 7102
imp 7101 7103
imp 7100 7104
= 6634 8
= 6634 0
= 6635 11
imp 7107 7108
imp 7106 7109
all 7110
= 2242 8
+ 2242 20
= 7113 11
imp 281 7114
imp 7112 7115
all 7116
all 7117
spec 351 6647 689
spec 7118 6647 7119
spec 7111 6982 7120
spec 7105 6982 7121
+ 809 1254
+ 808 1253
= 7124 1529
+ 820 1260
= 7126 1534
+ 826 1264
= 7128 6988
imp 7127 7129
imp 1143 7130
+ 837 1270
= 7132 8
+ 841 1274
= 7134 1150
imp 7133 7135
imp 1143 7136
all 7137
= 4362 8
+ 858 1285
= 7140 372
imp 7139 7141
imp 1155 7142
all 7143
all 7144
+ 1795 871
= 7146 372
imp 1794 7147
imp 1155 7148
all 7149
all 7150
all 7151
spec 1176 808 1177
spec 7152 1253 7153
spec 7145 1 7154
spec 7138 1529 7155
spec 7131 0 7156
mp 1143 7157 1183
+ 807 803
= 7159 798
+ 819 816
= 7161 822
+ 913 1314
= 7163 1586
imp 7162 7164
imp 1143 7165
+ 836 833
= 7167 8
+ 922 1322
= 7169 1150
imp 7168 7170
imp 1143 7171
all 7172
= 4403 8
+ 931 1331
= 7175 372
imp 7174 7176
imp 1155 7177
all 7178
all 7179
spec 1841 803 1842
spec 7180 1 7181
spec 7173 798 7182
spec 7166 8 7183
mp 1143 7184 1183
spec 4447 20 4459
mp 814 7186 906
mp 955 7187 1010
mp 7160 7185 7188
mp 7125 7158 7189
= 113 1482
= 6610 1880
imp 1405 7192
imp 7191 7193
= 6634 11
imp 1405 7195
imp 625 7196
all 7197
spec 6234 57 6235
spec 7198 809 7199
spec 7194 1254 7200
mp 1015 7201 1523
mp 1383 7202 1436
subst 7101 7123 6982 7190 7203
mp 7098 7122 7204
mp 7098 7205 7204
subst 6873 6983 6727 7097 7206
mp 6870 6981 7207
subst 6724 6728 6722 6869 7208
refl 6708
law 7210
subst 6723 6708 6722 7209 7211
+ 6722 1901
+ 6721 1043
= 7214 6721
+ 6736 1050
= 7216 6736
+ 6740 1907
= 7218 6740
imp 7217 7219
imp 814 7220
+ 6744 6719
+ 818 7222
+ 7223 1060
= 7224 8
+ 61 7223
+ 7226 1914
= 7227 843
imp 7225 7228
imp 814 7229
all 7230
+ 6755 6719
+ 835 7232
+ 7233 1071
= 7234 8
+ 61 7233
+ 7236 1922
= 7237 372
imp 7235 7238
imp 848 7239
all 7240
all 7241
* 609 362
+ 7243 6719
+ 852 7244
+ 7245 113
= 7246 8
+ 61 7245
+ 7248 871
= 7249 372
imp 7247 7250
imp 848 7251
all 7252
all 7253
all 7254
spec 887 6721 900
spec 7255 1043 7256
spec 7242 57 7257
spec 7231 6721 7258
spec 7221 0 7259
mp 814 7260 906
+ 6720 1042
= 7262 6720
+ 6735 1049
= 7264 6735
+ 6778 1104
= 7266 6778
imp 7265 7267
imp 814 7268
+ 7222 1059
= 7270 8
+ 61 7222
+ 7272 1111
= 7273 843
imp 7271 7274
imp 814 7275
all 7276
+ 7232 1070
= 7278 8
+ 61 7232
+ 7280 1119
= 7281 372
imp 7279 7282
imp 848 7283
all 7284
all 7285
+ 7244 113
= 7287 8
+ 61 7244
+ 7289 871
= 7290 372
imp 7288 7291
imp 848 7292
all 7293
all 7294
all 7295
spec 887 6720 900
spec 7296 1042 7297
spec 7286 57 7298
spec 7277 6720 7299
spec 7269 8 7300
mp 814 7301 906
+ 6719 1
= 7303 6719
+ 6811 1144
= 7305 6811
imp 7304 7306
imp 2652 7307
= 7303 8
= 7305 6816
imp 7309 7310
imp 2652 7311
all 7312
= 2651 20
= 7305 372
imp 7309 7315
imp 7314 7316
all 7317
all 7318
+ 6719 113
= 7320 8
+ 6811 871
= 7322 372
imp 7321 7323
imp 7314 7324
all 7325
all 7326
all 7327
+ 6808 128
+ 7329 871
= 7330 372
imp 366 7331
imp 7314 7332
all 7333
all 7334
all 7335
all 7336
+ 609 237
= 7338 20
+ 7329 370
= 7340 372
imp 366 7341
imp 7339 7342
all 7343
all 7344
all 7345
all 7346
all 7347
spec 381 609 689
spec 7348 1 7349
spec 7337 6719 7350
spec 7328 1 7351
spec 7319 609 7352
spec 7313 6719 7353
spec 7308 20 7354
mp 2652 7355 2683
spec 3 6719 689
mp 7304 7356 7357
mp 7263 7302 7358
mp 7215 7261 7359
= 6709 6722
+ 796 6736
= 6652 7362
+ 7362 0
= 6716 7364
imp 2030 7365
imp 7363 7366
= 6673 8
+ 6673 1
= 7369 11
imp 2030 7370
imp 7368 7371
all 7372
= 6695 8
+ 6695 20
= 7375 11
imp 281 7376
imp 7374 7377
all 7378
all 7379
spec 351 6709 689
spec 7380 1 7381
spec 7373 6722 7382
spec 7367 1901 7383
= 6652 0
+ 57 6658
+ 57 6651
= 7387 0
+ 796 6725
+ 61 7389
+ 1254 7390
+ 1253 7389
= 7392 6721
+ 797 6732
+ 1260 7394
= 7395 6736
+ 61 7394
+ 1264 7397
= 7398 6740
imp 7396 7399
imp 955 7400
+ 818 6745
+ 1270 7402
= 7403 8
+ 61 7402
+ 1274 7405
= 7406 843
imp 7404 7407
imp 955 7408
all 7409
+ 835 6756
+ 1281 7411
= 7412 8
+ 61 7411
+ 1285 7414
= 7415 372
imp 7413 7416
imp 968 7417
all 7418
all 7419
spec 1715 7389 1716
spec 7420 57 7421
spec 7410 6721 7422
spec 7401 0 7423
mp 955 7424 1010
+ 61 6732
+ 1314 7426
= 7427 6778
imp 6775 7428
imp 955 7429
+ 61 6745
+ 1322 7431
= 7432 843
imp 6783 7433
imp 955 7434
all 7435
+ 61 6756
+ 1331 7437
= 7438 372
imp 6791 7439
imp 968 7440
all 7441
all 7442
spec 1346 6725 1347
spec 7443 57 7444
spec 7436 6720 7445
spec 7430 8 7446
mp 955 7447 1010
mp 6773 7448 6867
mp 7393 7425 7449
= 6658 7390
= 6651 0
= 7387 1386
imp 7452 7453
imp 1385 7454
= 6672 0
+ 57 6672
= 7457 11
imp 7456 7458
imp 1390 7459
all 7460
spec 1399 6658 1400
spec 7461 1254 7462
spec 7455 7390 7463
mp 1383 7464 1436
+ 61 1255
+ 6727 7466
+ 6726 1255
= 7468 7389
+ 6733 1261
= 7470 7394
+ 61 1261
+ 6738 7472
= 7473 7397
imp 7471 7474
imp 955 7475
+ 6746 1271
= 7477 8
+ 61 1271
+ 6749 7479
= 7480 843
imp 7478 7481
imp 955 7482
all 7483
+ 6757 1282
= 7485 8
+ 61 1282
+ 6760 7487
= 7488 372
imp 7486 7489
imp 968 7490
all 7491
all 7492
+ 7243 609
+ 849 7494
+ 7495 113
= 7496 8
+ 54 7495
+ 7498 976
= 7499 372
imp 7497 7500
imp 968 7501
all 7502
all 7503
all 7504
spec 992 6726 1004
spec 7505 1255 7506
spec 7493 57 7507
spec 7484 7389 7508
spec 7476 0 7509
mp 955 7510 1010
+ 6725 1042
= 7512 6725
+ 6732 1049
= 7514 6732
+ 6776 1315
= 7516 7426
imp 7515 7517
imp 955 7518
+ 6745 1059
= 7520 8
+ 6784 1323
= 7522 843
imp 7521 7523
imp 955 7524
all 7525
+ 6756 1070
= 7527 8
+ 6792 1332
= 7529 372
imp 7528 7530
imp 968 7531
all 7532
all 7533
+ 7494 113
= 7535 8
+ 54 7494
+ 7537 976
= 7538 372
imp 7536 7539
imp 968 7540
all 7541
all 7542
all 7543
spec 992 6725 1004
spec 7544 1042 7545
spec 7534 57 7546
spec 7526 6725 7547
spec 7519 8 7548
mp 955 7549 1010
+ 6809 1144
= 7551 6809
imp 2652 7552
imp 2652 7553
= 7551 6816
imp 2658 7555
imp 2652 7556
all 7557
= 7551 372
imp 2658 7559
imp 7314 7560
all 7561
all 7562
+ 6809 871
= 7564 372
imp 2669 7565
imp 7314 7566
all 7567
all 7568
all 7569
spec 7337 609 7350
spec 7570 1 7571
spec 7563 609 7572
spec 7558 609 7573
spec 7554 20 7574
mp 2652 7575 2683
mp 2652 7576 2683
mp 7513 7550 7577
mp 7469 7511 7578
= 16 7466
+ 806 6733
= 6619 7581
= 6599 0
+ 7581 0
= 6651 7584
imp 7583 7585
imp 7582 7586
= 6635 8
= 6671 0
= 6672 11
imp 7589 7590
imp 7588 7591
all 7592
= 6692 8
+ 6692 20
= 7595 11
imp 281 7596
imp 7594 7597
all 7598
all 7599
spec 351 6648 689
spec 7600 16 7601
spec 7593 6727 7602
spec 7587 7466 7603
mp 6870 7604 7207
+ 1044 1256
+ 1043 1255
= 7607 1255
+ 1050 1261
= 7609 1261
+ 1053 1265
= 7611 7472
imp 7610 7612
imp 814 7613
+ 1060 1271
= 7615 8
+ 1063 1275
= 7617 843
imp 7616 7618
imp 814 7619
all 7620
= 6150 8
+ 1074 1286
= 7623 372
imp 7622 7624
imp 848 7625
all 7626
all 7627
spec 1093 1255 1094
spec 7628 57 7629
spec 7621 1255 7630
spec 7614 0 7631
mp 814 7632 906
+ 1042 1042
= 7634 1042
+ 1049 1049
= 7636 1049
+ 1104 1315
= 7638 1315
imp 7637 7639
imp 955 7640
+ 1059 1059
= 7642 8
+ 1111 1323
= 7644 843
imp 7643 7645
imp 955 7646
all 7647
= 3757 8
+ 1119 1332
= 7650 372
imp 7649 7651
imp 968 7652
all 7653
all 7654
spec 1135 1042 1136
spec 7655 57 7656
spec 7648 1042 7657
spec 7641 8 7658
mp 955 7659 1010
spec 3788 20 3800
mp 1143 7661 1183
mp 1143 7662 1183
mp 7635 7660 7663
mp 7608 7633 7664
= 6599 1193
imp 281 7666
imp 1191 7667
= 6671 11
imp 632 7669
imp 40 7670
all 7671
spec 350 8 1202
spec 7672 1044 7673
spec 7668 1256 7674
mp 1189 7675 1248
mp 1382 7676 1474
subst 7583 7606 7466 7665 7677
mp 7580 7605 7678
subst 7452 7467 7390 7579 7679
mp 7451 7465 7680
subst 7388 7391 6722 7450 7681
spec 353 6658 689
subst 7385 7386 6722 7682 7683
mp 7361 7384 7684
mp 2008 7685 2049
subst 6717 7213 6722 7360 7686
subst 6717 6722 6708 7212 7687
mp 6714 6715 7688
intro 7689
mp 6670 6712 7690
+ 6660 0
= 7692 6619
imp 7693 95
all 7694
imp 7695 95
+ 6675 0
= 7697 6635
imp 7698 95
all 7699
imp 7700 95
+ 6635 8
= 6681 7702
imp 7703 95
all 7704
imp 7705 95
imp 6640 7706
imp 7701 7707
+ 6883 0
= 7709 6692
imp 7710 95
all 7711
imp 7712 95
+ 6885 0
+ 6692 8
= 7714 7715
imp 7716 95
all 7717
imp 7718 95
imp 109 7719
imp 7713 7720
all 7721
+ 238 128
+ 7723 0
= 7724 113
imp 7725 95
all 7726
imp 7727 95
+ 7723 20
+ 7729 0
= 7730 136
imp 7731 95
all 7732
imp 7733 95
imp 109 7734
imp 7728 7735
all 7736
all 7737
spec 145 10 689
spec 7738 6648 7739
spec 7722 6648 7740
spec 7708 16 7741
= 259 6634
imp 7743 95
all 7744
imp 7745 95
+ 6634 8
= 7697 7747
imp 7748 95
all 7749
imp 7750 95
imp 109 7751
imp 7746 7752
= 236 2242
imp 7754 95
all 7755
imp 7756 95
+ 6968 0
+ 2242 8
= 7758 7759
imp 7760 95
all 7761
imp 7762 95
imp 109 7763
imp 7757 7764
all 7765
= 547 113
imp 7767 95
all 7768
imp 7769 95
+ 238 20
+ 7771 0
= 7772 136
imp 7773 95
all 7774
imp 7775 95
imp 109 7776
imp 7770 7777
all 7778
all 7779
spec 145 9 689
spec 7780 6647 7781
spec 7766 0 7782
spec 7753 6647 7783
mp 6614 7784 689
mp 6618 7785 689
mp 7696 7742 7786
mp 6632 7787 689
mp 6666 7691 7788
mp 6657 6659 7789
intro 7790
mp 6633 6650 7791
intro 7792
intro 7793
gen 7794
gen 7795
gen 7796
spec 6627 563 7797
spec 6609 539 7798
spec 6590 237 7799
mp 6570 7800 689
mp 643 7801 689
mp 624 689 7802
mp 625 6564 7803
intro 7804
= 610 2177
imp 7806 95
all 7807
imp 7808 95
imp 699 7809
imp 6576 7810
= 610 2190
imp 7812 95
all 7813
imp 7814 95
imp 231 7815
imp 6594 7816
all 7817
= 610 6610
imp 7819 95
all 7820
imp 7821 95
imp 231 7822
imp 6614 7823
all 7824
all 7825
+ 6610 0
= 7827 57
imp 7828 95
all 7829
imp 7830 95
imp 7831 95
+ 6634 0
= 7833 8
imp 7834 95
all 7835
imp 7836 95
imp 7837 95
= 10 6634
imp 7839 95
all 7840
imp 7841 95
imp 7838 7842
spec 233 6647 689
spec 7843 57 7844
+ 6610 20
+ 7846 57
s 7847
+ 7848 0
= 7849 7847
imp 7850 95
all 7851
imp 7852 95
+ 6647 8
+ 7854 57
spec 173 7855 689
+ 160 9
+ 7857 6610
+ 7858 0
= 7859 7847
imp 7860 95
all 7861
imp 7862 95
= 7849 7858
imp 7864 95
all 7865
imp 7866 95
+ 6634 113
+ 7868 57
s 7869
+ 7870 0
+ 258 160
+ 7872 6634
= 7871 7873
imp 7874 95
all 7875
imp 7876 95
+ 7873 0
= 7878 8
imp 7879 95
all 7880
imp 7881 95
= 7871 8
imp 7883 95
all 7884
imp 7885 95
imp 7882 7886
imp 7877 7887
+ 2242 128
+ 7889 57
s 7890
+ 7891 0
= 7892 20
imp 7893 95
all 7894
imp 7895 95
= 7892 8
imp 7897 95
all 7898
imp 7899 95
imp 109 7900
imp 7896 7901
all 7902
+ 9 185
+ 7904 6647
s 7855
spec 126 7906 689
spec 7903 7905 7907
spec 7888 7855 7908
+ 7906 0
= 7910 7905
spec 7865 0 689
+ 7848 8
= 7913 0
+ 797 6719
+ 796 7915
+ 61 7916
= 0 7858
= 7858 0
+ 355 609
+ 796 7920
+ 61 7921
+ 7922 6982
+ 7921 1529
= 7924 7916
+ 815 609
+ 797 7926
+ 7927 1534
+ 818 6719
+ 797 7929
= 7928 7930
+ 61 7927
+ 7932 6988
+ 61 7930
= 7933 7934
imp 7931 7935
imp 814 7936
+ 832 609
+ 818 7938
+ 7939 1543
= 7940 8
+ 61 7939
+ 7942 6995
= 7943 843
imp 7941 7944
imp 814 7945
all 7946
+ 849 609
+ 835 7948
+ 7949 1553
= 7950 8
+ 61 7949
+ 7952 7003
= 7953 372
imp 7951 7954
imp 848 7955
all 7956
all 7957
+ 865 609
+ 852 7959
+ 7960 113
= 7961 8
+ 61 7960
+ 7963 871
= 7964 372
imp 7962 7965
imp 848 7966
all 7967
all 7968
all 7969
spec 887 7921 900
spec 7970 1529 7971
spec 7958 57 7972
spec 7947 7916 7973
spec 7937 0 7974
mp 814 7975 906
+ 7920 798
= 7977 7915
+ 7926 822
= 7979 7929
+ 61 7926
+ 7981 1586
+ 61 7929
= 7982 7983
imp 7980 7984
imp 814 7985
+ 7938 1542
= 7987 8
+ 61 7938
+ 7989 1593
= 7990 843
imp 7988 7991
imp 814 7992
all 7993
+ 7948 1552
= 7995 8
+ 61 7948
+ 7997 1601
= 7998 372
imp 7996 7999
imp 848 8000
all 8001
all 8002
+ 7959 113
= 8004 8
+ 61 7959
+ 8006 871
= 8007 372
imp 8005 8008
imp 848 8009
all 8010
all 8011
all 8012
spec 887 7920 900
spec 8013 798 8014
spec 8003 57 8015
spec 7994 7915 8016
spec 7986 8 8017
mp 814 8018 906
= 6852 6719
+ 54 609
+ 8021 959
+ 61 6719
= 8022 8023
imp 8020 8024
imp 955 8025
= 6852 8
= 8022 843
imp 8027 8028
imp 955 8029
all 8030
= 8022 372
imp 8027 8032
imp 968 8033
all 8034
all 8035
+ 8021 976
= 8037 372
imp 2669 8038
imp 968 8039
all 8040
all 8041
all 8042
spec 992 609 1004
spec 8043 57 8044
spec 8036 57 8045
spec 8031 6719 8046
spec 8026 20 8047
mp 955 8048 1010
mp 8020 8049 6861
mp 7978 8019 8050
mp 7925 7976 8051
= 7904 7922
+ 796 7927
= 7857 8054
+ 8054 0
= 7858 8056
imp 7101 8057
imp 8055 8058
= 7872 8
= 7873 11
imp 7107 8061
imp 8060 8062
all 8063
+ 235 258
= 8065 8
+ 8065 20
= 8067 11
imp 281 8068
imp 8066 8069
all 8070
all 8071
spec 351 7904 689
spec 8072 6647 8073
spec 8064 7922 8074
spec 8059 6982 8075
= 7857 0
+ 61 1253
+ 1045 8078
+ 804 1253
= 8080 7921
+ 817 1260
= 8082 7927
+ 61 1260
+ 1054 8084
= 8085 7932
imp 8083 8086
imp 955 8087
+ 834 1270
= 8089 8
+ 61 1270
+ 1064 8091
= 8092 843
imp 8090 8093
imp 955 8094
all 8095
+ 851 1281
= 8097 8
+ 61 1281
+ 1075 8099
= 8100 372
imp 8098 8101
imp 968 8102
all 8103
all 8104
spec 6927 1253 6928
spec 8105 57 8106
spec 8096 7921 8107
spec 8088 0 8108
mp 955 8109 1010
+ 803 803
= 8111 7920
+ 816 816
= 8113 7926
+ 912 1314
= 8115 7981
imp 8114 8116
imp 814 8117
+ 833 833
= 8119 8
+ 921 1322
= 8121 843
imp 8120 8122
imp 814 8123
all 8124
+ 850 850
= 8126 8
+ 930 1331
= 8128 372
imp 8127 8129
imp 848 8130
all 8131
all 8132
spec 947 803 948
spec 8133 57 8134
spec 8125 7920 8135
spec 8118 8 8136
mp 814 8137 906
+ 956 956
= 8139 8021
imp 3213 8140
imp 1143 8141
= 8139 1150
imp 3218 8143
imp 1143 8144
all 8145
= 8139 372
imp 3218 8147
imp 1155 8148
all 8149
all 8150
spec 1372 57 1373
spec 8151 1 8152
spec 8146 609 8153
spec 8142 20 8154
mp 1143 8155 1183
mp 3213 8156 3241
mp 8112 8138 8157
mp 8081 8110 8158
= 185 8078
= 9 0
= 7857 6958
imp 8161 8162
imp 6957 8163
= 7872 11
imp 1192 8165
imp 6962 8166
all 8167
spec 6973 185 6974
spec 8168 1045 8169
spec 8164 8078 8170
mp 1188 8171 1478
= 1250 0
+ 1254 1044
+ 1253 1043
= 8175 1253
+ 1260 1050
= 8177 1260
+ 1264 1053
= 8179 8084
imp 8178 8180
imp 955 8181
+ 1270 1060
= 8183 8
+ 1274 1063
= 8185 843
imp 8184 8186
imp 955 8187
all 8188
+ 1281 1071
= 8190 8
+ 1285 1074
= 8192 372
imp 8191 8193
imp 968 8194
all 8195
all 8196
spec 1715 1043 1716
spec 8197 57 8198
spec 8189 1253 8199
spec 8182 0 8200
mp 955 8201 1010
+ 1314 1104
= 8203 1314
imp 1313 8204
imp 1143 8205
+ 1322 1111
= 8207 1150
imp 1321 8208
imp 1143 8209
all 8210
+ 1331 1119
= 8212 372
imp 1330 8213
imp 1155 8214
all 8215
all 8216
spec 1743 1042 1744
spec 8217 1 8218
spec 8211 803 8219
spec 8206 8 8220
mp 1143 8221 1183
mp 1311 8222 1379
mp 8176 8202 8223
= 1250 1386
imp 105 8225
imp 1385 8226
spec 1399 0 1400
spec 1398 1254 8228
spec 8227 1044 8229
mp 1383 8230 1436
mp 1189 8231 1248
subst 8173 8174 8078 8224 8232
spec 353 0 689
subst 8161 221 8078 8233 8234
mp 8160 8172 8235
subst 8077 8079 7922 8159 8236
mp 8053 8076 8237
mp 7098 8238 7204
subst 7919 7923 7917 8052 8239
refl 7905
law 8241
subst 7918 7905 7917 8240 8242
+ 54 7916
+ 8244 1044
+ 7916 1043
= 8246 7916
+ 7930 1050
= 8248 7930
+ 54 7930
+ 8250 1053
= 8251 7934
imp 8249 8252
imp 955 8253
+ 835 6719
+ 818 8255
+ 8256 1060
= 8257 8
+ 54 8256
+ 8259 1063
= 8260 843
imp 8258 8261
imp 955 8262
all 8263
+ 852 6719
+ 835 8265
+ 8266 1071
= 8267 8
+ 54 8266
+ 8269 1074
= 8270 372
imp 8268 8271
imp 968 8272
all 8273
all 8274
+ 1563 6719
+ 852 8276
+ 8277 113
= 8278 8
+ 54 8277
+ 8280 976
= 8281 372
imp 8279 8282
imp 968 8283
all 8284
all 8285
all 8286
spec 992 7916 1004
spec 8287 1043 8288
spec 8275 57 8289
spec 8264 7916 8290
spec 8254 0 8291
mp 955 8292 1010
+ 7915 1042
= 8294 7915
+ 7929 1049
= 8296 7929
+ 7983 1104
= 8298 7983
imp 8297 8299
imp 814 8300
+ 8255 1059
= 8302 8
+ 61 8255
+ 8304 1111
= 8305 843
imp 8303 8306
imp 814 8307
all 8308
+ 8265 1070
= 8310 8
+ 61 8265
+ 8312 1119
= 8313 372
imp 8311 8314
imp 848 8315
all 8316
all 8317
+ 8276 113
= 8319 8
+ 61 8276
+ 8321 871
= 8322 372
imp 8320 8323
imp 848 8324
all 8325
all 8326
all 8327
spec 887 7915 900
spec 8328 1042 8329
spec 8318 57 8330
spec 8309 7915 8331
spec 8301 8 8332
mp 814 8333 906
+ 8023 1144
= 8335 8023
imp 7304 8336
imp 814 8337
= 8335 843
imp 7309 8339
imp 814 8340
all 8341
= 8335 372
imp 7309 8343
imp 848 8344
all 8345
all 8346
+ 8023 871
= 8348 372
imp 7321 8349
imp 848 8350
all 8351
all 8352
all 8353
spec 887 6719 900
spec 8354 1 8355
spec 8347 57 8356
spec 8342 6719 8357
spec 8338 20 8358
mp 814 8359 906
mp 7304 8360 7357
mp 8295 8334 8361
mp 8247 8293 8362
= 7906 8244
+ 806 7930
= 7848 8365
+ 8365 0
= 7913 8367
imp 105 8368
imp 8366 8369
= 7870 8
+ 7870 20
= 8372 11
imp 281 8373
imp 8371 8374
all 8375
= 7891 8
+ 7891 20
= 8378 11
imp 281 8379
imp 8377 8380
all 8381
all 8382
spec 351 7906 689
spec 8383 0 8384
spec 8376 8244 8385
spec 8370 1044 8386
= 7848 0
+ 57 7855
+ 57 7847
= 8390 0
+ 797 609
+ 796 8392
+ 54 8393
+ 1254 8394
+ 1253 8393
= 8396 7916
+ 818 609
+ 797 8398
+ 1260 8399
= 8400 7930
+ 54 8399
+ 1264 8402
= 8403 8250
imp 8401 8404
imp 1143 8405
+ 835 609
+ 818 8407
+ 1270 8408
= 8409 8
+ 54 8408
+ 1274 8411
= 8412 1150
imp 8410 8413
imp 1143 8414
all 8415
+ 1281 2361
= 8417 8
+ 54 2361
+ 1285 8419
= 8420 372
imp 8418 8421
imp 1155 8422
all 8423
all 8424
spec 1303 8393 1304
spec 8425 1 8426
spec 8416 7916 8427
spec 8406 0 8428
mp 1143 8429 1183
+ 803 8392
= 8431 7915
+ 816 8398
= 8433 7929
+ 61 8398
+ 1314 8435
= 8436 7983
imp 8434 8437
imp 955 8438
+ 833 8407
= 8440 8
+ 61 8407
+ 1322 8442
= 8443 843
imp 8441 8444
imp 955 8445
all 8446
+ 850 2360
= 8448 8
+ 61 2360
+ 1331 8450
= 8451 372
imp 8449 8452
imp 968 8453
all 8454
all 8455
spec 1346 8392 1347
spec 8456 57 8457
spec 8447 7915 8458
spec 8439 8 8459
mp 955 8460 1010
+ 956 2653
= 8462 8023
imp 6805 8463
imp 955 8464
= 8462 843
imp 6815 8466
imp 955 8467
all 8468
= 8462 372
imp 6815 8470
imp 968 8471
all 8472
all 8473
spec 983 609 1005
spec 8474 57 8475
spec 8469 6719 8476
spec 8465 20 8477
mp 955 8478 1010
mp 6805 8479 6866
mp 8432 8461 8480
mp 8397 8430 8481
= 7855 8394
= 7847 0
= 8390 1386
imp 8484 8485
imp 1385 8486
= 7869 0
+ 57 7869
= 8489 11
imp 8488 8490
imp 1390 8491
all 8492
spec 1399 7855 1400
spec 8493 1254 8494
spec 8487 8394 8495
mp 1383 8496 1436
+ 54 799
+ 8498 1254
+ 799 1253
= 8500 8393
+ 823 1260
= 8502 8399
+ 54 823
+ 8504 1264
= 8505 8402
imp 8503 8506
imp 1143 8507
+ 818 1542
+ 8509 1270
= 8510 8
+ 54 8509
+ 8512 1274
= 8513 1150
imp 8511 8514
imp 1143 8515
all 8516
+ 5032 1281
= 8518 8
+ 54 5032
+ 8520 1285
= 8521 372
imp 8519 8522
imp 1155 8523
all 8524
all 8525
+ 5040 113
= 8527 8
+ 5776 871
= 8529 372
imp 8528 8530
imp 1155 8531
all 8532
all 8533
all 8534
spec 1176 799 1177
spec 8535 1253 8536
spec 8526 1 8537
spec 8517 8393 8538
spec 8508 0 8539
mp 1143 8540 1183
+ 798 803
= 8542 8392
+ 822 816
= 8544 8398
+ 915 1314
= 8546 8435
imp 8545 8547
imp 814 8548
+ 1542 833
= 8550 8
+ 61 1542
+ 8552 1322
= 8553 843
imp 8551 8554
imp 814 8555
all 8556
= 3169 8
+ 61 1552
+ 8559 1331
= 8560 372
imp 8558 8561
imp 848 8562
all 8563
all 8564
+ 5227 871
= 8566 372
imp 1609 8567
imp 848 8568
all 8569
all 8570
all 8571
spec 887 798 900
spec 8572 803 8573
spec 8565 57 8574
spec 8557 8392 8575
spec 8549 8 8576
mp 814 8577 906
spec 3217 20 3230
mp 814 8579 906
mp 3213 8580 3241
mp 8543 8578 8581
mp 8501 8541 8582
= 7854 8498
+ 806 823
= 7846 8585
+ 8585 0
= 7847 8587
imp 1405 8588
imp 8586 8589
= 7868 8
= 7869 11
imp 1405 8592
imp 8591 8593
all 8594
= 7889 8
+ 7889 20
= 8597 11
imp 281 8598
imp 8596 8599
all 8600
all 8601
spec 351 7854 689
spec 8602 57 8603
spec 8595 8498 8604
spec 8590 1254 8605
= 7846 0
+ 6982 1256
+ 6988 1265
= 8609 8504
imp 1536 8610
imp 1143 8611
+ 6995 1275
= 8613 1150
imp 1545 8614
imp 1143 8615
all 8616
+ 7003 1286
= 8618 372
imp 1555 8619
imp 1155 8620
all 8621
all 8622
spec 7016 1255 7017
spec 8623 1 8624
spec 8617 799 8625
spec 8612 0 8626
mp 1143 8627 1183
mp 1533 8628 1651
= 7846 7102
imp 281 8630
imp 7100 8631
= 7868 11
imp 632 8633
imp 7106 8634
all 8635
spec 7118 8 7119
spec 8636 6982 8637
spec 8632 1256 8638
mp 7098 8639 7204
mp 1382 8640 1474
subst 8607 8608 8498 8629 8641
mp 8584 8606 8642
mp 1383 8643 1436
subst 8484 8499 8394 8583 8644
mp 8483 8497 8645
subst 8391 8395 8244 8482 8646
spec 353 7855 689
subst 8388 8389 8244 8647 8648
mp 8364 8387 8649
mp 1189 8650 1248
subst 7914 8245 7917 8363 8651
subst 7914 7917 7905 8243 8652
mp 7911 7912 8653
intro 8654
mp 7867 7909 8655
+ 7857 0
= 8657 7846
imp 8658 95
all 8659
imp 8660 95
+ 7872 0
= 8662 7868
imp 8663 95
all 8664
imp 8665 95
+ 7868 8
= 7878 8667
imp 8668 95
all 8669
imp 8670 95
imp 7837 8671
imp 8666 8672
+ 8065 0
= 8674 7889
imp 8675 95
all 8676
imp 8677 95
+ 8067 0
+ 7889 8
= 8679 8680
imp 8681 95
all 8682
imp 8683 95
imp 109 8684
imp 8678 8685
all 8686
+ 238 235
+ 8688 0
= 8689 113
imp 8690 95
all 8691
imp 8692 95
+ 8688 20
+ 8694 0
= 8695 136
imp 8696 95
all 8697
imp 8698 95
imp 109 8699
imp 8693 8700
all 8701
all 8702
spec 145 7904 689
spec 8703 7854 8704
spec 8687 6647 8705
spec 8673 57 8706
= 8662 7747
imp 8708 95
all 8709
imp 8710 95
imp 178 8711
imp 7746 8712
spec 7766 185 7782
spec 8713 8 8714
mp 6614 8715 689
mp 231 8716 689
mp 8661 8707 8717
mp 7831 8718 689
mp 7863 8656 8719
mp 7853 7856 8720
intro 8721
mp 7832 7845 8722
intro 8723
intro 8724
gen 8725
gen 8726
gen 8727
spec 7826 563 8728
spec 7818 539 8729
spec 7811 113 8730
mp 6570 8731 689
mp 682 8732 689
mp 668 689 8733
mp 669 7805 8734
intro 8735
imp 2181 95
all 8737
imp 8738 95
imp 583 8739
= 2179 6581
imp 2194 95
all 8742
imp 8743 95
imp 8741 8744
all 8745
= 2192 6599
= 2209 6671
imp 8748 95
all 8749
imp 8750 95
imp 8747 8751
all 8752
all 8753
= 7827 6599
= 7833 6671
imp 8756 95
all 8757
imp 8758 95
imp 8755 8759
all 8760
all 8761
all 8762
s 6671
+ 8764 0
= 8765 6634
imp 8766 95
all 8767
imp 8768 95
imp 8769 95
s 6693
+ 8771 0
= 8772 8
imp 8773 95
all 8774
imp 8775 95
imp 8776 95
= 11 6693
imp 8778 95
all 8779
imp 8780 95
imp 8777 8781
spec 343 6599 689
spec 8782 6610 8783
+ 6671 6634
s 8785
+ 8786 0
= 8787 8785
imp 8788 95
all 8789
imp 8790 95
+ 6599 6610
spec 173 8792 689
+ 7747 8764
+ 8794 0
= 8795 8785
imp 8796 95
all 8797
imp 8798 95
= 8787 8794
imp 8800 95
all 8801
imp 8802 95
+ 6693 2242
s 8804
+ 8805 0
+ 7113 8771
= 8806 8807
imp 8808 95
all 8809
imp 8810 95
+ 8807 0
= 8812 8
imp 8813 95
all 8814
imp 8815 95
= 8806 8
imp 8817 95
all 8818
imp 8819 95
imp 8816 8820
imp 8811 8821
+ 128 237
+ 8823 2270
s 8824
+ 8825 0
= 8826 20
imp 8827 95
all 8828
imp 8829 95
= 8826 8
imp 8831 95
all 8832
imp 8833 95
imp 109 8834
imp 8830 8835
all 8836
+ 7827 6600
s 8792
spec 126 8839 689
spec 8837 8838 8840
spec 8822 8792 8841
+ 8839 0
= 8843 8838
spec 8801 0 689
+ 8786 8
= 8846 0
+ 796 8399
+ 61 8848
= 0 8794
= 8794 0
+ 61 7099
+ 54 1017
+ 8852 8853
+ 7099 1017
= 8855 8848
+ 355 1543
+ 797 834
+ 8857 8858
+ 797 8408
= 8859 8860
+ 61 8857
+ 54 8858
+ 8862 8863
+ 61 8860
= 8864 8865
imp 8861 8866
imp 814 8867
+ 818 851
+ 3277 8869
= 8870 8
+ 61 3277
+ 54 8869
+ 8872 8873
= 8874 843
imp 8871 8875
imp 814 8876
all 8877
+ 835 867
+ 3287 8879
= 8880 8
+ 61 3287
+ 54 8879
+ 8882 8883
= 8884 372
imp 8881 8885
imp 848 8886
all 8887
all 8888
+ 3301 113
= 8890 8
+ 61 3301
+ 8892 871
= 8893 372
imp 8891 8894
imp 848 8895
all 8896
all 8897
all 8898
spec 887 7099 900
spec 8899 1017 8900
spec 8889 57 8901
spec 8878 8848 8902
spec 8868 0 8903
mp 814 8904 906
+ 1534 817
= 8906 8399
+ 1543 834
= 8908 8408
+ 6995 840
+ 61 8408
= 8910 8911
imp 8909 8912
imp 955 8913
+ 1553 851
= 8915 8
+ 7003 857
= 8917 843
imp 8916 8918
imp 955 8919
all 8920
+ 1565 867
= 8922 8
+ 3445 870
= 8924 372
imp 8923 8925
imp 968 8926
all 8927
all 8928
+ 2977 113
= 8930 8
+ 3453 976
= 8932 372
imp 8931 8933
imp 968 8934
all 8935
all 8936
all 8937
spec 992 1534 1004
spec 8938 817 8939
spec 8929 57 8940
spec 8921 8399 8941
spec 8914 8 8942
mp 955 8943 1010
= 8550 8407
+ 1593 921
= 8946 8442
imp 8945 8947
imp 955 8948
+ 1601 930
= 8950 843
imp 8558 8951
imp 955 8952
all 8953
= 3171 8
+ 1610 940
= 8956 372
imp 8955 8957
imp 968 8958
all 8959
all 8960
+ 2976 113
= 8962 8
+ 3179 976
= 8964 372
imp 8963 8965
imp 968 8966
all 8967
all 8968
all 8969
spec 992 822 1004
spec 8970 816 8971
spec 8961 57 8972
spec 8954 8398 8973
spec 8949 20 8974
mp 955 8975 1010
spec 3217 113 3230
mp 814 8977 906
mp 3213 8978 3241
mp 8545 8976 8979
mp 8907 8944 8980
mp 8856 8905 8981
= 6600 8853
= 7827 8852
+ 796 8857
= 7747 8985
= 8764 0
+ 8985 0
= 8794 8988
imp 8987 8989
imp 8986 8990
= 7113 8
= 8771 0
= 8807 11
imp 8993 8994
imp 8992 8995
all 8996
+ 2270 113
= 8998 8
+ 8998 20
= 9000 11
imp 281 9001
imp 8999 9002
all 9003
all 9004
spec 351 7827 689
spec 9005 6600 9006
spec 8997 8852 9007
spec 8991 8853 9008
= 7747 0
+ 54 7099
+ 61 2009
+ 9011 9012
+ 7099 2009
= 9014 7099
+ 355 1060
+ 8857 9016
= 9017 8857
+ 54 8857
+ 61 9016
+ 9019 9020
= 9021 8862
imp 9018 9022
imp 955 9023
= 4078 8
+ 54 3277
+ 61 2722
+ 9026 9027
= 9028 843
imp 9025 9029
imp 955 9030
all 9031
= 4080 8
+ 3401 3691
= 9034 372
imp 9033 9035
imp 968 9036
all 9037
all 9038
+ 3409 976
= 9040 372
imp 8891 9041
imp 968 9042
all 9043
all 9044
all 9045
spec 992 7099 1004
spec 9046 2009 9047
spec 9039 57 9048
spec 9032 7099 9049
spec 9024 0 9050
mp 955 9051 1010
+ 1534 1050
= 9053 1534
+ 1543 1060
= 9055 1543
+ 6995 1914
= 9057 6995
imp 9056 9058
imp 1143 9059
= 4117 8
+ 7003 1922
= 9062 1150
imp 9061 9063
imp 1143 9064
all 9065
= 4119 8
= 4121 372
imp 9067 9068
imp 1155 9069
all 9070
all 9071
+ 3453 871
= 9073 372
imp 8931 9074
imp 1155 9075
all 9076
all 9077
all 9078
spec 1176 1534 1177
spec 9079 1050 9080
spec 9072 1 9081
spec 9066 1534 9082
spec 9060 8 9083
mp 1143 9084 1183
= 1591 1542
+ 1593 1111
= 9087 1593
imp 9086 9088
imp 1143 9089
+ 1601 1119
= 9091 1150
imp 1600 9092
imp 1143 9093
all 9094
= 4155 8
= 4157 372
imp 9096 9097
imp 1155 9098
all 9099
all 9100
+ 3179 871
= 9102 372
imp 8963 9103
imp 1155 9104
all 9105
all 9106
all 9107
spec 1176 822 1177
spec 9108 1049 9109
spec 9101 1 9110
spec 9095 822 9111
spec 9090 20 9112
mp 1143 9113 1183
spec 1627 113 1647
mp 814 9115 906
mp 814 9116 906
mp 1585 9114 9117
mp 9054 9085 9118
mp 9015 9052 9119
= 0 9012
= 6610 9011
+ 806 8857
= 6634 9123
+ 9123 0
= 7747 9125
imp 105 9126
imp 9124 9127
= 2270 8
+ 2270 20
= 9130 11
imp 281 9131
imp 9129 9132
all 9133
all 9134
spec 351 6610 689
spec 9135 0 9136
spec 7117 9011 9137
spec 9128 9012 9138
+ 54 1482
+ 54 1384
+ 9140 9141
+ 1482 1384
= 9143 7099
+ 355 837
+ 355 1270
+ 9145 9146
= 9147 8857
+ 54 9145
+ 54 9146
+ 9149 9150
= 9151 9019
imp 9148 9152
imp 1143 9153
= 4320 8
+ 54 4213
+ 54 2955
+ 9156 9157
= 9158 1150
imp 9155 9159
imp 1143 9160
all 9161
= 4322 8
= 4325 372
imp 9163 9164
imp 1155 9165
all 9166
all 9167
+ 4232 113
= 9169 8
+ 4331 871
= 9171 372
imp 9170 9172
imp 1155 9173
all 9174
all 9175
all 9176
spec 1176 1482 1177
spec 9177 1384 9178
spec 9168 1 9179
spec 9162 7099 9180
spec 9154 0 9181
mp 1143 9182 1183
= 7132 1543
= 7134 6995
imp 9184 9185
imp 1143 9186
= 7140 1150
imp 7139 9188
imp 1143 9189
all 9190
= 4364 8
= 4366 372
imp 9192 9193
imp 1155 9194
all 9195
all 9196
+ 4231 113
= 9198 8
+ 4372 871
= 9200 372
imp 9199 9201
imp 1155 9202
all 9203
all 9204
all 9205
spec 1176 820 1177
spec 9206 1260 9207
spec 9197 1 9208
spec 9191 1534 9209
spec 9187 8 9210
mp 1143 9211 1183
= 7167 1542
= 7169 1593
imp 9213 9214
imp 1143 9215
= 7175 1150
imp 7174 9217
imp 1143 9218
all 9219
= 4405 8
= 4407 372
imp 9221 9222
imp 1155 9223
all 9224
all 9225
+ 4230 113
= 9227 8
+ 4413 871
= 9229 372
imp 9228 9230
imp 1155 9231
all 9232
all 9233
all 9234
spec 1176 819 1177
spec 9235 816 9236
spec 9226 1 9237
spec 9220 822 9238
spec 9216 20 9239
mp 1143 9240 1183
spec 4447 113 4459
mp 814 9242 906
mp 955 9243 1010
mp 7162 9241 9244
mp 7127 9212 9245
mp 9144 9183 9246
= 57 9141
= 113 9140
+ 806 9145
= 128 9250
+ 9250 0
= 6634 9252
imp 1405 9253
imp 9251 9254
= 2242 11
imp 1405 9256
imp 3817 9257
all 9258
spec 3828 57 3829
spec 9259 9140 9260
spec 9255 9141 9261
= 0 9250
= 9250 0
+ 1 1482
+ 1 9145
= 9266 5
= 9145 0
+ 1 837
= 9269 5
= 837 0
+ 1 836
= 9272 5
= 836 0
= 836 2
refl 819
law 9276
subst 9275 818 113 3881 9277
subst 9274 3848 113 3850 9278
refl 1491
law 9280
subst 9273 819 113 9279 9281
+ 0 836
= 837 9283
refl 820
law 9285
subst 9284 355 1 1221 9286
subst 9271 1491 727 9282 9287
subst 9271 727 113 3835 9288
refl 1487
law 9290
subst 9270 820 113 9289 9291
+ 0 837
= 9145 9293
refl 1482
law 9295
subst 9294 806 1 1231 9296
subst 9268 1487 727 9292 9297
subst 9268 727 113 3835 9298
refl 9265
law 9300
subst 9267 1482 113 9299 9301
+ 0 9145
= 9250 9303
refl 9140
law 9305
subst 9304 54 1 1468 9306
subst 9264 9265 727 9302 9307
subst 9264 727 113 3835 9308
subst 9263 9140 113 9309 9306
mp 9249 9262 9310
spec 1408 1384 1410
= 57 1260
spec 1414 1260 1420
= 57 816
spec 1424 816 1430
spec 4583 57 4589
mp 1422 9317 1433
mp 9315 9316 9318
mp 9313 9314 9319
mp 1385 9312 9320
mp 9248 9311 9321
subst 7107 9142 9011 9247 9322
mp 9122 9139 9323
+ 796 9016
= 0 9325
= 9325 0
+ 0 2009
+ 8 9016
= 9329 11
= 9016 0
+ 1 1050
+ 1 1060
= 9333 5
= 1060 0
+ 1 1059
= 9336 5
= 1059 0
= 1059 2
refl 1049
law 9340
subst 9339 815 1 3941 9341
subst 9338 1142 1 1215 9342
refl 1217
law 9344
subst 9337 1049 1 9343 9345
+ 0 1059
= 1060 9347
refl 1050
law 9349
subst 9348 355 1 1221 9350
subst 9335 1217 1142 9346 9351
subst 9335 1142 1 1215 9352
refl 9332
law 9354
subst 9334 1050 1 9353 9355
+ 0 1060
= 9016 9357
refl 2009
law 9359
subst 9358 806 1 1231 9360
subst 9331 9332 1142 9356 9361
subst 9331 1142 1 1215 9362
refl 9328
law 9364
subst 9330 2009 1 9363 9365
+ 0 9016
= 9325 9367
refl 9012
law 9369
subst 9368 61 0 1242 9370
subst 9327 9328 2 9366 9371
subst 9327 2 0 1209 9372
subst 9326 9012 0 9373 9370
mp 9121 9324 9374
subst 9010 9013 8852 9120 9375
mp 8984 9009 9376
+ 57 6599
+ 57 6671
= 9379 0
+ 796 1261
+ 54 9381
+ 9141 9382
+ 1384 9381
= 9384 1017
+ 797 1271
+ 9146 9386
= 9387 8858
+ 54 9386
+ 9150 9389
= 9390 8863
imp 9388 9391
imp 1143 9392
+ 818 1282
+ 2955 9394
= 9395 8
+ 54 9394
+ 9157 9397
= 9398 1150
imp 9396 9399
imp 1143 9400
all 9401
+ 835 2385
+ 2965 9403
= 9404 8
+ 54 9403
+ 3086 9406
= 9407 372
imp 9405 9408
imp 1155 9409
all 9410
all 9411
+ 2983 113
= 9413 8
+ 3094 871
= 9415 372
imp 9414 9416
imp 1155 9417
all 9418
all 9419
all 9420
spec 1176 1384 1177
spec 9421 9381 9422
spec 9412 1 9423
spec 9402 1017 9424
spec 9393 0 9425
mp 1143 9426 1183
= 1272 834
+ 1274 7479
= 9429 840
imp 9428 9430
imp 955 9431
+ 1285 7487
= 9433 843
imp 1284 9434
imp 955 9435
all 9436
+ 1293 2385
= 9438 8
+ 61 2385
+ 1296 9440
= 9441 372
imp 9439 9442
imp 968 9443
all 9444
all 9445
+ 2982 113
= 9447 8
+ 3137 976
= 9449 372
imp 9448 9450
imp 968 9451
all 9452
all 9453
all 9454
spec 992 1260 1004
spec 9455 1261 9456
spec 9446 57 9457
spec 9437 817 9458
spec 9432 8 9459
mp 955 9460 1010
= 1320 833
= 1324 921
imp 9462 9463
imp 955 9464
= 1333 843
imp 1330 9466
imp 955 9467
all 9468
+ 866 1082
= 9470 8
+ 1339 2610
= 9472 372
imp 9471 9473
imp 968 9474
all 9475
all 9476
+ 2981 113
= 9478 8
+ 3180 976
= 9480 372
imp 9479 9481
imp 968 9482
all 9483
all 9484
all 9485
spec 992 816 1004
spec 9486 1049 9487
spec 9477 57 9488
spec 9469 816 9489
spec 9465 20 9490
mp 955 9491 1010
spec 1356 113 1376
mp 1143 9493 1183
mp 814 9494 906
mp 1313 9492 9495
mp 1263 9461 9496
mp 9385 9427 9497
= 6599 9382
+ 806 9146
= 57 9500
+ 9500 0
= 9379 9502
imp 7589 9503
imp 9501 9504
= 6693 0
+ 57 6693
= 9507 11
imp 9506 9508
imp 1390 9509
all 9510
spec 1399 6599 1400
spec 9511 9141 9512
spec 9505 9382 9513
mp 9248 9514 9321
+ 54 1190
+ 54 1438
+ 9516 9517
+ 1190 1438
= 9519 9381
+ 797 1060
+ 355 1271
+ 9521 9522
= 9523 9386
+ 54 9521
+ 54 9522
+ 9525 9526
= 9527 9389
imp 9524 9528
imp 1143 9529
+ 3273 2373
= 9531 8
+ 54 3273
+ 54 2373
+ 9533 9534
= 9535 1150
imp 9532 9536
imp 1143 9537
all 9538
+ 3284 2386
= 9540 8
+ 3690 2518
= 9542 372
imp 9541 9543
imp 1155 9544
all 9545
all 9546
+ 3298 113
= 9548 8
+ 3698 871
= 9550 372
imp 9549 9551
imp 1155 9552
all 9553
all 9554
all 9555
spec 1176 1190 1177
spec 9556 1438 9557
spec 9547 1 9558
spec 9539 9381 9559
spec 9530 0 9560
mp 1143 9561 1183
= 7615 1271
= 7617 7479
imp 9563 9564
imp 814 9565
= 7623 843
imp 7622 9567
imp 814 9568
all 9569
= 6152 8
+ 1086 2564
= 9572 372
imp 9571 9573
imp 848 9574
all 9575
all 9576
+ 2742 113
= 9578 8
+ 3452 871
= 9580 372
imp 9579 9581
imp 848 9582
all 9583
all 9584
all 9585
spec 887 1050 900
spec 9586 1261 9587
spec 9577 57 9588
spec 9570 1261 9589
spec 9566 8 9590
mp 814 9591 906
= 7642 1059
= 7644 1323
imp 9593 9594
imp 955 9595
= 7650 843
imp 7649 9597
imp 955 9598
all 9599
= 3759 8
= 6187 372
imp 9601 9602
imp 968 9603
all 9604
all 9605
+ 2409 113
= 9607 8
+ 2895 976
= 9609 372
imp 9608 9610
imp 968 9611
all 9612
all 9613
all 9614
spec 992 1049 1004
spec 9615 1049 9616
spec 9606 57 9617
spec 9600 1049 9618
spec 9596 20 9619
mp 955 9620 1010
spec 3788 113 3800
mp 1143 9622 1183
mp 1143 9623 1183
mp 7637 9621 9624
mp 7610 9592 9625
mp 9520 9562 9626
= 20 9517
= 8 9516
+ 806 9521
= 20 9630
+ 9630 0
= 6671 9632
imp 632 9633
imp 9631 9634
= 6693 11
imp 1024 9636
imp 280 9637
all 9638
= 134 11
imp 281 9640
imp 625 9641
all 9642
all 9643
spec 351 8 689
spec 9644 20 9645
spec 9639 9516 9646
spec 9635 9517 9647
= 0 9630
= 9630 0
+ 1 1190
+ 1 9521
= 9652 5
= 9521 0
+ 20 1060
= 9655 28
refl 1211
law 9657
subst 9656 1050 1 9353 9658
= 9521 9357
refl 1190
law 9661
subst 9660 796 8 1457 9662
subst 9654 1211 1447 9659 9663
subst 9654 1447 8 1449 9664
refl 9651
law 9666
subst 9653 1190 8 9665 9667
+ 0 9521
= 9630 9669
refl 9516
law 9671
subst 9670 54 1 1468 9672
subst 9650 9651 1441 9668 9673
subst 9650 1441 8 1442 9674
subst 9649 9516 8 9675 9672
mp 9629 9648 9676
+ 806 9522
= 0 9678
= 9678 0
+ 1 1438
+ 1 9522
= 9682 5
= 9522 0
+ 1 1271
= 9685 5
= 1271 0
+ 113 1059
= 9688 114
refl 1451
law 9690
subst 9689 1049 1 9343 9691
= 1271 9347
refl 1261
law 9694
subst 9693 797 20 1498 9695
subst 9687 1451 1494 9692 9696
subst 9687 1494 20 1496 9697
refl 1444
law 9699
subst 9686 1261 20 9698 9700
+ 0 1271
= 9522 9702
refl 1438
law 9704
subst 9703 806 1 1231 9705
subst 9684 1444 735 9701 9706
subst 9684 735 20 1485 9707
refl 9681
law 9709
subst 9683 1438 20 9708 9710
+ 0 9522
= 9678 9712
refl 9517
law 9714
subst 9713 54 1 1468 9715
subst 9680 9681 735 9711 9716
subst 9680 735 20 1485 9717
subst 9679 9517 20 9718 9715
mp 9628 9677 9719
subst 7589 9518 9382 9627 9720
mp 9499 9515 9721
subst 9380 9383 8853 9498 9722
spec 353 6599 689
subst 8987 9378 8853 9723 9724
mp 8983 9377 9725
subst 8851 8854 8849 8982 9726
refl 8838
law 9728
subst 8850 8838 8849 9727 9729
+ 54 8848
+ 9731 9012
+ 8848 2009
= 9733 8848
+ 8860 9016
= 9735 8860
+ 54 8860
+ 9737 9020
= 9738 8865
imp 9736 9739
imp 955 9740
= 4885 8
+ 54 2362
+ 9743 9027
= 9744 843
imp 9742 9745
imp 955 9746
all 9747
= 4887 8
+ 54 2391
+ 9750 3691
= 9751 372
imp 9749 9752
imp 968 9753
all 9754
all 9755
+ 4798 113
= 9757 8
+ 54 4798
+ 9759 976
= 9760 372
imp 9758 9761
imp 968 9762
all 9763
all 9764
all 9765
spec 992 8848 1004
spec 9766 2009 9767
spec 9756 57 9768
spec 9748 8848 9769
spec 9741 0 9770
mp 955 9771 1010
+ 8399 1050
= 9773 8399
+ 8408 1060
= 9775 8408
+ 8911 1914
= 9777 8911
imp 9776 9778
imp 814 9779
= 4926 8
+ 61 2361
+ 9782 1922
= 9783 843
imp 9781 9784
imp 814 9785
all 9786
= 4928 8
= 4930 372
imp 9788 9789
imp 848 9790
all 9791
all 9792
+ 4797 113
= 9794 8
+ 4936 871
= 9796 372
imp 9795 9797
imp 848 9798
all 9799
all 9800
all 9801
spec 887 8399 900
spec 9802 1050 9803
spec 9793 57 9804
spec 9787 8399 9805
spec 9780 8 9806
mp 814 9807 906
+ 8398 1049
= 9809 8398
+ 8407 1059
= 9811 8407
+ 8442 1111
= 9813 8442
imp 9812 9814
imp 814 9815
= 2605 8
+ 8450 1119
= 9818 843
imp 9817 9819
imp 814 9820
all 9821
= 2607 8
= 4967 372
imp 9823 9824
imp 848 9825
all 9826
all 9827
+ 2403 113
= 9829 8
+ 4971 871
= 9831 372
imp 9830 9832
imp 848 9833
all 9834
all 9835
all 9836
spec 887 8398 900
spec 9837 1049 9838
spec 9828 57 9839
spec 9822 8398 9840
spec 9816 20 9841
mp 814 9842 906
spec 2657 113 2680
mp 814 9844 906
mp 2652 9845 2683
mp 9810 9843 9846
mp 9774 9808 9847
mp 9734 9772 9848
= 8839 9731
+ 806 8860
= 8786 9851
+ 9851 0
= 8846 9853
imp 105 9854
imp 9852 9855
= 8805 8
+ 8805 20
= 9858 11
imp 281 9859
imp 9857 9860
all 9861
= 8825 8
+ 8825 20
= 9864 11
imp 281 9865
imp 9863 9866
all 9867
all 9868
spec 351 8839 689
spec 9869 0 9870
spec 9862 9731 9871
spec 9856 9012 9872
= 8786 0
+ 57 8792
+ 57 8785
= 9876 0
+ 796 823
+ 54 9878
+ 9141 9879
+ 1384 9878
= 9881 8848
+ 797 8509
+ 9146 9883
= 9884 8860
+ 54 9883
+ 9150 9886
= 9887 9737
imp 9885 9888
imp 1143 9889
= 5139 8
+ 54 5033
+ 9157 9892
= 9893 1150
imp 9891 9894
imp 1143 9895
all 9896
= 5141 8
+ 54 5041
+ 3086 9899
= 9900 372
imp 9898 9901
imp 1155 9902
all 9903
all 9904
spec 9421 9878 9422
spec 9905 1 9906
spec 9897 8848 9907
spec 9890 0 9908
mp 1143 9909 1183
+ 1260 823
= 9911 8399
+ 1270 8509
= 9913 8408
+ 61 8509
+ 1274 9915
= 9916 8911
imp 9914 9917
imp 955 9918
= 5181 8
+ 61 5032
+ 1285 9921
= 9922 843
imp 9920 9923
imp 955 9924
all 9925
= 5183 8
= 5186 372
imp 9927 9928
imp 968 9929
all 9930
all 9931
spec 9455 823 9456
spec 9932 57 9933
spec 9926 8399 9934
spec 9919 8 9935
mp 955 9936 1010
+ 816 822
= 9938 8398
+ 833 1542
= 9940 8407
+ 1322 8552
= 9942 8442
imp 9941 9943
imp 955 9944
= 5223 8
+ 1331 8559
= 9947 843
imp 9946 9948
imp 955 9949
all 9950
= 5225 8
= 5228 372
imp 9952 9953
imp 968 9954
all 9955
all 9956
spec 9486 822 9487
spec 9957 57 9958
spec 9951 8398 9959
spec 9945 20 9960
mp 955 9961 1010
spec 5268 113 5280
mp 955 9963 1010
mp 3213 9964 3241
mp 9939 9962 9965
mp 9912 9937 9966
mp 9882 9910 9967
= 8792 9879
= 8785 0
= 9876 9502
imp 9970 9971
imp 9501 9972
= 8804 0
+ 57 8804
= 9975 11
imp 9974 9976
imp 1390 9977
all 9978
spec 1399 8792 1400
spec 9979 9141 9980
spec 9973 9879 9981
mp 9248 9982 9321
+ 9382 9011
+ 9381 7099
= 9985 9878
+ 9386 8857
= 9987 9883
+ 9389 9019
= 9989 9886
imp 9988 9990
imp 1143 9991
+ 9394 3277
= 9993 8
+ 9397 9026
= 9995 1150
imp 9994 9996
imp 1143 9997
all 9998
+ 9403 3287
= 10000 8
+ 9406 3401
= 10002 372
imp 10001 10003
imp 1155 10004
all 10005
all 10006
+ 852 2410
+ 10008 113
= 10009 8
+ 54 10008
+ 10011 871
= 10012 372
imp 10010 10013
imp 1155 10014
all 10015
all 10016
all 10017
spec 1176 9381 1177
spec 10018 7099 10019
spec 10007 1 10020
spec 9999 9878 10021
spec 9992 0 10022
mp 1143 10023 1183
+ 1261 1534
= 10025 823
+ 1271 1543
= 10027 8509
+ 7479 6995
= 10029 9915
imp 10028 10030
imp 814 10031
+ 1282 1553
= 10033 8
+ 7487 7003
= 10035 843
imp 10034 10036
imp 814 10037
all 10038
+ 2385 1565
= 10040 8
+ 9440 3445
= 10042 372
imp 10041 10043
imp 848 10044
all 10045
all 10046
+ 2410 113
= 10048 8
+ 61 2410
+ 10050 871
= 10051 372
imp 10049 10052
imp 848 10053
all 10054
all 10055
all 10056
spec 887 1261 900
spec 10057 1534 10058
spec 10047 57 10059
spec 10039 823 10060
spec 10032 8 10061
mp 814 10062 906
+ 1049 822
= 10064 822
+ 1059 1542
= 10066 1542
+ 1323 1593
= 10068 8552
imp 10067 10069
imp 814 10070
= 3485 8
+ 1332 1601
= 10073 843
imp 10072 10074
imp 814 10075
all 10076
= 3487 8
+ 2610 1610
= 10079 372
imp 10078 10080
imp 848 10081
all 10082
all 10083
+ 2619 871
= 10085 372
imp 9608 10086
imp 848 10087
all 10088
all 10089
all 10090
spec 887 1049 900
spec 10091 822 10092
spec 10084 57 10093
spec 10077 822 10094
spec 10071 20 10095
mp 814 10096 906
spec 3527 113 3539
mp 955 10098 1010
mp 955 10099 1010
mp 10065 10097 10100
mp 10026 10063 10101
mp 9986 10024 10102
+ 806 9386
= 6671 10104
+ 10104 0
= 8785 10106
imp 7107 10107
imp 10105 10108
= 6693 8
= 2242 0
= 8804 11
imp 10111 10112
imp 10110 10113
all 10114
= 8823 8
+ 8823 20
= 10117 11
imp 281 10118
imp 10116 10119
all 10120
all 10121
spec 351 6599 689
spec 10122 6610 10123
spec 10115 9382 10124
spec 10109 9011 10125
mp 9499 10126 9721
mp 9122 10127 9323
subst 9970 9984 9879 10103 10128
mp 9969 9983 10129
subst 9877 9880 9731 9968 10130
spec 353 8792 689
subst 9874 9875 9731 10131 10132
mp 9850 9873 10133
mp 9121 10134 9374
subst 8847 9732 8849 9849 10135
subst 8847 8849 8838 9730 10136
mp 8844 8845 10137
intro 10138
mp 8803 8842 10139
+ 7747 0
= 10141 6671
imp 10142 95
all 10143
imp 10144 95
+ 7113 0
= 10146 6693
imp 10147 95
all 10148
imp 10149 95
+ 6693 8
= 8812 10151
imp 10152 95
all 10153
imp 10154 95
imp 8776 10155
imp 10150 10156
+ 8998 0
= 10158 8823
imp 10159 95
all 10160
imp 10161 95
+ 9000 0
+ 8823 8
= 10163 10164
imp 10165 95
all 10166
imp 10167 95
imp 109 10168
imp 10162 10169
all 10170
+ 2301 128
+ 10172 0
= 10173 113
imp 10174 95
all 10175
imp 10176 95
+ 10172 20
+ 10178 0
= 10179 136
imp 10180 95
all 10181
imp 10182 95
imp 109 10183
imp 10177 10184
all 10185
all 10186
spec 145 7827 689
spec 10187 6599 10188
spec 10171 6600 10189
spec 10157 6610 10190
= 10146 8
imp 10192 95
all 10193
imp 10194 95
imp 9010 10195
spec 111 7827 689
spec 10196 6599 10197
mp 8755 10198 689
mp 10145 10191 10199
mp 8769 10200 689
mp 8799 10140 10201
mp 8791 8793 10202
intro 10203
mp 8770 8784 10204
intro 10205
gen 10206
gen 10207
gen 10208
gen 10209
spec 8763 563 10210
spec 8754 539 10211
spec 8746 237 10212
spec 8740 8 10213
mp 589 10214 689
mp 586 689 10215
mp 626 8736 10216
intro 10217
= 10 2177
imp 10219 95
all 10220
imp 10221 95
= 5 2177
imp 10223 95
all 10224
imp 10225 95
imp 10222 10226
= 10 6647
imp 10228 95
all 10229
imp 10230 95
= 5 6647
imp 10232 95
all 10233
imp 10234 95
imp 10231 10235
all 10236
s 6647
+ 10238 0
= 10239 1
imp 10240 95
all 10241
imp 10242 95
imp 10243 95
s 6610
+ 10245 0
= 10246 8
imp 10247 95
all 10248
imp 10249 95
imp 10250 95
imp 10251 6618
+ 8 57
spec 343 10253 689
spec 10252 1 10254
= 221 1
imp 10256 95
all 10257
imp 10258 95
spec 173 1 689
= 221 10238
imp 10261 95
all 10262
imp 10263 95
= 221 10245
imp 10265 95
all 10266
imp 10267 95
imp 10250 225
imp 10268 10269
imp 109 225
imp 471 10271
all 10272
s 10253
spec 126 57 689
spec 10273 10274 10275
spec 10270 1 10276
+ 57 1250
= 10278 10274
spec 10262 1250 689
+ 57 1251
= 10281 0
+ 796 609
+ 54 10283
= 0 10238
= 10238 0
+ 57 10253
+ 57 6647
= 10288 0
+ 806 57
+ 54 10290
+ 796 57
+ 54 10292
+ 10291 10293
+ 10290 10292
= 10295 10283
+ 803 798
= 10297 8392
+ 54 803
+ 54 798
+ 10299 10300
+ 54 8392
= 10301 10302
imp 10298 10303
imp 1143 10304
= 9938 8
+ 1314 1586
= 10307 1150
imp 10306 10308
imp 1143 10309
all 10310
= 9940 8
+ 1322 1593
= 10313 372
imp 10312 10314
imp 1155 10315
all 10316
all 10317
+ 850 113
= 10319 8
+ 1331 871
= 10321 372
imp 10320 10322
imp 1155 10323
all 10324
all 10325
all 10326
spec 1176 10290 1177
spec 10327 10292 10328
spec 10318 1 10329
spec 10311 10283 10330
spec 10305 0 10331
mp 1143 10332 1183
spec 5268 8 5280
mp 955 10334 1010
mp 3213 10335 3241
mp 10296 10333 10336
= 10253 10293
= 57 10291
= 6647 0
+ 1253 0
= 10288 10341
imp 10340 10342
imp 1404 10343
+ 57 6610
= 10345 11
imp 7101 10346
imp 1390 10347
all 10348
spec 1399 10253 1400
spec 10349 10291 10350
spec 10344 10293 10351
= 57 10290
spec 1408 10290 1410
spec 1414 57 1420
mp 1422 10355 1433
mp 10353 10354 10356
mp 10339 10352 10357
+ 796 1
+ 54 10359
+ 10360 10291
+ 10359 10290
= 10362 10292
+ 54 807
+ 10364 10299
= 10365 10300
imp 7160 10366
imp 1143 10367
= 7161 8
= 7163 1150
imp 10369 10370
imp 1143 10371
all 10372
= 7169 372
imp 7168 10374
imp 1155 10375
all 10376
all 10377
+ 853 113
= 10379 8
+ 931 871
= 10381 372
imp 10380 10382
imp 1155 10383
all 10384
all 10385
all 10386
spec 1176 10359 1177
spec 10387 10290 10388
spec 10378 1 10389
spec 10373 10292 10390
spec 10368 0 10391
mp 1143 10392 1183
spec 4447 8 4459
mp 814 10394 906
mp 955 10395 1010
mp 10363 10393 10396
= 8 10360
= 20 808
+ 808 0
= 6647 10400
imp 1405 10401
imp 10399 10402
= 6610 11
imp 1405 10404
imp 280 10405
all 10406
spec 9644 57 9645
spec 10407 10360 10408
spec 10403 10291 10409
= 0 808
= 808 0
+ 1 10359
= 1490 5
= 807 0
= 807 2
refl 10359
law 10417
subst 10416 796 8 1457 10418
subst 10415 1447 8 1449 10419
refl 10413
law 10421
subst 10414 10359 8 10420 10422
+ 0 807
= 808 10424
refl 10360
law 10426
subst 10425 54 1 1468 10427
subst 10412 10413 1441 10423 10428
subst 10412 1441 8 1442 10429
subst 10411 10360 8 10430 10427
mp 10398 10410 10431
mp 10339 10432 10357
subst 10340 10361 10293 10397 10433
mp 10338 10358 10434
subst 10289 10294 10284 10337 10435
spec 353 10253 689
subst 10286 10287 10284 10436 10437
refl 10274
law 10439
subst 10285 10274 10284 10438 10440
= 1250 10293
= 10281 10341
imp 1252 10443
imp 1404 10444
= 974 0
+ 57 974
= 10447 11
imp 10446 10448
imp 1390 10449
all 10450
spec 1399 1250 1400
spec 10451 10291 10452
spec 10445 10293 10453
= 813 0
+ 806 1
+ 54 10456
+ 10291 10457
+ 10290 10456
= 10459 10290
+ 54 1042
+ 10299 10461
= 10462 10299
imp 1311 10463
imp 1143 10464
= 1312 8
= 8203 1150
imp 10466 10467
imp 1143 10468
all 10469
= 8207 372
imp 1321 10471
imp 1155 10472
all 10473
all 10474
spec 10327 10456 10328
spec 10475 1 10476
spec 10470 10290 10477
spec 10465 0 10478
mp 1143 10479 1183
spec 1356 8 1376
mp 1143 10481 1183
mp 814 10482 906
mp 10460 10480 10483
= 1 10457
= 813 10341
imp 2030 10486
imp 1404 10487
= 813 11
imp 2030 10489
imp 1390 10490
all 10491
spec 1399 1 1400
spec 10492 10291 10493
spec 10488 10457 10494
mp 10339 10495 10357
= 1 10456
spec 2032 10456 2033
spec 2037 1 2038
mp 2040 10499 2046
mp 10497 10498 10500
mp 10485 10496 10501
subst 10455 10458 10291 10484 10502
spec 353 1 689
subst 1405 813 10291 10503 10504
mp 10339 10454 10505
+ 10291 10360
+ 10290 10359
= 10508 10292
+ 10299 10364
= 10510 10300
imp 909 10511
imp 1143 10512
= 910 8
= 1722 1150
imp 10514 10515
imp 1143 10516
all 10517
= 1726 372
imp 920 10519
imp 1155 10520
all 10521
all 10522
spec 10327 10359 10328
spec 10523 1 10524
spec 10518 10292 10525
spec 10513 0 10526
mp 1143 10527 1183
spec 962 8 1008
mp 955 10529 1010
mp 814 10530 906
mp 10509 10528 10531
= 1251 10341
imp 281 10533
imp 1404 10534
spec 1394 10291 1401
spec 10535 10360 10536
mp 10339 10537 10357
mp 10398 10538 10431
subst 1252 10507 10293 10532 10539
mp 10442 10506 10540
subst 10282 10294 10284 10337 10541
subst 10282 10284 10274 10441 10542
mp 10279 10280 10543
intro 10544
mp 10264 10277 10545
mp 10243 10546 689
mp 10259 10260 10547
intro 10548
mp 10244 10255 10549
intro 10550
gen 10551
gen 10552
spec 10237 563 10553
spec 10227 539 10554
mp 6570 10555 689
mp 607 689 10556
mp 183 10218 10557
intro 10558
+ 563 0
= 10560 57
imp 10561 95
all 10562
imp 10563 95
imp 2169 8739
imp 699 10565
imp 10564 10566
+ 533 0
= 10568 57
imp 10569 95
all 10570
imp 10571 95
+ 563 8
= 10573 2177
imp 10574 8744
imp 710 10575
imp 10572 10576
all 10577
= 10 2189
imp 10579 95
all 10580
imp 10581 95
= 21 2190
imp 2211 95
all 10584
imp 10585 95
imp 10583 10586
imp 10582 10587
imp 656 10588
all 10589
all 10590
= 21 2207
imp 2229 95
all 10593
imp 10594 95
imp 10592 10595
imp 449 10596
imp 656 10597
all 10598
all 10599
all 10600
= 21 6634
imp 2245 95
all 10603
imp 10604 95
imp 10602 10605
imp 449 10606
imp 656 10607
all 10608
all 10609
all 10610
all 10611
s 2228
+ 10613 0
= 10614 2242
imp 10615 95
all 10616
imp 10617 95
imp 10618 95
s 2271
+ 10620 0
= 10621 8
imp 10622 95
all 10623
imp 10624 95
imp 10625 95
= 11 2271
imp 10627 95
all 10628
imp 10629 95
imp 10626 10630
+ 8 113
spec 343 10632 689
spec 10631 6634 10633
+ 57 128
+ 10635 345
+ 10636 2242
s 10637
+ 10638 0
= 10639 10637
imp 10640 95
all 10641
imp 10642 95
+ 974 21
+ 10644 6634
spec 173 10645 689
+ 113 9
+ 10647 2242
+ 10648 10613
+ 10649 0
= 10650 10637
imp 10651 95
all 10652
imp 10653 95
= 10639 10649
imp 10655 95
all 10656
imp 10657 95
+ 888 365
+ 10659 2270
s 10660
+ 10661 0
+ 128 160
+ 10663 2270
+ 10664 10620
= 10662 10665
imp 10666 95
all 10667
imp 10668 95
+ 10665 0
= 10670 8
imp 10671 95
all 10672
imp 10673 95
= 10662 8
imp 10675 95
all 10676
imp 10677 95
imp 10674 10678
imp 10669 10679
+ 57 362
+ 10681 2309
+ 10682 2301
s 10683
+ 10684 0
= 10685 20
imp 10686 95
all 10687
imp 10688 95
= 10685 8
imp 10690 95
all 10691
imp 10692 95
imp 109 10693
imp 10689 10694
all 10695
+ 20 185
+ 10697 6634
s 10632
+ 10698 10699
s 10645
spec 126 10701 689
spec 10696 10700 10702
spec 10680 10645 10703
+ 10701 0
= 10705 10700
spec 10656 0 689
+ 10638 8
= 10708 0
+ 797 8256
+ 796 10710
+ 61 10711
= 0 10649
= 10649 0
+ 815 8407
+ 797 10715
+ 806 10716
+ 61 10717
+ 355 834
+ 796 10719
+ 54 10720
+ 10718 10721
+ 10717 10720
= 10723 10711
+ 355 2369
+ 815 851
+ 797 10726
+ 10725 10727
+ 818 8266
+ 797 10729
= 10728 10730
+ 61 10725
+ 54 10727
+ 10732 10733
+ 61 10730
= 10734 10735
imp 10731 10736
imp 814 10737
+ 815 2382
+ 832 867
+ 818 10740
+ 10739 10741
= 10742 8
+ 61 10739
+ 54 10741
+ 10744 10745
= 10746 843
imp 10743 10747
imp 814 10748
all 10749
+ 832 2405
+ 1563 2981
+ 849 10752
+ 835 10753
+ 10751 10754
= 10755 8
+ 61 10751
+ 54 10754
+ 10757 10758
= 10759 372
imp 10756 10760
imp 848 10761
all 10762
all 10763
+ 849 2426
+ 10765 113
= 10766 8
+ 61 10765
+ 10768 871
= 10769 372
imp 10767 10770
imp 848 10771
all 10772
all 10773
all 10774
spec 887 10717 900
spec 10775 10720 10776
spec 10764 57 10777
spec 10750 10711 10778
spec 10738 0 10779
mp 814 10780 906
+ 10716 10719
= 10782 10710
+ 2369 10726
= 10784 10729
+ 54 2369
+ 61 10726
+ 10786 10787
+ 61 10729
= 10788 10789
imp 10785 10790
imp 955 10791
+ 2382 10740
= 10793 8
+ 54 2382
+ 61 10740
+ 10795 10796
= 10797 843
imp 10794 10798
imp 955 10799
all 10800
+ 2405 10753
= 10802 8
+ 54 2405
+ 61 10753
+ 10804 10805
= 10806 372
imp 10803 10807
imp 968 10808
all 10809
all 10810
+ 2426 113
= 10812 8
+ 54 2426
+ 10814 976
= 10815 372
imp 10813 10816
imp 968 10817
all 10818
all 10819
all 10820
spec 992 10716 1004
spec 10821 10719 10822
spec 10811 57 10823
spec 10801 10710 10824
spec 10792 8 10825
mp 955 10826 1010
+ 10715 834
= 10828 8256
+ 2368 851
= 10830 8266
+ 61 2368
+ 10832 1075
+ 61 8266
= 10833 10834
imp 10831 10835
imp 814 10836
+ 2381 867
= 10838 8
+ 2563 6920
= 10840 843
imp 10839 10841
imp 814 10842
all 10843
+ 2404 10752
= 10845 8
+ 54 10752
+ 2572 10847
= 10848 372
imp 10846 10849
imp 848 10850
all 10851
all 10852
+ 2425 113
= 10854 8
+ 2581 871
= 10856 372
imp 10855 10857
imp 848 10858
all 10859
all 10860
all 10861
spec 887 10715 900
spec 10862 834 10863
spec 10853 57 10864
spec 10844 8256 10865
spec 10837 20 10866
mp 814 10867 906
+ 8407 833
= 10869 8255
+ 2360 850
= 10871 8265
+ 54 2360
+ 10873 930
= 10874 8312
imp 10872 10875
imp 955 10876
+ 2380 866
= 10878 8
+ 2609 940
= 10880 843
imp 10879 10881
imp 955 10882
all 10883
+ 2403 2981
= 10885 8
+ 61 2981
+ 2618 10887
= 10888 372
imp 10886 10889
imp 968 10890
all 10891
all 10892
+ 2424 113
= 10894 8
+ 2627 976
= 10896 372
imp 10895 10897
imp 968 10898
all 10899
all 10900
all 10901
spec 992 8407 1004
spec 10902 833 10903
spec 10893 57 10904
spec 10884 8255 10905
spec 10877 113 10906
mp 955 10907 1010
+ 2653 956
= 10909 8023
imp 8020 10910
imp 814 10911
= 10909 843
imp 8027 10913
imp 814 10914
all 10915
= 10909 372
imp 8027 10917
imp 848 10918
all 10919
all 10920
spec 2676 57 2677
spec 10921 57 10922
spec 10916 6719 10923
spec 10912 128 10924
mp 814 10925 906
mp 8020 10926 6861
mp 10870 10908 10927
mp 10829 10868 10928
mp 10783 10827 10929
mp 10724 10781 10930
= 10699 10721
= 10698 10718
+ 796 10725
= 10648 10934
= 10613 0
+ 10934 0
= 10649 10937
imp 10936 10938
imp 10935 10939
= 10664 8
= 10620 0
= 10665 11
imp 10942 10943
imp 10941 10944
all 10945
+ 237 258
+ 10947 2301
= 10948 8
+ 10948 20
= 10950 11
imp 281 10951
imp 10949 10952
all 10953
all 10954
spec 351 10698 689
spec 10955 10699 10956
spec 10946 10718 10957
spec 10940 10721 10958
= 10648 0
+ 797 1270
+ 806 10961
+ 61 10962
+ 54 9123
+ 10963 10964
+ 10962 9123
= 10966 10717
+ 818 1281
+ 355 10968
+ 10969 3278
= 10970 10725
+ 61 10969
+ 54 3278
+ 10972 10973
= 10974 10732
imp 10971 10975
imp 814 10976
+ 835 1293
+ 815 10978
+ 10979 3288
= 10980 8
+ 61 10979
+ 10982 3356
= 10983 843
imp 10981 10984
imp 814 10985
all 10986
+ 852 2982
+ 832 10988
+ 10989 3302
= 10990 8
+ 61 10989
+ 10992 3364
= 10993 372
imp 10991 10994
imp 848 10995
all 10996
all 10997
+ 1563 3001
+ 849 10999
+ 11000 113
= 11001 8
+ 61 11000
+ 11003 871
= 11004 372
imp 11002 11005
imp 848 11006
all 11007
all 11008
all 11009
spec 887 10962 900
spec 11010 9123 11011
spec 10998 57 11012
spec 10987 10717 11013
spec 10977 0 11014
mp 814 11015 906
+ 10961 8857
= 11017 10716
+ 10968 3277
= 11019 2369
+ 54 10968
+ 11021 9026
= 11022 10786
imp 11020 11023
imp 1143 11024
+ 10978 3287
= 11026 8
+ 54 10978
+ 11028 3401
= 11029 1150
imp 11027 11030
imp 1143 11031
all 11032
+ 10988 3301
= 11034 8
+ 54 10988
+ 11036 3409
= 11037 372
imp 11035 11038
imp 1155 11039
all 11040
all 11041
+ 10999 113
= 11043 8
+ 54 10999
+ 11045 871
= 11046 372
imp 11044 11047
imp 1155 11048
all 11049
all 11050
all 11051
spec 1176 10961 1177
spec 11052 8857 11053
spec 11042 1 11054
spec 11033 10716 11055
spec 11025 8 11056
mp 1143 11057 1183
+ 1270 1543
= 11059 10715
+ 1281 1553
= 11061 2368
+ 8099 7003
= 11063 10832
imp 11062 11064
imp 814 11065
+ 1293 1565
= 11067 8
+ 61 1293
+ 11069 3445
= 11070 843
imp 11068 11071
imp 814 11072
all 11073
+ 2982 2977
= 11075 8
+ 61 2982
+ 11077 3453
= 11078 372
imp 11076 11079
imp 848 11080
all 11081
all 11082
+ 3001 113
= 11084 8
+ 61 3001
+ 11086 871
= 11087 372
imp 11085 11088
imp 848 11089
all 11090
all 11091
all 11092
spec 887 1270 900
spec 11093 1543 11094
spec 11083 57 11095
spec 11074 10715 11096
spec 11066 20 11097
mp 814 11098 906
+ 1331 1601
= 11100 10873
imp 5224 11101
imp 1143 11102
+ 1339 1610
= 11104 1150
imp 9952 11105
imp 1143 11106
all 11107
+ 3180 3179
= 11109 372
imp 5233 11110
imp 1155 11111
all 11112
all 11113
+ 3000 113
= 11115 8
+ 3189 871
= 11117 372
imp 11116 11118
imp 1155 11119
all 11120
all 11121
all 11122
spec 1176 833 1177
spec 11123 1542 11124
spec 11114 1 11125
spec 11108 8407 11126
spec 11103 113 11127
mp 1143 11128 1183
spec 5268 128 5280
mp 955 11130 1010
mp 3213 11131 3241
mp 9941 11129 11132
mp 11060 11099 11133
mp 11018 11058 11134
mp 10967 11016 11135
= 6634 10964
= 10697 10963
+ 796 10969
= 10647 11139
+ 11139 0
= 10648 11141
imp 10111 11142
imp 11140 11143
= 10663 8
= 10664 11
imp 4212 11146
imp 11145 11147
all 11148
= 10947 8
+ 10947 20
= 11151 11
imp 281 11152
imp 11150 11153
all 11154
all 11155
spec 351 10697 689
spec 11156 6634 11157
spec 11149 10963 11158
spec 11144 10964 11159
= 10647 0
+ 54 9630
+ 61 9500
+ 11162 11163
+ 9630 9500
= 11165 10962
+ 3575 2956
= 11167 10969
+ 54 3575
+ 61 2956
+ 11169 11170
= 11171 10972
imp 11168 11172
imp 955 11173
+ 3584 2966
= 11175 8
+ 61 2966
+ 3645 11177
= 11178 843
imp 11176 11179
imp 955 11180
all 11181
+ 3596 2984
= 11183 8
+ 61 2984
+ 3653 11185
= 11186 372
imp 11184 11187
imp 968 11188
all 11189
all 11190
+ 3609 113
= 11192 8
+ 3662 976
= 11194 372
imp 11193 11195
imp 968 11196
all 11197
all 11198
all 11199
spec 992 9630 1004
spec 11200 9500 11201
spec 11191 57 11202
spec 11182 10962 11203
spec 11174 0 11204
mp 955 11205 1010
+ 9521 9146
= 11207 10961
+ 3273 2955
= 11209 10968
+ 9533 9157
= 11211 11021
imp 11210 11212
imp 1143 11213
+ 3284 2965
= 11215 8
+ 3690 3086
= 11217 1150
imp 11216 11218
imp 1143 11219
all 11220
+ 3298 2983
= 11222 8
+ 3698 3094
= 11224 372
imp 11223 11225
imp 1155 11226
all 11227
all 11228
+ 3313 113
= 11230 8
+ 3707 871
= 11232 372
imp 11231 11233
imp 1155 11234
all 11235
all 11236
all 11237
spec 1176 9521 1177
spec 11238 9146 11239
spec 11229 1 11240
spec 11221 10961 11241
spec 11214 8 11242
mp 1143 11243 1183
+ 1060 1270
= 11245 1270
+ 1071 1281
= 11247 1281
+ 1074 1285
= 11249 8099
imp 11248 11250
imp 814 11251
+ 1083 1293
= 11253 8
+ 1086 1296
= 11255 843
imp 11254 11256
imp 814 11257
all 11258
+ 2742 2982
= 11260 8
+ 3452 3137
= 11262 372
imp 11261 11263
imp 848 11264
all 11265
all 11266
+ 2756 113
= 11268 8
+ 3461 871
= 11270 372
imp 11269 11271
imp 848 11272
all 11273
all 11274
all 11275
spec 887 1060 900
spec 11276 1270 11277
spec 11267 57 11278
spec 11259 1270 11279
spec 11252 20 11280
mp 814 11281 906
= 1109 833
= 1117 850
+ 1119 1331
= 11285 1331
imp 11284 11286
imp 1143 11287
+ 1082 866
= 11289 8
+ 1128 1339
= 11291 1150
imp 11290 11292
imp 1143 11293
all 11294
+ 2409 2981
= 11296 8
+ 2895 3180
= 11298 372
imp 11297 11299
imp 1155 11300
all 11301
all 11302
+ 2430 113
= 11304 8
+ 2901 871
= 11306 372
imp 11305 11307
imp 1155 11308
all 11309
all 11310
all 11311
spec 1176 1059 1177
spec 11312 833 11313
spec 11303 1 11314
spec 11295 833 11315
spec 11288 113 11316
mp 1143 11317 1183
spec 1148 128 1181
mp 1143 11319 1183
mp 955 11320 1010
mp 11283 11318 11321
mp 11246 11282 11322
mp 11208 11244 11323
mp 11166 11206 11324
= 185 11163
= 20 11162
= 113 3576
+ 3576 0
= 10647 11329
imp 8161 11330
imp 11328 11331
= 10663 11
imp 1192 11333
imp 625 11334
all 11335
spec 6234 185 6235
spec 11336 11162 11337
spec 11332 11163 11338
= 0 3576
= 3576 0
+ 1 9630
= 3840 5
= 3575 0
= 3844 5
= 3273 0
= 3851 114
= 1071 0
= 3855 5
= 1070 0
= 1070 2
refl 1059
law 11352
subst 11351 832 1 3870 11353
subst 11350 1142 1 1215 11354
refl 9336
law 11356
subst 11349 1059 1 11355 11357
+ 0 1070
= 1071 11359
refl 1060
law 11361
subst 11360 815 1 3941 11362
subst 11348 9336 1142 11358 11363
subst 11348 1142 1 1215 11364
refl 9655
law 11366
subst 11347 1060 1 11365 11367
+ 0 1071
= 3273 11369
refl 9521
law 11371
subst 11370 797 20 1498 11372
subst 11346 9655 1494 11368 11373
subst 11346 1494 20 1496 11374
refl 9652
law 11376
subst 11345 9521 20 11375 11377
+ 0 3273
= 3575 11379
refl 9630
law 11381
subst 11380 806 1 1231 11382
subst 11344 9652 735 11378 11383
subst 11344 735 20 1485 11384
refl 11342
law 11386
subst 11343 9630 20 11385 11387
+ 0 3575
= 3576 11389
refl 11162
law 11391
subst 11390 54 1 1468 11392
subst 11341 11342 735 11388 11393
subst 11341 735 20 1485 11394
subst 11340 11162 20 11395 11392
mp 11327 11339 11396
+ 54 9500
+ 806 9016
+ 61 11399
+ 11398 11400
+ 9500 11399
= 11402 9500
+ 2956 2723
= 11404 2956
+ 54 2956
+ 61 2723
+ 11406 11407
= 11408 11170
imp 11405 11409
imp 955 11410
+ 2966 2731
= 11412 8
+ 3041 2792
= 11414 843
imp 11413 11415
imp 955 11416
all 11417
+ 2984 2744
= 11419 8
+ 3049 2800
= 11421 372
imp 11420 11422
imp 968 11423
all 11424
all 11425
+ 3003 113
= 11427 8
+ 3058 976
= 11429 372
imp 11428 11430
imp 968 11431
all 11432
all 11433
all 11434
spec 992 9500 1004
spec 11435 11399 11436
spec 11426 57 11437
spec 11418 9500 11438
spec 11411 0 11439
mp 955 11440 1010
+ 9146 9016
= 11442 9146
+ 2955 2722
= 11444 2955
+ 54 2722
+ 9157 11446
= 11447 9157
imp 11445 11448
imp 1143 11449
+ 2965 2730
= 11451 8
+ 3086 2834
= 11453 1150
imp 11452 11454
imp 1143 11455
all 11456
+ 2983 2743
= 11458 8
+ 3094 2841
= 11460 372
imp 11459 11461
imp 1155 11462
all 11463
all 11464
+ 3002 113
= 11466 8
+ 3103 871
= 11468 372
imp 11467 11469
imp 1155 11470
all 11471
all 11472
all 11473
spec 1176 9146 1177
spec 11474 9016 11475
spec 11465 1 11476
spec 11457 9146 11477
spec 11450 8 11478
mp 1143 11479 1183
= 8183 1270
= 8190 1281
+ 1285 1922
= 11483 1285
imp 11482 11484
imp 1143 11485
+ 1293 1083
= 11487 8
+ 1296 1929
= 11489 1150
imp 11488 11490
imp 1143 11491
all 11492
+ 2982 2742
= 11494 8
+ 3137 2871
= 11496 372
imp 11495 11497
imp 1155 11498
all 11499
all 11500
+ 3146 871
= 11502 372
imp 11085 11503
imp 1155 11504
all 11505
all 11506
all 11507
spec 1176 1270 1177
spec 11508 1060 11509
spec 11501 1 11510
spec 11493 1270 11511
spec 11486 20 11512
mp 1143 11513 1183
= 1329 850
= 8212 1331
imp 11515 11516
imp 1143 11517
+ 1339 1128
= 11519 1150
imp 9471 11520
imp 1143 11521
all 11522
+ 2981 2409
= 11524 8
+ 3180 2895
= 11526 372
imp 11525 11527
imp 1155 11528
all 11529
all 11530
spec 11123 1059 11124
spec 11531 1 11532
spec 11523 833 11533
spec 11518 113 11534
mp 1143 11535 1183
spec 1356 128 1376
mp 1143 11537 1183
mp 814 11538 906
mp 9462 11536 11539
mp 11481 11514 11540
mp 11443 11480 11541
mp 11403 11441 11542
= 0 11400
= 57 11398
+ 2957 0
= 1250 11546
imp 105 11547
imp 4575 11548
spec 1398 11398 8228
spec 11549 11400 11550
spec 1408 9500 1410
= 57 9146
spec 1414 9146 1420
= 57 1270
spec 1424 1270 1430
= 57 833
spec 4583 833 4589
spec 4593 57 4599
mp 1422 11559 1433
mp 11557 11558 11560
mp 11555 11556 11561
mp 11553 11554 11562
mp 9501 11552 11563
mp 11545 11551 11564
= 0 2724
= 2724 0
+ 0 11399
= 4678 11
= 2723 0
+ 1 9016
= 4630 5
= 2722 0
= 3934 5
refl 9333
law 11575
subst 11574 1060 1 11365 11576
= 2722 11369
refl 9016
law 11579
subst 11578 355 1 1221 11580
subst 11573 9333 1142 11577 11581
subst 11573 1142 1 1215 11582
refl 11571
law 11584
subst 11572 9016 1 11583 11585
+ 0 2722
= 2723 11587
refl 11399
law 11589
subst 11588 806 1 1231 11590
subst 11570 11571 1142 11586 11591
subst 11570 1142 1 1215 11592
refl 11568
law 11594
subst 11569 11399 1 11593 11595
+ 0 2723
= 2724 11597
refl 11400
law 11599
subst 11598 61 0 1242 11600
subst 11567 11568 2 11596 11601
subst 11567 2 0 1209 11602
subst 11566 11400 0 11603 11600
mp 11544 11565 11604
subst 8173 11401 11163 11543 11605
subst 8161 221 11163 11606 8234
mp 11326 11397 11607
subst 11161 11164 10963 11325 11608
mp 11138 11160 11609
+ 54 9250
+ 11611 11398
+ 9250 9500
= 11613 9123
+ 54 4214
+ 11615 11406
= 11616 10973
imp 4279 11617
imp 1143 11618
= 4280 8
= 4283 1150
imp 11620 11621
imp 1143 11622
all 11623
= 4290 372
imp 4288 11625
imp 1155 11626
all 11627
all 11628
+ 4246 113
= 11630 8
+ 4297 871
= 11632 372
imp 11631 11633
imp 1155 11634
all 11635
all 11636
all 11637
spec 1176 9250 1177
spec 11638 9500 11639
spec 11629 1 11640
spec 11624 9123 11641
spec 11619 0 11642
mp 1143 11643 1183
= 9158 9026
imp 4321 11645
imp 1143 11646
= 4325 1150
imp 9163 11648
imp 1143 11649
all 11650
= 4332 372
imp 4330 11652
imp 1155 11653
all 11654
all 11655
+ 4245 113
= 11657 8
+ 4339 871
= 11659 372
imp 11658 11660
imp 1155 11661
all 11662
all 11663
all 11664
spec 1176 9145 1177
spec 11665 9146 11666
spec 11656 1 11667
spec 11651 8857 11668
spec 11647 8 11669
mp 1143 11670 1183
= 7140 7003
imp 4363 11672
imp 1143 11673
= 4366 1150
imp 9192 11675
imp 1143 11676
all 11677
= 4373 372
imp 4371 11679
imp 1155 11680
all 11681
all 11682
+ 4244 113
= 11684 8
+ 4380 871
= 11686 372
imp 11685 11687
imp 1155 11688
all 11689
all 11690
all 11691
spec 1176 837 1177
spec 11692 1270 11693
spec 11683 1 11694
spec 11678 1543 11695
spec 11674 20 11696
mp 1143 11697 1183
= 7175 1601
imp 4404 11699
imp 1143 11700
= 4407 1150
imp 9221 11702
imp 1143 11703
all 11704
= 4414 372
imp 4412 11706
imp 1155 11707
all 11708
all 11709
+ 4243 113
= 11711 8
+ 4421 871
= 11713 372
imp 11712 11714
imp 1155 11715
all 11716
all 11717
all 11718
spec 1176 836 1177
spec 11719 833 11720
spec 11710 1 11721
spec 11705 1542 11722
spec 11701 113 11723
mp 1143 11724 1183
spec 4447 128 4459
mp 814 11726 906
mp 955 11727 1010
mp 9213 11725 11728
mp 9184 11698 11729
mp 9148 11671 11730
mp 11614 11644 11731
= 128 11611
= 237 4215
+ 4215 0
= 2242 11735
imp 1405 11736
imp 11734 11737
= 2270 11
imp 1405 11739
imp 3822 11740
all 11741
+ 539 20
= 11743 11
imp 281 11744
imp 4475 11745
all 11746
all 11747
spec 351 128 689
spec 11748 57 11749
spec 11742 11611 11750
spec 11738 11398 11751
= 0 4215
= 4215 0
+ 1 9250
= 4498 5
= 4214 0
= 4502 5
= 4213 0
= 4506 5
= 854 0
= 4510 5
= 853 0
= 853 2
refl 836
law 11765
subst 11764 835 128 4734 11766
subst 11763 4724 128 4726 11767
refl 9272
law 11769
subst 11762 836 128 11768 11770
+ 0 853
= 854 11772
refl 837
law 11774
subst 11773 815 1 3941 11775
subst 11761 9272 749 11771 11776
subst 11761 749 128 4707 11777
refl 9269
law 11779
subst 11760 837 128 11778 11780
+ 0 854
= 4213 11782
refl 9145
law 11784
subst 11783 355 1 1221 11785
subst 11759 9269 749 11781 11786
subst 11759 749 128 4707 11787
refl 9266
law 11789
subst 11758 9145 128 11788 11790
+ 0 4213
= 4214 11792
refl 9250
law 11794
subst 11793 806 1 1231 11795
subst 11757 9266 749 11791 11796
subst 11757 749 128 4707 11797
refl 11755
law 11799
subst 11756 9250 128 11798 11800
+ 0 4214
= 4215 11802
refl 11611
law 11804
subst 11803 54 1 1468 11805
subst 11754 11755 749 11801 11806
subst 11754 749 128 4707 11807
subst 11753 11611 128 11808 11805
mp 11733 11752 11809
mp 11545 11810 11564
subst 10111 11612 10964 11732 11811
mp 11137 11610 11812
subst 10960 10965 10718 11136 11813
mp 10933 10959 11814
+ 57 10632
+ 57 2228
= 11817 0
+ 796 9522
+ 54 11819
+ 11398 11820
+ 9500 11819
= 11822 10720
+ 2956 5836
= 11824 10727
+ 54 5836
+ 11406 11826
= 11827 10733
imp 11825 11828
imp 1143 11829
+ 2966 5842
= 11831 8
+ 3041 5889
= 11833 1150
imp 11832 11834
imp 1143 11835
all 11836
+ 2984 5851
= 11838 8
+ 3049 5896
= 11840 372
imp 11839 11841
imp 1155 11842
all 11843
all 11844
+ 3058 871
= 11846 372
imp 11428 11847
imp 1155 11848
all 11849
all 11850
all 11851
spec 1176 9500 1177
spec 11852 11819 11853
spec 11845 1 11854
spec 11837 10720 11855
spec 11830 0 11856
mp 1143 11857 1183
+ 9146 9522
= 11859 10719
+ 2955 2373
= 11861 10726
+ 61 2373
+ 9157 11863
= 11864 10787
imp 11862 11865
imp 955 11866
+ 2965 2386
= 11868 8
+ 3086 5920
= 11870 843
imp 11869 11871
imp 955 11872
all 11873
+ 2983 2411
= 11875 8
+ 3094 5927
= 11877 372
imp 11876 11878
imp 968 11879
all 11880
all 11881
+ 3103 976
= 11883 372
imp 11467 11884
imp 968 11885
all 11886
all 11887
all 11888
spec 992 9146 1004
spec 11889 9522 11890
spec 11882 57 11891
spec 11874 10719 11892
spec 11867 8 11893
mp 955 11894 1010
= 1283 851
= 1287 1075
imp 11896 11897
imp 1143 11898
+ 1296 2564
= 11900 1150
imp 9439 11901
imp 1143 11902
all 11903
+ 2982 2410
= 11905 8
+ 3137 2573
= 11907 372
imp 11906 11908
imp 1155 11909
all 11910
all 11911
spec 11508 1271 11509
spec 11912 1 11913
spec 11904 834 11914
spec 11899 20 11915
mp 1143 11916 1183
= 1333 930
imp 11515 11918
imp 955 11919
= 9472 843
imp 9471 11921
imp 955 11922
all 11923
+ 3180 2619
= 11925 372
imp 11525 11926
imp 968 11927
all 11928
all 11929
+ 3189 976
= 11931 372
imp 11116 11932
imp 968 11933
all 11934
all 11935
all 11936
spec 992 833 1004
spec 11937 1059 11938
spec 11930 57 11939
spec 11924 833 11940
spec 11920 113 11941
mp 955 11942 1010
mp 9462 11943 11539
mp 9428 11917 11944
mp 11860 11895 11945
mp 11823 11858 11946
= 10632 11820
= 2228 0
= 11817 11546
imp 11949 11950
imp 4575 11951
+ 57 2271
= 11953 11
imp 6016 11954
imp 1390 11955
all 11956
spec 1399 10632 1400
spec 11957 11398 11958
spec 11952 11820 11959
mp 11545 11960 11564
+ 54 9325
+ 54 9678
+ 11962 11963
+ 9325 9678
= 11965 11819
+ 54 3578
+ 54 2374
+ 11967 11968
= 11969 11826
imp 6073 11970
imp 1143 11971
= 6074 8
= 6076 1150
imp 11973 11974
imp 1143 11975
all 11976
= 6082 372
imp 6081 11978
imp 1155 11979
all 11980
all 11981
+ 3611 113
= 11983 8
+ 3663 871
= 11985 372
imp 11984 11986
imp 1155 11987
all 11988
all 11989
all 11990
spec 1176 9325 1177
spec 11991 9678 11992
spec 11982 1 11993
spec 11977 11819 11994
spec 11972 0 11995
mp 1143 11996 1183
+ 9016 9522
= 11998 9522
+ 9027 9534
= 12000 11863
imp 6112 12001
imp 814 12002
= 6113 8
= 6115 843
imp 12004 12005
imp 814 12006
all 12007
= 6121 372
imp 6120 12009
imp 848 12010
all 12011
all 12012
+ 2757 113
= 12014 8
+ 3708 871
= 12016 372
imp 12015 12017
imp 848 12018
all 12019
all 12020
all 12021
spec 887 9016 900
spec 12022 9522 12023
spec 12013 57 12024
spec 12008 9522 12025
spec 12003 8 12026
mp 814 12027 906
+ 1922 1286
= 12029 1286
imp 6151 12030
imp 1143 12031
= 6154 1150
imp 9571 12033
imp 1143 12034
all 12035
= 6160 372
imp 6159 12037
imp 1155 12038
all 12039
all 12040
+ 2879 871
= 12042 372
imp 11269 12043
imp 1155 12044
all 12045
all 12046
all 12047
spec 1176 1060 1177
spec 12048 1271 12049
spec 12041 1 12050
spec 12036 1271 12051
spec 12032 20 12052
mp 1143 12053 1183
= 7650 1332
imp 3758 12055
imp 955 12056
= 6187 843
imp 9601 12058
imp 955 12059
all 12060
= 6191 372
imp 3766 12062
imp 968 12063
all 12064
all 12065
+ 2901 976
= 12067 372
imp 11305 12068
imp 968 12069
all 12070
all 12071
all 12072
spec 992 1059 1004
spec 12073 1059 12074
spec 12066 57 12075
spec 12061 1059 12076
spec 12057 113 12077
mp 955 12078 1010
spec 3788 128 3800
mp 1143 12080 1183
mp 1143 12081 1183
mp 9593 12079 12082
mp 9563 12054 12083
mp 11999 12028 12084
mp 11966 11997 12085
= 113 11963
= 8 11962
= 20 3579
+ 3579 0
= 2228 12090
imp 1024 12091
imp 12089 12092
= 2271 11
imp 2171 12094
imp 280 12095
all 12096
spec 9644 113 9645
spec 12097 11962 12098
spec 12093 11963 12099
= 0 3579
= 3579 0
+ 1 9325
= 3926 5
= 3578 0
= 3930 28
refl 9329
law 12107
subst 12106 9016 1 11583 12108
= 3578 11587
refl 9325
law 12111
subst 12110 796 8 1457 12112
subst 12105 9329 1447 12109 12113
subst 12105 1447 8 1449 12114
refl 12103
law 12116
subst 12104 9325 8 12115 12117
+ 0 3578
= 3579 12119
refl 11962
law 12121
subst 12120 54 1 1468 12122
subst 12102 12103 1441 12118 12123
subst 12102 1441 8 1442 12124
subst 12101 11962 8 12125 12122
mp 12088 12100 12126
= 0 2375
= 2375 0
+ 1 9678
= 4712 5
= 2374 0
= 4716 5
= 2373 0
= 4720 5
= 1282 0
= 4727 129
refl 9688
law 12138
subst 12137 1059 1 11355 12139
= 1282 11359
refl 1271
law 12142
subst 12141 818 113 3881 12143
subst 12136 9688 3848 12140 12144
subst 12136 3848 113 3850 12145
refl 9685
law 12147
subst 12135 1271 113 12146 12148
+ 0 1282
= 2373 12150
refl 9522
law 12152
subst 12151 355 1 1221 12153
subst 12134 9685 727 12149 12154
subst 12134 727 113 3835 12155
refl 9682
law 12157
subst 12133 9522 113 12156 12158
+ 0 2373
= 2374 12160
refl 9678
law 12162
subst 12161 806 1 1231 12163
subst 12132 9682 727 12159 12164
subst 12132 727 113 3835 12165
refl 12130
law 12167
subst 12131 9678 113 12166 12168
+ 0 2374
= 2375 12170
refl 11963
law 12172
subst 12171 54 1 1468 12173
subst 12129 12130 727 12169 12174
subst 12129 727 113 3835 12175
subst 12128 11963 113 12176 12173
mp 12087 12127 12177
subst 11949 11964 11820 12086 12178
mp 11948 11961 12179
subst 11818 11821 10721 11947 12180
spec 353 10632 689
subst 10936 11816 10721 12181 12182
mp 10932 11815 12183
subst 10714 10722 10712 10931 12184
refl 10700
law 12186
subst 10713 10700 10712 12185 12187
+ 54 10711
+ 12189 11400
+ 10711 11399
= 12191 10711
+ 10730 2723
= 12193 10730
+ 54 10730
+ 12195 11407
= 12196 10735
imp 12194 12197
imp 955 12198
+ 835 8277
+ 818 12200
+ 12201 2731
= 12202 8
+ 54 12201
+ 12204 2792
= 12205 843
imp 12203 12206
imp 955 12207
all 12208
+ 2402 6719
+ 1563 12210
+ 852 12211
+ 835 12212
+ 12213 2744
= 12214 8
+ 54 12213
+ 12216 2800
= 12217 372
imp 12215 12218
imp 968 12219
all 12220
all 12221
+ 2423 6719
+ 2402 12223
+ 1563 12224
+ 852 12225
+ 12226 113
= 12227 8
+ 54 12226
+ 12229 976
= 12230 372
imp 12228 12231
imp 968 12232
all 12233
all 12234
all 12235
spec 992 10711 1004
spec 12236 11399 12237
spec 12222 57 12238
spec 12209 10711 12239
spec 12199 0 12240
mp 955 12241 1010
+ 10710 9016
= 12243 10710
+ 10729 2722
= 12245 10729
+ 10789 11446
= 12247 10789
imp 12246 12248
imp 814 12249
+ 12200 2730
= 12251 8
+ 61 12200
+ 12253 2834
= 12254 843
imp 12252 12255
imp 814 12256
all 12257
+ 12212 2743
= 12259 8
+ 61 12212
+ 12261 2841
= 12262 372
imp 12260 12263
imp 848 12264
all 12265
all 12266
+ 12225 113
= 12268 8
+ 61 12225
+ 12270 871
= 12271 372
imp 12269 12272
imp 848 12273
all 12274
all 12275
all 12276
spec 887 10710 900
spec 12277 9016 12278
spec 12267 57 12279
spec 12258 10710 12280
spec 12250 8 12281
mp 814 12282 906
= 8257 8256
= 8267 8266
+ 10834 1922
= 12286 10834
imp 12285 12287
imp 814 12288
+ 8277 1083
= 12290 8
+ 61 8277
+ 12292 1929
= 12293 843
imp 12291 12294
imp 814 12295
all 12296
+ 12211 2742
= 12298 8
+ 61 12211
+ 12300 2871
= 12301 372
imp 12299 12302
imp 848 12303
all 12304
all 12305
+ 12224 113
= 12307 8
+ 61 12224
+ 12309 871
= 12310 372
imp 12308 12311
imp 848 12312
all 12313
all 12314
all 12315
spec 887 8256 900
spec 12316 1060 12317
spec 12306 57 12318
spec 12297 8256 12319
spec 12289 20 12320
mp 814 12321 906
= 8302 8255
= 8310 8265
= 8313 8312
imp 12324 12325
imp 814 12326
+ 8276 1082
= 12328 8
+ 8321 1128
= 12330 843
imp 12329 12331
imp 814 12332
all 12333
+ 12210 2409
= 12335 8
+ 61 12210
+ 12337 2895
= 12338 372
imp 12336 12339
imp 848 12340
all 12341
all 12342
+ 12223 113
= 12344 8
+ 61 12223
+ 12346 871
= 12347 372
imp 12345 12348
imp 848 12349
all 12350
all 12351
all 12352
spec 887 8255 900
spec 12353 1059 12354
spec 12343 57 12355
spec 12334 8255 12356
spec 12327 113 12357
mp 814 12358 906
spec 8338 128 8358
mp 814 12360 906
mp 7304 12361 7357
mp 12323 12359 12362
mp 12284 12322 12363
mp 12244 12283 12364
mp 12192 12242 12365
= 10701 12189
+ 806 10730
= 10638 12368
+ 12368 0
= 10708 12370
imp 105 12371
imp 12369 12372
= 10661 8
+ 10661 20
= 12375 11
imp 281 12376
imp 12374 12377
all 12378
= 10684 8
+ 10684 20
= 12381 11
imp 281 12382
imp 12380 12383
all 12384
all 12385
spec 351 10701 689
spec 12386 0 12387
spec 12379 12189 12388
spec 12373 11400 12389
= 10638 0
+ 57 10645
+ 57 10637
= 12393 0
+ 796 8860
+ 54 12395
+ 11398 12396
+ 9500 12395
= 12398 10711
+ 2956 2363
= 12400 10730
+ 54 2363
+ 11406 12402
= 12403 12195
imp 12401 12404
imp 1143 12405
+ 2966 2392
= 12407 8
+ 54 2392
+ 3041 12409
= 12410 1150
imp 12408 12411
imp 1143 12412
all 12413
+ 2984 4799
= 12415 8
+ 54 4799
+ 3049 12417
= 12418 372
imp 12416 12419
imp 1155 12420
all 12421
all 12422
spec 11852 12395 11853
spec 12423 1 12424
spec 12414 10711 12425
spec 12406 0 12426
mp 1143 12427 1183
+ 9146 8860
= 12429 10710
+ 2955 2362
= 12431 10729
+ 61 2362
+ 9157 12433
= 12434 10789
imp 12432 12435
imp 955 12436
+ 2965 2391
= 12438 8
+ 3086 2520
= 12440 843
imp 12439 12441
imp 955 12442
all 12443
+ 2983 4798
= 12445 8
+ 3094 4895
= 12447 372
imp 12446 12448
imp 968 12449
all 12450
all 12451
spec 11889 8860 11890
spec 12452 57 12453
spec 12444 10710 12454
spec 12437 8 12455
mp 955 12456 1010
= 8409 8256
= 8417 8266
+ 1285 9782
= 12460 10834
imp 12459 12461
imp 955 12462
+ 1293 2390
= 12464 8
+ 1296 2566
= 12466 843
imp 12465 12467
imp 955 12468
all 12469
+ 2982 4797
= 12471 8
+ 3137 4936
= 12473 372
imp 12472 12474
imp 968 12475
all 12476
all 12477
+ 3146 976
= 12479 372
imp 11085 12480
imp 968 12481
all 12482
all 12483
all 12484
spec 992 1270 1004
spec 12485 8408 12486
spec 12478 57 12487
spec 12470 8256 12488
spec 12463 20 12489
mp 955 12490 1010
= 8440 8255
= 8448 8265
= 8451 8312
imp 12493 12494
imp 955 12495
+ 866 2380
= 12497 8
+ 1339 2612
= 12499 843
imp 12498 12500
imp 955 12501
all 12502
+ 2981 2403
= 12504 8
+ 3180 4971
= 12506 372
imp 12505 12507
imp 968 12508
all 12509
all 12510
spec 11937 8407 11938
spec 12511 57 12512
spec 12503 8255 12513
spec 12496 113 12514
mp 955 12515 1010
spec 8465 128 8477
mp 955 12517 1010
mp 6805 12518 6866
mp 12492 12516 12519
mp 12458 12491 12520
mp 12430 12457 12521
mp 12399 12428 12522
= 10645 12396
= 10637 0
= 12393 11546
imp 12525 12526
imp 4575 12527
= 10660 0
+ 57 10660
= 12530 11
imp 12529 12531
imp 1390 12532
all 12533
spec 1399 10645 1400
spec 12534 11398 12535
spec 12528 12396 12536
mp 11545 12537 11564
+ 796 8858
+ 54 12539
+ 12540 10964
+ 12539 9123
= 12542 12395
+ 797 8869
+ 12544 3278
= 12545 2363
+ 54 12544
+ 12547 10973
= 12548 12402
imp 12546 12549
imp 1143 12550
+ 818 8879
+ 12552 3288
= 12553 8
+ 54 12552
+ 12555 3356
= 12556 1150
imp 12554 12557
imp 1143 12558
all 12559
+ 852 10752
+ 835 12561
+ 12562 3302
= 12563 8
+ 54 12562
+ 12565 3364
= 12566 372
imp 12564 12567
imp 1155 12568
all 12569
all 12570
+ 2402 3000
+ 1563 12572
+ 852 12573
+ 12574 113
= 12575 8
+ 54 12574
+ 12577 871
= 12578 372
imp 12576 12579
imp 1155 12580
all 12581
all 12582
all 12583
spec 1176 12539 1177
spec 12584 9123 12585
spec 12571 1 12586
spec 12560 12395 12587
spec 12551 0 12588
mp 1143 12589 1183
+ 8858 8857
= 12591 8860
+ 8869 3277
= 12593 2362
+ 61 8869
+ 12595 9026
= 12596 12433
imp 12594 12597
imp 814 12598
+ 8879 3287
= 12600 8
+ 61 8879
+ 12602 3401
= 12603 843
imp 12601 12604
imp 814 12605
all 12606
+ 12561 3301
= 12608 8
+ 61 12561
+ 12610 3409
= 12611 372
imp 12609 12612
imp 848 12613
all 12614
all 12615
+ 12573 113
= 12617 8
+ 61 12573
+ 12619 871
= 12620 372
imp 12618 12621
imp 848 12622
all 12623
all 12624
all 12625
spec 887 8858 900
spec 12626 8857 12627
spec 12616 57 12628
spec 12607 8860 12629
spec 12599 8 12630
mp 814 12631 906
+ 834 1543
= 12633 8408
+ 851 1553
= 12635 2361
+ 857 7003
= 12637 9782
imp 12636 12638
imp 814 12639
+ 867 1565
= 12641 8
+ 870 3445
= 12643 843
imp 12642 12644
imp 814 12645
all 12646
+ 10752 2977
= 12648 8
+ 61 10752
+ 12650 3453
= 12651 372
imp 12649 12652
imp 848 12653
all 12654
all 12655
+ 12572 113
= 12657 8
+ 61 12572
+ 12659 871
= 12660 372
imp 12658 12661
imp 848 12662
all 12663
all 12664
all 12665
spec 887 834 900
spec 12666 1543 12667
spec 12656 57 12668
spec 12647 8408 12669
spec 12640 20 12670
mp 814 12671 906
+ 930 1601
= 12673 8450
imp 5224 12674
imp 814 12675
+ 940 1610
= 12677 843
imp 9952 12678
imp 814 12679
all 12680
+ 10887 3179
= 12682 372
imp 5233 12683
imp 848 12684
all 12685
all 12686
+ 61 3000
+ 12688 871
= 12689 372
imp 11116 12690
imp 848 12691
all 12692
all 12693
all 12694
spec 887 833 900
spec 12695 1542 12696
spec 12687 57 12697
spec 12681 8407 12698
spec 12676 113 12699
mp 814 12700 906
mp 9941 12701 11132
mp 12634 12672 12702
mp 12592 12632 12703
mp 12543 12590 12704
= 10644 12540
+ 806 12544
= 10636 12707
+ 12707 0
= 10637 12709
imp 10111 12710
imp 12708 12711
= 10659 8
= 10660 11
imp 4212 12714
imp 12713 12715
all 12716
= 10682 8
+ 10682 20
= 12719 11
imp 281 12720
imp 12718 12721
all 12722
all 12723
spec 351 10644 689
spec 12724 6634 12725
spec 12717 12540 12726
spec 12712 10964 12727
= 10636 0
+ 806 10719
+ 54 12730
+ 796 9521
+ 54 12732
+ 12731 12733
+ 12730 12732
= 12735 12539
+ 355 10726
+ 12737 3274
= 12738 12544
+ 54 12737
+ 54 3274
+ 12740 12741
= 12742 12547
imp 12739 12743
imp 1143 12744
+ 815 10740
+ 12746 3285
= 12747 8
+ 54 12746
+ 12749 3355
= 12750 1150
imp 12748 12751
imp 1143 12752
all 12753
+ 832 10753
+ 12755 3299
= 12756 8
+ 54 12755
+ 12758 3363
= 12759 372
imp 12757 12760
imp 1155 12761
all 12762
all 12763
+ 865 12572
+ 849 12765
+ 12766 113
= 12767 8
+ 54 12766
+ 12769 871
= 12770 372
imp 12768 12771
imp 1155 12772
all 12773
all 12774
all 12775
spec 1176 12730 1177
spec 12776 12732 12777
spec 12764 1 12778
spec 12754 12539 12779
spec 12745 0 12780
mp 1143 12781 1183
+ 10719 9521
= 12783 8858
+ 10726 3273
= 12785 8869
+ 54 10726
+ 61 3273
+ 12787 12788
= 12789 12595
imp 12786 12790
imp 955 12791
+ 10740 3284
= 12793 8
+ 54 10740
+ 12795 3400
= 12796 843
imp 12794 12797
imp 955 12798
all 12799
+ 10753 3298
= 12801 8
+ 54 10753
+ 12803 3408
= 12804 372
imp 12802 12805
imp 968 12806
all 12807
all 12808
+ 12765 113
= 12810 8
+ 54 12765
+ 12812 976
= 12813 372
imp 12811 12814
imp 968 12815
all 12816
all 12817
all 12818
spec 992 10719 1004
spec 12819 9521 12820
spec 12809 57 12821
spec 12800 8858 12822
spec 12792 8 12823
mp 955 12824 1010
= 6905 834
= 6912 851
= 6914 857
imp 12827 12828
imp 955 12829
+ 867 1083
= 12831 8
+ 6920 1086
= 12833 843
imp 12832 12834
imp 955 12835
all 12836
+ 10752 2742
= 12838 8
+ 10847 3452
= 12840 372
imp 12839 12841
imp 968 12842
all 12843
all 12844
+ 54 12572
+ 12846 976
= 12847 372
imp 12658 12848
imp 968 12849
all 12850
all 12851
all 12852
spec 992 834 1004
spec 12853 1060 12854
spec 12845 57 12855
spec 12837 834 12856
spec 12830 20 12857
mp 955 12858 1010
= 6943 930
imp 11515 12860
imp 814 12861
+ 940 1128
= 12863 843
imp 9471 12864
imp 814 12865
all 12866
+ 10887 2895
= 12868 372
imp 11525 12869
imp 848 12870
all 12871
all 12872
spec 12695 1059 12696
spec 12873 57 12874
spec 12867 833 12875
spec 12862 113 12876
mp 814 12877 906
mp 9462 12878 11539
mp 12826 12859 12879
mp 12784 12825 12880
mp 12736 12782 12881
= 21 12733
= 974 12731
+ 806 12737
= 10635 12885
= 345 0
+ 12885 0
= 10636 12888
imp 12887 12889
imp 12886 12890
= 888 8
= 10659 11
imp 3574 12893
imp 12892 12894
all 12895
= 10681 8
+ 10681 20
= 12898 11
imp 281 12899
imp 12897 12900
all 12901
all 12902
spec 351 974 689
spec 12903 21 12904
spec 12896 12731 12905
spec 12891 12733 12906
= 10635 0
+ 11398 11963
+ 9500 9678
= 12910 12730
+ 2956 2374
= 12912 12737
+ 11406 11968
= 12914 12740
imp 12913 12915
imp 1143 12916
+ 2966 2387
= 12918 8
+ 3041 2472
= 12920 1150
imp 12919 12921
imp 1143 12922
all 12923
+ 2984 2412
= 12925 8
+ 3049 2481
= 12927 372
imp 12926 12928
imp 1155 12929
all 12930
all 12931
spec 11852 9678 11853
spec 12932 1 12933
spec 12924 12730 12934
spec 12917 0 12935
mp 1143 12936 1183
+ 9157 9534
= 12938 12787
imp 11862 12939
imp 1143 12940
+ 3086 2518
= 12942 1150
imp 11869 12943
imp 1143 12944
all 12945
+ 3094 2527
= 12947 372
imp 11876 12948
imp 1155 12949
all 12950
all 12951
spec 11474 9522 11475
spec 12952 1 12953
spec 12946 10719 12954
spec 12941 8 12955
mp 1143 12956 1183
mp 11860 12957 11945
mp 12911 12937 12958
= 10635 11546
imp 1024 12960
imp 4575 12961
= 888 11
imp 2171 12963
imp 1390 12964
all 12965
spec 1399 113 1400
spec 12966 11398 12967
spec 12962 11963 12968
mp 11545 12969 11564
mp 12087 12970 12177
subst 12908 12909 12731 12959 12971
mp 12884 12907 12972
+ 11162 11962
+ 9630 9325
= 12975 12732
+ 11169 11967
= 12977 12741
imp 3642 12978
imp 1143 12979
= 3643 8
= 3647 1150
imp 12981 12982
imp 1143 12983
all 12984
= 3655 372
imp 3652 12986
imp 1155 12987
all 12988
all 12989
+ 3662 871
= 12991 372
imp 11193 12992
imp 1155 12993
all 12994
all 12995
all 12996
spec 1176 9630 1177
spec 12997 9325 12998
spec 12990 1 12999
spec 12985 12732 13000
spec 12980 0 13001
mp 1143 13002 1183
+ 9521 9016
= 13004 9521
+ 9533 9027
= 13006 12788
imp 3687 13007
imp 955 13008
= 3688 8
= 3692 843
imp 13010 13011
imp 955 13012
all 13013
= 3700 372
imp 3697 13015
imp 968 13016
all 13017
all 13018
+ 3707 976
= 13020 372
imp 11231 13021
imp 968 13022
all 13023
all 13024
all 13025
spec 992 9521 1004
spec 13026 9016 13027
spec 13019 57 13028
spec 13014 9521 13029
spec 13009 8 13030
mp 955 13031 1010
+ 1060 1060
= 13033 1060
+ 1074 1922
= 13035 1074
imp 3730 13036
imp 814 13037
= 3731 8
= 3733 843
imp 13039 13040
imp 814 13041
all 13042
= 3739 372
imp 3738 13044
imp 848 13045
all 13046
all 13047
spec 11276 1060 11277
spec 13048 57 13049
spec 13043 1060 13050
spec 13038 20 13051
mp 814 13052 906
+ 1119 1119
= 13054 1119
imp 3758 13055
imp 1143 13056
= 3761 1150
imp 9601 13058
imp 1143 13059
all 13060
= 3767 372
imp 3766 13062
imp 1155 13063
all 13064
all 13065
spec 11312 1059 11313
spec 13066 1 13067
spec 13061 1059 13068
spec 13057 113 13069
mp 1143 13070 1183
mp 9593 13071 12082
mp 13034 13053 13072
mp 13005 13032 13073
mp 12976 13003 13074
= 345 11329
imp 281 13076
imp 11328 13077
= 365 11
imp 632 13079
imp 625 13080
all 13081
spec 6234 8 6235
spec 13082 11162 13083
spec 13078 11962 13084
mp 11327 13085 11396
mp 12088 13086 12126
subst 12887 12974 12733 13075 13087
mp 12883 12973 13088
subst 12729 12734 12540 12882 13089
mp 12706 12728 13090
mp 11137 13091 11812
subst 12525 12541 12396 12705 13092
mp 12524 12538 13093
subst 12394 12397 12189 12523 13094
spec 353 10645 689
subst 12391 12392 12189 13095 13096
mp 12367 12390 13097
mp 11544 13098 11604
subst 10709 12190 10712 12366 13099
subst 10709 10712 10700 12188 13100
mp 10706 10707 13101
intro 13102
mp 10658 10704 13103
+ 10648 0
= 13105 10636
imp 13106 95
all 13107
imp 13108 95
+ 10664 0
= 13110 10659
imp 13111 95
all 13112
imp 13113 95
+ 10659 8
= 10670 13115
imp 13116 95
all 13117
imp 13118 95
imp 10625 13119
imp 13114 13120
+ 10948 0
= 13122 10682
imp 13123 95
all 13124
imp 13125 95
+ 10950 0
+ 10682 8
= 13127 13128
imp 13129 95
all 13130
imp 13131 95
imp 109 13132
imp 13126 13133
all 13134
+ 362 235
+ 13136 564
+ 13137 0
= 13138 113
imp 13139 95
all 13140
imp 13141 95
+ 13137 20
+ 13143 0
= 13144 136
imp 13145 95
all 13146
imp 13147 95
imp 109 13148
imp 13142 13149
all 13150
all 13151
spec 145 10698 689
spec 13152 10644 13153
spec 13135 10699 13154
spec 13121 6634 13155
= 2244 345
imp 13157 95
all 13158
imp 13159 95
+ 10647 0
= 13161 10635
imp 13162 95
all 13163
imp 13164 95
+ 10663 0
= 13166 888
imp 13167 95
all 13168
imp 13169 95
+ 2270 0
= 13171 8
imp 13172 95
all 13173
imp 13174 95
+ 888 8
= 13110 13176
imp 13177 95
all 13178
imp 13179 95
imp 13175 13180
imp 13170 13181
+ 10947 0
= 13183 10681
imp 13184 95
all 13185
imp 13186 95
+ 11151 0
+ 10681 8
= 13188 13189
imp 13190 95
all 13191
imp 13192 95
imp 109 13193
imp 13187 13194
all 13195
+ 13136 0
= 13197 113
imp 13198 95
all 13199
imp 13200 95
+ 13136 20
+ 13202 0
= 13203 136
imp 13204 95
all 13205
imp 13206 95
imp 109 13207
imp 13201 13208
all 13209
all 13210
spec 145 10697 689
spec 13211 974 13212
spec 13196 6634 13213
spec 13182 21 13214
= 129 57
imp 13216 95
all 13217
imp 13218 95
= 13166 1250
imp 13220 95
all 13221
imp 13222 95
imp 178 13223
imp 13219 13224
= 644 57
imp 13226 95
all 13227
imp 13228 95
+ 6229 0
= 13230 1250
imp 13231 95
all 13232
imp 13233 95
imp 109 13234
imp 13229 13235
all 13236
= 639 113
imp 13238 95
all 13239
imp 13240 95
+ 3823 0
= 13242 136
imp 13243 95
all 13244
imp 13245 95
imp 109 13246
imp 13241 13247
all 13248
all 13249
spec 145 20 689
spec 13250 57 13251
spec 13237 185 13252
spec 13225 113 13253
mp 656 13254 689
mp 449 13255 689
mp 13165 13215 13256
= 6634 21
imp 10111 13175
spec 111 6634 689
spec 13259 21 13260
= 0 345
refl 21
law 13263
subst 13262 21 6634 689 13264
mp 13258 13261 13265
mp 13160 13257 13266
mp 13109 13156 13267
mp 10618 13268 689
mp 10654 13104 13269
mp 10643 10646 13270
intro 13271
mp 10619 10634 13272
intro 13273
intro 13274
intro 13275
gen 13276
gen 13277
gen 13278
gen 13279
gen 13280
spec 10612 563 13281
spec 10601 539 13282
spec 10591 362 13283
spec 10578 237 13284
spec 10567 113 13285
mp 638 13286 689
mp 682 13287 689
mp 565 13288 689
mp 586 689 13289
mp 589 10559 13290
intro 13291
= 221 2177
imp 13293 95
all 13294
imp 13295 95
imp 10222 13296
= 221 6647
imp 13298 95
all 13299
imp 13300 95
imp 10231 13301
all 13302
= 10239 57
imp 13304 95
all 13305
imp 13306 95
imp 13307 95
spec 10252 57 10254
= 610 57
imp 13310 95
all 13311
imp 13312 95
spec 173 57 689
= 610 10238
imp 13315 95
all 13316
imp 13317 95
= 610 10245
imp 13319 95
all 13320
imp 13321 95
= 610 8
imp 13323 95
all 13324
imp 13325 95
imp 10250 13326
imp 13322 13327
= 610 20
imp 13329 95
all 13330
imp 13331 95
imp 109 13326
imp 13332 13333
all 13334
spec 126 609 689
spec 13335 10274 13336
spec 13328 57 13337
+ 609 8
= 13339 10274
spec 13316 8 689
+ 609 20
= 13342 0
+ 806 609
+ 54 13344
+ 13345 10360
+ 13344 10359
= 13347 10283
+ 7920 807
= 13349 8392
+ 54 7920
+ 13351 10364
= 13352 10302
imp 13350 13353
imp 1143 13354
+ 7926 819
= 13356 8
+ 54 7926
+ 13358 913
= 13359 1150
imp 13357 13360
imp 1143 13361
all 13362
+ 7938 836
= 13364 8
+ 54 7938
+ 13366 922
= 13367 372
imp 13365 13368
imp 1155 13369
all 13370
all 13371
+ 7948 113
= 13373 8
+ 54 7948
+ 13375 871
= 13376 372
imp 13374 13377
imp 1155 13378
all 13379
all 13380
all 13381
spec 1176 13344 1177
spec 13382 10359 13383
spec 13372 1 13384
spec 13363 10283 13385
spec 13355 0 13386
mp 1143 13387 1183
+ 8021 957
= 13389 2653
imp 2652 13390
imp 955 13391
= 13389 843
imp 2658 13393
imp 955 13394
all 13395
= 13389 372
imp 2658 13397
imp 968 13398
all 13399
all 13400
spec 8043 1 8044
spec 13401 57 13402
spec 13396 609 13403
spec 13392 8 13404
mp 955 13405 1010
mp 2652 13406 2683
mp 13348 13388 13407
= 609 13345
+ 806 7920
= 609 13410
+ 13410 0
= 13342 13412
imp 281 13413
imp 13411 13414
= 609 8
= 2668 11
imp 632 13417
imp 13416 13418
all 13419
= 13342 11
imp 281 13421
imp 13416 13422
all 13423
all 13424
spec 351 609 689
spec 13425 8 13426
spec 13420 13345 13427
spec 13415 10360 13428
= 609 0
+ 10291 10291
+ 10290 10290
= 13432 13344
+ 10299 10299
= 13434 13351
imp 8112 13435
imp 1143 13436
= 8113 8
+ 1314 1314
= 13439 1150
imp 13438 13440
imp 1143 13441
all 13442
+ 1322 1322
= 13444 372
imp 8120 13445
imp 1155 13446
all 13447
all 13448
spec 10327 10290 10328
spec 13449 1 13450
spec 13443 13344 13451
spec 13437 0 13452
mp 1143 13453 1183
spec 8142 8 8154
mp 1143 13455 1183
mp 3213 13456 3241
mp 13433 13454 13457
= 3212 10341
imp 1405 13459
imp 1404 13460
= 3212 11
imp 1405 13462
imp 1390 13463
all 13464
spec 1399 57 1400
spec 13465 10291 13466
spec 13461 10291 13467
mp 10339 13468 10357
mp 10339 13469 10357
subst 3233 13431 13345 13458 13470
spec 353 57 689
subst 13430 3212 13345 13471 13472
mp 13409 13429 13473
mp 10398 13474 10431
subst 13343 13346 10284 13408 13475
subst 13343 10284 10274 10441 13476
mp 13340 13341 13477
intro 13478
mp 13318 13338 13479
mp 13307 13480 689
mp 13313 13314 13481
intro 13482
mp 13308 13309 13483
intro 13484
gen 13485
gen 13486
spec 13303 563 13487
spec 13297 539 13488
mp 6570 13489 689
mp 538 689 13490
mp 293 13292 13491
intro 13492
= 11 57
imp 13494 95
all 13495
imp 13496 95
imp 13497 6580
= 11 6647
imp 13499 95
all 13500
imp 13501 95
imp 13497 13502
all 13503
= 10239 8
imp 13505 95
all 13506
imp 13507 95
imp 13508 95
spec 10252 0 10254
s 1250
+ 13511 0
= 13512 1250
imp 13513 95
all 13514
imp 13515 95
spec 173 221 689
+ 8 10238
+ 13518 0
= 13519 1250
imp 13520 95
all 13521
imp 13522 95
= 13512 13518
imp 13524 95
all 13525
imp 13526 95
s 1251
+ 13528 0
+ 20 10245
= 13529 13530
imp 13531 95
all 13532
imp 13533 95
+ 13530 0
= 13535 8
imp 13536 95
all 13537
imp 13538 95
= 13529 8
imp 13540 95
all 13541
imp 13542 95
imp 13539 13543
imp 13534 13544
s 974
+ 13546 0
= 13547 20
imp 13548 95
all 13549
imp 13550 95
= 13547 8
imp 13552 95
all 13553
imp 13554 95
imp 109 13555
imp 13551 13556
all 13557
+ 0 10274
s 221
spec 126 13560 689
spec 13558 13559 13561
spec 13545 221 13562
+ 13560 8
= 13564 13559
spec 13525 8 689
+ 13511 20
= 13567 0
+ 61 10283
= 0 13518
= 13518 0
+ 61 10456
+ 13572 10284
+ 10456 10283
= 13574 10283
+ 1042 8392
= 13576 8392
+ 61 1042
+ 13578 10302
+ 61 8392
= 13579 13580
imp 13577 13581
imp 814 13582
+ 1049 8398
= 13584 8
+ 54 8398
+ 1315 13586
= 13587 843
imp 13585 13588
imp 814 13589
all 13590
+ 1059 8407
= 13592 8
+ 54 8407
+ 1323 13594
= 13595 372
imp 13593 13596
imp 848 13597
all 13598
all 13599
+ 1070 113
= 13601 8
+ 1332 871
= 13603 372
imp 13602 13604
imp 848 13605
all 13606
all 13607
all 13608
spec 887 10456 900
spec 13609 10283 13610
spec 13600 57 13611
spec 13591 10283 13612
spec 13583 0 13613
mp 814 13614 906
+ 1144 2653
= 13616 2653
imp 6807 13617
imp 955 13618
= 6806 8
= 13616 843
imp 13620 13621
imp 955 13622
all 13623
= 13616 372
imp 13620 13625
imp 968 13626
all 13627
all 13628
spec 1998 609 1999
spec 13629 57 13630
spec 13624 609 13631
spec 13619 8 13632
mp 955 13633 1010
mp 6807 13634 6849
mp 13575 13615 13635
= 10274 10284
= 0 13572
= 8 1255
+ 1255 0
= 13518 13640
imp 10286 13641
imp 13639 13642
= 10245 0
= 13530 11
imp 13644 13645
imp 40 13646
all 13647
spec 350 10274 1202
spec 13648 13572 13649
spec 13643 10284 13650
= 0 1255
= 1255 0
+ 0 10456
= 1450 11
= 1042 0
= 1042 2
refl 10456
law 13658
subst 13657 806 1 1231 13659
subst 13656 1142 1 1215 13660
refl 13654
law 13662
subst 13655 10456 1 13661 13663
+ 0 1042
= 1255 13665
refl 13572
law 13667
subst 13666 61 0 1242 13668
subst 13653 13654 2 13664 13669
subst 13653 2 0 1209 13670
subst 13652 13572 0 13671 13668
mp 13638 13651 13672
mp 13637 13673 10438
subst 13571 13573 13569 13636 13674
refl 13559
law 13676
subst 13570 13559 13569 13675 13677
+ 61 13344
+ 13679 10360
+ 61 7920
+ 13681 10364
= 13682 13580
imp 13350 13683
imp 814 13684
+ 7981 913
= 13686 843
imp 13357 13687
imp 814 13688
all 13689
+ 7989 922
= 13691 372
imp 13365 13692
imp 848 13693
all 13694
all 13695
+ 7997 871
= 13697 372
imp 13374 13698
imp 848 13699
all 13700
all 13701
all 13702
spec 887 13344 900
spec 13703 10359 13704
spec 13696 57 13705
spec 13690 10283 13706
spec 13685 0 13707
mp 814 13708 906
mp 13348 13709 13407
= 13560 13679
= 13511 7921
+ 7921 0
= 13567 13713
imp 281 13714
imp 13712 13715
= 13528 8
+ 13528 113
= 13718 11
imp 632 13719
imp 13717 13720
all 13721
= 13546 8
+ 13546 20
= 13724 11
imp 281 13725
imp 13723 13726
all 13727
all 13728
spec 351 13560 689
spec 13729 8 13730
spec 13722 13679 13731
spec 13716 10360 13732
= 13511 0
+ 57 221
= 10278 0
+ 61 10290
+ 10291 13737
+ 61 803
+ 10299 13739
= 13740 13681
imp 8112 13741
imp 955 13742
+ 1314 912
= 13744 843
imp 13438 13745
imp 955 13746
all 13747
+ 1322 921
= 13749 372
imp 8120 13750
imp 968 13751
all 13752
all 13753
+ 1331 976
= 13755 372
imp 10320 13756
imp 968 13757
all 13758
all 13759
all 13760
spec 992 10290 1004
spec 13761 10290 13762
spec 13754 57 13763
spec 13748 13344 13764
spec 13743 0 13765
mp 955 13766 1010
mp 13433 13767 13457
= 221 13737
= 10278 10341
imp 8173 13770
imp 1404 13771
= 10281 11
imp 1252 13773
imp 1390 13774
all 13775
spec 1399 221 1400
spec 13776 10291 13777
spec 13772 13737 13778
mp 10339 13779 10357
+ 10291 13572
+ 10299 13578
= 13782 13739
imp 1311 13783
imp 955 13784
= 1316 843
imp 10466 13786
imp 955 13787
all 13788
= 1324 372
imp 1321 13790
imp 968 13791
all 13792
all 13793
spec 13761 10456 13762
spec 13794 57 13795
spec 13789 10290 13796
spec 13785 0 13797
mp 955 13798 1010
mp 10460 13799 10483
= 1250 10341
imp 105 13801
imp 1404 13802
spec 1398 10291 8228
spec 13803 13572 13804
mp 10339 13805 10357
mp 13638 13806 13672
subst 8173 13781 13737 13800 13807
mp 13769 13780 13808
subst 13736 13738 13679 13768 13809
spec 353 221 689
subst 13734 13735 13679 13810 13811
mp 13711 13733 13812
mp 10398 13813 10431
subst 13568 13680 13569 13710 13814
subst 13568 13569 13559 13678 13815
mp 13565 13566 13816
intro 13817
mp 13527 13563 13818
= 28 57
imp 13820 95
all 13821
imp 13822 95
= 13535 1250
imp 13824 95
all 13825
imp 13826 95
imp 10250 13827
imp 13823 13828
= 2136 1250
imp 13830 95
all 13831
imp 13832 95
imp 109 13833
imp 656 13834
all 13835
spec 144 57 2144
spec 13836 10274 13837
spec 13829 0 13838
mp 13497 13839 689
mp 13508 13840 689
mp 13523 13819 13841
mp 13516 13517 13842
intro 13843
mp 13509 13510 13844
intro 13845
gen 13846
gen 13847
spec 13504 563 13848
spec 13498 362 13849
mp 638 13850 689
mp 562 689 13851
mp 565 13493 13852
intro 13853
+ 6647 0
= 13855 1
imp 13856 95
all 13857
imp 13858 95
imp 13859 95
= 7827 8
imp 13861 95
all 13862
imp 13863 95
imp 13864 95
= 10 6610
imp 13866 95
all 13867
imp 13868 95
imp 13865 13869
spec 233 10253 689
spec 13870 1 13871
= 221 6610
imp 13873 95
all 13874
imp 13875 95
imp 13864 225
imp 13876 13877
spec 10273 10253 10275
spec 13878 1 13879
= 1250 10253
spec 13299 8 689
= 0 6647
refl 10253
law 13884
subst 13883 10253 10293 10434 13885
mp 10339 10537 10505
mp 10398 13887 10431
subst 1252 10507 10293 10532 13888
subst 1252 10293 10253 13886 13889
mp 13881 13882 13890
intro 13891
mp 13301 13880 13892
mp 13859 13893 689
mp 10259 10260 13894
intro 13895
mp 13860 13872 13896
intro 13897
gen 13898
gen 13899
spec 13303 563 13900
spec 13297 539 13901
mp 6570 13902 689
mp 538 689 13903
mp 556 13854 13904
intro 13905
mp 551 13906 13904
intro 13907
mp 545 13908 13904
intro 13909
mp 687 2167 13910
intro 13911
intro 13912
= 564 1
imp 13914 2040
* 534 0
+ 13916 1
= 13917 1
imp 13918 95
all 13919
imp 13920 95
imp 13921 95
imp 538 13922
imp 13923 95
imp 538 13924
imp 13925 95
imp 13915 13926
imp 13927 95
imp 13914 677
+ 13916 128
= 13930 1
imp 13931 95
all 13932
imp 13933 95
imp 13934 95
imp 556 13935
imp 13936 95
imp 538 13937
imp 13938 95
imp 13929 13939
imp 13940 95
= 534 1
= 128 1
imp 13942 13943
= 547 2177
imp 13945 95
all 13946
imp 13947 95
* 2177 0
+ 13949 237
= 13950 1
imp 13951 95
all 13952
imp 13953 95
imp 13954 95
imp 13948 13955
imp 13956 95
imp 13296 13957
imp 13958 95
imp 13944 13959
imp 13960 95
imp 13942 183
+ 13949 8
= 13963 1
imp 13964 95
all 13965
imp 13966 95
imp 13967 95
imp 10222 13968
imp 13969 95
imp 13296 13970
imp 13971 95
imp 13962 13972
imp 13973 95
imp 13974 1024
imp 13961 13975
= 2177 1
imp 13977 444
= 221 2190
imp 13979 95
all 13980
imp 13981 95
* 2190 0
+ 13983 20
= 13984 1
imp 13985 95
all 13986
imp 13987 95
imp 13988 95
imp 6594 13989
imp 13990 95
imp 13982 13991
imp 13992 95
imp 13978 13993
imp 13994 95
imp 13977 183
= 10 2190
imp 13997 95
all 13998
imp 13999 95
+ 13983 8
= 14001 1
imp 14002 95
all 14003
imp 14004 95
imp 14005 95
imp 14000 14006
imp 14007 95
imp 13982 14008
imp 14009 95
imp 13996 14010
imp 14011 95
imp 14012 105
imp 13995 14013
all 14014
= 305 1
imp 14016 95
all 14017
imp 14018 95
imp 14019 95
imp 303 14020
imp 14021 95
imp 299 14022
imp 14023 95
imp 445 14024
imp 14025 95
imp 293 183
= 323 1
imp 14028 95
all 14029
imp 14030 95
imp 14031 95
imp 322 14032
imp 14033 95
imp 299 14034
imp 14035 95
imp 14027 14036
imp 14037 95
imp 14038 105
imp 14026 14039
all 14040
all 14041
spec 339 1 689
spec 14042 564 14043
spec 14015 113 14044
spec 13976 1 14045
mp 13941 14046 689
intro 2046
mp 13915 689 14048
mp 538 689 689
* 564 1
+ 14051 1
= 14052 1
spec 13919 1 689
* 534 1
+ 14055 1
= 14056 0
= 14056 2
= 14055 0
+ 57 563
* 14060 1
mul0 14060
law 14062
= 14055 51
+ 0 533
= 10568 14065
spec 18 563 689
spec 14066 57 14067
refl 14051
law 14069
subst 14064 564 14060 14068 14070
subst 14059 14061 1 14063 14071
refl 14052
law 14073
subst 14058 14051 1 14072 14074
subst 14057 1142 1 1215 14075
mp 14053 14054 14076
intro 14077
mp 13921 14050 14078
intro 14079
intro 14080
mp 13925 14049 14081
intro 14082
mp 13928 14047 14083
intro 14084
mp 678 13913 14085
intro 14086
imp 13974 183
spec 531 564 689
spec 14088 113 14089
mp 13941 14090 689
mp 677 14087 14091
intro 14092
= 588 588
imp 13914 14094
+ 13916 582
= 14096 582
imp 14097 95
all 14098
imp 14099 95
imp 14100 95
imp 674 14101
imp 14102 95
imp 538 14103
imp 14104 95
imp 14095 14105
imp 14106 95
imp 13914 675
+ 13916 237
= 14109 582
imp 14110 95
all 14111
imp 14112 95
imp 14113 95
imp 551 14114
imp 14115 95
imp 538 14116
imp 14117 95
imp 14108 14118
imp 14119 95
= 237 582
imp 13942 14121
= 691 2177
imp 14123 95
all 14124
imp 14125 95
+ 13949 362
= 14127 2180
imp 14128 95
all 14129
imp 14130 95
imp 14131 95
imp 14126 14132
imp 14133 95
imp 13296 14134
imp 14135 95
imp 14122 14136
imp 14137 95
= 0 582
imp 13942 14139
= 13963 2180
imp 14141 95
all 14142
imp 14143 95
imp 14144 95
imp 10222 14145
imp 14146 95
imp 13296 14147
imp 14148 95
imp 14140 14149
imp 14150 95
imp 14151 2171
imp 14138 14152
= 8 2180
imp 13977 14154
+ 563 702
= 13984 14156
imp 14157 95
all 14158
imp 14159 95
imp 14160 95
imp 6594 14161
imp 14162 95
imp 13982 14163
imp 14164 95
imp 14155 14165
imp 14166 95
= 0 2180
imp 13977 14168
= 14001 14156
imp 14170 95
all 14171
imp 14172 95
imp 14173 95
imp 14000 14174
imp 14175 95
imp 13982 14176
imp 14177 95
imp 14169 14178
imp 14179 95
imp 14180 105
imp 14167 14181
all 14182
= 8 14156
imp 293 14184
+ 533 2189
= 305 14186
imp 14187 95
all 14188
imp 14189 95
imp 14190 95
imp 303 14191
imp 14192 95
imp 299 14193
imp 14194 95
imp 14185 14195
imp 14196 95
= 0 14156
imp 293 14198
= 323 14186
imp 14200 95
all 14201
imp 14202 95
imp 14203 95
imp 322 14204
imp 14205 95
imp 299 14206
imp 14207 95
imp 14199 14208
imp 14209 95
imp 14210 105
imp 14197 14211
all 14212
all 14213
spec 339 588 689
spec 14214 564 14215
spec 14183 128 14216
spec 14153 588 14217
mp 14120 14218 689
refl 588
law 14220
intro 14221
mp 14095 689 14222
mp 674 689 689
+ 14051 588
= 14225 588
spec 14098 1 689
+ 14055 582
= 14228 0
+ 1 588
spec 6 588 689
+ 0 582
= 14228 14232
refl 14225
law 14234
subst 14233 14051 1 14072 14235
subst 14229 14230 588 14231 14236
mp 14226 14227 14237
intro 14238
mp 14100 14224 14239
intro 14240
intro 14241
mp 14104 14223 14242
intro 14243
mp 14107 14219 14244
intro 14245
mp 676 14093 14246
intro 14247
imp 13914 1422
+ 13916 57
= 14250 57
imp 14251 95
all 14252
imp 14253 95
imp 14254 95
imp 668 14255
imp 14256 95
imp 538 14257
imp 14258 95
imp 14249 14259
imp 14260 95
imp 13914 669
+ 13916 539
= 14263 57
imp 14264 95
all 14265
imp 14266 95
imp 14267 95
imp 545 14268
imp 14269 95
imp 538 14270
imp 14271 95
imp 14262 14272
imp 14273 95
imp 13942 2170
= 6566 2177
imp 14276 95
all 14277
imp 14278 95
+ 13949 563
= 14280 57
imp 14281 95
all 14282
imp 14283 95
imp 14284 95
imp 14279 14285
imp 14286 95
imp 13296 14287
imp 14288 95
imp 14275 14289
imp 14290 95
= 0 57
imp 13942 14292
= 13963 57
imp 14294 95
all 14295
imp 14296 95
imp 14297 95
imp 10222 14298
imp 14299 95
imp 13296 14300
imp 14301 95
imp 14293 14302
imp 14303 95
= 539 0
imp 14304 14305
imp 14291 14306
= 8 57
imp 13977 14308
= 13984 57
imp 14310 95
all 14311
imp 14312 95
imp 14313 95
imp 6594 14314
imp 14315 95
imp 13982 14316
imp 14317 95
imp 14309 14318
imp 14319 95
imp 13977 14292
= 14001 57
imp 14322 95
all 14323
imp 14324 95
imp 14325 95
imp 14000 14326
imp 14327 95
imp 13982 14328
imp 14329 95
imp 14321 14330
imp 14331 95
imp 14332 105
imp 14320 14333
all 14334
imp 293 14308
= 305 57
imp 14337 95
all 14338
imp 14339 95
imp 14340 95
imp 303 14341
imp 14342 95
imp 299 14343
imp 14344 95
imp 14336 14345
imp 14346 95
imp 293 14292
= 323 57
imp 14349 95
all 14350
imp 14351 95
imp 14352 95
imp 322 14353
imp 14354 95
imp 299 14355
imp 14356 95
imp 14348 14357
imp 14358 95
imp 14359 105
imp 14347 14360
all 14361
all 14362
spec 339 57 689
spec 14363 564 14364
spec 14335 362 14365
spec 14307 57 14366
mp 14274 14367 689
intro 1433
mp 14249 689 14369
mp 668 689 689
+ 14051 57
= 14372 57
spec 14252 1 689
+ 14055 57
= 14375 0
= 14375 6862
refl 14372
law 14378
subst 14377 14051 1 14072 14379
subst 14376 954 57 1010 14380
mp 14373 14374 14381
intro 14382
mp 14254 14371 14383
intro 14384
intro 14385
mp 14258 14370 14386
intro 14387
mp 14261 14368 14388
intro 14389
mp 670 14248 14390
intro 14391
imp 608 95
imp 603 14393
imp 14394 95
= 2179 1
imp 14396 95
all 14397
imp 14398 95
imp 14399 597
imp 10226 183
imp 14401 95
imp 14400 14402
imp 14403 95
imp 14404 664
imp 2121 661
= 5 20
imp 14407 95
all 14408
imp 14409 95
imp 14410 183
imp 14411 95
imp 14406 14412
imp 14413 95
imp 14414 664
all 14415
spec 517 1 689
spec 14416 564 14417
spec 14405 0 14418
mp 14395 14419 689
mp 664 14392 14420
intro 14421
imp 596 95
imp 590 14423
imp 14424 95
imp 8739 583
+ 2180 0
= 14427 2177
imp 14428 95
all 14429
imp 14430 95
imp 14431 183
imp 14432 95
imp 14426 14433
imp 14434 95
= 11 2180
imp 14436 95
all 14437
imp 14438 95
imp 14435 14439
= 28 14156
imp 14441 95
all 14442
imp 14443 95
imp 14444 14436
+ 14156 0
= 14446 20
imp 14447 95
all 14448
imp 14449 95
imp 14450 183
imp 14451 95
imp 14445 14452
imp 14453 95
= 11 14156
imp 14455 95
all 14456
imp 14457 95
imp 14454 14458
all 14459
spec 517 588 689
spec 14460 564 14461
spec 14440 8 14462
mp 14425 14463 689
mp 660 14422 14464
intro 14465
imp 581 95
imp 580 14467
imp 14468 95
= 2179 57
imp 14470 95
all 14471
imp 14472 95
imp 14473 574
imp 13296 183
imp 14475 95
imp 14474 14476
imp 14477 95
imp 14478 13497
imp 13823 13494
imp 471 183
imp 14481 95
imp 14480 14482
imp 14483 95
imp 14484 13497
all 14485
spec 517 57 689
spec 14486 564 14487
spec 14479 20 14488
mp 14469 14489 689
mp 656 14466 14490
intro 14491
imp 13974 664
imp 529 664
all 14494
spec 513 1 689
spec 14495 564 14496
spec 14493 113 14497
mp 13941 14498 689
mp 652 14492 14499
intro 14500
imp 14151 14439
imp 444 14168
= 372 14156
imp 14504 95
all 14505
imp 14506 95
imp 14507 95
imp 231 14508
imp 14509 95
imp 471 14510
imp 14511 95
imp 14503 14512
imp 14513 95
imp 14514 14458
all 14515
spec 513 588 689
spec 14516 564 14517
spec 14502 128 14518
mp 14120 14519 689
mp 648 14501 14520
intro 14521
imp 573 95
imp 566 14523
imp 14524 95
= 10560 2177
imp 14526 95
all 14527
imp 14528 95
imp 14529 559
= 2179 563
imp 14531 95
all 14532
imp 14533 95
imp 14534 183
imp 14535 95
imp 14530 14536
imp 14537 95
imp 14538 6580
= 28 2190
imp 14540 95
all 14541
imp 14542 95
imp 14543 6577
= 2192 20
imp 14545 95
all 14546
imp 14547 95
imp 14548 183
imp 14549 95
imp 14544 14550
imp 14551 95
imp 14552 6598
all 14553
spec 517 564 689
spec 14554 362 14555
spec 14539 237 14556
mp 14525 14557 689
mp 643 14522 14558
intro 14559
imp 14304 13497
imp 444 14292
= 372 57
imp 14563 95
all 14564
imp 14565 95
imp 14566 95
imp 231 14567
imp 14568 95
imp 471 14569
imp 14570 95
imp 14562 14571
imp 14572 95
imp 14573 13497
all 14574
spec 513 57 689
spec 14575 564 14576
spec 14561 362 14577
mp 14274 14578 689
mp 638 14560 14579
intro 14580
imp 13914 183
= 10 534
imp 14583 95
all 14584
imp 14585 95
+ 13916 8
= 14587 1
imp 14588 95
all 14589
imp 14590 95
imp 14591 95
imp 14586 14592
imp 14593 95
imp 538 14594
imp 14595 95
imp 14582 14596
imp 14597 95
spec 13976 0 14045
mp 13941 14599 689
imp 597 183
+ 10253 0
= 14602 1
imp 14603 183
all 14604
spec 206 0 689
spec 205 1 14606
imp 225 95
imp 14608 664
spec 343 1 689
spec 14609 0 14610
+ 7854 0
= 14612 1
imp 14613 95
all 14614
imp 14615 95
= 221 7854
imp 14617 95
all 14618
imp 14619 95
= 221 7846
imp 14621 95
all 14622
imp 14623 95
+ 7846 0
= 14625 8
imp 14626 95
all 14627
imp 14628 95
imp 14629 225
imp 14624 14630
spec 10273 14602 10275
spec 14631 1 14632
+ 57 16
= 14634 14602
spec 14618 16 689
= 9378 0
+ 61 10292
= 0 7854
= 7854 0
+ 10293 13572
+ 10292 10456
= 14642 10292
+ 10300 13578
+ 61 798
= 14644 14645
imp 1583 14646
imp 955 14647
= 1584 8
= 1587 843
imp 14649 14650
imp 955 14651
all 14652
= 1594 372
imp 1592 14654
imp 968 14655
all 14656
all 14657
+ 1552 113
= 14659 8
+ 1601 976
= 14661 372
imp 14660 14662
imp 968 14663
all 14664
all 14665
all 14666
spec 992 10292 1004
spec 14667 10456 14668
spec 14658 57 14669
spec 14653 10292 14670
spec 14648 0 14671
mp 955 14672 1010
spec 1627 8 1647
mp 814 14674 906
mp 814 14675 906
mp 14643 14673 14676
= 6647 1529
+ 1529 0
= 7854 14679
imp 105 14680
imp 14678 14681
= 6610 8
= 7846 11
imp 281 14684
imp 14683 14685
all 14686
+ 6634 20
= 14688 11
imp 281 14689
imp 7106 14690
all 14691
all 14692
spec 351 10253 689
spec 14693 0 14694
spec 14687 10293 14695
spec 14682 13572 14696
mp 10338 14697 10434
mp 13638 14698 13672
subst 14640 14641 14638 14677 14699
refl 14602
law 14701
subst 14639 14602 14638 14700 14702
+ 61 10359
+ 10291 14704
+ 61 807
+ 10299 14706
= 14707 14645
imp 909 14708
imp 955 14709
+ 61 819
+ 1314 14711
= 14712 843
imp 10514 14713
imp 955 14714
all 14715
+ 61 836
+ 1322 14717
= 14718 372
imp 920 14719
imp 968 14720
all 14721
all 14722
spec 13761 10359 13762
spec 14723 57 14724
spec 14716 10292 14725
spec 14710 0 14726
mp 955 14727 1010
mp 10509 14728 10531
= 16 14704
= 9378 10341
imp 7583 14731
imp 1404 14732
= 9379 11
imp 7589 14734
imp 1390 14735
all 14736
spec 1399 16 1400
spec 14737 10291 14738
spec 14733 14704 14739
mp 10339 14740 10505
+ 13572 10360
+ 10456 10359
= 14743 10359
+ 13578 10364
= 14745 14706
imp 1944 14746
imp 814 14747
= 1945 8
+ 1315 913
= 14750 843
imp 14749 14751
imp 814 14752
all 14753
+ 1323 922
= 14755 372
imp 1952 14756
imp 848 14757
all 14758
all 14759
spec 13609 10359 13610
spec 14760 57 14761
spec 14754 10359 14762
spec 14748 0 14763
mp 814 14764 906
spec 1982 8 2002
mp 955 14766 1010
mp 1143 14767 1183
mp 14744 14765 14768
= 6599 13640
imp 281 14770
imp 13639 14771
spec 7672 13572 7673
spec 14772 10360 14773
mp 13638 14774 13672
mp 10398 14775 10431
subst 7583 14742 14704 14769 14776
mp 14730 14741 14777
subst 14637 14705 14638 14729 14778
subst 14637 14638 14602 14703 14779
mp 14635 14636 14780
intro 14781
mp 14620 14633 14782
imp 14640 14629
spec 111 14602 689
spec 14784 1 14785
mp 14603 14786 689
mp 14616 14783 14787
mp 10259 10260 14788
intro 14789
mp 14608 14611 14790
mp 664 14607 14791
= 10 1
imp 14793 95
all 14794
imp 14795 95
imp 14796 95
spec 343 0 689
spec 342 1 14798
mp 14797 14799 14790
mp 103 14792 14800
intro 14801
gen 14802
gen 14803
spec 14605 563 14804
spec 14601 0 14805
mp 602 14806 689
intro 14807
mp 14582 689 14808
imp 597 10222
imp 14603 10231
all 14811
= 13855 8
imp 14813 95
all 14814
imp 14815 95
imp 14816 95
spec 13870 0 13871
mp 14817 14818 14790
intro 14819
gen 14820
gen 14821
spec 14812 563 14822
spec 14810 0 14823
mp 602 14824 689
mp 14586 689 14825
* 564 57
+ 14827 0
= 14828 1
spec 14589 57 689
* 534 57
+ 14831 0
= 14832 1
imp 597 14833
* 10253 57
+ 14835 0
= 14836 1
imp 14603 14837
all 14838
* 6647 57
+ 14840 8
= 5 14841
imp 14842 95
all 14843
imp 14844 95
+ 14841 0
= 14846 1
imp 14847 95
all 14848
imp 14849 95
* 6610 57
+ 14851 20
+ 14852 0
= 14853 8
imp 14854 95
all 14855
imp 14856 95
= 11 14852
imp 14858 95
all 14859
imp 14860 95
= 14841 0
imp 14861 14862
imp 14857 14863
spec 206 14836 689
spec 14864 1 14865
= 221 14841
imp 14867 95
all 14868
imp 14869 95
imp 14870 95
spec 14609 14836 14610
mp 14871 14872 14790
mp 14850 14866 14873
s 14841
+ 14875 0
= 14876 1
imp 14877 95
all 14878
imp 14879 95
imp 14880 95
s 14852
+ 14882 0
= 14883 8
imp 14884 95
all 14885
imp 14886 95
imp 14887 95
imp 14888 14861
spec 343 14836 689
spec 14889 1 14890
mp 14881 14891 14790
mp 14845 14874 14892
intro 14893
gen 14894
gen 14895
spec 14839 563 14896
spec 14834 0 14897
mp 602 14898 689
mp 14829 14830 14899
intro 14900
mp 14591 14826 14901
intro 14902
intro 14903
mp 14595 14809 14904
intro 14905
mp 14598 14600 14906
intro 14907
imp 14404 14400
imp 14414 14406
all 14910
spec 219 1 689
spec 14911 564 14912
spec 14909 0 14913
mp 14395 14914 689
mp 600 14915 689
mp 602 14908 14916
intro 14917
intro 14918
mp 634 14581 14919
intro 14920
= 8 588
imp 13914 14922
= 161 534
imp 14924 95
all 14925
imp 14926 95
+ 13916 20
= 14928 582
imp 14929 95
all 14930
imp 14931 95
imp 14932 95
imp 14927 14933
imp 14934 95
imp 538 14935
imp 14936 95
imp 14923 14937
imp 14938 95
spec 14153 8 14217
mp 14120 14940 689
= 0 6581
imp 13977 14942
all 14943
= 2190 1
= 0 6599
imp 14945 14946
all 14947
all 14948
= 6610 1
imp 14950 14946
all 14951
all 14952
all 14953
+ 6671 0
= 14955 8
imp 14956 95
all 14957
imp 14958 95
= 11 6671
imp 14960 95
all 14961
imp 14962 95
spec 205 6599 14606
= 8765 8
imp 14965 95
all 14966
imp 14967 95
imp 14968 95
spec 8782 0 8783
= 7833 1
imp 14971 95
all 14972
imp 14973 95
= 221 6634
imp 14975 95
all 14976
imp 14977 95
= 221 2242
imp 14979 95
all 14980
imp 14981 95
= 2244 8
imp 14983 95
all 14984
imp 14985 95
imp 14986 225
imp 14982 14987
spec 10273 6610 10275
spec 14988 1 14989
= 974 6610
spec 14976 113 689
= 0 6634
refl 6610
law 14994
subst 14993 6610 9011 9323 14995
+ 9141 9140
+ 1384 1482
= 14998 7099
+ 9146 9145
= 15000 8857
+ 9150 9149
= 15002 9019
imp 15001 15003
imp 1143 15004
+ 2955 4213
= 15006 8
+ 9157 9156
= 15008 1150
imp 15007 15009
imp 1143 15010
all 15011
+ 2965 4220
= 15013 8
+ 3086 4324
= 15015 372
imp 15014 15016
imp 1155 15017
all 15018
all 15019
spec 9421 1482 9422
spec 15020 1 15021
spec 15012 7099 15022
spec 15005 0 15023
mp 1143 15024 1183
= 1692 1543
+ 1274 841
= 15027 6995
imp 15026 15028
imp 1143 15029
+ 1285 858
= 15031 1150
imp 1701 15032
imp 1143 15033
all 15034
+ 1293 1792
= 15036 8
+ 1296 1795
= 15038 372
imp 15037 15039
imp 1155 15040
all 15041
all 15042
+ 3137 871
= 15044 372
imp 9448 15045
imp 1155 15046
all 15047
all 15048
all 15049
spec 1176 1260 1177
spec 15050 820 15051
spec 15043 1 15052
spec 15035 1534 15053
spec 15030 8 15054
mp 1143 15055 1183
= 919 1542
= 1726 1593
imp 15057 15058
imp 1143 15059
= 1731 1150
imp 929 15061
imp 1143 15062
all 15063
+ 866 1791
= 15065 8
+ 1339 1834
= 15067 372
imp 15066 15068
imp 1155 15069
all 15070
all 15071
+ 3180 871
= 15073 372
imp 9479 15074
imp 1155 15075
all 15076
all 15077
all 15078
spec 1176 816 1177
spec 15079 819 15080
spec 15072 1 15081
spec 15064 822 15082
spec 15060 20 15083
mp 1143 15084 1183
spec 962 113 1008
mp 955 15086 1010
mp 814 15087 906
mp 911 15085 15088
mp 1686 15056 15089
mp 14999 15025 15090
= 10635 9502
imp 1024 15092
imp 9501 15093
spec 12966 9141 12967
spec 15094 9140 15095
+ 54 2009
+ 9141 15097
+ 1384 2009
= 15099 1384
+ 54 9016
+ 9150 15101
= 15102 9150
imp 11443 15103
imp 1143 15104
= 11444 8
= 11447 1150
imp 15106 15107
imp 1143 15108
all 15109
= 11453 372
imp 11452 15111
imp 1155 15112
all 15113
all 15114
spec 9421 2009 9422
spec 15115 1 15116
spec 15110 1384 15117
spec 15105 0 15118
mp 1143 15119 1183
+ 1274 1914
= 15121 1274
imp 11481 15122
imp 1143 15123
= 11483 1150
imp 8191 15125
imp 1143 15126
all 15127
= 11489 372
imp 11488 15129
imp 1155 15130
all 15131
all 15132
spec 15050 1050 15051
spec 15133 1 15134
spec 15128 1260 15135
spec 15124 8 15136
mp 1143 15137 1183
= 8207 1322
imp 9462 15139
imp 1143 15140
= 8212 1150
imp 1330 15142
imp 1143 15143
all 15144
= 11519 372
imp 9471 15146
imp 1155 15147
all 15148
all 15149
spec 15079 1049 15080
spec 15150 1 15151
spec 15145 816 15152
spec 15141 20 15153
mp 1143 15154 1183
mp 1313 15155 9495
mp 8178 15138 15156
mp 15100 15120 15157
= 1 15097
= 813 9502
imp 2030 15160
imp 9501 15161
spec 10492 9141 10493
spec 15162 15097 15163
mp 9248 15164 9321
spec 2032 2009 2033
= 1 1050
spec 2037 1050 2038
= 1 1049
spec 2042 1049 2043
spec 6266 1 6267
mp 2040 15171 2046
mp 15169 15170 15172
mp 15167 15168 15173
mp 2010 15166 15174
mp 15159 15165 15175
subst 10455 15098 9141 15158 15176
subst 1405 813 9141 15177 10504
mp 9248 15096 15178
mp 9249 15179 9310
subst 12908 14997 9011 15091 15180
subst 12908 9011 6610 14996 15181
mp 14991 14992 15182
intro 15183
mp 14978 14990 15184
imp 7107 14986
spec 111 6610 689
spec 15186 1 15187
mp 14950 15188 689
mp 14974 15185 15189
mp 10259 10260 15190
intro 15191
mp 14969 14970 15192
mp 14963 14964 15193
= 10 6671
imp 15195 95
all 15196
imp 15197 95
imp 15198 95
spec 342 6599 14798
mp 15199 15200 15192
mp 14959 15194 15201
intro 15202
gen 15203
gen 15204
gen 15205
gen 15206
spec 14954 563 15207
spec 14949 539 15208
spec 14944 237 15209
spec 14140 8 15210
mp 13914 15211 689
intro 15212
mp 14923 689 15213
s 2180
+ 15215 0
= 15216 6584
imp 15217 95
all 15218
imp 15219 95
imp 15220 10222
imp 583 15221
s 2193
+ 15223 0
= 15224 6602
imp 15225 95
all 15226
imp 15227 95
imp 15228 14000
imp 8741 15229
all 15230
+ 2207 2207
= 8765 15232
imp 15233 95
all 15234
imp 15235 95
= 10 2207
imp 15237 95
all 15238
imp 15239 95
imp 15236 15240
imp 8747 15241
all 15242
all 15243
= 8765 6635
imp 15245 95
all 15246
imp 15247 95
imp 15248 7842
imp 8755 15249
all 15250
all 15251
all 15252
imp 14986 95
= 10 2242
imp 15255 95
all 15256
imp 15257 95
imp 15254 15258
spec 233 6610 689
spec 15259 0 15260
+ 6671 6635
+ 15262 8
s 15263
+ 15264 0
= 15265 15263
imp 15266 95
all 15267
imp 15268 95
+ 6599 6619
+ 15270 0
spec 173 15271 689
+ 8794 6634
+ 15273 0
= 15274 15263
imp 15275 95
all 15276
imp 15277 95
= 15265 15273
imp 15279 95
all 15280
imp 15281 95
+ 6693 6692
+ 15283 20
s 15284
+ 15285 0
+ 8807 2242
= 15286 15287
imp 15288 95
all 15289
imp 15290 95
+ 15287 0
= 15292 8
imp 15293 95
all 15294
imp 15295 95
= 15286 8
imp 15297 95
all 15298
imp 15299 95
imp 15296 15300
imp 15291 15301
+ 2270 2270
+ 8823 15303
+ 15304 113
s 15305
+ 15306 0
= 15307 20
imp 15308 95
all 15309
imp 15310 95
= 15307 8
imp 15312 95
all 15313
imp 15314 95
imp 109 15315
imp 15311 15316
all 15317
+ 8838 6610
s 15271
spec 126 15320 689
spec 15318 15319 15321
spec 15302 15271 15322
+ 15320 1
= 15324 15319
spec 15280 1 689
+ 15264 1
= 15327 0
+ 61 7362
= 0 15273
= 15273 0
+ 8849 9011
+ 8848 7099
= 15333 7362
+ 8860 8857
+ 797 7223
= 15335 15336
+ 8865 9019
+ 61 15336
= 15338 15339
imp 15337 15340
imp 814 15341
+ 2362 3277
= 15343 8
+ 12433 9026
= 15345 843
imp 15344 15346
imp 814 15347
all 15348
+ 2391 3287
= 15350 8
+ 2520 3401
= 15352 372
imp 15351 15353
imp 848 15354
all 15355
all 15356
+ 4895 871
= 15358 372
imp 9758 15359
imp 848 15360
all 15361
all 15362
all 15363
spec 887 8848 900
spec 15364 7099 15365
spec 15357 57 15366
spec 15349 7362 15367
spec 15342 0 15368
mp 814 15369 906
+ 8399 1534
= 15371 6736
+ 8408 1543
= 15373 7223
+ 8911 6995
= 15375 7226
imp 15374 15376
imp 814 15377
+ 2361 1553
= 15379 8
+ 9782 7003
= 15381 843
imp 15380 15382
imp 814 15383
all 15384
+ 2390 1565
= 15386 8
+ 2566 3445
= 15388 372
imp 15387 15389
imp 848 15390
all 15391
all 15392
spec 9802 1534 9803
spec 15393 57 15394
spec 15385 6736 15395
spec 15378 8 15396
mp 814 15397 906
+ 8398 822
= 15399 6735
+ 8407 1542
= 15401 7222
+ 8442 1593
= 15403 7272
imp 15402 15404
imp 814 15405
+ 2360 1552
= 15407 8
+ 8450 1601
= 15409 843
imp 15408 15410
imp 814 15411
all 15412
+ 2380 1564
= 15414 8
+ 2612 1610
= 15416 372
imp 15415 15417
imp 848 15418
all 15419
all 15420
spec 9837 822 9838
spec 15421 57 15422
spec 15413 6735 15423
spec 15406 20 15424
mp 814 15425 906
+ 2653 959
= 15427 6811
imp 8020 15428
imp 3213 15429
= 15427 6816
imp 8027 15431
imp 3213 15432
all 15433
= 15427 372
imp 8027 15435
imp 7067 15436
all 15437
all 15438
+ 2653 976
= 15440 372
imp 2669 15441
imp 7067 15442
all 15443
all 15444
all 15445
spec 7087 609 7088
spec 15446 57 15447
spec 15439 609 15448
spec 15434 6719 15449
spec 15430 113 15450
mp 3213 15451 3241
mp 8020 15452 6861
mp 15400 15426 15453
mp 15372 15398 15454
mp 15334 15370 15455
= 8838 8849
= 8794 12395
+ 12395 0
= 15273 15459
imp 7107 15460
imp 15458 15461
= 8807 8
= 15287 11
imp 10111 15464
imp 15463 15465
all 15466
s 8823
+ 8998 15468
= 15469 8
+ 15469 20
= 15471 11
imp 281 15472
imp 15470 15473
all 15474
all 15475
spec 351 8838 689
spec 15476 6610 15477
spec 15467 8849 15478
spec 15462 9011 15479
mp 15457 15480 9727
mp 9122 15481 9323
subst 15331 15332 15329 15456 15482
refl 15319
law 15484
subst 15330 15319 15329 15483 15485
+ 15329 15097
+ 7362 2009
= 15488 7362
+ 15336 9016
= 15490 15336
+ 15339 15101
= 15492 15339
imp 15491 15493
imp 814 15494
+ 818 7233
+ 15496 2722
= 15497 8
+ 61 15496
+ 15499 11446
= 15500 843
imp 15498 15501
imp 814 15502
all 15503
+ 835 7245
+ 15505 2730
= 15506 8
+ 61 15505
+ 15508 2834
= 15509 372
imp 15507 15510
imp 848 15511
all 15512
all 15513
* 609 539
+ 15515 6719
+ 1563 15516
+ 852 15517
+ 15518 113
= 15519 8
+ 61 15518
+ 15521 871
= 15522 372
imp 15520 15523
imp 848 15524
all 15525
all 15526
all 15527
spec 887 7362 900
spec 15528 2009 15529
spec 15514 57 15530
spec 15504 7362 15531
spec 15495 0 15532
mp 814 15533 906
= 7224 7223
= 7227 7226
imp 15535 15536
imp 814 15537
= 7237 843
imp 7235 15539
imp 814 15540
all 15541
+ 7245 1083
= 15543 8
+ 7248 1929
= 15545 372
imp 15544 15546
imp 848 15547
all 15548
all 15549
+ 15517 113
= 15551 8
+ 61 15517
+ 15553 871
= 15554 372
imp 15552 15555
imp 848 15556
all 15557
all 15558
all 15559
spec 887 6736 900
spec 15560 1050 15561
spec 15550 57 15562
spec 15542 6736 15563
spec 15538 8 15564
mp 814 15565 906
= 7270 7222
= 7273 7272
imp 15567 15568
imp 814 15569
= 7281 843
imp 7279 15571
imp 814 15572
all 15573
+ 7244 1082
= 15575 8
+ 7289 1128
= 15577 372
imp 15576 15578
imp 848 15579
all 15580
all 15581
+ 15516 113
= 15583 8
+ 61 15516
+ 15585 871
= 15586 372
imp 15584 15587
imp 848 15588
all 15589
all 15590
all 15591
spec 887 6735 900
spec 15592 1049 15593
spec 15582 57 15594
spec 15574 6735 15595
spec 15570 20 15596
mp 814 15597 906
spec 7308 113 7354
mp 2652 15599 2683
mp 7304 15600 7357
mp 7265 15598 15601
mp 7217 15566 15602
mp 15489 15534 15603
= 15320 15329
+ 796 15336
= 15264 15606
+ 15606 0
= 15327 15608
imp 2030 15609
imp 15607 15610
= 15285 8
+ 15285 1
= 15613 11
imp 2030 15614
imp 15612 15615
all 15616
= 15306 8
+ 15306 20
= 15619 11
imp 281 15620
imp 15618 15621
all 15622
all 15623
spec 351 15320 689
spec 15624 1 15625
spec 15617 15329 15626
spec 15611 15097 15627
= 15264 0
+ 57 15271
+ 57 15263
= 15631 0
+ 796 7394
+ 61 15633
+ 9141 15634
+ 1384 15633
= 15636 7362
+ 797 7402
+ 9146 15638
= 15639 15336
+ 61 15638
+ 9150 15641
= 15642 15339
imp 15640 15643
imp 955 15644
+ 818 7411
+ 2955 15646
= 15647 8
+ 61 15646
+ 9157 15649
= 15650 843
imp 15648 15651
imp 955 15652
all 15653
+ 852 7494
+ 835 15655
+ 2965 15656
= 15657 8
+ 61 15656
+ 3086 15659
= 15660 372
imp 15658 15661
imp 968 15662
all 15663
all 15664
+ 3094 976
= 15666 372
imp 9414 15667
imp 968 15668
all 15669
all 15670
all 15671
spec 992 1384 1004
spec 15672 15633 15673
spec 15665 57 15674
spec 15654 7362 15675
spec 15645 0 15676
mp 955 15677 1010
= 7403 7223
= 7406 7226
imp 15679 15680
imp 955 15681
= 7415 843
imp 7413 15683
imp 955 15684
all 15685
+ 1293 15655
= 15687 8
+ 61 15655
+ 1296 15689
= 15690 372
imp 15688 15691
imp 968 15692
all 15693
all 15694
spec 9455 7394 9456
spec 15695 57 15696
spec 15686 6736 15697
spec 15682 8 15698
mp 955 15699 1010
= 6782 7222
= 7432 7272
imp 15701 15702
imp 955 15703
= 7438 843
imp 6791 15705
imp 955 15706
all 15707
+ 866 7494
= 15709 8
+ 61 7494
+ 1339 15711
= 15712 372
imp 15710 15713
imp 968 15714
all 15715
all 15716
spec 9486 6732 9487
spec 15717 57 15718
spec 15708 6735 15719
spec 15704 20 15720
mp 955 15721 1010
spec 6814 113 6847
mp 6807 15723 6849
mp 6805 15724 6866
mp 6775 15722 15725
mp 7396 15700 15726
mp 15637 15678 15727
= 15271 15634
= 15263 0
= 15631 9502
imp 15730 15731
imp 9501 15732
= 15284 0
+ 57 15284
= 15735 11
imp 15734 15736
imp 1390 15737
all 15738
spec 1399 15271 1400
spec 15739 9141 15740
spec 15733 15634 15741
mp 9248 15742 9321
+ 54 15633
+ 15744 9012
+ 15633 2009
= 15746 15633
+ 15638 9016
= 15748 15638
+ 54 15638
+ 15750 9020
= 15751 15641
imp 15749 15752
imp 955 15753
+ 15646 2722
= 15755 8
+ 54 15646
+ 15757 9027
= 15758 843
imp 15756 15759
imp 955 15760
all 15761
+ 15656 2730
= 15763 8
+ 54 15656
+ 15765 3691
= 15766 372
imp 15764 15767
imp 968 15768
all 15769
all 15770
+ 15515 609
+ 1563 15772
+ 852 15773
+ 15774 113
= 15775 8
+ 54 15774
+ 15777 976
= 15778 372
imp 15776 15779
imp 968 15780
all 15781
all 15782
all 15783
spec 992 15633 1004
spec 15784 2009 15785
spec 15771 57 15786
spec 15762 15633 15787
spec 15754 0 15788
mp 955 15789 1010
+ 7394 1050
= 15791 7394
+ 7402 1060
= 15793 7402
+ 7405 1914
= 15795 7405
imp 15794 15796
imp 814 15797
+ 7411 1071
= 15799 8
+ 7414 1922
= 15801 843
imp 15800 15802
imp 814 15803
all 15804
+ 15655 1083
= 15806 8
+ 15689 1929
= 15808 372
imp 15807 15809
imp 848 15810
all 15811
all 15812
+ 15773 113
= 15814 8
+ 61 15773
+ 15816 871
= 15817 372
imp 15815 15818
imp 848 15819
all 15820
all 15821
all 15822
spec 887 7394 900
spec 15823 1050 15824
spec 15813 57 15825
spec 15805 7394 15826
spec 15798 8 15827
mp 814 15828 906
= 7520 6745
+ 7431 1111
= 15831 7431
imp 15830 15832
imp 814 15833
+ 7437 1119
= 15835 843
imp 7528 15836
imp 814 15837
all 15838
+ 7494 1082
= 15840 8
+ 15711 1128
= 15842 372
imp 15841 15843
imp 848 15844
all 15845
all 15846
+ 15772 113
= 15848 8
+ 61 15772
+ 15850 871
= 15851 372
imp 15849 15852
imp 848 15853
all 15854
all 15855
all 15856
spec 887 6732 900
spec 15857 1049 15858
spec 15847 57 15859
spec 15839 6732 15860
spec 15834 20 15861
mp 814 15862 906
spec 7554 113 7574
mp 2652 15864 2683
mp 2652 15865 2683
mp 7515 15863 15866
mp 15792 15829 15867
mp 15747 15790 15868
= 15270 15744
+ 806 15638
= 15262 15871
+ 15871 0
= 15263 15873
imp 105 15874
imp 15872 15875
= 15283 8
= 15284 11
imp 281 15878
imp 15877 15879
all 15880
= 15304 8
+ 15304 20
= 15883 11
imp 281 15884
imp 15882 15885
all 15886
all 15887
spec 351 15270 689
spec 15888 0 15889
spec 15881 15744 15890
spec 15876 9012 15891
= 15262 0
+ 54 7581
+ 9382 15894
+ 9381 7581
= 15896 15633
+ 355 6746
+ 9386 15898
= 15899 15638
+ 54 15898
+ 9389 15901
= 15902 15750
imp 15900 15903
imp 1143 15904
+ 815 6757
+ 9394 15906
= 15907 8
+ 54 15906
+ 9397 15909
= 15910 1150
imp 15908 15911
imp 1143 15912
all 15913
+ 832 7495
+ 9403 15915
= 15916 8
+ 54 15915
+ 9406 15918
= 15919 372
imp 15917 15920
imp 1155 15921
all 15922
all 15923
spec 10018 7581 10019
spec 15924 1 15925
spec 15914 15633 15926
spec 15905 0 15927
mp 1143 15928 1183
+ 1261 6733
= 15930 7394
+ 1271 6746
= 15932 7402
+ 7479 6749
= 15934 7405
imp 15933 15935
imp 814 15936
+ 1282 6757
= 15938 8
+ 7487 6760
= 15940 843
imp 15939 15941
imp 814 15942
all 15943
+ 2385 7495
= 15945 8
+ 9440 7498
= 15947 372
imp 15946 15948
imp 848 15949
all 15950
all 15951
spec 10057 6733 10058
spec 15952 57 15953
spec 15944 7394 15954
spec 15937 8 15955
mp 814 15956 906
+ 1049 6732
= 15958 6732
+ 1059 6745
= 15960 6745
+ 1323 6784
= 15962 7431
imp 15961 15963
imp 814 15964
+ 1070 6756
= 15966 8
+ 1332 6792
= 15968 843
imp 15967 15969
imp 814 15970
all 15971
+ 1082 7494
= 15973 8
+ 2610 7537
= 15975 372
imp 15974 15976
imp 848 15977
all 15978
all 15979
spec 10091 6732 10092
spec 15980 57 15981
spec 15972 6732 15982
spec 15965 20 15983
mp 814 15984 906
+ 1144 6809
= 15986 6809
imp 6807 15987
imp 6807 15988
= 15986 6816
imp 13620 15990
imp 6807 15991
all 15992
= 15986 372
imp 13620 15994
imp 6821 15995
all 15996
all 15997
+ 1144 6827
= 15999 372
imp 1161 16000
imp 6821 16001
all 16002
all 16003
all 16004
spec 6842 1 6843
spec 16005 609 16006
spec 15998 609 16007
spec 15993 609 16008
spec 15989 113 16009
mp 6807 16010 6849
mp 6807 16011 6849
mp 15959 15985 16012
mp 15931 15957 16013
mp 15897 15929 16014
= 6619 15894
= 15262 10106
imp 6878 16017
imp 10105 16018
= 6692 0
= 15283 11
imp 16020 16021
imp 10110 16022
all 16023
spec 10122 6619 10123
spec 16024 9382 16025
spec 16019 15894 16026
mp 9499 16027 9721
+ 9011 9011
+ 7099 7099
= 16030 7581
+ 8857 8857
= 16032 15898
+ 9019 9019
= 16034 15901
imp 16033 16035
imp 1143 16036
+ 3277 3277
= 16038 8
+ 9026 9026
= 16040 1150
imp 16039 16041
imp 1143 16042
all 16043
+ 3287 3287
= 16045 8
+ 3401 3401
= 16047 372
imp 16046 16048
imp 1155 16049
all 16050
all 16051
+ 3409 871
= 16053 372
imp 8891 16054
imp 1155 16055
all 16056
all 16057
all 16058
spec 1176 7099 1177
spec 16059 7099 16060
spec 16052 1 16061
spec 16044 7581 16062
spec 16037 0 16063
mp 1143 16064 1183
= 6993 6746
= 6996 6749
imp 16066 16067
imp 1143 16068
= 7004 1150
imp 7002 16070
imp 1143 16071
all 16072
+ 1565 1565
= 16074 8
+ 3445 3445
= 16076 372
imp 16075 16077
imp 1155 16078
all 16079
all 16080
spec 9079 1534 9080
spec 16081 1 16082
spec 16073 6733 16083
spec 16069 8 16084
mp 1143 16085 1183
= 7031 6745
= 7033 6784
imp 16087 16088
imp 1143 16089
= 7040 1150
imp 7039 16091
imp 1143 16092
all 16093
+ 1564 1564
= 16095 8
+ 1610 1610
= 16097 372
imp 16096 16098
imp 1155 16099
all 16100
all 16101
spec 9108 822 9109
spec 16102 1 16103
spec 16094 6732 16104
spec 16090 20 16105
mp 1143 16106 1183
spec 7062 113 7092
mp 3213 16108 3241
mp 3213 16109 3241
mp 7026 16107 16110
mp 6987 16086 16111
mp 16031 16065 16112
= 6635 9125
imp 7107 16114
imp 9124 16115
= 6692 11
imp 10111 16117
imp 7112 16118
all 16119
spec 9135 6610 9136
spec 16120 9011 16121
spec 16116 9011 16122
mp 9122 16123 9323
mp 9122 16124 9323
subst 6878 16029 15894 16113 16125
mp 16016 16028 16126
subst 15893 15895 15744 16015 16127
mp 15870 15892 16128
mp 9121 16129 9374
subst 15730 15745 15634 15869 16130
mp 15729 15743 16131
subst 15632 15635 15329 15728 16132
spec 353 15271 689
subst 15629 15630 15329 16133 16134
mp 15605 15628 16135
mp 15159 16136 15175
subst 15328 15487 15329 15604 16137
subst 15328 15329 15319 15486 16138
mp 15325 15326 16139
intro 16140
mp 15282 15323 16141
= 8795 15262
imp 16143 95
all 16144
imp 16145 95
= 8812 15283
imp 16147 95
all 16148
imp 16149 95
+ 15283 8
= 15292 16151
imp 16152 95
all 16153
imp 16154 95
imp 14986 16155
imp 16150 16156
+ 15469 0
= 16158 15304
imp 16159 95
all 16160
imp 16161 95
+ 15471 0
+ 15304 8
= 16163 16164
imp 16165 95
all 16166
imp 16167 95
imp 109 16168
imp 16162 16169
all 16170
+ 237 362
s 16172
+ 10172 16173
+ 16174 0
= 16175 113
imp 16176 95
all 16177
imp 16178 95
+ 16174 20
+ 16180 0
= 16181 136
imp 16182 95
all 16183
imp 16184 95
imp 109 16185
imp 16179 16186
all 16187
all 16188
spec 145 8838 689
spec 16189 15270 16190
spec 16171 6610 16191
spec 16157 0 16192
spec 10157 6619 10190
mp 10145 16194 10199
mp 15248 16195 689
mp 16146 16193 16196
mp 7837 16197 689
mp 15278 16142 16198
mp 15269 15272 16199
intro 16200
mp 7838 15261 16201
intro 16202
intro 16203
gen 16204
gen 16205
gen 16206
gen 16207
spec 15253 563 16208
spec 15244 539 16209
spec 15231 237 16210
spec 15222 8 16211
mp 589 16212 689
mp 624 16213 689
mp 14927 689 16214
+ 14827 8
= 16216 588
spec 14930 57 689
= 14832 582
imp 583 16219
* 2177 57
+ 16221 0
= 16222 6581
imp 8741 16223
all 16224
* 2190 57
+ 16226 0
= 16227 6599
imp 8747 16228
all 16229
all 16230
+ 14851 0
= 16232 6599
imp 8755 16233
all 16234
all 16235
all 16236
* 6634 57
+ 16238 8
= 14955 16239
imp 16240 95
all 16241
imp 16242 95
+ 16239 0
= 16244 6671
imp 16245 95
all 16246
imp 16247 95
* 2242 57
+ 16249 20
+ 16250 0
= 16251 8
imp 16252 95
all 16253
imp 16254 95
= 11 16250
imp 16256 95
all 16257
imp 16258 95
= 16239 0
imp 16259 16260
imp 16255 16261
spec 206 16232 689
spec 16262 6599 16263
= 8765 16239
imp 16265 95
all 16266
imp 16267 95
imp 16268 95
spec 8782 16232 8783
+ 6671 16239
s 16271
+ 16272 0
= 16273 16271
imp 16274 95
all 16275
imp 16276 95
+ 6599 16232
spec 173 16278 689
= 8795 16271
imp 16280 95
all 16281
imp 16282 95
= 16273 8794
imp 16284 95
all 16285
imp 16286 95
+ 6693 16250
s 16288
+ 16289 0
= 16290 8807
imp 16291 95
all 16292
imp 16293 95
= 16290 8
imp 16295 95
all 16296
imp 16297 95
imp 8816 16298
imp 16294 16299
* 2270 57
+ 16301 113
+ 8823 16302
s 16303
+ 16304 0
= 16305 20
imp 16306 95
all 16307
imp 16308 95
= 16305 8
imp 16310 95
all 16311
imp 16312 95
imp 109 16313
imp 16309 16314
all 16315
s 16278
spec 126 16317 689
spec 16316 8838 16318
spec 16300 16278 16319
+ 16317 1
= 16321 8838
spec 16285 1 689
+ 16272 1
= 16324 0
+ 8849 15097
+ 8865 15101
= 16327 8865
imp 9736 16328
imp 814 16329
+ 12433 11446
= 16331 843
imp 9742 16332
imp 814 16333
all 16334
= 4889 372
imp 9749 16336
imp 848 16337
all 16338
all 16339
spec 15364 2009 15365
spec 16340 57 16341
spec 16335 8848 16342
spec 16330 0 16343
mp 814 16344 906
mp 9734 16345 9848
= 16317 8849
= 16272 12395
= 16324 15459
imp 2030 16349
imp 16348 16350
= 16289 8
+ 16289 1
= 16353 11
imp 2030 16354
imp 16352 16355
all 16356
= 16304 8
+ 16304 20
= 16359 11
imp 281 16360
imp 16358 16361
all 16362
all 16363
spec 351 16317 689
spec 16364 1 16365
spec 16357 8849 16366
spec 16351 15097 16367
= 16272 0
+ 57 16278
+ 57 16271
= 16371 0
+ 61 9878
+ 9141 16373
+ 61 9883
+ 9150 16375
= 16376 8865
imp 9885 16377
imp 955 16378
+ 61 5033
+ 9157 16380
= 16381 843
imp 9891 16382
imp 955 16383
all 16384
= 5144 372
imp 9898 16386
imp 968 16387
all 16388
all 16389
spec 15672 9878 15673
spec 16390 57 16391
spec 16385 8848 16392
spec 16379 0 16393
mp 955 16394 1010
mp 9882 16395 9967
= 16278 16373
= 16271 0
= 16371 9502
imp 16398 16399
imp 9501 16400
= 16288 0
+ 57 16288
= 16403 11
imp 16402 16404
imp 1390 16405
all 16406
spec 1399 16278 1400
spec 16407 9141 16408
spec 16401 16373 16409
mp 9248 16410 9321
+ 9382 8852
+ 9389 8862
= 16413 16375
imp 9988 16414
imp 955 16415
+ 9397 8872
= 16417 843
imp 9994 16418
imp 955 16419
all 16420
+ 9406 8882
= 16422 372
imp 10001 16423
imp 968 16424
all 16425
all 16426
+ 10011 976
= 16428 372
imp 10010 16429
imp 968 16430
all 16431
all 16432
all 16433
spec 992 9381 1004
spec 16434 7099 16435
spec 16427 57 16436
spec 16421 9878 16437
spec 16416 0 16438
mp 955 16439 1010
mp 9986 16440 10102
= 16232 8852
= 16271 10106
imp 16260 16443
imp 10105 16444
= 16250 0
= 16288 11
imp 16446 16447
imp 10110 16448
all 16449
spec 10122 16232 10123
spec 16450 9382 16451
spec 16445 8852 16452
mp 9499 16453 9721
= 14851 9011
= 16238 9123
= 16239 9125
imp 105 16457
imp 16456 16458
= 16249 8
= 16250 11
imp 281 16461
imp 16460 16462
all 16463
= 16301 8
+ 16301 20
= 16466 11
imp 281 16467
imp 16465 16468
all 16469
all 16470
spec 351 14851 689
spec 16471 0 16472
spec 16464 9011 16473
spec 16459 9012 16474
= 16238 0
* 57 6610
* 57 6634
= 16478 0
* 57 9011
* 57 7099
= 16481 7099
* 57 1
= 16483 1
* 57 8857
= 16485 8857
* 57 9019
= 16487 9019
imp 16486 16488
imp 16484 16489
* 57 3277
= 16491 8
* 57 9026
= 16493 1150
imp 16492 16494
imp 16484 16495
all 16496
= 16483 20
* 57 3287
= 16499 8
* 57 3401
= 16501 372
imp 16500 16502
imp 16498 16503
all 16504
all 16505
= 818 8
* 57 871
= 16508 372
imp 16507 16509
imp 16498 16510
all 16511
all 16512
all 16513
= 835 20
* 57 396
= 16516 372
imp 16507 16517
imp 16515 16518
all 16519
all 16520
all 16521
all 16522
spec 405 57 689
spec 16523 1 16524
spec 16514 7099 16525
spec 16506 1 16526
spec 16497 7099 16527
spec 16490 0 16528
spec 52 57 689
mp 16484 16529 16530
* 57 1534
= 16532 1534
* 57 1543
= 16534 1543
* 57 6995
= 16536 6995
imp 16535 16537
imp 16484 16538
* 57 1553
= 16540 8
* 57 7003
= 16542 1150
imp 16541 16543
imp 16484 16544
all 16545
* 57 1565
= 16547 8
* 57 3445
= 16549 372
imp 16548 16550
imp 16498 16551
all 16552
all 16553
spec 16514 1534 16525
spec 16554 1 16555
spec 16546 1534 16556
spec 16539 8 16557
mp 16484 16558 16530
* 57 822
= 16560 822
* 57 1542
= 16562 1542
* 57 1593
= 16564 1593
imp 16563 16565
imp 16484 16566
* 57 1552
= 16568 8
* 57 1601
= 16570 1150
imp 16569 16571
imp 16484 16572
all 16573
* 57 1564
= 16575 8
* 57 1610
= 16577 372
imp 16576 16578
imp 16498 16579
all 16580
all 16581
spec 16514 822 16525
spec 16582 1 16583
spec 16574 822 16584
spec 16567 20 16585
mp 16484 16586 16530
* 57 57
= 16588 57
* 57 959
= 16590 959
imp 16589 16591
imp 16589 16592
= 16588 8
= 16590 843
imp 16594 16595
imp 16589 16596
all 16597
= 16588 20
= 16590 372
imp 16594 16600
imp 16599 16601
all 16602
all 16603
* 57 976
= 16605 372
imp 16507 16606
imp 16599 16607
all 16608
all 16609
all 16610
spec 16523 57 16524
spec 16611 57 16612
spec 16604 57 16613
spec 16598 57 16614
spec 16593 113 16615
spec 59 57 689
mp 16589 16616 16617
mp 16589 16618 16617
mp 16561 16587 16619
mp 16533 16559 16620
mp 16482 16531 16621
= 16478 61
imp 7107 16623
imp 1422 16624
* 57 2242
= 16626 65
imp 10111 16627
imp 1390 16628
all 16629
= 797 65
imp 281 16631
imp 1390 16632
all 16633
all 16634
spec 389 57 689
spec 16635 6610 16636
spec 16630 57 16637
spec 16625 9011 16638
mp 1422 16639 1433
mp 9122 16640 9323
subst 16479 16480 9011 16622 16641
* 6634 0
* 0 6634
= 16643 16644
spec 72 6610 689
spec 16645 57 16646
subst 16476 16477 9011 16642 16647
mp 16455 16475 16648
mp 9121 16649 9374
subst 16260 9013 8852 9120 16650
mp 16442 16454 16651
subst 16398 16412 16373 16441 16652
mp 16397 16411 16653
subst 16372 16374 8849 16396 16654
spec 353 16278 689
subst 16369 16370 8849 16655 16656
mp 16347 16368 16657
mp 15159 16658 15175
subst 16325 16326 8849 16346 16659
subst 16325 8849 8838 9730 16660
mp 16322 16323 16661
intro 16662
mp 16287 16320 16663
spec 10157 16232 10190
mp 10145 16665 10199
mp 16268 16666 689
mp 16283 16664 16667
mp 16277 16279 16668
intro 16669
mp 16269 16270 16670
mp 16248 16264 16671
s 16239
+ 16673 0
= 16674 6671
imp 16675 95
all 16676
imp 16677 95
imp 16678 95
s 16250
+ 16680 0
= 16681 8
imp 16682 95
all 16683
imp 16684 95
imp 16685 95
imp 16686 16259
spec 343 16232 689
spec 16687 6599 16688
+ 7747 6671
s 16690
+ 16691 0
= 16692 16690
imp 16693 95
all 16694
imp 16695 95
+ 7827 6599
spec 173 16697 689
+ 6671 16673
+ 16699 0
= 16700 16690
imp 16701 95
all 16702
imp 16703 95
= 16692 16699
imp 16705 95
all 16706
imp 16707 95
+ 7113 6693
s 16709
+ 16710 0
+ 6693 16680
= 16711 16712
imp 16713 95
all 16714
imp 16715 95
+ 16712 0
= 16717 8
imp 16718 95
all 16719
imp 16720 95
= 16711 8
imp 16722 95
all 16723
imp 16724 95
imp 16721 16725
imp 16716 16726
+ 8998 8823
s 16728
+ 16729 0
= 16730 20
imp 16731 95
all 16732
imp 16733 95
= 16730 8
imp 16735 95
all 16736
imp 16737 95
imp 109 16738
imp 16734 16739
all 16740
s 16232
+ 6599 16742
s 16697
spec 126 16744 689
spec 16741 16743 16745
spec 16727 16697 16746
+ 16744 1
= 16748 16743
spec 16706 1 689
+ 16691 1
= 16751 0
= 0 16699
= 16699 0
+ 355 8398
+ 806 16755
+ 61 16756
+ 9382 16757
+ 9381 16756
= 16759 8848
+ 355 10715
+ 9386 16761
= 16762 8860
+ 61 16761
+ 9389 16764
= 16765 8865
imp 16763 16766
imp 955 16767
+ 815 2368
+ 9394 16769
= 16770 8
+ 61 16769
+ 9397 16772
= 16773 843
imp 16771 16774
imp 955 16775
all 16776
+ 832 2381
+ 9403 16778
= 16779 8
+ 61 16778
+ 9406 16781
= 16782 372
imp 16780 16783
imp 968 16784
all 16785
all 16786
spec 16434 16756 16435
spec 16787 57 16788
spec 16777 8848 16789
spec 16768 0 16790
mp 955 16791 1010
+ 1261 16755
= 16793 8399
+ 1271 10715
= 16795 8408
+ 54 10715
+ 7479 16797
= 16798 8911
imp 16796 16799
imp 814 16800
+ 1282 2368
= 16802 8
+ 54 2368
+ 7487 16804
= 16805 843
imp 16803 16806
imp 814 16807
all 16808
+ 2385 2381
= 16810 8
+ 54 2381
+ 9440 16812
= 16813 372
imp 16811 16814
imp 848 16815
all 16816
all 16817
spec 10057 16755 10058
spec 16818 57 16819
spec 16809 8399 16820
spec 16801 8 16821
mp 814 16822 906
= 13584 8398
= 13592 8407
= 13595 8442
imp 16825 16826
imp 814 16827
+ 1070 2360
= 16829 8
+ 1332 10873
= 16831 843
imp 16830 16832
imp 814 16833
all 16834
+ 1082 2380
= 16836 8
+ 2610 2609
= 16838 372
imp 16837 16839
imp 848 16840
all 16841
all 16842
spec 10091 8398 10092
spec 16843 57 16844
spec 16835 8398 16845
spec 16828 20 16846
mp 814 16847 906
spec 13619 113 13632
mp 955 16849 1010
mp 6807 16850 6849
mp 16824 16848 16851
mp 16794 16823 16852
mp 16760 16792 16853
= 16742 16757
= 16673 0
= 16699 10106
imp 16856 16857
imp 10105 16858
= 16680 0
= 16712 11
imp 16860 16861
imp 10110 16862
all 16863
spec 10122 16742 10123
spec 16864 9382 16865
spec 16859 16757 16866
mp 9499 16867 9721
+ 57 16232
+ 57 16239
= 16870 0
+ 9141 8852
+ 1384 7099
= 16873 16756
+ 9146 8857
= 16875 16761
+ 9150 8862
= 16877 16764
imp 16876 16878
imp 955 16879
+ 2955 3277
= 16881 8
+ 9157 8872
= 16883 843
imp 16882 16884
imp 955 16885
all 16886
+ 2965 3287
= 16888 8
+ 3086 8882
= 16890 372
imp 16889 16891
imp 968 16892
all 16893
all 16894
spec 15672 7099 15673
spec 16895 57 16896
spec 16887 16756 16897
spec 16880 0 16898
mp 955 16899 1010
+ 1260 1534
= 16901 16755
+ 1274 6995
= 16903 16797
imp 11060 16904
imp 1143 16905
= 11061 8
+ 1285 7003
= 16908 1150
imp 16907 16909
imp 1143 16910
all 16911
+ 1296 3445
= 16913 372
imp 11068 16914
imp 1155 16915
all 16916
all 16917
spec 15050 1534 15051
spec 16918 1 16919
spec 16912 16755 16920
spec 16906 8 16921
mp 1143 16922 1183
= 10313 13594
imp 9941 16924
imp 1143 16925
= 11100 1150
imp 9946 16927
imp 1143 16928
all 16929
= 11104 372
imp 9952 16931
imp 1155 16932
all 16933
all 16934
spec 15079 822 15080
spec 16935 1 16936
spec 16930 8398 16937
spec 16926 20 16938
mp 1143 16939 1183
mp 9939 16940 9965
mp 16902 16923 16941
mp 16874 16900 16942
= 16870 9502
imp 16260 16944
imp 9501 16945
+ 57 16250
= 16947 11
imp 16446 16948
imp 1390 16949
all 16950
spec 1399 16232 1400
spec 16951 9141 16952
spec 16946 8852 16953
mp 9248 16954 9321
mp 16442 16955 16651
subst 16871 16872 16757 16943 16956
spec 353 16232 689
subst 16856 16869 16757 16957 16958
mp 16855 16868 16959
subst 16754 16758 8849 16854 16960
refl 16743
law 16962
subst 16753 16743 8849 16961 16963
= 16744 8849
= 16691 12395
= 16751 15459
imp 2030 16967
imp 16966 16968
= 16710 8
+ 16710 1
= 16971 11
imp 2030 16972
imp 16970 16973
all 16974
= 16729 8
+ 16729 20
= 16977 11
imp 281 16978
imp 16976 16979
all 16980
all 16981
spec 351 16744 689
spec 16982 1 16983
spec 16975 8849 16984
spec 16969 15097 16985
= 16691 0
+ 57 16697
+ 57 16690
= 16989 0
= 16697 16373
= 16690 0
= 16989 9502
imp 16992 16993
imp 9501 16994
= 16709 0
+ 57 16709
= 16997 11
imp 16996 16998
imp 1390 16999
all 17000
spec 1399 16697 1400
spec 17001 9141 17002
spec 16995 16373 17003
mp 9248 17004 9321
+ 8852 9382
+ 7099 9381
= 17007 9878
+ 8857 9386
= 17009 9883
+ 8862 9389
= 17011 16375
imp 17010 17012
imp 814 17013
+ 3277 9394
= 17015 8
+ 8872 9397
= 17017 843
imp 17016 17018
imp 814 17019
all 17020
+ 3287 9403
= 17022 8
+ 8882 9406
= 17024 372
imp 17023 17025
imp 848 17026
all 17027
all 17028
spec 8899 9381 8900
spec 17029 57 17030
spec 17021 9878 17031
spec 17014 0 17032
mp 814 17033 906
= 1544 8509
+ 6995 7479
= 17036 9915
imp 17035 17037
imp 955 17038
+ 7003 7487
= 17040 843
imp 1555 17041
imp 955 17042
all 17043
= 5956 8
+ 3445 9440
= 17046 372
imp 17045 17047
imp 968 17048
all 17049
all 17050
spec 8938 1261 8939
spec 17051 57 17052
spec 17044 823 17053
spec 17039 8 17054
mp 955 17055 1010
= 1594 8552
imp 9086 17057
imp 955 17058
= 1602 843
imp 1600 17060
imp 955 17061
all 17062
= 5982 372
imp 9096 17064
imp 968 17065
all 17066
all 17067
spec 8970 1049 8971
spec 17068 57 17069
spec 17063 822 17070
spec 17059 20 17071
mp 955 17072 1010
mp 1585 17073 9117
mp 1536 17056 17074
mp 17008 17034 17075
= 16690 8988
imp 7589 17077
imp 8986 17078
= 16709 11
imp 9506 17080
imp 8992 17081
all 17082
spec 9005 6599 9006
spec 17083 8852 17084
spec 17079 9382 17085
mp 8984 17086 9376
mp 9499 17087 9721
subst 16992 17006 16373 17076 17088
mp 16991 17005 17089
subst 16990 16374 8849 16396 17090
spec 353 16697 689
subst 16987 16988 8849 17091 17092
mp 16965 16986 17093
mp 15159 17094 15175
subst 16752 16326 8849 16346 17095
subst 16752 8849 16743 16964 17096
mp 16749 16750 17097
intro 17098
mp 16708 16747 17099
= 14955 7747
imp 17101 95
all 17102
imp 17103 95
+ 6693 0
= 17105 7113
imp 17106 95
all 17107
imp 17108 95
+ 7113 8
= 16717 17110
imp 17111 95
all 17112
imp 17113 95
imp 16685 17114
imp 17109 17115
+ 8823 0
= 17117 8998
imp 17118 95
all 17119
imp 17120 95
+ 10117 0
+ 8998 8
= 17122 17123
imp 17124 95
all 17125
imp 17126 95
imp 109 17127
imp 17121 17128
all 17129
+ 16172 0
= 17131 113
imp 17132 95
all 17133
imp 17134 95
+ 16172 20
+ 17136 0
= 17137 136
imp 17138 95
all 17139
imp 17140 95
imp 109 17141
imp 17135 17142
all 17143
all 17144
spec 145 6599 689
spec 17145 7827 17146
spec 17130 16742 17147
spec 17116 6599 17148
= 6599 7827
= 17105 8
imp 17151 95
all 17152
imp 17153 95
imp 7589 17154
spec 111 6599 689
spec 17155 7827 17156
= 0 7747
refl 7827
law 17159
subst 17158 7827 6599 689 17160
mp 17150 17157 17161
mp 17104 17149 17162
mp 16678 17163 689
mp 16704 17100 17164
mp 16696 16698 17165
intro 17166
mp 16679 16689 17167
mp 16243 16672 17168
intro 17169
gen 17170
gen 17171
gen 17172
gen 17173
spec 16237 563 17174
spec 16231 539 17175
spec 16225 237 17176
spec 16220 8 17177
mp 589 17178 689
mp 16217 16218 17179
intro 17180
mp 14932 16215 17181
intro 17182
intro 17183
mp 14936 15214 17184
intro 17185
mp 14939 14941 17186
intro 17187
imp 14435 14426
imp 14454 14445
all 17190
spec 219 588 689
spec 17191 564 17192
spec 17189 8 17193
mp 14425 17194 689
mp 586 17195 689
mp 589 17188 17196
intro 17197
intro 17198
mp 627 14921 17199
intro 17200
= 20 57
imp 13914 17202
= 259 534
imp 17204 95
all 17205
imp 17206 95
+ 13916 113
= 17208 57
imp 17209 95
all 17210
imp 17211 95
imp 17212 95
imp 17207 17213
imp 17214 95
imp 538 17215
imp 17216 95
imp 17203 17217
imp 17218 95
spec 14307 20 14366
mp 14274 17220 689
= 10253 1
imp 17222 14292
all 17223
spec 205 57 14606
imp 13326 95
imp 17226 13497
spec 343 57 689
spec 17227 0 17228
imp 10340 13864
spec 111 10253 689
spec 17230 1 17231
mp 17222 17232 689
mp 13859 13893 17233
mp 10259 10260 17234
intro 17235
mp 17226 17229 17236
mp 13497 17225 17237
= 10 57
imp 17239 95
all 17240
imp 17241 95
imp 17242 95
spec 342 57 14798
mp 17243 17244 17236
mp 225 17238 17245
intro 17246
gen 17247
gen 17248
spec 17224 563 17249
spec 14293 20 17250
mp 13914 17251 689
intro 17252
mp 17203 689 17253
imp 574 10222
= 14602 57
imp 17256 10231
all 17257
+ 7854 6647
+ 17259 0
= 17260 1250
imp 17261 95
all 17262
imp 17263 95
= 13512 17259
imp 17265 95
all 17266
imp 17267 95
+ 7846 6610
= 13529 17269
imp 17270 95
all 17271
imp 17272 95
+ 17269 0
= 17274 8
imp 17275 95
all 17276
imp 17277 95
imp 17278 13543
imp 17273 17279
+ 14602 10253
spec 13558 17281 13561
spec 17280 221 17282
* 609 8
+ 13560 17284
= 17285 17281
spec 17266 17284 689
+ 13511 6718
= 17288 0
+ 17284 609
+ 61 17290
= 0 17259
= 17259 0
+ 14638 10293
+ 10292 10292
= 17295 17290
+ 14645 10300
+ 61 6725
= 17297 17298
imp 7024 17299
imp 814 17300
= 7025 8
+ 915 1586
= 17303 843
imp 17302 17304
imp 814 17305
all 17306
+ 8552 1593
= 17308 372
imp 7032 17309
imp 848 17310
all 17311
all 17312
+ 8559 871
= 17314 372
imp 14660 17315
imp 848 17316
all 17317
all 17318
all 17319
spec 887 10292 900
spec 17320 10292 17321
spec 17313 57 17322
spec 17307 17290 17323
spec 17301 0 17324
mp 814 17325 906
spec 7062 8 7092
mp 3213 17327 3241
mp 3213 17328 3241
mp 17296 17326 17329
= 14602 14638
= 7854 799
+ 799 0
= 17259 17333
imp 10340 17334
imp 17332 17335
= 7846 8
= 17269 11
imp 7101 17338
imp 17337 17339
all 17340
+ 7868 20
= 17342 11
imp 281 17343
imp 8591 17344
all 17345
all 17346
spec 351 14602 689
spec 17347 10253 17348
spec 17341 14638 17349
spec 17336 10293 17350
mp 17331 17351 14700
mp 10338 17352 10434
subst 17293 17294 17291 17330 17353
refl 17281
law 17355
subst 17292 17281 17291 17354 17356
+ 17284 1
+ 54 17358
+ 13679 17359
+ 13344 17358
= 17361 17290
+ 6718 1
+ 7920 17363
= 17364 6725
+ 54 17363
+ 13681 17366
= 17367 17298
imp 17365 17368
imp 814 17369
+ 6731 1
+ 7926 17371
= 17372 8
+ 54 17371
+ 7981 17374
= 17375 843
imp 17373 17376
imp 814 17377
all 17378
+ 6744 1
+ 7938 17380
= 17381 8
+ 54 17380
+ 7989 17383
= 17384 372
imp 17382 17385
imp 848 17386
all 17387
all 17388
spec 13703 17358 13704
spec 17389 57 17390
spec 17379 17290 17391
spec 17370 0 17392
mp 814 17393 906
+ 6808 1
+ 8021 17395
= 17396 6809
imp 2652 17397
imp 6807 17398
= 17396 6816
imp 2658 17400
imp 6807 17401
all 17402
= 17396 372
imp 2658 17404
imp 6821 17405
all 17406
all 17407
+ 8021 6827
= 17409 372
imp 2669 17410
imp 6821 17411
all 17412
all 17413
all 17414
spec 6842 609 6843
spec 17415 1 17416
spec 17408 609 17417
spec 17403 609 17418
spec 17399 8 17419
mp 6807 17420 6849
mp 2652 17421 2683
mp 17362 17394 17422
= 17284 17359
= 6718 0
= 17288 13713
imp 17425 17426
imp 13712 17427
= 6731 0
+ 13528 6731
= 17430 11
imp 17429 17431
imp 13717 17432
all 17433
spec 13729 17284 13730
spec 17434 13679 17435
spec 17428 17359 17436
mp 13711 17437 13812
* 609 10360
* 609 10359
= 17440 17358
* 609 1
= 17442 1
* 609 807
= 17444 17363
* 609 10364
= 17446 17366
imp 17445 17447
imp 17443 17448
* 609 819
= 17450 8
* 609 913
= 17452 1150
imp 17451 17453
imp 17443 17454
all 17455
= 17442 20
* 609 836
= 17458 8
* 609 922
= 17460 372
imp 17459 17461
imp 17457 17462
all 17463
all 17464
= 6731 8
* 609 871
= 17467 372
imp 17466 17468
imp 17457 17469
all 17470
all 17471
all 17472
= 6744 20
* 609 396
= 17475 372
imp 17466 17476
imp 17474 17477
all 17478
all 17479
all 17480
all 17481
spec 405 609 689
spec 17482 1 17483
spec 17473 10359 17484
spec 17465 1 17485
spec 17456 17358 17486
spec 17449 0 17487
spec 52 609 689
mp 17443 17488 17489
* 609 57
= 17491 609
* 609 957
= 17493 17395
imp 17443 17494
imp 17492 17495
= 17442 8
= 17493 6816
imp 17497 17498
imp 17492 17499
all 17500
= 17491 20
= 17493 372
imp 17497 17503
imp 17502 17504
all 17505
all 17506
* 609 976
= 17508 372
imp 17466 17509
imp 17502 17510
all 17511
all 17512
all 17513
spec 17482 57 17483
spec 17514 1 17515
spec 17507 609 17516
spec 17501 1 17517
spec 17496 8 17518
spec 59 609 689
mp 17492 17519 17520
mp 17443 17521 17489
mp 17441 17490 17522
= 609 609
= 6718 6808
imp 281 17525
imp 17524 17526
= 6731 65
imp 632 17528
imp 13416 17529
all 17530
= 6718 65
imp 281 17532
imp 13416 17533
all 17534
all 17535
spec 389 609 689
spec 17536 8 17537
spec 17531 609 17538
spec 17527 10360 17539
refl 609
law 17541
mp 17524 17540 17542
mp 10398 17543 10431
subst 17425 17439 17359 17523 17544
mp 17424 17438 17545
subst 17289 17360 17291 17423 17546
subst 17289 17291 17281 17357 17547
mp 17286 17287 17548
intro 17549
mp 17268 17283 17550
= 14612 57
imp 17552 95
all 17553
imp 17554 95
= 14625 57
imp 17556 95
all 17557
imp 17558 95
= 17274 1250
imp 17560 95
all 17561
imp 17562 95
imp 13864 17563
imp 17559 17564
+ 7868 0
= 17566 57
imp 17567 95
all 17568
imp 17569 95
+ 17342 0
= 17571 1250
imp 17572 95
all 17573
imp 17574 95
imp 109 17575
imp 17570 17576
all 17577
+ 7889 0
= 17579 113
imp 17580 95
all 17581
imp 17582 95
+ 8597 0
= 17584 136
imp 17585 95
all 17586
imp 17587 95
imp 109 17588
imp 17583 17589
all 17590
all 17591
spec 145 14602 689
spec 17592 57 17593
spec 17578 10253 17594
spec 17565 0 17595
spec 14784 57 14785
mp 17256 17597 689
mp 17555 17596 17598
mp 14816 17599 689
mp 17264 17551 17600
mp 13516 13517 17601
intro 17602
mp 14817 14818 17603
intro 17604
gen 17605
gen 17606
spec 17258 563 17607
spec 17255 20 17608
mp 579 17609 689
mp 17207 689 17610
+ 14827 20
= 17612 57
spec 17210 57 689
= 14832 57
imp 574 17615
= 14836 57
imp 17256 17617
all 17618
= 14846 57
imp 17620 95
all 17621
imp 17622 95
spec 14864 57 14865
= 610 14841
imp 17625 95
all 17626
imp 17627 95
imp 17628 95
spec 17227 14836 17228
+ 57 14841
s 17631
+ 17632 0
= 17633 17631
imp 17634 95
all 17635
imp 17636 95
+ 57 14836
spec 173 17638 689
+ 7854 609
+ 17640 0
= 17641 17631
imp 17642 95
all 17643
imp 17644 95
= 17633 17640
imp 17646 95
all 17647
imp 17648 95
+ 57 14852
s 17650
+ 17651 0
+ 7846 609
= 17652 17653
imp 17654 95
all 17655
imp 17656 95
+ 17653 0
= 17658 8
imp 17659 95
all 17660
imp 17661 95
= 17652 8
imp 17663 95
all 17664
imp 17665 95
imp 17662 17666
imp 17657 17667
+ 16238 113
+ 57 17669
s 17670
+ 17671 0
= 17672 20
imp 17673 95
all 17674
imp 17675 95
= 17672 8
imp 17677 95
all 17678
imp 17679 95
imp 109 17680
imp 17676 17681
all 17682
+ 14602 609
s 17638
spec 126 17685 689
spec 17683 17684 17686
spec 17668 17638 17687
+ 17685 1
= 17689 17684
spec 17647 1 689
+ 17632 1
= 17692 0
+ 796 6719
+ 61 17694
= 0 17640
= 17640 0
+ 14638 13345
+ 10292 13344
= 17699 17694
+ 798 7920
= 17701 7915
+ 14645 13351
+ 61 7915
= 17703 17704
imp 17702 17705
imp 814 17706
+ 822 7926
= 17708 8
+ 915 13358
= 17710 843
imp 17709 17711
imp 814 17712
all 17713
+ 1542 7938
= 17715 8
+ 8552 13366
= 17717 372
imp 17716 17718
imp 848 17719
all 17720
all 17721
spec 17320 13344 17321
spec 17722 57 17723
spec 17714 17694 17724
spec 17707 0 17725
mp 814 17726 906
+ 959 8021
= 17728 8023
imp 6805 17729
imp 814 17730
= 17728 843
imp 6815 17732
imp 814 17733
all 17734
= 17728 372
imp 6815 17736
imp 848 17737
all 17738
all 17739
spec 1643 609 1644
spec 17740 57 17741
spec 17735 6719 17742
spec 17731 8 17743
mp 814 17744 906
mp 6805 17745 6866
mp 17700 17727 17746
= 17640 17333
imp 13430 17748
imp 17332 17749
= 17653 11
imp 13430 17751
imp 17337 17752
all 17753
spec 17347 609 17348
spec 17754 14638 17755
spec 17750 13345 17756
mp 17331 17757 14700
mp 13409 17758 13473
subst 17697 17698 17695 17747 17759
refl 17684
law 17761
subst 17696 17684 17695 17760 17762
+ 17695 10457
+ 17694 10456
= 17765 17694
+ 17704 10461
= 17767 17704
imp 8295 17768
imp 814 17769
= 8296 8
= 8298 843
imp 17771 17772
imp 814 17773
all 17774
= 8305 372
imp 8303 17776
imp 848 17777
all 17778
all 17779
+ 8265 113
= 17781 8
+ 8312 871
= 17783 372
imp 17782 17784
imp 848 17785
all 17786
all 17787
all 17788
spec 887 17694 900
spec 17789 10456 17790
spec 17780 57 17791
spec 17775 17694 17792
spec 17770 0 17793
mp 814 17794 906
spec 8338 8 8358
mp 814 17796 906
mp 7304 17797 7357
mp 17766 17795 17798
= 17685 17695
= 17632 7916
+ 7916 0
= 17692 17802
imp 2030 17803
imp 17801 17804
= 17651 8
+ 17651 1
= 17807 11
imp 2030 17808
imp 17806 17809
all 17810
= 17671 8
+ 17671 20
= 17813 11
imp 281 17814
imp 17812 17815
all 17816
all 17817
spec 351 17685 689
spec 17818 1 17819
spec 17811 17695 17820
spec 17805 10457 17821
= 17632 0
+ 57 17638
+ 57 17631
= 17825 0
+ 10291 13569
+ 10290 10283
= 17828 17694
+ 10299 13580
= 17830 17704
imp 8432 17831
imp 955 17832
= 8433 8
= 8436 843
imp 17834 17835
imp 955 17836
all 17837
= 8443 372
imp 8441 17839
imp 968 17840
all 17841
all 17842
spec 13761 10283 13762
spec 17843 57 17844
spec 17838 17694 17845
spec 17833 0 17846
mp 955 17847 1010
spec 8465 8 8477
mp 955 17849 1010
mp 6805 17850 6866
mp 17829 17848 17851
= 17638 13569
= 17631 0
= 17825 10341
imp 17854 17855
imp 1404 17856
= 17650 0
+ 57 17650
= 17859 11
imp 17858 17860
imp 1390 17861
all 17862
spec 1399 17638 1400
spec 17863 10291 17864
spec 17857 13569 17865
mp 10339 17866 10357
+ 10291 14638
+ 10299 14645
= 17869 13580
imp 10298 17870
imp 955 17871
+ 1314 915
= 17873 843
imp 10306 17874
imp 955 17875
all 17876
= 9942 372
imp 10312 17878
imp 968 17879
all 17880
all 17881
spec 13761 10292 13762
spec 17882 57 17883
spec 17877 10283 17884
spec 17872 0 17885
mp 955 17886 1010
mp 10296 17887 10336
= 14836 14638
= 17631 10341
imp 14862 17890
imp 1404 17891
= 14852 0
= 17650 11
imp 17893 17894
imp 1390 17895
all 17896
spec 1399 14836 1400
spec 17897 10291 17898
spec 17892 14638 17899
mp 10339 17900 10357
= 14835 10293
= 14840 1529
= 14841 14679
imp 105 17904
imp 17903 17905
= 14851 8
= 14852 11
imp 281 17908
imp 17907 17909
all 17910
= 16238 8
+ 16238 20
= 17913 11
imp 281 17914
imp 17912 17915
all 17916
all 17917
spec 351 14835 689
spec 17918 0 17919
spec 17911 10293 17920
spec 17906 13572 17921
= 14840 0
* 57 10253
* 57 6647
= 17925 0
* 57 10293
* 57 10292
= 17928 10292
* 57 798
= 17930 798
* 57 10300
= 17932 10300
imp 17931 17933
imp 16484 17934
= 16560 8
* 57 1586
= 17937 1150
imp 17936 17938
imp 16484 17939
all 17940
= 16562 8
= 16564 372
imp 17942 17943
imp 16498 17944
all 17945
all 17946
spec 16514 10292 16525
spec 17947 1 17948
spec 17941 10292 17949
spec 17935 0 17950
mp 16484 17951 16530
spec 16593 8 16615
mp 16589 17953 16617
mp 16589 17954 16617
mp 17929 17952 17955
= 17925 61
imp 10340 17957
imp 1422 17958
= 16477 65
imp 7101 17960
imp 1390 17961
all 17962
spec 16635 10253 16636
spec 17963 57 17964
spec 17959 10293 17965
mp 1422 17966 1433
mp 10338 17967 10434
subst 17926 17927 10293 17956 17968
* 6647 0
* 0 6647
= 17970 17971
spec 72 10253 689
spec 17972 57 17973
subst 17923 17924 10293 17969 17974
mp 17902 17922 17975
mp 13638 17976 13672
subst 14862 14641 14638 14677 17977
mp 17889 17901 17978
subst 17854 17868 13569 17888 17979
mp 17853 17867 17980
subst 17826 17827 17695 17852 17981
spec 353 17638 689
subst 17823 17824 17695 17982 17983
mp 17800 17822 17984
mp 10485 17985 10501
subst 17693 17764 17695 17799 17986
subst 17693 17695 17684 17763 17987
mp 17690 17691 17988
intro 17989
mp 17649 17688 17990
= 17658 1250
imp 17992 95
all 17993
imp 17994 95
imp 13326 17995
imp 17559 17996
spec 17578 609 17594
spec 17997 14836 17998
mp 17555 17999 17598
mp 17628 18000 689
mp 17645 17991 18001
mp 17637 17639 18002
intro 18003
mp 17629 17630 18004
mp 17623 17624 18005
= 14876 57
imp 18007 95
all 18008
imp 18009 95
imp 18010 95
spec 14889 57 14890
= 610 14875
imp 18013 95
all 18014
imp 18015 95
= 610 14882
imp 18017 95
all 18018
imp 18019 95
imp 14887 13326
imp 18020 18021
s 14836
spec 13335 18023 13336
spec 18022 57 18024
+ 609 16
= 18026 18023
spec 18014 16 689
+ 609 6599
= 18029 0
= 0 14875
= 14875 0
spec 353 14836 689
subst 18032 17638 13569 17980 18033
refl 18023
law 18035
subst 18031 18023 13569 18034 18036
+ 13345 14704
+ 13351 14706
= 18039 13580
imp 13350 18040
imp 955 18041
+ 13358 14711
= 18043 843
imp 13357 18044
imp 955 18045
all 18046
+ 13366 14717
= 18048 372
imp 13365 18049
imp 968 18050
all 18051
all 18052
+ 13375 976
= 18054 372
imp 13374 18055
imp 968 18056
all 18057
all 18058
all 18059
spec 992 13344 1004
spec 18060 10359 18061
spec 18053 57 18062
spec 18047 10283 18063
spec 18042 0 18064
mp 955 18065 1010
mp 13348 18066 13407
= 18029 13412
imp 7583 18068
imp 13411 18069
+ 609 6671
= 18071 11
imp 7589 18072
imp 13416 18073
all 18074
spec 13425 16 13426
spec 18075 13345 18076
spec 18070 14704 18077
mp 13409 18078 13473
mp 14730 18079 14777
subst 18030 18038 13569 18067 18080
subst 18030 13569 18023 18037 18081
mp 18027 18028 18082
intro 18083
mp 18016 18025 18084
mp 18010 18085 689
mp 13313 13314 18086
intro 18087
mp 18011 18012 18088
mp 14870 18006 18089
intro 18090
gen 18091
gen 18092
spec 17619 563 18093
spec 17616 20 18094
mp 579 18095 689
mp 17613 17614 18096
intro 18097
mp 17212 17611 18098
intro 18099
intro 18100
mp 17216 17254 18101
intro 18102
mp 17219 17221 18103
intro 18104
imp 14478 14474
imp 14484 14480
all 18107
spec 219 57 689
spec 18108 564 18109
spec 18106 20 18110
mp 14469 18111 689
mp 577 18112 689
mp 579 18105 18113
intro 18114
intro 18115
mp 618 17201 18116
intro 18117
mp 608 689 689
intro 18119
intro 18120
mp 14394 689 18121
intro 18122
dne 18123
mp 608 18118 18124
intro 18125
mp 603 689 689
intro 18127
intro 18128
mp 14394 689 18129
intro 18130
dne 18131
mp 603 18126 18132
intro 18133
mp 596 689 689
intro 18135
intro 18136
mp 14424 689 18137
intro 18138
dne 18139
mp 596 18134 18140
intro 18141
mp 590 689 689
intro 18143
intro 18144
mp 14424 689 18145
intro 18146
dne 18147
mp 590 18142 18148
intro 18149
mp 581 689 689
intro 18151
intro 18152
mp 14468 689 18153
intro 18154
dne 18155
mp 581 18150 18156
intro 18157
mp 580 689 689
intro 18159
intro 18160
mp 14468 689 18161
intro 18162
dne 18163
mp 580 18158 18164
intro 18165
mp 573 689 689
intro 18167
intro 18168
mp 14524 689 18169
intro 18170
dne 18171
mp 573 18166 18172
intro 18173
mp 566 689 689
intro 18175
intro 18176
mp 14524 689 18177
intro 18178
dne 18179
mp 566 18174 18180
intro 18181
mp 13938 689 689
intro 18183
intro 18184
mp 13940 689 18185
intro 18186
dne 18187
mp 538 18188 689
mp 556 689 689
intro 18190
intro 18191
mp 13936 18189 18192
intro 18193
dne 18194
intro 18195
mp 557 18182 18196
intro 18197
mp 14117 689 689
intro 18199
intro 18200
mp 14119 689 18201
intro 18202
dne 18203
mp 538 18204 689
mp 551 689 689
intro 18206
intro 18207
mp 14115 18205 18208
intro 18209
dne 18210
intro 18211
mp 552 18198 18212
intro 18213
mp 14271 689 689
intro 18215
intro 18216
mp 14273 689 18217
intro 18218
dne 18219
mp 538 18220 689
mp 545 689 689
intro 18222
intro 18223
mp 14269 18221 18224
intro 18225
dne 18226
intro 18227
mp 546 18214 18228
intro 18229
intro 18230
intro 18231
intro 18232
intro 18233
intro 18234
intro 18235
intro 18236
gen 18237
gen 18238
gen 18239
gen 18240
gen 18241
gen 18242
gen 18243
gen 18244
gen 18245
intro 18246
imp 444 2040
+ 76 1
= 18249 1
imp 18250 95
all 18251
imp 18252 95
imp 18253 95
imp 471 18254
imp 18255 95
imp 471 18256
imp 18257 95
imp 18248 18258
imp 18259 95
imp 677 444
= 161 128
imp 18262 95
all 18263
imp 18264 95
+ 395 20
= 18266 1
imp 18267 95
all 18268
imp 18269 95
imp 18270 95
imp 18265 18271
imp 18272 95
imp 6397 18273
imp 18274 95
imp 18261 18275
imp 18276 95
imp 677 183
+ 395 8
= 18279 1
imp 18280 95
all 18281
imp 18282 95
imp 18283 95
imp 449 18284
imp 18285 95
imp 6397 18286
imp 18287 95
imp 18278 18288
imp 18289 95
imp 18290 105
imp 18277 18291
all 18292
spec 14042 8 14043
spec 18293 0 18294
spec 14040 1 18295
mp 529 18296 689
mp 18248 689 14048
mp 471 689 689
* 8 1
+ 18300 1
= 18301 1
spec 18251 1 689
* 20 1
+ 18304 1
= 18305 0
= 18305 2
mul0 8
law 18308
refl 18301
law 18310
subst 18307 18300 1 18309 18311
subst 18306 1142 1 1215 18312
mp 18302 18303 18313
intro 18314
mp 18253 18299 18315
intro 18316
intro 18317
mp 18257 18298 18318
intro 18319
mp 18260 18297 18320
intro 18321
gen 18322
gen 18323
mp 532 18247 18324
intro 18325
imp 118 95
= 16 20
spec 508 8 689
mp 212 689 689
intro 18330
intro 18331
mp 215 689 18332
intro 18333
dne 18334
= 11 128
imp 18336 95
all 18337
imp 18338 95
imp 723 18339
spec 198 20 689
spec 18340 8 18341
mp 18327 18342 689
mp 211 18335 18343
spec 18 0 689
spec 17 8 18345
subst 7583 11 20 18344 18346
mp 18328 18329 18347
intro 18348
mp 510 689 18349
intro 18350
= 0 8
mp 213 689 689
intro 18353
intro 18354
mp 215 689 18355
intro 18356
dne 18357
mp 118 18358 689
refl 0
law 18360
subst 18352 0 1 18359 18361
spec 103 20 689
subst 18339 1 0 18362 18363
mp 510 689 18364
intro 18365
mp 18327 18351 18366
intro 18367
dne 18368
intro 18369
gen 18370
gen 18371
gen 18372
mp 518 18326 18373
intro 18374
+ 149 0
= 18376 128
imp 18377 95
imp 449 18378
imp 18379 95
imp 18380 95
all 18381
imp 18382 95
imp 299 18383
imp 18384 95
imp 14027 18385
imp 18386 95
imp 18387 95
all 18388
= 430 237
imp 18390 95
imp 322 18391
imp 18392 95
imp 18393 95
all 18394
imp 18395 95
imp 471 18396
imp 18397 95
imp 467 18398
imp 18399 95
imp 18400 95
all 18401
imp 18402 95
spec 479 20 689
spec 18403 8 18404
= 28 128
imp 18406 95
all 18407
imp 18408 95
+ 8 76
= 18410 113
spec 18407 76 689
+ 20 149
= 18413 0
= 148 237
imp 18415 95
imp 273 18416
imp 18417 95
imp 18418 95
all 18419
imp 18420 95
imp 6397 18421
imp 18422 95
imp 18261 18423
imp 18424 95
imp 677 6526
= 18279 237
imp 18427 95
all 18428
imp 18429 95
imp 18430 95
imp 449 18431
imp 18432 95
imp 6397 18433
imp 18434 95
imp 18426 18435
imp 18436 95
imp 18437 18377
imp 18425 18438
imp 13943 444
= 221 237
imp 18441 95
all 18442
imp 18443 95
* 237 20
+ 18445 0
= 18446 362
imp 18447 95
imp 2266 18448
imp 18449 95
imp 18450 95
all 18451
imp 18452 95
imp 18444 18453
imp 18454 95
imp 18440 18455
imp 18456 95
= 0 237
imp 13943 18458
+ 369 8
= 18460 362
imp 18461 95
all 18462
imp 18463 95
imp 18464 95
imp 273 18465
imp 18466 95
imp 18444 18467
imp 18468 95
imp 18459 18469
imp 18470 95
imp 18471 276
imp 18457 18472
all 18473
= 450 539
imp 18475 95
imp 449 18476
imp 18477 95
imp 18478 95
all 18479
imp 18480 95
imp 299 18481
imp 18482 95
imp 445 18483
imp 18484 95
= 0 362
imp 293 18486
= 323 539
imp 18488 95
all 18489
imp 18490 95
imp 18491 95
imp 322 18492
imp 18493 95
imp 299 18494
imp 18495 95
imp 18487 18496
imp 18497 95
= 430 362
imp 18498 18499
imp 18485 18500
all 18501
all 18502
spec 492 113 689
spec 18503 20 18504
spec 18474 0 18505
spec 18439 8 18506
mp 18387 18507 689
mp 316 18508 689
* 0 20
+ 18510 8
+ 149 20
= 0 18512
= 18512 45
* 0 113
= 304 18515
spec 72 20 689
spec 18516 0 18517
refl 372
law 18519
subst 18514 76 18510 18518 18520
subst 18513 372 18511 18521 18520
+ 8 18510
= 28 45
spec 18 8 689
spec 18524 18510 18525
= 18413 28
refl 18410
law 18528
subst 18527 76 18510 18518 18529
subst 18414 18523 18511 18526 18530
subst 18414 18511 372 18522 18531
subst 18414 372 113 18509 18532
mp 18411 18412 18533
intro 18534
mp 18409 689 18535
intro 18536
gen 18537
mp 18389 18405 18538
intro 18539
dne 18540
intro 18541
gen 18542
gen 18543
gen 18544
mp 514 18375 18545
intro 18546
imp 293 95
imp 677 293
+ 264 0
= 18550 237
imp 18551 95
imp 273 18552
imp 18553 95
imp 18554 95
all 18555
imp 18556 95
imp 6397 18557
imp 18558 95
imp 18549 18559
imp 18560 95
imp 18437 454
imp 18561 18562
imp 6397 18563
imp 18471 279
imp 18457 18565
imp 18444 18566
all 18567
imp 18499 95
imp 322 18569
imp 18570 95
imp 18498 18571
imp 18485 18572
imp 299 18573
all 18574
all 18575
spec 486 113 689
spec 18576 20 18577
spec 18568 8 18578
spec 18564 0 18579
= 1 20
imp 18581 95
= 5 113
imp 18583 95
all 18584
imp 18585 95
imp 2030 95
imp 18587 225
imp 103 18588
spec 202 1 689
spec 18589 20 18590
mp 18586 18591 18363
subst 183 1 20 689 2046
mp 293 689 18593
intro 18594
mp 18582 18592 18595
mp 299 18580 18596
mp 461 18597 689
mp 334 18598 689
mp 431 689 689
intro 18600
intro 18601
mp 433 18599 18602
intro 18603
dne 18604
mp 431 689 18605
intro 18606
+ 383 8
= 18608 0
mp 318 689 689
intro 18610
intro 18611
mp 333 689 18612
intro 18613
dne 18614
mp 293 18615 689
spec 6 0 689
= 18608 16
= 383 0
= 383 18510
refl 75
law 18621
subst 18620 20 1 689 18622
subst 18619 806 1 1231 18623
refl 430
law 18625
subst 18618 75 1 18624 18626
subst 18609 5 0 18617 18627
subst 18609 0 113 18616 18628
mp 431 689 18629
intro 18630
mp 18548 18607 18631
intro 18632
dne 18633
intro 18634
intro 18635
gen 18636
gen 18637
gen 18638
gen 18639
mp 493 18547 18640
intro 18641
mp 458 689 689
intro 18643
intro 18644
mp 460 689 18645
intro 18646
dne 18647
mp 299 18648 689
= 18608 128
imp 18650 95
imp 18265 18651
imp 18652 95
= 18266 237
imp 18654 95
all 18655
imp 18656 95
imp 18657 95
imp 18265 18658
imp 18659 95
imp 263 18655
imp 18661 95
+ 391 0
= 18663 362
imp 18664 95
imp 2266 18665
imp 18666 95
= 8 20
imp 18668 95
imp 632 18669
+ 264 8
= 18671 237
imp 18672 95
imp 2233 18673
imp 18674 95
= 259 362
imp 18676 95
all 18677
imp 18678 95
+ 391 20
= 18680 362
imp 18681 95
imp 18679 18682
imp 18683 95
* 237 8
+ 18685 0
= 18686 362
imp 18687 95
imp 2266 18688
imp 18689 95
imp 625 282
imp 18691 95
imp 18690 18692
imp 18684 18693
= 236 539
imp 18695 95
all 18696
imp 18697 95
* 362 237
+ 18699 113
= 18700 539
imp 18701 95
imp 18698 18702
imp 18703 95
= 10 539
imp 18705 95
all 18706
imp 18707 95
* 362 8
+ 18709 0
= 18710 539
imp 18711 95
imp 18708 18712
imp 18713 95
imp 632 95
imp 3817 18715
imp 18716 95
imp 18714 18717
imp 18704 18718
all 18719
= 259 563
imp 18721 95
all 18722
imp 18723 95
* 539 362
+ 18725 20
= 18726 563
imp 18727 95
imp 18724 18728
imp 18729 95
= 10 563
imp 18731 95
all 18732
imp 18733 95
* 539 8
+ 18735 0
= 18736 563
imp 18737 95
imp 18734 18738
imp 18739 95
imp 3822 282
imp 18741 95
imp 18740 18742
imp 18730 18743
all 18744
all 18745
= 259 533
imp 18747 95
all 18748
imp 18749 95
* 563 113
+ 18751 20
= 18752 533
imp 18753 95
imp 18750 18754
imp 18755 95
* 563 8
+ 18757 0
= 18758 533
imp 18759 95
imp 699 18760
imp 18761 95
imp 18762 284
imp 18756 18763
all 18764
all 18765
all 18766
= 265 702
imp 18768 95
imp 263 18769
imp 18770 95
= 275 702
imp 18772 95
imp 273 18773
imp 18774 95
imp 18775 284
imp 18771 18776
all 18777
all 18778
all 18779
all 18780
spec 291 237 689
spec 18781 128 18782
spec 18767 113 18783
spec 18746 8 18784
spec 18720 0 18785
spec 18694 20 18786
mp 18675 18787 689
mp 18662 18788 689
mp 18668 689 689
intro 18790
intro 18791
mp 18670 18789 18792
intro 18793
dne 18794
subst 18667 8 20 18795 689
intro 18796
mp 263 689 689
mp 18654 18798 689
intro 18799
mp 18662 18797 18800
mp 269 689 18801
intro 18802
gen 18803
mp 18656 689 18804
intro 18805
dne 18806
intro 18807
mp 18657 689 689
intro 18809
intro 18810
mp 18659 689 18811
intro 18812
dne 18813
mp 18657 18808 18814
intro 18815
mp 18265 689 689
intro 18817
intro 18818
mp 18659 689 18819
intro 18820
dne 18821
mp 18265 18816 18822
intro 18823
= 8 128
imp 677 18825
imp 6397 18660
imp 18827 95
imp 18826 18828
mp 18827 689 689
intro 18830
intro 18831
mp 18829 689 18832
intro 18833
dne 18834
mp 6397 18835 689
mp 18660 18824 18836
intro 18837
mp 451 689 689
intro 18839
intro 18840
mp 453 689 18841
intro 18842
dne 18843
mp 451 18838 18844
intro 18845
mp 449 689 689
intro 18847
intro 18848
mp 453 689 18849
intro 18850
dne 18851
mp 449 18846 18852
intro 18853
mp 454 18854 689
mp 18653 689 18855
intro 18856
gen 18857
mp 456 18649 18858
intro 18859
dne 18860
intro 18861
intro 18862
intro 18863
gen 18864
gen 18865
gen 18866
gen 18867
mp 487 18642 18868
intro 18869
= 430 128
imp 18871 95
imp 322 18872
imp 18873 95
imp 18874 95
all 18875
imp 18876 95
imp 18877 95
all 18878
imp 18879 95
imp 225 18880
spec 442 8 689
spec 18881 0 18882
spec 18589 0 18590
spec 103 0 689
mp 103 18884 18885
subst 183 1 0 689 2046
mp 183 689 18887
intro 18888
mp 18587 18886 18889
mp 225 18883 18890
imp 18389 95
imp 279 95
all 18893
imp 18894 95
imp 6397 18895
imp 18896 95
imp 18278 18897
imp 18898 95
imp 18899 95
all 18900
imp 18901 95
spec 18900 8 689
imp 454 18561
imp 279 18457
all 18905
imp 18571 18485
all 18907
all 18908
spec 465 113 689
spec 18909 20 18910
spec 18906 8 18911
spec 18904 0 18912
mp 434 18913 689
mp 461 18903 18914
intro 18915
mp 18902 689 18916
intro 18917
gen 18918
mp 436 689 18919
intro 18920
dne 18921
mp 18892 689 18922
intro 18923
gen 18924
mp 439 18891 18925
intro 18926
dne 18927
mp 478 689 18928
intro 18929
imp 183 2040
+ 18300 0
= 18932 20
imp 18933 95
imp 231 18934
imp 18935 95
imp 18936 95
all 18937
imp 18938 95
imp 225 18939
imp 18940 95
imp 18931 18941
imp 18942 95
spec 476 1 689
mp 18931 689 14048
imp 225 18587
spec 181 1 689
spec 18946 0 18947
mp 225 18948 689
subst 18352 0 1 689 18361
mp 2030 18949 18950
intro 18951
dne 18952
intro 18953
mp 18940 18945 18954
intro 18955
mp 18943 18944 18956
intro 18957
mp 478 689 18958
intro 18959
mp 184 18930 18960
intro 18961
dne 18962
gen 18963
gen 18964
mp 480 18870 18965
intro 18966
spec 18946 20 18947
= 221 160
imp 18969 95
all 18970
imp 18971 95
imp 178 225
imp 18972 18973
spec 10273 185 10275
spec 18974 20 18975
imp 103 410
spec 167 1 689
spec 18977 0 18978
mp 103 18979 18885
mp 410 18976 18980
mp 322 689 689
intro 18982
intro 18983
mp 433 689 18984
intro 18985
dne 18986
mp 322 18981 18987
mp 299 18968 18988
refl 20
law 18990
subst 317 20 1 689 18991
mp 18581 18989 18992
intro 18993
dne 18994
intro 18995
mp 445 689 18996
spec 455 0 689
mp 434 18998 689
intro 18999
intro 19000
mp 458 18997 19001
intro 19002
intro 19003
gen 19004
gen 19005
gen 19006
gen 19007
mp 466 18967 19008
intro 19009
spec 226 0 689
mp 225 19011 689
imp 18383 95
all 19013
imp 19014 95
imp 18396 95
all 19016
imp 19017 95
refl 8
law 19019
subst 494 8 185 689 19020
= 10 160
imp 19022 95
all 19023
imp 19024 95
* 160 0
+ 19026 8
= 19027 128
imp 19028 95
all 19029
imp 19030 95
imp 19031 95
imp 19025 19032
imp 19033 95
imp 19034 95
all 19035
spec 428 0 689
spec 427 20 19037
= 10 235
imp 19039 95
all 19040
imp 19041 95
* 258 8
+ 19043 0
= 19044 237
imp 19045 95
imp 19042 19046
imp 19047 95
imp 19048 95
all 19049
imp 19050 95
imp 19051 95
all 19052
imp 19053 95
= 10 238
imp 19055 95
all 19056
imp 19057 95
+ 243 0
= 19059 362
imp 19060 95
imp 19058 19061
imp 19062 95
imp 19063 95
all 19064
imp 19065 95
imp 19066 95
all 19067
imp 19068 95
spec 19067 0 689
= 161 258
imp 19071 95
all 19072
imp 19073 95
imp 19074 19029
imp 19075 95
spec 19049 8 689
mp 19074 689 689
mp 19028 19078 689
intro 19079
mp 19076 19077 19080
intro 19081
mp 19051 19070 19082
intro 19083
mp 19069 689 19084
intro 19085
gen 19086
mp 19030 689 19087
intro 19088
dne 19089
intro 19090
mp 19031 689 689
intro 19092
intro 19093
mp 19033 689 19094
intro 19095
dne 19096
mp 19031 19091 19097
intro 19098
mp 19025 689 689
intro 19100
intro 19101
mp 19033 689 19102
intro 19103
dne 19104
mp 19025 19099 19105
intro 19106
mp 19034 19107 689
mp 19054 689 19108
intro 19109
gen 19110
mp 19036 19038 19111
intro 19112
dne 19113
subst 19018 185 8 19021 19114
mp 19015 689 19115
intro 19116
gen 19117
mp 188 19012 19118
intro 19119
dne 19120
intro 19121
gen 19122
gen 19123
mp 443 19010 19124
intro 19125
= 417 160
imp 19127 95
all 19128
imp 19129 95
imp 19130 95
imp 415 19131
imp 19132 95
imp 19133 95
all 19134
imp 19135 95
imp 427 19136
all 19137
= 19027 1
imp 19139 95
all 19140
imp 19141 95
imp 19142 95
imp 19025 19143
imp 19144 95
imp 19145 95
all 19146
imp 19147 95
ind 427
+ 64 1
= 19150 1
imp 19151 95
all 19152
imp 19153 95
imp 19154 95
imp 410 19155
imp 19156 95
spec 19146 1 689
spec 410 0 689
mp 410 689 19159
* 185 1
+ 19161 1
= 19162 1
spec 19152 1 689
* 9 1
+ 19165 1
= 19166 0
mul0 185
law 19168
add0 19161
law 19170
subst 19167 19161 1 19169 19171
mp 19163 19164 19172
intro 19173
mp 19154 19160 19174
intro 19175
mp 19157 19158 19176
intro 19177
mp 19148 19149 19178
+ 246 8
= 19180 258
imp 19181 95
all 19182
imp 19183 95
imp 19184 95
imp 19042 19185
imp 19186 95
imp 19187 95
all 19188
imp 19189 95
mp 421 689 689
intro 19191
intro 19192
mp 423 689 19193
intro 19194
dne 19195
* 238 0
+ 19197 8
= 19198 235
imp 19199 95
all 19200
imp 19201 95
imp 19202 95
imp 19058 19203
imp 19204 95
imp 19205 95
all 19206
imp 19207 95
= 9 258
imp 19209 95
s 160
+ 19211 0
= 19212 235
imp 19213 95
all 19214
imp 19215 95
+ 246 160
= 19217 258
imp 19218 95
all 19219
imp 19220 95
imp 19221 95
imp 19216 19222
imp 19223 95
spec 19206 9 689
= 161 235
imp 19226 95
all 19227
imp 19228 95
imp 1192 95
s 258
+ 19231 0
= 19232 8
imp 19233 95
all 19234
imp 19235 95
imp 19230 19236
imp 2125 19237
spec 202 9 689
spec 19238 258 19239
mp 19229 19240 689
mp 19210 19241 689
mp 19216 689 19242
+ 416 9
= 19244 160
spec 19219 0 689
+ 243 160
= 19247 0
s 417
+ 243 20
s 19250
= 19251 185
refl 19249
law 19253
subst 19252 417 20 689 19254
addS 416 8
law 19256
subst 19248 19249 160 19255 19257
mp 19245 19246 19258
intro 19259
mp 19221 19243 19260
intro 19261
mp 19224 19225 19262
intro 19263
mp 19208 689 19264
intro 19265
= 221 235
imp 19267 95
all 19268
imp 19269 95
+ 246 1
= 19271 258
imp 19272 95
all 19273
imp 19274 95
imp 19275 95
imp 19270 19276
imp 19277 95
spec 19206 1 689
spec 410 113 689
mp 19270 689 19280
* 258 185
+ 19282 1
= 19283 160
spec 19273 185 689
* 235 9
+ 19286 1
= 19287 0
+ 416 258
+ 243 235
= 19290 0
+ 70 0
+ 70 160
= 19292 19293
= 0 235
= 0 160
refl 9
law 19297
subst 19296 9 258 689 19298
refl 258
law 19300
subst 19295 258 9 19299 19301
+ 64 9
refl 19303
law 19304
subst 19294 9 258 19302 19305
subst 19291 19244 160 19258 19306
mulS 258 0
law 19308
add0 19282
law 19310
subst 19288 19282 19289 19309 19311
subst 19288 19289 160 19307 19312
mp 19284 19285 19313
intro 19314
mp 19275 19281 19315
intro 19316
mp 19278 19279 19317
intro 19318
mp 19208 689 19319
intro 19320
mp 19210 19266 19321
intro 19322
dne 19323
mp 19208 689 19324
intro 19325
gen 19326
mp 420 19196 19327
intro 19328
dne 19329
intro 19330
mp 415 689 689
intro 19332
intro 19333
mp 423 689 19334
intro 19335
dne 19336
mp 415 19331 19337
mp 19190 689 19338
intro 19339
gen 19340
mp 426 689 19341
intro 19342
dne 19343
intro 19344
gen 19345
mp 19138 19179 19346
gen 19347
mp 429 19126 19348
intro 19349
gen 18980
mp 411 19350 19351
intro 19352
+ 18685 128
* 362 19354
= 19355 0
* 391 0
+ 19357 393
* 18699 8
* 362 128
+ 19359 19360
= 19361 0
+ 76 393
+ 149 19360
= 19364 18376
refl 19363
law 19366
subst 19365 393 8 689 19367
+ 70 19360
= 19361 19369
refl 19358
law 19371
subst 19370 391 20 689 19372
subst 19362 19363 372 19368 19373
* 128 237
* 0 19375
* 113 237
+ 19376 19377
= 0 19361
+ 19376 393
* 237 362
* 8 19381
+ 19382 19360
+ 19382 0
= 19383 19384
* 0 362
= 367 19386
spec 72 237 689
spec 19387 113 19388
refl 19380
law 19390
subst 19385 393 19377 19389 19391
+ 0 19360
= 19361 19393
= 19359 0
* 19375 0
* 19381 8
= 19397 0
* 0 237
* 128 19399
* 8 362
* 237 19401
= 19402 0
* 0 128
* 19404 237
* 8 237
* 19406 0
* 8 369
= 19407 19408
spec 92 0 689
spec 91 128 19410
spec 19409 237 19411
* 395 237
* 18685 362
= 19414 19386
= 369 19399
spec 72 128 689
spec 19416 0 19417
refl 19413
law 19419
subst 19415 395 19404 19418 19420
= 0 19414
* 18685 0
* 237 65
= 19423 19424
* 18709 0
* 362 65
= 19426 19427
all 19428
spec 92 128 689
spec 19429 0 19430
spec 19425 237 19431
subst 19422 19413 19400 19432 19420
subst 19403 19413 19405 19421 19433
subst 19403 19405 19376 19412 19434
* 128 369
* 237 18709
= 19437 369
spec 19387 0 19388
refl 19436
law 19440
subst 19438 369 19399 19439 19441
* 19381 0
* 237 367
= 19443 19444
spec 19429 237 19430
spec 19445 0 19446
subst 19398 19436 19400 19442 19447
subst 19398 19400 19376 19435 19448
= 19359 70
spec 19387 128 19388
refl 19357
law 19452
subst 19450 391 19375 19451 19453
subst 19395 19396 19376 19449 19454
subst 19394 19357 19376 19455 19372
subst 19362 19380 19378 19392 19456
subst 19379 19358 19378 19457 19372
+ 19404 113
* 237 19459
+ 19406 128
* 362 19461
= 19462 0
* 237 19404
+ 19464 393
* 362 19406
+ 19466 19360
= 19467 0
= 19467 19393
= 19466 0
* 0 391
* 8 18699
= 19472 65
refl 19471
law 19474
subst 19473 391 19375 19451 19475
* 19399 128
* 19401 0
* 8 367
= 19478 19479
spec 91 237 19410
spec 19480 128 19481
* 369 128
* 18709 237
= 19484 19399
refl 19483
law 19486
subst 19485 369 19399 19439 19487
= 0 19484
* 18735 0
* 539 65
= 19490 19491
all 19492
spec 92 237 689
spec 19493 0 19494
spec 19428 128 19495
subst 19489 19483 19464 19496 19487
subst 19470 19483 19477 19488 19497
subst 19470 19477 19471 19482 19498
subst 19470 19471 19376 19476 19499
refl 19465
law 19501
subst 19469 19464 19376 19500 19502
subst 19468 19380 19378 19392 19503
+ 19406 0
* 362 19505
+ 19466 367
= 19506 19507
* 539 11
* 539 0
+ 18735 19510
= 19509 19511
all 19512
spec 80 237 689
spec 19513 19404 19514
spec 19508 113 19515
subst 19463 19465 19378 19504 19516
= 19355 367
+ 0 128
= 19354 19519
refl 396
law 19521
subst 19520 395 19404 19418 19522
refl 397
law 19524
subst 19518 396 19459 19523 19525
subst 19356 19460 19378 19517 19526
subst 19356 19378 19358 19458 19527
subst 19356 19358 372 19374 19528
intro 19529
intro 19530
gen 19531
gen 19532
gen 19533
gen 19534
gen 19535
gen 19536
mp 406 19353 19537
intro 19538
= 264 0
* 8 20
* 20 113
= 19542 76
refl 19541
law 19544
subst 19543 20 0 689 19545
= 264 18515
refl 383
law 19548
subst 19547 113 8 689 19549
subst 19540 19541 65 19546 19550
intro 19551
intro 19552
gen 19553
gen 19554
gen 19555
gen 19556
mp 390 19539 19557
intro 19558
+ 18735 237
+ 18709 128
+ 19560 19561
= 19562 0
* 363 0
+ 19564 365
* 2168 8
+ 19566 2309
= 19567 0
+ 76 365
+ 149 2309
= 19570 18376
refl 19569
law 19572
subst 19571 365 8 689 19573
+ 70 2309
= 19567 19575
refl 19565
law 19577
subst 19576 363 20 689 19578
subst 19568 19569 372 19574 19579
+ 19386 6693
+ 19399 19581
= 0 19567
+ 19399 19386
+ 19584 6693
* 8 539
+ 19401 19586
+ 19587 0
+ 19586 0
+ 19401 19589
= 19588 19590
* 20 539
+ 19592 8
+ 19593 0
+ 19592 11
= 19594 19595
all 19596
spec 26 19399 689
spec 19597 19386 19598
spec 19591 6693 19599
+ 19584 365
+ 19587 2309
= 19602 19588
+ 0 237
= 644 19604
spec 18 128 689
spec 19605 113 19606
refl 19601
law 19608
subst 19603 365 6693 19607 19609
+ 0 2309
= 19567 19611
= 19566 0
* 16172 0
+ 362 539
* 19615 8
= 19616 0
+ 369 367
+ 18709 18735
= 19619 0
+ 19399 367
+ 19401 18735
+ 19401 0
= 19622 19623
* 0 539
= 19510 19625
spec 72 362 689
spec 19626 0 19627
refl 19621
law 19629
subst 19624 367 19386 19628 19630
+ 0 18735
= 19619 19632
refl 19618
law 19634
subst 19633 369 19399 19439 19635
subst 19620 19621 19584 19631 19636
* 19615 0
+ 367 19510
= 19638 19639
+ 539 8
* 19641 0
+ 19510 65
= 19642 19643
all 19644
spec 86 237 689
spec 19645 362 19646
spec 19640 0 19647
subst 19617 19618 19584 19637 19648
= 19566 70
+ 0 539
= 558 19651
spec 18 362 689
spec 19652 237 19653
refl 19564
law 19655
subst 19650 363 16172 19654 19656
subst 19613 19614 19584 19649 19657
subst 19612 19564 19584 19658 19578
subst 19568 19601 19585 19610 19659
subst 19568 19585 19582 19600 19660
subst 19583 19565 19582 19661 19578
+ 19386 128
+ 19399 113
+ 19663 19664
+ 19586 237
+ 19401 128
+ 19666 19667
= 19668 0
+ 19399 6693
+ 19386 19670
+ 19586 19623
= 19672 19590
* 20 563
+ 19674 11
+ 19674 0
+ 8 19676
= 19675 19677
all 19678
spec 37 19386 689
spec 19679 19399 19680
spec 19673 6693 19681
+ 128 19664
+ 19386 19683
+ 237 19667
+ 19586 19685
= 19686 19589
= 19685 0
+ 19399 365
+ 19401 2309
= 19690 19623
refl 19689
law 19692
subst 19691 365 6693 19607 19693
+ 237 19623
+ 19401 644
= 19695 19696
+ 362 11
+ 8 639
= 19698 19699
all 19700
spec 37 128 689
spec 19701 19399 19702
spec 19697 113 19703
subst 19688 19689 19670 19694 19704
refl 19684
law 19706
subst 19687 19683 19670 19705 19707
+ 19666 0
+ 19586 644
= 19709 19710
+ 19674 8
+ 19712 0
= 19713 19675
all 19714
spec 26 19386 689
spec 19715 128 19716
spec 19711 19664 19717
subst 19669 19684 19671 19708 19718
subst 19669 19671 19582 19682 19719
+ 19663 370
+ 19666 19561
= 19722 19709
= 19561 19519
refl 370
law 19725
subst 19724 369 19399 19439 19726
refl 19721
law 19728
subst 19723 370 19664 19727 19729
+ 0 19561
= 19562 19731
= 19560 19604
refl 368
law 19734
subst 19733 367 19386 19628 19735
refl 371
law 19737
subst 19732 368 19663 19736 19738
subst 19563 19721 19665 19730 19739
subst 19563 19665 19582 19720 19740
subst 19563 19582 19565 19662 19741
subst 19563 19565 372 19580 19742
intro 19743
intro 19744
gen 19745
gen 19746
gen 19747
gen 19748
gen 19749
gen 19750
gen 19751
mp 382 19559 19752
intro 19753
+ 815 8
= 0 19755
= 19755 0
= 19755 16
refl 356
law 19759
subst 19758 355 1 1221 19760
subst 19757 5 0 18617 19761
subst 19756 356 0 19762 19760
subst 281 0 356 19763 689
intro 19764
gen 19765
gen 19766
gen 19767
mp 361 19754 19768
intro 19769
spec 17 57 18345
= 0 10253
= 10253 0
s 2
s 1447
= 19775 185
refl 19774
law 19777
subst 19776 2 0 1209 19778
addS 0 1
law 19780
subst 19773 19774 185 19779 19781
refl 6862
law 19783
subst 19772 6862 185 19782 19784
subst 8161 6862 221 19771 19785
gen 19786
mp 354 19770 19787
intro 19788
= 6671 28
refl 6599
law 19791
subst 19790 20 0 689 19792
+ 0 113
= 365 19794
refl 345
law 19796
subst 19795 113 8 689 19797
subst 3574 6599 11 19793 19798
intro 19799
intro 19800
gen 19801
gen 19802
gen 19803
gen 19804
mp 352 19789 19805
intro 19806
imp 196 95
spec 233 0 689
spec 232 8 19809
mp 19808 19810 689
mp 178 689 19811
intro 19812
dne 19813
intro 19814
gen 19815
gen 19816
mp 344 19807 19817
intro 19818
= 259 128
imp 19820 95
all 19821
imp 19822 95
imp 19823 307
imp 19824 95
= 113 20
imp 19826 95
imp 105 19827
= 236 237
imp 19829 95
all 19830
imp 19831 95
+ 274 113
= 19833 237
imp 19834 95
imp 19832 19835
imp 19836 95
= 547 362
imp 19838 95
all 19839
imp 19840 95
+ 18445 128
= 19842 362
imp 19843 95
imp 19841 19844
imp 19845 95
imp 1024 95
imp 40 19847
imp 19848 95
imp 18690 19849
imp 19846 19850
= 691 539
imp 19852 95
all 19853
imp 19854 95
* 362 113
+ 19856 237
= 19857 539
imp 19858 95
imp 19855 19859
imp 19860 95
imp 2171 95
imp 280 19862
imp 19863 95
imp 18714 19864
imp 19861 19865
all 19866
* 539 128
+ 19868 20
= 19869 563
imp 19870 95
imp 18724 19871
imp 19872 95
imp 18740 18692
imp 19873 19874
all 19875
all 19876
spec 18767 8 18783
spec 19877 113 19878
spec 19867 0 19879
spec 19851 20 19880
mp 19837 19881 689
mp 18662 19882 689
mp 19826 689 689
intro 19884
intro 19885
mp 19828 19883 19886
intro 19887
dne 19888
intro 19889
mp 18662 19890 18800
mp 19826 689 19891
intro 19892
gen 19893
mp 18656 689 19894
intro 19895
dne 19896
intro 19897
mp 18657 19898 18814
intro 19899
mp 18265 19900 18822
intro 19901
= 1 113
imp 19903 95
= 5 128
imp 19905 95
all 19906
imp 19907 95
spec 18589 113 18590
spec 103 113 689
mp 19908 19909 19910
subst 183 1 113 689 2046
mp 677 689 19912
intro 19913
mp 19904 19911 19914
mp 6397 18835 19915
mp 18660 19902 19916
intro 19917
mp 19823 689 689
mp 306 19919 689
intro 19920
mp 19825 19918 19921
mp 40 689 19922
intro 19923
gen 19924
mp 308 689 19925
intro 19926
dne 19927
intro 19928
mp 309 689 689
intro 19930
intro 19931
mp 311 689 19932
intro 19933
dne 19934
mp 309 19929 19935
intro 19936
mp 303 689 689
intro 19938
intro 19939
mp 311 689 19940
intro 19941
dne 19942
mp 303 19937 19943
intro 19944
mp 313 689 689
intro 19946
intro 19947
mp 315 689 19948
intro 19949
dne 19950
mp 299 19951 18596
mp 312 19945 19952
mp 105 689 19953
intro 19954
subst 18352 0 113 18616 18361
mp 295 689 689
intro 19957
intro 19958
mp 315 689 19959
intro 19960
dne 19961
mp 293 19962 689
subst 281 113 0 19956 19963
mp 105 689 19964
intro 19965
mp 18548 19955 19966
intro 19967
dne 19968
intro 19969
intro 19970
gen 19971
gen 19972
gen 19973
gen 19974
mp 340 19819 19975
intro 19976
= 237 185
imp 19978 95
all 19979
spec 226 128 689
= 221 258
imp 19982 95
all 19983
imp 19984 95
= 236 8
imp 19986 95
all 19987
imp 19988 95
imp 19989 225
imp 19270 19990
spec 10273 160 10275
spec 19991 128 19992
spec 18977 20 18978
mp 18586 19994 18363
mp 19985 19993 19995
intro 18798
intro 19997
mp 268 689 19998
intro 19999
dne 20000
mp 263 19996 20001
mp 18444 19981 20002
= 128 20
imp 280 95
imp 20004 20005
imp 20006 95
= 236 9
imp 20008 95
all 20009
imp 20010 95
* 185 128
+ 20012 113
= 20013 362
imp 20014 95
imp 20011 20015
imp 20016 95
* 185 20
+ 20018 8
= 20019 362
imp 20020 95
imp 165 20021
imp 20022 95
= 114 237
imp 20024 95
all 20025
imp 20026 95
= 644 113
imp 20028 95
all 20029
imp 20030 95
= 11 362
imp 20032 95
all 20033
imp 20034 95
imp 20035 2171
imp 2261 20036
spec 206 128 689
spec 20037 20 20038
= 259 160
imp 20040 95
all 20041
imp 20042 95
* 9 113
+ 20044 20
= 20045 539
+ 64 128
= 20047 539
imp 20048 18339
imp 20046 20049
imp 20043 20050
= 236 258
imp 20052 95
all 20053
imp 20054 95
* 160 8
+ 20056 113
= 20057 563
+ 19026 237
= 20059 563
imp 20060 196
imp 20058 20061
imp 20055 20062
all 20063
= 547 235
imp 20065 95
all 20066
imp 20067 95
+ 19043 128
= 20069 533
+ 416 20
= 20071 533
imp 20072 196
imp 20070 20073
imp 20068 20074
all 20075
all 20076
= 244 702
= 247 702
imp 20079 196
imp 20078 20080
imp 242 20081
all 20082
all 20083
all 20084
= 244 2189
= 247 2189
imp 20087 196
imp 20086 20088
imp 242 20089
all 20090
all 20091
all 20092
all 20093
spec 256 362 689
spec 20094 0 20095
spec 20085 8 20096
spec 20077 113 20097
spec 20064 20 20098
spec 20051 128 20099
mp 165 20100 689
mp 20020 20101 689
mp 20014 20102 689
mp 20031 20039 20103
= 547 160
imp 20105 95
all 20106
imp 20107 95
* 9 237
+ 20109 128
= 20110 539
+ 64 20
= 20112 539
imp 20113 20035
imp 20111 20114
imp 20108 20115
= 691 258
imp 20117 95
all 20118
imp 20119 95
+ 20056 237
= 20121 563
+ 19026 113
= 20123 563
imp 20124 196
imp 20122 20125
imp 20120 20126
all 20127
= 541 235
imp 20129 95
all 20130
imp 20131 95
+ 19043 362
= 20133 533
imp 20134 20073
imp 20132 20135
all 20136
all 20137
spec 20085 113 20096
spec 20138 8 20139
spec 20128 128 20140
spec 20116 20 20141
mp 20011 20142 689
mp 20014 20143 689
mp 20020 20144 689
mp 20027 20104 20145
mp 20004 689 20146
+ 20012 8
= 20013 20148
= 19519 45
imp 20150 20004
= 19604 16
imp 20152 3817
all 20153
spec 49 113 689
spec 20154 8 20155
spec 20151 20012 20156
= 20110 0
= 20045 20112
refl 128
law 20160
subst 18458 128 20 20146 20161
refl 20019
law 20163
subst 20159 20 128 20162 20164
= 0 20045
subst 20166 20019 362 689 20164
subst 14305 20019 20148 20165 20167
subst 20158 362 20148 20168 689
mp 20149 20157 20169
mp 280 20147 20170
intro 20171
intro 20172
mp 20020 689 689
intro 20174
intro 20175
mp 20022 689 20176
intro 20177
dne 20178
mp 20020 20173 20179
intro 20180
mp 165 689 689
intro 20182
intro 20183
mp 20022 689 20184
intro 20185
dne 20186
mp 165 20181 20187
intro 20188
+ 18515 20
= 20190 539
imp 20191 95
imp 2125 20192
imp 20193 95
subst 20194 237 185 689 689
mp 20023 20189 20195
intro 20196
mp 20014 689 689
intro 20198
intro 20199
mp 20016 689 20200
intro 20201
dne 20202
mp 20014 20197 20203
intro 20204
mp 20011 689 689
intro 20206
intro 20207
mp 20016 689 20208
intro 20209
dne 20210
mp 20011 20205 20211
intro 20212
= 547 8
imp 20214 95
all 20215
imp 20216 95
+ 19399 128
= 20218 539
imp 20219 95
imp 20217 20220
imp 20221 95
subst 20222 237 185 689 689
mp 20017 20213 20223
mp 20007 689 20224
intro 20225
gen 20226
mp 19980 20003 20227
intro 20228
dne 20229
intro 20230
intro 20231
gen 20232
gen 20233
gen 20234
gen 20235
gen 20236
gen 20237
mp 292 19977 20238
intro 20239
* 238 20
+ 20241 128
s 20242
+ 20243 0
= 20244 20242
imp 20245 95
all 20246
imp 20247 95
spec 173 244 689
* 238 8
+ 20250 113
+ 20251 0
= 20252 20242
imp 20253 95
all 20254
imp 20255 95
= 20244 20251
imp 20257 95
all 20258
imp 20259 95
* 690 113
+ 20261 237
s 20262
+ 20263 0
* 690 20
+ 20265 128
= 20264 20266
imp 20267 95
all 20268
imp 20269 95
+ 20266 0
= 20271 8
imp 20272 95
all 20273
imp 20274 95
= 20264 8
imp 20276 95
all 20277
imp 20278 95
imp 20275 20279
imp 20270 20280
* 540 128
+ 20282 362
s 20283
+ 20284 0
= 20285 20
imp 20286 95
all 20287
imp 20288 95
= 20285 8
imp 20290 95
all 20291
imp 20292 95
imp 109 20293
imp 20289 20294
all 20295
s 244
spec 126 20297 689
spec 20296 247 20298
spec 20281 244 20299
+ 20241 238
+ 20301 0
= 20302 20251
imp 20303 95
all 20304
imp 20305 95
= 20244 20301
imp 20307 95
all 20308
imp 20309 95
+ 20261 690
= 20264 20311
imp 20312 95
all 20313
imp 20314 95
+ 20311 0
= 20316 8
imp 20317 95
all 20318
imp 20319 95
imp 20320 20279
imp 20315 20321
spec 20296 19290 20298
spec 20322 247 20323
+ 20241 235
+ 20325 0
= 20326 20301
imp 20327 95
all 20328
imp 20329 95
= 20244 20325
imp 20331 95
all 20332
imp 20333 95
+ 20261 238
= 20264 20335
imp 20336 95
all 20337
imp 20338 95
+ 20335 0
= 20340 8
imp 20341 95
all 20342
imp 20343 95
imp 20344 20279
imp 20339 20345
+ 243 258
spec 20296 20347 20298
spec 20346 19290 20348
= 20297 20347
= 20243 0
imp 20351 20279
spec 111 20297 689
spec 20352 20347 20353
= 0 20325
addS 243 113
law 20356
refl 20347
law 20358
subst 20355 20347 20297 20357 20359
mp 20350 20354 20360
mp 20334 20349 20361
+ 20241 0
= 20363 20241
imp 20364 95
all 20365
imp 20366 95
+ 20261 0
= 20368 20261
imp 20369 95
all 20370
imp 20371 95
+ 20261 8
= 20340 20373
imp 20374 95
all 20375
imp 20376 95
imp 20217 20377
imp 20372 20378
+ 20282 0
= 20380 20282
imp 20381 95
all 20382
imp 20383 95
+ 20282 20
+ 20385 0
+ 20282 8
= 20386 20387
imp 20388 95
all 20389
imp 20390 95
imp 109 20391
imp 20384 20392
all 20393
* 6565 237
+ 20395 0
= 20396 113
imp 20397 95
all 20398
imp 20399 95
+ 20395 20
+ 20401 0
= 20402 136
imp 20403 95
all 20404
imp 20405 95
imp 109 20406
imp 20400 20407
all 20408
all 20409
spec 145 243 689
spec 20410 243 20411
spec 20394 258 20412
spec 20379 235 20413
spec 98 243 689
mp 20367 20414 20415
mp 242 20416 689
mp 20330 20362 20417
mp 20310 20324 20418
+ 20250 0
= 20420 20251
imp 20421 95
all 20422
imp 20423 95
= 20302 20250
imp 20425 95
all 20426
imp 20427 95
= 20316 20265
imp 20429 95
all 20430
imp 20431 95
+ 20265 0
= 20433 8
imp 20434 95
all 20435
imp 20436 95
imp 20437 20320
imp 20432 20438
+ 20282 540
+ 20440 0
= 20441 20
imp 20442 95
all 20443
imp 20444 95
= 20441 8
imp 20446 95
all 20447
imp 20448 95
imp 109 20449
imp 20445 20450
all 20451
spec 126 19290 689
spec 20452 246 20453
spec 20439 247 20454
* 238 160
+ 20456 0
= 20457 20250
imp 20458 95
all 20459
imp 20460 95
= 20302 20456
imp 20462 95
all 20463
imp 20464 95
* 690 258
= 20316 20466
imp 20467 95
all 20468
imp 20469 95
+ 20466 0
= 20471 8
imp 20472 95
all 20473
imp 20474 95
imp 20475 20320
imp 20470 20476
spec 20452 19286 20453
spec 20477 246 20478
= 19290 19286
= 20301 0
imp 20481 20320
spec 111 19290 689
spec 20482 19286 20483
= 0 20456
mulS 235 8
law 20486
refl 19286
law 20488
subst 20485 19286 19290 20487 20489
mp 20480 20484 20490
mp 20465 20479 20491
= 547 238
imp 20493 95
all 20494
imp 20495 95
= 691 690
imp 20497 95
all 20498
imp 20499 95
* 690 8
= 20471 20501
imp 20502 95
all 20503
imp 20504 95
imp 2125 20505
imp 20500 20506
= 541 540
imp 20508 95
all 20509
imp 20510 95
* 540 20
+ 20512 0
* 540 8
= 20513 20514
imp 20515 95
all 20516
imp 20517 95
imp 109 20518
imp 20511 20519
all 20520
= 6566 113
imp 20522 95
all 20523
imp 20524 95
* 6565 20
+ 20526 0
= 20527 149
imp 20528 95
all 20529
imp 20530 95
imp 109 20531
imp 20525 20532
all 20533
all 20534
spec 158 235 689
spec 20535 235 20536
spec 20521 9 20537
spec 20507 0 20538
spec 98 235 689
mp 20496 20539 20540
mp 178 20541 689
mp 20461 20492 20542
mp 20428 20455 20543
= 247 247
spec 20422 20 689
refl 247
law 20547
mp 20545 20546 20548
intro 20549
mp 20424 20544 20550
mp 20306 20419 20551
mp 20260 20300 20552
= 247 244
= 20251 0
imp 20555 20275
spec 111 247 689
spec 20556 244 20557
= 0 20242
refl 244
law 20560
subst 20559 244 237 689 20561
subst 20555 237 244 20562 689
mp 20554 20558 20563
mp 20256 20553 20564
mp 20248 20249 20565
intro 20566
mp 178 20567 19811
intro 20568
dne 20569
intro 20570
intro 20571
intro 20572
gen 20573
gen 20574
gen 20575
gen 20576
gen 20577
gen 20578
mp 257 20240 20579
intro 20580
imp 18352 95
spec 202 0 689
spec 201 8 20583
imp 718 510
spec 198 8 689
spec 20585 0 20586
mp 192 20587 689
mp 196 20584 20588
subst 18352 0 8 689 18361
mp 105 6535 20590
mp 109 689 20591
intro 20592
mp 20582 20589 20593
intro 20594
gen 20595
gen 20596
mp 234 20581 20597
intro 20598
spec 190 0 689
mp 184 20600 18952
intro 20601
gen 20602
mp 227 20599 20603
intro 20604
mp 211 18335 689
intro 20606
intro 20607
gen 20608
gen 20609
gen 20610
mp 220 20605 20611
intro 20612
= 161 20
imp 20614 95
all 20615
imp 20616 95
spec 173 8 689
= 259 20
imp 20619 95
all 20620
imp 20621 95
imp 109 2125
imp 20622 20623
= 236 20
imp 20625 95
all 20626
imp 20627 95
imp 109 19989
imp 20628 20629
all 20630
spec 126 9 689
spec 20631 0 20632
spec 20624 8 20633
imp 282 2125
imp 122 20635
spec 202 8 689
spec 20636 0 20637
mp 109 20638 689
mp 179 20639 689
mp 178 20634 20640
mp 196 20641 689
mp 20617 20618 20642
intro 20643
dne 20644
intro 20645
intro 20646
gen 20647
gen 20648
mp 207 20613 20649
intro 20650
mp 184 20600 689
= 236 113
imp 20653 95
all 20654
imp 20655 95
spec 20654 0 689
+ 235 8
= 20658 0
= 0 134
refl 136
law 20661
subst 20660 136 20 689 20662
subst 317 20 136 20663 18991
= 20658 129
+ 57 19794
+ 113 185
+ 128 9
= 0 20668
= 20668 0
+ 113 221
+ 128 1250
= 20672 0
+ 57 114
+ 128 8
+ 57 20675
= 20676 221
= 129 19519
spec 18 113 689
spec 20678 0 20679
refl 20674
law 20681
subst 20677 114 19794 20680 20682
+ 128 221
+ 57 129
= 20684 20685
+ 237 11
+ 8 644
= 20687 20688
all 20689
spec 37 113 689
spec 20690 57 20691
spec 20686 0 20692
subst 20673 20674 20666 20683 20693
= 20668 129
refl 20667
law 20696
subst 20695 185 221 19786 20697
subst 20670 20671 20666 20694 20698
subst 20669 20667 20666 20699 20697
+ 974 0
+ 10635 8
= 20702 0
+ 10635 0
= 20704 20685
+ 1250 0
+ 57 11
= 20706 20707
all 20708
spec 26 57 689
spec 20709 113 20710
spec 20705 0 20711
subst 20703 20674 20666 20683 20712
= 20658 16
= 235 0
spec 20678 57 20679
s 3848
s 4724
= 20718 185
refl 20717
law 20720
subst 20719 3848 113 3850 20721
addS 113 1
law 20723
subst 7107 20717 258 20722 20724
subst 14993 6610 258 20725 14995
subst 20715 6610 974 20716 20726
refl 259
law 20728
subst 20714 258 974 20727 20729
subst 20659 20701 20666 20713 20730
subst 20659 20666 20667 20700 20731
subst 20665 185 8 19021 20732
subst 20659 136 20 20664 20733
mp 20619 20657 20734
intro 20735
mp 20656 689 20736
intro 20737
gen 20738
mp 188 20652 20739
intro 20740
dne 20741
mp 20622 689 20742
intro 20743
= 113 114
= 0 3848
refl 1494
law 20747
subst 20746 1494 20 1496 20748
subst 20745 1 0 18950 20749
subst 632 28 8 689 20750
mp 40 689 20751
intro 20752
dne 20753
mp 20622 689 20754
intro 20755
mp 184 20744 20756
intro 20757
dne 20758
mp 20622 689 20759
intro 20760
gen 20761
mp 108 689 20762
intro 20763
dne 20764
intro 20765
intro 20766
gen 20767
gen 20768
mp 203 20651 20769
intro 20770
= 11 160
imp 20772 95
all 20773
imp 20774 95
imp 341 20775
all 20776
imp 198 20777
all 20778
imp 103 95
imp 20780 664
all 20781
ind 198
mp 103 689 18885
intro 20784
dne 20785
intro 20786
gen 20787
mp 20782 20783 20788
= 28 258
imp 20790 95
all 20791
imp 20792 95
= 11 235
imp 20794 95
all 20795
imp 20796 95
spec 167 0 689
spec 166 20 20798
spec 18340 0 689
imp 722 20011
spec 167 20 689
spec 20801 0 20802
mp 122 20803 689
subst 19989 185 8 19021 20804
mp 20622 689 20805
intro 20806
mp 718 20800 20807
mp 510 20799 20808
subst 20797 185 8 19021 20809
mp 20793 689 20810
intro 20811
gen 20812
mp 188 20652 20813
intro 20814
dne 20815
mp 20775 689 20816
intro 20817
= 11 258
imp 20819 95
all 20820
imp 20821 95
spec 103 9 689
subst 20822 1 0 18950 20823
mp 20775 689 20824
intro 20825
mp 184 20818 20826
intro 20827
dne 20828
intro 20829
gen 20830
intro 20831
gen 20832
mp 20779 20789 20833
mp 199 20771 20834
intro 20835
= 185 1
imp 20837 95
= 9 185
imp 20839 95
all 20840
imp 20841 95
imp 20838 20842
imp 190 20843
all 20844
imp 2040 95
= 1 185
imp 20847 95
all 20848
imp 20849 95
imp 20846 20850
ind 190
mp 2040 689 2046
intro 20853
dne 20854
intro 20855
mp 20851 20852 20856
= 185 185
spec 20840 0 689
refl 185
law 20860
mp 20858 20859 20861
intro 20862
intro 20863
intro 20864
gen 20865
mp 20845 20857 20866
mp 191 20836 20867
intro 20868
mp 178 20634 689
spec 111 0 689
spec 110 8 20871
subst 494 8 0 689 19020
mp 18352 20872 20873
mp 196 20870 20874
mp 20617 20618 20875
intro 20876
intro 20877
gen 20878
gen 20879
mp 182 20869 20880
intro 20881
nz 0
law 20883
+ 8 185
= 20885 1447
= 785 2
= 9 1
imp 20887 20888
+ 0 160
= 20890 16
= 160 8
imp 20891 20892
all 20893
spec 49 185 689
spec 20894 1 20895
spec 20889 8 20896
+ 20 9
= 20898 0
= 0 1494
refl 1447
law 20901
subst 20900 1447 8 1449 20902
subst 6895 8 1447 20903 689
= 0 6660
+ 1251 8
= 20906 0
+ 57 21
= 20908 221
spec 18524 0 18525
refl 20707
law 20911
subst 20909 11 16 20910 20912
+ 1251 0
+ 57 28
= 20914 20915
spec 20709 8 20710
spec 20916 0 20917
subst 20907 20707 14634 20913 20918
= 6660 16
spec 18524 57 18525
s 1494
= 20922 185
refl 19775
law 20924
subst 20923 1447 8 1449 20925
addS 8 1
law 20927
subst 10340 19775 9 20926 20928
subst 13883 10253 9 20929 13885
subst 1192 10253 1250 20921 20930
refl 10
law 20932
subst 20920 9 1250 20931 20933
subst 6895 20706 14634 20919 20934
subst 20905 10 14634 20935 20933
+ 8 221
+ 20 1250
= 20938 0
+ 20 221
= 20940 20915
+ 113 11
+ 8 114
= 20942 20943
all 20944
spec 37 8 689
spec 20945 57 20946
spec 20941 0 20947
subst 20939 20707 14634 20913 20948
= 20898 28
refl 20885
law 20951
subst 20950 185 221 19786 20952
subst 20899 20937 14634 20949 20953
subst 20899 14634 10 20936 20954
subst 20899 10 1447 20904 20955
mp 20886 20897 20956
mp 20837 20884 20957
mp 95 689 20958
intro 20959
gen 20960
mp 171 689 20961
intro 20962
dne 20963
intro 20964
gen 20965
mp 174 20882 20966
intro 20967
spec 20041 0 689
+ 258 8
= 20970 185
= 0 136
refl 28
law 20973
subst 20972 28 8 689 20974
subst 494 8 28 20975 19020
= 20970 0
+ 57 45
s 28
s 136
= 0 20980
= 20980 0
+ 45 57
+ 10632 57
= 20984 0
+ 0 1251
= 20937 20707
spec 37 0 689
spec 36 57 20988
spec 20987 20 20989
+ 0 6647
+ 8 6610
= 20992 11
= 114 19794
spec 18 20 689
spec 20994 57 20995
refl 20991
law 20997
subst 20993 6647 1251 20996 20998
+ 10632 0
= 21000 20943
spec 26 0 689
spec 25 20 21002
spec 21001 57 21003
subst 20985 20991 20986 20999 21004
subst 20985 20986 20978 20990 21005
s 45
= 0 20984
+ 45 1
s 21009
+ 10632 1
s 21011
= 21012 185
add0 45
law 21014
refl 21010
law 21016
subst 21013 21009 45 21015 21017
addS 45 1
law 21019
subst 20985 21010 21007 21018 21020
refl 20983
law 21022
subst 21008 20983 21007 21021 21023
= 20980 185
spec 20994 0 20995
refl 20979
law 21027
subst 21025 28 45 21026 21028
subst 20982 21007 20983 21024 21029
subst 20982 20983 20978 21006 21030
subst 20981 20979 20978 21031 21028
+ 974 8
= 21033 0
+ 57 136
= 21035 221
refl 20915
law 21037
subst 21036 28 45 21026 21038
= 20701 20674
spec 20709 20 20710
spec 21040 0 21041
subst 21034 20915 20978 21039 21042
= 20970 16
= 0 6610
= 20717 185
refl 20922
law 21047
subst 21046 1494 20 1496 21048
addS 20 1
law 21050
subst 7101 20922 160 21049 21051
refl 6647
law 21053
subst 21045 6647 160 21052 21054
subst 1197 6647 1251 20996 21055
refl 161
law 21057
subst 21044 160 1251 21056 21058
subst 20977 20914 20978 21043 21059
subst 20977 20978 20979 21032 21060
subst 20971 28 8 20976 21061
mp 162 20969 21062
intro 21063
mp 20043 689 21064
intro 21065
gen 21066
mp 108 689 21067
intro 21068
dne 21069
intro 21070
gen 21071
gen 21072
mp 168 20968 21073
intro 21074
+ 393 0
= 21076 147
imp 21077 95
all 21078
imp 21079 95
+ 19360 0
= 21081 393
imp 21082 95
all 21083
imp 21084 95
* 8 113
+ 21086 395
+ 393 21087
= 21088 147
spec 21083 21087 689
* 20 128
+ 21091 70
+ 19360 21092
= 21093 18515
+ 237 8
= 0 3823
refl 21095
law 21097
subst 21096 21095 128 689 21098
subst 18458 128 21095 21099 20161
* 3823 8
+ 21091 21101
+ 19360 21102
* 3823 0
= 21103 21104
= 0 20675
refl 114
law 21107
subst 21106 114 20 689 21108
subst 317 20 114 21109 18991
= 21103 0
+ 21086 19377
+ 19399 21112
+ 70 21113
* 21095 114
* 3823 20675
= 0 21116
= 21116 0
+ 8 237
* 21119 19794
+ 20 362
+ 8 128
* 21121 21122
= 21123 0
+ 70 21086
+ 19399 19377
+ 21125 21126
+ 19541 21091
* 128 362
+ 19401 21129
+ 21128 21130
= 21131 0
+ 21086 21126
+ 70 21133
+ 21091 21130
+ 19541 21135
+ 19541 0
= 21136 21137
+ 21091 19623
+ 21091 0
+ 19401 21140
= 21139 21141
+ 19377 11
+ 19377 0
+ 8 21144
= 21143 21145
all 21146
spec 37 21086 689
spec 21147 19399 21148
spec 21142 19377 21149
refl 21134
law 21151
subst 21138 21133 21113 21150 21152
+ 21128 0
+ 19541 21140
= 21154 21155
+ 19542 8
+ 21157 0
+ 19542 11
= 21158 21159
all 21160
spec 26 70 689
spec 21161 21086 21162
spec 21156 21126 21163
subst 21132 21134 21114 21153 21164
* 8 19794
* 237 19794
+ 21166 21167
* 20 21122
* 362 21122
+ 21169 21170
= 21171 0
+ 21125 21167
+ 21128 21170
= 21174 21154
= 21170 0
+ 369 393
+ 18709 19360
= 21178 0
+ 19399 393
+ 19401 19360
= 21181 19623
refl 21180
law 21183
subst 21182 393 19377 19389 21184
= 21178 19393
refl 21177
law 21187
subst 21186 369 19399 19439 21188
subst 21179 21180 21126 21185 21189
* 362 11
+ 18709 367
= 21191 21192
spec 19513 0 19514
spec 21193 113 21194
subst 21176 21177 21126 21190 21195
refl 21173
law 21197
subst 21175 21167 21126 21196 21198
+ 0 21170
= 21171 21200
= 21169 0
+ 65 21086
+ 75 21091
+ 0 21091
= 21204 21205
= 76 18510
spec 72 8 689
spec 21207 0 21208
refl 21203
law 21210
subst 21206 65 70 21209 21211
* 113 11
+ 149 304
= 21213 21214
all 21215
spec 80 8 689
spec 21216 0 21217
spec 78 113 21218
subst 21202 21203 21125 21212 21219
refl 21168
law 21221
subst 21201 21166 21125 21220 21222
subst 21172 21173 21127 21199 21223
* 21121 0
+ 76 367
= 21225 21226
* 136 0
+ 304 65
= 21228 21229
all 21230
spec 86 8 689
spec 21231 237 21232
spec 21227 19794 21233
subst 21124 21168 21127 21224 21234
subst 21124 21127 21114 21165 21235
* 21119 114
* 21121 20675
= 21238 21225
refl 21237
law 21240
subst 21239 114 19794 20680 21241
* 0 20675
= 21116 21243
+ 0 362
= 639 21245
spec 18 237 689
spec 21246 8 21247
refl 21115
law 21249
subst 21244 21095 21119 21248 21250
subst 21118 21237 21120 21242 21251
subst 21118 21120 21114 21236 21252
subst 21117 21115 21114 21253 21250
+ 19399 21086
+ 70 21255
+ 19377 21256
+ 19401 21091
+ 19541 21258
+ 21129 21259
= 21260 0
+ 19377 21255
+ 70 21262
+ 21129 21258
+ 19541 21264
= 21265 21137
= 21264 0
+ 19377 21086
+ 19399 21268
+ 21129 21091
+ 19401 21270
= 21271 19623
+ 21129 0
+ 0 21129
= 21273 21274
spec 18 19377 689
spec 21275 21086 21276
refl 21269
law 21278
subst 21272 21268 21112 21277 21279
+ 21129 19623
+ 19401 21273
= 21281 21282
* 237 539
+ 21284 11
+ 21284 0
+ 8 21286
= 21285 21287
all 21288
spec 37 19377 689
spec 21289 19399 21290
spec 21283 21086 21291
subst 21267 21269 21113 21280 21292
refl 21263
law 21294
subst 21266 21262 21113 21293 21295
+ 21129 21137
+ 19541 21273
= 21297 21298
spec 21289 70 21290
spec 21299 21255 21300
subst 21261 21263 21114 21296 21301
* 21095 0
+ 21086 21303
+ 19377 21304
+ 21129 21102
= 21306 21273
= 21102 0
+ 70 19399
+ 21086 21309
+ 19541 19401
+ 21091 21311
= 21312 0
+ 21086 19399
+ 70 21314
+ 21091 19401
+ 19541 21316
= 21317 21137
= 21140 21205
spec 18 21086 689
spec 21319 19399 21320
refl 21315
law 21322
subst 21318 21314 21255 21321 21323
+ 21091 21137
= 21325 21155
spec 21147 70 21148
spec 21326 19399 21327
subst 21313 21315 21256 21324 21328
= 21102 21140
= 21101 0
* 21119 0
* 21121 8
= 21333 0
+ 65 369
+ 75 18709
= 21336 0
+ 70 369
+ 19541 18709
= 21339 21137
refl 21338
law 21341
subst 21340 369 19399 19439 21342
+ 0 18709
= 21336 21344
refl 21335
law 21346
subst 21345 65 70 21209 21347
subst 21337 21338 21309 21343 21348
spec 21227 0 21233
subst 21334 21335 21309 21349 21350
= 21101 70
refl 21303
law 21353
subst 21352 21095 21119 21248 21354
subst 21331 21332 21309 21351 21355
refl 21304
law 21357
subst 21330 21303 21309 21356 21358
subst 21308 21310 21256 21329 21359
refl 21305
law 21361
subst 21307 21304 21256 21360 21362
+ 0 21102
= 21103 21364
+ 393 21304
refl 21366
law 21367
subst 21365 393 19377 19389 21368
subst 21111 21305 21257 21363 21369
subst 21111 21257 21114 21302 21370
subst 21111 21114 21115 21254 21371
subst 21105 114 20 21110 21372
subst 21094 21095 128 21100 21373
mp 21089 21090 21374
intro 21375
mp 21085 689 21376
intro 21377
gen 21378
mp 117 689 21379
intro 21380
dne 21381
mp 21080 689 21382
intro 21383
gen 21384
mp 132 689 21385
intro 21386
dne 21387
intro 21388
intro 21389
gen 21390
gen 21391
gen 21392
gen 21393
mp 159 21075 21394
intro 21395
+ 237 113
+ 21397 0
= 21398 134
imp 21399 95
all 21400
imp 21401 95
+ 362 128
+ 21403 0
= 21404 21397
imp 21405 95
all 21406
imp 21407 95
+ 21397 11
= 21409 134
spec 21406 11 689
+ 21403 21
= 21412 19794
= 21412 13242
= 21412 0
+ 8 2271
+ 0 21416
+ 21095 114
+ 3823 20675
= 0 21419
= 21419 0
+ 21119 19794
+ 21121 21122
= 21423 0
+ 0 2271
+ 8 21425
spec 20945 0 20946
spec 35 2271 21427
+ 237 19794
+ 8 21429
+ 362 21122
+ 20 21431
= 21432 28
= 21431 0
+ 0 21397
+ 8 21403
= 21436 11
spec 21246 113 21247
refl 21435
law 21439
subst 21437 21397 2271 21438 21440
+ 539 11
+ 8 558
= 21442 21443
all 21444
spec 37 237 689
spec 21445 0 21446
spec 19700 113 21447
subst 21434 21435 21425 21441 21448
refl 21430
law 21450
subst 21433 21429 21425 21449 21451
+ 21121 0
+ 20 639
= 21453 21454
+ 136 0
= 21456 20942
all 21457
spec 26 8 689
spec 21458 237 21459
spec 21455 19794 21460
subst 21424 21430 21426 21452 21461
subst 21424 21426 21417 21428 21462
+ 21119 114
+ 21121 20675
= 21465 21453
refl 21464
law 21467
subst 21466 114 19794 20680 21468
+ 0 20675
= 21419 21470
refl 21418
law 21472
subst 21471 21095 21119 21248 21473
subst 21421 21464 21422 21469 21474
subst 21421 21422 21417 21463 21475
subst 21420 21418 21417 21476 21473
+ 2271 16
+ 2302 6599
= 21479 0
+ 0 21119
+ 113 21481
+ 8 21121
+ 128 21483
= 21484 0
+ 113 21119
+ 0 21486
+ 128 21121
+ 8 21488
= 21489 11
+ 128 28
+ 20 129
= 21491 21492
spec 20690 8 20691
spec 21493 237 21494
refl 21487
law 21496
subst 21490 21486 21416 21495 21497
+ 128 11
+ 8 129
= 21499 21500
spec 20690 0 20691
spec 21501 21119 21502
subst 21485 21487 21417 21498 21503
+ 237 16
+ 113 21505
+ 362 6599
+ 128 21507
= 21508 129
= 21507 0
+ 0 21095
+ 8 3823
= 21512 11
refl 21511
law 21514
subst 21513 21095 21119 21248 21515
spec 19700 8 21447
subst 21510 21511 21481 21516 21517
refl 21506
law 21519
subst 21509 21505 21481 21518 21520
+ 2302 0
+ 128 639
= 21522 21523
+ 21095 0
= 21525 20687
all 21526
spec 26 113 689
spec 21527 237 21528
spec 21524 16 21529
subst 21480 21506 21482 21521 21530
subst 21480 21482 21417 21504 21531
+ 2271 11
+ 2302 21
= 21534 21522
refl 21533
law 21536
subst 21535 11 16 20910 21537
+ 0 21
= 21412 21539
refl 21409
law 21541
subst 21540 21397 2271 21438 21542
subst 21415 21533 21478 21538 21543
subst 21415 21478 21417 21532 21544
subst 21415 21417 21418 21477 21545
subst 21414 114 20 21110 21546
subst 21413 21095 128 21100 21547
mp 21410 21411 21548
intro 21549
mp 21408 689 21550
intro 21551
gen 21552
mp 117 689 21553
intro 21554
dne 21555
mp 21402 689 21556
intro 21557
gen 21558
mp 132 689 21559
intro 21560
dne 21561
intro 21562
intro 21563
gen 21564
gen 21565
gen 21566
gen 21567
mp 146 21396 21568
intro 21569
= 129 20
imp 21571 95
all 21572
imp 21573 95
= 21499 20
spec 20029 11 689
+ 237 21
= 21577 0
= 21577 16
= 0 6229
refl 20675
law 21581
subst 21580 20675 113 689 21582
subst 6526 113 20675 21583 6528
+ 0 21122
+ 20675 0
+ 6229 8
= 0 21587
= 21587 0
+ 21122 0
+ 20 237
+ 21591 8
= 21592 0
+ 8 19519
spec 35 128 21427
+ 20 21095
= 21596 28
spec 19605 0 19606
refl 21500
law 21599
subst 21597 129 19519 21598 21600
+ 21591 0
+ 20 644
= 21602 21603
spec 21458 128 21459
spec 21604 0 21605
subst 21593 21500 21594 21601 21606
subst 21593 21594 21585 21595 21607
= 21587 16
spec 19605 8 19606
refl 21586
law 21611
subst 21609 20675 21122 21610 21612
subst 21589 21590 21585 21608 21613
subst 21588 21586 21585 21614 21612
+ 128 16
+ 237 6599
= 21617 0
+ 8 6229
= 21619 11
refl 21470
law 21621
subst 21620 20675 21122 21610 21622
spec 19701 0 19702
spec 20689 8 21624
subst 21618 21470 21585 21623 21625
= 21577 644
refl 21499
law 21628
subst 21627 11 16 20910 21629
subst 21578 21616 21585 21626 21630
subst 21578 21585 21586 21615 21631
subst 21579 20675 113 21584 21632
subst 21578 114 20 21110 21633
mp 21575 21576 21634
intro 21635
mp 20031 689 21636
intro 21637
gen 21638
mp 117 689 21639
intro 21640
dne 21641
mp 21574 689 21642
intro 21643
gen 21644
mp 117 689 21645
intro 21646
dne 21647
intro 21648
intro 21649
gen 21650
gen 21651
gen 21652
mp 127 21570 21653
intro 21654
= 1447 0
spec 107 1 689
= 1494 0
subst 21658 8 0 689 1449
mp 21656 21657 21659
intro 21660
intro 21661
gen 21662
gen 21663
mp 112 21655 21664
intro 21665
spec 101 0 689
mp 6 21667 18617
intro 21668
gen 21669
mp 104 21666 21670
intro 21671
spec 96 1 689
mp 3 21673 1209
intro 21674
gen 21675
mp 99 21672 21676
intro 21677
* 75 185
* 8 185
* 20 21680
= 21679 21681
imp 90 21682
all 21683
* 65 1
* 8 51
= 21685 21686
ind 90
* 75 1
= 21689 0
= 18304 76
= 0 18300
mul0 0
law 21693
refl 51
law 21695
subst 21692 51 1 21694 21696
refl 18300
law 21698
subst 21691 1 51 21697 21699
= 0 18304
subst 21701 18300 1 18309 21699
subst 2030 18300 21686 21700 21702
mul0 65
law 21704
subst 21690 1 21686 21703 21705
mp 21687 21688 21706
* 383 9
= 21708 0
+ 88 75
* 383 8
+ 21711 383
= 21712 0
+ 89 75
* 113 75
+ 21715 383
= 21716 0
+ 65 8
* 20 21718
+ 75 20
* 113 21720
= 21721 304
* 20 9
= 0 21723
mulS 8 0
law 21725
refl 21680
law 21727
subst 21724 21680 21718 21726 21728
refl 21719
law 21730
subst 21722 21718 21680 21729 21731
= 0 21721
* 113 430
+ 21715 304
= 21734 21735
* 128 11
+ 274 395
= 21737 21738
all 21739
spec 80 20 689
spec 21740 65 21741
spec 21736 8 21742
subst 21733 21719 21714 21743 21731
subst 21717 21719 21681 21732 21744
+ 0 383
= 21712 21746
refl 21710
law 21748
subst 21747 88 89 689 21749
subst 21713 21714 21681 21745 21750
mulS 75 0
law 21752
subst 21709 21710 21681 21751 21753
intro 21754
gen 21755
mp 21684 21707 21756
gen 21757
gen 21758
mp 93 21678 21759
intro 21760
* 345 8
= 21762 0
* 0 21
* 8 345
= 21765 0
+ 18510 70
+ 21086 19541
= 21768 0
+ 76 70
+ 149 19541
= 21771 18376
spec 72 0 689
spec 71 8 21773
refl 21770
law 21775
subst 21772 70 65 21774 21776
+ 0 19541
= 21768 21778
spec 71 20 21773
refl 21767
law 21781
subst 21779 18510 76 21780 21782
subst 21769 21770 83 21777 21783
* 8 114
+ 21086 65
= 21785 21786
spec 80 0 689
spec 79 20 21788
spec 21787 8 21789
subst 21766 21767 83 21784 21790
* 345 0
* 0 345
= 21792 21793
spec 72 21 689
spec 21794 0 21795
subst 21763 21764 83 21791 21796
gen 21797
gen 21798
gen 21799
mp 87 21761 21800
intro 21801
* 20 20885
* 20 185
+ 75 21804
= 21803 21805
imp 78 21806
all 21807
* 8 2
+ 65 18300
= 21809 21810
ind 78
* 20 1447
= 21813 0
= 75 0
+ 65 1
+ 75 1
= 21817 430
refl 21816
law 21819
subst 21818 1 18300 21702 21820
= 0 21817
add0 65
law 21823
subst 21822 21816 65 21824 21820
subst 21815 21816 21810 21821 21825
= 21813 76
refl 21809
law 21828
subst 21827 2 0 1209 21829
subst 21814 65 21810 21826 21830
mp 21811 21812 21831
* 113 20898
= 21833 0
* 20 12
s 21
* 113 21836
= 21837 0
+ 74 20
* 113 21
+ 21840 113
= 21841 0
+ 77 20
+ 383 149
+ 21844 113
= 21845 0
+ 76 20
+ 75 21847
+ 149 113
+ 383 21849
= 21850 450
* 113 9
= 0 21852
mulS 20 0
law 21854
refl 21804
law 21856
subst 21853 21804 21847 21855 21857
refl 21848
law 21859
subst 21851 21847 21804 21858 21860
+ 21844 0
+ 383 18376
= 21862 21863
+ 18671 0
+ 264 11
= 21865 21866
all 21867
spec 26 75 689
spec 21868 76 21869
spec 21864 20 21870
subst 21846 21848 21805 21861 21871
= 21841 19794
refl 21839
law 21874
subst 21873 74 77 689 21875
subst 21842 21843 21805 21872 21876
mulS 20 11
law 21878
subst 21838 21839 21805 21877 21879
= 21833 304
addS 8 0
law 21882
refl 21803
law 21884
subst 21881 20885 12 21883 21885
subst 21834 21835 21805 21880 21886
intro 21887
gen 21888
mp 21808 21832 21889
gen 21890
gen 21891
mp 81 21802 21892
intro 21893
* 185 8
= 21680 21895
imp 71 21896
all 21897
= 51 54
ind 71
= 18300 0
= 0 806
refl 54
law 21903
subst 21902 54 1 1468 21904
subst 21901 1 54 21905 21694
mp 21899 21900 21906
= 21723 0
= 21720 0
+ 70 8
* 9 20
= 0 21911
spec 68 0 689
spec 67 8 21913
refl 21895
law 21915
subst 21912 21895 21910 21914 21916
= 21720 45
refl 21718
law 21919
subst 21918 65 70 689 21920
subst 21909 21910 21895 21917 21921
subst 21908 21718 21895 21922 21726
intro 21923
gen 21924
mp 21898 21907 21925
gen 21926
mp 73 21894 21927
intro 21928
* 9 185
+ 21680 185
= 21930 21931
imp 67 21932
all 21933
+ 51 1
= 19161 21935
ind 67
= 19165 0
= 0 18301
add0 51
law 21940
refl 21935
law 21942
subst 21939 21935 51 21941 21943
subst 2030 51 21935 21944 21697
subst 21938 1 21935 21945 19169
mp 21936 21937 21946
* 160 9
= 21948 0
+ 20056 160
= 21950 0
+ 66 9
+ 75 8
+ 21953 160
= 21954 0
+ 66 8
s 21956
+ 21953 20
s 21958
= 21959 0
+ 21718 0
s 21961
+ 21720 8
s 21963
= 21964 0
+ 21718 185
+ 21720 9
= 21967 785
refl 21966
law 21969
subst 21968 21718 21680 21729 21970
= 0 21967
addS 21718 0
law 21973
subst 21972 21966 21962 21974 21970
subst 21965 21966 21931 21971 21975
= 21959 185
+ 21953 0
+ 430 8
= 21978 21979
+ 18608 0
+ 450 8
= 21981 21982
all 21983
spec 32 65 689
spec 21984 0 21985
spec 21980 8 21986
refl 21957
law 21988
subst 21977 21956 21961 21987 21989
subst 21960 21962 21931 21976 21990
addS 66 8
law 21992
subst 21955 21957 21931 21991 21993
= 21950 20890
subst 21995 64 66 689 19305
subst 21951 21952 21931 21994 21996
mulS 9 0
law 21998
subst 21949 19303 21931 21997 21999
intro 22000
gen 22001
mp 21934 21947 22002
gen 22003
mp 69 21929 22004
intro 22005
* 57 185
= 22007 185
imp 62 22008
all 22009
ind 62
mul0 57
law 22012
mp 16484 22011 22013
* 57 9
= 22015 0
= 10292 0
s 957
s 10359
= 22019 0
s 61
s 796
= 22022 185
refl 22021
law 22024
subst 22023 61 0 689 22025
= 22019 185
add0 61
law 22028
refl 22018
law 22030
subst 22027 957 61 22029 22031
subst 22020 22021 185 22026 22032
addS 61 1
law 22034
subst 22017 22018 185 22033 22035
mulS 57 0
law 22037
subst 22016 959 185 22036 22038
intro 22039
gen 22040
mp 22010 22014 22041
mp 63 22006 22042
intro 22043
* 8 57
= 22045 0
+ 51 0
+ 18300 8
= 22048 0
= 22048 16
refl 22047
law 22051
subst 22050 51 1 21694 22052
subst 22049 5 0 18617 22053
mulS 0 1
law 22055
subst 22046 22047 0 22054 22056
gen 22057
mp 60 22044 22058
intro 22059
* 1 185
= 22061 1
imp 55 22062
all 22063
* 1 1
= 22065 1
ind 55
mul0 1
law 22068
mp 22066 22067 22069
* 1 9
= 22071 0
= 10456 0
add0 54
law 22074
subst 22073 54 1 689 22075
mulS 1 0
law 22077
subst 22072 1144 1 22076 22078
intro 22079
gen 22080
mp 22064 22070 22081
mp 56 22060 22082
intro 22083
gen 21694
mp 53 22084 22085
intro 22086
= 114 28
imp 22088 19826
= 129 11
imp 22090 625
all 22091
spec 43 20 689
spec 22092 8 22093
spec 22089 0 22094
= 136 0
= 10632 0
subst 22097 16 11 18346 689
subst 22096 45 11 22098 21026
mp 39 22095 22099
intro 22100
gen 22101
gen 22102
gen 22103
mp 50 22087 22104
intro 22105
= 10697 20885
imp 22107 40
imp 41 22108
all 22109
= 1447 2
imp 22111 105
ind 41
subst 21658 2 0 1209 689
subst 281 1447 0 22114 20903
intro 22115
mp 22112 22113 22116
= 20979 12
inj 28 11
law 22119
subst 11161 20885 12 21883 689
= 0 10647
addS 20 0
law 22123
refl 10697
law 22125
subst 22122 10697 20979 22124 22126
subst 20982 10697 12 22121 22127
mp 22118 22120 22128
mp 39 689 22129
intro 22130
intro 22131
gen 22132
mp 22110 22117 22133
gen 22134
gen 22135
mp 44 22106 22136
intro 22137
+ 113 21
= 22139 0
+ 345 8
= 22141 0
+ 6599 0
+ 20 114
= 14955 22144
spec 21458 20 21459
spec 22145 0 22146
= 22141 16
spec 20994 8 20995
refl 22
law 22150
subst 22148 21 6599 22149 22151
subst 22142 22143 34 22147 22152
= 0 22141
+ 113 28
= 2136 22155
= 21586 21499
all 22157
spec 26 20 689
spec 22158 8 22159
spec 22156 0 22160
subst 22154 22 23 22161 22151
subst 22140 22 34 22153 22162
gen 22163
gen 22164
gen 22165
mp 38 22138 22166
intro 22167
+ 20 16
+ 136 20
= 0 22170
spec 22158 0 22159
spec 21457 8 22172
refl 29
law 22174
subst 22171 29 22169 22173 22175
= 22139 114
refl 23
law 22178
subst 22177 11 16 20910 22179
subst 22140 22169 29 22176 22180
subst 22142 23 29 22181 22161
gen 22182
gen 22183
gen 22184
mp 33 22168 22185
intro 22186
+ 21 185
+ 20 20885
= 22188 22189
imp 24 22190
all 22191
+ 11 1
+ 8 2
= 22193 22194
ind 24
+ 21 1
= 22197 0
= 21 28
= 0 1447
refl 2
law 22201
subst 22200 2 0 1209 22202
refl 11
law 22204
subst 22199 0 2 22203 22205
add0 11
law 22207
subst 22198 11 22194 22206 22208
mp 22195 22196 22209
+ 345 9
= 22211 0
s 22
s 22141
= 22214 0
s 23
s 22139
= 22217 0
+ 20 12
+ 113 21836
= 22220 114
= 0 20898
subst 22222 20885 12 21883 20952
refl 22219
law 22224
subst 22221 12 20885 22223 22225
= 0 22220
addS 20 11
law 22228
subst 22227 22219 22216 22229 22225
subst 22218 22219 22189 22226 22230
= 22214 185
refl 22213
law 22233
subst 22232 22 23 689 22234
subst 22215 22216 22189 22231 22235
addS 21 0
law 22237
subst 22212 22213 22189 22236 22238
intro 22239
gen 22240
mp 22192 22210 22241
gen 22242
gen 22243
mp 27 22187 22244
intro 22245
+ 185 8
= 20885 22247
imp 17 22248
all 22249
= 2 5
ind 17
= 0 1441
refl 5
law 22254
subst 22253 5 0 18617 22255
subst 21656 0 5 22256 1209
mp 22251 22252 22257
= 21836 0
s 16
+ 9 20
= 0 22261
spec 14 0 689
spec 13 8 22263
refl 22247
law 22265
subst 22262 22247 22260 22264 22266
= 21836 185
refl 12
law 22269
subst 22268 11 16 689 22270
subst 22259 22260 22247 22267 22271
subst 20899 12 22247 22272 21883
intro 22273
gen 22274
mp 22250 22258 22275
gen 22276
mp 19 22246 22277
intro 22278
s 20885
= 7904 22280
imp 13 22281
all 22282
+ 185 1
= 22284 19774
ind 13
+ 9 1
= 22287 0
subst 20839 0 2 22203 20861
add0 185
law 22290
subst 22288 185 19774 22289 22291
mp 22285 22286 22292
s 10
s 6660
= 22295 0
s 12
s 21836
= 22298 185
refl 22297
law 22300
subst 22299 12 20885 22223 22301
= 22295 185
refl 22294
law 22304
subst 22303 10 12 689 22305
subst 22296 22297 22280 22302 22306
addS 9 0
law 22308
subst 8077 22294 22280 22307 22309
intro 22310
gen 22311
mp 22283 22293 22312
gen 22313
mp 15 22279 22314
intro 22315
+ 1 185
= 22317 185
imp 6 22318
all 22319
ind 6
mp 1143 22321 1215
+ 1 9
= 22323 0
s 5
s 1441
= 22326 185
refl 22325
law 22328
subst 22327 5 0 689 22329
addS 1 0
law 22331
subst 22324 22325 185 22330 22332
intro 22333
gen 22334
mp 22320 22322 22335
mp 7 22316 22336
intro 22337
gen 1209
mp 4 22338 22339"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 5 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n2 = (Nat.succ 0))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ 0)) * n9) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, (((n2 + n9) = (n0 + (Nat.succ 0))) → False)) → False) → ((n2 + n3) = (n0 + (Nat.succ 0)))) → ((((∀ n9 : Nat, ((((n0 + (Nat.succ 0)) + n9) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n4 = (n3 + n1))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ 0)) * n9) + n4) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n5 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ 0)) * n9) + n5) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ 0)) + n9) = (Nat.succ 0)) → False)) → False) → (((n0 + (Nat.succ 0)) + n6) = (Nat.succ 0))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ 0)) + n9) = (n3 + n1)) → False)) → False) → (((n0 + (Nat.succ 0)) + n7) = (n3 + n1))) → ((((∀ n9 : Nat, ((((n3 + n1) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ 0)) + n9) = 0) → False)) → False) → (((n0 + (Nat.succ 0)) + n8) = 0)) → ((((∀ n9 : Nat, (((0 + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (n8 = 0)) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n1) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = n1) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n1) → False)) → False)) → ((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n1) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n4) + n9) = n1) → False)) → False)) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (n0 + (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ 0)) * n9) + n2) = (Nat.succ 0)))))) → ((((∃ n9 : Nat, ((n2 + n9) = (n0 + (Nat.succ 0)))) → ((n2 + n3) = (n0 + (Nat.succ 0)))) ∧ ((∃ n9 : Nat, (((n0 + (Nat.succ 0)) + n9) = n2)) → (n3 = 0))) → (((((n0 + (Nat.succ 0)) = 0) → (n4 = (n3 + n1))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (n0 + (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ 0)) * n9) + n4) = (n3 + n1)))))) → (((((n0 + (Nat.succ 0)) = 0) → (n5 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (n0 + (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ 0)) * n9) + n5) = 0))))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ 0)) + n9) = (Nat.succ 0))) → (((n0 + (Nat.succ 0)) + n6) = (Nat.succ 0))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → (n6 = 0))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ 0)) + n9) = (n3 + n1))) → (((n0 + (Nat.succ 0)) + n7) = (n3 + n1))) ∧ ((∃ n9 : Nat, (((n3 + n1) + n9) = (n0 + (Nat.succ 0)))) → (n7 = 0))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ 0)) + n9) = 0)) → (((n0 + (Nat.succ 0)) + n8) = 0)) ∧ ((∃ n9 : Nat, ((0 + n9) = (n0 + (Nat.succ 0)))) → (n8 = 0))) → ((∃ n9 : Nat, (((Nat.succ n1) + n9) = (n0 + (Nat.succ 0)))) → (((∃ n9 : Nat, (((Nat.succ n4) + n9) = n1)) → (∃ n9 : Nat, (((Nat.succ n5) + n9) = n1))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n1)) → (∃ n9 : Nat, (((Nat.succ n4) + n9) = n1))))))))))))))))))))) :=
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
