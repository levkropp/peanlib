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
s 1
+ 0 2
+ 3 2
= 4 1
v n2
= 6 1
imp 5 7
v n0
+ 2 9
v n6
+ 11 2
+ 12 2
= 10 13
bot
imp 14 15
all 16
imp 17 15
v n3
s 19
+ 20 9
= 21 13
imp 22 15
all 23
imp 24 15
* 13 9
+ 26 19
= 27 1
imp 28 15
all 29
imp 30 15
imp 31 15
imp 25 32
imp 33 15
imp 18 34
imp 35 15
imp 8 36
imp 37 15
= 10 0
imp 39 15
all 40
imp 41 15
v n1
+ 2 43
v n4
= 44 45
imp 42 46
+ 0 9
= 48 2
imp 49 15
all 50
imp 51 15
= 43 1
imp 52 53
imp 54 15
imp 47 55
imp 56 15
+ 13 9
= 58 1
imp 59 15
all 60
imp 61 15
+ 4 9
= 63 1
imp 62 64
+ 1 9
= 66 13
imp 67 15
all 68
imp 69 15
= 9 1
imp 70 71
imp 72 15
imp 65 73
imp 74 15
s 0
+ 76 9
= 77 12
imp 78 15
all 79
imp 80 15
s 45
+ 82 9
= 83 12
imp 84 15
all 85
imp 86 15
= 45 6
imp 88 15
s 6
+ 90 9
= 91 45
imp 92 15
all 93
imp 94 15
= 48 45
imp 96 15
all 97
imp 98 15
imp 95 99
imp 99 95
imp 101 15
imp 100 102
imp 103 15
imp 89 104
imp 87 105
imp 81 106
imp 75 107
imp 57 108
imp 38 109
all 110
all 111
all 112
all 113
all 114
all 115"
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
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 20
+ 135 0
* 101 8
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 20
+ 148 0
= 149 9
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 10 8
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 8
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 0 1
imp 171 83
s 0
= 8 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 11 20
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
= 28 101
imp 196 83
all 197
imp 198 83
imp 199 181
imp 106 171
imp 201 83
imp 200 202
imp 203 83
imp 204 200
all 205
all 206
all 207
+ 54 0
= 209 8
imp 210 83
all 211
imp 212 83
imp 213 177
all 214
= 10 20
imp 216 83
all 217
imp 218 83
imp 180 219
all 220
all 221
s 116
+ 223 0
v n5
s 225
= 224 226
imp 227 83
all 228
imp 229 83
* 223 8
+ 231 101
= 232 225
* 223 0
+ 234 20
= 235 225
imp 236 184
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 101
+ 246 0
= 247 225
imp 248 83
all 249
imp 250 83
* 116 101
+ 252 20
= 253 225
imp 254 83
imp 251 255
imp 256 83
= 10 225
imp 258 83
all 259
imp 260 83
* 116 8
+ 262 0
= 263 225
imp 264 83
imp 261 265
imp 266 83
= 101 8
= 20 0
imp 269 83
imp 268 270
imp 271 83
imp 267 272
imp 257 273
all 274
all 275
all 276
all 277
all 278
all 279
= 20 1
= 8 101
imp 281 282
= 209 101
imp 284 83
all 285
imp 286 83
= 149 101
imp 288 83
all 289
imp 290 83
* 101 0
+ 292 20
= 293 116
imp 294 83
all 295
imp 296 83
imp 297 83
imp 291 298
imp 299 83
imp 287 300
imp 301 83
imp 283 302
imp 303 83
= 0 101
imp 281 305
= 10 101
imp 307 83
all 308
imp 309 83
+ 292 8
= 311 116
imp 312 83
all 313
imp 314 83
imp 315 83
imp 310 316
imp 317 83
imp 287 318
imp 319 83
imp 306 320
imp 321 83
imp 322 93
imp 304 323
all 324
all 325
all 326
all 327
imp 166 83
imp 329 184
all 330
all 331
+ 101 20
= 333 11
imp 269 334
imp 268 335
all 336
all 337
all 338
all 339
= 173 209
all 341
* 1 20
+ 343 0
= 8 344
imp 93 345
all 346
all 347
all 348
v n6
+ 350 225
= 351 20
+ 116 101
= 353 8
* 350 0
+ 355 116
* 225 0
+ 357 101
+ 356 358
+ 70 8
= 359 360
imp 354 361
imp 352 362
all 363
all 364
all 365
all 366
all 367
all 368
all 369
= 209 9
imp 371 83
all 372
imp 373 83
all 374
= 10 246
imp 376 83
all 377
imp 378 83
* 246 0
+ 380 8
= 381 20
imp 382 83
all 383
imp 384 83
imp 385 83
imp 379 386
imp 387 83
imp 388 83
all 389
imp 390 83
all 391
all 392
+ 69 0
= 394 101
imp 395 83
imp 310 396
imp 397 83
imp 398 83
all 399
imp 400 83
imp 401 83
all 402
imp 403 83
imp 213 404
all 405
all 406
= 8 1
imp 281 408
= 10 116
imp 410 83
all 411
imp 412 83
* 101 20
+ 414 0
= 415 116
imp 416 83
imp 413 417
imp 418 83
imp 419 83
all 420
imp 421 83
imp 287 422
imp 423 83
imp 409 424
imp 425 83
imp 398 426
all 427
all 428
all 429
all 430
imp 408 171
= 209 20
imp 433 83
all 434
imp 435 83
imp 436 401
imp 437 83
imp 432 438
imp 439 83
imp 440 83
all 441
imp 442 83
all 443
all 444
imp 322 398
imp 426 446
imp 287 447
all 448
all 449
all 450
all 451
imp 322 395
imp 426 453
all 454
all 455
all 456
all 457
= 0 20
imp 408 459
= 360 101
imp 461 83
all 462
imp 463 83
imp 464 83
imp 219 465
imp 466 83
imp 436 467
imp 468 83
imp 460 469
imp 470 83
= 11 101
imp 472 83
all 473
imp 474 83
imp 471 475
all 476
all 477
all 478
imp 204 475
all 480
all 481
all 482
= 360 1
imp 484 83
all 485
imp 486 83
imp 487 83
imp 219 488
imp 489 83
imp 436 490
imp 491 83
imp 432 492
imp 493 83
imp 494 171
all 495
all 496
+ 350 54
+ 498 54
= 209 499
imp 500 83
all 501
imp 502 83
= 247 499
imp 504 83
all 505
imp 506 83
imp 503 507
= 209 225
imp 509 83
all 510
imp 511 83
+ 54 8
= 513 116
imp 512 514
+ 225 0
= 516 54
imp 517 83
all 518
imp 519 83
imp 520 408
+ 499 0
= 522 1
imp 523 83
all 524
imp 525 83
+ 225 54
+ 527 54
+ 528 0
= 529 1
imp 526 530
= 5 499
imp 532 83
all 533
imp 534 83
imp 535 171
+ 499 499
= 209 537
imp 538 83
all 539
imp 540 83
imp 541 269
imp 526 542
= 102 1
imp 544 83
all 545
imp 546 83
= 28 225
imp 548 83
all 549
imp 550 83
= 11 1
imp 552 83
all 553
imp 554 83
imp 503 281
= 516 116
imp 557 83
all 558
imp 559 83
= 149 116
imp 561 83
all 562
imp 563 83
imp 560 564
imp 564 560
hyp
imp 512 83
+ 226 0
= 569 54
imp 570 83
all 571
imp 572 83
s 350
+ 574 0
= 575 54
imp 576 83
all 577
imp 578 83
+ 350 0
= 580 8
imp 581 83
all 582
imp 583 83
imp 579 584
= 149 54
imp 586 83
all 587
imp 588 83
imp 589 97
all 590
imp 219 83
spec 331 0 567
spec 330 8 593
+ 54 20
s 595
+ 596 0
= 597 595
imp 598 83
all 599
imp 600 83
spec 161 513 567
+ 148 9
+ 603 0
= 604 595
imp 605 83
all 606
imp 607 83
= 597 603
imp 609 83
all 610
imp 611 83
+ 54 101
s 613
+ 614 0
+ 246 148
= 615 616
imp 617 83
all 618
imp 619 83
+ 616 0
= 621 8
imp 622 83
all 623
imp 624 83
= 615 8
imp 626 83
all 627
imp 628 83
imp 625 629
imp 620 630
+ 54 116
s 632
+ 633 0
= 634 20
imp 635 83
all 636
imp 637 83
= 634 8
imp 639 83
all 640
imp 641 83
imp 97 642
imp 638 643
all 644
+ 9 173
s 513
spec 114 647 567
spec 645 646 648
spec 631 513 649
+ 647 0
= 651 646
spec 610 0 567
+ 596 8
= 654 0
* 54 8
s 54
+ 656 657
+ 55 658
= 0 603
= 603 0
+ 656 54
+ 51 662
* 1 8
+ 664 54
+ 55 665
+ 663 666
+ 662 665
= 668 658
+ 1 54
= 670 54
* 54 20
+ 672 54
+ 343 54
+ 673 674
+ 672 657
= 675 676
+ 51 673
+ 55 674
+ 678 679
+ 55 676
= 680 681
imp 677 682
imp 671 683
* 54 101
+ 685 54
* 1 101
+ 687 54
+ 686 688
= 689 8
+ 51 686
+ 55 688
+ 691 692
+ 55 8
= 693 694
imp 690 695
imp 671 696
all 697
= 670 20
* 54 116
+ 700 54
* 1 116
+ 702 54
+ 701 703
= 704 8
+ 51 701
+ 55 703
+ 706 707
= 708 360
imp 705 709
imp 699 710
all 711
all 712
* 54 225
+ 714 54
+ 715 101
= 716 8
+ 51 715
+ 55 101
+ 718 719
= 720 360
imp 717 721
imp 699 722
all 723
all 724
all 725
+ 51 116
+ 727 719
= 728 360
imp 354 729
imp 699 730
all 731
all 732
all 733
all 734
+ 1 225
= 736 20
+ 727 358
= 738 360
imp 354 739
imp 737 740
all 741
all 742
all 743
all 744
all 745
spec 369 1 567
spec 746 54 747
spec 735 662 748
spec 726 665 749
spec 713 54 750
spec 698 658 751
spec 684 0 752
spec 6 54 567
mp 671 753 754
+ 54 54
= 756 657
+ 54 1
= 758 54
+ 55 54
+ 51 54
+ 760 761
+ 55 657
= 762 763
imp 757 764
imp 759 765
= 756 8
= 762 694
imp 767 768
imp 759 769
all 770
= 758 20
= 762 360
imp 767 773
imp 772 774
all 775
all 776
= 613 8
+ 51 101
+ 760 779
= 780 360
imp 778 781
imp 772 782
all 783
all 784
all 785
+ 55 116
+ 787 779
= 788 360
imp 354 789
imp 772 790
all 791
all 792
all 793
all 794
+ 54 225
= 796 20
+ 787 358
= 798 360
imp 354 799
imp 797 800
all 801
all 802
all 803
all 804
all 805
spec 369 54 567
spec 806 1 807
spec 795 54 808
spec 786 54 809
spec 777 54 810
spec 771 657 811
spec 766 8 812
spec 3 54 567
mp 759 813 814
= 756 0
s 758
= 817 173
refl 817
law 819
subst 818 758 54 814 820
addS 54 1
law 822
subst 816 817 657 821 823
mp 757 815 824
mp 669 755 825
= 173 666
= 9 663
+ 664 673
= 148 829
= 9 0
+ 829 0
= 603 832
imp 831 833
imp 830 834
= 246 8
= 148 0
= 616 11
imp 837 838
imp 836 839
all 840
= 223 8
+ 223 20
= 843 11
imp 269 844
imp 842 845
all 846
all 847
spec 339 9 567
spec 848 173 849
spec 841 663 850
spec 835 666 851
= 595 0
+ 51 665
+ 656 1
+ 51 855
+ 854 856
+ 665 855
= 858 662
+ 1 1
= 860 1
+ 672 1
+ 674 862
= 863 673
+ 51 674
+ 51 862
+ 865 866
= 867 678
imp 864 868
imp 861 869
+ 685 1
+ 688 871
= 872 8
+ 51 688
+ 51 871
+ 874 875
+ 51 8
= 876 877
imp 873 878
imp 861 879
all 880
= 860 20
+ 700 1
+ 703 883
= 884 8
+ 51 703
+ 51 883
+ 886 887
= 888 360
imp 885 889
imp 882 890
all 891
all 892
* 1 225
+ 894 54
+ 895 101
= 896 8
+ 51 895
+ 898 779
= 899 360
imp 897 900
imp 882 901
all 902
all 903
all 904
+ 727 779
= 906 360
imp 354 907
imp 882 908
all 909
all 910
all 911
all 912
spec 746 1 747
spec 913 665 914
spec 905 855 915
spec 893 1 916
spec 881 662 917
spec 870 0 918
spec 3 1 567
mp 861 919 920
+ 55 1
+ 761 922
= 923 760
imp 759 924
imp 671 925
= 758 8
= 923 694
imp 927 928
imp 671 929
all 930
= 923 360
imp 927 932
imp 699 933
all 934
all 935
+ 761 719
= 937 360
imp 778 938
imp 699 939
all 940
all 941
all 942
spec 735 54 748
spec 943 1 944
spec 936 54 945
spec 931 54 946
spec 926 8 947
mp 671 948 754
mp 759 949 814
mp 859 921 950
= 8 856
= 54 854
+ 664 674
= 54 954
+ 954 0
= 595 956
imp 269 957
imp 955 958
= 54 8
= 101 0
= 613 11
imp 961 962
imp 960 963
all 964
= 595 11
imp 269 966
imp 960 967
all 968
all 969
spec 339 54 567
spec 970 8 971
spec 965 854 972
spec 959 856 973
= 54 665
= 54 0
+ 664 0
= 54 977
imp 976 978
spec 348 0 567
spec 347 54 980
spec 979 665 981
= 54 54
= 54 344
imp 976 984
+ 687 0
= 8 986
imp 93 987
all 988
spec 348 8 567
spec 989 54 990
spec 985 54 991
refl 54
law 993
mp 983 992 994
mp 975 982 995
mp 953 974 996
+ 664 862
= 0 998
= 998 0
+ 1 8
spec 6 8 567
+ 1 855
+ 1 862
= 1004 5
= 862 0
+ 8 1
add0 8
law 1008
= 862 2
spec 56 8 567
refl 855
law 1012
subst 1010 656 8 1011 1013
subst 1006 1007 8 1009 1014
refl 1003
law 1016
subst 1005 855 8 1015 1017
+ 0 862
= 998 1019
spec 52 0 567
refl 856
law 1022
subst 1020 51 1 1021 1023
subst 1000 1003 1001 1018 1024
subst 1000 1001 8 1002 1025
subst 999 856 8 1026 1023
mp 952 997 1027
subst 853 857 663 951 1028
spec 341 8 567
subst 837 513 663 1029 1030
mp 828 852 1031
= 513 0
+ 664 1
+ 55 1034
+ 854 1035
+ 665 1034
= 1037 665
+ 343 1
+ 674 1039
= 1040 674
+ 55 1039
+ 865 1042
= 1043 679
imp 1041 1044
imp 671 1045
+ 687 1
+ 688 1047
= 1048 8
+ 55 1047
+ 874 1050
= 1051 694
imp 1049 1052
imp 671 1053
all 1054
+ 702 1
+ 703 1056
= 1057 8
+ 55 1056
+ 886 1059
= 1060 360
imp 1058 1061
imp 699 1062
all 1063
all 1064
+ 898 719
= 1066 360
imp 897 1067
imp 699 1068
all 1069
all 1070
all 1071
spec 735 665 748
spec 1072 1034 1073
spec 1065 54 1074
spec 1055 665 1075
spec 1046 0 1076
mp 671 1077 754
+ 51 1
+ 761 1079
= 1080 761
imp 759 1081
imp 861 1082
= 1080 877
imp 927 1084
imp 861 1085
all 1086
= 1080 360
imp 927 1088
imp 882 1089
all 1090
all 1091
+ 761 779
= 1093 360
imp 778 1094
imp 882 1095
all 1096
all 1097
all 1098
spec 913 54 914
spec 1099 1 1100
spec 1092 1 1101
spec 1087 54 1102
spec 1083 8 1103
mp 861 1104 920
mp 759 1105 814
mp 1038 1078 1106
= 0 1035
= 513 956
imp 93 1109
imp 955 1110
spec 970 0 971
spec 969 854 1112
spec 1111 1035 1113
mp 953 1114 996
+ 656 1039
= 0 1116
= 1116 0
add0 0
law 1119
+ 0 1034
+ 8 1039
= 1122 11
= 1039 0
add0 1
law 1125
= 1039 2
spec 52 8 567
refl 1034
law 1129
subst 1127 664 1 1128 1130
subst 1124 860 1 1126 1131
refl 1121
law 1133
subst 1123 1034 1 1132 1134
+ 0 1039
= 1116 1136
spec 56 0 567
refl 1035
law 1139
subst 1137 55 0 1138 1140
subst 1118 1121 2 1135 1141
subst 1118 2 0 1120 1142
subst 1117 1035 0 1143 1140
mp 1108 1115 1144
subst 1033 1036 666 1107 1145
spec 341 0 567
subst 831 209 666 1146 1147
mp 827 1032 1148
subst 661 667 659 826 1149
refl 646
law 1151
subst 660 646 659 1150 1152
+ 51 658
+ 1154 1035
+ 658 1034
= 1156 658
+ 676 1039
= 1158 676
+ 51 676
+ 1160 1042
= 1161 681
imp 1159 1162
imp 671 1163
+ 685 657
+ 1165 1047
= 1166 8
+ 51 1165
+ 1168 1050
= 1169 694
imp 1167 1170
imp 671 1171
all 1172
+ 700 657
+ 1174 1056
= 1175 8
+ 51 1174
+ 1177 1059
= 1178 360
imp 1176 1179
imp 699 1180
all 1181
all 1182
+ 714 657
+ 1184 101
= 1185 8
+ 51 1184
+ 1187 719
= 1188 360
imp 1186 1189
imp 699 1190
all 1191
all 1192
all 1193
spec 735 658 748
spec 1194 1034 1195
spec 1183 54 1196
spec 1173 658 1197
spec 1164 0 1198
mp 671 1199 754
+ 657 1
= 1201 657
+ 763 1079
= 1203 763
imp 1202 1204
imp 759 1205
= 1201 8
= 1203 694
imp 1207 1208
imp 759 1209
all 1210
= 1203 360
imp 1207 1212
imp 772 1213
all 1214
all 1215
+ 657 101
= 1217 8
+ 763 779
= 1219 360
imp 1218 1220
imp 772 1221
all 1222
all 1223
all 1224
spec 795 657 808
spec 1225 1 1226
spec 1216 54 1227
spec 1211 657 1228
spec 1206 8 1229
mp 759 1230 814
spec 3 657 567
mp 1202 1231 1232
mp 1157 1200 1233
= 647 1154
+ 664 676
= 596 1236
+ 1236 0
= 654 1238
imp 93 1239
imp 1237 1240
= 614 8
+ 614 20
= 1243 11
imp 269 1244
imp 1242 1245
all 1246
= 633 8
+ 633 20
= 1249 11
imp 269 1250
imp 1248 1251
all 1252
all 1253
spec 339 647 567
spec 1254 0 1255
spec 1247 1154 1256
spec 1241 1035 1257
= 596 0
+ 54 513
+ 54 595
= 1261 0
+ 854 663
+ 665 662
= 1264 658
+ 674 673
= 1266 676
+ 865 678
= 1268 1160
imp 1267 1269
imp 861 1270
+ 688 686
= 1272 8
+ 874 691
= 1274 877
imp 1273 1275
imp 861 1276
all 1277
+ 703 701
= 1279 8
+ 886 706
= 1281 360
imp 1280 1282
imp 882 1283
all 1284
all 1285
spec 905 662 915
spec 1286 1 1287
spec 1278 658 1288
spec 1271 0 1289
mp 861 1290 920
+ 761 760
= 1292 763
imp 757 1293
imp 671 1294
= 1292 694
imp 767 1296
imp 671 1297
all 1298
= 1292 360
imp 767 1300
imp 699 1301
all 1302
all 1303
spec 943 54 944
spec 1304 54 1305
spec 1299 657 1306
spec 1295 8 1307
mp 671 1308 754
mp 757 1309 824
mp 1265 1291 1310
= 513 663
= 1261 956
imp 853 1313
imp 955 1314
= 613 0
+ 54 613
= 1317 11
imp 1316 1318
imp 960 1319
all 1320
spec 970 513 971
spec 1321 854 1322
spec 1315 663 1323
mp 953 1324 996
mp 1312 1325 1029
subst 1262 1263 1154 1311 1326
spec 341 513 567
subst 1259 1260 1154 1327 1328
mp 1235 1258 1329
mp 1108 1330 1144
subst 655 1155 659 1234 1331
subst 655 659 646 1153 1332
mp 652 653 1333
intro 1334
mp 612 650 1335
= 247 54
imp 1337 83
all 1338
imp 1339 83
= 621 513
imp 1341 83
all 1342
imp 1343 83
imp 166 1344
imp 1340 1345
= 224 54
imp 1347 83
all 1348
imp 1349 83
+ 843 0
= 1351 513
imp 1352 83
all 1353
imp 1354 83
imp 97 1355
imp 1350 1356
all 1357
= 569 101
imp 1359 83
all 1360
imp 1361 83
+ 226 20
+ 1363 0
= 1364 124
imp 1365 83
all 1366
imp 1367 83
imp 97 1368
imp 1362 1369
all 1370
all 1371
spec 133 9 567
spec 1372 54 1373
spec 1358 173 1374
spec 1346 8 1375
mp 589 1376 567
mp 219 1377 567
mp 608 1336 1378
mp 601 602 1379
intro 1380
mp 592 594 1381
intro 1382
gen 1383
gen 1384
spec 591 116 1385
spec 585 101 1386
mp 573 1387 567
intro 1388
imp 213 83
= 10 54
imp 1391 83
all 1392
imp 1393 83
imp 1390 1394
spec 221 54 567
spec 1395 116 1396
mp 568 1397 567
mp 573 1389 1398
mp 560 567 1399
intro 1400
= 580 225
imp 1402 83
all 1403
imp 1404 83
imp 509 1405
imp 261 1406
= 209 350
v n7
+ 1409 0
= 1410 20
imp 1411 83
all 1412
imp 1413 83
imp 1408 1414
imp 219 1415
all 1416
imp 433 106
imp 219 1418
all 1419
all 1420
imp 291 83
= 247 8
imp 1423 83
all 1424
imp 1425 83
imp 1426 83
imp 1427 475
spec 331 8 567
spec 1428 20 1429
+ 20 513
+ 1431 101
s 1432
+ 1433 0
= 1434 1432
imp 1435 83
all 1436
imp 1437 83
+ 8 209
+ 1439 20
spec 161 1440 567
+ 9 101
+ 1442 148
+ 1443 0
= 1444 1432
imp 1445 83
all 1446
imp 1447 83
= 1434 1443
imp 1449 83
all 1450
imp 1451 83
+ 101 595
+ 1453 116
s 1454
+ 1455 0
+ 148 116
+ 1457 246
= 1456 1458
imp 1459 83
all 1460
imp 1461 83
+ 1458 0
= 1463 8
imp 1464 83
all 1465
imp 1466 83
= 1456 8
imp 1468 83
all 1469
imp 1470 83
imp 1467 1471
imp 1462 1472
+ 116 613
+ 1474 225
s 1475
+ 1476 0
= 1477 20
imp 1478 83
all 1479
imp 1480 83
= 1477 8
imp 1482 83
all 1483
imp 1484 83
imp 97 1485
imp 1481 1486
all 1487
+ 173 20
+ 1489 9
s 1440
spec 114 1491 567
spec 1488 1490 1492
spec 1473 1440 1493
+ 1491 1
= 1495 1490
spec 1450 1 567
+ 1433 1
= 1498 0
+ 656 676
+ 55 1500
= 0 1443
= 1443 0
+ 55 829
+ 656 674
+ 51 1505
+ 1504 1506
+ 829 1505
= 1508 1500
+ 343 686
+ 672 688
+ 1510 1511
+ 672 1165
= 1512 1513
+ 55 1510
+ 51 1511
+ 1515 1516
+ 55 1513
= 1517 1518
imp 1514 1519
imp 759 1520
+ 687 701
+ 685 703
+ 1522 1523
= 1524 8
+ 55 1522
+ 51 1523
+ 1526 1527
= 1528 694
imp 1525 1529
imp 759 1530
all 1531
+ 702 715
+ 700 895
+ 1533 1534
= 1535 8
+ 55 1533
+ 51 1534
+ 1537 1538
= 1539 360
imp 1536 1540
imp 772 1541
all 1542
all 1543
* 54 350
+ 1545 54
+ 894 1546
+ 1547 101
= 1548 8
+ 55 1547
+ 1550 779
= 1551 360
imp 1549 1552
imp 772 1553
all 1554
all 1555
all 1556
spec 795 829 808
spec 1557 1505 1558
spec 1544 54 1559
spec 1532 1500 1560
spec 1521 0 1561
mp 759 1562 814
= 689 1165
+ 55 1165
= 693 1565
imp 1564 1566
imp 671 1567
= 708 694
imp 705 1569
imp 671 1570
all 1571
+ 715 895
= 1573 8
+ 55 895
+ 718 1575
= 1576 360
imp 1574 1577
imp 699 1578
all 1579
all 1580
+ 1546 101
= 1582 8
+ 51 1546
+ 1584 719
= 1585 360
imp 1583 1586
imp 699 1587
all 1588
all 1589
all 1590
spec 735 673 748
spec 1591 674 1592
spec 1581 54 1593
spec 1572 676 1594
spec 1568 8 1595
mp 671 1596 754
spec 766 20 812
mp 759 1598 814
mp 757 1599 824
mp 677 1597 1600
mp 1509 1563 1601
= 9 1506
= 1489 1504
+ 656 1510
= 1442 1605
+ 1605 0
= 1443 1607
imp 837 1608
imp 1606 1609
= 1457 8
= 246 0
= 1458 11
imp 1612 1613
imp 1611 1614
all 1615
+ 246 225
= 1617 8
+ 1617 20
= 1619 11
imp 269 1620
imp 1618 1621
all 1622
all 1623
spec 339 1489 567
spec 1624 9 1625
spec 1616 1504 1626
spec 1610 1506 1627
= 1442 0
+ 55 954
+ 51 998
+ 1630 1631
+ 954 998
= 1633 829
+ 343 688
+ 343 871
+ 1635 1636
= 1637 1510
+ 55 1635
+ 51 1636
+ 1639 1640
= 1641 1515
imp 1638 1642
imp 759 1643
+ 687 703
+ 687 883
+ 1645 1646
= 1647 8
+ 55 1645
+ 51 1646
+ 1649 1650
= 1651 694
imp 1648 1652
imp 759 1653
all 1654
+ 702 895
+ 714 1
+ 702 1657
+ 1656 1658
= 1659 8
+ 55 1656
+ 51 1658
+ 1661 1662
= 1663 360
imp 1660 1664
imp 772 1665
all 1666
all 1667
* 1 350
+ 1669 54
+ 894 1670
+ 1671 101
= 1672 8
+ 55 1671
+ 1674 779
= 1675 360
imp 1673 1676
imp 772 1677
all 1678
all 1679
all 1680
spec 795 954 808
spec 1681 998 1682
spec 1668 54 1683
spec 1655 829 1684
spec 1644 0 1685
mp 759 1686 814
= 872 686
= 876 691
imp 1688 1689
imp 861 1690
= 888 877
imp 885 1692
imp 861 1693
all 1694
+ 895 1657
= 1696 8
+ 51 1657
+ 898 1698
= 1699 360
imp 1697 1700
imp 882 1701
all 1702
all 1703
+ 1670 101
= 1705 8
+ 51 1670
+ 1707 779
= 1708 360
imp 1706 1709
imp 882 1710
all 1711
all 1712
all 1713
spec 913 674 914
spec 1714 862 1715
spec 1704 1 1716
spec 1695 673 1717
spec 1691 8 1718
mp 861 1719 920
spec 926 20 947
mp 671 1721 754
mp 759 1722 814
mp 864 1720 1723
mp 1634 1687 1724
= 20 1631
= 173 1630
+ 656 1635
= 9 1728
+ 1728 0
= 1442 1730
imp 961 1731
imp 1729 1732
= 148 8
= 116 0
= 1457 11
imp 1735 1736
imp 1734 1737
all 1738
+ 246 20
= 1740 11
imp 269 1741
imp 836 1742
all 1743
all 1744
spec 339 173 567
spec 1745 20 1746
spec 1739 1630 1747
spec 1733 1631 1748
+ 51 954
+ 664 1039
+ 55 1751
+ 1750 1752
+ 954 1751
= 1754 954
+ 343 1047
+ 1635 1756
= 1757 1635
+ 51 1635
+ 55 1756
+ 1759 1760
= 1761 1639
imp 1758 1762
imp 671 1763
+ 687 1056
+ 1645 1765
= 1766 8
+ 51 1645
+ 55 1765
+ 1768 1769
= 1770 694
imp 1767 1771
imp 671 1772
all 1773
+ 894 1
+ 702 1775
+ 1656 1776
= 1777 8
+ 51 1656
+ 55 1776
+ 1779 1780
= 1781 360
imp 1778 1782
imp 699 1783
all 1784
all 1785
+ 51 1671
+ 1787 719
= 1788 360
imp 1673 1789
imp 699 1790
all 1791
all 1792
all 1793
spec 735 954 748
spec 1794 1751 1795
spec 1786 54 1796
spec 1774 954 1797
spec 1764 0 1798
mp 671 1799 754
= 1048 688
+ 51 1047
+ 874 1802
= 1803 874
imp 1801 1804
imp 861 1805
+ 51 1056
+ 886 1807
= 1808 877
imp 1058 1809
imp 861 1810
all 1811
+ 895 1775
= 1813 8
+ 51 1775
+ 898 1815
= 1816 360
imp 1814 1817
imp 882 1818
all 1819
all 1820
spec 1714 1039 1715
spec 1821 1 1822
spec 1812 674 1823
spec 1806 8 1824
mp 861 1825 920
spec 1083 20 1103
mp 861 1827 920
mp 759 1828 814
mp 1041 1826 1829
mp 1755 1800 1830
= 0 1752
= 54 1750
+ 664 1635
= 54 1834
+ 1834 0
= 513 1836
imp 93 1837
imp 1835 1838
spec 969 1750 1112
spec 1839 1752 1840
spec 979 954 981
= 54 674
spec 985 674 991
= 54 986
imp 976 1845
+ 702 0
= 8 1847
imp 93 1848
all 1849
spec 348 20 567
spec 1850 54 1851
spec 1846 54 1852
mp 983 1853 994
mp 1843 1844 1854
mp 955 1842 1855
mp 1833 1841 1856
+ 656 1756
= 0 1858
= 1858 0
+ 0 1751
+ 8 1756
= 1862 11
= 1756 0
+ 1 1039
+ 1 1047
= 1866 5
= 1047 0
= 1047 2
spec 52 20 567
refl 1039
law 1871
subst 1869 343 1 1870 1872
subst 1868 860 1 1126 1873
refl 1865
law 1875
subst 1867 1039 1 1874 1876
+ 0 1047
= 1756 1878
refl 1751
law 1880
subst 1879 664 1 1128 1881
subst 1864 1865 860 1877 1882
subst 1864 860 1 1126 1883
refl 1861
law 1885
subst 1863 1751 1 1884 1886
+ 0 1756
= 1858 1888
refl 1752
law 1890
subst 1889 55 0 1138 1891
subst 1860 1861 2 1887 1892
subst 1860 2 0 1120 1893
subst 1859 1752 0 1894 1891
mp 1832 1857 1895
subst 1033 1753 1630 1831 1896
subst 831 209 1630 1897 1147
mp 1727 1749 1898
+ 664 1636
= 0 1900
= 1900 0
+ 1 20
spec 6 20 567
+ 1 998
+ 1 1636
= 1906 5
= 1636 0
+ 1 871
= 1909 5
= 871 0
+ 20 1
add0 20
law 1913
= 871 2
spec 56 20 567
refl 862
law 1917
subst 1915 672 20 1916 1918
subst 1911 1912 20 1914 1919
refl 1004
law 1921
subst 1910 862 20 1920 1922
+ 0 871
= 1636 1924
refl 998
law 1926
subst 1925 664 1 1128 1927
subst 1908 1004 1903 1923 1928
subst 1908 1903 20 1904 1929
refl 1905
law 1931
subst 1907 998 20 1930 1932
+ 0 1636
= 1900 1934
refl 1631
law 1936
subst 1935 51 1 1021 1937
subst 1902 1905 1903 1933 1938
subst 1902 1903 20 1904 1939
subst 1901 1631 20 1940 1937
mp 1726 1899 1941
subst 1629 1632 1504 1725 1942
mp 1604 1628 1943
+ 51 1116
+ 1750 1945
+ 954 1116
= 1947 1505
+ 672 1047
+ 1635 1949
= 1950 1511
+ 51 1949
+ 1759 1952
= 1953 1516
imp 1951 1954
imp 861 1955
+ 685 1056
+ 1645 1957
= 1958 8
+ 51 1957
+ 1768 1960
= 1961 877
imp 1959 1962
imp 861 1963
all 1964
+ 700 1775
+ 1656 1966
= 1967 8
+ 51 1966
+ 1779 1969
= 1970 360
imp 1968 1971
imp 882 1972
all 1973
all 1974
+ 1787 779
= 1976 360
imp 1673 1977
imp 882 1978
all 1979
all 1980
all 1981
spec 913 954 914
spec 1982 1116 1983
spec 1975 1 1984
spec 1965 1505 1985
spec 1956 0 1986
mp 861 1987 920
= 1051 692
imp 1801 1989
imp 671 1990
= 1060 694
imp 1058 1992
imp 671 1993
all 1994
+ 55 1775
+ 898 1996
= 1997 360
imp 1814 1998
imp 699 1999
all 2000
all 2001
+ 1707 719
= 2003 360
imp 1706 2004
imp 699 2005
all 2006
all 2007
all 2008
spec 735 674 748
spec 2009 1039 2010
spec 2002 54 2011
spec 1995 674 2012
spec 1991 8 2013
mp 671 2014 754
mp 1041 2015 1829
mp 1948 1988 2016
= 8 1945
= 595 1836
imp 269 2019
imp 1835 2020
spec 965 1750 972
spec 2021 1945 2022
mp 1833 2023 1856
+ 664 1949
= 0 2025
= 2025 0
+ 1 1116
+ 1 1949
= 2029 5
= 1949 0
+ 20 1047
= 2032 28
refl 1122
law 2034
subst 2033 1039 1 1874 2035
= 1949 1878
refl 1116
law 2038
subst 2037 656 8 1011 2039
subst 2031 1122 1007 2036 2040
subst 2031 1007 8 1009 2041
refl 2028
law 2043
subst 2030 1116 8 2042 2044
+ 0 1949
= 2025 2046
refl 1945
law 2048
subst 2047 51 1 1021 2049
subst 2027 2028 1001 2045 2050
subst 2027 1001 8 1002 2051
subst 2026 1945 8 2052 2049
mp 2018 2024 2053
subst 853 1946 1506 2017 2054
subst 837 513 1506 2055 1030
mp 1603 1944 2056
subst 1503 1507 1501 1602 2057
refl 1490
law 2059
subst 1502 1490 1501 2058 2060
+ 51 1751
+ 1501 2062
+ 1500 1751
= 2064 1500
+ 1513 1756
= 2066 1513
+ 51 1756
+ 1518 2068
= 2069 1518
imp 2067 2070
imp 759 2071
+ 685 1174
+ 2073 1765
= 2074 8
+ 55 2073
+ 51 1765
+ 2076 2077
= 2078 694
imp 2075 2079
imp 759 2080
all 2081
+ 700 1184
+ 2083 1776
= 2084 8
+ 55 2083
+ 51 1776
+ 2086 2087
= 2088 360
imp 2085 2089
imp 772 2090
all 2091
all 2092
+ 1545 657
+ 714 2094
+ 2095 101
= 2096 8
+ 55 2095
+ 2098 779
= 2099 360
imp 2097 2100
imp 772 2101
all 2102
all 2103
all 2104
spec 795 1500 808
spec 2105 1751 2106
spec 2093 54 2107
spec 2082 1500 2108
spec 2072 0 2109
mp 759 2110 814
= 1166 1165
+ 1565 1802
= 2113 1565
imp 2112 2114
imp 759 2115
+ 55 1174
+ 2117 1807
= 2118 694
imp 1176 2119
imp 759 2120
all 2121
+ 1184 1775
= 2123 8
+ 55 1184
+ 2125 1815
= 2126 360
imp 2124 2127
imp 772 2128
all 2129
all 2130
+ 2094 101
= 2132 8
+ 55 2094
+ 2134 779
= 2135 360
imp 2133 2136
imp 772 2137
all 2138
all 2139
all 2140
spec 795 676 808
spec 2141 1039 2142
spec 2131 54 2143
spec 2122 676 2144
spec 2116 8 2145
mp 759 2146 814
spec 1206 20 1229
mp 759 2148 814
mp 1202 2149 1232
mp 1159 2147 2150
mp 2065 2111 2151
= 1 2062
= 1491 1501
+ 656 1513
= 1433 2155
= 1 0
+ 2155 0
= 1498 2158
imp 2157 2159
imp 2156 2160
= 1455 8
+ 1455 1
= 2163 11
imp 2157 2164
imp 2162 2165
all 2166
= 1476 8
+ 1476 20
= 2169 11
imp 269 2170
imp 2168 2171
all 2172
all 2173
spec 339 1491 567
spec 2174 1 2175
spec 2167 1501 2176
spec 2161 2062 2177
= 1433 0
+ 54 1440
+ 54 1432
= 2181 0
+ 656 673
+ 55 2183
+ 1750 2184
+ 954 2183
= 2186 1500
+ 672 686
+ 1635 2188
= 2189 1513
+ 55 2188
+ 1759 2191
= 2192 1518
imp 2190 2193
imp 671 2194
+ 685 701
+ 1645 2196
= 2197 8
+ 55 2196
+ 1768 2199
= 2200 694
imp 2198 2201
imp 671 2202
all 2203
+ 700 715
+ 1656 2205
= 2206 8
+ 55 2205
+ 1779 2208
= 2209 360
imp 2207 2210
imp 699 2211
all 2212
all 2213
spec 1794 2183 1795
spec 2214 54 2215
spec 2204 1500 2216
spec 2195 0 2217
mp 671 2218 754
= 1272 1165
+ 55 686
+ 874 2221
= 2222 1565
imp 2220 2223
imp 671 2224
+ 55 701
+ 886 2226
= 2227 694
imp 1280 2228
imp 671 2229
all 2230
+ 895 715
= 2232 8
+ 55 715
+ 898 2234
= 2235 360
imp 2233 2236
imp 699 2237
all 2238
all 2239
spec 2009 673 2010
spec 2240 54 2241
spec 2231 676 2242
spec 2225 8 2243
mp 671 2244 754
spec 1295 20 1307
mp 671 2246 754
mp 757 2247 824
mp 1267 2245 2248
mp 2187 2219 2249
= 1440 2184
= 1432 0
= 2181 1836
imp 2252 2253
imp 1835 2254
= 1454 0
+ 54 1454
= 2257 11
imp 2256 2258
imp 960 2259
all 2260
spec 970 1440 971
spec 2261 1750 2262
spec 2255 2184 2263
mp 1833 2264 1856
+ 55 1505
+ 2266 1631
+ 1505 998
= 2268 2183
+ 1511 1636
= 2270 2188
+ 55 1511
+ 2272 1640
= 2273 2191
imp 2271 2274
imp 759 2275
+ 1523 1646
= 2277 8
+ 55 1523
+ 2279 1650
= 2280 694
imp 2278 2281
imp 759 2282
all 2283
+ 1534 1658
= 2285 8
+ 55 1534
+ 2287 1662
= 2288 360
imp 2286 2289
imp 772 2290
all 2291
all 2292
+ 714 1670
+ 2294 101
= 2295 8
+ 55 2294
+ 2297 779
= 2298 360
imp 2296 2299
imp 772 2300
all 2301
all 2302
all 2303
spec 795 1505 808
spec 2304 998 2305
spec 2293 54 2306
spec 2284 2183 2307
spec 2276 0 2308
mp 759 2309 814
+ 692 875
= 2311 2221
imp 1688 2312
imp 759 2313
+ 707 887
= 2315 694
imp 885 2316
imp 759 2317
all 2318
+ 1575 1698
= 2320 360
imp 1697 2321
imp 772 2322
all 2323
all 2324
+ 55 1670
+ 2326 779
= 2327 360
imp 1706 2328
imp 772 2329
all 2330
all 2331
all 2332
spec 795 674 808
spec 2333 862 2334
spec 2325 54 2335
spec 2319 673 2336
spec 2314 8 2337
mp 759 2338 814
mp 864 2339 1723
mp 2269 2310 2340
= 1439 2266
+ 656 1511
= 1431 2343
+ 2343 0
= 1432 2345
imp 961 2346
imp 2344 2347
= 1453 8
= 1454 11
imp 1735 2350
imp 2349 2351
all 2352
= 1474 8
+ 1474 20
= 2355 11
imp 269 2356
imp 2354 2357
all 2358
all 2359
spec 339 1439 567
spec 2360 20 2361
spec 2353 2266 2362
spec 2348 1631 2363
= 1431 0
+ 1945 1630
+ 1116 954
= 2367 1505
+ 1949 1635
= 2369 1511
+ 1952 1639
= 2371 2272
imp 2370 2372
imp 671 2373
+ 1957 1645
= 2375 8
+ 1960 1649
= 2377 694
imp 2376 2378
imp 671 2379
all 2380
+ 1966 1656
= 2382 8
+ 1969 1661
= 2384 360
imp 2383 2385
imp 699 2386
all 2387
all 2388
+ 1669 1
+ 714 2390
+ 2391 101
= 2392 8
+ 51 2391
+ 2394 719
= 2395 360
imp 2393 2396
imp 699 2397
all 2398
all 2399
all 2400
spec 735 1116 748
spec 2401 954 2402
spec 2389 54 2403
spec 2381 1505 2404
spec 2374 0 2405
mp 671 2406 754
+ 1039 674
= 2408 674
+ 1047 688
= 2410 688
+ 1050 874
= 2412 692
imp 2411 2413
imp 759 2414
+ 1056 703
= 2416 8
+ 1059 886
= 2418 694
imp 2417 2419
imp 759 2420
all 2421
+ 1775 895
= 2423 8
+ 1996 898
= 2425 360
imp 2424 2426
imp 772 2427
all 2428
all 2429
+ 2390 101
= 2431 8
+ 55 2390
+ 2433 779
= 2434 360
imp 2432 2435
imp 772 2436
all 2437
all 2438
all 2439
spec 795 1039 808
spec 2440 674 2441
spec 2430 54 2442
spec 2422 674 2443
spec 2415 8 2444
mp 759 2445 814
+ 1079 761
= 2447 761
imp 671 2448
imp 861 2449
= 670 8
= 2447 877
imp 2451 2452
imp 861 2453
all 2454
= 2447 360
imp 2451 2456
imp 882 2457
all 2458
all 2459
+ 1 101
= 2461 8
+ 1079 779
= 2463 360
imp 2462 2464
imp 882 2465
all 2466
all 2467
all 2468
spec 913 1 914
spec 2469 54 2470
spec 2460 1 2471
spec 2455 54 2472
spec 2450 20 2473
mp 861 2474 920
mp 671 2475 754
mp 2409 2446 2476
mp 2368 2407 2477
= 209 1630
= 20 2025
+ 2025 0
= 1431 2481
imp 1033 2482
imp 2480 2483
= 1453 11
imp 853 2485
imp 268 2486
all 2487
= 116 8
= 122 11
imp 269 2490
imp 2489 2491
all 2492
all 2493
spec 339 8 567
spec 2494 209 2495
spec 2488 1945 2496
spec 2484 1630 2497
mp 2018 2498 2053
mp 2479 2499 1897
subst 2365 2366 2266 2478 2500
mp 2342 2364 2501
mp 1726 2502 1941
subst 2252 2267 2184 2341 2503
mp 2251 2265 2504
subst 2182 2185 1501 2250 2505
spec 341 1440 567
subst 2179 2180 1501 2506 2507
mp 2154 2178 2508
= 1 1751
= 1 977
imp 2157 2511
spec 347 1 980
spec 2512 1751 2513
= 1 1039
= 1 344
imp 2157 2516
spec 989 1 990
spec 2517 1039 2518
= 1 1
= 1 986
imp 2157 2521
spec 1850 1 1851
spec 2522 1 2523
refl 1
law 2525
mp 2520 2524 2526
mp 2515 2519 2527
mp 2510 2514 2528
mp 2153 2509 2529
subst 1499 2063 1501 2152 2530
subst 1499 1501 1490 2061 2531
mp 1496 1497 2532
intro 2533
mp 1452 1494 2534
+ 1442 0
= 2536 1431
imp 2537 83
all 2538
imp 2539 83
+ 1457 0
= 2541 1453
imp 2542 83
all 2543
imp 2544 83
+ 1453 8
= 1463 2546
imp 2547 83
all 2548
imp 2549 83
imp 1426 2550
imp 2545 2551
+ 1617 0
= 2553 1474
imp 2554 83
all 2555
imp 2556 83
+ 1619 0
+ 1474 8
= 2558 2559
imp 2560 83
all 2561
imp 2562 83
imp 97 2563
imp 2557 2564
all 2565
+ 223 350
+ 2567 0
= 2568 101
imp 2569 83
all 2570
imp 2571 83
+ 2567 20
+ 2573 0
= 2574 124
imp 2575 83
all 2576
imp 2577 83
imp 97 2578
imp 2572 2579
all 2580
all 2581
spec 133 1489 567
spec 2582 1439 2583
spec 2566 9 2584
spec 2552 20 2585
= 102 513
imp 2587 83
all 2588
imp 2589 83
= 117 8
imp 2591 83
all 2592
imp 2593 83
= 2541 124
imp 2595 83
all 2596
imp 2597 83
imp 2594 2598
imp 291 2599
= 247 116
imp 2601 83
all 2602
imp 2603 83
+ 1740 0
+ 116 8
= 2605 2606
imp 2607 83
all 2608
imp 2609 83
imp 97 2610
imp 2604 2611
all 2612
= 224 101
imp 2614 83
all 2615
imp 2616 83
= 1351 124
imp 2618 83
all 2619
imp 2620 83
imp 97 2621
imp 2617 2622
all 2623
all 2624
spec 133 173 567
spec 2625 8 2626
spec 2613 20 2627
spec 2600 209 2628
mp 219 2629 567
= 20 209
imp 961 2594
spec 99 20 567
spec 2632 209 2633
= 0 513
refl 209
law 2636
subst 2635 209 20 567 2637
mp 2631 2634 2638
mp 2590 2630 2639
mp 2540 2586 2640
mp 291 2641 567
mp 1448 2535 2642
mp 1438 1441 2643
intro 2644
mp 1422 1430 2645
intro 2646
intro 2647
gen 2648
gen 2649
gen 2650
spec 1421 116 2651
spec 1417 101 2652
spec 1407 8 2653
mp 564 2654 567
mp 514 2655 567
intro 2656
mp 512 567 567
mp 514 2657 2658
mp 560 567 2659
intro 2660
mp 568 1401 2661
intro 2662
dne 2663
intro 2664
= 569 498
imp 2666 83
all 2667
imp 2668 83
+ 1409 54
= 10 2670
imp 2671 83
all 2672
imp 2673 83
+ 2670 54
= 5 2675
imp 2676 83
all 2677
imp 2678 83
imp 2674 2679
+ 20 54
= 10 2681
imp 2682 83
all 2683
imp 2684 83
+ 2681 54
= 5 2686
imp 2687 83
all 2688
imp 2689 83
imp 2685 2690
all 2691
s 2686
+ 2693 0
= 2694 1
imp 2695 83
all 2696
imp 2697 83
imp 2698 83
+ 101 54
+ 2700 54
s 2701
+ 2702 0
= 2703 8
imp 2704 83
all 2705
imp 2706 83
imp 2707 83
= 11 2701
imp 2709 83
all 2710
imp 2711 83
imp 2708 2712
+ 8 54
+ 2714 54
spec 331 2715 567
spec 2713 1 2716
= 209 1
imp 2718 83
all 2719
imp 2720 83
spec 161 1 567
= 209 2693
imp 2723 83
all 2724
imp 2725 83
= 209 2702
imp 2727 83
all 2728
imp 2729 83
imp 2707 213
imp 2730 2731
imp 97 213
imp 436 2733
all 2734
s 2715
spec 114 54 567
spec 2735 2736 2737
spec 2732 1 2738
+ 657 8
+ 54 2740
= 2741 2736
spec 2724 2740 567
+ 657 20
+ 54 2744
= 2745 0
s 657
+ 656 2747
+ 51 2748
= 0 2693
= 2693 0
+ 54 2715
+ 54 2686
= 2753 0
+ 854 1154
+ 665 658
= 2756 2748
+ 674 676
+ 672 2747
= 2758 2759
+ 865 1160
+ 51 2759
= 2761 2762
imp 2760 2763
imp 861 2764
+ 688 1165
= 2766 8
+ 874 1168
= 2768 877
imp 2767 2769
imp 861 2770
all 2771
+ 703 1174
= 2773 8
+ 886 1177
= 2775 360
imp 2774 2776
imp 882 2777
all 2778
all 2779
spec 905 658 915
spec 2780 1 2781
spec 2772 2748 2782
spec 2765 0 2783
mp 861 2784 920
+ 54 657
= 2786 2747
+ 761 763
+ 55 2747
= 2788 2789
imp 2787 2790
imp 671 2791
= 2786 8
= 2788 694
imp 2793 2794
imp 671 2795
all 2796
= 2788 360
imp 2793 2798
imp 699 2799
all 2800
all 2801
spec 943 657 944
spec 2802 54 2803
spec 2797 2747 2804
spec 2792 8 2805
mp 671 2806 754
= 2786 0
+ 657 54
= 2809 0
s 1201
= 2811 173
refl 2811
law 2813
subst 2812 1201 657 1232 2814
addS 657 1
law 2816
subst 2810 2811 2747 2815 2817
+ 0 54
= 209 2819
spec 18 54 567
spec 2820 657 2821
subst 2808 2809 2747 2818 2822
mp 2787 2807 2823
mp 2757 2785 2824
= 2715 1154
= 2686 0
= 2753 956
imp 2827 2828
imp 955 2829
= 2701 0
+ 54 2701
= 2832 11
imp 2831 2833
imp 960 2834
all 2835
spec 970 2715 971
spec 2836 854 2837
spec 2830 1154 2838
mp 953 2839 996
+ 663 854
+ 678 865
= 2842 1160
imp 677 2843
imp 861 2844
+ 691 874
= 2846 877
imp 690 2847
imp 861 2848
all 2849
+ 706 886
= 2851 360
imp 705 2852
imp 882 2853
all 2854
all 2855
+ 718 779
= 2857 360
imp 717 2858
imp 882 2859
all 2860
all 2861
all 2862
spec 913 662 914
spec 2863 665 2864
spec 2856 1 2865
spec 2850 658 2866
spec 2845 0 2867
mp 861 2868 920
mp 669 2869 825
= 2714 663
= 2681 829
= 2686 832
imp 976 2873
imp 2872 2874
= 2700 8
= 2701 11
imp 976 2877
imp 2876 2878
all 2879
+ 116 54
= 2881 8
+ 2881 20
= 2883 11
imp 269 2884
imp 2882 2885
all 2886
all 2887
spec 339 2714 567
spec 2888 54 2889
spec 2880 663 2890
spec 2875 854 2891
= 2681 0
+ 856 854
+ 855 665
= 2895 662
+ 862 674
= 2897 673
+ 866 865
= 2899 678
imp 2898 2900
imp 861 2901
+ 871 688
= 2903 8
+ 875 874
= 2905 877
imp 2904 2906
imp 861 2907
all 2908
+ 883 703
= 2910 8
+ 887 886
= 2912 360
imp 2911 2913
imp 882 2914
all 2915
all 2916
+ 1657 101
= 2918 8
+ 1698 779
= 2920 360
imp 2919 2921
imp 882 2922
all 2923
all 2924
all 2925
spec 913 855 914
spec 2926 665 2927
spec 2917 1 2928
spec 2909 662 2929
spec 2902 0 2930
mp 861 2931 920
+ 922 761
= 2933 760
imp 671 2934
imp 759 2935
= 2933 694
imp 2451 2937
imp 759 2938
all 2939
= 2933 360
imp 2451 2941
imp 772 2942
all 2943
all 2944
+ 922 779
= 2946 360
imp 2462 2947
imp 772 2948
all 2949
all 2950
all 2951
spec 795 1 808
spec 2952 54 2953
spec 2945 54 2954
spec 2940 54 2955
spec 2936 8 2956
mp 759 2957 814
mp 671 2958 754
mp 2896 2932 2959
= 20 998
+ 998 0
= 2681 2962
imp 976 2963
imp 2961 2964
= 2700 11
imp 976 2966
imp 268 2967
all 2968
spec 2494 54 2495
spec 2969 856 2970
spec 2965 854 2971
mp 952 2972 1027
mp 953 2973 996
subst 2893 2894 663 2960 2974
mp 2871 2892 2975
mp 953 2976 996
subst 2827 2841 1154 2870 2977
mp 2826 2840 2978
subst 2754 2755 2749 2825 2979
spec 341 2715 567
subst 2751 2752 2749 2980 2981
refl 2736
law 2983
subst 2750 2736 2749 2982 2984
= 2740 1154
= 2744 0
= 2745 956
imp 2987 2988
imp 955 2989
= 1217 0
+ 54 1217
= 2992 11
imp 2991 2993
imp 960 2994
all 2995
spec 970 2740 971
spec 2996 854 2997
spec 2990 1154 2998
= 758 0
+ 51 1034
+ 854 3001
+ 51 1039
+ 865 3003
= 3004 865
imp 1041 3005
imp 861 3006
= 1803 877
imp 1049 3008
imp 861 3009
all 3010
= 1808 360
imp 1058 3012
imp 882 3013
all 3014
all 3015
spec 905 1034 915
spec 3016 1 3017
spec 3011 665 3018
spec 3007 0 3019
mp 861 3020 920
mp 1038 3021 1106
= 1 3001
= 758 956
imp 2157 3024
imp 955 3025
= 758 11
imp 2157 3027
imp 960 3028
all 3029
spec 970 1 971
spec 3030 854 3031
spec 3026 3001 3032
mp 953 3033 996
= 1 1034
spec 2512 1034 2513
spec 2517 1 2518
mp 2520 3037 2526
mp 3035 3036 3038
mp 3023 3034 3039
subst 3000 3002 854 3022 3040
spec 341 1 567
subst 976 758 854 3041 3042
mp 953 2999 3043
+ 664 657
+ 51 3045
+ 3046 856
+ 3045 855
= 3048 658
+ 343 657
+ 3050 862
= 3051 676
+ 51 3050
+ 3053 866
= 3054 1160
imp 3052 3055
imp 861 3056
+ 687 657
+ 3058 871
= 3059 8
+ 51 3058
+ 3061 875
= 3062 877
imp 3060 3063
imp 861 3064
all 3065
+ 702 657
+ 3067 883
= 3068 8
+ 51 3067
+ 3070 887
= 3071 360
imp 3069 3072
imp 882 3073
all 3074
all 3075
+ 894 657
+ 3077 101
= 3078 8
+ 51 3077
+ 3080 779
= 3081 360
imp 3079 3082
imp 882 3083
all 3084
all 3085
all 3086
spec 913 3045 914
spec 3087 855 3088
spec 3076 1 3089
spec 3066 658 3090
spec 3057 0 3091
mp 861 3092 920
+ 51 657
+ 3094 922
= 3095 763
imp 1202 3096
imp 671 3097
= 3095 694
imp 1207 3099
imp 671 3100
all 3101
= 3095 360
imp 1207 3103
imp 699 3104
all 3105
all 3106
+ 3094 719
= 3108 360
imp 1218 3109
imp 699 3110
all 3111
all 3112
all 3113
spec 735 657 748
spec 3114 1 3115
spec 3107 54 3116
spec 3102 657 3117
spec 3098 8 3118
mp 671 3119 754
mp 1202 3120 1232
mp 3049 3093 3121
= 657 3046
+ 664 3050
= 657 3124
+ 3124 0
= 2744 3126
imp 269 3127
imp 3125 3128
= 657 8
= 1217 11
imp 961 3131
imp 3130 3132
all 3133
= 2744 11
imp 269 3135
imp 3130 3136
all 3137
all 3138
spec 339 657 567
spec 3139 8 3140
spec 3134 3046 3141
spec 3129 856 3142
= 657 3045
= 657 0
= 657 977
imp 3145 3146
spec 347 657 980
spec 3147 3045 3148
= 657 657
= 657 344
imp 3145 3151
spec 989 657 990
spec 3152 657 3153
refl 657
law 3155
mp 3150 3154 3156
mp 3144 3149 3157
mp 3123 3143 3158
mp 952 3159 1027
subst 2987 3047 1154 3122 3160
mp 2986 3044 3161
subst 2746 2755 2749 2825 3162
subst 2746 2749 2736 2985 3163
mp 2742 2743 3164
intro 3165
mp 2726 2739 3166
mp 2698 3167 567
mp 2721 2722 3168
intro 3169
mp 2699 2717 3170
intro 3171
gen 3172
gen 3173
spec 2692 225 3174
spec 2680 116 3175
mp 2669 3176 567
mp 535 567 3177
mp 171 2665 3178
intro 3179
= 209 2675
imp 3181 83
all 3182
imp 3183 83
imp 2674 3184
= 209 2686
imp 3186 83
all 3187
imp 3188 83
imp 2685 3189
all 3190
+ 2686 0
= 3192 1
imp 3193 83
all 3194
imp 3195 83
imp 3196 83
+ 2701 0
= 3198 8
imp 3199 83
all 3200
imp 3201 83
imp 3202 83
= 10 2701
imp 3204 83
all 3205
imp 3206 83
imp 3203 3207
spec 221 2715 567
spec 3208 1 3209
= 209 2701
imp 3211 83
all 3212
imp 3213 83
imp 3202 213
imp 3214 3215
spec 2735 2715 2737
spec 3216 1 3217
= 1260 2715
spec 3187 513 567
= 0 2686
refl 2715
law 3222
subst 3221 2715 1154 2978 3223
mp 953 1324 3043
mp 1312 3225 1029
subst 1262 1263 1154 1311 3226
subst 1262 1154 2715 3224 3227
mp 3219 3220 3228
intro 3229
mp 3189 3218 3230
mp 3196 3231 567
mp 2721 2722 3232
intro 3233
mp 3197 3210 3234
intro 3235
gen 3236
gen 3237
spec 3191 225 3238
spec 3185 116 3239
mp 2669 3240 567
mp 503 567 3241
mp 507 3180 3242
intro 3243
mp 566 567 3244
= 116 20
= 225 0
imp 579 3247
imp 555 3248
imp 589 93
imp 555 3250
all 3251
imp 475 269
imp 110 3253
spec 194 8 567
spec 3254 0 3255
mp 97 3256 1382
spec 1428 0 1429
s 1001
+ 3259 0
= 3260 1001
imp 3261 83
all 3262
imp 3263 83
spec 161 5 567
+ 8 148
+ 3266 0
= 3267 1001
imp 3268 83
all 3269
imp 3270 83
= 3260 3266
imp 3272 83
all 3273
imp 3274 83
s 1903
+ 3276 0
+ 20 246
= 3277 3278
imp 3279 83
all 3280
imp 3281 83
+ 3278 0
= 3283 8
imp 3284 83
all 3285
imp 3286 83
= 3277 8
imp 3288 83
all 3289
imp 3290 83
imp 3287 3291
imp 3282 3292
s 2461
+ 3294 0
= 3295 20
imp 3296 83
all 3297
imp 3298 83
= 3295 8
imp 3300 83
all 3301
imp 3302 83
imp 97 3303
imp 3299 3304
all 3305
+ 0 9
s 5
spec 114 3308 567
spec 3306 3307 3309
spec 3293 5 3310
+ 3308 8
= 3312 3307
spec 3273 8 567
+ 3259 20
= 3315 0
+ 55 662
= 0 3266
= 3266 0
+ 1035 663
+ 1034 662
= 3321 662
+ 1039 673
= 3323 673
+ 1042 678
+ 55 673
= 3325 3326
imp 3324 3327
imp 759 3328
+ 1047 686
= 3330 8
+ 1050 691
= 3332 694
imp 3331 3333
imp 759 3334
all 3335
+ 1056 701
= 3337 8
+ 1059 706
= 3339 360
imp 3338 3340
imp 772 3341
all 3342
all 3343
+ 1775 101
= 3345 8
+ 1996 779
= 3347 360
imp 3346 3348
imp 772 3349
all 3350
all 3351
all 3352
spec 795 1034 808
spec 3353 662 3354
spec 3344 54 3355
spec 3336 662 3356
spec 3329 0 3357
mp 759 3358 814
+ 1079 760
= 3360 760
imp 671 3361
imp 671 3362
= 3360 694
imp 2451 3364
imp 671 3365
all 3366
= 3360 360
imp 2451 3368
imp 699 3369
all 3370
all 3371
+ 1079 719
= 3373 360
imp 2462 3374
imp 699 3375
all 3376
all 3377
all 3378
spec 735 1 748
spec 3379 54 3380
spec 3372 54 3381
spec 3367 54 3382
spec 3363 8 3383
mp 671 3384 754
mp 671 3385 754
mp 3322 3359 3386
= 8 1116
+ 1116 0
= 3266 3389
imp 837 3390
imp 3388 3391
= 3278 11
imp 1612 3393
imp 40 3394
all 3395
spec 339 0 567
spec 338 9 3397
spec 3396 1035 3398
spec 3392 663 3399
mp 1108 3400 1144
mp 828 3401 1031
subst 3319 3320 3317 3387 3402
refl 3307
law 3404
subst 3318 3307 3317 3403 3405
+ 666 856
+ 679 866
= 3408 3326
imp 864 3409
imp 759 3410
= 2311 694
imp 873 3412
imp 759 3413
all 3414
= 2315 360
imp 885 3416
imp 772 3417
all 3418
all 3419
+ 1575 779
= 3421 360
imp 897 3422
imp 772 3423
all 3424
all 3425
all 3426
spec 795 665 808
spec 3427 855 3428
spec 3420 54 3429
spec 3415 662 3430
spec 3411 0 3431
mp 759 3432 814
mp 859 3433 950
= 3308 666
= 3259 1505
+ 1505 0
= 3315 3437
imp 269 3438
imp 3436 3439
= 3276 8
+ 3276 101
= 3442 11
imp 961 3443
imp 3441 3444
all 3445
= 3294 8
+ 3294 20
= 3448 11
imp 269 3449
imp 3447 3450
all 3451
all 3452
spec 339 3308 567
spec 3453 8 3454
spec 3446 666 3455
spec 3440 856 3456
= 3259 0
+ 54 5
+ 54 1001
= 3460 0
= 5 1035
= 1001 0
= 3460 956
imp 3463 3464
imp 955 3465
= 1903 0
+ 54 1903
= 3468 11
imp 3467 3469
imp 960 3470
all 3471
spec 970 5 971
spec 3472 854 3473
spec 3466 1035 3474
mp 953 3475 996
+ 3001 1035
+ 1034 1034
= 3478 1034
+ 1039 1039
= 3480 1039
+ 3003 1042
= 3482 1042
imp 3481 3483
imp 671 3484
+ 1047 1047
= 3486 8
+ 1802 1050
= 3488 694
imp 3487 3489
imp 671 3490
all 3491
+ 1056 1056
= 3493 8
+ 1807 1059
= 3495 360
imp 3494 3496
imp 699 3497
all 3498
all 3499
+ 1815 719
= 3501 360
imp 3346 3502
imp 699 3503
all 3504
all 3505
all 3506
spec 735 1034 748
spec 3507 1034 3508
spec 3500 54 3509
spec 3492 1034 3510
spec 3485 0 3511
mp 671 3512 754
+ 1079 1079
= 3514 1079
imp 861 3515
imp 861 3516
= 860 8
= 3514 877
imp 3518 3519
imp 861 3520
all 3521
= 3514 360
imp 3518 3523
imp 882 3524
all 3525
all 3526
spec 2469 1 2470
spec 3527 1 3528
spec 3522 1 3529
spec 3517 8 3530
mp 861 3531 920
mp 861 3532 920
mp 3479 3513 3533
+ 1751 0
= 1001 3535
imp 93 3536
imp 2510 3537
= 1 8
= 1903 11
imp 269 3540
imp 3539 3541
all 3542
all 3543
spec 339 1 567
spec 3544 0 3545
spec 3543 3001 3546
spec 3538 1035 3547
mp 3023 3548 3039
mp 1108 3549 1144
subst 3463 3477 1035 3534 3550
mp 3462 3476 3551
subst 3461 1036 666 1107 3552
spec 341 5 567
subst 3458 3459 666 3553 3554
mp 3435 3457 3555
mp 952 3556 1027
subst 3316 3407 3317 3434 3557
subst 3316 3317 3307 3406 3558
mp 3313 3314 3559
intro 3560
mp 3275 3311 3561
= 28 1
imp 3563 83
all 3564
imp 3565 83
= 3283 1001
imp 3567 83
all 3568
imp 3569 83
imp 1426 3570
imp 3566 3571
+ 333 0
= 3573 1001
imp 3574 83
all 3575
imp 3576 83
imp 97 3577
imp 547 3578
all 3579
spec 133 0 567
spec 132 1 3581
spec 3580 9 3582
spec 3572 0 3583
mp 555 3584 567
mp 166 3585 567
mp 3271 3562 3586
mp 3264 3265 3587
intro 3588
mp 329 3258 3589
mp 184 3257 3590
intro 3591
intro 3592
gen 3593
gen 3594
spec 3252 116 3595
spec 3249 20 3596
mp 547 3597 567
mp 573 3598 567
mp 3246 567 3599
intro 3600
dne 3601
intro 3602
mp 573 3603 1398
mp 564 567 3604
intro 3605
imp 509 261
imp 1405 3607
imp 1408 219
imp 1414 3609
all 3610
imp 433 219
imp 106 3612
all 3613
all 3614
imp 110 83
imp 3616 310
spec 221 8 567
spec 3617 0 3618
+ 20 101
+ 3620 8
s 3621
+ 3622 0
= 3623 3621
imp 3624 83
all 3625
imp 3626 83
+ 8 20
+ 3628 0
spec 161 3629 567
+ 101 513
+ 3631 20
+ 3632 0
= 3633 3621
imp 3634 83
all 3635
imp 3636 83
= 3623 3632
imp 3638 83
all 3639
imp 3640 83
+ 101 116
+ 3642 20
s 3643
+ 3644 0
+ 116 595
+ 3646 101
= 3645 3647
imp 3648 83
all 3649
imp 3650 83
+ 3647 0
= 3652 8
imp 3653 83
all 3654
imp 3655 83
= 3645 8
imp 3657 83
all 3658
imp 3659 83
imp 3656 3660
imp 3651 3661
+ 116 225
+ 3663 101
s 3664
+ 3665 0
= 3666 20
imp 3667 83
all 3668
imp 3669 83
= 3666 8
imp 3671 83
all 3672
imp 3673 83
imp 97 3674
imp 3670 3675
all 3676
+ 20 209
+ 3678 8
s 3629
spec 114 3680 567
spec 3677 3679 3681
spec 3662 3629 3682
+ 3680 1
= 3684 3679
spec 3639 1 567
+ 3622 1
= 3687 0
= 0 3632
= 3632 0
+ 1504 1945
+ 829 1116
= 3692 2183
+ 1510 1949
= 3694 2188
+ 1515 1952
= 3696 2191
imp 3695 3697
imp 759 3698
+ 1522 1957
= 3700 8
+ 1526 1960
= 3702 694
imp 3701 3703
imp 759 3704
all 3705
+ 1533 1966
= 3707 8
+ 1537 1969
= 3709 360
imp 3708 3710
imp 772 3711
all 3712
all 3713
spec 1557 1116 1558
spec 3714 54 3715
spec 3706 2183 3716
spec 3699 0 3717
mp 759 3718 814
+ 673 1039
= 3720 673
+ 686 1047
= 3722 686
+ 691 1050
= 3724 2221
imp 3723 3725
imp 671 3726
+ 701 1056
= 3728 8
+ 706 1059
= 3730 694
imp 3729 3731
imp 671 3732
all 3733
+ 715 1775
= 3735 8
+ 718 1996
= 3737 360
imp 3736 3738
imp 699 3739
all 3740
all 3741
spec 1591 1039 1592
spec 3742 54 3743
spec 3734 673 3744
spec 3727 8 3745
mp 671 3746 754
+ 760 1079
= 3748 760
imp 759 3749
imp 759 3750
= 3748 694
imp 927 3752
imp 759 3753
all 3754
= 3748 360
imp 927 3756
imp 772 3757
all 3758
all 3759
spec 786 1 809
spec 3760 54 3761
spec 3755 54 3762
spec 3751 20 3763
mp 759 3764 814
mp 759 3765 814
mp 3721 3747 3766
mp 3693 3719 3767
= 3678 1504
= 3631 1605
= 3632 1607
imp 269 3771
imp 3770 3772
= 3646 8
= 3647 11
imp 961 3775
imp 3774 3776
all 3777
+ 225 613
= 3779 8
+ 3779 20
= 3781 11
imp 269 3782
imp 3780 3783
all 3784
all 3785
spec 339 3678 567
spec 3786 8 3787
spec 3778 1504 3788
spec 3773 1945 3789
= 3631 0
+ 1631 1630
+ 998 954
= 3793 829
+ 1636 1635
= 3795 1510
+ 1640 1639
= 3797 1515
imp 3796 3798
imp 671 3799
+ 1646 1645
= 3801 8
+ 1650 1649
= 3803 694
imp 3802 3804
imp 671 3805
all 3806
+ 1658 1656
= 3808 8
+ 1662 1661
= 3810 360
imp 3809 3811
imp 699 3812
all 3813
all 3814
+ 1545 1
+ 894 3816
+ 3817 101
= 3818 8
+ 51 3817
+ 3820 719
= 3821 360
imp 3819 3822
imp 699 3823
all 3824
all 3825
all 3826
spec 735 998 748
spec 3827 954 3828
spec 3815 54 3829
spec 3807 829 3830
spec 3800 0 3831
mp 671 3832 754
= 2903 686
= 2905 691
imp 3834 3835
imp 861 3836
= 2912 877
imp 2911 3838
imp 861 3839
all 3840
+ 1657 895
= 3842 8
+ 1698 898
= 3844 360
imp 3843 3845
imp 882 3846
all 3847
all 3848
+ 3816 101
= 3850 8
+ 51 3816
+ 3852 779
= 3853 360
imp 3851 3854
imp 882 3855
all 3856
all 3857
all 3858
spec 913 862 914
spec 3859 674 3860
spec 3849 1 3861
spec 3841 673 3862
spec 3837 8 3863
mp 861 3864 920
spec 2936 20 2956
mp 759 3866 814
mp 671 3867 754
mp 2898 3865 3868
mp 3794 3833 3869
= 101 1900
+ 1900 0
= 3631 3872
imp 1033 3873
imp 3871 3874
= 3646 11
imp 853 3876
imp 2489 3877
all 3878
= 225 8
+ 225 20
= 3881 11
imp 269 3882
imp 3880 3883
all 3884
all 3885
spec 339 20 567
spec 3886 209 3887
spec 3879 1631 3888
spec 3875 1630 3889
mp 1726 3890 1941
mp 2479 3891 1897
subst 3791 3792 1504 3870 3892
mp 3769 3790 3893
mp 2018 3894 2053
subst 3690 3691 2184 3768 3895
refl 3679
law 3897
subst 3689 3679 2184 3896 3898
+ 2184 2062
+ 2183 1751
= 3901 2183
+ 2188 1756
= 3903 2188
+ 2191 2068
= 3905 2191
imp 3904 3906
imp 759 3907
+ 2196 1765
= 3909 8
+ 2199 2077
= 3911 694
imp 3910 3912
imp 759 3913
all 3914
+ 2205 1776
= 3916 8
+ 2208 2087
= 3918 360
imp 3917 3919
imp 772 3920
all 3921
all 3922
+ 714 1546
+ 3924 101
= 3925 8
+ 55 3924
+ 3927 779
= 3928 360
imp 3926 3929
imp 772 3930
all 3931
all 3932
all 3933
spec 795 2183 808
spec 3934 1751 3935
spec 3923 54 3936
spec 3915 2183 3937
spec 3908 0 3938
mp 759 3939 814
+ 2221 1802
= 3941 2221
imp 3723 3942
imp 759 3943
+ 2226 1807
= 3945 694
imp 3729 3946
imp 759 3947
all 3948
+ 2234 1815
= 3950 360
imp 3736 3951
imp 772 3952
all 3953
all 3954
+ 55 1546
+ 3956 779
= 3957 360
imp 1583 3958
imp 772 3959
all 3960
all 3961
all 3962
spec 795 673 808
spec 3963 1039 3964
spec 3955 54 3965
spec 3949 673 3966
spec 3944 8 3967
mp 759 3968 814
mp 3721 3969 3766
mp 3902 3940 3970
= 3680 2184
+ 656 2188
= 3622 3973
+ 3973 0
= 3687 3975
imp 2157 3976
imp 3974 3977
= 3644 8
+ 3644 1
= 3980 11
imp 2157 3981
imp 3979 3982
all 3983
= 3665 8
+ 3665 20
= 3986 11
imp 269 3987
imp 3985 3988
all 3989
all 3990
spec 339 3680 567
spec 3991 1 3992
spec 3984 2184 3993
spec 3978 2062 3994
= 3622 0
+ 54 3629
+ 54 3621
= 3998 0
+ 656 862
+ 55 4000
+ 1750 4001
+ 954 4000
= 4003 2183
+ 672 871
+ 1635 4005
= 4006 2188
+ 55 4005
+ 1759 4008
= 4009 2191
imp 4007 4010
imp 671 4011
+ 685 883
+ 1645 4013
= 4014 8
+ 55 4013
+ 1768 4016
= 4017 694
imp 4015 4018
imp 671 4019
all 4020
+ 700 1657
+ 1656 4022
= 4023 8
+ 55 4022
+ 1779 4025
= 4026 360
imp 4024 4027
imp 699 4028
all 4029
all 4030
spec 1794 4000 1795
spec 4031 54 4032
spec 4021 2183 4033
spec 4012 0 4034
mp 671 4035 754
+ 55 871
+ 874 4037
= 4038 2221
imp 1688 4039
imp 671 4040
+ 55 883
+ 886 4042
= 4043 694
imp 885 4044
imp 671 4045
all 4046
+ 55 1657
+ 898 4048
= 4049 360
imp 1697 4050
imp 699 4051
all 4052
all 4053
spec 2009 862 2010
spec 4054 54 4055
spec 4047 673 4056
spec 4041 8 4057
mp 671 4058 754
mp 864 4059 1723
mp 4004 4036 4060
= 3629 4001
= 3621 0
= 3998 1836
imp 4063 4064
imp 1835 4065
= 3643 0
+ 54 3643
= 4068 11
imp 4067 4069
imp 960 4070
all 4071
spec 970 3629 971
spec 4072 1750 4073
spec 4066 4001 4074
mp 1833 4075 1856
+ 51 4000
+ 4077 1752
+ 4000 1751
= 4079 4000
+ 4005 1756
= 4081 4005
+ 51 4005
+ 4083 1760
= 4084 4008
imp 4082 4085
imp 671 4086
+ 4013 1765
= 4088 8
+ 51 4013
+ 4090 1769
= 4091 694
imp 4089 4092
imp 671 4093
all 4094
+ 4022 1776
= 4096 8
+ 51 4022
+ 4098 1780
= 4099 360
imp 4097 4100
imp 699 4101
all 4102
all 4103
+ 714 3816
+ 4105 101
= 4106 8
+ 51 4105
+ 4108 719
= 4109 360
imp 4107 4110
imp 699 4111
all 4112
all 4113
all 4114
spec 735 4000 748
spec 4115 1751 4116
spec 4104 54 4117
spec 4095 4000 4118
spec 4087 0 4119
mp 671 4120 754
+ 862 1039
= 4122 862
+ 871 1047
= 4124 871
+ 4037 1802
= 4126 4037
imp 4125 4127
imp 759 4128
+ 883 1056
= 4130 8
+ 4042 1807
= 4132 694
imp 4131 4133
imp 759 4134
all 4135
+ 1657 1775
= 4137 8
+ 4048 1815
= 4139 360
imp 4138 4140
imp 772 4141
all 4142
all 4143
+ 55 3816
+ 4145 779
= 4146 360
imp 3851 4147
imp 772 4148
all 4149
all 4150
all 4151
spec 795 862 808
spec 4152 1039 4153
spec 4144 54 4154
spec 4136 862 4155
spec 4129 8 4156
mp 759 4157 814
+ 922 1079
= 4159 922
imp 861 4160
imp 759 4161
= 4159 694
imp 3518 4163
imp 759 4164
all 4165
= 4159 360
imp 3518 4167
imp 772 4168
all 4169
all 4170
spec 2952 1 2953
spec 4171 54 4172
spec 4166 1 4173
spec 4162 20 4174
mp 759 4175 814
mp 861 4176 920
mp 4123 4158 4177
mp 4080 4121 4178
= 3628 4077
+ 664 4005
= 3620 4181
+ 4181 0
= 3621 4183
imp 93 4184
imp 4182 4185
= 3642 8
= 3643 11
imp 269 4188
imp 4187 4189
all 4190
= 3663 8
+ 3663 20
= 4193 11
imp 269 4194
imp 4192 4195
all 4196
all 4197
spec 339 3628 567
spec 4198 0 4199
spec 4191 4077 4200
spec 4186 1752 4201
= 3620 0
+ 1945 1631
+ 1116 998
= 4205 4000
+ 1949 1636
= 4207 4005
+ 1952 1640
= 4209 4083
imp 4208 4210
imp 861 4211
+ 1957 1646
= 4213 8
+ 1960 1650
= 4215 877
imp 4214 4216
imp 861 4217
all 4218
+ 1966 1658
= 4220 8
+ 1969 1662
= 4222 360
imp 4221 4223
imp 882 4224
all 4225
all 4226
+ 2394 779
= 4228 360
imp 2393 4229
imp 882 4230
all 4231
all 4232
all 4233
spec 913 1116 914
spec 4234 998 4235
spec 4227 1 4236
spec 4219 4000 4237
spec 4212 0 4238
mp 861 4239 920
+ 1039 862
= 4241 862
+ 1047 871
= 4243 871
+ 1050 875
= 4245 4037
imp 4244 4246
imp 759 4247
+ 1056 883
= 4249 8
+ 1059 887
= 4251 694
imp 4250 4252
imp 759 4253
all 4254
+ 1775 1657
= 4256 8
+ 1996 1698
= 4258 360
imp 4257 4259
imp 772 4260
all 4261
all 4262
spec 2440 862 2441
spec 4263 54 4264
spec 4255 862 4265
spec 4248 8 4266
mp 759 4267 814
+ 1079 922
= 4269 922
imp 861 4270
imp 671 4271
= 4269 694
imp 3518 4273
imp 671 4274
all 4275
= 4269 360
imp 3518 4277
imp 699 4278
all 4279
all 4280
spec 3379 1 3380
spec 4281 54 4282
spec 4276 1 4283
spec 4272 20 4284
mp 671 4285 754
mp 861 4286 920
mp 4242 4268 4287
mp 4206 4240 4288
= 3620 2481
imp 961 4290
imp 2480 4291
= 3642 11
imp 1735 4293
imp 268 4294
all 4295
spec 2494 20 2495
spec 4296 1945 4297
spec 4292 1631 4298
mp 2018 4299 2053
mp 1726 4300 1941
subst 4203 4204 4077 4289 4301
mp 4180 4202 4302
mp 1832 4303 1895
subst 4063 4078 4001 4179 4304
mp 4062 4076 4305
subst 3999 4002 2184 4061 4306
spec 341 3629 567
subst 3996 3997 2184 4307 4308
mp 3972 3995 4309
mp 2153 4310 2529
subst 3688 3900 2184 3971 4311
subst 3688 2184 3679 3899 4312
mp 3685 3686 4313
intro 4314
mp 3641 3683 4315
+ 3631 0
= 4317 3620
imp 4318 83
all 4319
imp 4320 83
+ 3646 0
= 4322 3642
imp 4323 83
all 4324
imp 4325 83
+ 3642 8
= 3652 4327
imp 4328 83
all 4329
imp 4330 83
imp 110 4331
imp 4326 4332
+ 3779 0
= 4334 3663
imp 4335 83
all 4336
imp 4337 83
+ 3781 0
+ 3663 8
= 4339 4340
imp 4341 83
all 4342
imp 4343 83
imp 97 4344
imp 4338 4345
all 4346
+ 350 632
+ 4348 0
= 4349 101
imp 4350 83
all 4351
imp 4352 83
+ 4348 20
+ 4354 0
= 4355 124
imp 4356 83
all 4357
imp 4358 83
imp 97 4359
imp 4353 4360
all 4361
all 4362
spec 133 3678 567
spec 4363 3628 4364
spec 4347 8 4365
spec 4333 0 4366
+ 513 0
= 4368 101
imp 4369 83
all 4370
imp 4371 83
+ 595 0
= 4373 8
imp 4374 83
all 4375
imp 4376 83
= 4322 124
imp 4378 83
all 4379
imp 4380 83
imp 4377 4381
imp 121 4382
+ 3881 0
= 4384 2606
imp 4385 83
all 4386
imp 4387 83
imp 97 4388
imp 560 4389
all 4390
= 580 101
imp 4392 83
all 4393
imp 4394 83
+ 350 20
+ 4396 0
= 4397 124
imp 4398 83
all 4399
imp 4400 83
imp 97 4401
imp 4395 4402
all 4403
all 4404
spec 133 20 567
spec 4405 8 4406
spec 4391 209 4407
spec 4383 20 4408
mp 106 4409 567
imp 1033 4377
spec 99 209 567
spec 4411 20 4412
mp 433 4413 567
mp 4372 4410 4414
mp 4321 4367 4415
mp 97 4416 567
mp 3637 4316 4417
mp 3627 3630 4418
intro 4419
mp 180 3619 4420
intro 4421
intro 4422
gen 4423
gen 4424
gen 4425
spec 3615 116 4426
spec 3611 101 4427
spec 3608 8 4428
mp 560 4429 567
mp 514 4430 567
intro 4431
mp 514 4432 2658
mp 564 567 4433
intro 4434
mp 568 3606 4435
intro 4436
dne 4437
intro 4438
mp 171 4439 3178
intro 4440
mp 507 4441 3242
intro 4442
mp 565 3245 4443
intro 4444
intro 4445
= 528 1
imp 4447 2520
* 499 0
+ 4449 1
= 4450 1
imp 4451 83
all 4452
imp 4453 83
imp 4454 83
imp 503 4455
imp 4456 83
imp 503 4457
imp 4458 83
imp 4448 4459
imp 4460 83
imp 4447 281
+ 4449 101
= 4463 1
imp 4464 83
all 4465
imp 4466 83
imp 4467 83
imp 507 4468
imp 4469 83
imp 503 4470
imp 4471 83
imp 4462 4472
imp 4473 83
= 499 1
= 101 1
imp 4475 4476
= 224 2675
imp 4478 83
all 4479
imp 4480 83
* 2675 0
+ 4482 116
= 4483 1
imp 4484 83
all 4485
imp 4486 83
imp 4487 83
imp 4481 4488
imp 4489 83
imp 3184 4490
imp 4491 83
imp 4477 4492
imp 4493 83
imp 4475 171
= 10 2675
imp 4496 83
all 4497
imp 4498 83
+ 4482 8
= 4500 1
imp 4501 83
all 4502
imp 4503 83
imp 4504 83
imp 4499 4505
imp 4506 83
imp 3184 4507
imp 4508 83
imp 4495 4509
imp 4510 83
imp 4511 961
imp 4494 4512
= 2675 1
imp 4514 408
v n8
+ 4516 54
+ 4517 54
= 209 4518
imp 4519 83
all 4520
imp 4521 83
= 149 4518
imp 4523 83
all 4524
imp 4525 83
* 4518 0
+ 4527 20
= 4528 1
imp 4529 83
all 4530
imp 4531 83
imp 4532 83
imp 4526 4533
imp 4534 83
imp 4522 4535
imp 4536 83
imp 4515 4537
imp 4538 83
imp 4514 171
= 10 4518
imp 4541 83
all 4542
imp 4543 83
+ 4527 8
= 4545 1
imp 4546 83
all 4547
imp 4548 83
imp 4549 83
imp 4544 4550
imp 4551 83
imp 4522 4552
imp 4553 83
imp 4540 4554
imp 4555 83
imp 4556 93
imp 4539 4557
all 4558
= 293 1
imp 4560 83
all 4561
imp 4562 83
imp 4563 83
imp 291 4564
imp 4565 83
imp 287 4566
imp 4567 83
imp 409 4568
imp 4569 83
imp 281 171
= 311 1
imp 4572 83
all 4573
imp 4574 83
imp 4575 83
imp 310 4576
imp 4577 83
imp 287 4578
imp 4579 83
imp 4571 4580
imp 4581 83
imp 4582 93
imp 4570 4583
all 4584
all 4585
spec 327 1 567
spec 4586 528 4587
spec 4559 20 4588
spec 4513 1 4589
mp 4474 4590 567
intro 2526
mp 4448 567 4592
mp 503 567 567
* 528 1
+ 4595 1
= 4596 1
spec 4452 1 567
* 499 1
+ 4599 1
= 4600 0
= 4600 2
= 4599 0
+ 54 796
* 4604 1
mul0 4604
law 4606
* 0 1
= 4599 4608
= 499 0
+ 796 54
+ 54 350
+ 4612 54
= 4613 0
+ 54 527
+ 54 498
= 4616 209
+ 0 350
= 580 4618
spec 18 225 567
spec 4619 54 4620
refl 4615
law 4622
subst 4617 527 796 4621 4623
+ 4612 0
+ 54 580
= 4625 4626
+ 54 11
= 4368 4628
all 4629
spec 26 54 567
spec 4630 225 4631
spec 4627 54 4632
subst 4614 4615 4604 4624 4633
= 499 2819
refl 528
law 4636
subst 4635 527 796 4621 4637
subst 4610 4611 4604 4634 4638
refl 4595
law 4640
subst 4609 528 4604 4639 4641
subst 4603 4605 1 4607 4642
refl 4596
law 4644
subst 4602 4595 1 4643 4645
subst 4601 860 1 1126 4646
mp 4597 4598 4647
intro 4648
mp 4454 4594 4649
intro 4650
intro 4651
mp 4458 4593 4652
intro 4653
mp 4461 4591 4654
intro 4655
mp 556 4446 4656
intro 4657
imp 4511 171
spec 496 528 567
spec 4659 20 4660
mp 4474 4661 567
mp 281 4658 4662
intro 4663
imp 536 83
imp 531 4665
imp 4666 83
+ 2675 0
= 4668 1
imp 4669 83
all 4670
imp 4671 83
imp 4672 523
imp 2679 171
imp 4674 83
imp 4673 4675
imp 4676 83
imp 4677 555
imp 3566 552
= 5 20
imp 4680 83
all 4681
imp 4682 83
imp 4683 171
imp 4684 83
imp 4679 4685
imp 4686 83
imp 4687 555
all 4688
spec 482 1 567
spec 4689 528 4690
spec 4678 0 4691
mp 4667 4692 567
mp 555 4664 4693
intro 4694
imp 521 83
imp 515 4696
imp 4697 83
imp 1408 83
all 4699
imp 4700 83
imp 4701 509
= 580 54
imp 4703 83
all 4704
imp 4705 83
imp 4706 171
imp 4707 83
imp 4702 4708
imp 4709 83
= 11 350
imp 4711 83
all 4712
imp 4713 83
imp 4710 4714
= 28 1409
imp 4716 83
all 4717
imp 4718 83
imp 4719 4711
imp 1414 171
imp 4721 83
imp 4720 4722
imp 4723 83
= 11 1409
imp 4725 83
all 4726
imp 4727 83
imp 4724 4728
all 4729
spec 482 116 567
spec 4730 54 4731
spec 4715 8 4732
mp 4698 4733 567
mp 551 4695 4734
intro 4735
imp 4511 555
imp 494 555
all 4738
spec 478 1 567
spec 4739 528 4740
spec 4737 20 4741
mp 4474 4742 567
mp 547 4736 4743
intro 4744
imp 4447 171
= 10 499
imp 4747 83
all 4748
imp 4749 83
+ 4449 8
= 4751 1
imp 4752 83
all 4753
imp 4754 83
imp 4755 83
imp 4750 4756
imp 4757 83
imp 503 4758
imp 4759 83
imp 4746 4760
imp 4761 83
spec 4513 0 4589
mp 4474 4763 567
imp 523 171
+ 2715 0
= 4766 1
imp 4767 171
all 4768
spec 194 0 567
spec 193 1 4770
imp 1390 555
spec 331 1 567
spec 4772 0 4773
+ 2686 8
+ 4775 0
= 4776 1
imp 4777 83
all 4778
imp 4779 83
= 209 4775
imp 4781 83
all 4782
imp 4783 83
+ 2701 20
= 209 4785
imp 4786 83
all 4787
imp 4788 83
+ 4785 0
= 4790 8
imp 4791 83
all 4792
imp 4793 83
imp 4794 213
imp 4789 4795
spec 2735 4766 2737
spec 4796 1 4797
+ 209 8
+ 54 4799
= 4800 4766
spec 4782 4799 567
+ 513 20
+ 54 4803
= 4804 0
= 0 4775
= 4775 0
= 2686 1236
= 4775 1238
imp 93 4809
imp 4808 4810
= 2701 8
= 4785 11
imp 269 4813
imp 4812 4814
all 4815
+ 2881 54
= 4817 8
+ 4817 20
= 4819 11
imp 269 4820
imp 4818 4821
all 4822
all 4823
spec 339 2715 567
spec 4824 0 4825
spec 4816 1154 4826
spec 4811 1035 4827
mp 2826 4828 2978
mp 1108 4829 1144
subst 4807 1155 659 1234 4830
refl 4766
law 4832
subst 4806 4766 659 4831 4833
+ 854 3317
+ 865 3326
= 4836 681
imp 1267 4837
imp 671 4838
= 2222 694
imp 1273 4840
imp 671 4841
all 4842
= 2227 360
imp 1280 4844
imp 699 4845
all 4846
all 4847
spec 1072 662 1073
spec 4848 54 4849
spec 4843 658 4850
spec 4839 0 4851
mp 671 4852 754
mp 1265 4853 1310
= 4799 3317
= 4803 0
= 4804 956
imp 4856 4857
imp 955 4858
+ 595 101
= 4860 0
+ 54 4860
= 4862 11
imp 4861 4863
imp 960 4864
all 4865
spec 970 4799 971
spec 4866 854 4867
spec 4859 3317 4868
mp 953 4869 3043
= 209 666
= 513 1505
= 4803 3437
imp 269 4873
imp 4872 4874
= 595 8
= 4860 11
imp 961 4877
imp 4876 4878
all 4879
+ 613 20
= 4881 11
imp 269 4882
imp 778 4883
all 4884
all 4885
spec 339 209 567
spec 4886 8 4887
spec 4880 666 4888
spec 4875 856 4889
mp 4871 4890 1146
mp 952 4891 1027
subst 4856 3407 3317 3434 4892
mp 4855 4870 4893
subst 4805 4835 659 4854 4894
subst 4805 659 4766 4834 4895
mp 4801 4802 4896
intro 4897
mp 4784 4798 4898
imp 4807 4794
spec 99 4766 567
spec 4900 1 4901
mp 4767 4902 567
mp 4780 4899 4903
mp 2721 2722 4904
intro 4905
mp 1390 4774 4906
mp 555 4771 4907
= 10 1
imp 4909 83
all 4910
imp 4911 83
imp 4912 83
spec 330 1 593
mp 4913 4914 4906
mp 91 4908 4915
intro 4916
gen 4917
gen 4918
spec 4769 225 4919
spec 4765 0 4920
mp 530 4921 567
intro 4922
mp 4746 567 4923
imp 523 4499
= 10 2686
imp 4926 83
all 4927
imp 4928 83
imp 4767 4929
all 4930
= 3192 8
imp 4932 83
all 4933
imp 4934 83
imp 4935 83
spec 3208 0 3209
mp 4936 4937 4906
intro 4938
gen 4939
gen 4940
spec 4931 225 4941
spec 4925 0 4942
mp 530 4943 567
mp 4750 567 4944
* 528 54
+ 4946 0
= 4947 1
spec 4753 54 567
* 499 54
+ 4950 0
= 4951 1
imp 523 4952
* 2715 54
+ 4954 0
= 4955 1
imp 4767 4956
all 4957
* 2686 54
+ 4959 8
= 5 4960
imp 4961 83
all 4962
imp 4963 83
+ 4960 0
= 4965 1
imp 4966 83
all 4967
imp 4968 83
* 2701 54
+ 4970 20
+ 4971 0
= 4972 8
imp 4973 83
all 4974
imp 4975 83
= 11 4971
imp 4977 83
all 4978
imp 4979 83
= 4960 0
imp 4980 4981
imp 4976 4982
spec 194 4955 567
spec 4983 1 4984
= 209 4960
imp 4986 83
all 4987
imp 4988 83
imp 4989 83
spec 4772 4955 4773
mp 4990 4991 4906
mp 4969 4985 4992
s 4960
+ 4994 0
= 4995 1
imp 4996 83
all 4997
imp 4998 83
imp 4999 83
s 4971
+ 5001 0
= 5002 8
imp 5003 83
all 5004
imp 5005 83
imp 5006 83
imp 5007 4980
spec 331 4955 567
spec 5008 1 5009
mp 5000 5010 4906
mp 4964 4993 5011
intro 5012
gen 5013
gen 5014
spec 4958 225 5015
spec 4953 0 5016
mp 530 5017 567
mp 4948 4949 5018
intro 5019
mp 4755 4945 5020
intro 5021
intro 5022
mp 4759 4924 5023
intro 5024
mp 4762 4764 5025
intro 5026
imp 4677 4673
imp 4687 4679
all 5029
spec 207 1 567
spec 5030 528 5031
spec 5028 0 5032
mp 4667 5033 567
mp 526 5034 567
mp 530 5027 5035
intro 5036
intro 5037
mp 543 4745 5038
intro 5039
mp 536 567 567
intro 5041
intro 5042
mp 4666 567 5043
intro 5044
dne 5045
mp 536 5040 5046
intro 5047
mp 531 567 567
intro 5049
intro 5050
mp 4666 567 5051
intro 5052
dne 5053
mp 531 5048 5054
intro 5055
mp 521 567 567
intro 5057
intro 5058
mp 4697 567 5059
intro 5060
dne 5061
mp 521 5056 5062
intro 5063
mp 515 567 567
intro 5065
intro 5066
mp 4697 567 5067
intro 5068
dne 5069
mp 515 5064 5070
intro 5071
mp 4471 567 567
intro 5073
intro 5074
mp 4473 567 5075
intro 5076
dne 5077
mp 503 5078 567
mp 507 567 567
intro 5080
intro 5081
mp 4469 5079 5082
intro 5083
dne 5084
intro 5085
mp 508 5072 5086
intro 5087
intro 5088
intro 5089
intro 5090
intro 5091
intro 5092
gen 5093
gen 5094
gen 5095
gen 5096
gen 5097
gen 5098
intro 5099
imp 408 2520
+ 70 1
= 5102 1
imp 5103 83
all 5104
imp 5105 83
imp 5106 83
imp 436 5107
imp 5108 83
imp 436 5109
imp 5110 83
imp 5101 5111
imp 5112 83
imp 4476 408
= 209 116
imp 5115 83
all 5116
imp 5117 83
* 116 0
+ 5119 20
= 5120 1
imp 5121 83
all 5122
imp 5123 83
imp 5124 83
imp 564 5125
imp 5126 83
imp 5118 5127
imp 5128 83
imp 5114 5129
imp 5130 83
imp 4476 171
+ 5119 8
= 5133 1
imp 5134 83
all 5135
imp 5136 83
imp 5137 83
imp 413 5138
imp 5139 83
imp 5118 5140
imp 5141 83
imp 5132 5142
imp 5143 83
imp 5144 93
imp 5131 5145
all 5146
spec 4586 8 4587
spec 5147 0 5148
spec 4584 1 5149
mp 494 5150 567
mp 5101 567 4592
mp 436 567 567
* 8 1
+ 5154 1
= 5155 1
spec 5104 1 567
* 20 1
+ 5158 1
= 5159 0
= 5159 2
mul0 8
law 5162
refl 5155
law 5164
subst 5161 5154 1 5163 5165
subst 5160 860 1 1126 5166
mp 5156 5157 5167
intro 5168
mp 5106 5153 5169
intro 5170
intro 5171
mp 5110 5152 5172
intro 5173
mp 5113 5151 5174
intro 5175
gen 5176
gen 5177
mp 497 5100 5178
intro 5179
imp 106 83
= 16 20
spec 473 8 567
= 3628 0
mp 200 567 567
intro 5185
intro 5186
mp 203 567 5187
intro 5188
dne 5189
imp 2594 83
= 11 116
imp 5192 83
all 5193
imp 5194 83
imp 5191 5195
spec 186 20 567
spec 5196 8 5197
mp 5181 5198 567
mp 199 5190 5199
spec 18 0 567
spec 17 8 5201
subst 5184 11 20 5200 5202
mp 5182 5183 5203
intro 5204
mp 475 567 5205
intro 5206
= 0 8
mp 201 567 567
intro 5209
intro 5210
mp 203 567 5211
intro 5212
dne 5213
mp 106 5214 567
refl 0
law 5216
subst 5208 0 1 5215 5217
spec 91 20 567
subst 5195 1 0 5218 5219
mp 475 567 5220
intro 5221
mp 5181 5207 5222
intro 5223
dne 5224
intro 5225
gen 5226
gen 5227
gen 5228
mp 483 5180 5229
intro 5230
+ 137 0
= 5232 116
imp 5233 83
imp 413 5234
imp 5235 83
imp 5236 83
all 5237
imp 5238 83
imp 287 5239
imp 5240 83
imp 4571 5241
imp 5242 83
imp 5243 83
all 5244
= 394 225
imp 5246 83
imp 310 5247
imp 5248 83
imp 5249 83
all 5250
imp 5251 83
imp 436 5252
imp 5253 83
imp 432 5254
imp 5255 83
imp 5256 83
all 5257
imp 5258 83
spec 444 20 567
spec 5259 8 5260
= 28 116
imp 5262 83
all 5263
imp 5264 83
+ 8 70
= 5266 101
spec 5263 70 567
+ 20 137
= 5269 0
= 136 225
imp 5271 83
imp 261 5272
imp 5273 83
imp 5274 83
all 5275
imp 5276 83
imp 5118 5277
imp 5278 83
imp 5114 5279
imp 5280 83
= 0 116
imp 4476 5282
= 5133 225
imp 5284 83
all 5285
imp 5286 83
imp 5287 83
imp 413 5288
imp 5289 83
imp 5118 5290
imp 5291 83
imp 5283 5292
imp 5293 83
imp 5294 5233
imp 5281 5295
= 116 1
imp 5297 408
= 10 350
imp 5299 83
all 5300
imp 5301 83
* 225 20
+ 5303 0
= 5304 350
imp 5305 83
imp 5302 5306
imp 5307 83
imp 5308 83
all 5309
imp 5310 83
imp 512 5311
imp 5312 83
imp 5298 5313
imp 5314 83
= 0 225
imp 5297 5316
+ 357 8
= 5318 350
imp 5319 83
all 5320
imp 5321 83
imp 5322 83
imp 261 5323
imp 5324 83
imp 512 5325
imp 5326 83
imp 5317 5327
imp 5328 83
imp 5329 264
imp 5315 5330
all 5331
= 415 1409
imp 5333 83
imp 413 5334
imp 5335 83
imp 5336 83
all 5337
imp 5338 83
imp 287 5339
imp 5340 83
imp 409 5341
imp 5342 83
= 0 350
imp 281 5344
= 311 1409
imp 5346 83
all 5347
imp 5348 83
imp 5349 83
imp 310 5350
imp 5351 83
imp 287 5352
imp 5353 83
imp 5345 5354
imp 5355 83
= 394 350
imp 5356 5357
imp 5343 5358
all 5359
all 5360
spec 457 101 567
spec 5361 20 5362
spec 5332 0 5363
spec 5296 8 5364
mp 5243 5365 567
mp 304 5366 567
* 0 20
+ 5368 8
+ 137 20
= 0 5370
= 5370 45
* 0 101
= 292 5373
spec 66 20 567
spec 5374 0 5375
refl 360
law 5377
subst 5372 70 5368 5376 5378
subst 5371 360 5369 5379 5378
+ 8 5368
= 28 45
spec 18 8 567
spec 5382 5368 5383
= 5269 28
refl 5266
law 5386
subst 5385 70 5368 5376 5387
subst 5270 5381 5369 5384 5388
subst 5270 5369 360 5380 5389
subst 5270 360 101 5367 5390
mp 5267 5268 5391
intro 5392
mp 5265 567 5393
intro 5394
gen 5395
mp 5245 5261 5396
intro 5397
dne 5398
intro 5399
gen 5400
gen 5401
gen 5402
mp 479 5231 5403
intro 5404
imp 281 83
imp 4476 281
+ 252 0
= 5408 225
imp 5409 83
imp 261 5410
imp 5411 83
imp 5412 83
all 5413
imp 5414 83
imp 5118 5415
imp 5416 83
imp 5407 5417
imp 5418 83
imp 5294 419
imp 5419 5420
imp 5118 5421
imp 5329 267
imp 5315 5423
imp 512 5424
all 5425
imp 5357 83
imp 310 5427
imp 5428 83
imp 5356 5429
imp 5343 5430
imp 287 5431
all 5432
all 5433
spec 451 101 567
spec 5434 20 5435
spec 5426 8 5436
spec 5422 0 5437
= 1 20
imp 5439 83
= 5 101
imp 5441 83
all 5442
imp 5443 83
imp 2157 83
imp 5445 213
imp 91 5446
spec 190 1 567
spec 5447 20 5448
mp 5444 5449 5219
subst 171 1 20 567 2526
mp 281 567 5451
intro 5452
mp 5440 5450 5453
mp 287 5438 5454
mp 426 5455 567
mp 322 5456 567
mp 395 567 567
intro 5458
intro 5459
mp 397 5457 5460
intro 5461
dne 5462
mp 395 567 5463
intro 5464
+ 414 8
= 5466 0
mp 306 567 567
intro 5468
intro 5469
mp 321 567 5470
intro 5471
dne 5472
mp 281 5473 567
spec 6 0 567
= 5466 16
= 414 0
= 414 5368
refl 69
law 5479
subst 5478 20 1 567 5480
subst 5477 664 1 1128 5481
refl 394
law 5483
subst 5476 69 1 5482 5484
subst 5467 5 0 5475 5485
subst 5467 0 101 5474 5486
mp 395 567 5487
intro 5488
mp 5406 5465 5489
intro 5490
dne 5491
intro 5492
intro 5493
gen 5494
gen 5495
gen 5496
gen 5497
mp 458 5405 5498
intro 5499
mp 423 567 567
intro 5501
intro 5502
mp 425 567 5503
intro 5504
dne 5505
mp 287 5506 567
= 5466 116
imp 5508 83
imp 564 5509
imp 5510 83
= 5120 225
imp 5512 83
all 5513
imp 5514 83
imp 5515 83
imp 564 5516
imp 5517 83
imp 251 5513
imp 5519 83
* 225 116
+ 5521 0
= 5522 350
imp 5523 83
imp 5302 5524
imp 5525 83
= 8 20
imp 5527 83
imp 961 5528
= 149 225
imp 5530 83
all 5531
imp 5532 83
+ 252 8
= 5534 225
imp 5535 83
imp 5533 5536
imp 5537 83
= 247 350
imp 5539 83
all 5540
imp 5541 83
+ 5521 20
= 5543 350
imp 5544 83
imp 5542 5545
imp 5546 83
* 225 8
+ 5548 0
= 5549 350
imp 5550 83
imp 5302 5551
imp 5552 83
imp 2489 270
imp 5554 83
imp 5553 5555
imp 5547 5556
= 224 1409
imp 5558 83
all 5559
imp 5560 83
* 350 225
+ 5562 101
= 5563 1409
imp 5564 83
imp 5561 5565
imp 5566 83
= 10 1409
imp 5568 83
all 5569
imp 5570 83
* 350 8
+ 5572 0
= 5573 1409
imp 5574 83
imp 5571 5575
imp 5576 83
imp 961 83
imp 3880 5578
imp 5579 83
imp 5577 5580
imp 5567 5581
all 5582
= 247 4516
imp 5584 83
all 5585
imp 5586 83
* 1409 350
+ 5588 20
= 5589 4516
imp 5590 83
imp 5587 5591
imp 5592 83
= 10 4516
imp 5594 83
all 5595
imp 5596 83
* 1409 8
+ 5598 0
= 5599 4516
imp 5600 83
imp 5597 5601
imp 5602 83
= 350 8
imp 5604 270
imp 5605 83
imp 5603 5606
imp 5593 5607
all 5608
all 5609
v n9
= 247 5611
imp 5612 83
all 5613
imp 5614 83
* 4516 101
+ 5616 20
= 5617 5611
imp 5618 83
imp 5615 5619
imp 5620 83
= 10 5611
imp 5622 83
all 5623
imp 5624 83
* 4516 8
+ 5626 0
= 5627 5611
imp 5628 83
imp 5625 5629
imp 5630 83
imp 5631 272
imp 5621 5632
all 5633
all 5634
all 5635
v n10
= 253 5637
imp 5638 83
imp 251 5639
imp 5640 83
= 263 5637
imp 5642 83
imp 261 5643
imp 5644 83
imp 5645 272
imp 5641 5646
all 5647
all 5648
all 5649
all 5650
spec 279 225 567
spec 5651 116 5652
spec 5636 101 5653
spec 5610 8 5654
spec 5583 0 5655
spec 5557 20 5656
mp 5538 5657 567
mp 5520 5658 567
mp 5527 567 567
intro 5660
intro 5661
mp 5529 5659 5662
intro 5663
dne 5664
subst 5526 8 20 5665 567
intro 5666
mp 251 567 567
mp 5512 5668 567
intro 5669
mp 5520 5667 5670
mp 257 567 5671
intro 5672
gen 5673
mp 5514 567 5674
intro 5675
dne 5676
intro 5677
mp 5515 567 567
intro 5679
intro 5680
mp 5517 567 5681
intro 5682
dne 5683
mp 5515 5678 5684
intro 5685
mp 564 567 567
intro 5687
intro 5688
mp 5517 567 5689
intro 5690
dne 5691
mp 564 5686 5692
intro 5693
= 8 116
imp 4476 5695
imp 5118 5518
imp 5697 83
imp 5696 5698
mp 5697 567 567
intro 5700
intro 5701
mp 5699 567 5702
intro 5703
dne 5704
mp 5118 5705 567
mp 5518 5694 5706
intro 5707
mp 416 567 567
intro 5709
intro 5710
mp 418 567 5711
intro 5712
dne 5713
mp 416 5708 5714
intro 5715
mp 413 567 567
intro 5717
intro 5718
mp 418 567 5719
intro 5720
dne 5721
mp 413 5716 5722
intro 5723
mp 419 5724 567
mp 5511 567 5725
intro 5726
gen 5727
mp 421 5507 5728
intro 5729
dne 5730
intro 5731
intro 5732
intro 5733
gen 5734
gen 5735
gen 5736
gen 5737
mp 452 5500 5738
intro 5739
= 394 116
imp 5741 83
imp 310 5742
imp 5743 83
imp 5744 83
all 5745
imp 5746 83
imp 5747 83
all 5748
imp 5749 83
imp 213 5750
spec 406 8 567
spec 5751 0 5752
spec 5447 0 5448
spec 91 0 567
mp 91 5754 5755
subst 171 1 0 567 2526
mp 171 567 5757
intro 5758
mp 5445 5756 5759
mp 213 5753 5760
imp 5245 83
imp 267 83
all 5763
imp 5764 83
imp 5118 5765
imp 5766 83
imp 5132 5767
imp 5768 83
imp 5769 83
all 5770
imp 5771 83
spec 5770 8 567
imp 419 5419
imp 267 5315
all 5775
imp 5429 5343
all 5777
all 5778
spec 430 101 567
spec 5779 20 5780
spec 5776 8 5781
spec 5774 0 5782
mp 398 5783 567
mp 426 5773 5784
intro 5785
mp 5772 567 5786
intro 5787
gen 5788
mp 400 567 5789
intro 5790
dne 5791
mp 5762 567 5792
intro 5793
gen 5794
mp 403 5761 5795
intro 5796
dne 5797
mp 443 567 5798
intro 5799
imp 171 2520
+ 5154 0
= 5802 20
imp 5803 83
imp 219 5804
imp 5805 83
imp 5806 83
all 5807
imp 5808 83
imp 213 5809
imp 5810 83
imp 5801 5811
imp 5812 83
spec 441 1 567
mp 5801 567 4592
imp 213 5445
spec 169 1 567
spec 5816 0 5817
mp 213 5818 567
subst 5208 0 1 567 5217
mp 2157 5819 5820
intro 5821
dne 5822
intro 5823
mp 5810 5815 5824
intro 5825
mp 5813 5814 5826
intro 5827
mp 443 567 5828
intro 5829
mp 172 5800 5830
intro 5831
dne 5832
gen 5833
gen 5834
mp 445 5740 5835
intro 5836
spec 5816 20 5817
= 209 148
imp 5839 83
all 5840
imp 5841 83
imp 166 213
imp 5842 5843
spec 2735 173 2737
spec 5844 20 5845
imp 91 374
spec 155 1 567
spec 5847 0 5848
mp 91 5849 5755
mp 374 5846 5850
mp 310 567 567
intro 5852
intro 5853
mp 397 567 5854
intro 5855
dne 5856
mp 310 5851 5857
mp 287 5838 5858
refl 20
law 5860
subst 305 20 1 567 5861
mp 5439 5859 5862
intro 5863
dne 5864
intro 5865
mp 409 567 5866
spec 420 0 567
mp 398 5868 567
intro 5869
intro 5870
mp 423 5867 5871
intro 5872
intro 5873
gen 5874
gen 5875
gen 5876
gen 5877
mp 431 5837 5878
intro 5879
spec 214 0 567
mp 213 5881 567
imp 5239 83
all 5883
imp 5884 83
imp 5252 83
all 5886
imp 5887 83
refl 8
law 5889
subst 459 8 173 567 5890
= 10 148
imp 5892 83
all 5893
imp 5894 83
* 148 0
+ 5896 8
= 5897 116
imp 5898 83
all 5899
imp 5900 83
imp 5901 83
imp 5895 5902
imp 5903 83
imp 5904 83
all 5905
spec 392 0 567
spec 391 20 5907
= 10 223
imp 5909 83
all 5910
imp 5911 83
* 246 8
+ 5913 0
= 5914 225
imp 5915 83
imp 5912 5916
imp 5917 83
imp 5918 83
all 5919
imp 5920 83
imp 5921 83
all 5922
imp 5923 83
= 10 226
imp 5925 83
all 5926
imp 5927 83
+ 231 0
= 5929 350
imp 5930 83
imp 5928 5931
imp 5932 83
imp 5933 83
all 5934
imp 5935 83
imp 5936 83
all 5937
imp 5938 83
spec 5937 0 567
= 149 246
imp 5941 83
all 5942
imp 5943 83
imp 5944 5899
imp 5945 83
spec 5919 8 567
mp 5944 567 567
mp 5898 5948 567
intro 5949
mp 5946 5947 5950
intro 5951
mp 5921 5940 5952
intro 5953
mp 5939 567 5954
intro 5955
gen 5956
mp 5900 567 5957
intro 5958
dne 5959
intro 5960
mp 5901 567 567
intro 5962
intro 5963
mp 5903 567 5964
intro 5965
dne 5966
mp 5901 5961 5967
intro 5968
mp 5895 567 567
intro 5970
intro 5971
mp 5903 567 5972
intro 5973
dne 5974
mp 5895 5969 5975
intro 5976
mp 5904 5977 567
mp 5924 567 5978
intro 5979
gen 5980
mp 5906 5908 5981
intro 5982
dne 5983
subst 5888 173 8 5891 5984
mp 5885 567 5985
intro 5986
gen 5987
mp 176 5882 5988
intro 5989
dne 5990
intro 5991
gen 5992
gen 5993
mp 407 5880 5994
intro 5995
= 381 148
imp 5997 83
all 5998
imp 5999 83
imp 6000 83
imp 379 6001
imp 6002 83
imp 6003 83
all 6004
imp 6005 83
imp 391 6006
all 6007
= 5897 1
imp 6009 83
all 6010
imp 6011 83
imp 6012 83
imp 5895 6013
imp 6014 83
imp 6015 83
all 6016
imp 6017 83
ind 391
+ 58 1
= 6020 1
imp 6021 83
all 6022
imp 6023 83
imp 6024 83
imp 374 6025
imp 6026 83
spec 6016 1 567
spec 374 0 567
mp 374 567 6029
* 173 1
+ 6031 1
= 6032 1
spec 6022 1 567
* 9 1
+ 6035 1
= 6036 0
mul0 173
law 6038
add0 6031
law 6040
subst 6037 6031 1 6039 6041
mp 6033 6034 6042
intro 6043
mp 6024 6030 6044
intro 6045
mp 6027 6028 6046
intro 6047
mp 6018 6019 6048
+ 234 8
= 6050 246
imp 6051 83
all 6052
imp 6053 83
imp 6054 83
imp 5912 6055
imp 6056 83
imp 6057 83
all 6058
imp 6059 83
mp 385 567 567
intro 6061
intro 6062
mp 387 567 6063
intro 6064
dne 6065
* 226 0
+ 6067 8
= 6068 223
imp 6069 83
all 6070
imp 6071 83
imp 6072 83
imp 5928 6073
imp 6074 83
imp 6075 83
all 6076
imp 6077 83
= 9 246
imp 6079 83
s 148
+ 6081 0
= 6082 223
imp 6083 83
all 6084
imp 6085 83
+ 234 148
= 6087 246
imp 6088 83
all 6089
imp 6090 83
imp 6091 83
imp 6086 6092
imp 6093 83
spec 6076 9 567
= 149 223
imp 6096 83
all 6097
imp 6098 83
imp 837 83
s 246
+ 6101 0
= 6102 8
imp 6103 83
all 6104
imp 6105 83
imp 6100 6106
imp 1426 6107
spec 190 9 567
spec 6108 246 6109
mp 6099 6110 567
mp 6080 6111 567
mp 6086 567 6112
+ 380 9
= 6114 148
spec 6089 0 567
+ 231 148
= 6117 0
s 381
+ 231 20
s 6120
= 6121 173
refl 6119
law 6123
subst 6122 381 20 567 6124
addS 380 8
law 6126
subst 6118 6119 148 6125 6127
mp 6115 6116 6128
intro 6129
mp 6091 6113 6130
intro 6131
mp 6094 6095 6132
intro 6133
mp 6078 567 6134
intro 6135
= 209 223
imp 6137 83
all 6138
imp 6139 83
+ 234 1
= 6141 246
imp 6142 83
all 6143
imp 6144 83
imp 6145 83
imp 6140 6146
imp 6147 83
spec 6076 1 567
spec 374 101 567
mp 6140 567 6150
* 246 173
+ 6152 1
= 6153 148
spec 6143 173 567
* 223 9
+ 6156 1
= 6157 0
+ 380 246
+ 231 223
= 6160 0
+ 64 0
+ 64 148
= 6162 6163
= 0 223
= 0 148
refl 9
law 6167
subst 6166 9 246 567 6168
refl 246
law 6170
subst 6165 246 9 6169 6171
+ 58 9
refl 6173
law 6174
subst 6164 9 246 6172 6175
subst 6161 6114 148 6128 6176
mulS 246 0
law 6178
add0 6152
law 6180
subst 6158 6152 6159 6179 6181
subst 6158 6159 148 6177 6182
mp 6154 6155 6183
intro 6184
mp 6145 6151 6185
intro 6186
mp 6148 6149 6187
intro 6188
mp 6078 567 6189
intro 6190
mp 6080 6136 6191
intro 6192
dne 6193
mp 6078 567 6194
intro 6195
gen 6196
mp 384 6066 6197
intro 6198
dne 6199
intro 6200
mp 379 567 567
intro 6202
intro 6203
mp 387 567 6204
intro 6205
dne 6206
mp 379 6201 6207
mp 6060 567 6208
intro 6209
gen 6210
mp 390 567 6211
intro 6212
dne 6213
intro 6214
gen 6215
mp 6008 6049 6216
gen 6217
mp 393 5996 6218
intro 6219
gen 5850
mp 375 6220 6221
intro 6222
+ 5598 225
+ 5572 116
+ 6224 6225
= 6226 0
* 351 0
+ 6228 353
+ 1409 350
* 6230 8
+ 225 116
+ 6231 6232
= 6233 0
+ 70 353
+ 137 6232
= 6236 5232
refl 6235
law 6238
subst 6237 353 8 567 6239
+ 64 6232
= 6233 6241
refl 6229
law 6243
subst 6242 351 20 567 6244
subst 6234 6235 360 6240 6245
* 0 225
* 0 350
+ 6248 3642
+ 6247 6249
= 0 6233
+ 6247 6248
+ 6252 3642
* 8 350
* 8 1409
+ 6254 6255
+ 6256 0
+ 6255 0
+ 6254 6258
= 6257 6259
* 20 1409
+ 6261 8
+ 6262 0
+ 6261 11
= 6263 6264
all 6265
spec 26 6247 567
spec 6266 6248 6267
spec 6260 3642 6268
+ 6252 353
+ 6256 6232
= 6271 6257
+ 0 225
= 516 6273
spec 18 116 567
spec 6274 101 6275
refl 6270
law 6277
subst 6272 353 3642 6276 6278
+ 0 6232
= 6233 6280
= 6231 0
+ 225 350
* 6283 0
+ 350 1409
* 6285 8
= 6286 0
+ 357 355
+ 5572 5598
= 6289 0
+ 6247 355
+ 6254 5598
+ 6254 0
= 6292 6293
* 1409 0
* 0 1409
= 6295 6296
spec 66 350 567
spec 6297 0 6298
refl 6291
law 6300
subst 6294 355 6248 6299 6301
+ 0 5598
= 6289 6303
= 355 6248
spec 66 225 567
spec 6305 0 6306
refl 6288
law 6308
subst 6304 357 6247 6307 6309
subst 6290 6291 6252 6302 6310
* 6285 0
+ 355 6295
= 6312 6313
+ 1409 8
* 6315 0
+ 6295 59
= 6316 6317
all 6318
spec 80 225 567
spec 6319 350 6320
spec 6314 0 6321
subst 6287 6288 6252 6311 6322
= 6231 64
+ 0 1409
= 1410 6325
spec 18 350 567
spec 6326 225 6327
refl 6228
law 6329
subst 6324 351 6283 6328 6330
subst 6282 6284 6252 6323 6331
subst 6281 6228 6252 6332 6244
subst 6234 6270 6253 6279 6333
subst 6234 6253 6250 6269 6334
subst 6251 6229 6250 6335 6244
+ 6248 116
+ 6247 101
+ 6337 6338
+ 6255 225
+ 6254 116
+ 6340 6341
= 6342 0
+ 6247 3642
+ 6248 6344
+ 6255 6293
= 6346 6259
* 20 4516
+ 6348 11
+ 6348 0
+ 8 6350
= 6349 6351
all 6352
spec 37 6248 567
spec 6353 6247 6354
spec 6347 3642 6355
+ 116 6338
+ 6248 6357
+ 225 6341
+ 6255 6359
= 6360 6258
= 6359 0
+ 6247 353
+ 6254 6232
= 6364 6293
refl 6363
law 6366
subst 6365 353 3642 6276 6367
+ 225 6293
+ 6254 516
= 6369 6370
+ 350 11
+ 8 580
= 6372 6373
all 6374
spec 37 116 567
spec 6375 6247 6376
spec 6371 101 6377
subst 6362 6363 6344 6368 6378
refl 6358
law 6380
subst 6361 6357 6344 6379 6381
+ 6340 0
+ 6255 516
= 6383 6384
+ 6348 8
+ 6386 0
= 6387 6349
all 6388
spec 26 6248 567
spec 6389 116 6390
spec 6385 6338 6391
subst 6343 6358 6345 6382 6392
subst 6343 6345 6250 6356 6393
+ 6337 358
+ 6340 6225
= 6396 6383
+ 0 116
= 6225 6398
refl 358
law 6400
subst 6399 357 6247 6307 6401
refl 6395
law 6403
subst 6397 358 6338 6402 6404
+ 0 6225
= 6226 6406
= 6224 6273
refl 356
law 6409
subst 6408 355 6248 6299 6410
refl 359
law 6412
subst 6407 356 6337 6411 6413
subst 6227 6395 6339 6405 6414
subst 6227 6339 6250 6394 6415
subst 6227 6250 6229 6336 6416
subst 6227 6229 360 6246 6417
intro 6418
intro 6419
gen 6420
gen 6421
gen 6422
gen 6423
gen 6424
gen 6425
gen 6426
mp 370 6223 6427
intro 6428
+ 687 8
= 0 6430
= 6430 0
= 6430 16
refl 344
law 6434
subst 6433 343 1 1870 6435
subst 6432 5 0 5475 6436
subst 6431 344 0 6437 6435
subst 269 0 344 6438 567
intro 6439
gen 6440
gen 6441
gen 6442
mp 349 6429 6443
intro 6444
spec 17 54 5201
= 0 2714
= 2714 0
s 2
s 1007
= 6450 173
refl 6449
law 6452
subst 6451 2 0 1120 6453
addS 0 1
law 6455
subst 6448 6449 173 6454 6456
refl 2819
law 6458
subst 6447 2819 173 6457 6459
subst 831 2819 209 6446 6460
gen 6461
mp 342 6445 6462
intro 6463
= 353 0
= 3620 28
refl 3628
law 6467
subst 6466 20 0 567 6468
+ 0 101
= 353 6470
refl 333
law 6472
subst 6471 101 8 567 6473
subst 6465 3628 11 6469 6474
intro 6475
intro 6476
gen 6477
gen 6478
gen 6479
gen 6480
mp 340 6464 6481
intro 6482
imp 184 83
spec 221 0 567
spec 220 8 6485
mp 6484 6486 567
mp 166 567 6487
intro 6488
dne 6489
intro 6490
gen 6491
gen 6492
mp 332 6483 6493
intro 6494
imp 2604 295
imp 6496 83
= 101 20
imp 6498 83
imp 93 6499
= 224 225
imp 6501 83
all 6502
imp 6503 83
+ 262 101
= 6505 225
imp 6506 83
imp 6504 6507
imp 6508 83
= 569 350
imp 6510 83
all 6511
imp 6512 83
+ 5303 116
= 6514 350
imp 6515 83
imp 6513 6516
imp 6517 83
imp 1735 83
imp 40 6519
imp 6520 83
imp 5553 6521
imp 6518 6522
= 575 1409
imp 6524 83
all 6525
imp 6526 83
* 350 101
+ 6528 225
= 6529 1409
imp 6530 83
imp 6527 6531
imp 6532 83
imp 3247 83
imp 268 6534
imp 6535 83
imp 5577 6536
imp 6533 6537
all 6538
* 1409 116
+ 6540 20
= 6541 4516
imp 6542 83
imp 5587 6543
imp 6544 83
imp 5603 5555
imp 6545 6546
all 6547
all 6548
spec 5636 8 5653
spec 6549 101 6550
spec 6539 0 6551
spec 6523 20 6552
mp 6509 6553 567
mp 5520 6554 567
mp 6498 567 567
intro 6556
intro 6557
mp 6500 6555 6558
intro 6559
dne 6560
intro 6561
mp 5520 6562 5670
mp 6498 567 6563
intro 6564
gen 6565
mp 5514 567 6566
intro 6567
dne 6568
intro 6569
mp 5515 6570 5684
intro 6571
mp 564 6572 5692
intro 6573
= 1 101
imp 6575 83
= 5 116
imp 6577 83
all 6578
imp 6579 83
spec 5447 101 5448
spec 91 101 567
mp 6580 6581 6582
subst 171 1 101 567 2526
mp 4476 567 6584
intro 6585
mp 6576 6583 6586
mp 5118 5705 6587
mp 5518 6574 6588
intro 6589
mp 2604 567 567
mp 294 6591 567
intro 6592
mp 6497 6590 6593
mp 40 567 6594
intro 6595
gen 6596
mp 296 567 6597
intro 6598
dne 6599
intro 6600
mp 297 567 567
intro 6602
intro 6603
mp 299 567 6604
intro 6605
dne 6606
mp 297 6601 6607
intro 6608
mp 291 567 567
intro 6610
intro 6611
mp 299 567 6612
intro 6613
dne 6614
mp 291 6609 6615
intro 6616
mp 301 567 567
intro 6618
intro 6619
mp 303 567 6620
intro 6621
dne 6622
mp 287 6623 5454
mp 300 6617 6624
mp 93 567 6625
intro 6626
subst 5208 0 101 5474 5217
mp 283 567 567
intro 6629
intro 6630
mp 303 567 6631
intro 6632
dne 6633
mp 281 6634 567
subst 269 101 0 6628 6635
mp 93 567 6636
intro 6637
mp 5406 6627 6638
intro 6639
dne 6640
intro 6641
intro 6642
gen 6643
gen 6644
gen 6645
gen 6646
mp 328 6495 6647
intro 6648
= 225 173
imp 6650 83
all 6651
spec 214 116 567
= 209 246
imp 6654 83
all 6655
imp 6656 83
= 224 8
imp 6658 83
all 6659
imp 6660 83
imp 6661 213
imp 6140 6662
spec 2735 148 2737
spec 6663 116 6664
spec 5847 20 5848
mp 5444 6666 5219
mp 6657 6665 6667
intro 5668
intro 6669
mp 256 567 6670
intro 6671
dne 6672
mp 251 6668 6673
mp 512 6653 6674
imp 268 83
imp 3246 6676
imp 6677 83
= 224 9
imp 6679 83
all 6680
imp 6681 83
* 173 116
+ 6683 101
= 6684 350
imp 6685 83
imp 6682 6686
imp 6687 83
* 173 20
+ 6689 8
= 6690 350
imp 6691 83
imp 153 6692
imp 6693 83
= 102 225
imp 6695 83
all 6696
imp 6697 83
= 516 101
imp 6699 83
all 6700
imp 6701 83
imp 4714 3247
imp 584 6703
spec 194 116 567
spec 6704 20 6705
= 247 148
imp 6707 83
all 6708
imp 6709 83
* 9 101
+ 6711 20
= 6712 1409
+ 58 116
= 6714 1409
imp 6715 5195
imp 6713 6716
imp 6710 6717
= 224 246
imp 6719 83
all 6720
imp 6721 83
* 148 8
+ 6723 101
= 6724 4516
+ 5896 225
= 6726 4516
imp 6727 184
imp 6725 6728
imp 6722 6729
all 6730
= 569 223
imp 6732 83
all 6733
imp 6734 83
+ 5913 116
= 6736 5611
+ 380 20
= 6738 5611
imp 6739 184
imp 6737 6740
imp 6735 6741
all 6742
all 6743
= 232 5637
= 235 5637
imp 6746 184
imp 6745 6747
imp 230 6748
all 6749
all 6750
all 6751
v n11
= 232 6753
= 235 6753
imp 6755 184
imp 6754 6756
imp 230 6757
all 6758
all 6759
all 6760
all 6761
spec 244 350 567
spec 6762 0 6763
spec 6752 8 6764
spec 6744 101 6765
spec 6731 20 6766
spec 6718 116 6767
mp 153 6768 567
mp 6691 6769 567
mp 6685 6770 567
mp 6702 6706 6771
= 569 148
imp 6773 83
all 6774
imp 6775 83
* 9 225
+ 6777 116
= 6778 1409
+ 58 20
= 6780 1409
imp 6781 4714
imp 6779 6782
imp 6776 6783
= 575 246
imp 6785 83
all 6786
imp 6787 83
+ 6723 225
= 6789 4516
+ 5896 101
= 6791 4516
imp 6792 184
imp 6790 6793
imp 6788 6794
all 6795
s 1409
+ 6797 0
= 6798 223
imp 6799 83
all 6800
imp 6801 83
+ 5913 350
= 6803 5611
imp 6804 6740
imp 6802 6805
all 6806
all 6807
spec 6752 101 6764
spec 6808 8 6809
spec 6796 116 6810
spec 6784 20 6811
mp 6682 6812 567
mp 6685 6813 567
mp 6691 6814 567
mp 6698 6772 6815
mp 3246 567 6816
+ 6683 8
= 6684 6818
= 6398 45
imp 6820 3246
= 6273 16
imp 6822 3880
all 6823
spec 49 101 567
spec 6824 8 6825
spec 6821 6683 6826
= 6778 0
= 1409 0
= 6712 6780
refl 116
law 6831
subst 5316 116 20 6816 6832
refl 6690
law 6834
subst 6830 20 116 6833 6835
= 0 6712
subst 6837 6690 350 567 6835
subst 6829 6690 6818 6836 6838
subst 6828 350 6818 6839 567
mp 6819 6827 6840
mp 268 6817 6841
intro 6842
intro 6843
mp 6691 567 567
intro 6845
intro 6846
mp 6693 567 6847
intro 6848
dne 6849
mp 6691 6844 6850
intro 6851
mp 153 567 567
intro 6853
intro 6854
mp 6693 567 6855
intro 6856
dne 6857
mp 153 6852 6858
intro 6859
+ 5373 20
= 6861 1409
imp 6862 83
imp 1426 6863
imp 6864 83
subst 6865 225 173 567 567
mp 6694 6860 6866
intro 6867
mp 6685 567 567
intro 6869
intro 6870
mp 6687 567 6871
intro 6872
dne 6873
mp 6685 6868 6874
intro 6875
mp 6682 567 567
intro 6877
intro 6878
mp 6687 567 6879
intro 6880
dne 6881
mp 6682 6876 6882
intro 6883
= 569 8
imp 6885 83
all 6886
imp 6887 83
+ 6247 116
= 6889 1409
imp 6890 83
imp 6888 6891
imp 6892 83
subst 6893 225 173 567 567
mp 6688 6884 6894
mp 6678 567 6895
intro 6896
gen 6897
mp 6652 6675 6898
intro 6899
dne 6900
intro 6901
intro 6902
gen 6903
gen 6904
gen 6905
gen 6906
gen 6907
gen 6908
mp 280 6649 6909
intro 6910
* 226 20
+ 6912 116
s 6913
+ 6914 0
= 6915 6913
imp 6916 83
all 6917
imp 6918 83
spec 161 232 567
* 226 8
+ 6921 101
+ 6922 0
= 6923 6913
imp 6924 83
all 6925
imp 6926 83
= 6915 6922
imp 6928 83
all 6929
imp 6930 83
* 574 101
+ 6932 225
s 6933
+ 6934 0
* 574 20
+ 6936 116
= 6935 6937
imp 6938 83
all 6939
imp 6940 83
+ 6937 0
= 6942 8
imp 6943 83
all 6944
imp 6945 83
= 6935 8
imp 6947 83
all 6948
imp 6949 83
imp 6946 6950
imp 6941 6951
* 6797 116
+ 6953 350
s 6954
+ 6955 0
= 6956 20
imp 6957 83
all 6958
imp 6959 83
= 6956 8
imp 6961 83
all 6962
imp 6963 83
imp 97 6964
imp 6960 6965
all 6966
s 232
spec 114 6968 567
spec 6967 235 6969
spec 6952 232 6970
+ 6912 226
+ 6972 0
= 6973 6922
imp 6974 83
all 6975
imp 6976 83
= 6915 6972
imp 6978 83
all 6979
imp 6980 83
+ 6932 574
= 6935 6982
imp 6983 83
all 6984
imp 6985 83
+ 6982 0
= 6987 8
imp 6988 83
all 6989
imp 6990 83
imp 6991 6950
imp 6986 6992
spec 6967 6160 6969
spec 6993 235 6994
+ 6912 223
+ 6996 0
= 6997 6972
imp 6998 83
all 6999
imp 7000 83
= 6915 6996
imp 7002 83
all 7003
imp 7004 83
+ 6932 226
= 6935 7006
imp 7007 83
all 7008
imp 7009 83
+ 7006 0
= 7011 8
imp 7012 83
all 7013
imp 7014 83
imp 7015 6950
imp 7010 7016
+ 231 246
spec 6967 7018 6969
spec 7017 6160 7019
= 6968 7018
= 6914 0
imp 7022 6950
spec 99 6968 567
spec 7023 7018 7024
= 0 6996
addS 231 101
law 7027
refl 7018
law 7029
subst 7026 7018 6968 7028 7030
mp 7021 7025 7031
mp 7005 7020 7032
+ 6912 0
= 7034 6912
imp 7035 83
all 7036
imp 7037 83
+ 6932 0
= 7039 6932
imp 7040 83
all 7041
imp 7042 83
+ 6932 8
= 7011 7044
imp 7045 83
all 7046
imp 7047 83
imp 6888 7048
imp 7043 7049
+ 6953 0
= 7051 6953
imp 7052 83
all 7053
imp 7054 83
+ 6953 20
+ 7056 0
+ 6953 8
= 7057 7058
imp 7059 83
all 7060
imp 7061 83
imp 97 7062
imp 7055 7063
all 7064
s 4516
* 7066 225
+ 7067 0
= 7068 101
imp 7069 83
all 7070
imp 7071 83
+ 7067 20
+ 7073 0
= 7074 124
imp 7075 83
all 7076
imp 7077 83
imp 97 7078
imp 7072 7079
all 7080
all 7081
spec 133 231 567
spec 7082 231 7083
spec 7065 246 7084
spec 7050 223 7085
spec 86 231 567
mp 7038 7086 7087
mp 230 7088 567
mp 7001 7033 7089
mp 6981 6995 7090
+ 6921 0
= 7092 6922
imp 7093 83
all 7094
imp 7095 83
= 6973 6921
imp 7097 83
all 7098
imp 7099 83
= 6987 6936
imp 7101 83
all 7102
imp 7103 83
+ 6936 0
= 7105 8
imp 7106 83
all 7107
imp 7108 83
imp 7109 6991
imp 7104 7110
+ 6953 6797
+ 7112 0
= 7113 20
imp 7114 83
all 7115
imp 7116 83
= 7113 8
imp 7118 83
all 7119
imp 7120 83
imp 97 7121
imp 7117 7122
all 7123
spec 114 6160 567
spec 7124 234 7125
spec 7111 235 7126
* 226 148
+ 7128 0
= 7129 6921
imp 7130 83
all 7131
imp 7132 83
= 6973 7128
imp 7134 83
all 7135
imp 7136 83
* 574 246
= 6987 7138
imp 7139 83
all 7140
imp 7141 83
+ 7138 0
= 7143 8
imp 7144 83
all 7145
imp 7146 83
imp 7147 6991
imp 7142 7148
spec 7124 6156 7125
spec 7149 234 7150
= 6160 6156
= 6972 0
imp 7153 6991
spec 99 6160 567
spec 7154 6156 7155
= 0 7128
mulS 223 8
law 7158
refl 6156
law 7160
subst 7157 6156 6160 7159 7161
mp 7152 7156 7162
mp 7137 7151 7163
= 569 226
imp 7165 83
all 7166
imp 7167 83
= 575 574
imp 7169 83
all 7170
imp 7171 83
* 574 8
= 7143 7173
imp 7174 83
all 7175
imp 7176 83
imp 1426 7177
imp 7172 7178
= 6798 6797
imp 7180 83
all 7181
imp 7182 83
* 6797 20
+ 7184 0
* 6797 8
= 7185 7186
imp 7187 83
all 7188
imp 7189 83
imp 97 7190
imp 7183 7191
all 7192
+ 7066 0
= 7194 101
imp 7195 83
all 7196
imp 7197 83
* 7066 20
+ 7199 0
= 7200 137
imp 7201 83
all 7202
imp 7203 83
imp 97 7204
imp 7198 7205
all 7206
all 7207
spec 146 223 567
spec 7208 223 7209
spec 7193 9 7210
spec 7179 0 7211
spec 86 223 567
mp 7168 7212 7213
mp 166 7214 567
mp 7133 7164 7215
mp 7100 7127 7216
= 235 235
spec 7094 20 567
refl 235
law 7220
mp 7218 7219 7221
intro 7222
mp 7096 7217 7223
mp 6977 7091 7224
mp 6931 6971 7225
= 235 232
= 6922 0
imp 7228 6946
spec 99 235 567
spec 7229 232 7230
= 0 6913
refl 232
law 7233
subst 7232 232 225 567 7234
subst 7228 225 232 7235 567
mp 7227 7231 7236
mp 6927 7226 7237
mp 6919 6920 7238
intro 7239
mp 166 7240 6487
intro 7241
dne 7242
intro 7243
intro 7244
intro 7245
gen 7246
gen 7247
gen 7248
gen 7249
gen 7250
gen 7251
mp 245 6911 7252
intro 7253
imp 5208 83
spec 190 0 567
spec 189 8 7256
imp 3616 475
spec 186 8 567
spec 7258 0 7259
mp 180 7260 567
mp 184 7257 7261
imp 269 110
spec 99 8 567
spec 7263 0 7264
subst 5208 0 8 567 5217
mp 93 7265 7266
mp 97 567 7267
intro 7268
mp 7255 7262 7269
intro 7270
gen 7271
gen 7272
mp 222 7254 7273
intro 7274
spec 178 0 567
mp 172 7276 5822
intro 7277
gen 7278
mp 215 7275 7279
intro 7280
mp 199 5190 567
intro 7282
intro 7283
gen 7284
gen 7285
gen 7286
mp 208 7281 7287
intro 7288
= 149 20
imp 7290 83
all 7291
imp 7292 83
spec 161 8 567
= 247 20
imp 7295 83
all 7296
imp 7297 83
imp 97 1426
imp 7298 7299
= 224 20
imp 7301 83
all 7302
imp 7303 83
imp 97 6661
imp 7304 7305
all 7306
spec 114 9 567
spec 7307 0 7308
spec 7300 8 7309
imp 270 1426
imp 110 7311
spec 190 8 567
spec 7312 0 7313
mp 97 7314 567
mp 167 7315 567
mp 166 7310 7316
mp 184 7317 567
mp 7293 7294 7318
intro 7319
dne 7320
intro 7321
intro 7322
gen 7323
gen 7324
mp 195 7289 7325
intro 7326
mp 172 7276 567
spec 2615 0 567
+ 223 8
= 7330 0
= 0 122
refl 124
law 7333
subst 7332 124 20 567 7334
subst 305 20 124 7335 5861
= 7330 117
+ 54 6470
+ 101 173
+ 116 9
= 0 7340
= 7340 0
+ 101 209
+ 116 513
= 7344 0
+ 54 102
+ 54 2606
= 7347 209
= 117 6398
spec 18 101 567
spec 7349 0 7350
refl 7346
law 7352
subst 7348 102 6470 7351 7353
+ 116 209
+ 54 117
= 7355 7356
+ 225 11
+ 8 516
= 7358 7359
all 7360
spec 37 101 567
spec 7361 54 7362
spec 7357 0 7363
subst 7345 7346 7338 7354 7364
= 7340 117
refl 7339
law 7367
subst 7366 173 209 6461 7368
subst 7342 7343 7338 7365 7369
subst 7341 7339 7338 7370 7368
+ 613 0
+ 632 8
= 7373 0
+ 632 0
= 7375 7356
spec 4630 101 4631
spec 7376 0 7377
subst 7374 7346 7338 7354 7378
= 7330 16
= 223 0
spec 7349 54 7350
= 0 2881
= 2881 0
+ 101 1
s 7385
+ 116 1
s 7387
= 7388 173
add0 101
law 7390
refl 7386
law 7392
subst 7389 7385 101 7391 7393
addS 101 1
law 7395
subst 7384 7386 246 7394 7396
refl 2700
law 7398
subst 7383 2700 246 7397 7399
subst 7381 2700 613 7382 7400
refl 247
law 7402
subst 7380 246 613 7401 7403
subst 7331 7372 7338 7379 7404
subst 7331 7338 7339 7371 7405
subst 7337 173 8 5891 7406
subst 7331 124 20 7336 7407
mp 7295 7329 7408
intro 7409
mp 2617 567 7410
intro 7411
gen 7412
mp 176 7328 7413
intro 7414
dne 7415
mp 7298 567 7416
intro 7417
= 101 102
= 0 7385
refl 1912
law 7421
subst 7420 1912 20 1914 7422
subst 7419 1 0 5820 7423
subst 961 28 8 567 7424
mp 40 567 7425
intro 7426
dne 7427
mp 7298 567 7428
intro 7429
mp 172 7418 7430
intro 7431
dne 7432
mp 7298 567 7433
intro 7434
gen 7435
mp 96 567 7436
intro 7437
dne 7438
intro 7439
intro 7440
gen 7441
gen 7442
mp 191 7327 7443
intro 7444
= 11 148
imp 7446 83
all 7447
imp 7448 83
imp 329 7449
all 7450
imp 186 7451
all 7452
imp 91 83
imp 7454 555
all 7455
ind 186
mp 91 567 5755
intro 7458
dne 7459
intro 7460
gen 7461
mp 7456 7457 7462
= 28 246
imp 7464 83
all 7465
imp 7466 83
= 11 223
imp 7468 83
all 7469
imp 7470 83
spec 155 0 567
spec 154 20 7472
spec 5196 0 567
imp 2594 6682
spec 155 20 567
spec 7475 0 7476
mp 110 7477 567
subst 6661 173 8 5891 7478
mp 7298 567 7479
intro 7480
mp 3616 7474 7481
mp 475 7473 7482
subst 7471 173 8 5891 7483
mp 7467 567 7484
intro 7485
gen 7486
mp 176 7328 7487
intro 7488
dne 7489
mp 7449 567 7490
intro 7491
= 11 246
imp 7493 83
all 7494
imp 7495 83
spec 91 9 567
subst 7496 1 0 5820 7497
mp 7449 567 7498
intro 7499
mp 172 7492 7500
intro 7501
dne 7502
intro 7503
gen 7504
intro 7505
gen 7506
mp 7453 7463 7507
mp 187 7445 7508
intro 7509
= 173 1
imp 7511 83
= 9 173
imp 7513 83
all 7514
imp 7515 83
imp 7512 7516
imp 178 7517
all 7518
imp 2520 83
= 1 173
imp 7521 83
all 7522
imp 7523 83
imp 7520 7524
ind 178
mp 2520 567 2526
intro 7527
dne 7528
intro 7529
mp 7525 7526 7530
= 173 173
spec 7514 0 567
refl 173
law 7534
mp 7532 7533 7535
intro 7536
intro 7537
intro 7538
gen 7539
mp 7519 7531 7540
mp 179 7510 7541
intro 7542
mp 166 7310 567
spec 99 0 567
spec 98 8 7545
subst 459 8 0 567 5890
mp 5208 7546 7547
mp 184 7544 7548
mp 7293 7294 7549
intro 7550
intro 7551
gen 7552
gen 7553
mp 170 7543 7554
intro 7555
nz 0
law 7557
+ 8 173
= 7559 1007
= 3307 2
= 9 1
imp 7561 7562
+ 0 148
= 7564 16
imp 7565 1734
all 7566
spec 49 173 567
spec 7567 1 7568
spec 7563 8 7569
+ 20 9
= 7571 0
+ 148 8
= 7573 0
= 0 1912
refl 1007
law 7576
subst 7575 1007 8 1009 7577
subst 7574 8 1007 7578 567
+ 54 16
= 0 7573
+ 595 8
= 7582 0
+ 54 21
= 7584 209
spec 5382 0 5383
refl 4628
law 7587
subst 7585 11 16 7586 7588
+ 54 28
= 4373 7590
spec 4630 8 4631
spec 7591 0 7592
subst 7583 4628 7580 7589 7593
= 7573 16
spec 5382 54 5383
= 0 2681
s 1912
= 7598 173
refl 6450
law 7600
subst 7599 1007 8 1009 7601
addS 8 1
law 7603
subst 2893 6450 9 7602 7604
refl 2714
law 7606
subst 7597 2714 9 7605 7607
subst 837 2714 513 7596 7608
refl 10
law 7610
subst 7595 9 513 7609 7611
subst 7574 4368 7580 7594 7612
subst 7581 10 7580 7613 7611
= 3678 7590
+ 101 11
+ 8 102
= 7616 7617
all 7618
spec 37 8 567
spec 7619 54 7620
spec 7615 0 7621
subst 2365 4628 7580 7589 7622
= 7571 28
refl 7559
law 7625
subst 7624 173 209 6461 7626
subst 7572 1439 7580 7623 7627
subst 7572 7580 10 7614 7628
subst 7572 10 1007 7579 7629
mp 7560 7570 7630
mp 7511 7558 7631
mp 83 567 7632
intro 7633
gen 7634
mp 159 567 7635
intro 7636
dne 7637
intro 7638
gen 7639
mp 162 7556 7640
intro 7641
spec 6708 0 567
+ 246 8
= 7644 173
= 0 124
refl 28
law 7647
subst 7646 28 8 567 7648
subst 459 8 28 7649 5890
= 7644 0
+ 54 45
s 28
s 124
= 0 7654
= 7654 0
+ 45 54
+ 8 101
+ 7658 54
= 7659 0
+ 0 595
= 1439 4628
spec 37 0 567
spec 36 54 7663
spec 7662 20 7664
+ 0 2681
+ 8 2700
= 7667 11
= 102 6470
spec 18 20 567
spec 7669 54 7670
refl 7666
law 7672
subst 7668 2681 595 7671 7673
+ 7658 0
= 7675 7617
spec 26 0 567
spec 25 20 7677
spec 7676 54 7678
subst 7660 7666 7661 7674 7679
subst 7660 7661 7652 7665 7680
s 45
= 0 7659
+ 45 1
s 7684
+ 7658 1
s 7686
= 7687 173
add0 45
law 7689
refl 7685
law 7691
subst 7688 7684 45 7690 7692
addS 45 1
law 7694
subst 7660 7685 7682 7693 7695
refl 7657
law 7697
subst 7683 7657 7682 7696 7698
= 7654 173
spec 7669 0 7670
refl 7653
law 7702
subst 7700 28 45 7701 7703
subst 7656 7682 7657 7699 7704
subst 7656 7657 7652 7681 7705
subst 7655 7653 7652 7706 7703
+ 613 8
= 7708 0
+ 54 124
= 7710 209
refl 7590
law 7712
subst 7711 28 45 7701 7713
= 7372 7346
spec 4630 20 4631
spec 7715 0 7716
subst 7709 7590 7652 7714 7717
= 7644 16
= 0 2700
= 2700 0
= 7386 173
refl 7598
law 7723
subst 7722 1912 20 1914 7724
addS 20 1
law 7726
subst 7721 7598 148 7725 7727
refl 2681
law 7729
subst 7720 2681 148 7728 7730
subst 1612 2681 595 7671 7731
refl 149
law 7733
subst 7719 148 595 7732 7734
subst 7651 4373 7652 7718 7735
subst 7651 7652 7653 7707 7736
subst 7645 28 8 7650 7737
mp 150 7643 7738
intro 7739
mp 6710 567 7740
intro 7741
gen 7742
mp 96 567 7743
intro 7744
dne 7745
intro 7746
gen 7747
gen 7748
mp 156 7642 7749
intro 7750
* 225 101
+ 7752 0
= 7753 135
imp 7754 83
all 7755
imp 7756 83
* 350 116
+ 7758 0
= 7759 7752
imp 7760 83
all 7761
imp 7762 83
* 8 101
+ 7764 5119
+ 7752 7765
= 7766 135
spec 7761 7765 567
* 20 116
+ 7769 64
+ 7758 7770
= 7771 5373
+ 225 8
= 0 4396
refl 7773
law 7775
subst 7774 7773 116 567 7776
subst 5316 116 7773 7777 6832
* 4396 8
+ 7769 7779
+ 7758 7780
* 4396 0
= 7781 7782
= 0 2606
refl 102
law 7785
subst 7784 102 20 567 7786
subst 305 20 102 7787 5861
= 7781 0
* 101 225
+ 7764 7790
+ 6247 7791
+ 64 7792
* 7773 102
* 4396 2606
= 0 7795
= 7795 0
+ 8 225
* 7798 6470
+ 20 350
+ 8 116
* 7800 7801
= 7802 0
+ 64 7764
+ 6247 7790
+ 7804 7805
* 8 20
+ 7807 7769
* 116 350
+ 6254 7809
+ 7808 7810
= 7811 0
+ 7764 7805
+ 64 7813
+ 7769 7810
+ 7807 7815
+ 7807 0
= 7816 7817
+ 7769 6293
+ 7769 0
+ 6254 7820
= 7819 7821
+ 7790 11
+ 7790 0
+ 8 7824
= 7823 7825
all 7826
spec 37 7764 567
spec 7827 6247 7828
spec 7822 7790 7829
refl 7814
law 7831
subst 7818 7813 7792 7830 7832
+ 7808 0
+ 7807 7820
= 7834 7835
* 20 101
+ 7837 8
+ 7838 0
+ 7837 11
= 7839 7840
all 7841
spec 26 64 567
spec 7842 7764 7843
spec 7836 7805 7844
subst 7812 7814 7793 7833 7845
* 8 6470
* 225 6470
+ 7847 7848
* 20 7801
* 350 7801
+ 7850 7851
= 7852 0
+ 7804 7848
+ 7808 7851
= 7855 7834
= 7851 0
+ 357 7752
+ 5572 7758
= 7859 0
+ 6247 7752
+ 6254 7758
= 7862 6293
spec 6305 101 6306
refl 7861
law 7865
subst 7863 7752 7790 7864 7866
+ 0 7758
= 7859 7868
refl 7858
law 7870
subst 7869 357 6247 6307 7871
subst 7860 7861 7805 7867 7872
* 350 11
+ 5572 355
= 7874 7875
* 1409 11
+ 5598 6295
= 7877 7878
all 7879
spec 74 225 567
spec 7880 0 7881
spec 7876 101 7882
subst 7857 7858 7805 7873 7883
refl 7854
law 7885
subst 7856 7848 7805 7884 7886
+ 0 7851
= 7852 7888
= 7850 0
+ 59 7764
+ 69 7769
+ 0 7769
= 7892 7893
= 70 5368
spec 66 8 567
spec 7895 0 7896
refl 7891
law 7898
subst 7894 59 64 7897 7899
* 101 11
+ 137 292
= 7901 7902
all 7903
spec 74 8 567
spec 7904 0 7905
spec 72 101 7906
subst 7890 7891 7804 7900 7907
refl 7849
law 7909
subst 7889 7847 7804 7908 7910
subst 7853 7854 7806 7887 7911
* 7800 0
+ 70 355
= 7913 7914
* 124 0
+ 292 59
= 7916 7917
all 7918
spec 80 8 567
spec 7919 225 7920
spec 7915 6470 7921
subst 7803 7849 7806 7912 7922
subst 7803 7806 7793 7846 7923
* 7798 102
* 7800 2606
= 7926 7913
refl 7925
law 7928
subst 7927 102 6470 7351 7929
* 0 2606
= 7795 7931
spec 4619 8 4620
refl 7794
law 7934
subst 7932 7773 7798 7933 7935
subst 7797 7925 7799 7930 7936
subst 7797 7799 7793 7924 7937
subst 7796 7794 7793 7938 7935
+ 6247 7764
+ 64 7940
+ 7790 7941
+ 6254 7769
+ 7807 7943
+ 7809 7944
= 7945 0
+ 7790 7940
+ 64 7947
+ 7809 7943
+ 7807 7949
= 7950 7817
= 7949 0
+ 7790 7764
+ 6247 7953
+ 7809 7769
+ 6254 7955
= 7956 6293
+ 7809 0
+ 0 7809
= 7958 7959
spec 18 7790 567
spec 7960 7764 7961
refl 7954
law 7963
subst 7957 7953 7791 7962 7964
+ 7809 6293
+ 6254 7958
= 7966 7967
* 225 1409
+ 7969 11
+ 7969 0
+ 8 7971
= 7970 7972
all 7973
spec 37 7790 567
spec 7974 6247 7975
spec 7968 7764 7976
subst 7952 7954 7792 7965 7977
refl 7948
law 7979
subst 7951 7947 7792 7978 7980
+ 7809 7817
+ 7807 7958
= 7982 7983
spec 7974 64 7975
spec 7984 7940 7985
subst 7946 7948 7793 7981 7986
* 7773 0
+ 7764 7988
+ 7790 7989
+ 7809 7780
= 7991 7958
= 7780 0
+ 64 6247
+ 7764 7994
+ 7807 6254
+ 7769 7996
= 7997 0
+ 7764 6247
+ 64 7999
+ 7769 6254
+ 7807 8001
= 8002 7817
= 7820 7893
spec 18 7764 567
spec 8004 6247 8005
refl 8000
law 8007
subst 8003 7999 7940 8006 8008
+ 7769 7817
= 8010 7835
spec 7827 64 7828
spec 8011 6247 8012
subst 7998 8000 7941 8009 8013
= 7780 7820
= 7779 0
* 7798 0
* 7800 8
= 8018 0
+ 59 357
+ 69 5572
= 8021 0
+ 64 357
+ 7807 5572
= 8024 7817
refl 8023
law 8026
subst 8025 357 6247 6307 8027
+ 0 5572
= 8021 8029
refl 8020
law 8031
subst 8030 59 64 7897 8032
subst 8022 8023 7994 8028 8033
spec 7915 0 7921
subst 8019 8020 7994 8034 8035
= 7779 64
refl 7988
law 8038
subst 8037 7773 7798 7933 8039
subst 8016 8017 7994 8036 8040
refl 7989
law 8042
subst 8015 7988 7994 8041 8043
subst 7993 7995 7941 8014 8044
refl 7990
law 8046
subst 7992 7989 7941 8045 8047
+ 0 7780
= 7781 8049
+ 7752 7989
refl 8051
law 8052
subst 8050 7752 7790 7864 8053
subst 7789 7990 7942 8048 8054
subst 7789 7942 7793 7987 8055
subst 7789 7793 7794 7939 8056
subst 7783 102 20 7788 8057
subst 7772 7773 116 7778 8058
mp 7767 7768 8059
intro 8060
mp 7763 567 8061
intro 8062
gen 8063
mp 105 567 8064
intro 8065
dne 8066
mp 7757 567 8067
intro 8068
gen 8069
mp 120 567 8070
intro 8071
dne 8072
intro 8073
intro 8074
gen 8075
gen 8076
gen 8077
gen 8078
mp 147 7751 8079
intro 8080
+ 225 101
+ 8082 0
= 8083 122
imp 8084 83
all 8085
imp 8086 83
+ 350 116
+ 8088 0
= 8089 8082
imp 8090 83
all 8091
imp 8092 83
+ 8082 11
= 8094 122
spec 8091 11 567
+ 8088 21
= 8097 6470
= 8097 4397
= 8097 0
+ 101 225
+ 8 8101
+ 0 8102
+ 7773 102
+ 4396 2606
= 0 8105
= 8105 0
+ 7798 6470
+ 7800 7801
= 8109 0
+ 0 8101
+ 8 8111
spec 7619 0 7620
spec 35 8101 8113
+ 225 6470
+ 8 8115
+ 350 7801
+ 20 8117
= 8118 28
= 8117 0
+ 0 8082
+ 8 8088
= 8122 11
spec 4619 101 4620
refl 8121
law 8125
subst 8123 8082 8101 8124 8126
+ 1409 11
+ 8 1410
= 8128 8129
all 8130
spec 37 225 567
spec 8131 0 8132
spec 6374 101 8133
subst 8120 8121 8111 8127 8134
refl 8116
law 8136
subst 8119 8115 8111 8135 8137
+ 7800 0
+ 20 580
= 8139 8140
+ 124 0
= 8142 7616
all 8143
spec 26 8 567
spec 8144 225 8145
spec 8141 6470 8146
subst 8110 8116 8112 8138 8147
subst 8110 8112 8103 8114 8148
+ 7798 102
+ 7800 2606
= 8151 8139
refl 8150
law 8153
subst 8152 102 6470 7351 8154
+ 0 2606
= 8105 8156
refl 8104
law 8158
subst 8157 7773 7798 7933 8159
subst 8107 8150 8108 8155 8160
subst 8107 8108 8103 8149 8161
subst 8106 8104 8103 8162 8159
+ 8101 16
+ 116 350
+ 8165 3628
= 8166 0
+ 0 7798
+ 101 8168
+ 8 7800
+ 116 8170
= 8171 0
+ 101 7798
+ 0 8173
+ 116 7800
+ 8 8175
= 8176 11
+ 116 28
+ 20 117
= 8178 8179
spec 7361 8 7362
spec 8180 225 8181
refl 8174
law 8183
subst 8177 8173 8102 8182 8184
+ 116 11
+ 8 117
= 8186 8187
spec 7361 0 7362
spec 8188 7798 8189
subst 8172 8174 8103 8185 8190
+ 225 16
+ 101 8192
+ 350 3628
+ 116 8194
= 8195 117
= 8194 0
+ 0 7773
+ 8 4396
= 8199 11
refl 8198
law 8201
subst 8200 7773 7798 7933 8202
spec 6374 8 8133
subst 8197 8198 8168 8203 8204
refl 8193
law 8206
subst 8196 8192 8168 8205 8207
+ 8165 0
+ 116 580
= 8209 8210
+ 7773 0
= 8212 7358
all 8213
spec 26 101 567
spec 8214 225 8215
spec 8211 16 8216
subst 8167 8193 8169 8208 8217
subst 8167 8169 8103 8191 8218
+ 8101 11
+ 8165 21
= 8221 8209
refl 8220
law 8223
subst 8222 11 16 7586 8224
+ 0 21
= 8097 8226
refl 8094
law 8228
subst 8227 8082 8101 8124 8229
subst 8100 8220 8164 8225 8230
subst 8100 8164 8103 8219 8231
subst 8100 8103 8104 8163 8232
subst 8099 102 20 7788 8233
subst 8098 7773 116 7778 8234
mp 8095 8096 8235
intro 8236
mp 8093 567 8237
intro 8238
gen 8239
mp 105 567 8240
intro 8241
dne 8242
mp 8087 567 8243
intro 8244
gen 8245
mp 120 567 8246
intro 8247
dne 8248
intro 8249
intro 8250
gen 8251
gen 8252
gen 8253
gen 8254
mp 134 8081 8255
intro 8256
= 117 20
imp 8258 83
all 8259
imp 8260 83
= 8186 20
spec 6700 11 567
+ 225 21
= 8264 0
= 8264 16
= 0 3881
refl 2606
law 8268
subst 8267 2606 101 567 8269
refl 101
law 8271
subst 5282 101 2606 8270 8272
+ 0 7801
+ 2606 0
+ 3881 8
= 0 8276
= 8276 0
+ 7801 0
+ 20 225
+ 8280 8
= 8281 0
+ 8 6398
spec 35 116 8113
+ 20 7773
= 8285 28
spec 6274 0 6275
refl 8187
law 8288
subst 8286 117 6398 8287 8289
+ 8280 0
+ 20 516
= 8291 8292
spec 8144 116 8145
spec 8293 0 8294
subst 8282 8187 8283 8290 8295
subst 8282 8283 8274 8284 8296
= 8276 16
spec 6274 8 6275
refl 8275
law 8300
subst 8298 2606 7801 8299 8301
subst 8278 8279 8274 8297 8302
subst 8277 8275 8274 8303 8301
+ 116 16
+ 225 3628
= 8306 0
+ 8 3881
= 8308 11
refl 8156
law 8310
subst 8309 2606 7801 8299 8311
spec 6375 0 6376
spec 7360 8 8313
subst 8307 8156 8274 8312 8314
= 8264 516
refl 8186
law 8317
subst 8316 11 16 7586 8318
subst 8265 8305 8274 8315 8319
subst 8265 8274 8275 8304 8320
subst 8266 2606 101 8273 8321
subst 8265 102 20 7788 8322
mp 8262 8263 8323
intro 8324
mp 6702 567 8325
intro 8326
gen 8327
mp 105 567 8328
intro 8329
dne 8330
mp 8261 567 8331
intro 8332
gen 8333
mp 105 567 8334
intro 8335
dne 8336
intro 8337
intro 8338
gen 8339
gen 8340
gen 8341
mp 115 8257 8342
intro 8343
= 1007 0
spec 95 1 567
= 1912 0
subst 8347 8 0 567 1009
mp 8345 8346 8348
intro 8349
intro 8350
gen 8351
gen 8352
mp 100 8344 8353
intro 8354
spec 89 0 567
mp 6 8356 5475
intro 8357
gen 8358
mp 92 8355 8359
intro 8360
spec 84 1 567
mp 3 8362 1120
intro 8363
gen 8364
mp 87 8361 8365
intro 8366
* 333 8
= 8368 0
* 0 21
* 8 333
= 8371 0
+ 5368 64
+ 7764 7807
= 8374 0
+ 70 64
+ 137 7807
= 8377 5232
spec 66 0 567
spec 65 8 8379
refl 8376
law 8381
subst 8378 64 59 8380 8382
+ 0 7807
= 8374 8384
spec 65 20 8379
refl 8373
law 8387
subst 8385 5368 70 8386 8388
subst 8375 8376 77 8383 8389
* 8 102
+ 7764 59
= 8391 8392
spec 74 0 567
spec 73 20 8394
spec 8393 8 8395
subst 8372 8373 77 8390 8396
* 333 0
* 0 333
= 8398 8399
spec 66 21 567
spec 8400 0 8401
subst 8369 8370 77 8397 8402
gen 8403
gen 8404
gen 8405
mp 81 8367 8406
intro 8407
* 20 7559
* 20 173
+ 69 8410
= 8409 8411
imp 72 8412
all 8413
* 8 2
+ 59 5154
= 8415 8416
ind 72
* 20 1007
= 8419 0
= 69 0
+ 59 1
+ 69 1
= 8423 394
= 0 5158
refl 5154
law 8426
subst 8425 5154 1 5163 8427
refl 8422
law 8429
subst 8424 1 5154 8428 8430
= 0 8423
add0 59
law 8433
subst 8432 8422 59 8434 8430
subst 8421 8422 8416 8431 8435
= 8419 70
refl 8415
law 8438
subst 8437 2 0 1120 8439
subst 8420 59 8416 8436 8440
mp 8417 8418 8441
* 101 7571
= 8443 0
* 20 12
s 21
* 101 8446
= 8447 0
+ 68 20
* 101 21
+ 8450 101
= 8451 0
+ 71 20
+ 414 137
+ 8454 101
= 8455 0
+ 70 20
+ 69 8457
+ 137 101
+ 414 8459
= 8460 415
* 101 9
= 0 8462
mulS 20 0
law 8464
refl 8410
law 8466
subst 8463 8410 8457 8465 8467
refl 8458
law 8469
subst 8461 8457 8410 8468 8470
+ 8454 0
+ 414 5232
= 8472 8473
+ 5534 0
+ 252 11
= 8475 8476
all 8477
spec 26 69 567
spec 8478 70 8479
spec 8474 20 8480
subst 8456 8458 8411 8471 8481
= 8451 6470
refl 8449
law 8484
subst 8483 68 71 567 8485
subst 8452 8453 8411 8482 8486
mulS 20 11
law 8488
subst 8448 8449 8411 8487 8489
= 8443 292
addS 8 0
law 8492
refl 8409
law 8494
subst 8491 7559 12 8493 8495
subst 8444 8445 8411 8490 8496
intro 8497
gen 8498
mp 8414 8442 8499
gen 8500
gen 8501
mp 75 8408 8502
intro 8503
* 8 173
* 173 8
= 8505 8506
imp 65 8507
all 8508
= 4608 51
ind 65
= 5154 0
= 0 664
refl 51
law 8514
subst 8513 51 1 1021 8515
mul0 0
law 8517
subst 8512 1 51 8516 8518
mp 8510 8511 8519
* 20 9
= 8521 0
+ 59 8
+ 69 20
= 8524 0
+ 64 8
* 9 20
= 0 8527
spec 62 0 567
spec 61 8 8529
refl 8506
law 8531
subst 8528 8506 8526 8530 8532
= 8524 45
refl 8523
law 8535
subst 8534 59 64 567 8536
subst 8525 8526 8506 8533 8537
mulS 8 0
law 8539
subst 8522 8523 8506 8538 8540
intro 8541
gen 8542
mp 8509 8520 8543
gen 8544
mp 67 8504 8545
intro 8546
* 9 173
+ 8505 173
= 8548 8549
imp 61 8550
all 8551
+ 4608 1
= 6031 8553
ind 61
= 6035 0
= 0 5155
add0 4608
law 8558
refl 8553
law 8560
subst 8557 8553 4608 8559 8561
= 0 5154
refl 4608
law 8564
subst 8563 4608 1 8518 8565
subst 2157 4608 8553 8562 8566
subst 8556 1 8553 8567 6039
mp 8554 8555 8568
* 148 9
= 8570 0
+ 6723 148
= 8572 0
+ 60 9
+ 69 8
+ 8575 148
= 8576 0
+ 60 8
s 8578
+ 8575 20
s 8580
= 8581 0
+ 8523 0
s 8583
+ 8524 8
s 8585
= 8586 0
+ 8523 173
+ 8524 9
= 8589 3307
= 0 8521
refl 8505
law 8592
subst 8591 8505 8523 8540 8593
refl 8588
law 8595
subst 8590 8523 8505 8594 8596
= 0 8589
addS 8523 0
law 8599
subst 8598 8588 8584 8600 8596
subst 8587 8588 8549 8597 8601
= 8581 173
+ 8575 0
+ 394 8
= 8604 8605
+ 5466 0
+ 415 8
= 8607 8608
all 8609
spec 32 59 567
spec 8610 0 8611
spec 8606 8 8612
refl 8579
law 8614
subst 8603 8578 8583 8613 8615
subst 8582 8584 8549 8602 8616
addS 60 8
law 8618
subst 8577 8579 8549 8617 8619
= 8572 7564
subst 8621 58 60 567 6175
subst 8573 8574 8549 8620 8622
mulS 9 0
law 8624
subst 8571 6173 8549 8623 8625
intro 8626
gen 8627
mp 8552 8569 8628
gen 8629
mp 63 8547 8630
intro 8631
* 54 173
= 8633 173
imp 56 8634
all 8635
* 54 1
= 8637 1
ind 56
mul0 54
law 8640
mp 8638 8639 8641
* 54 9
= 8643 0
= 662 0
s 922
s 855
= 8647 0
s 55
s 656
= 8650 173
refl 8649
law 8652
subst 8651 55 0 567 8653
= 8647 173
add0 55
law 8656
refl 8646
law 8658
subst 8655 922 55 8657 8659
subst 8648 8649 173 8654 8660
addS 55 1
law 8662
subst 8645 8646 173 8661 8663
mulS 54 0
law 8665
subst 8644 760 173 8664 8666
intro 8667
gen 8668
mp 8636 8642 8669
mp 57 8632 8670
intro 8671
* 1 173
= 8673 1
imp 52 8674
all 8675
* 1 1
= 8677 1
ind 52
mul0 1
law 8680
mp 8678 8679 8681
* 1 9
= 8683 0
= 1034 0
add0 51
law 8686
subst 8685 51 1 567 8687
mulS 1 0
law 8689
subst 8684 1079 1 8688 8690
intro 8691
gen 8692
mp 8676 8682 8693
mp 53 8672 8694
intro 8695
= 102 28
imp 8697 6498
= 117 11
imp 8699 2489
all 8700
spec 43 20 567
spec 8701 8 8702
spec 8698 0 8703
= 124 0
= 7658 0
subst 8706 16 11 5202 567
subst 8705 45 11 8707 7701
mp 39 8704 8708
intro 8709
gen 8710
gen 8711
gen 8712
mp 50 8696 8713
intro 8714
+ 20 173
= 8716 7559
imp 8717 40
imp 41 8718
all 8719
= 1007 2
imp 8721 93
ind 41
subst 8347 2 0 1120 567
subst 269 1007 0 8724 7578
intro 8725
mp 8722 8723 8726
= 7653 12
inj 28 11
law 8729
+ 101 9
= 8731 0
subst 8732 7559 12 8493 567
= 0 8731
addS 20 0
law 8735
refl 8716
law 8737
subst 8734 8716 7653 8736 8738
subst 7656 8716 12 8733 8739
mp 8728 8730 8740
mp 39 567 8741
intro 8742
intro 8743
gen 8744
mp 8720 8727 8745
gen 8746
gen 8747
mp 44 8715 8748
intro 8749
+ 101 21
= 8751 0
+ 333 8
= 8753 0
+ 3620 0
+ 20 102
= 8755 8756
spec 8144 20 8145
spec 8757 0 8758
= 8753 16
spec 7669 8 7670
refl 22
law 8762
subst 8760 21 3628 8761 8763
subst 8754 3629 34 8759 8764
= 0 8753
+ 101 28
= 3573 8767
= 8275 8186
all 8769
spec 26 20 567
spec 8770 8 8771
spec 8768 0 8772
subst 8766 22 23 8773 8763
subst 8752 22 34 8765 8774
gen 8775
gen 8776
gen 8777
mp 38 8750 8778
intro 8779
+ 20 16
+ 124 20
= 0 8782
spec 8770 0 8771
spec 8143 8 8784
refl 29
law 8786
subst 8783 29 8781 8785 8787
= 8751 102
refl 23
law 8790
subst 8789 11 16 7586 8791
subst 8752 8781 29 8788 8792
subst 8754 23 29 8793 8773
gen 8794
gen 8795
gen 8796
mp 33 8780 8797
intro 8798
+ 21 173
+ 20 7559
= 8800 8801
imp 24 8802
all 8803
+ 11 1
+ 8 2
= 8805 8806
ind 24
+ 21 1
= 8809 0
= 21 28
= 0 1007
refl 2
law 8813
subst 8812 2 0 1120 8814
refl 11
law 8816
subst 8811 0 2 8815 8817
add0 11
law 8819
subst 8810 11 8806 8818 8820
mp 8807 8808 8821
+ 333 9
= 8823 0
s 22
s 8753
= 8826 0
s 23
s 8751
= 8829 0
+ 20 12
+ 101 8446
= 8832 102
= 0 7571
subst 8834 7559 12 8493 7626
refl 8831
law 8836
subst 8833 12 7559 8835 8837
= 0 8832
addS 20 11
law 8840
subst 8839 8831 8828 8841 8837
subst 8830 8831 8801 8838 8842
= 8826 173
refl 8825
law 8845
subst 8844 22 23 567 8846
subst 8827 8828 8801 8843 8847
addS 21 0
law 8849
subst 8824 8825 8801 8848 8850
intro 8851
gen 8852
mp 8804 8822 8853
gen 8854
gen 8855
mp 27 8799 8856
intro 8857
+ 173 8
= 7559 8859
imp 17 8860
all 8861
= 2 5
ind 17
= 0 1001
refl 5
law 8866
subst 8865 5 0 5475 8867
subst 8345 0 5 8868 1120
mp 8863 8864 8869
= 8446 0
s 16
+ 9 20
= 0 8873
spec 14 0 567
spec 13 8 8875
refl 8859
law 8877
subst 8874 8859 8872 8876 8878
= 8446 173
refl 12
law 8881
subst 8880 11 16 567 8882
subst 8871 8872 8859 8879 8883
subst 7572 12 8859 8884 8493
intro 8885
gen 8886
mp 8862 8870 8887
gen 8888
mp 19 8858 8889
intro 8890
s 7559
= 646 8892
imp 13 8893
all 8894
+ 173 1
= 8896 6449
ind 13
+ 9 1
= 8899 0
subst 7513 0 2 8815 7535
add0 173
law 8902
subst 8900 173 6449 8901 8903
mp 8897 8898 8904
s 10
s 7573
= 8907 0
s 12
s 8446
= 8910 173
refl 8909
law 8912
subst 8911 12 7559 8835 8913
= 8907 173
refl 8906
law 8916
subst 8915 10 12 567 8917
subst 8908 8909 8892 8914 8918
addS 9 0
law 8920
subst 661 8906 8892 8919 8921
intro 8922
gen 8923
mp 8895 8905 8924
gen 8925
mp 15 8891 8926
intro 8927
+ 1 173
= 8929 173
imp 6 8930
all 8931
ind 6
mp 861 8933 1126
+ 1 9
= 8935 0
= 3259 173
refl 3308
law 8938
subst 8937 5 0 567 8939
addS 1 0
law 8941
subst 8936 3308 173 8940 8942
intro 8943
gen 8944
mp 8932 8934 8945
mp 7 8928 8946
intro 8947
gen 1120
mp 4 8948 8949"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 4 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) * n6) + n3) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) + (Nat.succ 0)) + n6) = 0) → False)) → False) → ((((n0 + (Nat.succ 0)) + (Nat.succ 0)) + n5) = 0)) → ((((∀ n6 : Nat, (((0 + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n3) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False)) → ((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False)) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0)))) ∧ (∃ n6 : Nat, (((((n0 + (Nat.succ 0)) + (Nat.succ 0)) * n6) + n3) = 0))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, ((((n0 + (Nat.succ 0)) + (Nat.succ 0)) + n6) = 0)) → ((((n0 + (Nat.succ 0)) + (Nat.succ 0)) + n5) = 0)) ∧ ((∃ n6 : Nat, ((0 + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0)))) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (n0 + (Nat.succ 0)))) → (((n1 = n3) → False) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (∃ n6 : Nat, ((n1 + n6) = n2))) ∧ ((∃ n6 : Nat, ((n1 + n6) = n2)) → (∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)))))))))))))))) :=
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
