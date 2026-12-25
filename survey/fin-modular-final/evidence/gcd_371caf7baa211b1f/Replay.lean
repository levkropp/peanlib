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
v n0
+ 0 1
v n6
z
s 4
+ 3 5
= 2 6
bot
imp 7 8
all 9
imp 10 8
v n3
v n2
+ 12 13
v n5
+ 15 5
= 14 16
imp 11 17
+ 6 1
= 19 0
imp 20 8
all 21
imp 22 8
= 13 4
imp 23 24
imp 25 8
imp 18 26
imp 27 8
= 16 4
v n1
+ 13 0
= 30 31
imp 29 32
+ 5 1
= 34 6
imp 35 8
all 36
imp 37 8
s 13
+ 39 1
= 40 6
imp 41 8
all 42
imp 43 8
* 6 1
+ 45 13
+ 12 15
= 46 47
imp 48 8
all 49
imp 50 8
imp 51 8
imp 44 52
imp 53 8
imp 38 54
imp 55 8
imp 33 56
imp 57 8
= 19 47
imp 59 8
all 60
imp 61 8
+ 16 1
= 63 31
imp 62 64
+ 47 1
= 66 6
imp 67 8
all 68
imp 69 8
= 1 4
imp 70 71
imp 72 8
imp 65 73
imp 74 8
s 15
+ 76 1
= 77 6
imp 78 8
all 79
imp 80 8
s 0
+ 82 1
= 83 6
imp 84 8
all 85
imp 86 8
= 0 15
imp 88 8
= 2 15
imp 90 8
all 91
imp 92 8
= 30 15
imp 94 8
imp 93 95
imp 89 96
imp 87 97
imp 81 98
imp 75 99
imp 58 100
imp 28 101
all 102
all 103
all 104
all 105
all 106
all 107"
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
= 11 113
imp 407 95
all 408
imp 409 95
imp 216 410
all 411
all 412
all 413
= 221 9
imp 415 95
all 416
imp 417 95
all 418
= 10 258
imp 420 95
all 421
imp 422 95
* 258 0
+ 424 8
= 425 20
imp 426 95
all 427
imp 428 95
imp 429 95
imp 423 430
imp 431 95
imp 432 95
all 433
imp 434 95
all 435
all 436
+ 75 0
= 438 113
imp 439 95
imp 322 440
imp 441 95
imp 442 95
all 443
imp 444 95
imp 445 95
all 446
imp 447 95
imp 225 448
all 449
all 450
= 8 1
imp 293 452
= 10 128
imp 454 95
all 455
imp 456 95
+ 383 0
= 458 128
imp 459 95
imp 457 460
imp 461 95
imp 462 95
all 463
imp 464 95
imp 299 465
imp 466 95
imp 453 467
imp 468 95
imp 442 469
all 470
all 471
all 472
all 473
imp 452 183
= 221 20
imp 476 95
all 477
imp 478 95
imp 479 445
imp 480 95
imp 475 481
imp 482 95
imp 483 95
all 484
imp 485 95
all 486
all 487
imp 334 442
imp 469 489
imp 299 490
all 491
all 492
all 493
all 494
imp 334 439
imp 469 496
all 497
all 498
all 499
all 500
= 0 20
imp 452 502
= 372 113
imp 504 95
all 505
imp 506 95
imp 507 95
imp 231 508
imp 509 95
imp 479 510
imp 511 95
imp 503 512
imp 513 95
imp 514 410
all 515
all 516
all 517
+ 362 57
= 221 519
imp 520 95
all 521
imp 522 95
= 161 519
imp 524 95
all 525
imp 526 95
imp 523 527
= 129 519
imp 529 95
all 530
imp 531 95
+ 237 57
= 345 533
imp 532 534
+ 519 0
= 536 128
imp 537 95
all 538
imp 539 95
imp 540 293
+ 113 237
= 536 542
imp 543 95
all 544
imp 545 95
+ 533 0
+ 20 128
= 547 548
imp 546 549
+ 542 0
= 551 519
imp 552 95
all 553
imp 554 95
imp 555 183
s 542
+ 557 0
+ 519 519
= 558 559
imp 560 95
all 561
imp 562 95
imp 563 105
imp 546 564
= 114 519
imp 566 95
all 567
imp 568 95
= 28 542
imp 570 95
all 571
imp 572 95
= 11 542
imp 574 95
all 575
imp 576 95
= 558 519
imp 578 95
all 579
imp 580 95
= 8 548
imp 581 582
= 128 237
hyp
= 8 237
+ 238 0
= 587 519
imp 588 95
all 589
imp 590 95
s 362
+ 592 0
v n7
+ 594 57
= 593 595
imp 596 95
all 597
imp 598 95
= 20 362
= 129 595
imp 601 95
all 602
imp 603 95
= 237 362
imp 281 605
imp 543 606
imp 604 607
imp 600 608
imp 599 609
s 594
+ 611 0
v n8
+ 613 57
= 612 614
imp 615 95
all 616
imp 617 95
= 8 594
+ 237 0
= 620 614
imp 621 95
all 622
imp 623 95
+ 595 0
+ 128 362
= 625 626
= 362 594
imp 105 628
imp 627 629
imp 624 630
imp 619 631
imp 618 632
all 633
s 613
+ 635 0
v n9
+ 637 57
= 636 638
imp 639 95
all 640
imp 641 95
= 8 613
= 114 638
imp 644 95
all 645
imp 646 95
+ 614 0
+ 20 594
= 648 649
= 594 613
imp 105 651
imp 650 652
imp 647 653
imp 643 654
imp 642 655
all 656
all 657
v n10
+ 659 57
= 236 660
imp 661 95
all 662
imp 663 95
= 8 637
= 114 660
imp 666 95
all 667
imp 668 95
+ 638 0
+ 20 113
= 670 671
= 113 637
imp 105 673
imp 672 674
imp 669 675
imp 665 676
imp 664 677
all 678
all 679
all 680
= 236 533
imp 682 95
all 683
imp 684 95
= 8 128
= 114 533
imp 687 95
all 688
imp 689 95
+ 128 57
+ 691 0
= 692 671
= 113 128
imp 105 694
imp 693 695
imp 690 696
imp 686 697
imp 685 698
all 699
all 700
all 701
all 702
= 620 128
imp 704 95
all 705
imp 706 95
= 129 237
imp 708 95
all 709
imp 710 95
= 620 8
imp 712 95
all 713
imp 714 95
= 11 237
imp 716 95
all 717
imp 718 95
= 128 0
imp 719 720
imp 715 721
spec 206 113 585
spec 722 128 723
= 587 128
imp 725 95
all 726
imp 727 95
imp 728 95
= 593 8
imp 730 95
all 731
imp 732 95
imp 733 95
= 11 362
imp 735 95
all 736
imp 737 95
imp 734 738
spec 343 128 585
spec 739 113 740
+ 533 128
s 742
+ 743 0
= 744 742
imp 745 95
all 746
imp 747 95
+ 691 113
spec 173 749 585
+ 235 238
+ 751 0
= 752 742
imp 753 95
all 754
imp 755 95
= 744 751
imp 757 95
all 758
imp 759 95
+ 519 237
s 761
+ 762 0
+ 238 592
= 763 764
imp 765 95
all 766
imp 767 95
+ 764 0
= 769 8
imp 770 95
all 771
imp 772 95
= 763 8
imp 774 95
all 775
imp 776 95
imp 773 777
imp 768 778
+ 595 362
s 780
+ 781 0
= 782 20
imp 783 95
all 784
imp 785 95
= 782 8
imp 787 95
all 788
imp 789 95
imp 109 790
imp 786 791
all 792
+ 258 235
s 749
spec 126 795 585
spec 793 794 796
spec 779 749 797
+ 795 1
= 799 794
spec 758 1 585
+ 743 1
= 802 0
* 1 8
* 57 113
* 57 128
s 57
+ 806 807
+ 805 808
+ 355 809
+ 804 810
+ 54 811
= 0 751
= 751 0
* 1 128
+ 815 57
+ 805 816
+ 355 817
+ 804 818
+ 54 819
* 1 113
+ 806 57
+ 821 822
+ 355 823
+ 804 824
+ 54 825
+ 820 826
+ 819 825
= 828 811
+ 1 1
= 830 1
* 1 237
+ 832 57
+ 806 833
+ 821 834
+ 355 835
* 57 237
+ 837 57
+ 815 838
+ 821 839
+ 355 840
+ 836 841
+ 837 807
+ 806 843
+ 821 844
+ 355 845
= 842 846
+ 54 836
+ 54 841
+ 848 849
+ 54 846
= 850 851
imp 847 852
imp 831 853
* 1 362
+ 855 57
+ 837 856
+ 815 857
+ 821 858
* 57 362
+ 860 57
+ 832 861
+ 815 862
+ 821 863
+ 859 864
= 865 8
+ 54 859
+ 54 864
+ 867 868
+ 54 8
= 869 870
imp 866 871
imp 831 872
all 873
= 830 20
* 1 594
+ 876 57
+ 860 877
+ 832 878
+ 815 879
* 57 594
+ 881 57
+ 855 882
+ 832 883
+ 815 884
+ 880 885
= 886 8
+ 54 880
+ 54 885
+ 888 889
= 890 372
imp 887 891
imp 875 892
all 893
all 894
* 1 613
+ 896 57
+ 881 897
+ 855 898
+ 832 899
+ 900 113
= 901 8
+ 54 900
+ 54 113
+ 903 904
= 905 372
imp 902 906
imp 875 907
all 908
all 909
all 910
+ 54 128
+ 912 904
= 913 372
imp 366 914
imp 875 915
all 916
all 917
all 918
all 919
+ 1 237
= 921 20
+ 912 370
= 923 372
imp 366 924
imp 922 925
all 926
all 927
all 928
all 929
all 930
spec 381 1 585
spec 931 1 932
spec 920 819 933
spec 911 825 934
spec 895 1 935
spec 874 811 936
spec 854 0 937
spec 3 1 585
mp 831 938 939
+ 818 824
= 941 810
+ 835 840
= 943 845
+ 54 835
+ 54 840
+ 945 946
+ 54 845
= 947 948
imp 944 949
imp 831 950
+ 858 863
= 952 8
+ 54 858
+ 54 863
+ 954 955
= 956 870
imp 953 957
imp 831 958
all 959
+ 879 884
= 961 8
+ 54 879
+ 54 884
+ 963 964
= 965 372
imp 962 966
imp 875 967
all 968
all 969
+ 899 113
= 971 8
+ 54 899
+ 973 904
= 974 372
imp 972 975
imp 875 976
all 977
all 978
all 979
spec 920 818 933
spec 980 824 981
spec 970 1 982
spec 960 810 983
spec 951 8 984
mp 831 985 939
+ 817 823
= 987 809
+ 834 839
= 989 844
+ 54 834
+ 54 839
+ 991 992
+ 54 844
= 993 994
imp 990 995
imp 831 996
+ 857 862
= 998 8
+ 54 857
+ 54 862
+ 1000 1001
= 1002 870
imp 999 1003
imp 831 1004
all 1005
+ 878 883
= 1007 8
+ 54 878
+ 54 883
+ 1009 1010
= 1011 372
imp 1008 1012
imp 875 1013
all 1014
all 1015
+ 898 113
= 1017 8
+ 54 898
+ 1019 904
= 1020 372
imp 1018 1021
imp 875 1022
all 1023
all 1024
all 1025
spec 920 817 933
spec 1026 823 1027
spec 1016 1 1028
spec 1006 809 1029
spec 997 20 1030
mp 831 1031 939
+ 816 822
= 1033 808
+ 57 1
= 1035 57
+ 833 838
= 1037 843
+ 61 833
+ 54 838
+ 1039 1040
+ 61 843
= 1041 1042
imp 1038 1043
imp 1036 1044
+ 856 861
= 1046 8
+ 61 856
+ 54 861
+ 1048 1049
+ 61 8
= 1050 1051
imp 1047 1052
imp 1036 1053
all 1054
= 1035 20
+ 877 882
= 1057 8
+ 61 877
+ 54 882
+ 1059 1060
= 1061 372
imp 1058 1062
imp 1056 1063
all 1064
all 1065
+ 897 113
= 1067 8
+ 61 897
+ 1069 904
= 1070 372
imp 1068 1071
imp 1056 1072
all 1073
all 1074
all 1075
+ 61 128
+ 1077 904
= 1078 372
imp 366 1079
imp 1056 1080
all 1081
all 1082
all 1083
all 1084
+ 57 237
= 1086 20
+ 1077 370
= 1088 372
imp 366 1089
imp 1087 1090
all 1091
all 1092
all 1093
all 1094
all 1095
spec 381 57 585
spec 1096 1 1097
spec 1085 816 1098
spec 1076 822 1099
spec 1066 57 1100
spec 1055 808 1101
spec 1045 113 1102
spec 3 57 585
mp 1036 1103 1104
+ 57 57
= 1106 807
+ 1 57
= 1108 57
+ 54 57
+ 61 57
+ 1110 1111
+ 61 807
= 1112 1113
imp 1107 1114
imp 1109 1115
= 1106 8
= 1112 1051
imp 1117 1118
imp 1109 1119
all 1120
= 1108 20
= 1112 372
imp 1117 1123
imp 1122 1124
all 1125
all 1126
+ 57 113
= 1128 8
+ 61 113
+ 1110 1130
= 1131 372
imp 1129 1132
imp 1122 1133
all 1134
all 1135
all 1136
+ 912 1130
= 1138 372
imp 366 1139
imp 1122 1140
all 1141
all 1142
all 1143
all 1144
spec 931 57 932
spec 1145 57 1146
spec 1137 57 1147
spec 1127 57 1148
spec 1121 807 1149
spec 1116 128 1150
spec 6 57 585
mp 1109 1151 1152
= 1106 0
s 1035
= 1155 185
refl 1155
law 1157
subst 1156 1035 57 1104 1158
addS 57 1
law 1160
subst 1154 1155 807 1159 1161
mp 1107 1153 1162
mp 1034 1105 1163
mp 988 1032 1164
mp 942 986 1165
mp 829 940 1166
= 235 826
= 258 820
+ 804 836
= 235 1170
= 238 0
+ 1170 0
= 751 1173
imp 1172 1174
imp 1171 1175
= 238 8
= 592 0
= 764 11
imp 1178 1179
imp 1177 1180
all 1181
= 592 8
+ 592 20
= 1184 11
imp 281 1185
imp 1183 1186
all 1187
all 1188
spec 351 258 585
spec 1189 235 1190
spec 1182 820 1191
spec 1176 826 1192
= 235 0
+ 57 128
= 1195 0
+ 821 816
+ 355 1197
+ 804 1198
+ 54 1199
+ 815 1
+ 805 1201
+ 355 1202
+ 804 1203
+ 54 1204
+ 1200 1205
+ 1199 1204
= 1207 819
+ 815 833
+ 821 1209
+ 355 1210
+ 832 1
+ 806 1212
+ 821 1213
+ 355 1214
+ 1211 1215
= 1216 836
+ 54 1211
+ 54 1215
+ 1218 1219
= 1220 848
imp 1217 1221
imp 831 1222
+ 832 856
+ 815 1224
+ 821 1225
+ 855 1
+ 837 1227
+ 815 1228
+ 821 1229
+ 1226 1230
= 1231 8
+ 54 1226
+ 54 1230
+ 1233 1234
= 1235 870
imp 1232 1236
imp 831 1237
all 1238
+ 855 877
+ 832 1240
+ 815 1241
+ 876 1
+ 860 1243
+ 832 1244
+ 815 1245
+ 1242 1246
= 1247 8
+ 54 1242
+ 54 1246
+ 1249 1250
= 1251 372
imp 1248 1252
imp 875 1253
all 1254
all 1255
+ 876 897
+ 855 1257
+ 832 1258
+ 1259 113
= 1260 8
+ 54 1259
+ 1262 904
= 1263 372
imp 1261 1264
imp 875 1265
all 1266
all 1267
all 1268
spec 920 1199 933
spec 1269 1204 1270
spec 1256 1 1271
spec 1239 819 1272
spec 1223 0 1273
mp 831 1274 939
+ 1198 1203
= 1276 818
+ 1210 1214
= 1278 835
+ 54 1210
+ 54 1214
+ 1280 1281
= 1282 945
imp 1279 1283
imp 831 1284
+ 1225 1229
= 1286 8
+ 54 1225
+ 54 1229
+ 1288 1289
= 1290 870
imp 1287 1291
imp 831 1292
all 1293
+ 1241 1245
= 1295 8
+ 54 1241
+ 54 1245
+ 1297 1298
= 1299 372
imp 1296 1300
imp 875 1301
all 1302
all 1303
+ 1258 113
= 1305 8
+ 54 1258
+ 1307 904
= 1308 372
imp 1306 1309
imp 875 1310
all 1311
all 1312
all 1313
spec 920 1198 933
spec 1314 1203 1315
spec 1304 1 1316
spec 1294 818 1317
spec 1285 8 1318
mp 831 1319 939
+ 1197 1202
= 1321 817
+ 1209 1213
= 1323 834
+ 54 1209
+ 54 1213
+ 1325 1326
= 1327 991
imp 1324 1328
imp 831 1329
+ 1224 1228
= 1331 8
+ 54 1224
+ 54 1228
+ 1333 1334
= 1335 870
imp 1332 1336
imp 831 1337
all 1338
+ 1240 1244
= 1340 8
+ 54 1240
+ 54 1244
+ 1342 1343
= 1344 372
imp 1341 1345
imp 875 1346
all 1347
all 1348
+ 1257 113
= 1350 8
+ 54 1257
+ 1352 904
= 1353 372
imp 1351 1354
imp 875 1355
all 1356
all 1357
all 1358
spec 920 1197 933
spec 1359 1202 1360
spec 1349 1 1361
spec 1339 817 1362
spec 1330 20 1363
mp 831 1364 939
+ 816 1201
= 1366 816
+ 833 1212
= 1368 833
+ 54 833
+ 61 1212
+ 1370 1371
= 1372 1039
imp 1369 1373
imp 1109 1374
+ 856 1227
= 1376 8
+ 54 856
+ 61 1227
+ 1378 1379
= 1380 1051
imp 1377 1381
imp 1109 1382
all 1383
+ 877 1243
= 1385 8
+ 54 877
+ 61 1243
+ 1387 1388
= 1389 372
imp 1386 1390
imp 1122 1391
all 1392
all 1393
+ 54 897
+ 1395 1130
= 1396 372
imp 1068 1397
imp 1122 1398
all 1399
all 1400
all 1401
spec 1145 816 1146
spec 1402 1201 1403
spec 1394 57 1404
spec 1384 816 1405
spec 1375 113 1406
mp 1109 1407 1152
+ 54 1
+ 1110 1409
= 1410 1110
imp 1036 1411
imp 831 1412
= 1035 8
= 1410 870
imp 1414 1415
imp 831 1416
all 1417
= 1410 372
imp 1414 1419
imp 875 1420
all 1421
all 1422
+ 1110 904
= 1424 372
imp 1129 1425
imp 875 1426
all 1427
all 1428
all 1429
spec 920 57 933
spec 1430 1 1431
spec 1423 1 1432
spec 1418 57 1433
spec 1413 128 1434
mp 831 1435 939
mp 1036 1436 1104
mp 1367 1408 1437
mp 1322 1365 1438
mp 1277 1320 1439
mp 1208 1275 1440
= 113 1205
= 57 1200
+ 804 1211
= 57 1444
+ 1444 0
= 1195 1446
imp 720 1447
imp 1445 1448
= 57 8
= 237 0
= 1086 11
imp 1451 1452
imp 1450 1453
all 1454
+ 57 20
= 1456 11
imp 281 1457
imp 1450 1458
all 1459
all 1460
spec 351 57 585
spec 1461 113 1462
spec 1455 1200 1463
spec 1449 1205 1464
= 57 1199
= 57 0
+ 804 0
= 57 1468
imp 1467 1469
spec 360 0 585
spec 359 57 1471
spec 1470 1199 1472
= 57 1198
= 57 356
imp 1467 1475
+ 821 0
= 8 1477
imp 105 1478
all 1479
spec 360 8 585
spec 1480 57 1481
spec 1476 1198 1482
= 57 1197
= 57 1477
imp 1467 1485
+ 815 0
= 8 1487
imp 105 1488
all 1489
spec 360 20 585
spec 1490 57 1491
spec 1486 1197 1492
= 57 816
= 57 1487
imp 1467 1495
+ 832 0
= 8 1497
imp 105 1498
all 1499
spec 360 113 585
spec 1500 57 1501
spec 1496 816 1502
= 57 57
= 57 1497
imp 1467 1505
+ 855 0
= 8 1507
imp 105 1508
all 1509
spec 360 128 585
spec 1510 57 1511
spec 1506 57 1512
refl 57
law 1514
mp 1504 1513 1515
mp 1494 1503 1516
mp 1484 1493 1517
mp 1474 1483 1518
mp 1466 1473 1519
mp 1443 1465 1520
+ 804 1215
= 0 1522
= 1522 0
+ 1 113
spec 6 113 585
+ 1 1204
+ 1 1215
= 1528 5
= 1215 0
+ 1 1203
+ 1 1214
= 1532 5
= 1214 0
+ 1 1202
+ 1 1213
= 1536 5
= 1213 0
+ 113 1
add0 113
law 1540
+ 113 1201
+ 128 1212
= 1543 129
= 1212 0
add0 1
law 1546
= 1212 2
spec 55 128 585
refl 1201
law 1550
subst 1548 815 1 1549 1551
subst 1545 830 1 1547 1552
refl 1542
law 1554
subst 1544 1201 1 1553 1555
+ 0 1212
= 1213 1557
spec 62 113 585
refl 1202
law 1560
subst 1558 805 113 1559 1561
subst 1538 1542 1539 1556 1562
subst 1538 1539 113 1541 1563
refl 1535
law 1565
subst 1537 1202 113 1564 1566
+ 0 1213
= 1214 1568
spec 55 20 585
refl 1203
law 1571
subst 1569 355 1 1570 1572
subst 1534 1535 1525 1567 1573
subst 1534 1525 113 1526 1574
refl 1531
law 1576
subst 1533 1203 113 1575 1577
+ 0 1214
= 1215 1579
spec 55 8 585
refl 1204
law 1582
subst 1580 804 1 1581 1583
subst 1530 1531 1525 1578 1584
subst 1530 1525 113 1526 1585
refl 1527
law 1587
subst 1529 1204 113 1586 1588
+ 0 1215
= 1522 1590
spec 55 0 585
refl 1205
law 1593
subst 1591 54 1 1592 1594
subst 1524 1527 1525 1589 1595
subst 1524 1525 113 1526 1596
subst 1523 1205 113 1597 1594
mp 1442 1521 1598
subst 1196 1206 820 1441 1599
spec 353 113 585
subst 1194 1128 820 1600 1601
mp 1169 1193 1602
= 1086 0
+ 806 1
+ 821 1605
+ 355 1606
+ 804 1607
+ 54 1608
+ 1200 1609
+ 1199 1608
= 1611 825
+ 837 1
+ 815 1613
+ 821 1614
+ 355 1615
+ 1211 1616
= 1617 841
+ 54 1616
+ 1218 1619
= 1620 849
imp 1618 1621
imp 831 1622
+ 860 1
+ 832 1624
+ 815 1625
+ 821 1626
+ 1226 1627
= 1628 8
+ 54 1627
+ 1233 1630
= 1631 870
imp 1629 1632
imp 831 1633
all 1634
+ 881 1
+ 855 1636
+ 832 1637
+ 815 1638
+ 1242 1639
= 1640 8
+ 54 1639
+ 1249 1642
= 1643 372
imp 1641 1644
imp 875 1645
all 1646
all 1647
spec 1269 1608 1270
spec 1648 1 1649
spec 1635 825 1650
spec 1623 0 1651
mp 831 1652 939
+ 1198 1607
= 1654 824
+ 1210 1615
= 1656 840
+ 54 1615
+ 1280 1658
= 1659 946
imp 1657 1660
imp 831 1661
+ 1225 1626
= 1663 8
+ 54 1626
+ 1288 1665
= 1666 870
imp 1664 1667
imp 831 1668
all 1669
+ 1241 1638
= 1671 8
+ 54 1638
+ 1297 1673
= 1674 372
imp 1672 1675
imp 875 1676
all 1677
all 1678
spec 1314 1607 1315
spec 1679 1 1680
spec 1670 824 1681
spec 1662 8 1682
mp 831 1683 939
+ 1197 1606
= 1685 823
+ 1209 1614
= 1687 839
+ 54 1614
+ 1325 1689
= 1690 992
imp 1688 1691
imp 831 1692
+ 1224 1625
= 1694 8
+ 54 1625
+ 1333 1696
= 1697 870
imp 1695 1698
imp 831 1699
all 1700
+ 1240 1637
= 1702 8
+ 54 1637
+ 1342 1704
= 1705 372
imp 1703 1706
imp 875 1707
all 1708
all 1709
spec 1359 1606 1360
spec 1710 1 1711
spec 1701 823 1712
spec 1693 20 1713
mp 831 1714 939
+ 816 1605
= 1716 822
+ 833 1613
= 1718 838
+ 54 1613
+ 1370 1720
= 1721 1040
imp 1719 1722
imp 831 1723
+ 856 1624
= 1725 8
+ 54 1624
+ 1378 1727
= 1728 870
imp 1726 1729
imp 831 1730
all 1731
+ 877 1636
= 1733 8
+ 54 1636
+ 1387 1735
= 1736 372
imp 1734 1737
imp 875 1738
all 1739
all 1740
+ 1395 904
= 1742 372
imp 1068 1743
imp 875 1744
all 1745
all 1746
all 1747
spec 920 816 933
spec 1748 1605 1749
spec 1741 1 1750
spec 1732 822 1751
spec 1724 113 1752
mp 831 1753 939
+ 61 1
+ 1110 1755
= 1756 1111
imp 1036 1757
imp 1109 1758
= 1756 1051
imp 1414 1760
imp 1109 1761
all 1762
= 1756 372
imp 1414 1764
imp 1122 1765
all 1766
all 1767
spec 1137 1 1147
spec 1768 57 1769
spec 1763 57 1770
spec 1759 128 1771
mp 1109 1772 1152
mp 1036 1773 1104
mp 1717 1754 1774
mp 1686 1715 1775
mp 1655 1684 1776
mp 1612 1653 1777
= 128 1609
= 1086 1446
imp 1451 1780
imp 1445 1781
= 362 0
+ 57 362
= 1784 11
imp 1783 1785
imp 1450 1786
all 1787
spec 1461 128 1462
spec 1788 1200 1789
spec 1782 1609 1790
mp 1443 1791 1520
+ 804 1616
= 0 1793
= 1793 0
+ 1 128
spec 6 128 585
+ 1 1608
+ 1 1616
= 1799 5
= 1616 0
+ 1 1607
+ 1 1615
= 1803 5
= 1615 0
+ 1 1606
+ 1 1614
= 1807 5
= 1614 0
+ 1 1605
+ 1 1613
= 1811 5
= 1613 0
+ 128 1
add0 128
law 1815
= 1613 2
spec 62 128 585
refl 1605
law 1819
subst 1817 806 128 1818 1820
subst 1813 1814 128 1816 1821
refl 1810
law 1823
subst 1812 1605 128 1822 1824
+ 0 1613
= 1614 1826
spec 55 113 585
refl 1606
law 1829
subst 1827 821 1 1828 1830
subst 1809 1810 1796 1825 1831
subst 1809 1796 128 1797 1832
refl 1806
law 1834
subst 1808 1606 128 1833 1835
+ 0 1614
= 1615 1837
refl 1607
law 1839
subst 1838 355 1 1570 1840
subst 1805 1806 1796 1836 1841
subst 1805 1796 128 1797 1842
refl 1802
law 1844
subst 1804 1607 128 1843 1845
+ 0 1615
= 1616 1847
refl 1608
law 1849
subst 1848 804 1 1581 1850
subst 1801 1802 1796 1846 1851
subst 1801 1796 128 1797 1852
refl 1798
law 1854
subst 1800 1608 128 1853 1855
+ 0 1616
= 1793 1857
refl 1609
law 1859
subst 1858 54 1 1592 1860
subst 1795 1798 1796 1856 1861
subst 1795 1796 128 1797 1862
subst 1794 1609 128 1863 1860
mp 1779 1792 1864
subst 1604 1610 826 1778 1865
spec 353 128 585
subst 1172 1195 826 1866 1867
mp 1168 1603 1868
subst 814 827 812 1167 1869
refl 794
law 1871
subst 813 794 812 1870 1872
+ 821 1201
+ 355 1874
+ 804 1875
+ 54 1876
+ 812 1877
+ 811 1876
= 1879 811
+ 815 1212
+ 821 1881
+ 355 1882
+ 846 1883
= 1884 846
+ 54 1883
+ 851 1886
= 1887 851
imp 1885 1888
imp 831 1889
+ 860 807
+ 837 1891
+ 815 1892
+ 821 1893
+ 832 1227
+ 815 1895
+ 821 1896
+ 1894 1897
= 1898 8
+ 54 1894
+ 54 1897
+ 1900 1901
= 1902 870
imp 1899 1903
imp 831 1904
all 1905
+ 881 807
+ 860 1907
+ 832 1908
+ 815 1909
+ 855 1243
+ 832 1911
+ 815 1912
+ 1910 1913
= 1914 8
+ 54 1910
+ 54 1913
+ 1916 1917
= 1918 372
imp 1915 1919
imp 875 1920
all 1921
all 1922
* 57 613
+ 1924 807
+ 881 1925
+ 855 1926
+ 832 1927
+ 1928 113
= 1929 8
+ 54 1928
+ 1931 904
= 1932 372
imp 1930 1933
imp 875 1934
all 1935
all 1936
all 1937
spec 920 811 933
spec 1938 1876 1939
spec 1923 1 1940
spec 1906 811 1941
spec 1890 0 1942
mp 831 1943 939
+ 810 1875
= 1945 810
+ 845 1882
= 1947 845
+ 54 1882
+ 948 1949
= 1950 948
imp 1948 1951
imp 831 1952
+ 1893 1896
= 1954 8
+ 54 1893
+ 54 1896
+ 1956 1957
= 1958 870
imp 1955 1959
imp 831 1960
all 1961
+ 1909 1912
= 1963 8
+ 54 1909
+ 54 1912
+ 1965 1966
= 1967 372
imp 1964 1968
imp 875 1969
all 1970
all 1971
+ 1927 113
= 1973 8
+ 54 1927
+ 1975 904
= 1976 372
imp 1974 1977
imp 875 1978
all 1979
all 1980
all 1981
spec 920 810 933
spec 1982 1875 1983
spec 1972 1 1984
spec 1962 810 1985
spec 1953 8 1986
mp 831 1987 939
+ 809 1874
= 1989 809
+ 844 1881
= 1991 844
+ 54 1881
+ 994 1993
= 1994 994
imp 1992 1995
imp 831 1996
+ 1892 1895
= 1998 8
+ 54 1892
+ 54 1895
+ 2000 2001
= 2002 870
imp 1999 2003
imp 831 2004
all 2005
+ 1908 1911
= 2007 8
+ 54 1908
+ 54 1911
+ 2009 2010
= 2011 372
imp 2008 2012
imp 875 2013
all 2014
all 2015
+ 1926 113
= 2017 8
+ 54 1926
+ 2019 904
= 2020 372
imp 2018 2021
imp 875 2022
all 2023
all 2024
all 2025
spec 920 809 933
spec 2026 1874 2027
spec 2016 1 2028
spec 2006 809 2029
spec 1997 20 2030
mp 831 2031 939
+ 808 1201
= 2033 808
+ 843 1212
= 2035 843
+ 54 1212
+ 1042 2037
= 2038 1042
imp 2036 2039
imp 1036 2040
+ 1891 1227
= 2042 8
+ 61 1891
+ 54 1227
+ 2044 2045
= 2046 1051
imp 2043 2047
imp 1036 2048
all 2049
+ 1907 1243
= 2051 8
+ 61 1907
+ 54 1243
+ 2053 2054
= 2055 372
imp 2052 2056
imp 1056 2057
all 2058
all 2059
+ 1925 113
= 2061 8
+ 61 1925
+ 2063 904
= 2064 372
imp 2062 2065
imp 1056 2066
all 2067
all 2068
all 2069
spec 1085 808 1098
spec 2070 1201 2071
spec 2060 57 2072
spec 2050 808 2073
spec 2041 113 2074
mp 1036 2075 1104
+ 807 1
= 2077 807
+ 1113 1409
= 2079 1113
imp 2078 2080
imp 1036 2081
= 2077 8
= 2079 1051
imp 2083 2084
imp 1036 2085
all 2086
= 2079 372
imp 2083 2088
imp 1056 2089
all 2090
all 2091
+ 807 113
= 2093 8
+ 1113 904
= 2095 372
imp 2094 2096
imp 1056 2097
all 2098
all 2099
all 2100
spec 1085 807 1098
spec 2101 1 2102
spec 2092 57 2103
spec 2087 807 2104
spec 2082 128 2105
mp 1036 2106 1104
spec 3 807 585
mp 2078 2107 2108
mp 2034 2076 2109
mp 1990 2032 2110
mp 1946 1988 2111
mp 1880 1944 2112
= 1 1877
= 795 812
+ 804 846
= 743 2116
= 1 0
+ 2116 0
= 802 2119
imp 2118 2120
imp 2117 2121
= 762 8
+ 762 1
= 2124 11
imp 2118 2125
imp 2123 2126
all 2127
= 781 8
+ 781 20
= 2130 11
imp 281 2131
imp 2129 2132
all 2133
all 2134
spec 351 795 585
spec 2135 1 2136
spec 2128 812 2137
spec 2122 1877 2138
= 743 0
+ 57 749
+ 57 742
= 2142 0
+ 805 822
+ 355 2144
+ 804 2145
+ 54 2146
+ 1200 2147
+ 1199 2146
= 2149 811
+ 806 838
+ 821 2151
+ 355 2152
+ 1211 2153
= 2154 846
+ 54 2153
+ 1218 2156
= 2157 851
imp 2155 2158
imp 831 2159
+ 837 861
+ 815 2161
+ 821 2162
+ 1226 2163
= 2164 8
+ 54 2163
+ 1233 2166
= 2167 870
imp 2165 2168
imp 831 2169
all 2170
+ 860 882
+ 832 2172
+ 815 2173
+ 1242 2174
= 2175 8
+ 54 2174
+ 1249 2177
= 2178 372
imp 2176 2179
imp 875 2180
all 2181
all 2182
spec 1269 2146 1270
spec 2183 1 2184
spec 2171 811 2185
spec 2160 0 2186
mp 831 2187 939
+ 1198 2145
= 2189 810
+ 1210 2152
= 2191 845
+ 54 2152
+ 1280 2193
= 2194 948
imp 2192 2195
imp 831 2196
+ 1225 2162
= 2198 8
+ 54 2162
+ 1288 2200
= 2201 870
imp 2199 2202
imp 831 2203
all 2204
+ 1241 2173
= 2206 8
+ 54 2173
+ 1297 2208
= 2209 372
imp 2207 2210
imp 875 2211
all 2212
all 2213
spec 1314 2145 1315
spec 2214 1 2215
spec 2205 810 2216
spec 2197 8 2217
mp 831 2218 939
+ 1197 2144
= 2220 809
+ 1209 2151
= 2222 844
+ 54 2151
+ 1325 2224
= 2225 994
imp 2223 2226
imp 831 2227
+ 1224 2161
= 2229 8
+ 54 2161
+ 1333 2231
= 2232 870
imp 2230 2233
imp 831 2234
all 2235
+ 1240 2172
= 2237 8
+ 54 2172
+ 1342 2239
= 2240 372
imp 2238 2241
imp 875 2242
all 2243
all 2244
spec 1359 2144 1360
spec 2245 1 2246
spec 2236 809 2247
spec 2228 20 2248
mp 831 2249 939
+ 61 838
+ 1370 2251
= 2252 1042
imp 1038 2253
imp 1109 2254
+ 61 861
+ 1378 2256
= 2257 1051
imp 1047 2258
imp 1109 2259
all 2260
+ 61 882
+ 1387 2262
= 2263 372
imp 1058 2264
imp 1122 2265
all 2266
all 2267
spec 1402 822 1403
spec 2268 57 2269
spec 2261 808 2270
spec 2255 113 2271
mp 1109 2272 1152
mp 1034 2273 1163
mp 2221 2250 2274
mp 2190 2219 2275
mp 2150 2188 2276
= 749 2147
= 742 0
= 2142 1446
imp 2279 2280
imp 1445 2281
= 761 0
+ 57 761
= 2284 11
imp 2283 2285
imp 1450 2286
all 2287
spec 1461 749 1462
spec 2288 1200 2289
spec 2282 2147 2290
mp 1443 2291 1520
+ 826 1205
+ 825 1204
= 2294 2146
+ 841 1215
= 2296 2153
+ 849 1219
= 2298 2156
imp 2297 2299
imp 831 2300
+ 864 1230
= 2302 8
+ 868 1234
= 2304 870
imp 2303 2305
imp 831 2306
all 2307
+ 885 1246
= 2309 8
+ 889 1250
= 2311 372
imp 2310 2312
imp 875 2313
all 2314
all 2315
+ 1924 57
+ 876 2317
+ 855 2318
+ 832 2319
+ 2320 113
= 2321 8
+ 54 2320
+ 2323 904
= 2324 372
imp 2322 2325
imp 875 2326
all 2327
all 2328
all 2329
spec 920 825 933
spec 2330 1204 2331
spec 2316 1 2332
spec 2308 2146 2333
spec 2301 0 2334
mp 831 2335 939
+ 824 1203
= 2337 2145
+ 840 1214
= 2339 2152
+ 946 1281
= 2341 2193
imp 2340 2342
imp 831 2343
+ 863 1229
= 2345 8
+ 955 1289
= 2347 870
imp 2346 2348
imp 831 2349
all 2350
+ 884 1245
= 2352 8
+ 964 1298
= 2354 372
imp 2353 2355
imp 875 2356
all 2357
all 2358
+ 2319 113
= 2360 8
+ 54 2319
+ 2362 904
= 2363 372
imp 2361 2364
imp 875 2365
all 2366
all 2367
all 2368
spec 920 824 933
spec 2369 1203 2370
spec 2359 1 2371
spec 2351 2145 2372
spec 2344 8 2373
mp 831 2374 939
+ 823 1202
= 2376 2144
+ 839 1213
= 2378 2151
+ 992 1326
= 2380 2224
imp 2379 2381
imp 831 2382
+ 862 1228
= 2384 8
+ 1001 1334
= 2386 870
imp 2385 2387
imp 831 2388
all 2389
+ 883 1244
= 2391 8
+ 1010 1343
= 2393 372
imp 2392 2394
imp 875 2395
all 2396
all 2397
+ 2318 113
= 2399 8
+ 54 2318
+ 2401 904
= 2402 372
imp 2400 2403
imp 875 2404
all 2405
all 2406
all 2407
spec 920 823 933
spec 2408 1202 2409
spec 2398 1 2410
spec 2390 2144 2411
spec 2383 20 2412
mp 831 2413 939
+ 822 1201
= 2415 822
+ 838 1212
= 2417 838
+ 1040 1371
= 2419 2251
imp 2418 2420
imp 1109 2421
+ 861 1227
= 2423 8
+ 1049 1379
= 2425 1051
imp 2424 2426
imp 1109 2427
all 2428
+ 882 1243
= 2430 8
+ 1060 1388
= 2432 372
imp 2431 2433
imp 1122 2434
all 2435
all 2436
+ 2317 113
= 2438 8
+ 54 2317
+ 2440 1130
= 2441 372
imp 2439 2442
imp 1122 2443
all 2444
all 2445
all 2446
spec 1145 822 1146
spec 2447 1201 2448
spec 2437 57 2449
spec 2429 822 2450
spec 2422 113 2451
mp 1109 2452 1152
+ 1111 1409
= 2454 1111
imp 1036 2455
imp 1036 2456
= 2454 1051
imp 1414 2458
imp 1036 2459
all 2460
= 2454 372
imp 1414 2462
imp 1056 2463
all 2464
all 2465
+ 1111 904
= 2467 372
imp 1129 2468
imp 1056 2469
all 2470
all 2471
all 2472
spec 1085 57 1098
spec 2473 1 2474
spec 2466 57 2475
spec 2461 57 2476
spec 2457 128 2477
mp 1036 2478 1104
mp 1036 2479 1104
mp 2416 2453 2480
mp 2377 2414 2481
mp 2338 2375 2482
mp 2295 2336 2483
= 691 826
+ 804 841
= 533 2486
+ 2486 0
= 742 2488
imp 720 2489
imp 2487 2490
= 519 8
= 761 11
imp 1451 2493
imp 2492 2494
all 2495
= 595 8
+ 595 20
= 2498 11
imp 281 2499
imp 2497 2500
all 2501
all 2502
spec 351 691 585
spec 2503 113 2504
spec 2496 826 2505
spec 2491 1205 2506
= 533 0
+ 1609 1200
+ 1608 1199
= 2510 825
+ 1616 1211
= 2512 841
+ 1619 1218
= 2514 849
imp 2513 2515
imp 831 2516
+ 1627 1226
= 2518 8
+ 1630 1233
= 2520 870
imp 2519 2521
imp 831 2522
all 2523
+ 1639 1242
= 2525 8
+ 1642 1249
= 2527 372
imp 2526 2528
imp 875 2529
all 2530
all 2531
+ 1924 1
+ 876 2533
+ 855 2534
+ 832 2535
+ 2536 113
= 2537 8
+ 54 2536
+ 2539 904
= 2540 372
imp 2538 2541
imp 875 2542
all 2543
all 2544
all 2545
spec 920 1608 933
spec 2546 1199 2547
spec 2532 1 2548
spec 2524 825 2549
spec 2517 0 2550
mp 831 2551 939
+ 1607 1198
= 2553 824
+ 1615 1210
= 2555 840
+ 1658 1280
= 2557 946
imp 2556 2558
imp 831 2559
+ 1626 1225
= 2561 8
+ 1665 1288
= 2563 870
imp 2562 2564
imp 831 2565
all 2566
+ 1638 1241
= 2568 8
+ 1673 1297
= 2570 372
imp 2569 2571
imp 875 2572
all 2573
all 2574
+ 2535 113
= 2576 8
+ 54 2535
+ 2578 904
= 2579 372
imp 2577 2580
imp 875 2581
all 2582
all 2583
all 2584
spec 920 1607 933
spec 2585 1198 2586
spec 2575 1 2587
spec 2567 824 2588
spec 2560 8 2589
mp 831 2590 939
+ 1606 1197
= 2592 823
+ 1614 1209
= 2594 839
+ 1689 1325
= 2596 992
imp 2595 2597
imp 831 2598
+ 1625 1224
= 2600 8
+ 1696 1333
= 2602 870
imp 2601 2603
imp 831 2604
all 2605
+ 1637 1240
= 2607 8
+ 1704 1342
= 2609 372
imp 2608 2610
imp 875 2611
all 2612
all 2613
+ 2534 113
= 2615 8
+ 54 2534
+ 2617 904
= 2618 372
imp 2616 2619
imp 875 2620
all 2621
all 2622
all 2623
spec 920 1606 933
spec 2624 1197 2625
spec 2614 1 2626
spec 2606 823 2627
spec 2599 20 2628
mp 831 2629 939
+ 1605 816
= 2631 822
+ 1613 833
= 2633 838
+ 1720 1370
= 2635 1040
imp 2634 2636
imp 831 2637
+ 1624 856
= 2639 8
+ 1727 1378
= 2641 870
imp 2640 2642
imp 831 2643
all 2644
+ 1636 877
= 2646 8
+ 1735 1387
= 2648 372
imp 2647 2649
imp 875 2650
all 2651
all 2652
+ 2533 113
= 2654 8
+ 54 2533
+ 2656 904
= 2657 372
imp 2655 2658
imp 875 2659
all 2660
all 2661
all 2662
spec 920 1605 933
spec 2663 816 2664
spec 2653 1 2665
spec 2645 822 2666
spec 2638 113 2667
mp 831 2668 939
+ 1755 1110
= 2670 1111
imp 1109 2671
imp 1036 2672
= 1108 8
= 2670 1051
imp 2674 2675
imp 1036 2676
all 2677
= 2670 372
imp 2674 2679
imp 1056 2680
all 2681
all 2682
= 1525 8
+ 1755 904
= 2685 372
imp 2684 2686
imp 1056 2687
all 2688
all 2689
all 2690
spec 1085 1 1098
spec 2691 57 2692
spec 2683 57 2693
spec 2678 57 2694
spec 2673 128 2695
mp 1036 2696 1104
mp 1109 2697 1152
mp 2632 2669 2698
mp 2593 2630 2699
mp 2554 2591 2700
mp 2511 2552 2701
= 237 1793
+ 1793 0
= 533 2704
imp 1467 2705
imp 2703 2706
= 362 8
= 519 11
imp 1467 2709
imp 2708 2710
all 2711
= 594 8
+ 594 20
= 2714 11
imp 281 2715
imp 2713 2716
all 2717
all 2718
spec 351 128 585
spec 2719 57 2720
spec 2712 1609 2721
spec 2707 1200 2722
mp 1779 2723 1864
mp 1443 2724 1520
subst 2508 2509 826 2702 2725
mp 2485 2507 2726
mp 1442 2727 1598
subst 2279 2293 2147 2484 2728
mp 2278 2292 2729
subst 2143 2148 812 2277 2730
spec 353 749 585
subst 2140 2141 812 2731 2732
mp 2115 2139 2733
= 1 1876
= 1 1468
imp 2118 2736
spec 359 1 1471
spec 2737 1876 2738
= 1 1875
= 1 356
imp 2118 2741
spec 1480 1 1481
spec 2742 1875 2743
= 1 1874
= 1 1477
imp 2118 2746
spec 1490 1 1491
spec 2747 1874 2748
= 1 1201
= 1 1487
imp 2118 2751
spec 1500 1 1501
spec 2752 1201 2753
= 1 1
= 1 1497
imp 2118 2756
spec 1510 1 1511
spec 2757 1 2758
refl 1
law 2760
mp 2755 2759 2761
mp 2750 2754 2762
mp 2745 2749 2763
mp 2740 2744 2764
mp 2735 2739 2765
mp 2114 2734 2766
subst 803 1878 812 2113 2767
subst 803 812 794 1873 2768
mp 800 801 2769
intro 2770
mp 760 798 2771
+ 519 8
= 769 2773
imp 2774 95
all 2775
imp 2776 95
imp 733 2777
imp 591 2778
+ 1184 0
+ 595 8
= 2780 2781
imp 2782 95
all 2783
imp 2784 95
imp 109 2785
imp 599 2786
all 2787
= 612 113
imp 2789 95
all 2790
imp 2791 95
+ 611 20
+ 2793 0
= 2794 136
imp 2795 95
all 2796
imp 2797 95
imp 109 2798
imp 2792 2799
all 2800
all 2801
spec 145 258 585
spec 2802 691 2803
spec 2788 235 2804
spec 2779 113 2805
mp 685 2806 585
mp 728 2807 585
mp 756 2772 2808
mp 748 750 2809
intro 2810
mp 729 741 2811
mp 711 724 2812
= 236 237
imp 2814 95
all 2815
imp 2816 95
imp 2817 95
= 587 8
imp 2819 95
all 2820
imp 2821 95
imp 2822 95
imp 2823 719
spec 343 113 585
spec 2824 128 2825
+ 20 533
+ 113 128
+ 2827 2828
+ 2829 8
+ 2830 237
s 2831
+ 2832 0
= 2833 2831
imp 2834 95
all 2835
imp 2836 95
+ 8 691
+ 2838 671
+ 2839 0
+ 2840 128
spec 173 2841 585
+ 237 113
+ 533 8
+ 2843 2844
+ 2845 20
+ 2846 235
+ 2847 0
= 2848 2831
imp 2849 95
all 2850
imp 2851 95
= 2833 2847
imp 2853 95
all 2854
imp 2855 95
+ 113 519
+ 128 237
+ 2857 2858
+ 2859 20
+ 2860 362
s 2861
+ 2862 0
+ 362 128
+ 519 20
+ 2864 2865
+ 2866 113
+ 2867 238
= 2863 2868
imp 2869 95
all 2870
imp 2871 95
+ 2868 0
= 2873 8
imp 2874 95
all 2875
imp 2876 95
= 2863 8
imp 2878 95
all 2879
imp 2880 95
imp 2877 2881
imp 2872 2882
+ 128 595
+ 237 362
+ 2884 2885
+ 2886 113
+ 2887 594
s 2888
+ 2889 0
= 2890 20
imp 2891 95
all 2892
imp 2893 95
= 2890 8
imp 2895 95
all 2896
imp 2897 95
imp 109 2898
imp 2894 2899
all 2900
+ 134 692
+ 2902 8
+ 2903 258
s 2841
spec 126 2905 585
spec 2901 2904 2906
spec 2883 2841 2907
+ 2905 1
= 2909 2904
spec 2854 1 585
+ 2832 1
= 2912 0
* 57 8
* 57 20
* 807 128
+ 2916 807
+ 805 2917
+ 2915 2918
+ 2914 2919
+ 61 2920
= 0 2847
= 2847 0
+ 2916 57
+ 821 2924
+ 2915 2925
+ 2914 2926
+ 61 2927
+ 2928 820
+ 2927 819
= 2930 2920
* 807 237
+ 2932 57
+ 815 2933
+ 805 2934
+ 2915 2935
+ 2936 836
+ 2932 807
+ 806 2938
+ 805 2939
+ 2915 2940
= 2937 2941
+ 61 2936
+ 2943 848
+ 61 2941
= 2944 2945
imp 2942 2946
imp 1036 2947
* 807 362
+ 2949 57
+ 832 2950
+ 806 2951
+ 805 2952
+ 2953 859
= 2954 8
+ 61 2953
+ 2956 867
= 2957 1051
imp 2955 2958
imp 1036 2959
all 2960
* 807 594
+ 2962 57
+ 855 2963
+ 837 2964
+ 806 2965
+ 2966 880
= 2967 8
+ 61 2966
+ 2969 888
= 2970 372
imp 2968 2971
imp 1056 2972
all 2973
all 2974
* 807 613
+ 2976 57
+ 876 2977
+ 860 2978
+ 837 2979
+ 2980 113
= 2981 8
+ 61 2980
+ 2983 904
= 2984 372
imp 2982 2985
imp 1056 2986
all 2987
all 2988
all 2989
spec 1085 2927 1098
spec 2990 819 2991
spec 2975 57 2992
spec 2961 2920 2993
spec 2948 0 2994
mp 1036 2995 1104
+ 2926 818
= 2997 2919
+ 2935 835
= 2999 2940
+ 61 2935
+ 3001 945
+ 61 2940
= 3002 3003
imp 3000 3004
imp 1036 3005
+ 2952 858
= 3007 8
+ 61 2952
+ 3009 954
= 3010 1051
imp 3008 3011
imp 1036 3012
all 3013
+ 2965 879
= 3015 8
+ 61 2965
+ 3017 963
= 3018 372
imp 3016 3019
imp 1056 3020
all 3021
all 3022
+ 2979 113
= 3024 8
+ 61 2979
+ 3026 904
= 3027 372
imp 3025 3028
imp 1056 3029
all 3030
all 3031
all 3032
spec 1085 2926 1098
spec 3033 818 3034
spec 3023 57 3035
spec 3014 2919 3036
spec 3006 8 3037
mp 1036 3038 1104
+ 2925 817
= 3040 2918
+ 2934 834
= 3042 2939
+ 61 2934
+ 3044 991
+ 61 2939
= 3045 3046
imp 3043 3047
imp 1036 3048
+ 2951 857
= 3050 8
+ 61 2951
+ 3052 1000
= 3053 1051
imp 3051 3054
imp 1036 3055
all 3056
+ 2964 878
= 3058 8
+ 61 2964
+ 3060 1009
= 3061 372
imp 3059 3062
imp 1056 3063
all 3064
all 3065
+ 2978 113
= 3067 8
+ 61 2978
+ 3069 904
= 3070 372
imp 3068 3071
imp 1056 3072
all 3073
all 3074
all 3075
spec 1085 2925 1098
spec 3076 817 3077
spec 3066 57 3078
spec 3057 2918 3079
spec 3049 20 3080
mp 1036 3081 1104
+ 2924 816
= 3083 2917
+ 2933 833
= 3085 2938
+ 54 2933
+ 3087 1039
+ 61 2938
= 3088 3089
imp 3086 3090
imp 1109 3091
+ 2950 856
= 3093 8
+ 54 2950
+ 3095 1048
= 3096 1051
imp 3094 3097
imp 1109 3098
all 3099
+ 2963 877
= 3101 8
+ 54 2963
+ 3103 1059
= 3104 372
imp 3102 3105
imp 1122 3106
all 3107
all 3108
+ 2977 113
= 3110 8
+ 54 2977
+ 3112 1130
= 3113 372
imp 3111 3114
imp 1122 3115
all 3116
all 3117
all 3118
spec 1145 2924 1146
spec 3119 816 3120
spec 3109 57 3121
spec 3100 2917 3122
spec 3092 113 3123
mp 1109 3124 1152
* 807 0
+ 3126 57
+ 3127 1110
+ 3126 807
= 3128 3129
imp 1107 3130
imp 2078 3131
+ 3126 8
= 3128 3133
imp 1117 3134
imp 2078 3135
all 3136
= 2077 20
= 3128 372
imp 1117 3139
imp 3138 3140
all 3141
all 3142
+ 3127 904
= 3144 372
imp 1129 3145
imp 3138 3146
all 3147
all 3148
all 3149
+ 3126 128
+ 3151 904
= 3152 372
imp 366 3153
imp 3138 3154
all 3155
all 3156
all 3157
all 3158
+ 807 237
= 3160 20
+ 3151 370
= 3162 372
imp 366 3163
imp 3161 3164
all 3165
all 3166
all 3167
all 3168
all 3169
spec 381 807 585
spec 3170 1 3171
spec 3159 57 3172
spec 3150 57 3173
spec 3143 807 3174
spec 3137 807 3175
spec 3132 128 3176
mp 2078 3177 2108
mp 1107 3178 1162
mp 3084 3125 3179
mp 3041 3082 3180
mp 2998 3039 3181
mp 2931 2996 3182
= 2903 2928
+ 2914 2936
= 2846 3185
+ 3185 0
= 2847 3187
imp 1194 3188
imp 3186 3189
= 2867 8
= 2868 11
imp 1172 3192
imp 3191 3193
all 3194
+ 594 237
+ 595 113
+ 3196 3197
+ 3198 128
= 3199 8
+ 3199 20
= 3201 11
imp 281 3202
imp 3200 3203
all 3204
all 3205
spec 351 2903 585
spec 3206 258 3207
spec 3195 2928 3208
spec 3190 820 3209
= 2846 0
+ 804 2926
+ 61 3212
+ 2914 1875
+ 54 3214
+ 3213 3215
+ 3212 3214
= 3217 2927
+ 355 2935
+ 2915 1882
+ 3219 3220
= 3221 2936
+ 61 3219
+ 54 3220
+ 3223 3224
= 3225 2943
imp 3222 3226
imp 1036 3227
+ 821 2952
+ 805 1896
+ 3229 3230
= 3231 8
+ 61 3229
+ 54 3230
+ 3233 3234
= 3235 1051
imp 3232 3236
imp 1036 3237
all 3238
+ 815 2965
+ 806 1912
+ 3240 3241
= 3242 8
+ 61 3240
+ 54 3241
+ 3244 3245
= 3246 372
imp 3243 3247
imp 1056 3248
all 3249
all 3250
+ 832 2979
+ 3252 113
= 3253 8
+ 61 3252
+ 3255 904
= 3256 372
imp 3254 3257
imp 1056 3258
all 3259
all 3260
all 3261
spec 1085 3212 1098
spec 3262 3214 3263
spec 3251 57 3264
spec 3239 2927 3265
spec 3228 0 3266
mp 1036 3267 1104
+ 2926 1875
= 3269 2926
+ 2935 1882
= 3271 2935
+ 54 2935
+ 61 1882
+ 3273 3274
= 3275 3001
imp 3272 3276
imp 1109 3277
+ 2952 1896
= 3279 8
+ 54 2952
+ 61 1896
+ 3281 3282
= 3283 1051
imp 3280 3284
imp 1109 3285
all 3286
+ 2965 1912
= 3288 8
+ 54 2965
+ 61 1912
+ 3290 3291
= 3292 372
imp 3289 3293
imp 1122 3294
all 3295
all 3296
+ 54 2979
+ 3298 1130
= 3299 372
imp 3025 3300
imp 1122 3301
all 3302
all 3303
all 3304
spec 1145 2926 1146
spec 3305 1875 3306
spec 3297 57 3307
spec 3287 2926 3308
spec 3278 8 3309
mp 1109 3310 1152
+ 2925 1874
= 3312 2925
+ 2934 1881
= 3314 2934
+ 3044 1993
= 3316 3044
imp 3315 3317
imp 1036 3318
+ 2951 1895
= 3320 8
+ 3052 2001
= 3322 1051
imp 3321 3323
imp 1036 3324
all 3325
+ 2964 1911
= 3327 8
+ 3060 2010
= 3329 372
imp 3328 3330
imp 1056 3331
all 3332
all 3333
spec 3076 1874 3077
spec 3334 57 3335
spec 3326 2925 3336
spec 3319 20 3337
mp 1036 3338 1104
+ 2924 1201
= 3340 2924
+ 2933 1212
= 3342 2933
+ 3087 2037
= 3344 3087
imp 3343 3345
imp 831 3346
+ 2950 1227
= 3348 8
+ 3095 2045
= 3350 870
imp 3349 3351
imp 831 3352
all 3353
+ 2963 1243
= 3355 8
+ 3103 2054
= 3357 372
imp 3356 3358
imp 875 3359
all 3360
all 3361
+ 3112 904
= 3363 372
imp 3111 3364
imp 875 3365
all 3366
all 3367
all 3368
spec 920 2924 933
spec 3369 1201 3370
spec 3362 1 3371
spec 3354 2924 3372
spec 3347 113 3373
mp 831 3374 939
+ 3127 1409
= 3376 3127
imp 1036 3377
imp 2078 3378
= 3376 3133
imp 1414 3380
imp 2078 3381
all 3382
= 3376 372
imp 1414 3384
imp 3138 3385
all 3386
all 3387
spec 3150 1 3173
spec 3388 807 3389
spec 3383 57 3390
spec 3379 128 3391
mp 2078 3392 2108
mp 1036 3393 1104
mp 3341 3375 3394
mp 3313 3339 3395
mp 3270 3311 3396
mp 3218 3268 3397
= 8 3215
= 2902 3213
+ 2914 3219
= 2845 3401
+ 3401 0
= 2846 3403
imp 281 3404
imp 3402 3405
= 2866 8
= 113 0
= 2867 11
imp 3408 3409
imp 3407 3410
all 3411
= 3198 8
+ 3198 20
= 3414 11
imp 281 3415
imp 3413 3416
all 3417
all 3418
spec 351 2902 585
spec 3419 8 3420
spec 3412 3213 3421
spec 3406 3215 3422
= 2845 0
+ 2915 1606
+ 804 3425
+ 54 3426
+ 61 825
+ 3427 3428
+ 3426 825
= 3430 3212
+ 805 1614
+ 355 3432
+ 3433 841
= 3434 3219
+ 54 3433
+ 61 841
+ 3436 3437
= 3438 3223
imp 3435 3439
imp 1109 3440
+ 806 1625
+ 821 3442
+ 3443 864
= 3444 8
+ 54 3443
+ 61 864
+ 3446 3447
= 3448 1051
imp 3445 3449
imp 1109 3450
all 3451
+ 837 1637
+ 815 3453
+ 3454 885
= 3455 8
+ 54 3454
+ 61 885
+ 3457 3458
= 3459 372
imp 3456 3460
imp 1122 3461
all 3462
all 3463
+ 860 2534
+ 832 3465
+ 3466 113
= 3467 8
+ 54 3466
+ 3469 1130
= 3470 372
imp 3468 3471
imp 1122 3472
all 3473
all 3474
all 3475
spec 1145 3426 1146
spec 3476 825 3477
spec 3464 57 3478
spec 3452 3212 3479
spec 3441 0 3480
mp 1109 3481 1152
+ 3425 824
= 3483 2926
+ 3432 840
= 3485 2935
+ 54 3432
+ 3487 946
= 3488 3273
imp 3486 3489
imp 831 3490
+ 3442 863
= 3492 8
+ 54 3442
+ 3494 955
= 3495 870
imp 3493 3496
imp 831 3497
all 3498
+ 3453 884
= 3500 8
+ 54 3453
+ 3502 964
= 3503 372
imp 3501 3504
imp 875 3505
all 3506
all 3507
+ 3465 113
= 3509 8
+ 54 3465
+ 3511 904
= 3512 372
imp 3510 3513
imp 875 3514
all 3515
all 3516
all 3517
spec 920 3425 933
spec 3518 824 3519
spec 3508 1 3520
spec 3499 2926 3521
spec 3491 8 3522
mp 831 3523 939
+ 1606 823
= 3525 2925
+ 1614 839
= 3527 2934
+ 61 1614
+ 3529 992
= 3530 3044
imp 3528 3531
imp 1036 3532
+ 1625 862
= 3534 8
+ 61 1625
+ 3536 1001
= 3537 1051
imp 3535 3538
imp 1036 3539
all 3540
+ 1637 883
= 3542 8
+ 61 1637
+ 3544 1010
= 3545 372
imp 3543 3546
imp 1056 3547
all 3548
all 3549
+ 61 2534
+ 3551 904
= 3552 372
imp 2616 3553
imp 1056 3554
all 3555
all 3556
all 3557
spec 1085 1606 1098
spec 3558 823 3559
spec 3550 57 3560
spec 3541 2925 3561
spec 3533 20 3562
mp 1036 3563 1104
+ 1605 822
= 3565 2924
+ 1613 838
= 3567 2933
+ 1720 1040
= 3569 3087
imp 3568 3570
imp 831 3571
+ 1624 861
= 3573 8
+ 1727 1049
= 3575 870
imp 3574 3576
imp 831 3577
all 3578
+ 1636 882
= 3580 8
+ 1735 1060
= 3582 372
imp 3581 3583
imp 875 3584
all 3585
all 3586
spec 2663 822 2664
spec 3587 1 3588
spec 3579 2924 3589
spec 3572 113 3590
mp 831 3591 939
+ 1755 1111
= 3593 3127
imp 1109 3594
imp 1107 3595
= 3593 3133
imp 2674 3597
imp 1107 3598
all 3599
= 1106 20
= 3593 372
imp 2674 3602
imp 3601 3603
all 3604
all 3605
+ 1755 1130
= 3607 372
imp 2684 3608
imp 3601 3609
all 3610
all 3611
all 3612
+ 1077 1130
= 3614 372
imp 366 3615
imp 3601 3616
all 3617
all 3618
all 3619
all 3620
spec 1096 57 1097
spec 3621 1 3622
spec 3613 57 3623
spec 3606 807 3624
spec 3600 57 3625
spec 3596 128 3626
mp 1107 3627 1162
mp 1109 3628 1152
mp 3566 3592 3629
mp 3526 3564 3630
mp 3484 3524 3631
mp 3431 3482 3632
= 692 3428
= 134 3427
+ 804 3433
= 2843 3636
= 2844 0
+ 3636 0
= 2845 3639
imp 3638 3640
imp 3637 3641
= 2864 8
= 2865 0
= 2866 11
imp 3644 3645
imp 3643 3646
all 3647
= 3196 8
+ 3196 20
= 3650 11
imp 281 3651
imp 3649 3652
all 3653
all 3654
spec 351 134 585
spec 3655 692 3656
spec 3648 3427 3657
spec 3642 3428 3658
= 2843 0
+ 2915 1874
+ 804 3661
+ 54 3662
+ 1609 3663
+ 1608 3662
= 3665 3426
+ 805 1881
+ 355 3667
+ 1616 3668
= 3669 3433
+ 54 3668
+ 1619 3671
= 3672 3436
imp 3670 3673
imp 831 3674
+ 806 1895
+ 821 3676
+ 1627 3677
= 3678 8
+ 54 3677
+ 1630 3680
= 3681 870
imp 3679 3682
imp 831 3683
all 3684
+ 837 1911
+ 815 3686
+ 1639 3687
= 3688 8
+ 54 3687
+ 1642 3690
= 3691 372
imp 3689 3692
imp 875 3693
all 3694
all 3695
spec 2546 3662 2547
spec 3696 1 3697
spec 3685 3426 3698
spec 3675 0 3699
mp 831 3700 939
+ 1607 3661
= 3702 3425
+ 1615 3667
= 3704 3432
+ 54 3667
+ 1658 3706
= 3707 3487
imp 3705 3708
imp 831 3709
+ 1626 3676
= 3711 8
+ 54 3676
+ 1665 3713
= 3714 870
imp 3712 3715
imp 831 3716
all 3717
+ 1638 3686
= 3719 8
+ 54 3686
+ 1673 3721
= 3722 372
imp 3720 3723
imp 875 3724
all 3725
all 3726
spec 2585 3661 2586
spec 3727 1 3728
spec 3718 3425 3729
spec 3710 8 3730
mp 831 3731 939
+ 1606 1874
= 3733 1606
+ 1614 1881
= 3735 1614
+ 61 1881
+ 1689 3737
= 3738 3529
imp 3736 3739
imp 1109 3740
+ 1625 1895
= 3742 8
+ 61 1895
+ 1696 3744
= 3745 1051
imp 3743 3746
imp 1109 3747
all 3748
+ 1637 1911
= 3750 8
+ 61 1911
+ 1704 3752
= 3753 372
imp 3751 3754
imp 1122 3755
all 3756
all 3757
+ 2617 1130
= 3759 372
imp 2616 3760
imp 1122 3761
all 3762
all 3763
all 3764
spec 1145 1606 1146
spec 3765 1874 3766
spec 3758 57 3767
spec 3749 1606 3768
spec 3741 20 3769
mp 1109 3770 1152
+ 1605 1201
= 3772 1605
+ 1613 1212
= 3774 1613
+ 1720 2037
= 3776 1720
imp 3775 3777
imp 831 3778
+ 1624 1227
= 3780 8
+ 1727 2045
= 3782 870
imp 3781 3783
imp 831 3784
all 3785
+ 1636 1243
= 3787 8
+ 1735 2054
= 3789 372
imp 3788 3790
imp 875 3791
all 3792
all 3793
spec 2663 1201 2664
spec 3794 1 3795
spec 3786 1605 3796
spec 3779 113 3797
mp 831 3798 939
+ 1755 1409
= 3800 1755
imp 831 3801
imp 1036 3802
= 830 8
= 3800 1051
imp 3804 3805
imp 1036 3806
all 3807
= 3800 372
imp 3804 3809
imp 1056 3810
all 3811
all 3812
spec 2691 1 2692
spec 3813 57 3814
spec 3808 1 3815
spec 3803 128 3816
mp 1036 3817 1104
mp 831 3818 939
mp 3773 3799 3819
mp 3734 3771 3820
mp 3703 3732 3821
mp 3666 3701 3822
= 20 3663
= 2843 2704
imp 3408 3825
imp 2703 3826
= 2864 11
imp 720 3828
imp 2708 3829
all 3830
spec 2719 20 2720
spec 3831 1609 3832
spec 3827 3663 3833
mp 1779 3834 1864
+ 804 3668
= 0 3836
= 3836 0
+ 1 20
spec 6 20 585
+ 1 3662
+ 1 3668
= 3842 5
= 3668 0
+ 1 3661
+ 1 3667
= 3846 5
= 3667 0
+ 20 1
add0 20
law 3850
+ 20 1874
+ 113 1881
= 3853 114
= 1881 0
+ 1 1201
+ 1 1212
= 3857 5
refl 3856
law 3859
subst 3858 1201 1 1553 3860
= 1881 1557
refl 1874
law 3863
subst 3862 821 1 1828 3864
subst 3855 3856 830 3861 3865
subst 3855 830 1 1547 3866
refl 3852
law 3868
subst 3854 1874 1 3867 3869
+ 0 1881
= 3667 3871
spec 62 20 585
refl 3661
law 3874
subst 3872 2915 20 3873 3875
subst 3848 3852 3849 3870 3876
subst 3848 3849 20 3851 3877
refl 3845
law 3879
subst 3847 3661 20 3878 3880
+ 0 3667
= 3668 3882
refl 3662
law 3884
subst 3883 804 1 1581 3885
subst 3844 3845 3839 3881 3886
subst 3844 3839 20 3840 3887
refl 3841
law 3889
subst 3843 3662 20 3888 3890
+ 0 3668
= 3836 3892
refl 3663
law 3894
subst 3893 54 1 1592 3895
subst 3838 3841 3839 3891 3896
subst 3838 3839 20 3840 3897
subst 3837 3663 20 3898 3895
mp 3824 3835 3899
subst 3660 3664 3427 3823 3900
mp 3635 3659 3901
+ 61 1876
+ 826 3903
+ 825 1876
= 3905 825
+ 841 1883
= 3907 841
+ 61 1883
+ 849 3909
= 3910 3437
imp 3908 3911
imp 1109 3912
+ 864 1897
= 3914 8
+ 61 1897
+ 868 3916
= 3917 1051
imp 3915 3918
imp 1109 3919
all 3920
+ 885 1913
= 3922 8
+ 61 1913
+ 889 3924
= 3925 372
imp 3923 3926
imp 1122 3927
all 3928
all 3929
+ 2323 1130
= 3931 372
imp 2322 3932
imp 1122 3933
all 3934
all 3935
all 3936
spec 1145 825 1146
spec 3937 1876 3938
spec 3930 57 3939
spec 3921 825 3940
spec 3913 0 3941
mp 1109 3942 1152
+ 824 1875
= 3944 824
+ 840 1882
= 3946 840
+ 946 1949
= 3948 946
imp 3947 3949
imp 831 3950
+ 863 1896
= 3952 8
+ 955 1957
= 3954 870
imp 3953 3955
imp 831 3956
all 3957
+ 884 1912
= 3959 8
+ 964 1966
= 3961 372
imp 3960 3962
imp 875 3963
all 3964
all 3965
spec 2369 1875 2370
spec 3966 1 3967
spec 3958 824 3968
spec 3951 8 3969
mp 831 3970 939
+ 823 1874
= 3972 823
+ 839 1881
= 3974 839
+ 992 1993
= 3976 992
imp 3975 3977
imp 831 3978
+ 862 1895
= 3980 8
+ 1001 2001
= 3982 870
imp 3981 3983
imp 831 3984
all 3985
+ 883 1911
= 3987 8
+ 1010 2010
= 3989 372
imp 3988 3990
imp 875 3991
all 3992
all 3993
spec 2408 1874 2409
spec 3994 1 3995
spec 3986 823 3996
spec 3979 20 3997
mp 831 3998 939
+ 1040 2037
= 4000 1040
imp 2418 4001
imp 831 4002
+ 1049 2045
= 4004 870
imp 2424 4005
imp 831 4006
all 4007
+ 1060 2054
= 4009 372
imp 2431 4010
imp 875 4011
all 4012
all 4013
+ 2440 904
= 4015 372
imp 2439 4016
imp 875 4017
all 4018
all 4019
all 4020
spec 920 822 933
spec 4021 1201 4022
spec 4014 1 4023
spec 4008 822 4024
spec 4003 113 4025
mp 831 4026 939
mp 2416 4027 2480
mp 3973 3999 4028
mp 3945 3971 4029
mp 3906 3943 4030
= 0 3903
= 2844 2488
imp 105 4033
imp 2487 4034
= 2865 11
imp 281 4036
imp 2492 4037
all 4038
spec 2503 0 2504
spec 4039 826 4040
spec 4035 3903 4041
mp 2485 4042 2726
+ 2914 1883
= 0 4044
= 4044 0
add0 0
law 4047
+ 0 1876
+ 8 1883
= 4050 11
= 1883 0
+ 1 1875
+ 1 1882
= 4054 5
= 1882 0
+ 1 1874
+ 1 1881
= 4058 5
refl 4057
law 4060
subst 4059 1874 1 3867 4061
= 1882 3871
refl 1875
law 4064
subst 4063 355 1 1570 4065
subst 4056 4057 830 4062 4066
subst 4056 830 1 1547 4067
refl 4053
law 4069
subst 4055 1875 1 4068 4070
+ 0 1882
= 1883 4072
refl 1876
law 4074
subst 4073 804 1 1581 4075
subst 4052 4053 830 4071 4076
subst 4052 830 1 1547 4077
refl 4049
law 4079
subst 4051 1876 1 4078 4080
+ 0 1883
= 4044 4082
spec 62 0 585
refl 3903
law 4085
subst 4083 61 0 4084 4086
subst 4046 4049 2 4081 4087
subst 4046 2 0 4048 4088
subst 4045 3903 0 4089 4086
mp 4032 4043 4090
subst 3638 3904 3428 4031 4091
mp 3634 3902 4092
subst 3424 3429 3213 3633 4093
mp 3400 3423 4094
+ 804 3220
= 0 4096
= 4096 0
+ 1 8
spec 6 8 585
+ 1 3214
+ 1 3220
= 4102 5
= 3220 0
+ 8 1
add0 8
law 4106
+ 8 1875
+ 20 1882
= 4109 28
refl 4108
law 4111
subst 4110 1875 1 4068 4112
= 3220 4072
spec 62 8 585
refl 3214
law 4116
subst 4114 2914 8 4115 4117
subst 4104 4108 4105 4113 4118
subst 4104 4105 8 4107 4119
refl 4101
law 4121
subst 4103 3214 8 4120 4122
+ 0 3220
= 4096 4124
refl 3215
law 4126
subst 4125 54 1 1592 4127
subst 4098 4101 4099 4123 4128
subst 4098 4099 8 4100 4129
subst 4097 3215 8 4130 4127
mp 3399 4095 4131
subst 3211 3216 2928 3398 4132
mp 3184 3210 4133
mp 1169 4134 1602
subst 2923 2929 2921 3183 4135
refl 2904
law 4137
subst 2922 2904 2921 4136 4138
+ 2921 1877
+ 2920 1876
= 4141 2920
+ 2941 1883
= 4143 2941
+ 2945 1886
= 4145 2945
imp 4144 4146
imp 1036 4147
+ 2949 807
+ 837 4149
+ 806 4150
+ 805 4151
+ 4152 1897
= 4153 8
+ 61 4152
+ 4155 1901
= 4156 1051
imp 4154 4157
imp 1036 4158
all 4159
+ 2962 807
+ 860 4161
+ 837 4162
+ 806 4163
+ 4164 1913
= 4165 8
+ 61 4164
+ 4167 1917
= 4168 372
imp 4166 4169
imp 1056 4170
all 4171
all 4172
+ 2976 807
+ 881 4174
+ 860 4175
+ 837 4176
+ 4177 113
= 4178 8
+ 61 4177
+ 4180 904
= 4181 372
imp 4179 4182
imp 1056 4183
all 4184
all 4185
all 4186
spec 1085 2920 1098
spec 4187 1876 4188
spec 4173 57 4189
spec 4160 2920 4190
spec 4148 0 4191
mp 1036 4192 1104
+ 2919 1875
= 4194 2919
+ 2940 1882
= 4196 2940
+ 3003 1949
= 4198 3003
imp 4197 4199
imp 1036 4200
+ 4151 1896
= 4202 8
+ 61 4151
+ 4204 1957
= 4205 1051
imp 4203 4206
imp 1036 4207
all 4208
+ 4163 1912
= 4210 8
+ 61 4163
+ 4212 1966
= 4213 372
imp 4211 4214
imp 1056 4215
all 4216
all 4217
+ 4176 113
= 4219 8
+ 61 4176
+ 4221 904
= 4222 372
imp 4220 4223
imp 1056 4224
all 4225
all 4226
all 4227
spec 1085 2919 1098
spec 4228 1875 4229
spec 4218 57 4230
spec 4209 2919 4231
spec 4201 8 4232
mp 1036 4233 1104
+ 2918 1874
= 4235 2918
+ 2939 1881
= 4237 2939
+ 3046 1993
= 4239 3046
imp 4238 4240
imp 1036 4241
+ 4150 1895
= 4243 8
+ 61 4150
+ 4245 2001
= 4246 1051
imp 4244 4247
imp 1036 4248
all 4249
+ 4162 1911
= 4251 8
+ 61 4162
+ 4253 2010
= 4254 372
imp 4252 4255
imp 1056 4256
all 4257
all 4258
+ 4175 113
= 4260 8
+ 61 4175
+ 4262 904
= 4263 372
imp 4261 4264
imp 1056 4265
all 4266
all 4267
all 4268
spec 1085 2918 1098
spec 4269 1874 4270
spec 4259 57 4271
spec 4250 2918 4272
spec 4242 20 4273
mp 1036 4274 1104
+ 2917 1201
= 4276 2917
+ 2938 1212
= 4278 2938
+ 3089 2037
= 4280 3089
imp 4279 4281
imp 1036 4282
+ 4149 1227
= 4284 8
+ 61 4149
+ 4286 2045
= 4287 1051
imp 4285 4288
imp 1036 4289
all 4290
+ 4161 1243
= 4292 8
+ 61 4161
+ 4294 2054
= 4295 372
imp 4293 4296
imp 1056 4297
all 4298
all 4299
+ 4174 113
= 4301 8
+ 61 4174
+ 4303 904
= 4304 372
imp 4302 4305
imp 1056 4306
all 4307
all 4308
all 4309
spec 1085 2917 1098
spec 4310 1201 4311
spec 4300 57 4312
spec 4291 2917 4313
spec 4283 113 4314
mp 1036 4315 1104
+ 3129 1409
= 4317 3129
imp 2078 4318
imp 2078 4319
= 4317 3133
imp 2083 4321
imp 2078 4322
all 4323
= 4317 372
imp 2083 4325
imp 3138 4326
all 4327
all 4328
+ 3129 904
= 4330 372
imp 2094 4331
imp 3138 4332
all 4333
all 4334
all 4335
spec 3159 807 3172
spec 4336 1 4337
spec 4329 807 4338
spec 4324 807 4339
spec 4320 128 4340
mp 2078 4341 2108
mp 2078 4342 2108
mp 4277 4316 4343
mp 4236 4275 4344
mp 4195 4234 4345
mp 4142 4193 4346
= 2905 2921
+ 2914 2941
= 2832 4349
+ 4349 0
= 2912 4351
imp 2118 4352
imp 4350 4353
= 2862 8
+ 2862 1
= 4356 11
imp 2118 4357
imp 4355 4358
all 4359
= 2889 8
+ 2889 20
= 4362 11
imp 281 4363
imp 4361 4364
all 4365
all 4366
spec 351 2905 585
spec 4367 1 4368
spec 4360 2921 4369
spec 4354 1877 4370
= 2832 0
+ 57 2841
+ 57 2831
= 4374 0
+ 805 2924
+ 2915 4376
+ 2914 4377
+ 61 4378
+ 1200 4379
+ 1199 4378
= 4381 2920
+ 806 2933
+ 805 4383
+ 2915 4384
+ 1211 4385
= 4386 2941
+ 61 4385
+ 1218 4388
= 4389 2945
imp 4387 4390
imp 1109 4391
+ 837 2950
+ 806 4393
+ 805 4394
+ 1226 4395
= 4396 8
+ 61 4395
+ 1233 4398
= 4399 1051
imp 4397 4400
imp 1109 4401
all 4402
+ 860 2963
+ 837 4404
+ 806 4405
+ 1242 4406
= 4407 8
+ 61 4406
+ 1249 4409
= 4410 372
imp 4408 4411
imp 1122 4412
all 4413
all 4414
+ 1262 1130
= 4416 372
imp 1261 4417
imp 1122 4418
all 4419
all 4420
all 4421
spec 1145 1199 1146
spec 4422 4378 4423
spec 4415 57 4424
spec 4403 2920 4425
spec 4392 0 4426
mp 1109 4427 1152
+ 1198 4377
= 4429 2919
+ 1210 4384
= 4431 2940
+ 61 4384
+ 1280 4433
= 4434 3003
imp 4432 4435
imp 1109 4436
+ 1225 4394
= 4438 8
+ 61 4394
+ 1288 4440
= 4441 1051
imp 4439 4442
imp 1109 4443
all 4444
+ 1241 4405
= 4446 8
+ 61 4405
+ 1297 4448
= 4449 372
imp 4447 4450
imp 1122 4451
all 4452
all 4453
+ 1307 1130
= 4455 372
imp 1306 4456
imp 1122 4457
all 4458
all 4459
all 4460
spec 1145 1198 1146
spec 4461 4377 4462
spec 4454 57 4463
spec 4445 2919 4464
spec 4437 8 4465
mp 1109 4466 1152
+ 1197 4376
= 4468 2918
+ 1209 4383
= 4470 2939
+ 61 4383
+ 1325 4472
= 4473 3046
imp 4471 4474
imp 1109 4475
+ 1224 4393
= 4477 8
+ 61 4393
+ 1333 4479
= 4480 1051
imp 4478 4481
imp 1109 4482
all 4483
+ 1240 4404
= 4485 8
+ 61 4404
+ 1342 4487
= 4488 372
imp 4486 4489
imp 1122 4490
all 4491
all 4492
+ 1352 1130
= 4494 372
imp 1351 4495
imp 1122 4496
all 4497
all 4498
all 4499
spec 1145 1197 1146
spec 4500 4376 4501
spec 4493 57 4502
spec 4484 2918 4503
spec 4476 20 4504
mp 1109 4505 1152
+ 816 2924
= 4507 2917
+ 833 2933
= 4509 2938
+ 61 2933
+ 1370 4511
= 4512 3089
imp 4510 4513
imp 1109 4514
+ 856 2950
= 4516 8
+ 61 2950
+ 1378 4518
= 4519 1051
imp 4517 4520
imp 1109 4521
all 4522
+ 877 2963
= 4524 8
+ 61 2963
+ 1387 4526
= 4527 372
imp 4525 4528
imp 1122 4529
all 4530
all 4531
spec 1402 2924 1403
spec 4532 57 4533
spec 4523 2917 4534
spec 4515 113 4535
mp 1109 4536 1152
+ 1 807
= 4538 807
+ 1110 3127
= 4540 3129
imp 1107 4541
imp 4539 4542
= 4540 3133
imp 1117 4544
imp 4539 4545
all 4546
= 4538 20
= 4540 372
imp 1117 4549
imp 4548 4550
all 4551
all 4552
+ 3126 113
+ 1110 4554
= 4555 372
imp 1129 4556
imp 4548 4557
all 4558
all 4559
all 4560
+ 912 4554
= 4562 372
imp 366 4563
imp 4548 4564
all 4565
all 4566
all 4567
all 4568
spec 931 807 932
spec 4569 57 4570
spec 4561 57 4571
spec 4553 807 4572
spec 4547 807 4573
spec 4543 128 4574
spec 6 807 585
mp 4539 4575 4576
mp 1107 4577 1162
mp 4508 4537 4578
mp 4469 4506 4579
mp 4430 4467 4580
mp 4382 4428 4581
= 2841 4379
= 2831 0
= 4374 1446
imp 4584 4585
imp 1445 4586
= 2861 0
+ 57 2861
= 4589 11
imp 4588 4590
imp 1450 4591
all 4592
spec 1461 2841 1462
spec 4593 1200 4594
spec 4587 4379 4595
mp 1443 4596 1520
+ 2915 2144
+ 2914 4598
+ 61 4599
+ 4600 1609
+ 4599 1608
= 4602 4378
+ 805 2151
+ 2915 4604
+ 4605 1616
= 4606 4385
+ 61 4605
+ 4608 1619
= 4609 4388
imp 4607 4610
imp 1036 4611
+ 806 2161
+ 805 4613
+ 4614 1627
= 4615 8
+ 61 4614
+ 4617 1630
= 4618 1051
imp 4616 4619
imp 1036 4620
all 4621
+ 837 2172
+ 806 4623
+ 4624 1639
= 4625 8
+ 61 4624
+ 4627 1642
= 4628 372
imp 4626 4629
imp 1056 4630
all 4631
all 4632
+ 881 2317
+ 860 4634
+ 837 4635
+ 4636 113
= 4637 8
+ 61 4636
+ 4639 904
= 4640 372
imp 4638 4641
imp 1056 4642
all 4643
all 4644
all 4645
spec 1085 4599 1098
spec 4646 1608 4647
spec 4633 57 4648
spec 4622 4378 4649
spec 4612 0 4650
mp 1036 4651 1104
+ 4598 1607
= 4653 4377
+ 4604 1615
= 4655 4384
+ 61 4604
+ 4657 1658
= 4658 4433
imp 4656 4659
imp 1036 4660
+ 4613 1626
= 4662 8
+ 61 4613
+ 4664 1665
= 4665 1051
imp 4663 4666
imp 1036 4667
all 4668
+ 4623 1638
= 4670 8
+ 61 4623
+ 4672 1673
= 4673 372
imp 4671 4674
imp 1056 4675
all 4676
all 4677
+ 4635 113
= 4679 8
+ 61 4635
+ 4681 904
= 4682 372
imp 4680 4683
imp 1056 4684
all 4685
all 4686
all 4687
spec 1085 4598 1098
spec 4688 1607 4689
spec 4678 57 4690
spec 4669 4377 4691
spec 4661 8 4692
mp 1036 4693 1104
+ 2144 1606
= 4695 4376
+ 2151 1614
= 4697 4383
+ 61 2151
+ 4699 1689
= 4700 4472
imp 4698 4701
imp 1036 4702
+ 2161 1625
= 4704 8
+ 61 2161
+ 4706 1696
= 4707 1051
imp 4705 4708
imp 1036 4709
all 4710
+ 2172 1637
= 4712 8
+ 61 2172
+ 4714 1704
= 4715 372
imp 4713 4716
imp 1056 4717
all 4718
all 4719
+ 4634 113
= 4721 8
+ 61 4634
+ 4723 904
= 4724 372
imp 4722 4725
imp 1056 4726
all 4727
all 4728
all 4729
spec 1085 2144 1098
spec 4730 1606 4731
spec 4720 57 4732
spec 4711 4376 4733
spec 4703 20 4734
mp 1036 4735 1104
+ 822 1605
= 4737 2924
+ 838 1613
= 4739 2933
+ 2251 1720
= 4741 4511
imp 4740 4742
imp 1036 4743
+ 861 1624
= 4745 8
+ 2256 1727
= 4747 1051
imp 4746 4748
imp 1036 4749
all 4750
+ 882 1636
= 4752 8
+ 2262 1735
= 4754 372
imp 4753 4755
imp 1056 4756
all 4757
all 4758
+ 61 2317
+ 4760 904
= 4761 372
imp 2439 4762
imp 1056 4763
all 4764
all 4765
all 4766
spec 1085 822 1098
spec 4767 1605 4768
spec 4759 57 4769
spec 4751 2924 4770
spec 4744 113 4771
mp 1036 4772 1104
+ 1111 1755
= 4774 3127
imp 1036 4775
imp 1107 4776
= 4774 3133
imp 1414 4778
imp 1107 4779
all 4780
= 4774 372
imp 1414 4782
imp 3601 4783
all 4784
all 4785
+ 1111 1130
= 4787 372
imp 1129 4788
imp 3601 4789
all 4790
all 4791
all 4792
spec 3621 57 3622
spec 4793 1 4794
spec 4786 807 4795
spec 4781 57 4796
spec 4777 128 4797
mp 1107 4798 1162
mp 1036 4799 1104
mp 4738 4773 4800
mp 4696 4736 4801
mp 4654 4694 4802
mp 4603 4652 4803
= 2840 4600
+ 2914 4605
= 2830 4806
+ 4806 0
= 2831 4808
imp 1451 4809
imp 4807 4810
= 2860 8
= 2861 11
imp 1783 4813
imp 4812 4814
all 4815
= 2887 8
+ 2887 20
= 4818 11
imp 281 4819
imp 4817 4820
all 4821
all 4822
spec 351 2840 585
spec 4823 128 4824
spec 4816 4600 4825
spec 4811 1609 4826
= 2830 0
+ 54 4599
+ 4829 3903
+ 4599 1876
= 4831 4599
+ 4605 1883
= 4833 4605
+ 54 4605
+ 4835 3909
= 4836 4608
imp 4834 4837
imp 1109 4838
+ 4614 1897
= 4840 8
+ 54 4614
+ 4842 3916
= 4843 1051
imp 4841 4844
imp 1109 4845
all 4846
+ 4624 1913
= 4848 8
+ 54 4624
+ 4850 3924
= 4851 372
imp 4849 4852
imp 1122 4853
all 4854
all 4855
+ 54 4636
+ 4857 1130
= 4858 372
imp 4638 4859
imp 1122 4860
all 4861
all 4862
all 4863
spec 1145 4599 1146
spec 4864 1876 4865
spec 4856 57 4866
spec 4847 4599 4867
spec 4839 0 4868
mp 1109 4869 1152
+ 4598 1875
= 4871 4598
+ 4604 1882
= 4873 4604
+ 4657 1949
= 4875 4657
imp 4874 4876
imp 1036 4877
+ 4613 1896
= 4879 8
+ 4664 1957
= 4881 1051
imp 4880 4882
imp 1036 4883
all 4884
+ 4623 1912
= 4886 8
+ 4672 1966
= 4888 372
imp 4887 4889
imp 1056 4890
all 4891
all 4892
spec 4688 1875 4689
spec 4893 57 4894
spec 4885 4598 4895
spec 4878 8 4896
mp 1036 4897 1104
+ 2144 1874
= 4899 2144
+ 2151 1881
= 4901 2151
+ 4699 1993
= 4903 4699
imp 4902 4904
imp 1036 4905
+ 2161 1895
= 4907 8
+ 4706 2001
= 4909 1051
imp 4908 4910
imp 1036 4911
all 4912
+ 2172 1911
= 4914 8
+ 4714 2010
= 4916 372
imp 4915 4917
imp 1056 4918
all 4919
all 4920
spec 4730 1874 4731
spec 4921 57 4922
spec 4913 2144 4923
spec 4906 20 4924
mp 1036 4925 1104
+ 2251 2037
= 4927 2251
imp 2418 4928
imp 1036 4929
+ 2256 2045
= 4931 1051
imp 2424 4932
imp 1036 4933
all 4934
+ 2262 2054
= 4936 372
imp 2431 4937
imp 1056 4938
all 4939
all 4940
spec 4767 1201 4768
spec 4941 57 4942
spec 4935 822 4943
spec 4930 113 4944
mp 1036 4945 1104
mp 2416 4946 2480
mp 4900 4926 4947
mp 4872 4898 4948
mp 4832 4870 4949
= 2839 4829
+ 804 4605
= 2829 4952
+ 4952 0
= 2830 4954
imp 105 4955
imp 4953 4956
= 2859 8
= 2860 11
imp 281 4959
imp 4958 4960
all 4961
= 2886 8
+ 2886 20
= 4964 11
imp 281 4965
imp 4963 4966
all 4967
all 4968
spec 351 2839 585
spec 4969 0 4970
spec 4962 4829 4971
spec 4957 3903 4972
= 2829 0
+ 2914 824
+ 54 4975
+ 2915 1202
+ 804 4977
+ 54 4978
+ 4976 4979
+ 4975 4978
= 4981 4599
+ 2915 840
+ 805 1213
+ 355 4984
+ 4983 4985
= 4986 4605
+ 54 4983
+ 54 4985
+ 4988 4989
= 4990 4835
imp 4987 4991
imp 831 4992
+ 805 863
+ 806 1228
+ 821 4995
+ 4994 4996
= 4997 8
+ 54 4994
+ 54 4996
+ 4999 5000
= 5001 870
imp 4998 5002
imp 831 5003
all 5004
+ 806 884
+ 837 1244
+ 815 5007
+ 5006 5008
= 5009 8
+ 54 5006
+ 54 5008
+ 5011 5012
= 5013 372
imp 5010 5014
imp 875 5015
all 5016
all 5017
+ 837 2319
+ 5019 113
= 5020 8
+ 54 5019
+ 5022 904
= 5023 372
imp 5021 5024
imp 875 5025
all 5026
all 5027
all 5028
spec 920 4975 933
spec 5029 4978 5030
spec 5018 1 5031
spec 5005 4599 5032
spec 4993 0 5033
mp 831 5034 939
+ 824 4977
= 5036 4598
+ 840 4984
= 5038 4604
+ 61 840
+ 54 4984
+ 5040 5041
= 5042 4657
imp 5039 5043
imp 1036 5044
+ 863 4995
= 5046 8
+ 61 863
+ 54 4995
+ 5048 5049
= 5050 1051
imp 5047 5051
imp 1036 5052
all 5053
+ 884 5007
= 5055 8
+ 61 884
+ 54 5007
+ 5057 5058
= 5059 372
imp 5056 5060
imp 1056 5061
all 5062
all 5063
+ 61 2319
+ 5065 904
= 5066 372
imp 2361 5067
imp 1056 5068
all 5069
all 5070
all 5071
spec 1085 824 1098
spec 5072 4977 5073
spec 5064 57 5074
spec 5054 4598 5075
spec 5045 8 5076
mp 1036 5077 1104
+ 61 1213
+ 992 5079
= 5080 4699
imp 2379 5081
imp 1109 5082
+ 61 1228
+ 1001 5084
= 5085 1051
imp 2385 5086
imp 1109 5087
all 5088
+ 61 1244
+ 1010 5090
= 5091 372
imp 2392 5092
imp 1122 5093
all 5094
all 5095
+ 2401 1130
= 5097 372
imp 2400 5098
imp 1122 5099
all 5100
all 5101
all 5102
spec 1145 823 1146
spec 5103 1202 5104
spec 5096 57 5105
spec 5089 2144 5106
spec 5083 20 5107
mp 1109 5108 1152
mp 2377 5109 2481
mp 5037 5078 5110
mp 4982 5035 5111
= 671 4979
= 2838 4976
+ 804 4983
= 2827 5115
= 2828 0
+ 5115 0
= 2829 5118
imp 5117 5119
imp 5116 5120
= 2857 8
= 2858 0
= 2859 11
imp 5123 5124
imp 5122 5125
all 5126
= 2884 8
+ 2884 20
= 5129 11
imp 281 5130
imp 5128 5131
all 5132
all 5133
spec 351 2838 585
spec 5134 671 5135
spec 5127 4976 5136
spec 5121 4979 5137
= 2827 0
+ 3215 826
+ 3214 825
= 5141 4975
+ 3220 841
= 5143 4983
+ 3224 849
= 5145 4988
imp 5144 5146
imp 831 5147
+ 3230 864
= 5149 8
+ 3234 868
= 5151 870
imp 5150 5152
imp 831 5153
all 5154
+ 3241 885
= 5156 8
+ 3245 889
= 5158 372
imp 5157 5159
imp 875 5160
all 5161
all 5162
+ 896 1
+ 876 5164
+ 855 5165
+ 837 5166
+ 5167 113
= 5168 8
+ 54 5167
+ 5170 904
= 5171 372
imp 5169 5172
imp 875 5173
all 5174
all 5175
all 5176
spec 920 3214 933
spec 5177 825 5178
spec 5163 1 5179
spec 5155 4975 5180
spec 5148 0 5181
mp 831 5182 939
+ 1875 824
= 5184 824
+ 1882 840
= 5186 840
+ 3274 946
= 5188 5040
imp 5187 5189
imp 1036 5190
+ 1896 863
= 5192 8
+ 3282 955
= 5194 1051
imp 5193 5195
imp 1036 5196
all 5197
+ 1912 884
= 5199 8
+ 3291 964
= 5201 372
imp 5200 5202
imp 1056 5203
all 5204
all 5205
+ 5166 113
= 5207 8
+ 61 5166
+ 5209 904
= 5210 372
imp 5208 5211
imp 1056 5212
all 5213
all 5214
all 5215
spec 1085 1875 1098
spec 5216 824 5217
spec 5206 57 5218
spec 5198 824 5219
spec 5191 8 5220
mp 1036 5221 1104
+ 1874 823
= 5223 823
+ 1881 839
= 5225 839
+ 1993 992
= 5227 992
imp 5226 5228
imp 831 5229
+ 1895 862
= 5231 8
+ 2001 1001
= 5233 870
imp 5232 5234
imp 831 5235
all 5236
+ 1911 883
= 5238 8
+ 2010 1010
= 5240 372
imp 5239 5241
imp 875 5242
all 5243
all 5244
+ 5165 113
= 5246 8
+ 54 5165
+ 5248 904
= 5249 372
imp 5247 5250
imp 875 5251
all 5252
all 5253
all 5254
spec 920 1874 933
spec 5255 823 5256
spec 5245 1 5257
spec 5237 823 5258
spec 5230 20 5259
mp 831 5260 939
+ 1201 822
= 5262 822
+ 1212 838
= 5264 838
+ 2037 1040
= 5266 1040
imp 5265 5267
imp 831 5268
+ 1227 861
= 5270 8
+ 2045 1049
= 5272 870
imp 5271 5273
imp 831 5274
all 5275
+ 1243 882
= 5277 8
+ 2054 1060
= 5279 372
imp 5278 5280
imp 875 5281
all 5282
all 5283
+ 5164 113
= 5285 8
+ 54 5164
+ 5287 904
= 5288 372
imp 5286 5289
imp 875 5290
all 5291
all 5292
all 5293
spec 920 1201 933
spec 5294 822 5295
spec 5284 1 5296
spec 5276 822 5297
spec 5269 113 5298
mp 831 5299 939
+ 1409 1111
= 5301 1111
imp 1109 5302
imp 1109 5303
= 5301 1051
imp 2674 5305
imp 1109 5306
all 5307
= 5301 372
imp 2674 5309
imp 1122 5310
all 5311
all 5312
+ 1409 1130
= 5314 372
imp 2684 5315
imp 1122 5316
all 5317
all 5318
all 5319
spec 1145 1 1146
spec 5320 57 5321
spec 5313 57 5322
spec 5308 57 5323
spec 5304 128 5324
mp 1109 5325 1152
mp 1109 5326 1152
mp 5263 5300 5327
mp 5224 5261 5328
mp 5185 5222 5329
mp 5142 5183 5330
= 20 4096
+ 4096 0
= 2827 5333
imp 2508 5334
imp 5332 5335
= 519 0
= 2857 11
imp 5337 5338
imp 280 5339
all 5340
= 128 8
= 134 11
imp 281 5343
imp 5342 5344
all 5345
all 5346
spec 351 8 585
spec 5347 691 5348
spec 5341 3215 5349
spec 5336 826 5350
mp 3399 5351 4131
mp 2485 5352 2726
subst 5139 5140 4976 5331 5353
mp 5114 5138 5354
+ 3663 1205
+ 3662 1204
= 5357 4978
+ 3668 1215
= 5359 4985
+ 3671 1219
= 5361 4989
imp 5360 5362
imp 831 5363
+ 3677 1230
= 5365 8
+ 3680 1234
= 5367 870
imp 5366 5368
imp 831 5369
all 5370
+ 3687 1246
= 5372 8
+ 3690 1250
= 5374 372
imp 5373 5375
imp 875 5376
all 5377
all 5378
+ 860 5165
+ 832 5380
+ 5381 113
= 5382 8
+ 54 5381
+ 5384 904
= 5385 372
imp 5383 5386
imp 875 5387
all 5388
all 5389
all 5390
spec 920 3662 933
spec 5391 1204 5392
spec 5379 1 5393
spec 5371 4978 5394
spec 5364 0 5395
mp 831 5396 939
+ 3661 1203
= 5398 4977
+ 3667 1214
= 5400 4984
+ 3706 1281
= 5402 5041
imp 5401 5403
imp 831 5404
+ 3676 1229
= 5406 8
+ 3713 1289
= 5408 870
imp 5407 5409
imp 831 5410
all 5411
+ 3686 1245
= 5413 8
+ 3721 1298
= 5415 372
imp 5414 5416
imp 875 5417
all 5418
all 5419
+ 5380 113
= 5421 8
+ 54 5380
+ 5423 904
= 5424 372
imp 5422 5425
imp 875 5426
all 5427
all 5428
all 5429
spec 920 3661 933
spec 5430 1203 5431
spec 5420 1 5432
spec 5412 4977 5433
spec 5405 8 5434
mp 831 5435 939
+ 1874 1202
= 5437 1202
+ 1881 1213
= 5439 1213
+ 3737 1326
= 5441 5079
imp 5440 5442
imp 1036 5443
+ 1895 1228
= 5445 8
+ 3744 1334
= 5447 1051
imp 5446 5448
imp 1036 5449
all 5450
+ 1911 1244
= 5452 8
+ 3752 1343
= 5454 372
imp 5453 5455
imp 1056 5456
all 5457
all 5458
+ 61 5165
+ 5460 904
= 5461 372
imp 5247 5462
imp 1056 5463
all 5464
all 5465
all 5466
spec 1085 1874 1098
spec 5467 1202 5468
spec 5459 57 5469
spec 5451 1202 5470
spec 5444 20 5471
mp 1036 5472 1104
+ 1201 1201
= 5474 1201
+ 1212 1212
= 5476 1212
+ 2037 1371
= 5478 1371
imp 5477 5479
imp 1109 5480
+ 1227 1227
= 5482 8
+ 2045 1379
= 5484 1051
imp 5483 5485
imp 1109 5486
all 5487
+ 1243 1243
= 5489 8
+ 2054 1388
= 5491 372
imp 5490 5492
imp 1122 5493
all 5494
all 5495
+ 5287 1130
= 5497 372
imp 5286 5498
imp 1122 5499
all 5500
all 5501
all 5502
spec 1145 1201 1146
spec 5503 1201 5504
spec 5496 57 5505
spec 5488 1201 5506
spec 5481 113 5507
mp 1109 5508 1152
+ 1409 1409
= 5510 1409
imp 831 5511
imp 831 5512
= 5510 870
imp 3804 5514
imp 831 5515
all 5516
= 5510 372
imp 3804 5518
imp 875 5519
all 5520
all 5521
+ 1409 904
= 5523 372
imp 2684 5524
imp 875 5525
all 5526
all 5527
all 5528
spec 920 1 933
spec 5529 1 5530
spec 5522 1 5531
spec 5517 1 5532
spec 5513 128 5533
mp 831 5534 939
mp 831 5535 939
mp 5475 5509 5536
mp 5438 5473 5537
mp 5399 5436 5538
mp 5358 5397 5539
= 113 3836
+ 3836 0
= 2828 5542
imp 720 5543
imp 5541 5544
= 2858 11
imp 1451 5546
imp 5342 5547
all 5548
= 237 8
+ 237 20
= 5551 11
imp 281 5552
imp 5550 5553
all 5554
all 5555
spec 351 20 585
spec 5556 113 5557
spec 5549 3663 5558
spec 5545 1205 5559
mp 3824 5560 3899
mp 1442 5561 1598
subst 5117 5356 4979 5540 5562
mp 5113 5355 5563
subst 4974 4980 4829 5112 5564
mp 4951 4973 5565
mp 4032 5566 4090
subst 4828 4830 4600 4950 5567
mp 4805 4827 5568
mp 1779 5569 1864
subst 4584 4601 4379 4804 5570
mp 4583 4597 5571
subst 4375 4380 2921 4582 5572
spec 353 2841 585
subst 4372 4373 2921 5573 5574
mp 4348 4371 5575
mp 2114 5576 2766
subst 2913 4140 2921 4347 5577
subst 2913 2921 2904 4139 5578
mp 2910 2911 5579
intro 5580
mp 2856 2908 5581
+ 2846 0
= 5583 2830
imp 5584 95
all 5585
imp 5586 95
+ 2867 0
= 5588 2860
imp 5589 95
all 5590
imp 5591 95
+ 2860 8
= 2873 5593
imp 5594 95
all 5595
imp 5596 95
imp 2822 5597
imp 5592 5598
+ 3199 0
= 5600 2887
imp 5601 95
all 5602
imp 5603 95
+ 3201 0
+ 2887 8
= 5605 5606
imp 5607 95
all 5608
imp 5609 95
imp 109 5610
imp 5604 5611
all 5612
+ 613 362
+ 614 128
+ 5614 5615
+ 5616 237
+ 5617 0
= 5618 113
imp 5619 95
all 5620
imp 5621 95
+ 5617 20
+ 5623 0
= 5624 136
imp 5625 95
all 5626
imp 5627 95
imp 109 5628
imp 5622 5629
all 5630
all 5631
spec 145 2903 585
spec 5632 2840 5633
spec 5613 258 5634
spec 5599 128 5635
+ 2845 0
= 5637 2829
imp 5638 95
all 5639
imp 5640 95
+ 2866 0
= 5642 2859
imp 5643 95
all 5644
imp 5645 95
+ 2859 8
= 5588 5647
imp 5648 95
all 5649
imp 5650 95
imp 122 5651
imp 5646 5652
+ 3198 0
= 5654 2886
imp 5655 95
all 5656
imp 5657 95
+ 3414 0
+ 2886 8
= 5659 5660
imp 5661 95
all 5662
imp 5663 95
imp 109 5664
imp 5658 5665
all 5666
+ 5616 0
= 5668 113
imp 5669 95
all 5670
imp 5671 95
+ 5616 20
+ 5673 0
= 5674 136
imp 5675 95
all 5676
imp 5677 95
imp 109 5678
imp 5672 5679
all 5680
all 5681
spec 145 2902 585
spec 5682 2839 5683
spec 5667 8 5684
spec 5653 0 5685
+ 2844 0
= 5687 2828
imp 5688 95
all 5689
imp 5690 95
+ 2843 0
= 5692 2827
imp 5693 95
all 5694
imp 5695 95
+ 2864 0
= 5697 2857
imp 5698 95
all 5699
imp 5700 95
+ 2865 0
= 5702 8
imp 5703 95
all 5704
imp 5705 95
+ 2857 8
= 5642 5707
imp 5708 95
all 5709
imp 5710 95
imp 5706 5711
imp 5701 5712
+ 3196 0
= 5714 2884
imp 5715 95
all 5716
imp 5717 95
+ 3650 0
+ 2884 8
= 5719 5720
imp 5721 95
all 5722
imp 5723 95
imp 109 5724
imp 5718 5725
all 5726
+ 5614 0
= 5728 113
imp 5729 95
all 5730
imp 5731 95
+ 5614 20
+ 5733 0
= 5734 136
imp 5735 95
all 5736
imp 5737 95
imp 109 5738
imp 5732 5739
all 5740
all 5741
spec 145 134 585
spec 5742 2838 5743
spec 5727 692 5744
spec 5713 671 5745
= 620 20
imp 5747 95
all 5748
imp 5749 95
+ 362 0
= 5751 113
imp 5752 95
all 5753
imp 5754 95
= 129 8
imp 5756 95
all 5757
imp 5758 95
= 5697 136
imp 5760 95
all 5761
imp 5762 95
imp 5759 5763
imp 5755 5764
+ 594 0
= 5766 128
imp 5767 95
all 5768
imp 5769 95
+ 2714 0
+ 128 8
= 5771 5772
imp 5773 95
all 5774
imp 5775 95
imp 109 5776
imp 5770 5777
all 5778
+ 613 0
= 5780 113
imp 5781 95
all 5782
imp 5783 95
+ 613 20
+ 5785 0
= 5786 136
imp 5787 95
all 5788
imp 5789 95
imp 109 5790
imp 5784 5791
all 5792
all 5793
spec 145 128 585
spec 5794 8 5795
spec 5779 20 5796
spec 5765 691 5797
= 5751 8
imp 5799 95
all 5800
imp 5801 95
imp 1451 5802
spec 111 128 585
spec 5803 8 5804
refl 8
law 5806
subst 502 8 128 585 5807
mp 5342 5805 5808
mp 5750 5798 5809
mp 690 5810 585
mp 5696 5746 5811
imp 3638 5706
spec 111 692 585
spec 5813 671 5814
mp 693 5815 585
mp 5691 5812 5816
mp 5641 5686 5817
imp 281 122
spec 111 8 585
spec 5819 0 5820
mp 105 5821 585
mp 109 5818 5822
mp 5587 5636 5823
mp 2817 5824 585
mp 2852 5582 5825
mp 2837 2842 5826
intro 5827
mp 2818 2826 5828
mp 707 2813 5829
intro 5830
intro 5831
intro 5832
intro 5833
intro 5834
gen 5835
gen 5836
gen 5837
gen 5838
gen 5839
spec 703 237 5840
spec 681 128 5841
spec 658 20 5842
spec 634 8 5843
spec 610 0 5844
mp 591 5845 585
mp 586 5846 585
mp 569 5847 585
mp 549 5848 585
mp 105 5849 585
mp 584 585 5850
intro 5851
= 11 595
imp 5853 95
all 5854
imp 5855 95
+ 8 362
s 5857
+ 5858 0
+ 595 595
= 5859 5860
imp 5861 95
all 5862
imp 5863 95
imp 5856 5864
imp 599 5865
= 161 614
imp 5867 95
all 5868
imp 5869 95
= 11 614
imp 5871 95
all 5872
imp 5873 95
+ 8 20
s 5875
+ 5876 0
+ 614 614
= 5877 5878
imp 5879 95
all 5880
imp 5881 95
imp 5874 5882
imp 5870 5883
all 5884
+ 113 57
= 161 5886
imp 5887 95
all 5888
imp 5889 95
= 11 5886
imp 5891 95
all 5892
imp 5893 95
+ 5886 5886
= 5877 5895
imp 5896 95
all 5897
imp 5898 95
imp 5894 5899
imp 5890 5900
all 5901
all 5902
+ 5895 0
= 5904 5875
imp 5905 95
all 5906
imp 5907 95
imp 5908 95
+ 691 691
+ 5910 0
= 5911 8
imp 5912 95
all 5913
imp 5914 95
imp 5915 95
= 10 5910
imp 5917 95
all 5918
imp 5919 95
imp 5916 5920
+ 20 57
+ 5922 5922
spec 233 5923 585
spec 5921 16 5924
+ 5895 5875
s 5926
+ 5927 0
= 5928 5926
imp 5929 95
all 5930
imp 5931 95
+ 5923 16
spec 173 5933 585
+ 160 8
+ 5935 5895
+ 5936 0
= 5937 5926
imp 5938 95
all 5939
imp 5940 95
= 5928 5936
imp 5942 95
all 5943
imp 5944 95
+ 5910 671
s 5946
+ 5947 0
+ 258 20
+ 5949 5910
= 5948 5950
imp 5951 95
all 5952
imp 5953 95
+ 5950 0
= 5955 8
imp 5956 95
all 5957
imp 5958 95
= 5948 8
imp 5960 95
all 5961
imp 5962 95
imp 5959 5963
imp 5954 5964
+ 533 533
+ 5966 2828
s 5967
+ 5968 0
= 5969 20
imp 5970 95
all 5971
imp 5972 95
= 5969 8
imp 5974 95
all 5975
imp 5976 95
imp 109 5977
imp 5973 5978
all 5979
+ 10 5923
s 5933
spec 126 5982 585
spec 5980 5981 5983
spec 5965 5933 5984
+ 5982 1
= 5986 5981
spec 5943 1 585
+ 5927 1
= 5989 0
* 807 20
s 807
+ 5991 5992
+ 2914 5993
+ 61 5994
= 0 5936
= 5936 0
+ 355 57
+ 2914 5998
+ 61 5999
+ 5991 807
+ 804 6001
+ 54 6002
+ 6000 6003
+ 5999 6002
= 6005 5994
+ 821 57
+ 2915 6007
* 807 113
+ 6009 807
+ 355 6010
+ 6008 6011
+ 6009 5992
+ 2915 6013
= 6012 6014
+ 61 6008
+ 54 6011
+ 6016 6017
+ 61 6014
= 6018 6019
imp 6015 6020
imp 1036 6021
+ 821 2917
+ 817 6023
= 6024 8
+ 61 817
+ 54 6023
+ 6026 6027
= 6028 1051
imp 6025 6029
imp 1036 6030
all 6031
+ 815 2938
+ 834 6033
= 6034 8
+ 61 834
+ 54 6033
+ 6036 6037
= 6038 372
imp 6035 6039
imp 1056 6040
all 6041
all 6042
+ 857 113
= 6044 8
+ 61 857
+ 6046 904
= 6047 372
imp 6045 6048
imp 1056 6049
all 6050
all 6051
all 6052
spec 1085 5999 1098
spec 6053 6002 6054
spec 6043 57 6055
spec 6032 5994 6056
spec 6022 0 6057
mp 1036 6058 1104
+ 5998 6001
= 6060 5993
+ 6007 6010
= 6062 6013
+ 61 6007
+ 54 6010
+ 6064 6065
+ 61 6013
= 6066 6067
imp 6063 6068
imp 1036 6069
+ 816 2917
= 6071 8
+ 61 816
+ 54 2917
+ 6073 6074
= 6075 1051
imp 6072 6076
imp 1036 6077
all 6078
+ 833 2938
= 6080 8
+ 54 2938
+ 1039 6082
= 6083 372
imp 6081 6084
imp 1056 6085
all 6086
all 6087
+ 856 113
= 6089 8
+ 1048 904
= 6091 372
imp 6090 6092
imp 1056 6093
all 6094
all 6095
all 6096
spec 1085 5998 1098
spec 6097 6001 6098
spec 6088 57 6099
spec 6079 5993 6100
spec 6070 8 6101
mp 1036 6102 1104
+ 57 807
= 6104 5992
+ 1110 3129
+ 3126 5992
= 6106 6107
imp 6105 6108
imp 4539 6109
= 6104 8
= 6106 3133
imp 6111 6112
imp 4539 6113
all 6114
= 6106 372
imp 6111 6116
imp 4548 6117
all 6118
all 6119
spec 4561 807 4571
spec 6120 807 6121
spec 6115 5992 6122
spec 6110 20 6123
mp 4539 6124 4576
= 6104 0
+ 807 57
= 6127 0
s 2077
= 6129 185
refl 6129
law 6131
subst 6130 2077 807 2108 6132
addS 807 1
law 6134
subst 6128 6129 5992 6133 6135
+ 0 57
= 221 6137
spec 18 57 585
spec 6138 807 6139
subst 6126 6127 5992 6136 6140
mp 6105 6125 6141
mp 6061 6103 6142
mp 6006 6059 6143
= 5923 6003
= 10 6000
+ 2914 6008
= 5935 6147
= 5895 0
+ 6147 0
= 5936 6150
imp 6149 6151
imp 6148 6152
= 5949 8
= 5910 0
= 5950 11
imp 6155 6156
imp 6154 6157
all 6158
+ 235 113
= 6160 8
+ 6160 20
= 6162 11
imp 281 6163
imp 6161 6164
all 6165
all 6166
spec 351 10 585
spec 6167 5923 6168
spec 6159 6000 6169
spec 6153 6003 6170
= 5935 0
+ 54 5999
+ 355 1
+ 804 6174
+ 61 6175
+ 6173 6176
+ 5999 6175
= 6178 5999
+ 821 1
+ 355 6180
+ 6008 6181
= 6182 6008
+ 54 6008
+ 61 6181
+ 6184 6185
= 6186 6016
imp 6183 6187
imp 1109 6188
+ 817 1874
= 6190 8
+ 54 817
+ 61 1874
+ 6192 6193
= 6194 1051
imp 6191 6195
imp 1109 6196
all 6197
+ 834 1881
= 6199 8
+ 991 3737
= 6201 372
imp 6200 6202
imp 1122 6203
all 6204
all 6205
+ 1000 1130
= 6207 372
imp 6045 6208
imp 1122 6209
all 6210
all 6211
all 6212
spec 1145 5999 1146
spec 6213 6175 6214
spec 6206 57 6215
spec 6198 5999 6216
spec 6189 0 6217
mp 1109 6218 1152
+ 5998 6174
= 6220 5998
+ 6007 6180
= 6222 6007
+ 54 6180
+ 6064 6224
= 6225 6064
imp 6223 6226
imp 1036 6227
= 1366 8
+ 54 1201
+ 6073 6230
= 6231 1051
imp 6229 6232
imp 1036 6233
all 6234
= 1368 8
+ 1039 2037
= 6237 372
imp 6236 6238
imp 1056 6239
all 6240
all 6241
spec 6097 6174 6098
spec 6242 57 6243
spec 6235 5998 6244
spec 6228 8 6245
mp 1036 6246 1104
spec 1413 20 1434
mp 831 6248 939
mp 1036 6249 1104
mp 6221 6247 6250
mp 6179 6219 6251
= 0 6176
= 9 6173
+ 804 6008
= 160 6255
+ 6255 0
= 5935 6257
imp 105 6258
imp 6256 6259
= 258 8
= 5949 11
imp 281 6262
imp 6261 6263
all 6264
= 235 8
+ 235 20
= 6267 11
imp 281 6268
imp 6266 6269
all 6270
all 6271
spec 351 9 585
spec 6272 0 6273
spec 6265 6173 6274
spec 6260 6176 6275
= 160 0
+ 57 8
= 1456 0
+ 804 5998
+ 54 6280
+ 2914 6174
+ 54 6282
+ 6281 6283
+ 6280 6282
= 6285 5999
+ 355 6007
+ 2915 6180
+ 6287 6288
= 6289 6008
+ 54 6287
+ 54 6288
+ 6291 6292
= 6293 6184
imp 6290 6294
imp 831 6295
= 1321 8
+ 54 1197
+ 54 1202
+ 6298 6299
= 6300 870
imp 6297 6301
imp 831 6302
all 6303
= 1323 8
= 1327 372
imp 6305 6306
imp 875 6307
all 6308
all 6309
+ 1224 113
= 6311 8
+ 1333 904
= 6313 372
imp 6312 6314
imp 875 6315
all 6316
all 6317
all 6318
spec 920 6280 933
spec 6319 6282 6320
spec 6310 1 6321
spec 6304 5999 6322
spec 6296 0 6323
mp 831 6324 939
+ 54 6007
+ 61 6180
+ 6326 6327
= 6328 6064
imp 6223 6329
imp 1109 6330
+ 54 816
+ 61 1201
+ 6332 6333
= 6334 1051
imp 6229 6335
imp 1109 6336
all 6337
= 1372 372
imp 6236 6339
imp 1122 6340
all 6341
all 6342
+ 1378 1130
= 6344 372
imp 6090 6345
imp 1122 6346
all 6347
all 6348
all 6349
spec 1145 5998 1146
spec 6350 6174 6351
spec 6343 57 6352
spec 6338 5998 6353
spec 6331 8 6354
mp 1109 6355 1152
mp 6221 6356 6250
mp 6286 6325 6357
= 8 6283
= 57 6281
+ 804 6287
= 57 6361
+ 6361 0
= 1456 6363
imp 281 6364
imp 6362 6365
= 1128 11
imp 3408 6367
imp 1450 6368
all 6369
spec 1461 8 1462
spec 6370 6281 6371
spec 6366 6283 6372
= 57 6280
spec 1470 6280 1472
= 57 5998
spec 1476 5998 1482
spec 1486 57 1492
mp 1504 6378 1515
mp 6376 6377 6379
mp 6374 6375 6380
mp 6360 6373 6381
+ 804 6288
= 0 6383
= 6383 0
+ 1 6282
+ 1 6288
= 6387 5
= 6288 0
+ 8 6174
+ 20 6180
= 6391 28
= 6180 0
= 6180 2
refl 6174
law 6395
subst 6394 355 1 1570 6396
subst 6393 830 1 1547 6397
refl 6390
law 6399
subst 6392 6174 1 6398 6400
+ 0 6180
= 6288 6402
refl 6282
law 6404
subst 6403 2914 8 4115 6405
subst 6389 6390 4105 6401 6406
subst 6389 4105 8 4107 6407
refl 6386
law 6409
subst 6388 6282 8 6408 6410
+ 0 6288
= 6383 6412
refl 6283
law 6414
subst 6413 54 1 1592 6415
subst 6385 6386 4099 6411 6416
subst 6385 4099 8 4100 6417
subst 6384 6283 8 6418 6415
mp 6359 6382 6419
subst 6279 6284 6173 6358 6420
spec 353 8 585
subst 6277 6278 6173 6421 6422
mp 6254 6276 6423
+ 2914 6181
= 0 6425
= 6425 0
+ 0 6175
+ 8 6181
= 6429 11
= 6181 0
+ 1 6174
+ 1 6180
= 6433 5
refl 6432
law 6435
subst 6434 6174 1 6398 6436
= 6181 6402
refl 6175
law 6439
subst 6438 804 1 1581 6440
subst 6431 6432 830 6437 6441
subst 6431 830 1 1547 6442
refl 6428
law 6444
subst 6430 6175 1 6443 6445
+ 0 6181
= 6425 6447
refl 6176
law 6449
subst 6448 61 0 4084 6450
subst 6427 6428 2 6446 6451
subst 6427 2 0 4048 6452
subst 6426 6176 0 6453 6450
mp 6253 6424 6454
subst 6172 6177 6000 6252 6455
mp 6146 6171 6456
+ 2915 57
+ 804 6458
+ 54 6459
+ 6460 6460
+ 6459 6459
= 6462 6002
+ 805 57
+ 355 6464
+ 6465 6465
= 6466 6011
+ 54 6465
+ 6468 6468
= 6469 6017
imp 6467 6470
imp 831 6471
+ 823 823
= 6473 8
+ 54 823
+ 6475 6475
= 6476 870
imp 6474 6477
imp 831 6478
all 6479
+ 839 839
= 6481 8
+ 992 992
= 6483 372
imp 6482 6484
imp 875 6485
all 6486
all 6487
+ 862 113
= 6489 8
+ 1001 904
= 6491 372
imp 6490 6492
imp 875 6493
all 6494
all 6495
all 6496
spec 920 6459 933
spec 6497 6459 6498
spec 6488 1 6499
spec 6480 6002 6500
spec 6472 0 6501
mp 831 6502 939
+ 6458 6458
= 6504 6001
+ 6464 6464
= 6506 6010
+ 54 6464
+ 6508 6508
= 6509 6065
imp 6507 6510
imp 831 6511
+ 822 822
= 6513 8
+ 54 822
+ 6515 6515
= 6516 870
imp 6514 6517
imp 831 6518
all 6519
+ 838 838
= 6521 8
+ 1040 1040
= 6523 372
imp 6522 6524
imp 875 6525
all 6526
all 6527
+ 861 113
= 6529 8
+ 1049 904
= 6531 372
imp 6530 6532
imp 875 6533
all 6534
all 6535
all 6536
spec 920 6458 933
spec 6537 6458 6538
spec 6528 1 6539
spec 6520 6001 6540
spec 6512 8 6541
mp 831 6542 939
+ 1111 1111
= 6544 3129
imp 1107 6545
imp 1107 6546
= 6544 3133
imp 1117 6548
imp 1107 6549
all 6550
= 6544 372
imp 1117 6552
imp 3601 6553
all 6554
all 6555
spec 4793 57 4794
spec 6556 807 6557
spec 6551 807 6558
spec 6547 20 6559
mp 1107 6560 1162
mp 1107 6561 1162
mp 6505 6543 6562
mp 6463 6503 6563
= 5922 6460
+ 804 6465
= 5886 6566
= 5886 0
+ 6566 0
= 5895 6569
imp 6568 6570
imp 6567 6571
= 691 8
= 691 0
= 5910 11
imp 6574 6575
imp 6573 6576
all 6577
= 533 8
+ 533 20
= 6580 11
imp 281 6581
imp 6579 6582
all 6583
all 6584
spec 351 5922 585
spec 6585 5922 6586
spec 6578 6460 6587
spec 6572 6460 6588
+ 2915 1
+ 804 6590
+ 54 6591
+ 6592 6281
+ 6591 6280
= 6594 6459
+ 805 1
+ 355 6596
+ 6597 6287
= 6598 6465
+ 54 6597
+ 6600 6291
= 6601 6468
imp 6599 6602
imp 831 6603
= 2592 8
+ 54 1606
+ 6606 6298
= 6607 870
imp 6605 6608
imp 831 6609
all 6610
= 2594 8
= 2596 372
imp 6612 6613
imp 875 6614
all 6615
all 6616
+ 1625 113
= 6618 8
+ 1696 904
= 6620 372
imp 6619 6621
imp 875 6622
all 6623
all 6624
all 6625
spec 920 6591 933
spec 6626 6280 6627
spec 6617 1 6628
spec 6611 6459 6629
spec 6604 0 6630
mp 831 6631 939
+ 6590 5998
= 6633 6458
+ 6596 6007
= 6635 6464
+ 54 6596
+ 6637 6326
= 6638 6508
imp 6636 6639
imp 831 6640
= 2631 8
+ 54 1605
+ 6643 6332
= 6644 870
imp 6642 6645
imp 831 6646
all 6647
= 2633 8
= 2635 372
imp 6649 6650
imp 875 6651
all 6652
all 6653
+ 1624 113
= 6655 8
+ 1727 904
= 6657 372
imp 6656 6658
imp 875 6659
all 6660
all 6661
all 6662
spec 920 6590 933
spec 6663 5998 6664
spec 6654 1 6665
spec 6648 6458 6666
spec 6641 8 6667
mp 831 6668 939
spec 2673 20 2695
mp 1036 6670 1104
mp 1109 6671 1152
mp 6634 6669 6672
mp 6595 6632 6673
= 20 6592
+ 804 6597
= 113 6676
+ 6676 0
= 5886 6678
imp 1467 6679
imp 6677 6680
= 691 11
imp 1467 6682
imp 5342 6683
all 6684
spec 5556 57 5557
spec 6685 6592 6686
spec 6681 6281 6687
= 0 6676
= 6676 0
+ 1 6591
+ 1 6597
= 6692 5
= 6597 0
+ 1 6590
+ 1 6596
= 6696 5
= 6596 0
= 6596 2
refl 6590
law 6700
subst 6699 2915 20 3873 6701
subst 6698 3849 20 3851 6702
refl 6695
law 6704
subst 6697 6590 20 6703 6705
+ 0 6596
= 6597 6707
refl 6591
law 6709
subst 6708 804 1 1581 6710
subst 6694 6695 3839 6706 6711
subst 6694 3839 20 3840 6712
refl 6691
law 6714
subst 6693 6591 20 6713 6715
+ 0 6597
= 6676 6717
refl 6592
law 6719
subst 6718 54 1 1592 6720
subst 6690 6691 3839 6716 6721
subst 6690 3839 20 3840 6722
subst 6689 6592 20 6723 6720
mp 6675 6688 6724
mp 6360 6725 6381
subst 6568 6593 6460 6674 6726
mp 6565 6589 6727
mp 6565 6728 6727
subst 6149 6461 6003 6564 6729
mp 6145 6457 6730
subst 5997 6004 5995 6144 6731
refl 5981
law 6733
subst 5996 5981 5995 6732 6734
+ 54 6175
+ 5995 6736
+ 5994 6175
= 6738 5994
+ 6014 6181
= 6740 6014
+ 54 6181
+ 6019 6742
= 6743 6019
imp 6741 6744
imp 1036 6745
+ 2916 5992
+ 805 6747
+ 6748 1874
= 6749 8
+ 61 6748
+ 54 1874
+ 6751 6752
= 6753 1051
imp 6750 6754
imp 1036 6755
all 6756
+ 2932 5992
+ 806 6758
+ 6759 1881
= 6760 8
+ 61 6759
+ 6762 1993
= 6763 372
imp 6761 6764
imp 1056 6765
all 6766
all 6767
+ 2949 5992
+ 837 6769
+ 6770 113
= 6771 8
+ 61 6770
+ 6773 904
= 6774 372
imp 6772 6775
imp 1056 6776
all 6777
all 6778
all 6779
spec 1085 5994 1098
spec 6780 6175 6781
spec 6768 57 6782
spec 6757 5994 6783
spec 6746 0 6784
mp 1036 6785 1104
+ 5993 6174
= 6787 5993
+ 6013 6180
= 6789 6013
+ 6067 6224
= 6791 6067
imp 6790 6792
imp 1036 6793
+ 6747 1201
= 6795 8
+ 61 6747
+ 6797 6230
= 6798 1051
imp 6796 6799
imp 1036 6800
all 6801
+ 6758 1212
= 6803 8
+ 61 6758
+ 6805 2037
= 6806 372
imp 6804 6807
imp 1056 6808
all 6809
all 6810
+ 6769 113
= 6812 8
+ 61 6769
+ 6814 904
= 6815 372
imp 6813 6816
imp 1056 6817
all 6818
all 6819
all 6820
spec 1085 5993 1098
spec 6821 6174 6822
spec 6811 57 6823
spec 6802 5993 6824
spec 6794 8 6825
mp 1036 6826 1104
+ 5992 1
= 6828 5992
+ 6107 1409
= 6830 6107
imp 6829 6831
imp 2078 6832
= 6828 8
= 6830 3133
imp 6834 6835
imp 2078 6836
all 6837
= 6830 372
imp 6834 6839
imp 3138 6840
all 6841
all 6842
+ 5992 113
= 6844 8
+ 6107 904
= 6846 372
imp 6845 6847
imp 3138 6848
all 6849
all 6850
all 6851
spec 3159 5992 3172
spec 6852 1 6853
spec 6843 807 6854
spec 6838 5992 6855
spec 6833 20 6856
mp 2078 6857 2108
spec 3 5992 585
mp 6829 6858 6859
mp 6788 6827 6860
mp 6739 6786 6861
= 1 6736
= 5982 5995
+ 2914 6014
= 5927 6865
+ 6865 0
= 5989 6867
imp 2118 6868
imp 6866 6869
= 5947 8
+ 5947 1
= 6872 11
imp 2118 6873
imp 6871 6874
all 6875
= 5968 8
+ 5968 20
= 6878 11
imp 281 6879
imp 6877 6880
all 6881
all 6882
spec 351 5982 585
spec 6883 1 6884
spec 6876 5995 6885
spec 6870 6736 6886
= 5927 0
+ 57 5933
+ 57 5926
= 6890 0
+ 2914 6001
+ 61 6892
+ 6281 6893
+ 6280 6892
= 6895 5994
+ 2915 6010
+ 6287 6897
= 6898 6014
+ 61 6897
+ 6291 6900
= 6901 6019
imp 6899 6902
imp 1109 6903
+ 1197 2918
= 6905 8
+ 61 2918
+ 6298 6907
= 6908 1051
imp 6906 6909
imp 1109 6910
all 6911
+ 1209 2939
= 6913 8
+ 1325 3046
= 6915 372
imp 6914 6916
imp 1122 6917
all 6918
all 6919
+ 1333 1130
= 6921 372
imp 6312 6922
imp 1122 6923
all 6924
all 6925
all 6926
spec 1145 6280 1146
spec 6927 6892 6928
spec 6920 57 6929
spec 6912 5994 6930
spec 6904 0 6931
mp 1109 6932 1152
+ 61 6010
+ 6326 6934
= 6935 6067
imp 6063 6936
imp 1109 6937
+ 61 2917
+ 6332 6939
= 6940 1051
imp 6072 6941
imp 1109 6942
all 6943
+ 1370 3089
= 6945 372
imp 6081 6946
imp 1122 6947
all 6948
all 6949
spec 6350 6001 6351
spec 6950 57 6951
spec 6944 5993 6952
spec 6938 8 6953
mp 1109 6954 1152
mp 6061 6955 6142
mp 6896 6933 6956
= 5933 6893
= 5926 0
= 6890 6363
imp 6959 6960
imp 6362 6961
= 5946 0
+ 57 5946
= 6964 11
imp 6963 6965
imp 1450 6966
all 6967
spec 1461 5933 1462
spec 6968 6281 6969
spec 6962 6893 6970
mp 6360 6971 6381
+ 61 6282
+ 6003 6973
+ 6002 6282
= 6975 6892
+ 6011 6288
= 6977 6897
+ 61 6288
+ 6017 6979
= 6980 6900
imp 6978 6981
imp 1109 6982
+ 6023 1202
= 6984 8
+ 61 1202
+ 6027 6986
= 6987 1051
imp 6985 6988
imp 1109 6989
all 6990
+ 6033 1213
= 6992 8
+ 6037 5079
= 6994 372
imp 6993 6995
imp 1122 6996
all 6997
all 6998
+ 832 4149
+ 7000 113
= 7001 8
+ 54 7000
+ 7003 1130
= 7004 372
imp 7002 7005
imp 1122 7006
all 7007
all 7008
all 7009
spec 1145 6002 1146
spec 7010 6282 7011
spec 6999 57 7012
spec 6991 6892 7013
spec 6983 0 7014
mp 1109 7015 1152
+ 6001 6174
= 7017 6001
+ 6010 6180
= 7019 6010
+ 6065 6327
= 7021 6934
imp 7020 7022
imp 1109 7023
= 4276 8
+ 6074 6333
= 7026 1051
imp 7025 7027
imp 1109 7028
all 7029
= 4278 8
+ 6082 1371
= 7032 372
imp 7031 7033
imp 1122 7034
all 7035
all 7036
+ 4149 113
= 7038 8
+ 54 4149
+ 7040 1130
= 7041 372
imp 7039 7042
imp 1122 7043
all 7044
all 7045
all 7046
spec 1145 6001 1146
spec 7047 6174 7048
spec 7037 57 7049
spec 7030 6001 7050
spec 7024 8 7051
mp 1109 7052 1152
spec 4320 20 4340
mp 2078 7054 2108
mp 2078 7055 2108
mp 7018 7053 7056
mp 6976 7016 7057
= 16 6973
+ 804 6011
= 5895 7060
= 5875 0
+ 7060 0
= 5926 7063
imp 7062 7064
imp 7061 7065
= 5910 8
= 671 0
= 5946 11
imp 7068 7069
imp 7067 7070
all 7071
= 5966 8
+ 5966 20
= 7074 11
imp 281 7075
imp 7073 7076
all 7077
all 7078
spec 351 5923 585
spec 7079 16 7080
spec 7072 6003 7081
spec 7066 6973 7082
mp 6145 7083 6730
+ 6176 6283
+ 6175 6282
= 7086 6282
+ 6181 6288
= 7088 6288
+ 6185 6292
= 7090 6979
imp 7089 7091
imp 1036 7092
= 5437 8
+ 6193 6299
= 7095 1051
imp 7094 7096
imp 1036 7097
all 7098
= 5439 8
= 5441 372
imp 7100 7101
imp 1056 7102
all 7103
all 7104
+ 1895 113
= 7106 8
+ 3744 904
= 7108 372
imp 7107 7109
imp 1056 7110
all 7111
all 7112
all 7113
spec 1085 6175 1098
spec 7114 6282 7115
spec 7105 57 7116
spec 7099 6282 7117
spec 7093 0 7118
mp 1036 7119 1104
+ 6174 6174
= 7121 6174
+ 6180 6180
= 7123 6180
+ 6224 6327
= 7125 6327
imp 7124 7126
imp 1109 7127
= 5474 8
+ 6230 6333
= 7130 1051
imp 7129 7131
imp 1109 7132
all 7133
= 5476 8
= 5478 372
imp 7135 7136
imp 1122 7137
all 7138
all 7139
+ 1227 113
= 7141 8
+ 2045 1130
= 7143 372
imp 7142 7144
imp 1122 7145
all 7146
all 7147
all 7148
spec 1145 6174 1146
spec 7149 6174 7150
spec 7140 57 7151
spec 7134 6174 7152
spec 7128 8 7153
mp 1109 7154 1152
spec 5513 20 5533
mp 831 7156 939
mp 831 7157 939
mp 7122 7155 7158
mp 7087 7120 7159
= 8 6425
+ 6425 0
= 5875 7162
imp 281 7163
imp 7161 7164
= 671 11
imp 3408 7166
imp 40 7167
all 7168
spec 351 0 585
spec 350 8 7170
spec 7169 6176 7171
spec 7165 6283 7172
mp 6253 7173 6454
mp 6359 7174 6419
subst 7062 7085 6973 7160 7175
mp 7059 7084 7176
subst 6959 6974 6893 7058 7177
mp 6958 6972 7178
subst 6891 6894 5995 6957 7179
spec 353 5933 585
subst 6888 6889 5995 7180 7181
mp 6864 6887 7182
= 1 6175
spec 2737 6175 2738
= 1 6174
spec 2742 6174 2743
spec 2747 1 2748
mp 2755 7188 2761
mp 7186 7187 7189
mp 7184 7185 7190
mp 6863 7183 7191
subst 5990 6737 5995 6862 7192
subst 5990 5995 5981 6735 7193
mp 5987 5988 7194
intro 7195
mp 5945 5985 7196
+ 5935 0
= 7198 5895
imp 7199 95
all 7200
imp 7201 95
+ 5949 0
= 7203 5910
imp 7204 95
all 7205
imp 7206 95
+ 5910 8
= 5955 7208
imp 7209 95
all 7210
imp 7211 95
imp 5915 7212
imp 7207 7213
+ 6160 0
= 7215 5966
imp 7216 95
all 7217
imp 7218 95
+ 6162 0
+ 5966 8
= 7220 7221
imp 7222 95
all 7223
imp 7224 95
imp 109 7225
imp 7219 7226
all 7227
+ 238 128
+ 7229 0
= 7230 113
imp 7231 95
all 7232
imp 7233 95
+ 7229 20
+ 7235 0
= 7236 136
imp 7237 95
all 7238
imp 7239 95
imp 109 7240
imp 7234 7241
all 7242
all 7243
spec 145 10 585
spec 7244 5923 7245
spec 7228 5923 7246
spec 7214 16 7247
= 259 691
imp 7249 95
all 7250
imp 7251 95
+ 691 8
= 7203 7253
imp 7254 95
all 7255
imp 7256 95
imp 109 7257
imp 7252 7258
+ 6267 0
= 7260 2844
imp 7261 95
all 7262
imp 7263 95
imp 109 7264
imp 685 7265
all 7266
= 587 113
imp 7268 95
all 7269
imp 7270 95
+ 238 20
+ 7272 0
= 7273 136
imp 7274 95
all 7275
imp 7276 95
imp 109 7277
imp 7271 7278
all 7279
all 7280
spec 145 9 585
spec 7281 5922 7282
spec 7267 0 7283
spec 7259 5922 7284
mp 5890 7285 585
mp 5894 7286 585
mp 7202 7248 7287
mp 5908 7288 585
mp 5941 7197 7289
mp 5932 5934 7290
intro 7291
mp 5909 5925 7292
intro 7293
intro 7294
gen 7295
gen 7296
gen 7297
spec 5903 237 7298
spec 5885 128 7299
spec 5866 20 7300
mp 591 7301 585
mp 569 7302 585
mp 563 585 7303
mp 105 5852 7304
intro 7305
imp 627 95
all 7307
imp 7308 95
imp 543 7309
= 625 5857
imp 650 95
all 7312
imp 7313 95
imp 7311 7314
all 7315
= 648 5875
imp 672 95
all 7318
imp 7319 95
imp 7317 7320
all 7321
all 7322
+ 5886 0
= 7324 5875
imp 693 95
all 7326
imp 7327 95
imp 7325 7328
all 7329
all 7330
all 7331
s 671
+ 7333 0
= 7334 691
imp 7335 95
all 7336
imp 7337 95
imp 7338 95
s 2828
+ 7340 0
= 7341 8
imp 7342 95
all 7343
imp 7344 95
imp 7345 95
= 11 2828
imp 7347 95
all 7348
imp 7349 95
imp 7346 7350
spec 343 5875 585
spec 7351 5886 7352
+ 671 691
s 7354
+ 7355 0
= 7356 7354
imp 7357 95
all 7358
imp 7359 95
+ 5875 5886
spec 173 7361 585
+ 7253 7333
+ 7363 0
= 7364 7354
imp 7365 95
all 7366
imp 7367 95
= 7356 7363
imp 7369 95
all 7370
imp 7371 95
+ 2828 533
s 7373
+ 7374 0
+ 6580 7340
= 7375 7376
imp 7377 95
all 7378
imp 7379 95
+ 7376 0
= 7381 8
imp 7382 95
all 7383
imp 7384 95
= 7375 8
imp 7386 95
all 7387
imp 7388 95
imp 7385 7389
imp 7380 7390
+ 2858 519
s 7392
+ 7393 0
= 7394 20
imp 7395 95
all 7396
imp 7397 95
= 7394 8
imp 7399 95
all 7400
imp 7401 95
imp 109 7402
imp 7398 7403
all 7404
+ 7324 5876
s 7361
spec 126 7407 585
spec 7405 7406 7408
spec 7391 7361 7409
+ 7407 0
= 7411 7406
spec 7370 0 585
+ 7355 8
= 7414 0
+ 805 807
+ 2915 7416
+ 2914 7417
+ 61 7418
= 0 7363
= 7363 0
+ 61 6566
+ 54 6147
+ 7422 7423
+ 6566 6147
= 7425 7418
+ 2915 817
+ 824 7427
+ 2915 809
= 7428 7429
+ 61 824
+ 54 7427
+ 7431 7432
+ 61 7429
= 7433 7434
imp 7430 7435
imp 1036 7436
+ 805 834
+ 840 7438
= 7439 8
+ 54 7438
+ 5040 7441
= 7442 1051
imp 7440 7443
imp 1036 7444
all 7445
+ 806 857
+ 863 7447
= 7448 8
+ 54 7447
+ 5048 7450
= 7451 372
imp 7449 7452
imp 1056 7453
all 7454
all 7455
+ 884 113
= 7457 8
+ 5057 904
= 7459 372
imp 7458 7460
imp 1056 7461
all 7462
all 7463
all 7464
spec 1085 6566 1098
spec 7465 6147 7466
spec 7456 57 7467
spec 7446 7418 7468
spec 7437 0 7469
mp 1036 7470 1104
+ 6465 6008
= 7472 7417
+ 823 817
= 7474 809
+ 6475 6026
+ 61 809
= 7476 7477
imp 7475 7478
imp 1109 7479
+ 839 834
= 7481 8
+ 992 6036
= 7483 1051
imp 7482 7484
imp 1109 7485
all 7486
+ 862 857
= 7488 8
+ 1001 6046
= 7490 372
imp 7489 7491
imp 1122 7492
all 7493
all 7494
+ 883 113
= 7496 8
+ 1010 1130
= 7498 372
imp 7497 7499
imp 1122 7500
all 7501
all 7502
all 7503
spec 1145 6465 1146
spec 7504 6008 7505
spec 7495 57 7506
spec 7487 7417 7507
spec 7480 8 7508
mp 1109 7509 1152
+ 6464 6007
= 7511 7416
+ 822 816
= 7513 808
+ 6515 6073
+ 61 808
= 7515 7516
imp 7514 7517
imp 1109 7518
+ 838 833
= 7520 8
+ 1040 1039
= 7522 1051
imp 7521 7523
imp 1109 7524
all 7525
+ 861 856
= 7527 8
+ 1049 1048
= 7529 372
imp 7528 7530
imp 1122 7531
all 7532
all 7533
+ 882 113
= 7535 8
+ 1060 1130
= 7537 372
imp 7536 7538
imp 1122 7539
all 7540
all 7541
all 7542
spec 1145 6464 1146
spec 7543 6007 7544
spec 7534 57 7545
spec 7526 7416 7546
spec 7519 20 7547
mp 1109 7548 1152
+ 1111 1110
= 7550 1113
imp 1107 7551
imp 1036 7552
= 7550 1051
imp 1117 7554
imp 1036 7555
all 7556
= 7550 372
imp 1117 7558
imp 1056 7559
all 7560
all 7561
spec 2473 57 2474
spec 7562 57 7563
spec 7557 807 7564
spec 7553 113 7565
mp 1036 7566 1104
mp 1107 7567 1162
mp 7512 7549 7568
mp 7473 7510 7569
mp 7426 7471 7570
= 5876 7423
= 7324 7422
= 7253 4975
= 7333 0
+ 4975 0
= 7363 7576
imp 7575 7577
imp 7574 7578
= 6580 8
= 7340 0
= 7376 11
imp 7581 7582
imp 7580 7583
all 7584
+ 519 113
= 7586 8
+ 7586 20
= 7588 11
imp 281 7589
imp 7587 7590
all 7591
all 7592
spec 351 7324 585
spec 7593 5876 7594
spec 7585 7422 7595
spec 7579 7423 7596
= 7253 0
+ 54 6566
+ 804 6181
+ 61 7600
+ 7599 7601
+ 6566 7600
= 7603 6566
+ 54 824
+ 61 1875
+ 7605 7606
= 7607 7431
imp 3945 7608
imp 1109 7609
= 3946 8
+ 946 3274
= 7612 1051
imp 7611 7613
imp 1109 7614
all 7615
+ 955 3282
= 7617 372
imp 3953 7618
imp 1122 7619
all 7620
all 7621
+ 964 1130
= 7623 372
imp 7458 7624
imp 1122 7625
all 7626
all 7627
all 7628
spec 1145 6566 1146
spec 7629 7600 7630
spec 7622 57 7631
spec 7616 6566 7632
spec 7610 0 7633
mp 1109 7634 1152
+ 6465 6181
= 7636 6465
+ 6475 6752
= 7638 6475
imp 3973 7639
imp 831 7640
= 3974 8
= 3976 870
imp 7642 7643
imp 831 7644
all 7645
= 3982 372
imp 3981 7647
imp 875 7648
all 7649
all 7650
+ 1010 904
= 7652 372
imp 7497 7653
imp 875 7654
all 7655
all 7656
all 7657
spec 920 6465 933
spec 7658 6181 7659
spec 7651 1 7660
spec 7646 6465 7661
spec 7641 8 7662
mp 831 7663 939
+ 6464 6180
= 7665 6464
+ 6515 6230
= 7667 6515
imp 2416 7668
imp 831 7669
= 2417 8
= 4000 870
imp 7671 7672
imp 831 7673
all 7674
= 4004 372
imp 2424 7676
imp 875 7677
all 7678
all 7679
+ 1060 904
= 7681 372
imp 7536 7682
imp 875 7683
all 7684
all 7685
all 7686
spec 920 6464 933
spec 7687 6180 7688
spec 7680 1 7689
spec 7675 6464 7690
spec 7670 20 7691
mp 831 7692 939
spec 2457 113 2477
mp 1036 7694 1104
mp 1036 7695 1104
mp 7666 7693 7696
mp 7637 7664 7697
mp 7604 7635 7698
= 0 7601
= 5886 7599
= 691 825
+ 825 0
= 7253 7703
imp 105 7704
imp 7702 7705
all 4039
spec 351 5886 585
spec 7707 0 7708
spec 6584 7599 7709
spec 7706 7601 7710
+ 54 6676
+ 54 6361
+ 7712 7713
+ 6676 6361
= 7715 6566
+ 54 1607
+ 54 1198
+ 7717 7718
= 7719 7605
imp 2554 7720
imp 831 7721
= 2555 8
= 2557 870
imp 7723 7724
imp 831 7725
all 7726
= 2563 372
imp 2562 7728
imp 875 7729
all 7730
all 7731
+ 1638 113
= 7733 8
+ 1673 904
= 7735 372
imp 7734 7736
imp 875 7737
all 7738
all 7739
all 7740
spec 920 6676 933
spec 7741 6361 7742
spec 7732 1 7743
spec 7727 6566 7744
spec 7722 0 7745
mp 831 7746 939
= 6607 6475
imp 2593 7748
imp 831 7749
= 2596 870
imp 6612 7751
imp 831 7752
all 7753
= 2602 372
imp 2601 7755
imp 875 7756
all 7757
all 7758
+ 1637 113
= 7760 8
+ 1704 904
= 7762 372
imp 7761 7763
imp 875 7764
all 7765
all 7766
all 7767
spec 920 6597 933
spec 7768 6287 7769
spec 7759 1 7770
spec 7754 6465 7771
spec 7750 8 7772
mp 831 7773 939
= 6644 6515
imp 2632 7775
imp 831 7776
= 2635 870
imp 6649 7778
imp 831 7779
all 7780
= 2641 372
imp 2640 7782
imp 875 7783
all 7784
all 7785
+ 1636 113
= 7787 8
+ 1735 904
= 7789 372
imp 7788 7790
imp 875 7791
all 7792
all 7793
all 7794
spec 920 6596 933
spec 7795 6007 7796
spec 7786 1 7797
spec 7781 6464 7798
spec 7777 20 7799
mp 831 7800 939
spec 2673 113 2695
mp 1036 7802 1104
mp 1109 7803 1152
mp 6636 7801 7804
mp 6599 7774 7805
mp 7716 7747 7806
= 57 7713
= 113 7712
= 128 1608
+ 1608 0
= 691 7811
imp 1467 7812
imp 7810 7813
= 533 11
imp 1467 7815
imp 5550 7816
all 7817
+ 362 20
= 7819 11
imp 281 7820
imp 2708 7821
all 7822
all 7823
spec 351 113 585
spec 7824 57 7825
spec 7818 7712 7826
spec 7814 7713 7827
= 0 1608
= 1608 0
+ 1 6676
= 1802 5
= 1607 0
= 1806 5
= 1606 0
= 1810 5
= 1605 0
= 1605 2
refl 6596
law 7839
subst 7838 805 113 1559 7840
subst 7837 1539 113 1541 7841
refl 6696
law 7843
subst 7836 6596 113 7842 7844
+ 0 1605
= 1606 7846
refl 6597
law 7848
subst 7847 355 1 1570 7849
subst 7835 6696 1525 7845 7850
subst 7835 1525 113 1526 7851
refl 6692
law 7853
subst 7834 6597 113 7852 7854
+ 0 1606
= 1607 7856
refl 6676
law 7858
subst 7857 804 1 1581 7859
subst 7833 6692 1525 7855 7860
subst 7833 1525 113 1526 7861
refl 7831
law 7863
subst 7832 6676 113 7862 7864
+ 0 1607
= 1608 7866
refl 7712
law 7868
subst 7867 54 1 1592 7869
subst 7830 7831 1525 7865 7870
subst 7830 1525 113 1526 7871
subst 7829 7712 113 7872 7869
mp 7809 7828 7873
spec 1470 6361 1472
= 57 6287
spec 1476 6287 1482
= 57 6007
spec 1486 6007 1492
spec 1496 57 1502
mp 1504 7880 1515
mp 7878 7879 7881
mp 7876 7877 7882
mp 6362 7875 7883
mp 7808 7874 7884
subst 6574 7714 7599 7807 7885
mp 7701 7711 7886
= 0 3214
= 3214 0
+ 0 7600
= 4108 11
= 1875 0
+ 1 6181
= 4057 5
= 1874 0
= 3856 5
= 1201 0
= 1201 2
refl 6180
law 7899
subst 7898 821 1 1828 7900
subst 7897 830 1 1547 7901
refl 6433
law 7903
subst 7896 6180 1 7902 7904
+ 0 1201
= 1874 7906
refl 6181
law 7908
subst 7907 355 1 1570 7909
subst 7895 6433 830 7905 7910
subst 7895 830 1 1547 7911
refl 7893
law 7913
subst 7894 6181 1 7912 7914
+ 0 1874
= 1875 7916
refl 7600
law 7918
subst 7917 804 1 1581 7919
subst 7892 7893 830 7915 7920
subst 7892 830 1 1547 7921
refl 7890
law 7923
subst 7891 7600 1 7922 7924
+ 0 1875
= 3214 7926
refl 7601
law 7928
subst 7927 61 0 4084 7929
subst 7889 7890 2 7925 7930
subst 7889 2 0 4048 7931
subst 7888 7601 0 7932 7929
mp 7700 7887 7933
subst 7598 7602 7422 7699 7934
mp 7573 7597 7935
+ 57 5875
+ 57 671
= 7938 0
+ 2914 6288
+ 54 7940
+ 7713 7941
+ 6361 7940
= 7943 6147
+ 1198 4977
= 7945 7427
+ 54 4977
+ 7718 7947
= 7948 7432
imp 7946 7949
imp 831 7950
+ 1210 4984
= 7952 8
+ 1280 5041
= 7954 870
imp 7953 7955
imp 831 7956
all 7957
+ 1225 4995
= 7959 8
+ 1288 5049
= 7961 372
imp 7960 7962
imp 875 7963
all 7964
all 7965
+ 1241 113
= 7967 8
+ 1297 904
= 7969 372
imp 7968 7970
imp 875 7971
all 7972
all 7973
all 7974
spec 920 6361 933
spec 7975 7940 7976
spec 7966 1 7977
spec 7958 6147 7978
spec 7951 0 7979
mp 831 7980 939
+ 6298 6986
= 7982 6026
imp 1322 7983
imp 1109 7984
+ 1325 5079
= 7986 1051
imp 6305 7987
imp 1109 7988
all 7989
+ 1333 5084
= 7991 372
imp 1332 7992
imp 1122 7993
all 7994
all 7995
+ 1240 113
= 7997 8
+ 1342 1130
= 7999 372
imp 7998 8000
imp 1122 8001
all 8002
all 8003
all 8004
spec 1145 6287 1146
spec 8005 6288 8006
spec 7996 57 8007
spec 7990 6008 8008
spec 7985 8 8009
mp 1109 8010 1152
= 6334 6073
imp 1367 8012
imp 1109 8013
= 1372 1051
imp 6236 8015
imp 1109 8016
all 8017
= 1380 372
imp 1377 8019
imp 1122 8020
all 8021
all 8022
+ 877 113
= 8024 8
+ 1387 1130
= 8026 372
imp 8025 8027
imp 1122 8028
all 8029
all 8030
all 8031
spec 1145 6007 1146
spec 8032 6180 8033
spec 8023 57 8034
spec 8018 6007 8035
spec 8014 20 8036
mp 1109 8037 1152
spec 1413 113 1434
mp 831 8039 939
mp 1036 8040 1104
mp 6223 8038 8041
mp 6290 8011 8042
mp 7944 7981 8043
= 5875 7941
+ 1199 0
= 7938 8046
imp 7068 8047
imp 1466 8048
+ 57 2828
= 8050 11
imp 5117 8051
imp 1450 8052
all 8053
spec 1461 5875 1462
spec 8054 7713 8055
spec 8049 7941 8056
mp 7808 8057 7884
+ 54 6425
+ 54 6383
+ 8059 8060
+ 6425 6383
= 8062 7940
+ 54 3661
+ 54 1203
+ 8064 8065
= 8066 7947
imp 5399 8067
imp 831 8068
= 5400 8
= 5402 870
imp 8070 8071
imp 831 8072
all 8073
= 5408 372
imp 5407 8075
imp 875 8076
all 8077
all 8078
+ 3686 113
= 8080 8
+ 3721 904
= 8082 372
imp 8081 8083
imp 875 8084
all 8085
all 8086
all 8087
spec 920 6425 933
spec 8088 6383 8089
spec 8079 1 8090
spec 8074 7940 8091
spec 8069 0 8092
mp 831 8093 939
= 7095 6986
imp 5438 8095
imp 1036 8096
= 5441 1051
imp 7100 8098
imp 1036 8099
all 8100
= 5447 372
imp 5446 8102
imp 1056 8103
all 8104
all 8105
+ 1911 113
= 8107 8
+ 3752 904
= 8109 372
imp 8108 8110
imp 1056 8111
all 8112
all 8113
all 8114
spec 1085 6181 1098
spec 8115 6288 8116
spec 8106 57 8117
spec 8101 6288 8118
spec 8097 8 8119
mp 1036 8120 1104
= 7130 6333
imp 5475 8122
imp 1109 8123
= 5478 1051
imp 7135 8125
imp 1109 8126
all 8127
= 5484 372
imp 5483 8129
imp 1122 8130
all 8131
all 8132
+ 1243 113
= 8134 8
+ 2054 1130
= 8136 372
imp 8135 8137
imp 1122 8138
all 8139
all 8140
all 8141
spec 1145 6180 1146
spec 8142 6180 8143
spec 8133 57 8144
spec 8128 6180 8145
spec 8124 20 8146
mp 1109 8147 1152
spec 5513 113 5533
mp 831 8149 939
mp 831 8150 939
mp 7124 8148 8151
mp 7089 8121 8152
mp 8063 8094 8153
= 20 8060
= 8 8059
= 20 3662
+ 3662 0
= 671 8158
imp 3408 8159
imp 8157 8160
= 2828 11
imp 720 8162
imp 280 8163
all 8164
spec 5347 20 5348
spec 8165 8059 8166
spec 8161 8060 8167
= 0 3662
= 3662 0
+ 1 6425
= 3845 5
= 3661 0
= 3852 28
refl 6429
law 8175
subst 8174 6181 1 7912 8176
= 3661 7916
refl 6425
law 8179
subst 8178 2914 8 4115 8180
subst 8173 6429 4105 8177 8181
subst 8173 4105 8 4107 8182
refl 8171
law 8184
subst 8172 6425 8 8183 8185
+ 0 3661
= 3662 8187
refl 8059
law 8189
subst 8188 54 1 1592 8190
subst 8170 8171 4099 8186 8191
subst 8170 4099 8 4100 8192
subst 8169 8059 8 8193 8190
mp 8156 8168 8194
= 0 1204
= 1204 0
+ 1 6383
= 1531 5
= 1203 0
= 1535 5
= 1202 0
= 1542 114
refl 6391
law 8204
subst 8203 6180 1 7902 8205
= 1202 7906
refl 6288
law 8208
subst 8207 2915 20 3873 8209
subst 8202 6391 3849 8206 8210
subst 8202 3849 20 3851 8211
refl 6387
law 8213
subst 8201 6288 20 8212 8214
+ 0 1202
= 1203 8216
refl 6383
law 8218
subst 8217 804 1 1581 8219
subst 8200 6387 3839 8215 8220
subst 8200 3839 20 3840 8221
refl 8198
law 8223
subst 8199 6383 20 8222 8224
+ 0 1203
= 1204 8226
refl 8060
law 8228
subst 8227 54 1 1592 8229
subst 8197 8198 3839 8225 8230
subst 8197 3839 20 3840 8231
subst 8196 8060 20 8232 8229
mp 8155 8195 8233
subst 7068 8061 7941 8154 8234
mp 8045 8058 8235
subst 7939 7942 7423 8044 8236
spec 353 5875 585
subst 7575 7937 7423 8237 8238
mp 7572 7936 8239
subst 7421 7424 7419 7571 8240
refl 7406
law 8242
subst 7420 7406 7419 8241 8243
+ 54 7418
+ 8245 7601
+ 7418 7600
= 8247 7418
+ 7429 1875
= 8249 7429
+ 54 7429
+ 8251 7606
= 8252 7434
imp 8250 8253
imp 1109 8254
+ 805 844
+ 8256 1882
= 8257 8
+ 54 8256
+ 8259 3274
= 8260 1051
imp 8258 8261
imp 1109 8262
all 8263
+ 806 1892
+ 8265 1896
= 8266 8
+ 54 8265
+ 8268 3282
= 8269 372
imp 8267 8270
imp 1122 8271
all 8272
all 8273
+ 837 1908
+ 8275 113
= 8276 8
+ 54 8275
+ 8278 1130
= 8279 372
imp 8277 8280
imp 1122 8281
all 8282
all 8283
all 8284
spec 1145 7418 1146
spec 8285 7600 8286
spec 8274 57 8287
spec 8264 7418 8288
spec 8255 0 8289
mp 1109 8290 1152
+ 7417 6181
= 8292 7417
+ 7477 6752
= 8294 7477
imp 1990 8295
imp 1036 8296
= 1991 8
+ 61 844
+ 8299 1993
= 8300 1051
imp 8298 8301
imp 1036 8302
all 8303
+ 61 1892
+ 8305 2001
= 8306 372
imp 1999 8307
imp 1056 8308
all 8309
all 8310
+ 1908 113
= 8312 8
+ 61 1908
+ 8314 904
= 8315 372
imp 8313 8316
imp 1056 8317
all 8318
all 8319
all 8320
spec 1085 7417 1098
spec 8321 6181 8322
spec 8311 57 8323
spec 8304 7417 8324
spec 8297 8 8325
mp 1036 8326 1104
+ 7416 6180
= 8328 7416
+ 7516 6230
= 8330 7516
imp 2034 8331
imp 1036 8332
= 2035 8
= 2038 1051
imp 8334 8335
imp 1036 8336
all 8337
= 2046 372
imp 2043 8339
imp 1056 8340
all 8341
all 8342
+ 1907 113
= 8344 8
+ 2053 904
= 8346 372
imp 8345 8347
imp 1056 8348
all 8349
all 8350
all 8351
spec 1085 7416 1098
spec 8352 6180 8353
spec 8343 57 8354
spec 8338 7416 8355
spec 8333 20 8356
mp 1036 8357 1104
spec 2082 113 2105
mp 1036 8359 1104
mp 2078 8360 2108
mp 8329 8358 8361
mp 8293 8327 8362
mp 8248 8291 8363
= 7407 8245
+ 804 7429
= 7355 8366
+ 8366 0
= 7414 8368
imp 105 8369
imp 8367 8370
= 7374 8
+ 7374 20
= 8373 11
imp 281 8374
imp 8372 8375
all 8376
= 7393 8
+ 7393 20
= 8379 11
imp 281 8380
imp 8378 8381
all 8382
all 8383
spec 351 7407 585
spec 8384 0 8385
spec 8377 8245 8386
spec 8371 7601 8387
= 7355 0
+ 57 7361
+ 57 7354
= 8391 0
+ 2915 6464
+ 2914 8393
+ 54 8394
+ 7713 8395
+ 6361 8394
= 8397 7418
+ 1198 4598
= 8399 7429
+ 54 4598
+ 7718 8401
= 8402 8251
imp 8400 8403
imp 831 8404
+ 1210 4604
= 8406 8
+ 54 4604
+ 1280 8408
= 8409 870
imp 8407 8410
imp 831 8411
all 8412
+ 1225 4613
= 8414 8
+ 54 4613
+ 1288 8416
= 8417 372
imp 8415 8418
imp 875 8419
all 8420
all 8421
spec 7975 8394 7976
spec 8422 1 8423
spec 8413 7418 8424
spec 8405 0 8425
mp 831 8426 939
+ 6287 8393
= 8428 7417
+ 61 2144
+ 6298 8430
= 8431 7477
imp 2221 8432
imp 1109 8433
= 2222 8
+ 1325 4699
= 8436 1051
imp 8435 8437
imp 1109 8438
all 8439
+ 1333 4706
= 8441 372
imp 2230 8442
imp 1122 8443
all 8444
all 8445
spec 8005 8393 8006
spec 8446 57 8447
spec 8440 7417 8448
spec 8434 8 8449
mp 1109 8450 1152
+ 6007 6464
= 8452 7416
+ 61 822
+ 6332 8454
= 8455 7516
imp 1034 8456
imp 1109 8457
= 1037 8
= 2252 1051
imp 8459 8460
imp 1109 8461
all 8462
= 2257 372
imp 1047 8464
imp 1122 8465
all 8466
all 8467
spec 8032 6464 8033
spec 8468 57 8469
spec 8463 7416 8470
spec 8458 20 8471
mp 1109 8472 1152
spec 1116 113 1150
mp 1109 8474 1152
mp 1107 8475 1162
mp 8453 8473 8476
mp 8429 8451 8477
mp 8398 8427 8478
= 7361 8395
= 7354 0
= 8391 8046
imp 8481 8482
imp 1466 8483
= 7373 0
+ 57 7373
= 8486 11
imp 8485 8487
imp 1450 8488
all 8489
spec 1461 7361 1462
spec 8490 7713 8491
spec 8484 8395 8492
mp 7808 8493 7884
+ 7941 7599
+ 7940 6566
= 8496 8394
+ 4977 824
= 8498 4598
+ 7947 7605
= 8500 8401
imp 8499 8501
imp 831 8502
+ 4984 840
= 8504 8
+ 5041 946
= 8506 870
imp 8505 8507
imp 831 8508
all 8509
+ 4995 863
= 8511 8
+ 5049 955
= 8513 372
imp 8512 8514
imp 875 8515
all 8516
all 8517
+ 5007 113
= 8519 8
+ 5058 904
= 8521 372
imp 8520 8522
imp 875 8523
all 8524
all 8525
all 8526
spec 920 7940 933
spec 8527 6566 8528
spec 8518 1 8529
spec 8510 8394 8530
spec 8503 0 8531
mp 831 8532 939
+ 6288 6465
= 8534 8393
+ 1202 823
= 8536 2144
+ 6986 6475
= 8538 8430
imp 8537 8539
imp 1036 8540
+ 1213 839
= 8542 8
+ 5079 992
= 8544 1051
imp 8543 8545
imp 1036 8546
all 8547
+ 1228 862
= 8549 8
+ 5084 1001
= 8551 372
imp 8550 8552
imp 1056 8553
all 8554
all 8555
+ 1244 113
= 8557 8
+ 5090 904
= 8559 372
imp 8558 8560
imp 1056 8561
all 8562
all 8563
all 8564
spec 1085 6288 1098
spec 8565 6465 8566
spec 8556 57 8567
spec 8548 8393 8568
spec 8541 8 8569
mp 1036 8570 1104
+ 6180 6464
= 8572 6464
+ 6333 6515
= 8574 8454
imp 5263 8575
imp 1036 8576
= 5264 8
+ 1371 1040
= 8579 1051
imp 8578 8580
imp 1036 8581
all 8582
+ 1379 1049
= 8584 372
imp 5271 8585
imp 1056 8586
all 8587
all 8588
+ 1388 904
= 8590 372
imp 8135 8591
imp 1056 8592
all 8593
all 8594
all 8595
spec 1085 6180 1098
spec 8596 6464 8597
spec 8589 57 8598
spec 8583 6464 8599
spec 8577 20 8600
mp 1036 8601 1104
spec 5304 113 5324
mp 1109 8603 1152
mp 1109 8604 1152
mp 8573 8602 8605
mp 8535 8571 8606
mp 8497 8533 8607
= 671 4978
+ 4978 0
= 7354 8610
imp 6574 8611
imp 8609 8612
= 2828 8
= 7373 11
imp 2508 8615
imp 8614 8616
all 8617
= 2858 8
+ 2858 20
= 8620 11
imp 281 8621
imp 8619 8622
all 8623
all 8624
spec 351 5875 585
spec 8625 5886 8626
spec 8618 7941 8627
spec 8613 7599 8628
mp 8045 8629 8235
mp 7701 8630 7886
subst 8481 8495 8395 8608 8631
mp 8480 8494 8632
subst 8392 8396 8245 8479 8633
spec 353 7361 585
subst 8389 8390 8245 8634 8635
mp 8365 8388 8636
mp 7700 8637 7933
subst 7415 8246 7419 8364 8638
subst 7415 7419 7406 8244 8639
mp 7412 7413 8640
intro 8641
mp 7372 7410 8642
+ 7253 0
= 8644 671
imp 8645 95
all 8646
imp 8647 95
+ 6580 0
= 8649 2828
imp 8650 95
all 8651
imp 8652 95
+ 2828 8
= 7381 8654
imp 8655 95
all 8656
imp 8657 95
imp 7345 8658
imp 8653 8659
+ 7586 0
= 8661 2858
imp 8662 95
all 8663
imp 8664 95
+ 7588 0
+ 2858 8
= 8666 8667
imp 8668 95
all 8669
imp 8670 95
imp 109 8671
imp 8665 8672
all 8673
+ 595 128
+ 8675 0
= 8676 113
imp 8677 95
all 8678
imp 8679 95
+ 8675 20
+ 8681 0
= 8682 136
imp 8683 95
all 8684
imp 8685 95
imp 109 8686
imp 8680 8687
all 8688
all 8689
spec 145 7324 585
spec 8690 5875 8691
spec 8674 5876 8692
spec 8660 5886 8693
= 8649 8
imp 8695 95
all 8696
imp 8697 95
imp 7598 8698
spec 111 7324 585
spec 8699 5875 8700
mp 7325 8701 585
mp 8648 8694 8702
mp 7338 8703 585
mp 7368 8643 8704
mp 7360 7362 8705
intro 8706
mp 7339 7353 8707
intro 8708
gen 8709
gen 8710
gen 8711
gen 8712
spec 7332 237 8713
spec 7323 128 8714
spec 7316 20 8715
spec 7310 0 8716
mp 549 8717 585
mp 546 585 8718
mp 564 7306 8719
intro 8720
= 620 362
imp 8722 95
all 8723
imp 8724 95
imp 7311 95
all 8726
imp 8727 95
imp 529 8728
imp 8725 8729
= 28 594
imp 8731 95
all 8732
imp 8733 95
+ 8 594
= 648 8735
imp 8736 95
all 8737
imp 8738 95
imp 5853 8739
imp 8734 8740
all 8741
+ 8 113
= 670 8743
imp 8744 95
all 8745
imp 8746 95
imp 5871 8747
imp 211 8748
all 8749
all 8750
= 692 8743
imp 8752 95
all 8753
imp 8754 95
imp 5891 8755
imp 211 8756
all 8757
all 8758
all 8759
s 8743
+ 8761 0
= 8762 691
imp 8763 95
all 8764
imp 8765 95
imp 8766 95
s 548
+ 8768 0
= 8769 8
imp 8770 95
all 8771
imp 8772 95
imp 8773 95
= 11 548
imp 8775 95
all 8776
imp 8777 95
imp 8774 8778
spec 343 45 585
spec 8779 5886 8780
+ 113 21
+ 8782 691
s 8783
+ 8784 0
= 8785 8783
imp 8786 95
all 8787
imp 8788 95
+ 23 5886
spec 173 8790 585
+ 20 691
+ 8792 8761
+ 8793 0
= 8794 8783
imp 8795 95
all 8796
imp 8797 95
= 8785 8793
imp 8799 95
all 8800
imp 8801 95
+ 128 345
+ 8803 533
s 8804
+ 8805 0
+ 113 533
+ 8807 8768
= 8806 8808
imp 8809 95
all 8810
imp 8811 95
+ 8808 0
= 8813 8
imp 8814 95
all 8815
imp 8816 95
= 8806 8
imp 8818 95
all 8819
imp 8820 95
imp 8817 8821
imp 8812 8822
+ 237 365
+ 8824 519
s 8825
+ 8826 0
= 8827 20
imp 8828 95
all 8829
imp 8830 95
= 8827 8
imp 8832 95
all 8833
imp 8834 95
imp 109 8835
imp 8831 8836
all 8837
+ 8 5886
s 45
+ 8839 8840
s 8790
spec 126 8842 585
spec 8838 8841 8843
spec 8823 8790 8844
+ 8842 1
= 8846 8841
spec 8800 1 585
+ 8784 1
= 8849 0
= 0 8793
= 8793 0
+ 2914 6465
+ 54 8853
+ 61 6255
+ 8854 8855
+ 8853 6255
= 8857 7418
+ 2915 823
+ 8859 818
= 8860 7429
+ 54 8859
+ 61 818
+ 8862 8863
= 8864 7434
imp 8861 8865
imp 1109 8866
+ 805 839
+ 8868 835
= 8869 8
+ 54 8868
+ 61 835
+ 8871 8872
= 8873 1051
imp 8870 8874
imp 1109 8875
all 8876
+ 806 862
+ 8878 858
= 8879 8
+ 54 8878
+ 61 858
+ 8881 8882
= 8883 372
imp 8880 8884
imp 1122 8885
all 8886
all 8887
+ 837 883
+ 8889 113
= 8890 8
+ 54 8889
+ 8892 1130
= 8893 372
imp 8891 8894
imp 1122 8895
all 8896
all 8897
all 8898
spec 1145 8853 1146
spec 8899 6255 8900
spec 8888 57 8901
spec 8877 7418 8902
spec 8867 0 8903
mp 1109 8904 1152
+ 61 823
+ 8906 6192
= 8907 7477
imp 7475 8908
imp 1036 8909
+ 61 839
+ 8911 991
= 8912 1051
imp 7482 8913
imp 1036 8914
all 8915
+ 61 862
+ 8917 1000
= 8918 372
imp 7489 8919
imp 1056 8920
all 8921
all 8922
+ 61 883
+ 8924 904
= 8925 372
imp 7497 8926
imp 1056 8927
all 8928
all 8929
all 8930
spec 1085 6465 1098
spec 8931 6008 8932
spec 8923 57 8933
spec 8916 7417 8934
spec 8910 8 8935
mp 1036 8936 1104
mp 7473 8937 7569
mp 8858 8905 8938
= 8840 8855
= 8839 8854
+ 804 8859
= 8792 8942
= 8761 0
+ 8942 0
= 8793 8945
imp 8944 8946
imp 8943 8947
= 8807 8
= 8768 0
= 8808 11
imp 8950 8951
imp 8949 8952
all 8953
+ 128 519
= 8955 8
+ 8955 20
= 8957 11
imp 281 8958
imp 8956 8959
all 8960
all 8961
spec 351 8839 585
spec 8962 8840 8963
spec 8954 8854 8964
spec 8948 8855 8965
= 8792 0
+ 8059 7599
+ 6425 6566
= 8969 8853
+ 3661 824
= 8971 8859
+ 8064 7605
= 8973 8862
imp 8972 8974
imp 831 8975
+ 3667 840
= 8977 8
+ 3706 946
= 8979 870
imp 8978 8980
imp 831 8981
all 8982
+ 3676 863
= 8984 8
+ 3713 955
= 8986 372
imp 8985 8987
imp 875 8988
all 8989
all 8990
spec 8088 6566 8089
spec 8991 1 8992
spec 8983 8853 8993
spec 8976 0 8994
mp 831 8995 939
+ 6181 6465
= 8997 6465
+ 6193 6475
= 8999 8906
imp 5224 9000
imp 1036 9001
= 5225 8
+ 3737 992
= 9004 1051
imp 9003 9005
imp 1036 9006
all 9007
+ 3744 1001
= 9009 372
imp 5232 9010
imp 1056 9011
all 9012
all 9013
spec 8115 6465 8116
spec 9014 57 9015
spec 9008 6465 9016
spec 9002 8 9017
mp 1036 9018 1104
+ 6230 6515
= 9020 6515
imp 5263 9021
imp 831 9022
= 5266 870
imp 8578 9024
imp 831 9025
all 9026
= 5272 372
imp 5271 9028
imp 875 9029
all 9030
all 9031
+ 2054 904
= 9033 372
imp 8135 9034
imp 875 9035
all 9036
all 9037
all 9038
spec 920 6180 933
spec 9039 6464 9040
spec 9032 1 9041
spec 9027 6464 9042
spec 9023 20 9043
mp 831 9044 939
mp 8573 9045 8605
mp 8998 9019 9046
mp 8970 8996 9047
= 8792 8158
imp 6574 9049
imp 8157 9050
= 8807 11
imp 2508 9052
imp 280 9053
all 9054
spec 5347 5886 5348
spec 9055 8059 9056
spec 9051 7599 9057
mp 8156 9058 8194
mp 7701 9059 7886
subst 8967 8968 8854 9048 9060
mp 8941 8966 9061
+ 57 45
+ 57 8743
= 9064 0
+ 61 6383
+ 7713 9066
+ 6361 6383
= 9068 6255
+ 61 1203
+ 7718 9070
= 9071 8863
imp 1277 9072
imp 1109 9073
= 1278 8
+ 61 1214
+ 1280 9076
= 9077 1051
imp 9075 9078
imp 1109 9079
all 9080
+ 61 1229
+ 1288 9082
= 9083 372
imp 1287 9084
imp 1122 9085
all 9086
all 9087
+ 1297 1130
= 9089 372
imp 7968 9090
imp 1122 9091
all 9092
all 9093
all 9094
spec 1145 6361 1146
spec 9095 6383 9096
spec 9088 57 9097
spec 9081 6255 9098
spec 9074 0 9099
mp 1109 9100 1152
= 6300 6192
imp 1322 9102
imp 831 9103
= 1327 870
imp 6305 9105
imp 831 9106
all 9107
= 1335 372
imp 1332 9109
imp 875 9110
all 9111
all 9112
+ 1342 904
= 9114 372
imp 7998 9115
imp 875 9116
all 9117
all 9118
all 9119
spec 920 6287 933
spec 9120 6288 9121
spec 9113 1 9122
spec 9108 6008 9123
spec 9104 8 9124
mp 831 9125 939
mp 6290 9126 8042
mp 9069 9101 9127
= 45 9066
= 8743 0
= 9064 8046
imp 9130 9131
imp 1466 9132
= 548 0
+ 57 548
= 9135 11
imp 9134 9136
imp 1450 9137
all 9138
spec 1461 45 1462
spec 9139 7713 9140
spec 9133 9066 9141
mp 7808 9142 7884
+ 7601 8060
+ 7600 6383
= 9145 6383
+ 1875 1203
= 9147 1203
+ 7606 8065
= 9149 9070
imp 9148 9150
imp 1036 9151
+ 1882 1214
= 9153 8
+ 3274 1281
= 9155 1051
imp 9154 9156
imp 1036 9157
all 9158
+ 1896 1229
= 9160 8
+ 3282 1289
= 9162 372
imp 9161 9163
imp 1056 9164
all 9165
all 9166
+ 1912 113
= 9168 8
+ 3291 904
= 9170 372
imp 9169 9171
imp 1056 9172
all 9173
all 9174
all 9175
spec 1085 7600 1098
spec 9176 6383 9177
spec 9167 57 9178
spec 9159 6383 9179
spec 9152 0 9180
mp 1036 9181 1104
+ 6752 6299
= 9183 6299
imp 5438 9184
imp 831 9185
+ 1993 1326
= 9187 870
imp 7100 9188
imp 831 9189
all 9190
+ 2001 1334
= 9192 372
imp 5446 9193
imp 875 9194
all 9195
all 9196
+ 2010 904
= 9198 372
imp 8108 9199
imp 875 9200
all 9201
all 9202
all 9203
spec 920 6181 933
spec 9204 6288 9205
spec 9197 1 9206
spec 9191 6288 9207
spec 9186 8 9208
mp 831 9209 939
mp 7089 9210 8152
mp 9146 9182 9211
= 8 3214
+ 3214 0
= 8743 9214
imp 3408 9215
imp 9213 9216
= 548 11
imp 720 9218
imp 40 9219
all 9220
spec 350 20 7170
spec 9221 7601 9222
spec 9217 8060 9223
mp 7700 9224 7933
mp 8155 9225 8233
subst 9130 9144 9066 9212 9226
mp 9129 9143 9227
subst 9065 9067 8855 9128 9228
spec 353 45 585
subst 8944 9063 8855 9229 9230
mp 8940 9062 9231
subst 8852 8856 7419 8939 9232
refl 8841
law 9234
subst 8851 8841 7419 9233 9235
+ 54 7600
+ 7419 9237
+ 54 1875
+ 7434 9239
= 9240 7434
imp 8250 9241
imp 1036 9242
+ 61 8256
+ 9244 1949
= 9245 1051
imp 8258 9246
imp 1036 9247
all 9248
+ 61 8265
+ 9250 1957
= 9251 372
imp 8267 9252
imp 1056 9253
all 9254
all 9255
+ 61 8275
+ 9257 904
= 9258 372
imp 8277 9259
imp 1056 9260
all 9261
all 9262
all 9263
spec 1085 7418 1098
spec 9264 7600 9265
spec 9256 57 9266
spec 9249 7418 9267
spec 9243 0 9268
mp 1036 9269 1104
mp 8248 9270 8363
= 1 9237
= 8842 7419
+ 2914 7429
= 8784 9274
+ 9274 0
= 8849 9276
imp 2118 9277
imp 9275 9278
= 8805 8
+ 8805 1
= 9281 11
imp 2118 9282
imp 9280 9283
all 9284
= 8826 8
+ 8826 20
= 9287 11
imp 281 9288
imp 9286 9289
all 9290
all 9291
spec 351 8842 585
spec 9292 1 9293
spec 9285 7419 9294
spec 9279 9237 9295
= 8784 0
+ 57 8790
+ 57 8783
= 9299 0
+ 61 8394
+ 7713 9301
+ 61 4598
+ 7718 9303
= 9304 7434
imp 8400 9305
imp 1109 9306
+ 1280 4657
= 9308 1051
imp 8407 9309
imp 1109 9310
all 9311
+ 1288 4664
= 9313 372
imp 8415 9314
imp 1122 9315
all 9316
all 9317
spec 9095 8394 9096
spec 9318 57 9319
spec 9312 7418 9320
spec 9307 0 9321
mp 1109 9322 1152
mp 8398 9323 8478
= 8790 9301
= 8783 0
= 9299 8046
imp 9326 9327
imp 1466 9328
= 8804 0
+ 57 8804
= 9331 11
imp 9330 9332
imp 1450 9333
all 9334
spec 1461 8790 1462
spec 9335 7713 9336
spec 9329 9301 9337
mp 7808 9338 7884
+ 61 7940
+ 9340 7599
+ 61 4977
+ 9342 7605
= 9343 9303
imp 8499 9344
imp 1036 9345
+ 61 4984
+ 9347 946
= 9348 1051
imp 8505 9349
imp 1036 9350
all 9351
+ 61 4995
+ 9353 955
= 9354 372
imp 8512 9355
imp 1056 9356
all 9357
all 9358
+ 61 5007
+ 9360 904
= 9361 372
imp 8520 9362
imp 1056 9363
all 9364
all 9365
all 9366
spec 1085 7940 1098
spec 9367 6566 9368
spec 9359 57 9369
spec 9352 8394 9370
spec 9346 0 9371
mp 1036 9372 1104
mp 8497 9373 8607
= 23 9340
+ 2914 4977
= 8782 9376
+ 9376 0
= 8783 9378
imp 6574 9379
imp 9377 9380
= 8803 8
= 8804 11
imp 2508 9383
imp 9382 9384
all 9385
= 8824 8
+ 8824 20
= 9388 11
imp 281 9389
imp 9387 9390
all 9391
all 9392
spec 351 23 585
spec 9393 5886 9394
spec 9386 9340 9395
spec 9381 7599 9396
= 8782 0
+ 61 6425
+ 8060 9399
+ 6383 6425
= 9401 7940
+ 1203 3661
= 9403 4977
+ 61 3661
+ 8065 9405
= 9406 9342
imp 9404 9407
imp 1109 9408
+ 1214 3667
= 9410 8
+ 61 3667
+ 1281 9412
= 9413 1051
imp 9411 9414
imp 1109 9415
all 9416
+ 1229 3676
= 9418 8
+ 61 3676
+ 1289 9420
= 9421 372
imp 9419 9422
imp 1122 9423
all 9424
all 9425
+ 1245 113
= 9427 8
+ 1298 1130
= 9429 372
imp 9428 9430
imp 1122 9431
all 9432
all 9433
all 9434
spec 1145 6383 1146
spec 9435 6425 9436
spec 9426 57 9437
spec 9417 7940 9438
spec 9409 0 9439
mp 1109 9440 1152
+ 6288 6181
= 9442 6288
+ 1202 1874
= 9444 1202
+ 6299 6193
= 9446 6986
imp 9445 9447
imp 1109 9448
+ 1213 1881
= 9450 8
+ 1326 3737
= 9452 1051
imp 9451 9453
imp 1109 9454
all 9455
+ 1228 1895
= 9457 8
+ 1334 3744
= 9459 372
imp 9458 9460
imp 1122 9461
all 9462
all 9463
+ 1343 1130
= 9465 372
imp 8558 9466
imp 1122 9467
all 9468
all 9469
all 9470
spec 1145 6288 1146
spec 9471 6181 9472
spec 9464 57 9473
spec 9456 6288 9474
spec 9449 8 9475
mp 1109 9476 1152
+ 6333 6230
= 9478 6333
imp 5475 9479
imp 1036 9480
+ 1371 2037
= 9482 1051
imp 7135 9483
imp 1036 9484
all 9485
+ 1379 2045
= 9487 372
imp 5483 9488
imp 1056 9489
all 9490
all 9491
spec 8596 6180 8597
spec 9492 57 9493
spec 9486 6180 9494
spec 9481 20 9495
mp 1036 9496 1104
mp 7124 9497 8151
mp 9443 9477 9498
mp 9402 9441 9499
= 11 9399
= 113 1204
= 21 0
+ 1204 0
= 8782 9504
imp 9503 9505
imp 9502 9506
= 345 0
= 8803 11
imp 9508 9509
imp 5342 9510
all 9511
spec 5556 11 5557
spec 9512 8060 9513
spec 9507 9399 9514
mp 8155 9515 8233
+ 8059 7601
+ 6425 7600
= 9518 6425
+ 3661 1875
= 9520 3661
+ 8064 7606
= 9522 9405
imp 9521 9523
imp 1109 9524
+ 3667 1882
= 9526 8
+ 3706 3274
= 9528 1051
imp 9527 9529
imp 1109 9530
all 9531
+ 3676 1896
= 9533 8
+ 3713 3282
= 9535 372
imp 9534 9536
imp 1122 9537
all 9538
all 9539
+ 3721 1130
= 9541 372
imp 8081 9542
imp 1122 9543
all 9544
all 9545
all 9546
spec 1145 6425 1146
spec 9547 7600 9548
spec 9540 57 9549
spec 9532 6425 9550
spec 9525 0 9551
mp 1109 9552 1152
+ 6181 6181
= 9554 6181
+ 1874 1874
= 9556 1874
+ 6193 6752
= 9558 6193
imp 9557 9559
imp 1036 9560
+ 1881 1881
= 9562 8
+ 3737 1993
= 9564 1051
imp 9563 9565
imp 1036 9566
all 9567
+ 1895 1895
= 9569 8
+ 3744 2001
= 9571 372
imp 9570 9572
imp 1056 9573
all 9574
all 9575
spec 8115 6181 8116
spec 9576 57 9577
spec 9568 6181 9578
spec 9561 8 9579
mp 1036 9580 1104
+ 6230 6230
= 9582 6230
imp 5475 9583
imp 831 9584
+ 2037 2037
= 9586 870
imp 7135 9587
imp 831 9588
all 9589
+ 2045 2045
= 9591 372
imp 5483 9592
imp 875 9593
all 9594
all 9595
spec 9039 6180 9040
spec 9596 1 9597
spec 9590 6180 9598
spec 9585 20 9599
mp 831 9600 939
mp 7124 9601 8151
mp 9555 9581 9602
mp 9519 9553 9603
= 21 8158
imp 105 9605
imp 8157 9606
spec 5347 0 5348
spec 349 8059 9608
spec 9607 7601 9609
mp 8156 9610 8194
mp 7700 9611 7933
subst 9503 9517 9399 9604 9612
mp 9501 9516 9613
subst 9398 9400 9340 9500 9614
mp 9375 9397 9615
mp 7701 9616 7886
subst 9326 9341 9301 9374 9617
mp 9325 9339 9618
subst 9300 9302 7419 9324 9619
spec 353 8790 585
subst 9297 9298 7419 9620 9621
mp 9273 9296 9622
= 1 7600
spec 2737 7600 2738
= 1 6181
spec 2742 6181 2743
= 1 6180
spec 2747 6180 2748
spec 2752 1 2753
mp 2755 9630 2761
mp 9628 9629 9631
mp 9626 9627 9632
mp 9624 9625 9633
mp 9272 9623 9634
subst 8850 9238 7419 9271 9635
subst 8850 7419 8841 9236 9636
mp 8847 8848 9637
intro 9638
mp 8802 8845 9639
+ 8792 0
= 9641 8782
imp 9642 95
all 9643
imp 9644 95
+ 8807 0
= 9646 8803
imp 9647 95
all 9648
imp 9649 95
+ 8803 8
= 8813 9651
imp 9652 95
all 9653
imp 9654 95
imp 8773 9655
imp 9650 9656
+ 8955 0
= 9658 8824
imp 9659 95
all 9660
imp 9661 95
+ 8957 0
+ 8824 8
= 9663 9664
imp 9665 95
all 9666
imp 9667 95
imp 109 9668
imp 9662 9669
all 9670
+ 237 595
+ 9672 0
= 9673 113
imp 9674 95
all 9675
imp 9676 95
+ 9672 20
+ 9678 0
= 9679 136
imp 9680 95
all 9681
imp 9682 95
imp 109 9683
imp 9677 9684
all 9685
all 9686
spec 145 8839 585
spec 9687 23 9688
spec 9671 8840 9689
spec 9657 5886 9690
= 692 21
imp 9692 95
all 9693
imp 9694 95
= 114 128
imp 9696 95
all 9697
imp 9698 95
= 547 8
imp 9700 95
all 9701
imp 9702 95
= 9646 5772
imp 9704 95
all 9705
imp 9706 95
imp 9703 9707
imp 9699 9708
+ 237 8
= 135 9710
imp 9711 95
all 9712
imp 9713 95
imp 109 9714
imp 711 9715
all 9716
= 620 113
imp 9718 95
all 9719
imp 9720 95
+ 5551 0
= 9722 136
imp 9723 95
all 9724
imp 9725 95
imp 109 9726
imp 9721 9727
all 9728
all 9729
spec 145 8 585
spec 9730 20 9731
spec 9717 5886 9732
spec 9709 11 9733
mp 211 9734 585
= 5886 11
imp 6574 9703
spec 111 5886 585
spec 9737 11 9738
= 0 21
refl 11
law 9741
subst 9740 11 5886 585 9742
mp 9736 9739 9743
mp 9695 9735 9744
mp 9645 9691 9745
mp 8766 9746 585
mp 8798 9640 9747
mp 8789 8791 9748
intro 9749
mp 8767 8781 9750
intro 9751
intro 9752
gen 9753
gen 9754
gen 9755
gen 9756
spec 8760 237 9757
spec 8751 128 9758
spec 8742 113 9759
spec 8730 20 9760
mp 711 9761 585
mp 534 9762 585
mp 546 585 9763
mp 549 8721 9764
intro 9765
= 236 519
imp 9767 95
all 9768
imp 9769 95
= 10 595
imp 9771 95
all 9772
imp 9773 95
imp 9774 5856
= 10 5922
imp 9776 95
all 9777
imp 9778 95
= 11 5922
imp 9780 95
all 9781
imp 9782 95
imp 9779 9783
all 9784
s 5922
+ 9786 0
= 9787 8
imp 9788 95
all 9789
imp 9790 95
imp 9791 95
s 5886
+ 9793 0
= 9794 8
imp 9795 95
all 9796
imp 9797 95
imp 9798 95
imp 9799 5894
+ 8 57
spec 343 9801 585
spec 9800 0 9802
+ 5922 8
s 9804
+ 9805 0
= 9806 9804
imp 9807 95
all 9808
imp 9809 95
+ 9801 0
spec 173 9811 585
+ 9 9786
+ 9813 0
= 9814 9804
imp 9815 95
all 9816
imp 9817 95
= 9806 9813
imp 9819 95
all 9820
imp 9821 95
+ 5886 20
s 9823
+ 9824 0
+ 160 9793
= 9825 9826
imp 9827 95
all 9828
imp 9829 95
+ 9826 0
= 9831 8
imp 9832 95
all 9833
imp 9834 95
= 9825 8
imp 9836 95
all 9837
imp 9838 95
imp 9835 9839
imp 9830 9840
+ 795 0
= 9842 20
imp 9843 95
all 9844
imp 9845 95
= 9842 8
imp 9847 95
all 9848
imp 9849 95
imp 109 9850
imp 9846 9851
all 9852
s 9801
+ 185 9854
s 9811
spec 126 9856 585
spec 9853 9855 9857
spec 9841 9811 9858
+ 9856 57
= 9860 9855
spec 9820 57 585
+ 9805 57
= 9863 0
+ 2914 5992
+ 61 9865
= 0 9813
= 9813 0
+ 804 57
+ 61 9869
+ 2914 807
+ 54 9871
+ 9870 9872
+ 9869 9871
= 9874 9865
+ 2915 807
+ 5998 9876
+ 2915 5992
= 9877 9878
+ 61 5998
+ 54 9876
+ 9880 9881
+ 61 9878
= 9882 9883
imp 9879 9884
imp 1036 9885
+ 6007 7416
= 9887 8
+ 54 7416
+ 6064 9889
= 9890 1051
imp 9888 9891
imp 1036 9892
all 9893
+ 816 808
= 9895 8
+ 54 808
+ 6073 9897
= 9898 372
imp 9896 9899
imp 1056 9900
all 9901
all 9902
+ 833 113
= 9904 8
+ 1039 904
= 9906 372
imp 9905 9907
imp 1056 9908
all 9909
all 9910
all 9911
spec 1085 9869 1098
spec 9912 9871 9913
spec 9903 57 9914
spec 9894 9865 9915
spec 9886 0 9916
mp 1036 9917 1104
+ 1110 1113
+ 61 5992
= 9919 9920
imp 6105 9921
imp 1109 9922
= 9919 1051
imp 6111 9924
imp 1109 9925
all 9926
= 9919 372
imp 6111 9928
imp 1122 9929
all 9930
all 9931
spec 1137 807 1147
spec 9932 57 9933
spec 9927 5992 9934
spec 9923 8 9935
mp 1109 9936 1152
mp 6105 9937 6141
mp 9875 9918 9938
= 9854 9872
= 185 9870
= 9 5999
= 9786 0
+ 5999 0
= 9813 9944
imp 9943 9945
imp 9942 9946
= 160 8
= 9793 0
= 9826 11
imp 9949 9950
imp 9948 9951
all 9952
all 6265
spec 351 185 585
spec 9954 9854 9955
spec 9953 9870 9956
spec 9947 9872 9957
= 9 0
= 6278 0
+ 54 9869
+ 804 1
+ 61 9962
+ 9961 9963
+ 9869 9962
= 9965 9869
+ 54 5998
+ 61 6174
+ 9967 9968
= 9969 9880
imp 6221 9970
imp 1109 9971
= 6222 8
= 6328 1051
imp 9973 9974
imp 1109 9975
all 9976
= 6334 372
imp 6229 9978
imp 1122 9979
all 9980
all 9981
+ 1370 1130
= 9983 372
imp 9905 9984
imp 1122 9985
all 9986
all 9987
all 9988
spec 1145 9869 1146
spec 9989 9962 9990
spec 9982 57 9991
spec 9977 9869 9992
spec 9972 0 9993
mp 1109 9994 1152
spec 1413 8 1434
mp 831 9996 939
mp 1036 9997 1104
mp 9966 9995 9998
= 0 9963
= 57 9961
+ 6280 0
= 6278 10002
imp 105 10003
imp 6374 10004
spec 1461 0 1462
spec 1460 9961 10006
spec 10005 9963 10007
= 57 9869
spec 1470 9869 1472
spec 1476 57 1482
mp 1504 10011 1515
mp 10009 10010 10012
mp 10001 10008 10013
= 0 6282
= 6282 0
+ 0 9962
= 6390 11
= 6174 0
= 6174 2
refl 9962
law 10021
subst 10020 804 1 1581 10022
subst 10019 830 1 1547 10023
refl 10017
law 10025
subst 10018 9962 1 10024 10026
+ 0 6174
= 6282 10028
refl 9963
law 10030
subst 10029 61 0 4084 10031
subst 10016 10017 2 10027 10032
subst 10016 2 0 4048 10033
subst 10015 9963 0 10034 10031
mp 10000 10014 10035
subst 9960 9964 9870 9999 10036
spec 353 0 585
subst 9959 221 9870 10037 10038
mp 9941 9958 10039
+ 57 9801
+ 57 5922
= 10042 0
+ 2914 57
+ 54 10044
+ 9961 10045
+ 9869 10044
= 10047 9871
+ 5998 6458
= 10049 9876
+ 54 6458
+ 9967 10051
= 10052 9881
imp 10050 10053
imp 831 10054
= 8452 8
+ 6326 6508
= 10057 870
imp 10056 10058
imp 831 10059
all 10060
= 1033 8
+ 6332 6515
= 10063 372
imp 10062 10064
imp 875 10065
all 10066
all 10067
+ 1370 904
= 10069 372
imp 9905 10070
imp 875 10071
all 10072
all 10073
all 10074
spec 920 9869 933
spec 10075 10044 10076
spec 10068 1 10077
spec 10061 9871 10078
spec 10055 0 10079
mp 831 10080 939
spec 1116 8 1150
mp 1109 10082 1152
mp 1107 10083 1162
mp 10048 10081 10084
= 9801 10045
= 5922 0
= 10042 10002
imp 10087 10088
imp 6374 10089
+ 57 5886
= 10091 11
imp 6568 10092
imp 1450 10093
all 10094
spec 1461 9801 1462
spec 10095 9961 10096
spec 10090 10045 10097
mp 10001 10098 10013
+ 2914 1
+ 54 10100
+ 10101 9961
+ 10100 9869
= 10103 10044
+ 54 6590
+ 10105 9967
= 10106 10051
imp 6634 10107
imp 831 10108
= 6635 8
= 6638 870
imp 10110 10111
imp 831 10112
all 10113
= 6644 372
imp 6642 10115
imp 875 10116
all 10117
all 10118
+ 1613 113
= 10120 8
+ 1720 904
= 10122 372
imp 10121 10123
imp 875 10124
all 10125
all 10126
all 10127
spec 920 10100 933
spec 10128 9869 10129
spec 10119 1 10130
spec 10114 10044 10131
spec 10109 0 10132
mp 831 10133 939
spec 2673 8 2695
mp 1036 10135 1104
mp 1109 10136 1152
mp 10104 10134 10137
= 8 10101
= 20 6591
+ 6591 0
= 5922 10141
imp 1467 10142
imp 10140 10143
imp 1467 9736
imp 280 10145
all 10146
spec 5347 57 5348
spec 10147 10101 10148
spec 10144 9961 10149
= 0 6591
= 6591 0
+ 1 10100
= 6695 5
= 6590 0
= 6590 2
refl 10100
law 10157
subst 10156 2914 8 4115 10158
subst 10155 4105 8 4107 10159
refl 10153
law 10161
subst 10154 10100 8 10160 10162
+ 0 6590
= 6591 10164
refl 10101
law 10166
subst 10165 54 1 1592 10167
subst 10152 10153 4099 10163 10168
subst 10152 4099 8 4100 10169
subst 10151 10101 8 10170 10167
mp 10139 10150 10171
mp 10001 10172 10013
subst 10087 10102 10045 10138 10173
mp 10086 10099 10174
subst 10043 10046 9872 10085 10175
spec 353 9801 585
subst 9943 10041 9872 10176 10177
mp 9940 10040 10178
subst 9868 9873 9866 9939 10179
refl 9855
law 10181
subst 9867 9855 9866 10180 10182
+ 61 9871
+ 10184 9961
+ 9871 9869
= 10186 9865
+ 9876 5998
= 10188 9878
+ 61 9876
+ 10190 9967
= 10191 9883
imp 10189 10192
imp 1036 10193
+ 7416 6007
= 10195 8
+ 61 7416
+ 10197 6326
= 10198 1051
imp 10196 10199
imp 1036 10200
all 10201
+ 808 816
= 10203 8
+ 7516 6332
= 10205 372
imp 10204 10206
imp 1056 10207
all 10208
all 10209
+ 843 113
= 10211 8
+ 1042 904
= 10213 372
imp 10212 10214
imp 1056 10215
all 10216
all 10217
all 10218
spec 1085 9871 1098
spec 10219 9869 10220
spec 10210 57 10221
spec 10202 9865 10222
spec 10194 0 10223
mp 1036 10224 1104
= 6127 5992
+ 1113 1110
= 10227 9920
imp 10226 10228
imp 1036 10229
= 6127 8
= 10227 1051
imp 10231 10232
imp 1036 10233
all 10234
= 10227 372
imp 10231 10236
imp 1056 10237
all 10238
all 10239
spec 2101 57 2102
spec 10240 57 10241
spec 10235 5992 10242
spec 10230 8 10243
mp 1036 10244 1104
mp 10226 10245 6136
mp 10187 10225 10246
= 9856 10184
+ 2914 9876
= 9805 10249
+ 10249 0
= 9863 10251
imp 1467 10252
imp 10250 10253
= 9824 8
+ 9824 57
= 10256 11
imp 1467 10257
imp 10255 10258
all 10259
= 795 8
+ 795 20
= 10262 11
imp 281 10263
imp 10261 10264
all 10265
all 10266
spec 351 9856 585
spec 10267 57 10268
spec 10260 10184 10269
spec 10254 9961 10270
= 9805 0
+ 57 9811
+ 57 9804
= 10274 0
+ 61 10044
+ 9961 10276
+ 61 6458
+ 9967 10278
= 10279 10190
imp 10050 10280
imp 1109 10281
+ 61 6464
+ 6326 10283
= 10284 1051
imp 10056 10285
imp 1109 10286
all 10287
= 8455 372
imp 10062 10289
imp 1122 10290
all 10291
all 10292
spec 9989 10044 9990
spec 10293 57 10294
spec 10288 9871 10295
spec 10282 0 10296
mp 1109 10297 1152
mp 10048 10298 10084
= 9811 10276
= 9804 0
= 10274 10002
imp 10301 10302
imp 6374 10303
= 9823 0
+ 57 9823
= 10306 11
imp 10305 10307
imp 1450 10308
all 10309
spec 1461 9811 1462
spec 10310 9961 10311
spec 10304 10276 10312
mp 10001 10313 10013
+ 10045 9963
+ 10044 9962
= 10316 10044
+ 6458 6174
= 10318 6458
+ 10051 9968
= 10320 10278
imp 10319 10321
imp 1109 10322
= 7665 8
+ 6508 6327
= 10325 1051
imp 10324 10326
imp 1109 10327
all 10328
= 2415 8
+ 6515 6333
= 10331 372
imp 10330 10332
imp 1122 10333
all 10334
all 10335
+ 838 113
= 10337 8
+ 1040 1130
= 10339 372
imp 10338 10340
imp 1122 10341
all 10342
all 10343
all 10344
spec 1145 10044 1146
spec 10345 9962 10346
spec 10336 57 10347
spec 10329 10044 10348
spec 10323 0 10349
mp 1109 10350 1152
spec 2457 8 2477
mp 1036 10352 1104
mp 1036 10353 1104
mp 10317 10351 10354
= 5922 6459
+ 6459 0
= 9804 10357
imp 105 10358
imp 10356 10359
= 5886 8
= 9823 11
imp 281 10362
imp 10361 10363
all 10364
+ 691 20
= 10366 11
imp 281 10367
imp 6573 10368
all 10369
all 10370
spec 351 9801 585
spec 10371 0 10372
spec 10365 10045 10373
spec 10360 9963 10374
mp 10086 10375 10174
mp 10000 10376 10035
subst 10301 10315 10276 10355 10377
mp 10300 10314 10378
subst 10275 10277 10184 10299 10379
spec 353 9811 585
subst 10272 10273 10184 10380 10381
mp 10248 10271 10382
mp 10001 10383 10013
subst 9864 10185 9866 10247 10384
subst 9864 9866 9855 10183 10385
mp 9861 9862 10386
intro 10387
mp 9822 9859 10388
+ 5886 8
= 9831 10390
imp 10391 95
all 10392
imp 10393 95
imp 9798 10394
imp 5890 10395
all 7259
= 236 113
imp 10398 95
all 10399
imp 10400 95
= 7260 136
imp 10402 95
all 10403
imp 10404 95
imp 109 10405
imp 10401 10406
all 10407
all 10408
spec 145 185 585
spec 10409 9801 10410
spec 10397 9854 10411
spec 10396 0 10412
mp 9779 10413 585
mp 9791 10414 585
mp 9818 10389 10415
mp 9810 9812 10416
intro 10417
mp 9792 9803 10418
intro 10419
gen 10420
gen 10421
spec 9785 237 10422
spec 9775 113 10423
mp 9770 10424 585
mp 532 585 10425
mp 534 9766 10426
intro 10427
= 221 595
imp 10429 95
all 10430
imp 10431 95
imp 9774 10432
= 221 5922
imp 10434 95
all 10435
imp 10436 95
imp 9779 10437
all 10438
+ 5922 0
= 10440 1
imp 10441 95
all 10442
imp 10443 95
imp 10444 95
= 7324 8
imp 10446 95
all 10447
imp 10448 95
imp 10449 95
= 10 5886
imp 10451 95
all 10452
imp 10453 95
imp 10450 10454
spec 233 9801 585
spec 10455 1 10456
= 221 1
imp 10458 95
all 10459
imp 10460 95
spec 173 1 585
= 221 5886
imp 10463 95
all 10464
imp 10465 95
imp 10449 225
imp 10466 10467
imp 109 225
imp 479 10469
all 10470
spec 126 57 585
spec 10471 9801 10472
spec 10468 1 10473
= 6278 9801
spec 10435 8 585
= 0 5922
refl 9801
law 10478
subst 10477 9801 10045 10174 10479
+ 9961 10101
+ 9869 10100
= 10482 10044
+ 5998 6590
= 10484 6458
+ 9967 10105
= 10486 10051
imp 10485 10487
imp 831 10488
+ 6007 6596
= 10490 8
+ 6326 6637
= 10492 870
imp 10491 10493
imp 831 10494
all 10495
= 1716 8
+ 6332 6643
= 10498 372
imp 10497 10499
imp 875 10500
all 10501
all 10502
spec 10075 10100 10076
spec 10503 1 10504
spec 10496 10044 10505
spec 10489 0 10506
mp 831 10507 939
spec 1759 8 1771
mp 1109 10509 1152
mp 1036 10510 1104
mp 10483 10508 10511
= 1456 10002
imp 281 10513
imp 6374 10514
spec 6370 9961 6371
spec 10515 10101 10516
= 1035 0
+ 54 9962
+ 9961 10519
+ 54 6174
+ 9967 10521
= 10522 9967
imp 6221 10523
imp 831 10524
+ 6326 6224
= 10526 870
imp 9973 10527
imp 831 10528
all 10529
+ 6332 6230
= 10531 372
imp 6229 10532
imp 875 10533
all 10534
all 10535
spec 10075 9962 10076
spec 10536 1 10537
spec 10530 9869 10538
spec 10525 0 10539
mp 831 10540 939
mp 9966 10541 9998
= 1 10519
= 1035 10002
imp 2118 10544
imp 6374 10545
= 1035 11
imp 2118 10547
imp 1450 10548
all 10549
spec 1461 1 1462
spec 10550 9961 10551
spec 10546 10519 10552
mp 10001 10553 10013
= 1 9962
spec 2737 9962 2738
spec 2742 1 2743
mp 2755 10557 2761
mp 10555 10556 10558
mp 10543 10554 10559
subst 10518 10520 9961 10542 10560
spec 353 1 585
subst 1467 1035 9961 10561 10562
mp 10001 10517 10563
mp 10139 10564 10171
subst 6279 10481 10045 10512 10565
subst 6279 10045 9801 10480 10566
mp 10475 10476 10567
intro 10568
mp 10437 10474 10569
mp 10444 10570 585
mp 10461 10462 10571
intro 10572
mp 10445 10457 10573
intro 10574
gen 10575
gen 10576
spec 10439 237 10577
spec 10433 128 10578
mp 591 10579 585
mp 523 585 10580
mp 527 10428 10581
intro 10582
= 533 1
= 548 548
imp 10584 10585
* 519 0
+ 10587 542
= 10588 542
imp 10589 95
all 10590
imp 10591 95
imp 10592 95
imp 581 10593
imp 10594 95
imp 523 10595
imp 10596 95
imp 10586 10597
imp 10598 95
imp 10584 582
+ 10587 20
= 10601 542
imp 10602 95
all 10603
imp 10604 95
imp 10605 95
imp 527 10606
imp 10607 95
imp 523 10608
imp 10609 95
imp 10600 10610
imp 10611 95
= 519 1
= 20 542
imp 10613 10614
= 259 595
imp 10616 95
all 10617
imp 10618 95
* 595 0
+ 10620 113
= 10621 626
imp 10622 95
all 10623
imp 10624 95
imp 10625 95
imp 10619 10626
imp 10627 95
imp 10432 10628
imp 10629 95
imp 10615 10630
imp 10631 95
= 0 542
imp 10613 10633
+ 10620 8
= 10635 626
imp 10636 95
all 10637
imp 10638 95
imp 10639 95
imp 9774 10640
imp 10641 95
imp 10432 10642
imp 10643 95
imp 10634 10644
imp 10645 95
imp 10646 281
imp 10632 10647
= 595 1
= 8 626
imp 10649 10650
= 221 614
imp 10652 95
all 10653
imp 10654 95
* 614 0
+ 10656 20
+ 237 594
= 10657 10658
imp 10659 95
all 10660
imp 10661 95
imp 10662 95
imp 5870 10663
imp 10664 95
imp 10655 10665
imp 10666 95
imp 10651 10667
imp 10668 95
= 0 626
imp 10649 10670
= 10 614
imp 10672 95
all 10673
imp 10674 95
+ 10656 8
= 10676 10658
imp 10677 95
all 10678
imp 10679 95
imp 10680 95
imp 10675 10681
imp 10682 95
imp 10655 10683
imp 10684 95
imp 10671 10685
imp 10686 95
imp 10687 105
imp 10669 10688
all 10689
= 8 10658
imp 293 10691
+ 362 613
= 305 10693
imp 10694 95
all 10695
imp 10696 95
imp 10697 95
imp 303 10698
imp 10699 95
imp 299 10700
imp 10701 95
imp 10692 10702
imp 10703 95
= 0 10658
imp 293 10705
= 323 10693
imp 10707 95
all 10708
imp 10709 95
imp 10710 95
imp 322 10711
imp 10712 95
imp 299 10713
imp 10714 95
imp 10706 10715
imp 10716 95
imp 10717 105
imp 10704 10718
all 10719
all 10720
spec 339 548 585
spec 10721 533 10722
spec 10690 8 10723
spec 10648 548 10724
mp 10612 10725 585
refl 548
law 10727
intro 10728
mp 10586 585 10729
mp 581 585 585
* 533 1
+ 10732 548
= 10733 548
spec 10590 1 585
* 519 1
+ 10736 542
= 10737 0
+ 1 548
spec 6 548 585
+ 0 542
= 10737 10741
= 10736 0
* 1086 1
mul0 1086
law 10745
= 10736 51
+ 0 362
= 5751 10748
spec 18 237 585
spec 10749 57 10750
refl 10732
law 10752
subst 10747 533 1086 10751 10753
subst 10743 10744 1 10746 10754
refl 10733
law 10756
subst 10742 10732 1 10755 10757
subst 10738 10739 548 10740 10758
mp 10734 10735 10759
intro 10760
mp 10592 10731 10761
intro 10762
intro 10763
mp 10596 10730 10764
intro 10765
mp 10599 10726 10766
intro 10767
mp 583 10583 10768
intro 10769
imp 556 95
imp 550 10771
imp 10772 95
imp 7309 543
+ 626 0
= 10775 595
imp 10776 95
all 10777
imp 10778 95
imp 10779 183
imp 10780 95
imp 10774 10781
imp 10782 95
= 11 626
imp 10784 95
all 10785
imp 10786 95
imp 10783 10787
= 28 10658
imp 10789 95
all 10790
imp 10791 95
imp 10792 10784
+ 10658 0
= 10794 20
imp 10795 95
all 10796
imp 10797 95
imp 10798 183
imp 10799 95
imp 10793 10800
imp 10801 95
= 11 10658
imp 10803 95
all 10804
imp 10805 95
imp 10802 10806
all 10807
spec 413 548 585
spec 10808 533 10809
spec 10788 0 10810
mp 10773 10811 585
mp 577 10770 10812
intro 10813
imp 10646 10787
imp 452 10670
= 372 10658
imp 10817 95
all 10818
imp 10819 95
imp 10820 95
imp 231 10821
imp 10822 95
imp 479 10823
imp 10824 95
imp 10816 10825
imp 10826 95
imp 10827 10806
all 10828
spec 517 548 585
spec 10829 533 10830
spec 10815 8 10831
mp 10612 10832 585
mp 573 10814 10833
intro 10834
imp 541 95
imp 535 10836
imp 10837 95
= 620 595
imp 10839 95
all 10840
imp 10841 95
imp 10842 529
= 625 237
imp 10844 95
all 10845
imp 10846 95
imp 10847 183
imp 10848 95
imp 10843 10849
imp 10850 95
imp 10851 5856
= 28 614
imp 10853 95
all 10854
imp 10855 95
imp 10856 5853
= 648 20
imp 10858 95
all 10859
imp 10860 95
imp 10861 183
imp 10862 95
imp 10857 10863
imp 10864 95
imp 10865 5874
all 10866
spec 413 533 585
spec 10867 113 10868
spec 10852 20 10869
mp 10838 10870 585
mp 569 10835 10871
intro 10872
= 0 548
imp 10584 10874
= 10 519
imp 10876 95
all 10877
imp 10878 95
+ 10587 8
= 10880 542
imp 10881 95
all 10882
imp 10883 95
imp 10884 95
imp 10879 10885
imp 10886 95
imp 523 10887
imp 10888 95
imp 10875 10889
imp 10890 95
spec 10648 0 10724
mp 10612 10892 585
= 0 5857
imp 10649 10894
all 10895
= 614 1
= 0 5875
imp 10897 10898
all 10899
all 10900
= 5886 1
imp 10902 10898
all 10903
all 10904
all 10905
+ 671 0
= 10907 8
imp 10908 95
all 10909
imp 10910 95
= 11 671
imp 10912 95
all 10913
imp 10914 95
spec 206 0 585
spec 205 5875 10916
= 7334 8
imp 10918 95
all 10919
imp 10920 95
imp 10921 95
spec 7351 0 7352
= 692 1
imp 10924 95
all 10925
imp 10926 95
= 221 691
imp 10928 95
all 10929
imp 10930 95
= 221 533
imp 10932 95
all 10933
imp 10934 95
imp 9703 225
imp 10935 10936
spec 10471 5886 10472
spec 10937 1 10938
= 1128 5886
spec 10929 113 585
= 0 691
refl 5886
law 10943
subst 10942 5886 7599 7886 10944
+ 7713 7712
+ 6361 6676
= 10947 6566
+ 7718 7717
= 10949 7605
imp 1655 10950
imp 831 10951
= 1656 8
= 1659 870
imp 10953 10954
imp 831 10955
all 10956
= 1666 372
imp 1664 10958
imp 875 10959
all 10960
all 10961
spec 7975 6676 7976
spec 10962 1 10963
spec 10957 6566 10964
spec 10952 0 10965
mp 831 10966 939
+ 6287 6597
= 10968 6465
+ 6298 6606
= 10970 6475
imp 1686 10971
imp 831 10972
= 1687 8
= 1690 870
imp 10974 10975
imp 831 10976
all 10977
= 1697 372
imp 1695 10979
imp 875 10980
all 10981
all 10982
spec 9120 6597 9121
spec 10983 1 10984
spec 10978 6465 10985
spec 10973 8 10986
mp 831 10987 939
= 10490 6464
= 10498 6515
imp 1717 10990
imp 831 10991
= 1718 8
= 1721 870
imp 10993 10994
imp 831 10995
all 10996
= 1728 372
imp 1726 10998
imp 875 10999
all 11000
all 11001
+ 1387 904
= 11003 372
imp 8025 11004
imp 875 11005
all 11006
all 11007
all 11008
spec 920 6007 933
spec 11009 6596 11010
spec 11002 1 11011
spec 10997 6464 11012
spec 10992 20 11013
mp 831 11014 939
spec 1759 113 1771
mp 1109 11016 1152
mp 1036 11017 1104
mp 10989 11015 11018
mp 10969 10988 11019
mp 10948 10967 11020
= 1195 8046
imp 720 11022
imp 1466 11023
spec 1455 7713 1463
spec 11024 7712 11025
+ 7713 9237
+ 6361 7600
= 11028 6361
+ 1198 1875
= 11030 1198
+ 7718 9239
= 11032 7718
imp 11031 11033
imp 831 11034
+ 1210 1882
= 11036 8
+ 1280 1949
= 11038 870
imp 11037 11039
imp 831 11040
all 11041
+ 1225 1896
= 11043 8
+ 1288 1957
= 11045 372
imp 11044 11046
imp 875 11047
all 11048
all 11049
spec 7975 7600 7976
spec 11050 1 11051
spec 11042 6361 11052
spec 11035 0 11053
mp 831 11054 939
+ 6287 6181
= 11056 6287
+ 1197 1874
= 11058 1197
+ 6298 6752
= 11060 6298
imp 11059 11061
imp 831 11062
+ 1209 1881
= 11064 8
+ 1325 1993
= 11066 870
imp 11065 11067
imp 831 11068
all 11069
+ 1224 1895
= 11071 8
+ 1333 2001
= 11073 372
imp 11072 11074
imp 875 11075
all 11076
all 11077
spec 9120 6181 9121
spec 11078 1 11079
spec 11070 6287 11080
spec 11063 8 11081
mp 831 11082 939
= 10531 6332
imp 1367 11084
imp 831 11085
+ 1370 2037
= 11087 870
imp 6236 11088
imp 831 11089
all 11090
+ 1378 2045
= 11092 372
imp 1377 11093
imp 875 11094
all 11095
all 11096
spec 11009 6180 11010
spec 11097 1 11098
spec 11091 6007 11099
spec 11086 20 11100
mp 831 11101 939
mp 6223 11102 8041
mp 11057 11083 11103
mp 11029 11055 11104
= 1035 8046
imp 2118 11106
imp 1466 11107
spec 10550 7713 10551
spec 11108 9237 11109
mp 7808 11110 7884
mp 9272 11111 9634
subst 10518 11027 7713 11105 11112
subst 1467 1035 7713 11113 10562
mp 7808 11026 11114
mp 7809 11115 7873
subst 1196 10946 7599 11021 11116
subst 1196 7599 5886 10945 11117
mp 10940 10941 11118
intro 11119
mp 10931 10939 11120
spec 9737 1 9738
mp 10902 11122 585
mp 10927 11121 11123
mp 10461 10462 11124
intro 11125
mp 10922 10923 11126
mp 10915 10917 11127
= 10 671
imp 11129 95
all 11130
imp 11131 95
imp 11132 95
spec 343 0 585
spec 342 5875 11134
mp 11133 11135 11126
mp 10911 11128 11136
intro 11137
gen 11138
gen 11139
gen 11140
gen 11141
spec 10906 237 11142
spec 10901 128 11143
spec 10896 20 11144
spec 10634 0 11145
mp 10584 11146 585
intro 11147
mp 10875 585 11148
s 626
+ 11150 0
= 11151 5860
imp 11152 95
all 11153
imp 11154 95
imp 11155 9774
imp 543 11156
s 649
+ 11158 0
= 11159 5878
imp 11160 95
all 11161
imp 11162 95
imp 11163 10675
imp 7311 11164
all 11165
+ 638 638
= 7334 11167
imp 11168 95
all 11169
imp 11170 95
= 10 638
imp 11172 95
all 11173
imp 11174 95
imp 11171 11175
imp 7317 11176
all 11177
all 11178
= 7334 5910
imp 11180 95
all 11181
imp 11182 95
= 10 691
imp 11184 95
all 11185
imp 11186 95
imp 11183 11187
imp 7325 11188
all 11189
all 11190
all 11191
= 692 8
imp 11193 95
all 11194
imp 11195 95
imp 11196 95
imp 9703 95
= 10 533
imp 11199 95
all 11200
imp 11201 95
imp 11198 11202
spec 233 5886 585
spec 11203 0 11204
+ 671 5910
+ 11206 8
s 11207
+ 11208 0
= 11209 11207
imp 11210 95
all 11211
imp 11212 95
+ 5875 5895
+ 11214 0
spec 173 11215 585
+ 7363 691
+ 11217 0
= 11218 11207
imp 11219 95
all 11220
imp 11221 95
= 11209 11217
imp 11223 95
all 11224
imp 11225 95
+ 2828 5966
+ 11227 20
s 11228
+ 11229 0
+ 7376 533
= 11230 11231
imp 11232 95
all 11233
imp 11234 95
+ 11231 0
= 11236 8
imp 11237 95
all 11238
imp 11239 95
= 11230 8
imp 11241 95
all 11242
imp 11243 95
imp 11240 11244
imp 11235 11245
+ 2858 559
+ 11247 113
s 11248
+ 11249 0
= 11250 20
imp 11251 95
all 11252
imp 11253 95
= 11250 8
imp 11255 95
all 11256
imp 11257 95
imp 109 11258
imp 11254 11259
all 11260
+ 7406 5886
s 11215
spec 126 11263 585
spec 11261 11262 11264
spec 11246 11215 11265
+ 11263 1
= 11267 11262
spec 11224 1 585
+ 11208 1
= 11270 0
+ 61 6865
= 0 11217
= 11217 0
+ 7419 7599
+ 7418 6566
= 11276 6865
+ 7429 824
+ 2915 6748
= 11278 11279
+ 7434 7605
+ 61 11279
= 11281 11282
imp 11280 11283
imp 1036 11284
+ 8256 840
= 11286 8
+ 9244 946
= 11288 1051
imp 11287 11289
imp 1036 11290
all 11291
+ 8265 863
= 11293 8
+ 9250 955
= 11295 372
imp 11294 11296
imp 1056 11297
all 11298
all 11299
spec 9264 6566 9265
spec 11300 57 11301
spec 11292 6865 11302
spec 11285 0 11303
mp 1036 11304 1104
+ 7417 6465
= 11306 6014
+ 809 823
= 11308 6748
+ 7477 6475
= 11310 6751
imp 11309 11311
imp 1036 11312
+ 844 839
= 11314 8
+ 8299 992
= 11316 1051
imp 11315 11317
imp 1036 11318
all 11319
+ 1892 862
= 11321 8
+ 8305 1001
= 11323 372
imp 11322 11324
imp 1056 11325
all 11326
all 11327
spec 8321 6465 8322
spec 11328 57 11329
spec 11320 6014 11330
spec 11313 8 11331
mp 1036 11332 1104
+ 7416 6464
= 11334 6013
+ 808 822
= 11336 6747
+ 7516 6515
= 11338 6797
imp 11337 11339
imp 1036 11340
+ 843 838
= 11342 8
+ 1042 1040
= 11344 1051
imp 11343 11345
imp 1036 11346
all 11347
+ 1891 861
= 11349 8
+ 2044 1049
= 11351 372
imp 11350 11352
imp 1056 11353
all 11354
all 11355
spec 8352 6464 8353
spec 11356 57 11357
spec 11348 6013 11358
spec 11341 20 11359
mp 1036 11360 1104
+ 1113 1111
= 11362 6107
imp 10226 11363
imp 1107 11364
= 11362 3133
imp 10231 11366
imp 1107 11367
all 11368
= 11362 372
imp 10231 11370
imp 3601 11371
all 11372
all 11373
+ 1113 1130
= 11375 372
imp 2094 11376
imp 3601 11377
all 11378
all 11379
all 11380
spec 3621 807 3622
spec 11381 57 11382
spec 11374 807 11383
spec 11369 5992 11384
spec 11365 113 11385
mp 1107 11386 1162
mp 10226 11387 6136
mp 11335 11361 11388
mp 11307 11333 11389
mp 11277 11305 11390
= 7406 7419
= 7363 9274
= 11217 9276
imp 6574 11394
imp 11393 11395
= 7376 8
= 11231 11
imp 2508 11398
imp 11397 11399
all 11400
s 2858
+ 7586 11402
= 11403 8
+ 11403 20
= 11405 11
imp 281 11406
imp 11404 11407
all 11408
all 11409
spec 351 7406 585
spec 11410 5886 11411
spec 11401 7419 11412
spec 11396 7599 11413
mp 11392 11414 8241
mp 7701 11415 7886
subst 11274 11275 11272 11391 11416
refl 11262
law 11418
subst 11273 11262 11272 11417 11419
+ 11272 9237
+ 6865 7600
= 11422 6865
+ 11279 1875
= 11424 11279
+ 11282 9239
= 11426 11282
imp 11425 11427
imp 1036 11428
+ 805 6759
+ 11430 1882
= 11431 8
+ 61 11430
+ 11433 1949
= 11434 1051
imp 11432 11435
imp 1036 11436
all 11437
+ 806 6770
+ 11439 1896
= 11440 8
+ 61 11439
+ 11442 1957
= 11443 372
imp 11441 11444
imp 1056 11445
all 11446
all 11447
+ 2962 5992
+ 860 11449
+ 837 11450
+ 11451 113
= 11452 8
+ 61 11451
+ 11454 904
= 11455 372
imp 11453 11456
imp 1056 11457
all 11458
all 11459
all 11460
spec 1085 6865 1098
spec 11461 7600 11462
spec 11448 57 11463
spec 11438 6865 11464
spec 11429 0 11465
mp 1036 11466 1104
= 6749 6748
= 6753 6751
imp 11468 11469
imp 1036 11470
= 6763 1051
imp 6761 11472
imp 1036 11473
all 11474
+ 6770 1895
= 11476 8
+ 6773 2001
= 11478 372
imp 11477 11479
imp 1056 11480
all 11481
all 11482
+ 11450 113
= 11484 8
+ 61 11450
+ 11486 904
= 11487 372
imp 11485 11488
imp 1056 11489
all 11490
all 11491
all 11492
spec 1085 6014 1098
spec 11493 6181 11494
spec 11483 57 11495
spec 11475 6014 11496
spec 11471 8 11497
mp 1036 11498 1104
= 6795 6747
= 6798 6797
imp 11500 11501
imp 1036 11502
= 6806 1051
imp 6804 11504
imp 1036 11505
all 11506
+ 6769 1227
= 11508 8
+ 6814 2045
= 11510 372
imp 11509 11511
imp 1056 11512
all 11513
all 11514
+ 11449 113
= 11516 8
+ 61 11449
+ 11518 904
= 11519 372
imp 11517 11520
imp 1056 11521
all 11522
all 11523
all 11524
spec 1085 6013 1098
spec 11525 6180 11526
spec 11515 57 11527
spec 11507 6013 11528
spec 11503 20 11529
mp 1036 11530 1104
spec 6833 113 6856
mp 2078 11532 2108
mp 6829 11533 6859
mp 6790 11531 11534
mp 6741 11499 11535
mp 11423 11467 11536
= 11263 11272
+ 2914 11279
= 11208 11539
+ 11539 0
= 11270 11541
imp 2118 11542
imp 11540 11543
= 11229 8
+ 11229 1
= 11546 11
imp 2118 11547
imp 11545 11548
all 11549
= 11249 8
+ 11249 20
= 11552 11
imp 281 11553
imp 11551 11554
all 11555
all 11556
spec 351 11263 585
spec 11557 1 11558
spec 11550 11272 11559
spec 11544 9237 11560
= 11208 0
+ 57 11215
+ 57 11207
= 11564 0
+ 2914 6897
+ 61 11566
+ 7713 11567
+ 6361 11566
= 11569 6865
+ 1198 2919
= 11571 11279
+ 61 2919
+ 7718 11573
= 11574 11282
imp 11572 11575
imp 1109 11576
+ 1210 2940
= 11578 8
+ 1280 3003
= 11580 1051
imp 11579 11581
imp 1109 11582
all 11583
+ 1225 4151
= 11585 8
+ 1288 4204
= 11587 372
imp 11586 11588
imp 1122 11589
all 11590
all 11591
spec 9095 11566 9096
spec 11592 57 11593
spec 11584 6865 11594
spec 11577 0 11595
mp 1109 11596 1152
= 6905 6748
= 6908 6751
imp 11598 11599
imp 1109 11600
= 6915 1051
imp 6914 11602
imp 1109 11603
all 11604
+ 1224 4150
= 11606 8
+ 1333 4245
= 11608 372
imp 11607 11609
imp 1122 11610
all 11611
all 11612
spec 8005 6897 8006
spec 11613 57 11614
spec 11605 6014 11615
spec 11601 8 11616
mp 1109 11617 1152
= 6071 6747
= 6940 6797
imp 11619 11620
imp 1109 11621
= 6945 1051
imp 6081 11623
imp 1109 11624
all 11625
+ 856 4149
= 11627 8
+ 1378 4286
= 11629 372
imp 11628 11630
imp 1122 11631
all 11632
all 11633
spec 8032 6010 8033
spec 11634 57 11635
spec 11626 6013 11636
spec 11622 20 11637
mp 1109 11638 1152
spec 6110 113 6123
mp 4539 11640 4576
mp 6105 11641 6141
mp 6063 11639 11642
mp 6899 11618 11643
mp 11570 11597 11644
= 11215 11567
= 11207 0
= 11564 8046
imp 11647 11648
imp 1466 11649
= 11228 0
+ 57 11228
= 11652 11
imp 11651 11653
imp 1450 11654
all 11655
spec 1461 11215 1462
spec 11656 7713 11657
spec 11650 11567 11658
mp 7808 11659 7884
+ 54 11566
+ 11661 7601
+ 11566 7600
= 11663 11566
+ 54 2919
+ 11665 7606
= 11666 11573
imp 4195 11667
imp 1109 11668
= 4196 8
+ 54 2940
+ 11671 3274
= 11672 1051
imp 11670 11673
imp 1109 11674
all 11675
+ 54 4151
+ 11677 3282
= 11678 372
imp 4203 11679
imp 1122 11680
all 11681
all 11682
+ 4163 113
= 11684 8
+ 54 4163
+ 11686 1130
= 11687 372
imp 11685 11688
imp 1122 11689
all 11690
all 11691
all 11692
spec 1145 11566 1146
spec 11693 7600 11694
spec 11683 57 11695
spec 11676 11566 11696
spec 11669 0 11697
mp 1109 11698 1152
+ 6897 6181
= 11700 6897
+ 6907 6752
= 11702 6907
imp 4236 11703
imp 1036 11704
= 4237 8
= 4239 1051
imp 11706 11707
imp 1036 11708
all 11709
= 4246 372
imp 4244 11711
imp 1056 11712
all 11713
all 11714
+ 4162 113
= 11716 8
+ 4253 904
= 11718 372
imp 11717 11719
imp 1056 11720
all 11721
all 11722
all 11723
spec 1085 6897 1098
spec 11724 6181 11725
spec 11715 57 11726
spec 11710 6897 11727
spec 11705 8 11728
mp 1036 11729 1104
+ 6939 6230
= 11731 6939
imp 4277 11732
imp 1036 11733
= 4280 1051
imp 7031 11735
imp 1036 11736
all 11737
= 4287 372
imp 4285 11739
imp 1056 11740
all 11741
all 11742
+ 4161 113
= 11744 8
+ 4294 904
= 11746 372
imp 11745 11747
imp 1056 11748
all 11749
all 11750
all 11751
spec 1085 6010 1098
spec 11752 6180 11753
spec 11743 57 11754
spec 11738 6010 11755
spec 11734 20 11756
mp 1036 11757 1104
spec 4320 113 4340
mp 2078 11759 2108
mp 2078 11760 2108
mp 7020 11758 11761
mp 11701 11730 11762
mp 11664 11699 11763
= 11214 11661
+ 804 2919
= 11206 11766
+ 11766 0
= 11207 11768
imp 105 11769
imp 11767 11770
= 11227 8
= 11228 11
imp 281 11773
imp 11772 11774
all 11775
= 11247 8
+ 11247 20
= 11778 11
imp 281 11779
imp 11777 11780
all 11781
all 11782
spec 351 11214 585
spec 11783 0 11784
spec 11776 11661 11785
spec 11771 7601 11786
= 11206 0
+ 54 7060
+ 7941 11789
+ 7940 7060
= 11791 11566
+ 355 6023
+ 4977 11793
= 11794 2919
+ 54 11793
+ 7947 11796
= 11797 11665
imp 11795 11798
imp 831 11799
+ 821 6033
+ 4984 11801
= 11802 8
+ 54 11801
+ 5041 11804
= 11805 870
imp 11803 11806
imp 831 11807
all 11808
+ 815 7000
+ 4995 11810
= 11811 8
+ 54 11810
+ 5049 11813
= 11814 372
imp 11812 11815
imp 875 11816
all 11817
all 11818
spec 8527 7060 8528
spec 11819 1 11820
spec 11809 11566 11821
spec 11800 0 11822
mp 831 11823 939
+ 6288 6011
= 11825 6897
+ 1202 6023
= 11827 2918
+ 6986 6027
= 11829 6907
imp 11828 11830
imp 1036 11831
+ 1213 6033
= 11833 8
+ 5079 6037
= 11835 1051
imp 11834 11836
imp 1036 11837
all 11838
+ 1228 7000
= 11840 8
+ 5084 7003
= 11842 372
imp 11841 11843
imp 1056 11844
all 11845
all 11846
spec 8565 6011 8566
spec 11847 57 11848
spec 11839 6897 11849
spec 11832 8 11850
mp 1036 11851 1104
+ 6180 6010
= 11853 6010
+ 1201 2917
= 11855 2917
+ 6333 6074
= 11857 6939
imp 11856 11858
imp 1036 11859
+ 1212 2938
= 11861 8
+ 1371 6082
= 11863 1051
imp 11862 11864
imp 1036 11865
all 11866
+ 1227 4149
= 11868 8
+ 1379 7040
= 11870 372
imp 11869 11871
imp 1056 11872
all 11873
all 11874
spec 8596 6010 8597
spec 11875 57 11876
spec 11867 6010 11877
spec 11860 20 11878
mp 1036 11879 1104
+ 1409 3129
= 11881 3129
imp 4539 11882
imp 4539 11883
= 4538 8
= 11881 3133
imp 11885 11886
imp 4539 11887
all 11888
= 11881 372
imp 11885 11890
imp 4548 11891
all 11892
all 11893
+ 1409 4554
= 11895 372
imp 2684 11896
imp 4548 11897
all 11898
all 11899
all 11900
spec 4569 1 4570
spec 11901 807 11902
spec 11894 807 11903
spec 11889 807 11904
spec 11884 113 11905
mp 4539 11906 4576
mp 4539 11907 4576
mp 11854 11880 11908
mp 11826 11852 11909
mp 11792 11824 11910
= 5895 11789
= 11206 8610
imp 6155 11913
imp 8609 11914
= 5966 0
= 11227 11
imp 11916 11917
imp 8614 11918
all 11919
spec 8625 5895 8626
spec 11920 7941 11921
spec 11915 11789 11922
mp 8045 11923 8235
+ 7599 7599
+ 6566 6566
= 11926 7060
+ 824 824
= 11928 11793
+ 7605 7605
= 11930 11796
imp 11929 11931
imp 831 11932
+ 840 840
= 11934 8
+ 946 946
= 11936 870
imp 11935 11937
imp 831 11938
all 11939
+ 863 863
= 11941 8
+ 955 955
= 11943 372
imp 11942 11944
imp 875 11945
all 11946
all 11947
+ 964 904
= 11949 372
imp 7458 11950
imp 875 11951
all 11952
all 11953
all 11954
spec 920 6566 933
spec 11955 6566 11956
spec 11948 1 11957
spec 11940 7060 11958
spec 11933 0 11959
mp 831 11960 939
= 6473 6023
= 6476 6027
imp 11962 11963
imp 831 11964
= 6483 870
imp 6482 11966
imp 831 11967
all 11968
+ 862 862
= 11970 8
+ 1001 1001
= 11972 372
imp 11971 11973
imp 875 11974
all 11975
all 11976
spec 7658 6465 7659
spec 11977 1 11978
spec 11969 6011 11979
spec 11965 8 11980
mp 831 11981 939
= 6513 2917
= 6516 6074
imp 11983 11984
imp 831 11985
= 6523 870
imp 6522 11987
imp 831 11988
all 11989
+ 861 861
= 11991 8
+ 1049 1049
= 11993 372
imp 11992 11994
imp 875 11995
all 11996
all 11997
spec 7687 6464 7688
spec 11998 1 11999
spec 11990 6010 12000
spec 11986 20 12001
mp 831 12002 939
spec 6547 113 6559
mp 1107 12004 1162
mp 1107 12005 1162
mp 6507 12003 12006
mp 6467 11982 12007
mp 11927 11961 12008
= 5910 7703
imp 6574 12010
imp 7702 12011
= 5966 11
imp 2508 12013
imp 6579 12014
all 12015
spec 7707 5886 7708
spec 12016 7599 12017
spec 12012 7599 12018
mp 7701 12019 7886
mp 7701 12020 7886
subst 6155 11925 11789 12009 12021
mp 11912 11924 12022
subst 11788 11790 11661 11911 12023
mp 11765 11787 12024
mp 7700 12025 7933
subst 11647 11662 11567 11764 12026
mp 11646 11660 12027
subst 11565 11568 11272 11645 12028
spec 353 11215 585
subst 11562 11563 11272 12029 12030
mp 11538 11561 12031
mp 9272 12032 9634
subst 11271 11421 11272 11537 12033
subst 11271 11272 11262 11420 12034
mp 11268 11269 12035
intro 12036
mp 11226 11266 12037
= 7364 11206
imp 12039 95
all 12040
imp 12041 95
= 7381 11227
imp 12043 95
all 12044
imp 12045 95
+ 11227 8
= 11236 12047
imp 12048 95
all 12049
imp 12050 95
imp 9703 12051
imp 12046 12052
+ 11403 0
= 12054 11247
imp 12055 95
all 12056
imp 12057 95
+ 11405 0
+ 11247 8
= 12059 12060
imp 12061 95
all 12062
imp 12063 95
imp 109 12064
imp 12058 12065
all 12066
s 2885
+ 8675 12068
+ 12069 0
= 12070 113
imp 12071 95
all 12072
imp 12073 95
+ 12069 20
+ 12075 0
= 12076 136
imp 12077 95
all 12078
imp 12079 95
imp 109 12080
imp 12074 12081
all 12082
all 12083
spec 145 7406 585
spec 12084 11214 12085
spec 12067 5886 12086
spec 12053 0 12087
spec 8660 5895 8693
mp 8648 12089 8702
mp 11183 12090 585
mp 12042 12088 12091
mp 11196 12092 585
mp 11222 12038 12093
mp 11213 11216 12094
intro 12095
mp 11197 11205 12096
intro 12097
intro 12098
gen 12099
gen 12100
gen 12101
gen 12102
spec 11192 237 12103
spec 11179 128 12104
spec 11166 20 12105
spec 11157 0 12106
mp 549 12107 585
mp 563 12108 585
mp 10879 585 12109
* 533 57
+ 12111 0
= 12112 548
spec 10882 57 585
* 519 57
+ 12115 0
= 12116 542
imp 543 12117
* 595 57
+ 12119 0
= 12120 5857
imp 7311 12121
all 12122
* 614 57
+ 12124 0
= 12125 5875
imp 7317 12126
all 12127
all 12128
* 5886 57
+ 12130 0
= 12131 5875
imp 7325 12132
all 12133
all 12134
all 12135
* 691 57
+ 12137 8
= 10907 12138
imp 12139 95
all 12140
imp 12141 95
+ 12138 0
= 12143 671
imp 12144 95
all 12145
imp 12146 95
+ 12111 20
+ 12148 0
= 12149 8
imp 12150 95
all 12151
imp 12152 95
= 11 12148
imp 12154 95
all 12155
imp 12156 95
= 12138 0
imp 12157 12158
imp 12153 12159
spec 206 12131 585
spec 12160 5875 12161
= 7334 12138
imp 12163 95
all 12164
imp 12165 95
imp 12166 95
spec 7351 12131 7352
+ 671 12138
s 12169
+ 12170 0
= 12171 12169
imp 12172 95
all 12173
imp 12174 95
+ 5875 12131
spec 173 12176 585
= 7364 12169
imp 12178 95
all 12179
imp 12180 95
= 12171 7363
imp 12182 95
all 12183
imp 12184 95
+ 2828 12148
s 12186
+ 12187 0
= 12188 7376
imp 12189 95
all 12190
imp 12191 95
= 12188 8
imp 12193 95
all 12194
imp 12195 95
imp 7385 12196
imp 12192 12197
+ 12115 113
+ 2858 12199
s 12200
+ 12201 0
= 12202 20
imp 12203 95
all 12204
imp 12205 95
= 12202 8
imp 12207 95
all 12208
imp 12209 95
imp 109 12210
imp 12206 12211
all 12212
s 12176
spec 126 12214 585
spec 12213 7406 12215
spec 12198 12176 12216
+ 12214 1
= 12218 7406
spec 12183 1 585
+ 12170 1
= 12221 0
= 12214 7419
= 12170 9274
= 12221 9276
imp 2118 12225
imp 12224 12226
= 12187 8
+ 12187 1
= 12229 11
imp 2118 12230
imp 12228 12231
all 12232
= 12201 8
+ 12201 20
= 12235 11
imp 281 12236
imp 12234 12237
all 12238
all 12239
spec 351 12214 585
spec 12240 1 12241
spec 12233 7419 12242
spec 12227 9237 12243
= 12170 0
+ 57 12176
+ 57 12169
= 12247 0
= 12176 9301
= 12169 0
= 12247 8046
imp 12250 12251
imp 1466 12252
= 12186 0
+ 57 12186
= 12255 11
imp 12254 12256
imp 1450 12257
all 12258
spec 1461 12176 1462
spec 12259 7713 12260
spec 12253 9301 12261
mp 7808 12262 7884
+ 7941 7422
+ 7947 7431
= 12265 9303
imp 8499 12266
imp 1109 12267
+ 5041 5040
= 12269 1051
imp 8505 12270
imp 1109 12271
all 12272
+ 5049 5048
= 12274 372
imp 8512 12275
imp 1122 12276
all 12277
all 12278
+ 5058 1130
= 12280 372
imp 8520 12281
imp 1122 12282
all 12283
all 12284
all 12285
spec 1145 7940 1146
spec 12286 6566 12287
spec 12279 57 12288
spec 12273 8394 12289
spec 12268 0 12290
mp 1109 12291 1152
mp 8497 12292 8607
= 12131 7422
= 12169 8610
imp 12158 12295
imp 8609 12296
= 12148 0
= 12186 11
imp 12298 12299
imp 8614 12300
all 12301
spec 8625 12131 8626
spec 12302 7941 12303
spec 12297 7422 12304
mp 8045 12305 8235
= 12130 7599
= 12137 825
= 12138 7703
imp 105 12309
imp 12308 12310
= 12111 8
= 12148 11
imp 281 12313
imp 12312 12314
all 12315
= 12115 8
+ 12115 20
= 12318 11
imp 281 12319
imp 12317 12320
all 12321
all 12322
spec 351 12130 585
spec 12323 0 12324
spec 12316 7599 12325
spec 12311 7601 12326
= 12137 0
* 57 5886
* 57 691
= 12330 0
* 57 7599
* 57 6566
= 12333 6566
* 57 1
= 12335 1
* 57 824
= 12337 824
* 57 7605
= 12339 7605
imp 12338 12340
imp 12336 12341
* 57 840
= 12343 8
* 57 946
= 12345 870
imp 12344 12346
imp 12336 12347
all 12348
= 12335 20
* 57 863
= 12351 8
* 57 955
= 12353 372
imp 12352 12354
imp 12350 12355
all 12356
all 12357
= 805 8
* 57 904
= 12360 372
imp 12359 12361
imp 12350 12362
all 12363
all 12364
all 12365
= 806 20
* 57 396
= 12368 372
imp 12359 12369
imp 12367 12370
all 12371
all 12372
all 12373
all 12374
spec 405 57 585
spec 12375 1 12376
spec 12366 6566 12377
spec 12358 1 12378
spec 12349 6566 12379
spec 12342 0 12380
spec 52 57 585
mp 12336 12381 12382
* 57 6465
= 12384 6465
* 57 823
= 12386 823
* 57 6475
= 12388 6475
imp 12387 12389
imp 12336 12390
* 57 839
= 12392 8
* 57 992
= 12394 870
imp 12393 12395
imp 12336 12396
all 12397
* 57 862
= 12399 8
* 57 1001
= 12401 372
imp 12400 12402
imp 12350 12403
all 12404
all 12405
spec 12366 6465 12377
spec 12406 1 12407
spec 12398 6465 12408
spec 12391 8 12409
mp 12336 12410 12382
* 57 6464
= 12412 6464
* 57 822
= 12414 822
* 57 6515
= 12416 6515
imp 12415 12417
imp 12336 12418
* 57 838
= 12420 8
* 57 1040
= 12422 870
imp 12421 12423
imp 12336 12424
all 12425
* 57 861
= 12427 8
* 57 1049
= 12429 372
imp 12428 12430
imp 12350 12431
all 12432
all 12433
spec 12366 6464 12377
spec 12434 1 12435
spec 12426 6464 12436
spec 12419 20 12437
mp 12336 12438 12382
* 57 57
= 12440 57
* 57 1111
= 12442 1111
imp 12441 12443
imp 12441 12444
= 12440 8
= 12442 1051
imp 12446 12447
imp 12441 12448
all 12449
= 12440 20
= 12442 372
imp 12446 12452
imp 12451 12453
all 12454
all 12455
* 57 1130
= 12457 372
imp 12359 12458
imp 12451 12459
all 12460
all 12461
all 12462
spec 12375 57 12376
spec 12463 57 12464
spec 12456 57 12465
spec 12450 57 12466
spec 12445 113 12467
spec 59 57 585
mp 12441 12468 12469
mp 12441 12470 12469
mp 12413 12439 12471
mp 12385 12411 12472
mp 12334 12383 12473
= 12330 61
imp 6574 12475
imp 1504 12476
* 57 533
= 12478 65
imp 2508 12479
imp 1450 12480
all 12481
= 2915 65
imp 281 12483
imp 1450 12484
all 12485
all 12486
spec 389 57 585
spec 12487 5886 12488
spec 12482 57 12489
spec 12477 7599 12490
mp 1504 12491 1515
mp 7701 12492 7886
subst 12331 12332 7599 12474 12493
* 691 0
* 0 691
= 12495 12496
spec 72 5886 585
spec 12497 57 12498
subst 12328 12329 7599 12494 12499
mp 12307 12327 12500
mp 7700 12501 7933
subst 12158 7602 7422 7699 12502
mp 12294 12306 12503
subst 12250 12264 9301 12293 12504
mp 12249 12263 12505
subst 12248 9302 7419 9324 12506
spec 353 12176 585
subst 12245 12246 7419 12507 12508
mp 12223 12244 12509
mp 9272 12510 9634
subst 12222 9238 7419 9271 12511
subst 12222 7419 7406 8244 12512
mp 12219 12220 12513
intro 12514
mp 12185 12217 12515
spec 8660 12131 8693
mp 8648 12517 8702
mp 12166 12518 585
mp 12181 12516 12519
mp 12175 12177 12520
intro 12521
mp 12167 12168 12522
mp 12147 12162 12523
s 12138
+ 12525 0
= 12526 671
imp 12527 95
all 12528
imp 12529 95
imp 12530 95
s 12148
+ 12532 0
= 12533 8
imp 12534 95
all 12535
imp 12536 95
imp 12537 95
imp 12538 12157
spec 343 12131 585
spec 12539 5875 12540
+ 7253 671
s 12542
+ 12543 0
= 12544 12542
imp 12545 95
all 12546
imp 12547 95
+ 7324 5875
spec 173 12549 585
+ 671 12525
+ 12551 0
= 12552 12542
imp 12553 95
all 12554
imp 12555 95
= 12544 12551
imp 12557 95
all 12558
imp 12559 95
+ 6580 2828
s 12561
+ 12562 0
+ 2828 12532
= 12563 12564
imp 12565 95
all 12566
imp 12567 95
+ 12564 0
= 12569 8
imp 12570 95
all 12571
imp 12572 95
= 12563 8
imp 12574 95
all 12575
imp 12576 95
imp 12573 12577
imp 12568 12578
+ 7586 2858
s 12580
+ 12581 0
= 12582 20
imp 12583 95
all 12584
imp 12585 95
= 12582 8
imp 12587 95
all 12588
imp 12589 95
imp 109 12590
imp 12586 12591
all 12592
s 12131
+ 5875 12594
s 12549
spec 126 12596 585
spec 12593 12595 12597
spec 12579 12549 12598
+ 12596 1
= 12600 12595
spec 12558 1 585
+ 12543 1
= 12603 0
= 0 12551
= 12551 0
+ 355 7416
+ 804 12607
+ 61 12608
+ 7941 12609
+ 7940 12608
= 12611 7418
+ 821 808
+ 355 12613
+ 4977 12614
= 12615 7429
+ 61 12614
+ 7947 12617
= 12618 7434
imp 12616 12619
imp 1109 12620
+ 815 843
+ 821 12622
+ 4984 12623
= 12624 8
+ 61 12623
+ 5041 12626
= 12627 1051
imp 12625 12628
imp 1109 12629
all 12630
+ 832 1891
+ 815 12632
+ 4995 12633
= 12634 8
+ 61 12633
+ 5049 12636
= 12637 372
imp 12635 12638
imp 1122 12639
all 12640
all 12641
spec 12286 12608 12287
spec 12642 57 12643
spec 12631 7418 12644
spec 12621 0 12645
mp 1109 12646 1152
+ 6288 12607
= 12648 7417
+ 1202 12613
= 12650 809
+ 54 12613
+ 6986 12652
= 12653 7477
imp 12651 12654
imp 1036 12655
+ 1213 12622
= 12657 8
+ 54 12622
+ 5079 12659
= 12660 1051
imp 12658 12661
imp 1036 12662
all 12663
+ 1228 12632
= 12665 8
+ 54 12632
+ 5084 12667
= 12668 372
imp 12666 12669
imp 1056 12670
all 12671
all 12672
spec 8565 12607 8566
spec 12673 57 12674
spec 12664 7417 12675
spec 12656 8 12676
mp 1036 12677 1104
+ 6180 7416
= 12679 7416
+ 1201 808
= 12681 808
+ 6333 9897
= 12683 7516
imp 12682 12684
imp 1036 12685
+ 1212 843
= 12687 8
+ 54 843
+ 1371 12689
= 12690 1051
imp 12688 12691
imp 1036 12692
all 12693
+ 1227 1891
= 12695 8
+ 54 1891
+ 1379 12697
= 12698 372
imp 12696 12699
imp 1056 12700
all 12701
all 12702
spec 8596 7416 8597
spec 12703 57 12704
spec 12694 7416 12705
spec 12686 20 12706
mp 1036 12707 1104
+ 1409 1113
= 12709 1113
imp 4539 12710
imp 1109 12711
= 12709 1051
imp 11885 12713
imp 1109 12714
all 12715
= 12709 372
imp 11885 12717
imp 1122 12718
all 12719
all 12720
spec 5320 807 5321
spec 12721 57 12722
spec 12716 807 12723
spec 12712 113 12724
mp 1109 12725 1152
mp 4539 12726 4576
mp 12680 12708 12727
mp 12649 12678 12728
mp 12612 12647 12729
= 12594 12609
= 12525 0
= 12551 8610
imp 12732 12733
imp 8609 12734
= 12532 0
= 12564 11
imp 12736 12737
imp 8614 12738
all 12739
spec 8625 12594 8626
spec 12740 7941 12741
spec 12735 12609 12742
mp 8045 12743 8235
+ 57 12131
+ 57 12138
= 12746 0
+ 7713 7422
+ 6361 6566
= 12749 12608
+ 1198 824
= 12751 12614
+ 7718 7431
= 12753 12617
imp 12752 12754
imp 1109 12755
+ 1210 840
= 12757 8
+ 1280 5040
= 12759 1051
imp 12758 12760
imp 1109 12761
all 12762
+ 1225 863
= 12764 8
+ 1288 5048
= 12766 372
imp 12765 12767
imp 1122 12768
all 12769
all 12770
spec 9095 6566 9096
spec 12771 57 12772
spec 12763 12608 12773
spec 12756 0 12774
mp 1109 12775 1152
+ 6287 6465
= 12777 12607
+ 1197 823
= 12779 12613
+ 6298 6475
= 12781 12652
imp 12780 12782
imp 831 12783
+ 1209 839
= 12785 8
+ 1325 992
= 12787 870
imp 12786 12788
imp 831 12789
all 12790
+ 1224 862
= 12792 8
+ 1333 1001
= 12794 372
imp 12793 12795
imp 875 12796
all 12797
all 12798
spec 9120 6465 9121
spec 12799 1 12800
spec 12791 12607 12801
spec 12784 8 12802
mp 831 12803 939
= 10063 9897
imp 1034 12805
imp 831 12806
+ 1370 1040
= 12808 870
imp 8459 12809
imp 831 12810
all 12811
+ 1378 1049
= 12813 372
imp 1047 12814
imp 875 12815
all 12816
all 12817
spec 11009 6464 11010
spec 12818 1 12819
spec 12812 7416 12820
spec 12807 20 12821
mp 831 12822 939
mp 8453 12823 8476
mp 12778 12804 12824
mp 12750 12776 12825
= 12746 8046
imp 12158 12827
imp 1466 12828
+ 57 12148
= 12830 11
imp 12298 12831
imp 1450 12832
all 12833
spec 1461 12131 1462
spec 12834 7713 12835
spec 12829 7422 12836
mp 7808 12837 7884
mp 12294 12838 12503
subst 12747 12748 12609 12826 12839
spec 353 12131 585
subst 12732 12745 12609 12840 12841
mp 12731 12744 12842
subst 12606 12610 7419 12730 12843
refl 12595
law 12845
subst 12605 12595 7419 12844 12846
= 12596 7419
= 12543 9274
= 12603 9276
imp 2118 12850
imp 12849 12851
= 12562 8
+ 12562 1
= 12854 11
imp 2118 12855
imp 12853 12856
all 12857
= 12581 8
+ 12581 20
= 12860 11
imp 281 12861
imp 12859 12862
all 12863
all 12864
spec 351 12596 585
spec 12865 1 12866
spec 12858 7419 12867
spec 12852 9237 12868
= 12543 0
+ 57 12549
+ 57 12542
= 12872 0
= 12549 9301
= 12542 0
= 12872 8046
imp 12875 12876
imp 1466 12877
= 12561 0
+ 57 12561
= 12880 11
imp 12879 12881
imp 1450 12882
all 12883
spec 1461 12549 1462
spec 12884 7713 12885
spec 12878 9301 12886
mp 7808 12887 7884
+ 7422 7941
+ 6566 7940
= 12890 8394
+ 7431 7947
= 12892 9303
imp 5037 12893
imp 1036 12894
= 5038 8
= 5042 1051
imp 12896 12897
imp 1036 12898
all 12899
= 5050 372
imp 5047 12901
imp 1056 12902
all 12903
all 12904
spec 7465 7940 7466
spec 12905 57 12906
spec 12900 8394 12907
spec 12895 0 12908
mp 1036 12909 1104
+ 6465 6288
= 12911 8393
+ 6475 6986
= 12913 8430
imp 2377 12914
imp 1109 12915
= 2378 8
= 5080 1051
imp 12917 12918
imp 1109 12919
all 12920
= 5085 372
imp 2385 12922
imp 1122 12923
all 12924
all 12925
spec 7504 6288 7505
spec 12926 57 12927
spec 12921 8393 12928
spec 12916 8 12929
mp 1109 12930 1152
= 10331 8454
imp 2416 12932
imp 1109 12933
= 2419 1051
imp 7671 12935
imp 1109 12936
all 12937
= 2425 372
imp 2424 12939
imp 1122 12940
all 12941
all 12942
spec 7543 6180 7544
spec 12943 57 12944
spec 12938 6464 12945
spec 12934 20 12946
mp 1109 12947 1152
mp 7666 12948 7696
mp 12912 12931 12949
mp 12891 12910 12950
= 12542 7576
imp 7068 12952
imp 7574 12953
= 12561 11
imp 5117 12955
imp 7580 12956
all 12957
spec 7593 5875 7594
spec 12958 7422 12959
spec 12954 7941 12960
mp 7573 12961 7935
mp 8045 12962 8235
subst 12875 12889 9301 12951 12963
mp 12874 12888 12964
subst 12873 9302 7419 9324 12965
spec 353 12549 585
subst 12870 12871 7419 12966 12967
mp 12848 12869 12968
mp 9272 12969 9634
subst 12604 9238 7419 9271 12970
subst 12604 7419 12595 12847 12971
mp 12601 12602 12972
intro 12973
mp 12560 12599 12974
= 10907 7253
imp 12976 95
all 12977
imp 12978 95
+ 2828 0
= 12980 6580
imp 12981 95
all 12982
imp 12983 95
+ 6580 8
= 12569 12985
imp 12986 95
all 12987
imp 12988 95
imp 12537 12989
imp 12984 12990
+ 2858 0
= 12992 7586
imp 12993 95
all 12994
imp 12995 95
+ 8620 0
+ 7586 8
= 12997 12998
imp 12999 95
all 13000
imp 13001 95
imp 109 13002
imp 12996 13003
all 13004
+ 2885 0
= 13006 113
imp 13007 95
all 13008
imp 13009 95
+ 2885 20
+ 13011 0
= 13012 136
imp 13013 95
all 13014
imp 13015 95
imp 109 13016
imp 13010 13017
all 13018
all 13019
spec 145 5875 585
spec 13020 7324 13021
spec 13005 12594 13022
spec 12991 5875 13023
= 5875 7324
= 12980 8
imp 13026 95
all 13027
imp 13028 95
imp 7068 13029
spec 111 5875 585
spec 13030 7324 13031
= 0 7253
refl 7324
law 13034
subst 13033 7324 5875 585 13035
mp 13025 13032 13036
mp 12979 13024 13037
mp 12530 13038 585
mp 12556 12975 13039
mp 12548 12550 13040
intro 13041
mp 12531 12541 13042
mp 12142 12524 13043
intro 13044
gen 13045
gen 13046
gen 13047
gen 13048
spec 12136 237 13049
spec 12129 128 13050
spec 12123 20 13051
spec 12118 0 13052
mp 549 13053 585
mp 12113 12114 13054
intro 13055
mp 10884 12110 13056
intro 13057
intro 13058
mp 10888 11149 13059
intro 13060
mp 10891 10893 13061
intro 13062
imp 10783 10774
imp 10802 10793
all 13065
spec 219 548 585
spec 13066 533 13067
spec 13064 0 13068
mp 10773 13069 585
mp 546 13070 585
mp 549 13063 13071
intro 13072
intro 13073
mp 565 10873 13074
intro 13075
mp 556 585 585
intro 13077
intro 13078
mp 10772 585 13079
intro 13080
dne 13081
mp 556 13076 13082
intro 13083
mp 550 585 585
intro 13085
intro 13086
mp 10772 585 13087
intro 13088
dne 13089
mp 550 13084 13090
intro 13091
mp 541 585 585
intro 13093
intro 13094
mp 10837 585 13095
intro 13096
dne 13097
mp 541 13092 13098
intro 13099
mp 535 585 585
intro 13101
intro 13102
mp 10837 585 13103
intro 13104
dne 13105
mp 535 13100 13106
intro 13107
mp 10609 585 585
intro 13109
intro 13110
mp 10611 585 13111
intro 13112
dne 13113
mp 523 13114 585
mp 527 585 585
intro 13116
intro 13117
mp 10607 13115 13118
intro 13119
dne 13120
intro 13121
mp 528 13108 13122
intro 13123
intro 13124
intro 13125
intro 13126
intro 13127
intro 13128
intro 13129
intro 13130
gen 13131
gen 13132
gen 13133
gen 13134
gen 13135
gen 13136
intro 13137
imp 293 183
+ 149 0
= 13140 128
imp 13141 95
imp 457 13142
imp 13143 95
imp 13144 95
all 13145
imp 13146 95
imp 299 13147
imp 13148 95
imp 13139 13149
imp 13150 95
imp 13151 95
all 13152
= 438 237
imp 13154 95
imp 322 13155
imp 13156 95
imp 13157 95
all 13158
imp 13159 95
imp 479 13160
imp 13161 95
imp 475 13162
imp 13163 95
imp 13164 95
all 13165
imp 13166 95
spec 487 20 585
spec 13167 8 13168
= 28 128
imp 13170 95
all 13171
imp 13172 95
+ 8 76
= 13174 113
spec 13171 76 585
+ 20 149
= 13177 0
= 113 1
imp 13179 452
= 221 128
imp 13181 95
all 13182
imp 13183 95
= 148 237
imp 13185 95
imp 273 13186
imp 13187 95
imp 13188 95
all 13189
imp 13190 95
imp 13184 13191
imp 13192 95
imp 13180 13193
imp 13194 95
= 0 128
imp 13179 13196
+ 395 8
= 13198 237
imp 13199 95
all 13200
imp 13201 95
imp 13202 95
imp 457 13203
imp 13204 95
imp 13184 13205
imp 13206 95
imp 13197 13207
imp 13208 95
imp 13209 13141
imp 13195 13210
= 128 1
imp 13212 452
= 221 237
imp 13214 95
all 13215
imp 13216 95
= 10 362
imp 13218 95
all 13219
imp 13220 95
* 237 20
+ 13222 0
= 13223 362
imp 13224 95
imp 13221 13225
imp 13226 95
imp 13227 95
all 13228
imp 13229 95
imp 13217 13230
imp 13231 95
imp 13213 13232
imp 13233 95
= 0 237
imp 13212 13235
+ 369 8
= 13237 362
imp 13238 95
all 13239
imp 13240 95
imp 13241 95
imp 273 13242
imp 13243 95
imp 13217 13244
imp 13245 95
imp 13236 13246
imp 13247 95
imp 13248 276
imp 13234 13249
all 13250
= 458 594
imp 13252 95
imp 457 13253
imp 13254 95
imp 13255 95
all 13256
imp 13257 95
imp 299 13258
imp 13259 95
imp 453 13260
imp 13261 95
= 0 362
imp 293 13263
= 323 594
imp 13265 95
all 13266
imp 13267 95
imp 13268 95
imp 322 13269
imp 13270 95
imp 299 13271
imp 13272 95
imp 13264 13273
imp 13274 95
= 438 362
imp 13275 13276
imp 13262 13277
all 13278
all 13279
spec 500 113 585
spec 13280 20 13281
spec 13251 0 13282
spec 13211 8 13283
mp 13151 13284 585
mp 316 13285 585
* 0 20
+ 13287 8
+ 149 20
= 0 13289
= 13289 45
* 0 113
= 304 13292
spec 72 20 585
spec 13293 0 13294
refl 372
law 13296
subst 13291 76 13287 13295 13297
subst 13290 372 13288 13298 13297
+ 8 13287
= 28 45
spec 18 8 585
spec 13301 13287 13302
= 13177 28
refl 13174
law 13305
subst 13304 76 13287 13295 13306
subst 13178 13300 13288 13303 13307
subst 13178 13288 372 13299 13308
subst 13178 372 113 13286 13309
mp 13175 13176 13310
intro 13311
mp 13173 585 13312
intro 13313
gen 13314
mp 13153 13169 13315
intro 13316
dne 13317
intro 13318
gen 13319
gen 13320
gen 13321
mp 518 13138 13322
intro 13323
imp 293 95
imp 13179 293
+ 264 0
= 13327 237
imp 13328 95
imp 273 13329
imp 13330 95
imp 13331 95
all 13332
imp 13333 95
imp 13184 13334
imp 13335 95
imp 13326 13336
imp 13337 95
imp 13209 462
imp 13338 13339
imp 13184 13340
imp 13248 279
imp 13234 13342
imp 13217 13343
all 13344
imp 13276 95
imp 322 13346
imp 13347 95
imp 13275 13348
imp 13262 13349
imp 299 13350
all 13351
all 13352
spec 494 113 585
spec 13353 20 13354
spec 13345 8 13355
spec 13341 0 13356
= 1 20
imp 13358 95
= 5 113
imp 13360 95
all 13361
imp 13362 95
imp 2118 95
imp 13364 225
imp 103 13365
spec 202 1 585
spec 13366 20 13367
spec 103 20 585
mp 13363 13368 13369
subst 183 1 20 585 2761
mp 293 585 13371
intro 13372
mp 13359 13370 13373
mp 299 13357 13374
mp 469 13375 585
mp 334 13376 585
mp 439 585 585
intro 13378
intro 13379
mp 441 13377 13380
intro 13381
dne 13382
mp 439 585 13383
intro 13384
+ 383 8
= 13386 0
mp 318 585 585
intro 13388
intro 13389
mp 333 585 13390
intro 13391
dne 13392
mp 293 13393 585
spec 6 0 585
= 13386 16
= 383 0
= 383 13287
refl 75
law 13399
subst 13398 20 1 585 13400
subst 13397 804 1 1581 13401
refl 438
law 13403
subst 13396 75 1 13402 13404
subst 13387 5 0 13395 13405
subst 13387 0 113 13394 13406
mp 439 585 13407
intro 13408
mp 13325 13385 13409
intro 13410
dne 13411
intro 13412
intro 13413
gen 13414
gen 13415
gen 13416
gen 13417
mp 501 13324 13418
intro 13419
mp 466 585 585
intro 13421
intro 13422
mp 468 585 13423
intro 13424
dne 13425
mp 299 13426 585
= 161 128
imp 13428 95
all 13429
imp 13430 95
= 13386 128
imp 13432 95
imp 13431 13433
imp 13434 95
+ 395 20
= 13436 237
imp 13437 95
all 13438
imp 13439 95
imp 13440 95
imp 13431 13441
imp 13442 95
imp 263 13438
imp 13444 95
+ 391 0
= 13446 362
imp 13447 95
imp 13221 13448
imp 13449 95
= 8 20
imp 13451 95
imp 3408 13452
= 161 237
imp 13454 95
all 13455
imp 13456 95
+ 264 8
= 13458 237
imp 13459 95
imp 13457 13460
imp 13461 95
= 259 362
imp 13463 95
all 13464
imp 13465 95
+ 391 20
= 13467 362
imp 13468 95
imp 13466 13469
imp 13470 95
* 237 8
+ 13472 0
= 13473 362
imp 13474 95
imp 13221 13475
imp 13476 95
imp 5342 282
imp 13478 95
imp 13477 13479
imp 13471 13480
= 236 594
imp 13482 95
all 13483
imp 13484 95
* 362 237
+ 13486 113
= 13487 594
imp 13488 95
imp 13485 13489
imp 13490 95
= 10 594
imp 13492 95
all 13493
imp 13494 95
* 362 8
+ 13496 0
= 13497 594
imp 13498 95
imp 13495 13499
imp 13500 95
imp 3408 95
imp 5550 13502
imp 13503 95
imp 13501 13504
imp 13491 13505
all 13506
= 259 613
imp 13508 95
all 13509
imp 13510 95
* 594 362
+ 13512 20
= 13513 613
imp 13514 95
imp 13511 13515
imp 13516 95
= 10 613
imp 13518 95
all 13519
imp 13520 95
* 594 8
+ 13522 0
= 13523 613
imp 13524 95
imp 13521 13525
imp 13526 95
imp 2708 282
imp 13528 95
imp 13527 13529
imp 13517 13530
all 13531
all 13532
= 259 637
imp 13534 95
all 13535
imp 13536 95
* 613 113
+ 13538 20
= 13539 637
imp 13540 95
imp 13537 13541
imp 13542 95
= 10 637
imp 13544 95
all 13545
imp 13546 95
* 613 8
+ 13548 0
= 13549 637
imp 13550 95
imp 13547 13551
imp 13552 95
imp 13553 284
imp 13543 13554
all 13555
all 13556
all 13557
= 265 659
imp 13559 95
imp 263 13560
imp 13561 95
= 275 659
imp 13563 95
imp 273 13564
imp 13565 95
imp 13566 284
imp 13562 13567
all 13568
all 13569
all 13570
all 13571
spec 291 237 585
spec 13572 128 13573
spec 13558 113 13574
spec 13533 8 13575
spec 13507 0 13576
spec 13481 20 13577
mp 13462 13578 585
mp 13445 13579 585
mp 13451 585 585
intro 13581
intro 13582
mp 13453 13580 13583
intro 13584
dne 13585
subst 13450 8 20 13586 585
intro 13587
mp 263 585 585
mp 13437 13589 585
intro 13590
mp 13445 13588 13591
mp 269 585 13592
intro 13593
gen 13594
mp 13439 585 13595
intro 13596
dne 13597
intro 13598
mp 13440 585 585
intro 13600
intro 13601
mp 13442 585 13602
intro 13603
dne 13604
mp 13440 13599 13605
intro 13606
mp 13431 585 585
intro 13608
intro 13609
mp 13442 585 13610
intro 13611
dne 13612
mp 13431 13607 13613
intro 13614
imp 13179 686
imp 13184 13443
imp 13617 95
imp 13616 13618
mp 13617 585 585
intro 13620
intro 13621
mp 13619 585 13622
intro 13623
dne 13624
mp 13184 13625 585
mp 13443 13615 13626
intro 13627
mp 459 585 585
intro 13629
intro 13630
mp 461 585 13631
intro 13632
dne 13633
mp 459 13628 13634
intro 13635
mp 457 585 585
intro 13637
intro 13638
mp 461 585 13639
intro 13640
dne 13641
mp 457 13636 13642
intro 13643
mp 462 13644 585
mp 13435 585 13645
intro 13646
gen 13647
mp 464 13427 13648
intro 13649
dne 13650
intro 13651
intro 13652
intro 13653
gen 13654
gen 13655
gen 13656
gen 13657
mp 495 13420 13658
intro 13659
= 438 128
imp 13661 95
imp 322 13662
imp 13663 95
imp 13664 95
all 13665
imp 13666 95
imp 13667 95
all 13668
imp 13669 95
imp 225 13670
spec 450 8 585
spec 13671 0 13672
spec 13366 0 13367
spec 103 0 585
mp 103 13674 13675
subst 183 1 0 585 2761
mp 183 585 13677
intro 13678
mp 13364 13676 13679
mp 225 13673 13680
imp 13153 95
imp 13179 183
imp 279 95
all 13684
imp 13685 95
imp 13184 13686
imp 13687 95
imp 13683 13688
imp 13689 95
imp 13690 95
all 13691
imp 13692 95
spec 13691 8 585
imp 462 13338
imp 279 13234
all 13696
imp 13348 13262
all 13698
all 13699
spec 473 113 585
spec 13700 20 13701
spec 13697 8 13702
spec 13695 0 13703
mp 442 13704 585
mp 469 13694 13705
intro 13706
mp 13693 585 13707
intro 13708
gen 13709
mp 444 585 13710
intro 13711
dne 13712
mp 13682 585 13713
intro 13714
gen 13715
mp 447 13681 13716
intro 13717
dne 13718
mp 486 585 13719
intro 13720
imp 183 2755
* 8 1
+ 13723 0
= 13724 20
imp 13725 95
imp 231 13726
imp 13727 95
imp 13728 95
all 13729
imp 13730 95
imp 225 13731
imp 13732 95
imp 13722 13733
imp 13734 95
spec 484 1 585
intro 2761
mp 13722 585 13737
imp 225 13364
spec 181 1 585
spec 13739 0 13740
mp 225 13741 585
= 0 8
refl 0
law 13744
subst 13743 0 1 585 13745
mp 2118 13742 13746
intro 13747
dne 13748
intro 13749
mp 13732 13738 13750
intro 13751
mp 13735 13736 13752
intro 13753
mp 486 585 13754
intro 13755
mp 184 13721 13756
intro 13757
dne 13758
gen 13759
gen 13760
mp 488 13660 13761
intro 13762
spec 13739 20 13740
= 221 160
imp 13765 95
all 13766
imp 13767 95
imp 178 225
imp 13768 13769
spec 10471 185 10472
spec 13770 20 13771
imp 103 418
spec 167 1 585
spec 13773 0 13774
mp 103 13775 13675
mp 418 13772 13776
mp 322 585 585
intro 13778
intro 13779
mp 441 585 13780
intro 13781
dne 13782
mp 322 13777 13783
mp 299 13764 13784
refl 20
law 13786
subst 317 20 1 585 13787
mp 13358 13785 13788
intro 13789
dne 13790
intro 13791
mp 453 585 13792
spec 463 0 585
mp 442 13794 585
intro 13795
intro 13796
mp 466 13793 13797
intro 13798
intro 13799
gen 13800
gen 13801
gen 13802
gen 13803
mp 474 13763 13804
intro 13805
spec 226 0 585
mp 225 13807 585
imp 13147 95
all 13809
imp 13810 95
imp 13160 95
all 13812
imp 13813 95
subst 502 8 185 585 5807
= 10 160
imp 13816 95
all 13817
imp 13818 95
* 160 0
+ 13820 8
= 13821 128
imp 13822 95
all 13823
imp 13824 95
imp 13825 95
imp 13819 13826
imp 13827 95
imp 13828 95
all 13829
spec 436 0 585
spec 435 20 13831
= 10 235
imp 13833 95
all 13834
imp 13835 95
* 258 8
+ 13837 0
= 13838 237
imp 13839 95
imp 13836 13840
imp 13841 95
imp 13842 95
all 13843
imp 13844 95
imp 13845 95
all 13846
imp 13847 95
= 10 238
imp 13849 95
all 13850
imp 13851 95
+ 243 0
= 13853 362
imp 13854 95
imp 13852 13855
imp 13856 95
imp 13857 95
all 13858
imp 13859 95
imp 13860 95
all 13861
imp 13862 95
spec 13861 0 585
= 161 258
imp 13865 95
all 13866
imp 13867 95
imp 13868 13823
imp 13869 95
spec 13843 8 585
mp 13868 585 585
mp 13822 13872 585
intro 13873
mp 13870 13871 13874
intro 13875
mp 13845 13864 13876
intro 13877
mp 13863 585 13878
intro 13879
gen 13880
mp 13824 585 13881
intro 13882
dne 13883
intro 13884
mp 13825 585 585
intro 13886
intro 13887
mp 13827 585 13888
intro 13889
dne 13890
mp 13825 13885 13891
intro 13892
mp 13819 585 585
intro 13894
intro 13895
mp 13827 585 13896
intro 13897
dne 13898
mp 13819 13893 13899
intro 13900
mp 13828 13901 585
mp 13848 585 13902
intro 13903
gen 13904
mp 13830 13832 13905
intro 13906
dne 13907
subst 13814 185 8 13815 13908
mp 13811 585 13909
intro 13910
gen 13911
mp 188 13808 13912
intro 13913
dne 13914
intro 13915
gen 13916
gen 13917
mp 451 13806 13918
intro 13919
= 425 160
imp 13921 95
all 13922
imp 13923 95
imp 13924 95
imp 423 13925
imp 13926 95
imp 13927 95
all 13928
imp 13929 95
imp 435 13930
all 13931
= 13821 1
imp 13933 95
all 13934
imp 13935 95
imp 13936 95
imp 13819 13937
imp 13938 95
imp 13939 95
all 13940
imp 13941 95
ind 435
+ 64 1
= 13944 1
imp 13945 95
all 13946
imp 13947 95
imp 13948 95
imp 418 13949
imp 13950 95
spec 13940 1 585
spec 418 0 585
mp 418 585 13953
* 185 1
+ 13955 1
= 13956 1
spec 13946 1 585
* 9 1
+ 13959 1
= 13960 0
mul0 185
law 13962
add0 13955
law 13964
subst 13961 13955 1 13963 13965
mp 13957 13958 13966
intro 13967
mp 13948 13954 13968
intro 13969
mp 13951 13952 13970
intro 13971
mp 13942 13943 13972
+ 246 8
= 13974 258
imp 13975 95
all 13976
imp 13977 95
imp 13978 95
imp 13836 13979
imp 13980 95
imp 13981 95
all 13982
imp 13983 95
mp 429 585 585
intro 13985
intro 13986
mp 431 585 13987
intro 13988
dne 13989
* 238 0
+ 13991 8
= 13992 235
imp 13993 95
all 13994
imp 13995 95
imp 13996 95
imp 13852 13997
imp 13998 95
imp 13999 95
all 14000
imp 14001 95
= 9 258
imp 14003 95
s 160
+ 14005 0
= 14006 235
imp 14007 95
all 14008
imp 14009 95
+ 246 160
= 14011 258
imp 14012 95
all 14013
imp 14014 95
imp 14015 95
imp 14010 14016
imp 14017 95
spec 14000 9 585
= 161 235
imp 14020 95
all 14021
imp 14022 95
= 259 8
imp 14024 95
all 14025
imp 14026 95
imp 6277 95
s 258
+ 14029 0
= 14030 8
imp 14031 95
all 14032
imp 14033 95
imp 14028 14034
imp 14027 14035
spec 202 9 585
spec 14036 258 14037
mp 14023 14038 585
mp 14004 14039 585
mp 14010 585 14040
+ 424 9
= 14042 160
spec 14013 0 585
+ 243 160
= 14045 0
s 425
+ 243 20
s 14048
= 14049 185
refl 14047
law 14051
subst 14050 425 20 585 14052
addS 424 8
law 14054
subst 14046 14047 160 14053 14055
mp 14043 14044 14056
intro 14057
mp 14015 14041 14058
intro 14059
mp 14018 14019 14060
intro 14061
mp 14002 585 14062
intro 14063
= 221 235
imp 14065 95
all 14066
imp 14067 95
+ 246 1
= 14069 258
imp 14070 95
all 14071
imp 14072 95
imp 14073 95
imp 14068 14074
imp 14075 95
spec 14000 1 585
spec 418 113 585
mp 14068 585 14078
* 258 185
+ 14080 1
= 14081 160
spec 14071 185 585
* 235 9
+ 14084 1
= 14085 0
+ 424 258
+ 243 235
= 14088 0
+ 70 0
+ 70 160
= 14090 14091
= 0 235
= 0 160
refl 9
law 14095
subst 14094 9 258 585 14096
refl 258
law 14098
subst 14093 258 9 14097 14099
+ 64 9
refl 14101
law 14102
subst 14092 9 258 14100 14103
subst 14089 14042 160 14056 14104
mulS 258 0
law 14106
add0 14080
law 14108
subst 14086 14080 14087 14107 14109
subst 14086 14087 160 14105 14110
mp 14082 14083 14111
intro 14112
mp 14073 14079 14113
intro 14114
mp 14076 14077 14115
intro 14116
mp 14002 585 14117
intro 14118
mp 14004 14064 14119
intro 14120
dne 14121
mp 14002 585 14122
intro 14123
gen 14124
mp 428 13990 14125
intro 14126
dne 14127
intro 14128
mp 423 585 585
intro 14130
intro 14131
mp 431 585 14132
intro 14133
dne 14134
mp 423 14129 14135
mp 13984 585 14136
intro 14137
gen 14138
mp 434 585 14139
intro 14140
dne 14141
intro 14142
gen 14143
mp 13932 13973 14144
gen 14145
mp 437 13920 14146
intro 14147
gen 13776
mp 419 14148 14149
intro 14150
imp 118 95
= 16 20
spec 408 8 585
mp 212 585 585
intro 14155
intro 14156
mp 215 585 14157
intro 14158
dne 14159
imp 5759 95
= 11 128
imp 14162 95
all 14163
imp 14164 95
imp 14161 14165
spec 198 20 585
spec 14166 8 14167
mp 14152 14168 585
mp 211 14160 14169
spec 18 0 585
spec 17 8 14171
subst 7062 11 20 14170 14172
mp 14153 14154 14173
intro 14174
mp 410 585 14175
intro 14176
mp 213 585 585
intro 14178
intro 14179
mp 215 585 14180
intro 14181
dne 14182
mp 118 14183 585
subst 13743 0 1 14184 13745
subst 14165 1 0 14185 13369
mp 410 585 14186
intro 14187
mp 14152 14177 14188
intro 14189
dne 14190
intro 14191
gen 14192
gen 14193
gen 14194
mp 414 14151 14195
intro 14196
+ 13472 128
* 362 14198
= 14199 0
* 391 0
+ 14201 393
* 13486 8
* 362 128
+ 14203 14204
= 14205 0
+ 76 393
+ 149 14204
= 14208 13140
refl 14207
law 14210
subst 14209 393 8 585 14211
+ 70 14204
= 14205 14213
refl 14202
law 14215
subst 14214 391 20 585 14216
subst 14206 14207 372 14212 14217
* 128 237
* 0 14219
* 113 237
+ 14220 14221
= 0 14205
+ 14220 393
* 237 362
* 8 14225
+ 14226 14204
+ 14226 0
= 14227 14228
* 0 362
= 367 14230
spec 72 237 585
spec 14231 113 14232
refl 14224
law 14234
subst 14229 393 14221 14233 14235
+ 0 14204
= 14205 14237
= 14203 0
* 14219 0
* 14225 8
= 14241 0
* 0 237
* 128 14243
* 8 362
* 237 14245
= 14246 0
* 0 128
* 14248 237
* 8 237
* 14250 0
* 8 369
= 14251 14252
spec 92 0 585
spec 91 128 14254
spec 14253 237 14255
* 395 237
* 13472 362
= 14258 14230
= 369 14243
spec 72 128 585
spec 14260 0 14261
refl 14257
law 14263
subst 14259 395 14248 14262 14264
= 0 14258
* 13472 0
* 237 65
= 14267 14268
* 13496 0
* 362 65
= 14270 14271
all 14272
spec 92 128 585
spec 14273 0 14274
spec 14269 237 14275
subst 14266 14257 14244 14276 14264
subst 14247 14257 14249 14265 14277
subst 14247 14249 14220 14256 14278
* 128 369
* 237 13496
= 14281 369
spec 14231 0 14232
refl 14280
law 14284
subst 14282 369 14243 14283 14285
* 14225 0
* 237 367
= 14287 14288
spec 14273 237 14274
spec 14289 0 14290
subst 14242 14280 14244 14286 14291
subst 14242 14244 14220 14279 14292
= 14203 70
spec 14231 128 14232
refl 14201
law 14296
subst 14294 391 14219 14295 14297
subst 14239 14240 14220 14293 14298
subst 14238 14201 14220 14299 14216
subst 14206 14224 14222 14236 14300
subst 14223 14202 14222 14301 14216
+ 14248 113
* 237 14303
+ 14250 128
* 362 14305
= 14306 0
* 237 14248
+ 14308 393
* 362 14250
+ 14310 14204
= 14311 0
= 14311 14237
= 14310 0
* 0 391
* 8 13486
= 14316 65
refl 14315
law 14318
subst 14317 391 14219 14295 14319
* 14243 128
* 14245 0
* 8 367
= 14322 14323
spec 91 237 14254
spec 14324 128 14325
* 369 128
* 13496 237
= 14328 14243
refl 14327
law 14330
subst 14329 369 14243 14283 14331
= 0 14328
* 13522 0
* 594 65
= 14334 14335
all 14336
spec 92 237 585
spec 14337 0 14338
spec 14272 128 14339
subst 14333 14327 14308 14340 14331
subst 14314 14327 14321 14332 14341
subst 14314 14321 14315 14326 14342
subst 14314 14315 14220 14320 14343
refl 14309
law 14345
subst 14313 14308 14220 14344 14346
subst 14312 14224 14222 14236 14347
+ 14250 0
* 362 14349
+ 14310 367
= 14350 14351
* 594 11
* 594 0
+ 13522 14354
= 14353 14355
all 14356
spec 80 237 585
spec 14357 14248 14358
spec 14352 113 14359
subst 14307 14309 14222 14348 14360
= 14199 367
+ 0 128
= 14198 14363
refl 396
law 14365
subst 14364 395 14248 14262 14366
refl 397
law 14368
subst 14362 396 14303 14367 14369
subst 14200 14304 14222 14361 14370
subst 14200 14222 14202 14302 14371
subst 14200 14202 372 14218 14372
intro 14373
intro 14374
gen 14375
gen 14376
gen 14377
gen 14378
gen 14379
gen 14380
mp 406 14197 14381
intro 14382
= 264 0
* 8 20
* 20 113
= 14386 76
refl 14385
law 14388
subst 14387 20 0 585 14389
= 264 13292
refl 383
law 14392
subst 14391 113 8 585 14393
subst 14384 14385 65 14390 14394
intro 14395
intro 14396
gen 14397
gen 14398
gen 14399
gen 14400
mp 390 14383 14401
intro 14402
+ 13522 237
+ 13496 128
+ 14404 14405
= 14406 0
* 363 0
+ 14408 365
+ 594 362
* 14410 8
+ 237 128
+ 14411 14412
= 14413 0
+ 76 365
+ 149 14412
= 14416 13140
refl 14415
law 14418
subst 14417 365 8 585 14419
+ 70 14412
= 14413 14421
refl 14409
law 14423
subst 14422 363 20 585 14424
subst 14414 14415 372 14420 14425
+ 14230 2828
+ 14243 14427
= 0 14413
+ 14243 14230
+ 14430 2828
* 8 594
+ 14245 14432
+ 14433 0
+ 14432 0
+ 14245 14435
= 14434 14436
* 20 594
+ 14438 8
+ 14439 0
+ 14438 11
= 14440 14441
all 14442
spec 26 14243 585
spec 14443 14230 14444
spec 14437 2828 14445
+ 14430 365
+ 14433 14412
= 14448 14434
+ 0 237
= 620 14450
spec 18 128 585
spec 14451 113 14452
refl 14447
law 14454
subst 14449 365 2828 14453 14455
+ 0 14412
= 14413 14457
= 14411 0
* 2885 0
+ 362 594
* 14461 8
= 14462 0
+ 369 367
+ 13496 13522
= 14465 0
+ 14243 367
+ 14245 13522
+ 14245 0
= 14468 14469
* 0 594
= 14354 14471
spec 72 362 585
spec 14472 0 14473
refl 14467
law 14475
subst 14470 367 14230 14474 14476
+ 0 13522
= 14465 14478
refl 14464
law 14480
subst 14479 369 14243 14283 14481
subst 14466 14467 14430 14477 14482
* 14461 0
+ 367 14354
= 14484 14485
+ 594 8
* 14487 0
+ 14354 65
= 14488 14489
all 14490
spec 86 237 585
spec 14491 362 14492
spec 14486 0 14493
subst 14463 14464 14430 14483 14494
= 14411 70
+ 0 594
= 5766 14497
spec 18 362 585
spec 14498 237 14499
refl 14408
law 14501
subst 14496 363 2885 14500 14502
subst 14459 14460 14430 14495 14503
subst 14458 14408 14430 14504 14424
subst 14414 14447 14431 14456 14505
subst 14414 14431 14428 14446 14506
subst 14429 14409 14428 14507 14424
+ 14230 128
+ 14243 113
+ 14509 14510
+ 14432 237
+ 14245 128
+ 14512 14513
= 14514 0
+ 14243 2828
+ 14230 14516
+ 14432 14469
= 14518 14436
* 20 613
+ 14520 11
+ 14520 0
+ 8 14522
= 14521 14523
all 14524
spec 37 14230 585
spec 14525 14243 14526
spec 14519 2828 14527
+ 128 14510
+ 14230 14529
+ 237 14513
+ 14432 14531
= 14532 14435
= 14531 0
+ 14243 365
+ 14245 14412
= 14536 14469
refl 14535
law 14538
subst 14537 365 2828 14453 14539
+ 237 14469
+ 14245 620
= 14541 14542
+ 362 11
+ 8 5751
= 14544 14545
all 14546
spec 37 128 585
spec 14547 14243 14548
spec 14543 113 14549
subst 14534 14535 14516 14540 14550
refl 14530
law 14552
subst 14533 14529 14516 14551 14553
+ 14512 0
+ 14432 620
= 14555 14556
+ 14520 8
+ 14558 0
= 14559 14521
all 14560
spec 26 14230 585
spec 14561 128 14562
spec 14557 14510 14563
subst 14515 14530 14517 14554 14564
subst 14515 14517 14428 14528 14565
+ 14509 370
+ 14512 14405
= 14568 14555
= 14405 14363
refl 370
law 14571
subst 14570 369 14243 14283 14572
refl 14567
law 14574
subst 14569 370 14510 14573 14575
+ 0 14405
= 14406 14577
= 14404 14450
refl 368
law 14580
subst 14579 367 14230 14474 14581
refl 371
law 14583
subst 14578 368 14509 14582 14584
subst 14407 14567 14511 14576 14585
subst 14407 14511 14428 14566 14586
subst 14407 14428 14409 14508 14587
subst 14407 14409 372 14426 14588
intro 14589
intro 14590
gen 14591
gen 14592
gen 14593
gen 14594
gen 14595
gen 14596
gen 14597
mp 382 14403 14598
intro 14599
+ 821 8
= 0 14601
= 14601 0
= 14601 16
refl 356
law 14605
subst 14604 355 1 1570 14606
subst 14603 5 0 13395 14607
subst 14602 356 0 14608 14606
subst 281 0 356 14609 585
intro 14610
gen 14611
gen 14612
gen 14613
mp 361 14600 14614
intro 14615
spec 17 57 14171
= 0 9801
= 9801 0
s 2
s 4105
= 14621 185
refl 14620
law 14623
subst 14622 2 0 4048 14624
addS 0 1
law 14626
subst 14619 14620 185 14625 14627
refl 6137
law 14629
subst 14618 6137 185 14628 14630
subst 9959 6137 221 14617 14631
gen 14632
mp 354 14616 14633
intro 14634
= 365 0
= 671 28
refl 5875
law 14638
subst 14637 20 0 585 14639
+ 0 113
= 365 14641
refl 345
law 14643
subst 14642 113 8 585 14644
subst 14636 5875 11 14640 14645
intro 14646
intro 14647
gen 14648
gen 14649
gen 14650
gen 14651
mp 352 14635 14652
intro 14653
imp 196 95
spec 233 0 585
spec 232 8 14656
mp 14655 14657 585
mp 178 585 14658
intro 14659
dne 14660
intro 14661
gen 14662
gen 14663
mp 344 14654 14664
intro 14665
= 259 128
imp 14667 95
all 14668
imp 14669 95
imp 14670 307
imp 14671 95
= 113 20
imp 14673 95
imp 105 14674
+ 274 113
= 14676 237
imp 14677 95
imp 2817 14678
imp 14679 95
= 587 362
imp 14681 95
all 14682
imp 14683 95
+ 13222 128
= 14685 362
imp 14686 95
imp 14684 14687
imp 14688 95
imp 720 95
imp 40 14690
imp 14691 95
imp 13477 14692
imp 14689 14693
= 593 594
imp 14695 95
all 14696
imp 14697 95
* 362 113
+ 14699 237
= 14700 594
imp 14701 95
imp 14698 14702
imp 14703 95
imp 1451 95
imp 280 14705
imp 14706 95
imp 13501 14707
imp 14704 14708
all 14709
* 594 128
+ 14711 20
= 14712 613
imp 14713 95
imp 13511 14714
imp 14715 95
imp 13527 13479
imp 14716 14717
all 14718
all 14719
spec 13558 8 13574
spec 14720 113 14721
spec 14710 0 14722
spec 14694 20 14723
mp 14680 14724 585
mp 13445 14725 585
mp 14673 585 585
intro 14727
intro 14728
mp 14675 14726 14729
intro 14730
dne 14731
intro 14732
mp 13445 14733 13591
mp 14673 585 14734
intro 14735
gen 14736
mp 13439 585 14737
intro 14738
dne 14739
intro 14740
mp 13440 14741 13605
intro 14742
mp 13431 14743 13613
intro 14744
= 1 113
imp 14746 95
= 5 128
imp 14748 95
all 14749
imp 14750 95
spec 13366 113 13367
spec 103 113 585
mp 14751 14752 14753
subst 183 1 113 585 2761
mp 13179 585 14755
intro 14756
mp 14747 14754 14757
mp 13184 13625 14758
mp 13443 14745 14759
intro 14760
mp 14670 585 585
mp 306 14762 585
intro 14763
mp 14672 14761 14764
mp 40 585 14765
intro 14766
gen 14767
mp 308 585 14768
intro 14769
dne 14770
intro 14771
mp 309 585 585
intro 14773
intro 14774
mp 311 585 14775
intro 14776
dne 14777
mp 309 14772 14778
intro 14779
mp 303 585 585
intro 14781
intro 14782
mp 311 585 14783
intro 14784
dne 14785
mp 303 14780 14786
intro 14787
mp 313 585 585
intro 14789
intro 14790
mp 315 585 14791
intro 14792
dne 14793
mp 299 14794 13374
mp 312 14788 14795
mp 105 585 14796
intro 14797
subst 13743 0 113 13394 13745
mp 295 585 585
intro 14800
intro 14801
mp 315 585 14802
intro 14803
dne 14804
mp 293 14805 585
subst 281 113 0 14799 14806
mp 105 585 14807
intro 14808
mp 13325 14798 14809
intro 14810
dne 14811
intro 14812
intro 14813
gen 14814
gen 14815
gen 14816
gen 14817
mp 340 14666 14818
intro 14819
= 237 185
imp 14821 95
all 14822
spec 226 128 585
= 221 258
imp 14825 95
all 14826
imp 14827 95
= 236 8
imp 14829 95
all 14830
imp 14831 95
imp 14832 225
imp 14068 14833
spec 10471 160 10472
spec 14834 128 14835
spec 13773 20 13774
mp 13363 14837 13369
mp 14828 14836 14838
intro 13589
intro 14840
mp 268 585 14841
intro 14842
dne 14843
mp 263 14839 14844
mp 13217 14824 14845
= 128 20
imp 280 95
imp 14847 14848
imp 14849 95
= 236 9
imp 14851 95
all 14852
imp 14853 95
* 185 128
+ 14855 113
= 14856 362
imp 14857 95
imp 14854 14858
imp 14859 95
* 185 20
+ 14861 8
= 14862 362
imp 14863 95
imp 165 14864
imp 14865 95
= 114 237
imp 14867 95
all 14868
imp 14869 95
imp 738 1451
imp 5802 14871
spec 206 128 585
spec 14872 20 14873
= 259 160
imp 14875 95
all 14876
imp 14877 95
* 9 113
+ 14879 20
= 14880 594
+ 64 128
= 14882 594
imp 14883 14165
imp 14881 14884
imp 14878 14885
= 236 258
imp 14887 95
all 14888
imp 14889 95
* 160 8
+ 14891 113
= 14892 613
+ 13820 237
= 14894 613
imp 14895 196
imp 14893 14896
imp 14890 14897
all 14898
= 587 235
imp 14900 95
all 14901
imp 14902 95
+ 13837 128
= 14904 637
+ 424 20
= 14906 637
imp 14907 196
imp 14905 14908
imp 14903 14909
all 14910
all 14911
= 244 659
= 247 659
imp 14914 196
imp 14913 14915
imp 242 14916
all 14917
all 14918
all 14919
v n11
= 244 14921
= 247 14921
imp 14923 196
imp 14922 14924
imp 242 14925
all 14926
all 14927
all 14928
all 14929
spec 256 362 585
spec 14930 0 14931
spec 14920 8 14932
spec 14912 113 14933
spec 14899 20 14934
spec 14886 128 14935
mp 165 14936 585
mp 14863 14937 585
mp 14857 14938 585
mp 9721 14874 14939
= 587 160
imp 14941 95
all 14942
imp 14943 95
* 9 237
+ 14945 128
= 14946 594
+ 64 20
= 14948 594
imp 14949 738
imp 14947 14950
imp 14944 14951
= 593 258
imp 14953 95
all 14954
imp 14955 95
+ 14891 237
= 14957 613
+ 13820 113
= 14959 613
imp 14960 196
imp 14958 14961
imp 14956 14962
all 14963
= 612 235
imp 14965 95
all 14966
imp 14967 95
+ 13837 362
= 14969 637
imp 14970 14908
imp 14968 14971
all 14972
all 14973
spec 14920 113 14932
spec 14974 8 14975
spec 14964 128 14976
spec 14952 20 14977
mp 14854 14978 585
mp 14857 14979 585
mp 14863 14980 585
mp 14870 14940 14981
mp 14847 585 14982
+ 14855 8
= 14856 14984
= 14363 45
imp 14986 14847
= 14450 16
imp 14988 5550
all 14989
spec 49 113 585
spec 14990 8 14991
spec 14987 14855 14992
= 14946 0
= 594 0
= 14880 14948
refl 128
law 14997
subst 13235 128 20 14982 14998
refl 14862
law 15000
subst 14996 20 128 14999 15001
= 0 14880
subst 15003 14862 362 585 15001
subst 14995 14862 14984 15002 15004
subst 14994 362 14984 15005 585
mp 14985 14993 15006
mp 280 14983 15007
intro 15008
intro 15009
mp 14863 585 585
intro 15011
intro 15012
mp 14865 585 15013
intro 15014
dne 15015
mp 14863 15010 15016
intro 15017
mp 165 585 585
intro 15019
intro 15020
mp 14865 585 15021
intro 15022
dne 15023
mp 165 15018 15024
intro 15025
+ 13292 20
= 15027 594
imp 15028 95
imp 14027 15029
imp 15030 95
subst 15031 237 185 585 585
mp 14866 15026 15032
intro 15033
mp 14857 585 585
intro 15035
intro 15036
mp 14859 585 15037
intro 15038
dne 15039
mp 14857 15034 15040
intro 15041
mp 14854 585 585
intro 15043
intro 15044
mp 14859 585 15045
intro 15046
dne 15047
mp 14854 15042 15048
intro 15049
+ 14243 128
= 15051 594
imp 15052 95
imp 2822 15053
imp 15054 95
subst 15055 237 185 585 585
mp 14860 15050 15056
mp 14850 585 15057
intro 15058
gen 15059
mp 14823 14846 15060
intro 15061
dne 15062
intro 15063
intro 15064
gen 15065
gen 15066
gen 15067
gen 15068
gen 15069
gen 15070
mp 292 14820 15071
intro 15072
* 238 20
+ 15074 128
s 15075
+ 15076 0
= 15077 15075
imp 15078 95
all 15079
imp 15080 95
spec 173 244 585
* 238 8
+ 15083 113
+ 15084 0
= 15085 15075
imp 15086 95
all 15087
imp 15088 95
= 15077 15084
imp 15090 95
all 15091
imp 15092 95
* 592 113
+ 15094 237
s 15095
+ 15096 0
* 592 20
+ 15098 128
= 15097 15099
imp 15100 95
all 15101
imp 15102 95
+ 15099 0
= 15104 8
imp 15105 95
all 15106
imp 15107 95
= 15097 8
imp 15109 95
all 15110
imp 15111 95
imp 15108 15112
imp 15103 15113
* 611 128
+ 15115 362
s 15116
+ 15117 0
= 15118 20
imp 15119 95
all 15120
imp 15121 95
= 15118 8
imp 15123 95
all 15124
imp 15125 95
imp 109 15126
imp 15122 15127
all 15128
s 244
spec 126 15130 585
spec 15129 247 15131
spec 15114 244 15132
+ 15074 238
+ 15134 0
= 15135 15084
imp 15136 95
all 15137
imp 15138 95
= 15077 15134
imp 15140 95
all 15141
imp 15142 95
+ 15094 592
= 15097 15144
imp 15145 95
all 15146
imp 15147 95
+ 15144 0
= 15149 8
imp 15150 95
all 15151
imp 15152 95
imp 15153 15112
imp 15148 15154
spec 15129 14088 15131
spec 15155 247 15156
+ 15074 235
+ 15158 0
= 15159 15134
imp 15160 95
all 15161
imp 15162 95
= 15077 15158
imp 15164 95
all 15165
imp 15166 95
+ 15094 238
= 15097 15168
imp 15169 95
all 15170
imp 15171 95
+ 15168 0
= 15173 8
imp 15174 95
all 15175
imp 15176 95
imp 15177 15112
imp 15172 15178
+ 243 258
spec 15129 15180 15131
spec 15179 14088 15181
= 15130 15180
= 15076 0
imp 15184 15112
spec 111 15130 585
spec 15185 15180 15186
= 0 15158
addS 243 113
law 15189
refl 15180
law 15191
subst 15188 15180 15130 15190 15192
mp 15183 15187 15193
mp 15167 15182 15194
+ 15074 0
= 15196 15074
imp 15197 95
all 15198
imp 15199 95
+ 15094 0
= 15201 15094
imp 15202 95
all 15203
imp 15204 95
+ 15094 8
= 15173 15206
imp 15207 95
all 15208
imp 15209 95
imp 2822 15210
imp 15205 15211
+ 15115 0
= 15213 15115
imp 15214 95
all 15215
imp 15216 95
+ 15115 20
+ 15218 0
+ 15115 8
= 15219 15220
imp 15221 95
all 15222
imp 15223 95
imp 109 15224
imp 15217 15225
all 15226
* 635 237
+ 15228 0
= 15229 113
imp 15230 95
all 15231
imp 15232 95
+ 15228 20
+ 15234 0
= 15235 136
imp 15236 95
all 15237
imp 15238 95
imp 109 15239
imp 15233 15240
all 15241
all 15242
spec 145 243 585
spec 15243 243 15244
spec 15227 258 15245
spec 15212 235 15246
spec 98 243 585
mp 15200 15247 15248
mp 242 15249 585
mp 15163 15195 15250
mp 15143 15157 15251
+ 15083 0
= 15253 15084
imp 15254 95
all 15255
imp 15256 95
= 15135 15083
imp 15258 95
all 15259
imp 15260 95
= 15149 15098
imp 15262 95
all 15263
imp 15264 95
+ 15098 0
= 15266 8
imp 15267 95
all 15268
imp 15269 95
imp 15270 15153
imp 15265 15271
+ 15115 611
+ 15273 0
= 15274 20
imp 15275 95
all 15276
imp 15277 95
= 15274 8
imp 15279 95
all 15280
imp 15281 95
imp 109 15282
imp 15278 15283
all 15284
spec 126 14088 585
spec 15285 246 15286
spec 15272 247 15287
* 238 160
+ 15289 0
= 15290 15083
imp 15291 95
all 15292
imp 15293 95
= 15135 15289
imp 15295 95
all 15296
imp 15297 95
* 592 258
= 15149 15299
imp 15300 95
all 15301
imp 15302 95
+ 15299 0
= 15304 8
imp 15305 95
all 15306
imp 15307 95
imp 15308 15153
imp 15303 15309
spec 15285 14084 15286
spec 15310 246 15311
= 14088 14084
= 15134 0
imp 15314 15153
spec 111 14088 585
spec 15315 14084 15316
= 0 15289
mulS 235 8
law 15319
refl 14084
law 15321
subst 15318 14084 14088 15320 15322
mp 15313 15317 15323
mp 15298 15312 15324
= 587 238
imp 15326 95
all 15327
imp 15328 95
= 593 592
imp 15330 95
all 15331
imp 15332 95
* 592 8
= 15304 15334
imp 15335 95
all 15336
imp 15337 95
imp 14027 15338
imp 15333 15339
= 612 611
imp 15341 95
all 15342
imp 15343 95
* 611 20
+ 15345 0
* 611 8
= 15346 15347
imp 15348 95
all 15349
imp 15350 95
imp 109 15351
imp 15344 15352
all 15353
= 636 113
imp 15355 95
all 15356
imp 15357 95
* 635 20
+ 15359 0
= 15360 149
imp 15361 95
all 15362
imp 15363 95
imp 109 15364
imp 15358 15365
all 15366
all 15367
spec 158 235 585
spec 15368 235 15369
spec 15354 9 15370
spec 15340 0 15371
spec 98 235 585
mp 15329 15372 15373
mp 178 15374 585
mp 15294 15325 15375
mp 15261 15288 15376
= 247 247
spec 15255 20 585
refl 247
law 15380
mp 15378 15379 15381
intro 15382
mp 15257 15377 15383
mp 15139 15252 15384
mp 15093 15133 15385
= 247 244
= 15084 0
imp 15388 15108
spec 111 247 585
spec 15389 244 15390
= 0 15075
refl 244
law 15393
subst 15392 244 237 585 15394
subst 15388 237 244 15395 585
mp 15387 15391 15396
mp 15089 15386 15397
mp 15081 15082 15398
intro 15399
mp 178 15400 14658
intro 15401
dne 15402
intro 15403
intro 15404
intro 15405
gen 15406
gen 15407
gen 15408
gen 15409
gen 15410
gen 15411
mp 257 15073 15412
intro 15413
imp 13743 95
spec 202 0 585
spec 201 8 15416
imp 122 95
imp 15418 410
spec 198 8 585
spec 15419 0 15420
mp 192 15421 585
mp 196 15417 15422
subst 13743 0 8 585 13745
mp 105 5821 15424
mp 109 585 15425
intro 15426
mp 15415 15423 15427
intro 15428
gen 15429
gen 15430
mp 234 15414 15431
intro 15432
spec 190 0 585
mp 184 15434 13748
intro 15435
gen 15436
mp 227 15433 15437
intro 15438
mp 211 14160 585
intro 15440
intro 15441
gen 15442
gen 15443
gen 15444
mp 220 15439 15445
intro 15446
= 161 20
imp 15448 95
all 15449
imp 15450 95
spec 173 8 585
= 259 20
imp 15453 95
all 15454
imp 15455 95
imp 109 14027
imp 15456 15457
= 236 20
imp 15459 95
all 15460
imp 15461 95
imp 109 14832
imp 15462 15463
all 15464
spec 126 9 585
spec 15465 0 15466
spec 15458 8 15467
imp 282 14027
imp 122 15469
spec 202 8 585
spec 15470 0 15471
mp 109 15472 585
mp 179 15473 585
mp 178 15468 15474
mp 196 15475 585
mp 15451 15452 15476
intro 15477
dne 15478
intro 15479
intro 15480
gen 15481
gen 15482
mp 207 15447 15483
intro 15484
mp 184 15434 585
spec 10399 0 585
+ 235 8
= 15488 0
= 0 134
refl 136
law 15491
subst 15490 136 20 585 15492
subst 317 20 136 15493 13787
= 15488 129
+ 57 14641
+ 113 185
+ 128 9
= 0 15498
= 15498 0
+ 113 221
+ 128 6278
= 15502 0
+ 57 114
+ 57 5772
= 15505 221
= 129 14363
spec 18 113 585
spec 15507 0 15508
refl 15504
law 15510
subst 15506 114 14641 15509 15511
+ 128 221
+ 57 129
= 15513 15514
+ 237 11
+ 8 620
= 15516 15517
all 15518
spec 37 113 585
spec 15519 57 15520
spec 15515 0 15521
subst 15503 15504 15496 15512 15522
= 15498 129
refl 15497
law 15525
subst 15524 185 221 14632 15526
subst 15500 15501 15496 15523 15527
subst 15499 15497 15496 15528 15526
+ 1128 0
+ 1195 8
= 15531 0
+ 1195 0
= 15533 15514
+ 6278 0
+ 57 11
= 15535 15536
all 15537
spec 26 57 585
spec 15538 113 15539
spec 15534 0 15540
subst 15532 15504 15496 15512 15541
= 15488 16
spec 15507 57 15508
s 1539
s 1814
= 15546 185
refl 15545
law 15548
subst 15547 1539 113 1541 15549
addS 113 1
law 15551
subst 6574 15545 258 15550 15552
subst 10942 5886 258 15553 10944
subst 1194 5886 1128 15544 15554
refl 259
law 15556
subst 15543 258 1128 15555 15557
subst 15489 15530 15496 15542 15558
subst 15489 15496 15497 15529 15559
subst 15495 185 8 13815 15560
subst 15489 136 20 15494 15561
mp 15453 15487 15562
intro 15563
mp 10401 585 15564
intro 15565
gen 15566
mp 188 15486 15567
intro 15568
dne 15569
mp 15456 585 15570
intro 15571
= 113 114
= 0 1539
refl 3849
law 15575
subst 15574 3849 20 3851 15576
subst 15573 1 0 13746 15577
subst 3408 28 8 585 15578
mp 40 585 15579
intro 15580
dne 15581
mp 15456 585 15582
intro 15583
mp 184 15572 15584
intro 15585
dne 15586
mp 15456 585 15587
intro 15588
gen 15589
mp 108 585 15590
intro 15591
dne 15592
intro 15593
intro 15594
gen 15595
gen 15596
mp 203 15485 15597
intro 15598
= 11 160
imp 15600 95
all 15601
imp 15602 95
imp 341 15603
all 15604
imp 198 15605
all 15606
imp 103 95
= 11 1
imp 15609 95
all 15610
imp 15611 95
imp 15608 15612
all 15613
ind 198
mp 103 585 13675
intro 15616
dne 15617
intro 15618
gen 15619
mp 15614 15615 15620
= 28 258
imp 15622 95
all 15623
imp 15624 95
= 11 235
imp 15626 95
all 15627
imp 15628 95
spec 167 0 585
spec 166 20 15630
spec 14166 0 585
imp 5759 14854
spec 167 20 585
spec 15633 0 15634
mp 122 15635 585
subst 14832 185 8 13815 15636
mp 15456 585 15637
intro 15638
mp 15418 15632 15639
mp 410 15631 15640
subst 15629 185 8 13815 15641
mp 15625 585 15642
intro 15643
gen 15644
mp 188 15486 15645
intro 15646
dne 15647
mp 15603 585 15648
intro 15649
= 11 258
imp 15651 95
all 15652
imp 15653 95
spec 103 9 585
subst 15654 1 0 13746 15655
mp 15603 585 15656
intro 15657
mp 184 15650 15658
intro 15659
dne 15660
intro 15661
gen 15662
intro 15663
gen 15664
mp 15607 15621 15665
mp 199 15599 15666
intro 15667
= 185 1
imp 15669 95
= 9 185
imp 15671 95
all 15672
imp 15673 95
imp 15670 15674
imp 190 15675
all 15676
imp 2755 95
= 1 185
imp 15679 95
all 15680
imp 15681 95
imp 15678 15682
ind 190
mp 2755 585 2761
intro 15685
dne 15686
intro 15687
mp 15683 15684 15688
= 185 185
spec 15672 0 585
refl 185
law 15692
mp 15690 15691 15693
intro 15694
intro 15695
intro 15696
gen 15697
mp 15677 15689 15698
mp 191 15668 15699
intro 15700
mp 178 15468 585
spec 111 0 585
spec 110 8 15703
subst 502 8 0 585 5807
mp 13743 15704 15705
mp 196 15702 15706
mp 15451 15452 15707
intro 15708
intro 15709
gen 15710
gen 15711
mp 182 15701 15712
intro 15713
nz 0
law 15715
+ 8 185
= 15717 4105
+ 0 9
= 15719 2
= 9 1
imp 15720 15721
+ 0 160
= 15723 16
imp 15724 9948
all 15725
spec 49 185 585
spec 15726 1 15727
spec 15722 8 15728
+ 20 9
= 15730 0
= 0 3849
refl 4105
law 15733
subst 15732 4105 8 4107 15734
subst 6172 8 4105 15735 585
+ 57 16
= 0 5935
+ 1456 8
= 15739 0
+ 57 21
= 15741 221
spec 13301 0 13302
refl 15536
law 15744
subst 15742 11 16 15743 15745
+ 1456 0
+ 57 28
= 15747 15748
spec 15538 8 15539
spec 15749 0 15750
subst 15740 15536 15737 15746 15751
= 5935 16
spec 13301 57 13302
s 3849
= 15755 185
refl 14621
law 15757
subst 15756 4105 8 4107 15758
addS 8 1
law 15760
subst 10087 14621 9 15759 15761
subst 10477 9801 9 15762 10479
subst 6277 9801 6278 15754 15763
refl 10
law 15765
subst 15753 9 6278 15764 15766
subst 6172 15535 15737 15752 15767
subst 15738 10 15737 15768 15766
+ 8 221
+ 20 6278
= 15771 0
+ 20 221
= 15773 15748
+ 113 11
+ 8 114
= 15775 15776
all 15777
spec 37 8 585
spec 15778 57 15779
spec 15774 0 15780
subst 15772 15536 15737 15746 15781
= 15730 28
refl 15717
law 15784
subst 15783 185 221 14632 15785
subst 15731 15770 15737 15782 15786
subst 15731 15737 10 15769 15787
subst 15731 10 4105 15736 15788
mp 15718 15729 15789
mp 15669 15716 15790
mp 95 585 15791
intro 15792
gen 15793
mp 171 585 15794
intro 15795
dne 15796
intro 15797
gen 15798
mp 174 15714 15799
intro 15800
spec 14876 0 585
+ 258 8
= 15803 185
= 0 136
refl 28
law 15806
subst 15805 28 8 585 15807
subst 502 8 28 15808 5807
= 15803 0
s 28
s 136
= 0 15812
= 15812 0
+ 45 57
+ 8743 57
= 15816 0
+ 0 1456
= 15770 15536
spec 37 0 585
spec 36 57 15820
spec 15819 20 15821
+ 0 5922
= 8839 11
= 114 14641
spec 18 20 585
spec 15825 57 15826
refl 15823
law 15828
subst 15824 5922 1456 15827 15829
+ 8743 0
= 15831 15776
spec 26 0 585
spec 25 20 15833
spec 15832 57 15834
subst 15817 15823 15818 15830 15835
subst 15817 15818 9063 15822 15836
= 0 15816
+ 45 1
s 15839
+ 8743 1
s 15841
= 15842 185
add0 45
law 15844
refl 15840
law 15846
subst 15843 15839 45 15845 15847
addS 45 1
law 15849
subst 15817 15840 8840 15848 15850
refl 15815
law 15852
subst 15838 15815 8840 15851 15853
= 15812 185
spec 15825 0 15826
refl 15811
law 15857
subst 15855 28 45 15856 15858
subst 15814 8840 15815 15854 15859
subst 15814 15815 9063 15837 15860
subst 15813 15811 9063 15861 15858
+ 1128 8
= 15863 0
+ 57 136
= 15865 221
refl 15748
law 15867
subst 15866 28 45 15856 15868
= 15530 15504
spec 15538 20 15539
spec 15870 0 15871
subst 15864 15748 9063 15869 15872
= 15803 16
= 258 0
= 0 5886
= 15545 185
refl 15755
law 15878
subst 15877 3849 20 3851 15879
addS 20 1
law 15881
subst 6568 15755 160 15880 15882
refl 5922
law 15884
subst 15876 5922 160 15883 15885
subst 15875 5922 1456 15827 15886
refl 161
law 15888
subst 15874 160 1456 15887 15889
subst 15810 15747 9063 15873 15890
subst 15810 9063 15811 15862 15891
subst 15804 28 8 15809 15892
mp 162 15802 15893
intro 15894
mp 14878 585 15895
intro 15896
gen 15897
mp 108 585 15898
intro 15899
dne 15900
intro 15901
gen 15902
gen 15903
mp 168 15801 15904
intro 15905
+ 393 0
= 15907 147
imp 15908 95
all 15909
imp 15910 95
+ 14204 0
= 15912 393
imp 15913 95
all 15914
imp 15915 95
* 8 113
+ 15917 395
+ 393 15918
= 15919 147
spec 15914 15918 585
* 20 128
+ 15922 70
+ 14204 15923
= 15924 13292
= 0 7819
refl 9710
law 15927
subst 15926 9710 128 585 15928
subst 13235 128 9710 15929 14998
* 7819 8
+ 15922 15931
+ 14204 15932
* 7819 0
= 15933 15934
= 0 5772
refl 114
law 15937
subst 15936 114 20 585 15938
subst 317 20 114 15939 13787
= 15933 0
+ 15917 14221
+ 14243 15942
+ 70 15943
* 9710 114
* 7819 5772
= 0 15946
= 15946 0
+ 8 237
* 15949 14641
+ 20 362
+ 8 128
* 15951 15952
= 15953 0
+ 70 15917
+ 14243 14221
+ 15955 15956
+ 14385 15922
* 128 362
+ 14245 15959
+ 15958 15960
= 15961 0
+ 15917 15956
+ 70 15963
+ 15922 15960
+ 14385 15965
+ 14385 0
= 15966 15967
+ 15922 14469
+ 15922 0
+ 14245 15970
= 15969 15971
+ 14221 11
+ 14221 0
+ 8 15974
= 15973 15975
all 15976
spec 37 15917 585
spec 15977 14243 15978
spec 15972 14221 15979
refl 15964
law 15981
subst 15968 15963 15943 15980 15982
+ 15958 0
+ 14385 15970
= 15984 15985
+ 14386 8
+ 15987 0
+ 14386 11
= 15988 15989
all 15990
spec 26 70 585
spec 15991 15917 15992
spec 15986 15956 15993
subst 15962 15964 15944 15983 15994
* 8 14641
* 237 14641
+ 15996 15997
* 20 15952
* 362 15952
+ 15999 16000
= 16001 0
+ 15955 15997
+ 15958 16000
= 16004 15984
= 16000 0
+ 369 393
+ 13496 14204
= 16008 0
+ 14243 393
+ 14245 14204
= 16011 14469
refl 16010
law 16013
subst 16012 393 14221 14233 16014
= 16008 14237
refl 16007
law 16017
subst 16016 369 14243 14283 16018
subst 16009 16010 15956 16015 16019
* 362 11
+ 13496 367
= 16021 16022
spec 14357 0 14358
spec 16023 113 16024
subst 16006 16007 15956 16020 16025
refl 16003
law 16027
subst 16005 15997 15956 16026 16028
+ 0 16000
= 16001 16030
= 15999 0
+ 65 15917
+ 75 15922
+ 0 15922
= 16034 16035
= 76 13287
spec 72 8 585
spec 16037 0 16038
refl 16033
law 16040
subst 16036 65 70 16039 16041
* 113 11
+ 149 304
= 16043 16044
all 16045
spec 80 8 585
spec 16046 0 16047
spec 78 113 16048
subst 16032 16033 15955 16042 16049
refl 15998
law 16051
subst 16031 15996 15955 16050 16052
subst 16002 16003 15957 16029 16053
* 15951 0
+ 76 367
= 16055 16056
* 136 0
+ 304 65
= 16058 16059
all 16060
spec 86 8 585
spec 16061 237 16062
spec 16057 14641 16063
subst 15954 15998 15957 16054 16064
subst 15954 15957 15944 15995 16065
* 15949 114
* 15951 5772
= 16068 16055
refl 16067
law 16070
subst 16069 114 14641 15509 16071
* 0 5772
= 15946 16073
spec 10749 8 10750
refl 15945
law 16076
subst 16074 9710 15949 16075 16077
subst 15948 16067 15950 16072 16078
subst 15948 15950 15944 16066 16079
subst 15947 15945 15944 16080 16077
+ 14243 15917
+ 70 16082
+ 14221 16083
+ 14245 15922
+ 14385 16085
+ 15959 16086
= 16087 0
+ 14221 16082
+ 70 16089
+ 15959 16085
+ 14385 16091
= 16092 15967
= 16091 0
+ 14221 15917
+ 14243 16095
+ 15959 15922
+ 14245 16097
= 16098 14469
+ 15959 0
+ 0 15959
= 16100 16101
spec 18 14221 585
spec 16102 15917 16103
refl 16096
law 16105
subst 16099 16095 15942 16104 16106
+ 15959 14469
+ 14245 16100
= 16108 16109
* 237 594
+ 16111 11
+ 16111 0
+ 8 16113
= 16112 16114
all 16115
spec 37 14221 585
spec 16116 14243 16117
spec 16110 15917 16118
subst 16094 16096 15943 16107 16119
refl 16090
law 16121
subst 16093 16089 15943 16120 16122
+ 15959 15967
+ 14385 16100
= 16124 16125
spec 16116 70 16117
spec 16126 16082 16127
subst 16088 16090 15944 16123 16128
* 9710 0
+ 15917 16130
+ 14221 16131
+ 15959 15932
= 16133 16100
= 15932 0
+ 70 14243
+ 15917 16136
+ 14385 14245
+ 15922 16138
= 16139 0
+ 15917 14243
+ 70 16141
+ 15922 14245
+ 14385 16143
= 16144 15967
= 15970 16035
spec 18 15917 585
spec 16146 14243 16147
refl 16142
law 16149
subst 16145 16141 16082 16148 16150
+ 15922 15967
= 16152 15985
spec 15977 70 15978
spec 16153 14243 16154
subst 16140 16142 16083 16151 16155
= 15932 15970
= 15931 0
* 15949 0
* 15951 8
= 16160 0
+ 65 369
+ 75 13496
= 16163 0
+ 70 369
+ 14385 13496
= 16166 15967
refl 16165
law 16168
subst 16167 369 14243 14283 16169
+ 0 13496
= 16163 16171
refl 16162
law 16173
subst 16172 65 70 16039 16174
subst 16164 16165 16136 16170 16175
spec 16057 0 16063
subst 16161 16162 16136 16176 16177
= 15931 70
refl 16130
law 16180
subst 16179 9710 15949 16075 16181
subst 16158 16159 16136 16178 16182
refl 16131
law 16184
subst 16157 16130 16136 16183 16185
subst 16135 16137 16083 16156 16186
refl 16132
law 16188
subst 16134 16131 16083 16187 16189
+ 0 15932
= 15933 16191
+ 393 16131
refl 16193
law 16194
subst 16192 393 14221 14233 16195
subst 15941 16132 16084 16190 16196
subst 15941 16084 15944 16129 16197
subst 15941 15944 15945 16081 16198
subst 15935 114 20 15940 16199
subst 15925 9710 128 15930 16200
mp 15920 15921 16201
intro 16202
mp 15916 585 16203
intro 16204
gen 16205
mp 117 585 16206
intro 16207
dne 16208
mp 15911 585 16209
intro 16210
gen 16211
mp 132 585 16212
intro 16213
dne 16214
intro 16215
intro 16216
gen 16217
gen 16218
gen 16219
gen 16220
mp 159 15906 16221
intro 16222
= 5692 134
imp 16224 95
all 16225
imp 16226 95
= 5697 2843
imp 16228 95
all 16229
imp 16230 95
+ 2843 11
= 16232 134
spec 16229 11 585
+ 2864 21
= 16235 14641
+ 7819 0
= 16235 16237
= 16235 0
+ 8 542
+ 0 16240
+ 9710 114
+ 7819 5772
= 0 16243
= 16243 0
+ 15949 14641
+ 15951 15952
= 16247 0
+ 8 10741
spec 15778 0 15779
spec 35 542 16250
+ 237 14641
+ 8 16252
+ 362 15952
+ 20 16254
= 16255 28
= 16254 0
+ 0 2843
+ 8 2864
= 16259 11
spec 10749 113 10750
refl 16258
law 16262
subst 16260 2843 542 16261 16263
+ 594 11
+ 8 5766
= 16265 16266
all 16267
spec 37 237 585
spec 16268 0 16269
spec 14546 113 16270
subst 16257 16258 10741 16264 16271
refl 16253
law 16273
subst 16256 16252 10741 16272 16274
+ 15951 0
+ 20 5751
= 16276 16277
+ 136 0
= 16279 15775
all 16280
spec 26 8 585
spec 16281 237 16282
spec 16278 14641 16283
subst 16248 16253 16249 16275 16284
subst 16248 16249 16241 16251 16285
+ 15949 114
+ 15951 5772
= 16288 16276
refl 16287
law 16290
subst 16289 114 14641 15509 16291
+ 0 5772
= 16243 16293
refl 16242
law 16295
subst 16294 9710 15949 16075 16296
subst 16245 16287 16246 16292 16297
subst 16245 16246 16241 16286 16298
subst 16244 16242 16241 16299 16296
+ 542 16
+ 626 5875
= 16302 0
+ 0 15949
+ 113 16304
+ 8 15951
+ 128 16306
= 16307 0
+ 113 15949
+ 0 16309
+ 128 15951
+ 8 16311
= 16312 11
+ 128 28
+ 20 129
= 16314 16315
spec 15519 8 15520
spec 16316 237 16317
refl 16310
law 16319
subst 16313 16309 16240 16318 16320
+ 128 11
+ 8 129
= 16322 16323
spec 15519 0 15520
spec 16324 15949 16325
subst 16308 16310 16241 16321 16326
+ 237 16
+ 113 16328
+ 362 5875
+ 128 16330
= 16331 129
= 16330 0
+ 0 9710
+ 8 7819
= 16335 11
refl 16334
law 16337
subst 16336 9710 15949 16075 16338
spec 14546 8 16270
subst 16333 16334 16304 16339 16340
refl 16329
law 16342
subst 16332 16328 16304 16341 16343
+ 128 5751
= 10775 16345
+ 9710 0
= 16347 15516
all 16348
spec 26 113 585
spec 16349 237 16350
spec 16346 16 16351
subst 16303 16329 16305 16344 16352
subst 16303 16305 16241 16327 16353
+ 542 11
+ 626 21
= 16356 10775
refl 16355
law 16358
subst 16357 11 16 15743 16359
+ 0 21
= 16235 16361
refl 16232
law 16363
subst 16362 2843 542 16261 16364
subst 16239 16355 16301 16360 16365
subst 16239 16301 16241 16354 16366
subst 16239 16241 16242 16300 16367
subst 16238 114 20 15940 16368
subst 16236 9710 128 15930 16369
mp 16233 16234 16370
intro 16371
mp 16231 585 16372
intro 16373
gen 16374
mp 117 585 16375
intro 16376
dne 16377
mp 16227 585 16378
intro 16379
gen 16380
mp 132 585 16381
intro 16382
dne 16383
intro 16384
intro 16385
gen 16386
gen 16387
gen 16388
gen 16389
mp 146 16223 16390
intro 16391
= 129 20
imp 16393 95
all 16394
imp 16395 95
= 16322 20
spec 9719 11 585
+ 237 21
= 16399 0
= 16399 16
= 0 5551
refl 5772
law 16403
subst 16402 5772 113 585 16404
refl 113
law 16406
subst 13196 113 5772 16405 16407
+ 0 15952
+ 5772 0
+ 5551 8
= 0 16411
= 16411 0
+ 15952 0
+ 20 237
+ 16415 8
= 16416 0
+ 8 14363
spec 35 128 16250
+ 20 9710
= 16420 28
spec 14451 0 14452
refl 16323
law 16423
subst 16421 129 14363 16422 16424
+ 16415 0
+ 20 620
= 16426 16427
spec 16281 128 16282
spec 16428 0 16429
subst 16417 16323 16418 16425 16430
subst 16417 16418 16409 16419 16431
= 16411 16
spec 14451 8 14452
refl 16410
law 16435
subst 16433 5772 15952 16434 16436
subst 16413 16414 16409 16432 16437
subst 16412 16410 16409 16438 16436
+ 128 16
+ 237 5875
= 16441 0
+ 8 5551
= 16443 11
refl 16293
law 16445
subst 16444 5772 15952 16434 16446
spec 14547 0 14548
spec 15518 8 16448
subst 16442 16293 16409 16447 16449
= 16399 620
refl 16322
law 16452
subst 16451 11 16 15743 16453
subst 16400 16440 16409 16450 16454
subst 16400 16409 16410 16439 16455
subst 16401 5772 113 16408 16456
subst 16400 114 20 15940 16457
mp 16397 16398 16458
intro 16459
mp 9721 585 16460
intro 16461
gen 16462
mp 117 585 16463
intro 16464
dne 16465
mp 16396 585 16466
intro 16467
gen 16468
mp 117 585 16469
intro 16470
dne 16471
intro 16472
intro 16473
gen 16474
gen 16475
gen 16476
mp 127 16392 16477
intro 16478
= 4105 0
spec 107 1 585
= 3849 0
subst 16482 8 0 585 4107
mp 16480 16481 16483
intro 16484
intro 16485
gen 16486
gen 16487
mp 112 16479 16488
intro 16489
spec 101 0 585
mp 6 16491 13395
intro 16492
gen 16493
mp 104 16490 16494
intro 16495
spec 96 1 585
mp 3 16497 4048
intro 16498
gen 16499
mp 99 16496 16500
intro 16501
* 75 185
* 8 185
* 20 16504
= 16503 16505
imp 90 16506
all 16507
* 65 1
* 8 51
= 16509 16510
ind 90
* 75 1
= 16513 0
* 20 1
= 16515 76
= 0 13723
mul0 0
law 16518
refl 51
law 16520
subst 16517 51 1 16519 16521
refl 13723
law 16523
subst 16516 1 51 16522 16524
= 0 16515
mul0 8
law 16527
subst 16526 13723 1 16528 16524
subst 2118 13723 16510 16525 16529
mul0 65
law 16531
subst 16514 1 16510 16530 16532
mp 16511 16512 16533
* 383 9
= 16535 0
+ 88 75
* 383 8
+ 16538 383
= 16539 0
+ 89 75
* 113 75
+ 16542 383
= 16543 0
+ 65 8
* 20 16545
+ 75 20
* 113 16547
= 16548 304
* 20 9
= 0 16550
mulS 8 0
law 16552
refl 16504
law 16554
subst 16551 16504 16545 16553 16555
refl 16546
law 16557
subst 16549 16545 16504 16556 16558
= 0 16548
* 113 438
+ 16542 304
= 16561 16562
* 128 11
+ 274 395
= 16564 16565
all 16566
spec 80 20 585
spec 16567 65 16568
spec 16563 8 16569
subst 16560 16546 16541 16570 16558
subst 16544 16546 16505 16559 16571
+ 0 383
= 16539 16573
refl 16537
law 16575
subst 16574 88 89 585 16576
subst 16540 16541 16505 16572 16577
mulS 75 0
law 16579
subst 16536 16537 16505 16578 16580
intro 16581
gen 16582
mp 16508 16534 16583
gen 16584
gen 16585
mp 93 16502 16586
intro 16587
* 345 8
= 16589 0
* 0 21
* 8 345
= 16592 0
+ 13287 70
+ 15917 14385
= 16595 0
+ 76 70
+ 149 14385
= 16598 13140
spec 72 0 585
spec 71 8 16600
refl 16597
law 16602
subst 16599 70 65 16601 16603
+ 0 14385
= 16595 16605
spec 71 20 16600
refl 16594
law 16608
subst 16606 13287 76 16607 16609
subst 16596 16597 83 16604 16610
* 8 114
+ 15917 65
= 16612 16613
spec 80 0 585
spec 79 20 16615
spec 16614 8 16616
subst 16593 16594 83 16611 16617
* 345 0
* 0 345
= 16619 16620
spec 72 21 585
spec 16621 0 16622
subst 16590 16591 83 16618 16623
gen 16624
gen 16625
gen 16626
mp 87 16588 16627
intro 16628
* 20 15717
* 20 185
+ 75 16631
= 16630 16632
imp 78 16633
all 16634
* 8 2
+ 65 13723
= 16636 16637
ind 78
* 20 4105
= 16640 0
= 75 0
+ 65 1
+ 75 1
= 16644 438
refl 16643
law 16646
subst 16645 1 13723 16529 16647
= 0 16644
add0 65
law 16650
subst 16649 16643 65 16651 16647
subst 16642 16643 16637 16648 16652
= 16640 76
refl 16636
law 16655
subst 16654 2 0 4048 16656
subst 16641 65 16637 16653 16657
mp 16638 16639 16658
* 113 15730
= 16660 0
* 20 12
s 21
* 113 16663
= 16664 0
+ 74 20
* 113 21
+ 16667 113
= 16668 0
+ 77 20
+ 383 149
+ 16671 113
= 16672 0
+ 76 20
+ 75 16674
+ 149 113
+ 383 16676
= 16677 458
* 113 9
= 0 16679
mulS 20 0
law 16681
refl 16631
law 16683
subst 16680 16631 16674 16682 16684
refl 16675
law 16686
subst 16678 16674 16631 16685 16687
+ 16671 0
+ 383 13140
= 16689 16690
+ 13458 0
+ 264 11
= 16692 16693
all 16694
spec 26 75 585
spec 16695 76 16696
spec 16691 20 16697
subst 16673 16675 16632 16688 16698
= 16668 14641
refl 16666
law 16701
subst 16700 74 77 585 16702
subst 16669 16670 16632 16699 16703
mulS 20 11
law 16705
subst 16665 16666 16632 16704 16706
= 16660 304
addS 8 0
law 16709
refl 16630
law 16711
subst 16708 15717 12 16710 16712
subst 16661 16662 16632 16707 16713
intro 16714
gen 16715
mp 16635 16659 16716
gen 16717
gen 16718
mp 81 16629 16719
intro 16720
* 185 8
= 16504 16722
imp 71 16723
all 16724
= 51 54
ind 71
= 13723 0
= 0 804
refl 54
law 16730
subst 16729 54 1 1592 16731
subst 16728 1 54 16732 16519
mp 16726 16727 16733
= 16550 0
= 16547 0
+ 70 8
* 9 20
= 0 16738
spec 68 0 585
spec 67 8 16740
refl 16722
law 16742
subst 16739 16722 16737 16741 16743
= 16547 45
refl 16545
law 16746
subst 16745 65 70 585 16747
subst 16736 16737 16722 16744 16748
subst 16735 16545 16722 16749 16553
intro 16750
gen 16751
mp 16725 16734 16752
gen 16753
mp 73 16721 16754
intro 16755
* 9 185
+ 16504 185
= 16757 16758
imp 67 16759
all 16760
+ 51 1
= 13955 16762
ind 67
= 13959 0
+ 13723 1
= 0 16766
add0 51
law 16768
refl 16762
law 16770
subst 16767 16762 51 16769 16771
subst 2118 51 16762 16772 16522
subst 16765 1 16762 16773 13963
mp 16763 16764 16774
* 160 9
= 16776 0
+ 14891 160
= 16778 0
+ 66 9
+ 75 8
+ 16781 160
= 16782 0
+ 66 8
s 16784
+ 16781 20
s 16786
= 16787 0
+ 16545 0
s 16789
+ 16547 8
s 16791
= 16792 0
+ 16545 185
+ 16547 9
= 16795 15719
refl 16794
law 16797
subst 16796 16545 16504 16556 16798
= 0 16795
addS 16545 0
law 16801
subst 16800 16794 16790 16802 16798
subst 16793 16794 16758 16799 16803
= 16787 185
+ 16781 0
+ 438 8
= 16806 16807
+ 13386 0
+ 458 8
= 16809 16810
all 16811
spec 32 65 585
spec 16812 0 16813
spec 16808 8 16814
refl 16785
law 16816
subst 16805 16784 16789 16815 16817
subst 16788 16790 16758 16804 16818
addS 66 8
law 16820
subst 16783 16785 16758 16819 16821
= 16778 15723
subst 16823 64 66 585 14103
subst 16779 16780 16758 16822 16824
mulS 9 0
law 16826
subst 16777 14101 16758 16825 16827
intro 16828
gen 16829
mp 16761 16775 16830
gen 16831
mp 69 16756 16832
intro 16833
* 57 185
= 16835 185
imp 62 16836
all 16837
ind 62
mul0 57
law 16840
mp 12336 16839 16841
* 57 9
= 16843 0
= 10044 0
s 1755
s 10100
= 16847 0
s 61
s 2914
= 16850 185
refl 16849
law 16852
subst 16851 61 0 585 16853
= 16847 185
add0 61
law 16856
refl 16846
law 16858
subst 16855 1755 61 16857 16859
subst 16848 16849 185 16854 16860
addS 61 1
law 16862
subst 16845 16846 185 16861 16863
mulS 57 0
law 16865
subst 16844 1111 185 16864 16866
intro 16867
gen 16868
mp 16838 16842 16869
mp 63 16834 16870
intro 16871
* 8 57
= 16873 0
+ 51 0
+ 13723 8
= 16876 0
= 16876 16
refl 16875
law 16879
subst 16878 51 1 16519 16880
subst 16877 5 0 13395 16881
mulS 0 1
law 16883
subst 16874 16875 0 16882 16884
gen 16885
mp 60 16872 16886
intro 16887
* 1 185
= 16889 1
imp 55 16890
all 16891
* 1 1
= 16893 1
ind 55
mul0 1
law 16896
mp 16894 16895 16897
* 1 9
= 16899 0
= 9962 0
add0 54
law 16902
subst 16901 54 1 585 16903
mulS 1 0
law 16905
subst 16900 1409 1 16904 16906
intro 16907
gen 16908
mp 16892 16898 16909
mp 56 16888 16910
intro 16911
gen 16519
mp 53 16912 16913
intro 16914
= 114 28
imp 16916 14673
= 129 11
imp 16918 5342
all 16919
spec 43 20 585
spec 16920 8 16921
spec 16917 0 16922
= 136 0
subst 9130 16 11 14172 585
subst 16924 45 11 16925 15856
mp 39 16923 16926
intro 16927
gen 16928
gen 16929
gen 16930
mp 50 16915 16931
intro 16932
+ 20 185
= 16934 15717
imp 16935 40
imp 41 16936
all 16937
= 4105 2
imp 16939 105
ind 41
subst 16482 2 0 4048 585
subst 281 4105 0 16942 15735
intro 16943
mp 16940 16941 16944
= 15811 12
inj 28 11
law 16947
+ 113 9
= 16949 0
subst 16950 15717 12 16710 585
= 0 16949
addS 20 0
law 16953
refl 16934
law 16955
subst 16952 16934 15811 16954 16956
subst 15814 16934 12 16951 16957
mp 16946 16948 16958
mp 39 585 16959
intro 16960
intro 16961
gen 16962
mp 16938 16945 16963
gen 16964
gen 16965
mp 44 16933 16966
intro 16967
+ 345 8
= 16969 0
+ 5875 0
+ 20 114
= 10907 16972
spec 16281 20 16282
spec 16973 0 16974
= 16969 16
spec 15825 8 15826
refl 22
law 16978
subst 16976 21 5875 16977 16979
subst 16970 16971 34 16975 16980
= 0 16969
+ 345 0
+ 113 28
= 16983 16984
= 16410 16322
all 16986
spec 26 20 585
spec 16987 8 16988
spec 16985 0 16989
subst 16982 22 23 16990 16979
subst 9398 22 34 16981 16991
gen 16992
gen 16993
gen 16994
mp 38 16968 16995
intro 16996
+ 20 16
+ 136 20
= 0 16999
spec 16987 0 16988
spec 16280 8 17001
refl 29
law 17003
subst 17000 29 16998 17002 17004
= 8782 114
refl 23
law 17007
subst 17006 11 16 15743 17008
subst 9398 16998 29 17005 17009
subst 16970 23 29 17010 16990
gen 17011
gen 17012
gen 17013
mp 33 16997 17014
intro 17015
+ 21 185
+ 20 15717
= 17017 17018
imp 24 17019
all 17020
+ 11 1
+ 8 2
= 17022 17023
ind 24
+ 21 1
= 17026 0
= 21 28
= 0 4105
refl 2
law 17030
subst 17029 2 0 4048 17031
subst 17028 0 2 17032 9742
add0 11
law 17034
subst 17027 11 17023 17033 17035
mp 17024 17025 17036
+ 345 9
= 17038 0
s 22
s 16969
= 17041 0
s 23
s 8782
= 17044 0
+ 20 12
+ 113 16663
= 17047 114
= 0 15730
subst 17049 15717 12 16710 15785
refl 17046
law 17051
subst 17048 12 15717 17050 17052
= 0 17047
addS 20 11
law 17055
subst 17054 17046 17043 17056 17052
subst 17045 17046 17018 17053 17057
= 17041 185
refl 17040
law 17060
subst 17059 22 23 585 17061
subst 17042 17043 17018 17058 17062
addS 21 0
law 17064
subst 17039 17040 17018 17063 17065
intro 17066
gen 17067
mp 17021 17037 17068
gen 17069
gen 17070
mp 27 17016 17071
intro 17072
+ 185 8
= 15717 17074
imp 17 17075
all 17076
= 2 5
ind 17
= 0 4099
refl 5
law 17081
subst 17080 5 0 13395 17082
subst 16480 0 5 17083 4048
mp 17078 17079 17084
= 16663 0
s 16
+ 9 20
= 0 17088
spec 14 0 585
spec 13 8 17090
refl 17074
law 17092
subst 17089 17074 17087 17091 17093
= 16663 185
refl 12
law 17096
subst 17095 11 16 585 17097
subst 17086 17087 17074 17094 17098
subst 15731 12 17074 17099 16710
intro 17100
gen 17101
mp 17077 17085 17102
gen 17103
mp 19 17073 17104
intro 17105
+ 9 185
s 15717
= 17107 17108
imp 13 17109
all 17110
+ 185 1
= 17112 14620
ind 13
+ 9 1
= 17115 0
subst 15671 0 2 17032 15693
add0 185
law 17118
subst 17116 185 14620 17117 17119
mp 17113 17114 17120
+ 160 9
= 17122 0
s 10
s 5935
= 17125 0
s 12
s 16663
= 17128 185
refl 17127
law 17130
subst 17129 12 15717 17050 17131
= 17125 185
refl 17124
law 17134
subst 17133 10 12 585 17135
subst 17126 17127 17108 17132 17136
addS 9 0
law 17138
subst 17123 17124 17108 17137 17139
intro 17140
gen 17141
mp 17111 17121 17142
gen 17143
mp 15 17106 17144
intro 17145
+ 1 185
= 17147 185
imp 6 17148
all 17149
ind 6
mp 831 17151 1547
+ 1 9
= 17153 0
s 5
s 4099
= 17156 185
refl 17155
law 17158
subst 17157 5 0 585 17159
addS 1 0
law 17161
subst 17154 17155 185 17160 17162
intro 17163
gen 17164
mp 17150 17152 17165
mp 7 17146 17166
intro 17167
gen 4048
mp 4 17168 17169"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((n2 + n3) = (n0 + (Nat.succ 0)))) → ((((∀ n6 : Nat, ((((n0 + (Nat.succ 0)) + n6) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n4 = (n3 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) * n6) + n4) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((n0 + (Nat.succ 0)) + n6) = (n3 + n1)) → False)) → False) → (((n0 + (Nat.succ 0)) + n5) = (n3 + n1))) → ((((∀ n6 : Nat, ((((n3 + n1) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n0) → False) → (((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → ((n4 = n0) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n2 + n6) = (n0 + (Nat.succ 0)))) → ((n2 + n3) = (n0 + (Nat.succ 0)))) ∧ ((∃ n6 : Nat, (((n0 + (Nat.succ 0)) + n6) = n2)) → (n3 = 0))) → (((((n0 + (Nat.succ 0)) = 0) → (n4 = (n3 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (n0 + (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((n0 + (Nat.succ 0)) * n6) + n4) = (n3 + n1)))))) → ((((∃ n6 : Nat, (((n0 + (Nat.succ 0)) + n6) = (n3 + n1))) → (((n0 + (Nat.succ 0)) + n5) = (n3 + n1))) ∧ ((∃ n6 : Nat, (((n3 + n1) + n6) = (n0 + (Nat.succ 0)))) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (n0 + (Nat.succ 0)))) → (((n1 = n0) → False) → ((∃ n6 : Nat, ((n2 + n6) = n1)) → ((n4 = n0) → False)))))))))))))) :=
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
